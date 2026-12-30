#!/usr/bin/env python3
"""
Master verification runner for monadic/complexity.

Default (fast, ~1-2 min):
  python3 -B verify_all.py
  Runs all 42 fast standalone Python 3 suites (Papers 1-21) plus the built-in
  21-paper public LaTeX/prose/link/bytecode hygiene audit.

Optional flags:
  --full   Also run the 4 heavy Paper 19-20 live zero-copy recursive suites
           (99,054,118 live recursive catalytic calls, ~10 min total).
  --lean   Compile and strictly audit all 19 Pure Lean 4.37.1 modules under
           verification/lean/ (0 imports, 0 forbidden constructs, 0 warnings,
           standard Lean core axioms only).
  --cpp    Compile all 9 C++17 companion drivers under verification/cpp/ into
           a temporary directory (leaving zero build artifacts in the repo).
  --all    Run --full, --lean, and --cpp together.

Requires Python 3 standard library only (run without -O so all assertions execute).
"""
import argparse
import glob
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True

ROOT = os.path.dirname(os.path.abspath(__file__))

HEAVY_PYTHON_SUITES = {
    "verify_paper19_path_calculus_boards_and_a5_holonomy.py",
    "verify_paper19_non_oblivious_cache_compression.py",
    "verify_paper20_unified_shared_bank_multitape.py",
    "verify_paper20_bitram_epoch_barrier_and_zipf.py",
}

ALLOWED_LEAN_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Expected exact `#print axioms` flagship counts per public Pure Lean 4.37.1 module
EXPECTED_LEAN_MODULES = [
    ("AlgebraicAlternationAndFrobeniusLaws.lean", 6),
    ("AutomatonCounterexample.lean", 10),
    ("AvoidanceCount.lean", 10),
    ("BoundedReversalAndFrobeniusSubexpLaws.lean", 6),
    ("CatalyticLinearTypeWitnesses.lean", 6),
    ("CatalyticTailCollapse.lean", 5),
    ("CompoundAxisLaws.lean", 6),
    ("ConstructiveHolonomyAndSubTwoFifths.lean", 6),
    ("DirtyCrossCharLift.lean", 7),
    ("GeometricCatalyticSimulation.lean", 8),
    ("GoldenRatioReentryLaws.lean", 6),
    ("NonObliviousOneTapeAndBayesianLaws.lean", 6),
    ("NondetCatalyticPebbles.lean", 5),
    ("PossibleWorldsPathAndEntropy.lean", 6),
    ("RereadSpaceSpectrum.lean", 6),
    ("SeparatorAlternationLaws.lean", 10),
    ("StackBookPhaseTransition.lean", 9),
    ("ThreeTierWidth3.lean", 5),
    ("UnifiedConverterAndCompanion.lean", 6),
]

CPP_DRIVERS = [
    ("slice.cpp", ["-O3", "-std=c++17", "-pthread"]),
    ("sixtyfour.cpp", ["-O3", "-std=c++17", "-pthread"]),
    ("dag_2layout_probe.cpp", ["-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror"]),
    ("track2a_exact.cpp", ["-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror"]),
    ("wave3_search.cpp", ["-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror"]),
    ("nested_l4_and_dirty_lift.cpp", ["-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror"]),
    ("mixed_radix_crt_treeeval.cpp", ["-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror"]),
    ("tc0_threshold_mixed_radix.cpp", ["-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror"]),
    ("tiles_height2_cubic_audit.cpp", ["-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror"]),
]


def strip_lean_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if in_str:
            ch = src[i]
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
            else:
                if ch == '"':
                    in_str = False
                i += 1
        elif depth > 0:
            if i + 1 < n and src[i] == "/" and src[i + 1] == "-":
                depth += 1
                i += 2
            elif i + 1 < n and src[i] == "-" and src[i + 1] == "/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if src[i] == '"' and not (i > 0 and src[i - 1] == "'" and i + 1 < n and src[i + 1] == "'"):
                in_str = True
                out.append('"')
                i += 1
            elif i + 1 < n and src[i] == "/" and src[i + 1] == "-":
                depth = 1
                i += 2
            elif i + 1 < n and src[i] == "-" and src[i + 1] == "-":
                while i < n and src[i] != "\n":
                    i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def run_public_hygiene_audit() -> tuple[bool, str]:
    """Verify 21-paper completeness, zero bytecode pollution, clean prose, and valid links."""
    t0 = time.time()
    issues: list[str] = []

    # 1. Zero __pycache__ or .pyc anywhere in repo
    for rpath, dnames, fnames in os.walk(ROOT):
        if ".git" in dnames:
            dnames.remove(".git")
        if "__pycache__" in dnames:
            issues.append(f"__pycache__ directory found: {rpath}")
        for fn in fnames:
            if fn.endswith(".pyc"):
                issues.append(f".pyc file found: {os.path.join(rpath, fn)}")

    # 2. Exactly 21 LaTeX manuscripts, 21 summaries, and 21 PDFs
    tex_files = sorted(glob.glob(os.path.join(ROOT, "papers", "paper*.tex")))
    md_files = sorted(glob.glob(os.path.join(ROOT, "papers", "paper*.md")))
    pdf_files = sorted(glob.glob(os.path.join(ROOT, "docs", "pdfs", "paper*.pdf")))
    if len(tex_files) != 21:
        issues.append(f"Expected 21 .tex files in papers/, found {len(tex_files)}")
    if len(md_files) != 21:
        issues.append(f"Expected 21 .md summaries in papers/, found {len(md_files)}")
    if len(pdf_files) != 21:
        issues.append(f"Expected 21 .pdf files in docs/pdfs/, found {len(pdf_files)}")

    # 3. Editorial doctrine check on portal docs & all 21 papers (.tex + .md)
    portal_files = [
        os.path.join(ROOT, "README.md"),
        os.path.join(ROOT, "PRIMER.md"),
        os.path.join(ROOT, "RESEARCH-GUIDE.md"),
        os.path.join(ROOT, "llms.txt"),
        os.path.join(ROOT, "docs", "llms.txt"),
        os.path.join(ROOT, "docs", "index.html"),
        os.path.join(ROOT, "docs", "primer.html"),
        os.path.join(ROOT, "papers", "README.md"),
        os.path.join(ROOT, "reports", "README.md"),
    ]
    # Note: Scholarly AI research attribution ("Gemini Neon", "ChatGPT Astra",
    # "Claude Fable") is intentionally permitted; internal lab codes and paths remain blocked.
    honest_rx = re.compile(r"\bhonest(?:ly)?\b", re.I)
    emdash_rx = re.compile(r"\u2014")
    host_path_rx = re.compile(r"/Users/")
    internal_lab_rules = [
        ("internal lab path 'ag/'", re.compile(r"\bag/\d+")),
        ("internal wave tag", re.compile(r"\bWave\s+(?:Z\d*|[A-Z]\d+|\d+)\b")),
        ("internal strike tag", re.compile(r"\bStrike\s+\d+\b")),
        ("internal 66-69 task code", re.compile(r"(?<![.\d])\b(?:66|67|68|69)[A-Z]\b|\b[A-Z](?:66|67|68|69)-")),
        ("stale staging placeholder", re.compile(r"Technical review copy|staging pending", re.I)),
    ]

    for path in portal_files + tex_files + md_files:
        if not os.path.isfile(path):
            issues.append(f"Missing expected public file: {os.path.relpath(path, ROOT)}")
            continue
        txt = open(path, encoding="utf-8").read()
        rel = os.path.relpath(path, ROOT)
        if honest_rx.search(txt):
            issues.append(f"Disallowed word 'honest' in {rel}")
        if emdash_rx.search(txt):
            issues.append(f"Unicode em-dash found in {rel}")
        if host_path_rx.search(txt):
            issues.append(f"Host path '/Users/' found in {rel}")
        for label, rx in internal_lab_rules:
            m = rx.search(txt)
            if m:
                issues.append(f"Disallowed {label} ({m.group(0)!r}) in {rel}")

    # 3b. Ensure llms.txt and docs/llms.txt are byte-for-byte identical
    llms_root = os.path.join(ROOT, "llms.txt")
    llms_docs = os.path.join(ROOT, "docs", "llms.txt")
    if os.path.isfile(llms_root) and os.path.isfile(llms_docs):
        if open(llms_root, "rb").read() != open(llms_docs, "rb").read():
            issues.append("llms.txt and docs/llms.txt differ (must be byte-for-byte identical)")

    # 4. Relative link check + live GitHub Pages PDF/portal URL check
    md_link_rx = re.compile(r"\[[^\]]*\]\(([^)]+)\)")
    html_href_rx = re.compile(r'href="([^"]+)"')
    gh_pages_prefix = "https://monadic.github.io/complexity/"
    for path in [p for p in portal_files if p.endswith((".md", ".html"))] + md_files:
        if not os.path.isfile(path):
            continue
        txt = open(path, encoding="utf-8").read()
        base = os.path.dirname(path)
        rx = html_href_rx if path.endswith(".html") else md_link_rx
        for target in rx.findall(txt):
            if target.startswith(gh_pages_prefix):
                sub = target[len(gh_pages_prefix):].split("#")[0].split("?")[0]
                if sub:
                    resolved = os.path.normpath(os.path.join(ROOT, "docs", sub))
                    if not os.path.exists(resolved):
                        issues.append(
                            f"Broken GitHub Pages link in {os.path.relpath(path, ROOT)}: {target} "
                            f"(missing docs/{sub})"
                        )
                continue
            if target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            clean_t = target.split("#")[0].split("?")[0]
            if not clean_t:
                continue
            resolved = os.path.normpath(os.path.join(base, clean_t))
            if not os.path.exists(resolved):
                issues.append(f"Broken relative link in {os.path.relpath(path, ROOT)}: {target}")

    dt = time.time() - t0
    if issues:
        return False, f"Hygiene audit failed ({len(issues)} issues, {dt:.2f}s):\n  - " + "\n  - ".join(issues[:25])
    return True, f"21/21 papers, 0 bytecode files, 0 broken links, 0 hygiene issues ({dt:.2f}s)"


def run_lean_verification() -> int:
    lean_bin = shutil.which("lean")
    if not lean_bin:
        cand = os.path.expanduser("~/.elan/bin/lean")
        if os.path.isfile(cand):
            lean_bin = cand
    if not lean_bin:
        print("[FAIL] Lean 4 binary not found (`lean` not on PATH and ~/.elan/bin/lean missing).")
        return 1

    ver = subprocess.run([lean_bin, "--version"], capture_output=True, text=True, check=True).stdout.strip()
    lean_dir = os.path.join(ROOT, "verification", "lean")
    actual = sorted(os.path.basename(p) for p in glob.glob(os.path.join(lean_dir, "*.lean")))
    expected_names = sorted(name for name, _ in EXPECTED_LEAN_MODULES)
    if actual != expected_names:
        print(f"[FAIL] Lean module inventory mismatch:\n  expected: {expected_names}\n  actual:   {actual}")
        return 1

    print("-" * 78)
    print(f"PURE LEAN 4 VERIFICATION ({len(EXPECTED_LEAN_MODULES)} modules | {ver})")
    print("-" * 78)
    total_loc = 0
    total_thms = 0
    total_flagships = 0
    t_all = time.time()
    forbidden_tokens = [
        r"\bimport\b",
        r"\bsorry\b",
        r"\badmit\b",
        r"\baxiom\b",
        r"\bunsafe\b",
        r"\bpartial\b",
        r"\bopaque\b",
        r"\bnative_decide\b",
        r"\bofReduceBool\b",
        r"\bimplemented_by\b",
        r"\bextern\b",
    ]
    for fname, exp_prints in EXPECTED_LEAN_MODULES:
        path = os.path.join(lean_dir, fname)
        src = open(path, encoding="utf-8").read()
        code = strip_lean_comments(src)
        for tok in forbidden_tokens:
            if re.search(tok, code):
                print(f"[FAIL] {fname}: forbidden construct matching {tok}")
                return 1
        t0 = time.time()
        proc = subprocess.run([lean_bin, path], capture_output=True, text=True)
        dt = time.time() - t0
        out = proc.stdout + "\n" + proc.stderr
        if proc.returncode != 0:
            print(f"[FAIL] {fname} ({dt:.2f}s, exit={proc.returncode})\n{out}")
            return proc.returncode
        if "warning:" in out.lower():
            print(f"[FAIL] {fname}: compiler warning detected:\n{out}")
            return 1
        if "sorryAx" in out:
            print(f"[FAIL] {fname}: sorryAx detected:\n{out}")
            return 1
        mw = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out, flags=re.DOTALL)
        mz = re.findall(r"'([^']+)' does not depend on any axioms", out)
        seen = [thm for thm, _ in mw] + list(mz)
        if len(seen) != len(set(seen)) or len(seen) != exp_prints:
            print(f"[FAIL] {fname}: expected {exp_prints} unique #print axioms, got {len(seen)}:\n{out}")
            return 1
        for thm, ax_str in mw:
            bad = [a.strip() for a in ax_str.split(",") if a.strip() and a.strip() not in ALLOWED_LEAN_AXIOMS]
            if bad:
                print(f"[FAIL] {fname} theorem {thm}: disallowed axioms {bad}")
                return 1
        loc = len(src.splitlines())
        thms = len(re.findall(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\b", src, re.M))
        total_loc += loc
        total_thms += thms
        total_flagships += len(seen)
        print(f"[PASS] {fname:44s} | {loc:4d} LOC | {thms:3d} thms | {len(seen):2d} flagships | {dt:5.2f}s")

    print(
        f"ALL {len(EXPECTED_LEAN_MODULES)}/{len(EXPECTED_LEAN_MODULES)} LEAN 4 MODULES PASSED "
        f"({total_loc:,} LOC, {total_thms:,} thms/lemmas, {total_flagships} #print axioms flagships, "
        f"{time.time() - t_all:.2f}s)."
    )
    return 0


def run_cpp_verification() -> int:
    cxx = shutil.which("c++") or shutil.which("clang++") or shutil.which("g++")
    if not cxx:
        print("[FAIL] C++17 compiler not found (`c++`, `clang++`, or `g++`).")
        return 1

    cpp_dir = os.path.join(ROOT, "verification", "cpp")
    print("-" * 78)
    print(f"C++17 COMPANION DRIVER BUILD VERIFICATION ({len(CPP_DRIVERS)} drivers | {cxx})")
    print("-" * 78)
    t_all = time.time()
    with tempfile.TemporaryDirectory(prefix="monadic_complexity_cpp_") as tmpdir:
        for fname, flags in CPP_DRIVERS:
            src_path = os.path.join(cpp_dir, fname)
            if not os.path.isfile(src_path):
                print(f"[FAIL] Missing C++17 driver: {fname}")
                return 1
            out_bin = os.path.join(tmpdir, os.path.splitext(fname)[0])
            t0 = time.time()
            proc = subprocess.run([cxx, *flags, src_path, "-o", out_bin], capture_output=True, text=True)
            dt = time.time() - t0
            if proc.returncode != 0:
                print(f"[FAIL] {fname} ({dt:.2f}s, exit={proc.returncode})\n{proc.stdout}\n{proc.stderr}")
                return proc.returncode
            print(f"[PASS] {fname:36s} | compiled cleanly ({dt:.2f}s)")
    print(f"ALL {len(CPP_DRIVERS)}/{len(CPP_DRIVERS)} C++17 DRIVERS COMPILED CLEANLY ({time.time() - t_all:.2f}s).")
    return 0


def main() -> int:
    if not __debug__:
        raise RuntimeError("Run without -O so all assertions are enforced.")

    parser = argparse.ArgumentParser(description="Master verification runner for monadic/complexity.")
    parser.add_argument("--full", action="store_true", help="Include the 4 heavy Paper 19-20 live zero-copy suites (~10 min).")
    parser.add_argument("--lean", action="store_true", help="Compile and audit all 19 Pure Lean 4.37.1 modules.")
    parser.add_argument("--cpp", action="store_true", help="Compile all 9 C++17 companion drivers in a temp directory.")
    parser.add_argument("--all", action="store_true", help="Run --full, --lean, and --cpp together.")
    args = parser.parse_args()

    run_full = args.full or args.all
    run_lean = args.lean or args.all
    run_cpp = args.cpp or args.all

    all_py = sorted(glob.glob(os.path.join(ROOT, "verification", "python", "verify_*.py")))
    if run_full:
        py_suites = all_py
        skipped = []
    else:
        py_suites = [p for p in all_py if os.path.basename(p) not in HEAVY_PYTHON_SUITES]
        skipped = [os.path.basename(p) for p in all_py if os.path.basename(p) in HEAVY_PYTHON_SUITES]

    print("=" * 78)
    print(
        f"MONADIC/COMPLEXITY VERIFICATION RUNNER "
        f"({len(py_suites)} Python suites + public hygiene"
        f"{' + 19 Lean 4' if run_lean else ''}"
        f"{' + 9 C++17' if run_cpp else ''})"
    )
    print("=" * 78)
    t_all = time.time()

    for path in py_suites:
        label = os.path.basename(path)
        t0 = time.time()
        proc = subprocess.run([sys.executable, "-B", path], cwd=os.path.dirname(path), capture_output=True, text=True)
        dt = time.time() - t0
        if proc.returncode != 0:
            print(f"[FAIL] {label} ({dt:.2f}s, exit={proc.returncode})")
            print(proc.stdout)
            print(proc.stderr)
            return proc.returncode
        print(f"[PASS] {label:60s} ({dt:6.2f}s)")

    if skipped:
        print("-" * 78)
        print(
            f"Note: {len(skipped)} heavy Paper 19-20 live zero-copy suites skipped in default mode "
            f"(99,054,118 live recursive catalytic calls, ~10 min total). Run with --full to include:"
        )
        for s in skipped:
            print(f"  - verification/python/{s}")

    ok, msg = run_public_hygiene_audit()
    if not ok:
        print(f"[FAIL] public_hygiene_audit: {msg}")
        return 1
    print(f"[PASS] {'public_hygiene_audit':60s} {msg}")

    if run_lean:
        rc = run_lean_verification()
        if rc != 0:
            return rc

    if run_cpp:
        rc = run_cpp_verification()
        if rc != 0:
            return rc

    print("=" * 78)
    print(f"ALL REQUESTED VERIFICATION SUITES PASSED IN {time.time() - t_all:.2f}s (EXIT 0).")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    sys.exit(main())
