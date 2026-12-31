#!/usr/bin/env python3
"""
Master verification runner for monadic/complexity.

Default (fast, ~1-2 min):
  python3 -B verify_all.py
  Runs all 42 fast standalone Python 3 suites (Papers 1-21) plus the built-in
  21-paper public LaTeX/prose/link/bytecode hygiene audit.

Optional flags:
  --full   Also run the 4 heavy Paper 19-20 live recursive catalytic suites
           (~10 min total).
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

# Expected exact `#print axioms` exported theorem counts per Lean 4.37.1 module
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


def _count_md_table_cols(line: str) -> int:
    """Count unescaped '|' columns in a GitHub Flavored Markdown table row."""
    s = line.strip()
    if s.startswith("|"):
        s = s[1:]
    # Strip trailing unescaped '|' if present
    if s.endswith("|"):
        bs = 0
        k = len(s) - 2
        while k >= 0 and s[k] == "\\":
            bs += 1
            k -= 1
        if bs % 2 == 0:
            s = s[:-1]
    cols = 1
    i = 0
    n = len(s)
    while i < n:
        if s[i] == "\\":
            i += 2
            continue
        if s[i] == "|":
            cols += 1
        i += 1
    return cols


def _is_md_table_sep(line: str) -> bool:
    """Return True if line is a GFM table delimiter row (e.g. |---|---:|)."""
    s = line.strip()
    if "|" not in s or "-" not in s:
        return False
    return bool(re.match(r"^\|?(?:\s*:?-+:?\s*\|)+\s*(?::?-+:?\s*)?\|?$", s))


def _mask_inline_code(line: str) -> str:
    """Replace inline backtick code spans with spaces in linear time."""
    out = list(line)
    i = 0
    n = len(line)
    while i < n:
        if line[i] == "`":
            j = i
            while j < n and line[j] == "`":
                j += 1
            ticks = j - i
            k = j
            found = -1
            while k < n:
                if line[k] == "`":
                    m = k
                    while m < n and line[m] == "`":
                        m += 1
                    if m - k == ticks:
                        found = m
                        break
                    k = m
                else:
                    k += 1
            if found != -1:
                for idx in range(i, found):
                    out[idx] = " "
                i = found
                continue
            i = j
        else:
            i += 1
    return "".join(out)


def _audit_markdown_tables_and_math(path: str, txt: str, rel: str) -> list[str]:
    """Validate GFM table column consistency and GitHub Markdown math hygiene."""
    errs: list[str] = []
    if rel == "README.md" and "$" in txt:
        errs.append(f"Disallowed '$' math character found in {rel} (README.md must stay '$'-free)")

    lines = txt.splitlines()
    in_fence = False
    fence_char = ""
    fence_len = 0
    in_display_math = False

    # Pass 1: Markdown table column-count validation (outside fenced code blocks)
    i = 0
    n = len(lines)
    while i < n:
        stripped = lines[i].lstrip()
        fm = re.match(r"^(`{3,}|~{3,})", stripped)
        if fm:
            ch = fm.group(1)[0]
            flen = len(fm.group(1))
            if not in_fence:
                in_fence = True
                fence_char = ch
                fence_len = flen
            elif ch == fence_char and flen >= fence_len and stripped[flen:].strip() == "":
                in_fence = False
            i += 1
            continue

        if not in_fence and "|" in lines[i] and i + 1 < n and _is_md_table_sep(lines[i + 1]):
            hdr_cols = _count_md_table_cols(lines[i])
            sep_cols = _count_md_table_cols(lines[i + 1])
            if sep_cols != hdr_cols:
                errs.append(
                    f"Broken Markdown table separator in {rel}:{i + 2} "
                    f"(got {sep_cols} cols, header has {hdr_cols})"
                )
            j = i + 2
            while j < n:
                row_s = lines[j].lstrip()
                if not row_s or not row_s.startswith("|"):
                    break
                row_cols = _count_md_table_cols(lines[j])
                if row_cols != hdr_cols:
                    errs.append(
                        f"Broken Markdown table row in {rel}:{j + 1} "
                        f"(got {row_cols} cols, header has {hdr_cols}; check for unescaped '|')"
                    )
                j += 1
            i = j
            continue
        i += 1

    # Pass 2: Hyphen-attached inline $...$ math glitch check (outside code & display math)
    in_fence = False
    fence_char = ""
    fence_len = 0
    inline_math_rx = re.compile(r"(?<!\\)(?<!\$)\$(?!\$)([^$\n]+?)(?<!\\)\$(?!\$)")
    for lineno, line in enumerate(lines, 1):
        stripped = line.lstrip()
        fm = re.match(r"^(`{3,}|~{3,})", stripped)
        if fm:
            ch = fm.group(1)[0]
            flen = len(fm.group(1))
            if not in_fence:
                in_fence = True
                fence_char = ch
                fence_len = flen
            elif ch == fence_char and flen >= fence_len and stripped[flen:].strip() == "":
                in_fence = False
            continue
        if in_fence:
            continue

        # Mask inline backtick spans first so `$$` or `$x$` inside code is ignored
        masked = _mask_inline_code(line)
        # Handle multiline $$...$$ display math blocks
        if masked.strip() == "$$":
            in_display_math = not in_display_math
            continue
        if in_display_math:
            if "$$" in masked:
                in_display_math = False
            continue
        # Mask single-line display math $$...$$
        masked = re.sub(r"\$\$[^$]*\$\$", lambda m: " " * len(m.group(0)), masked)
        if "$$" in masked:
            in_display_math = not in_display_math
            continue

        for m in inline_math_rx.finditer(masked):
            st, en = m.start(), m.end()
            if st >= 2 and masked[st - 1] == "-" and masked[st - 2].isalnum():
                snippet = line[max(0, st - 12):min(len(line), en + 8)]
                errs.append(f"Hyphen-attached math (prefix) in {rel}:{lineno}: {snippet!r}")
            if en < len(masked) and masked[en] == "-":
                if en + 1 < len(masked) and (masked[en + 1].isalnum() or masked[en + 1] in ("$", "-")):
                    snippet = line[max(0, st - 8):min(len(line), en + 12)]
                    errs.append(f"Hyphen-attached math (suffix) in {rel}:{lineno}: {snippet!r}")

    return errs


def _strip_for_prose_bang_check(txt: str, is_html: bool) -> str:
    """Remove code blocks, inline code, HTML tags, math, and factorials before checking prose '!'."""
    s = re.sub(r"```.*?```", " ", txt, flags=re.DOTALL)
    s = re.sub(r"`[^`\n]+`", " ", s)
    if is_html:
        s = re.sub(r"<pre\b[^>]*>.*?</pre>", " ", s, flags=re.DOTALL | re.I)
        s = re.sub(r"<code\b[^>]*>.*?</code>", " ", s, flags=re.DOTALL | re.I)
        s = re.sub(r"<[^>]+>", " ", s)
    s = re.sub(r"\$\$.*?\$\$", " ", s, flags=re.DOTALL)
    s = re.sub(r"\$[^$\n]+\$", " ", s)
    s = re.sub(r"\b[A-Za-z0-9]+!", " ", s)
    s = re.sub(r"!_[0-9]+", " ", s)
    return s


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

    # 2. Exactly 21 LaTeX manuscripts, 21 summaries, and 21 PDFs; superseded docs removed
    tex_files = sorted(glob.glob(os.path.join(ROOT, "papers", "paper*.tex")))
    md_files = sorted(glob.glob(os.path.join(ROOT, "papers", "paper*.md")))
    pdf_files = sorted(glob.glob(os.path.join(ROOT, "docs", "pdfs", "paper*.pdf")))
    if len(tex_files) != 21:
        issues.append(f"Expected 21 .tex files in papers/, found {len(tex_files)}")
    if len(md_files) != 21:
        issues.append(f"Expected 21 .md summaries in papers/, found {len(md_files)}")
    if len(pdf_files) != 21:
        issues.append(f"Expected 21 .pdf files in docs/pdfs/, found {len(pdf_files)}")
    for removed in ("RESEARCH-GUIDE.md", "reports"):
        if os.path.exists(os.path.join(ROOT, removed)):
            issues.append(f"Superseded path still present: {removed}")

    # 3. Editorial doctrine check on portal docs & all 21 papers (.tex + .md)
    portal_files = [
        os.path.join(ROOT, "README.md"),
        os.path.join(ROOT, "PRIMER.md"),
        os.path.join(ROOT, "llms.txt"),
        os.path.join(ROOT, "docs", "llms.txt"),
        os.path.join(ROOT, "docs", "index.html"),
        os.path.join(ROOT, "docs", "primer.html"),
        os.path.join(ROOT, "papers", "README.md"),
        os.path.join(ROOT, "verification", "README.md"),
    ]
    shipped_py = {os.path.basename(p) for p in glob.glob(os.path.join(ROOT, "verification", "python", "*.py"))}
    shipped_cpp = {os.path.basename(p) for p in glob.glob(os.path.join(ROOT, "verification", "cpp", "*.cpp"))}

    # Note: Scholarly AI research attribution ("Gemini Neon", "ChatGPT Astra",
    # "Claude Fable") is intentionally permitted; internal lab codes and paths remain blocked.
    refereed_rx = re.compile(r"\brefereed\b", re.I)
    honest_rx = re.compile(r"\bhonest(?:ly)?\b", re.I)
    emdash_rx = re.compile(r"\u2014")
    host_path_rx = re.compile(r"/Users/")
    internal_lab_rules = [
        ("internal lab path 'ag/'", re.compile(r"\bag/\d+")),
        ("internal wave tag", re.compile(r"\bWave\s+(?:Z\d*|[A-Z]\d+|\d+)\b")),
        ("internal strike tag", re.compile(r"\bStrike\s+\d+\b")),
        ("internal 66-69 task code", re.compile(r"(?<![.\d])\b(?:66|67|68|69)[A-Z]\b|\b[A-Z](?:66|67|68|69)-")),
        ("stale staging placeholder", re.compile(
            r"Technical review copy|staging pending|pending final staging|planned but has not yet been released",
            re.I,
        )),
        ("unresolved placeholder", re.compile(r"\[confirm\]|\bTODO\b")),
        ("Paper 8 threshold overclaim", re.compile(r"pins down the three-round threshold|sharp below", re.I)),
    ]

    for path in portal_files + tex_files + md_files:
        if not os.path.isfile(path):
            issues.append(f"Missing expected public file: {os.path.relpath(path, ROOT)}")
            continue
        txt = open(path, encoding="utf-8").read()
        rel = os.path.relpath(path, ROOT)
        if refereed_rx.search(txt):
            issues.append(f"Disallowed word 'refereed' in {rel}")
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
        # Check referenced .py / .cpp script filenames exist in verification/
        clean_for_scripts = re.sub(r"\\allowbreak(?:\{\}|\s+)", "", txt).replace("\\_", "_")
        for sm in re.finditer(r"\b([A-Za-z0-9_]+\.(?:py|cpp))\b", clean_for_scripts):
            fn = sm.group(1)
            if fn == "verify_all.py":
                continue
            if fn.endswith(".py") and fn not in shipped_py:
                issues.append(f"Unshipped Python script referenced in {rel}: {fn}")
            elif fn.endswith(".cpp") and fn not in shipped_cpp:
                issues.append(f"Unshipped C++ script referenced in {rel}: {fn}")

    # 3a. Strict style standard check on portal files, front-row summaries, and front-row abstracts
    style_banned_rx = re.compile(
        r"\b(?:flagships?|cross-lane|dual-fork|killers?|gauntlet|hostile|shatters?|shattered|"
        r"explod(?:e|es|ed|ing)|crush(?:es|ed|ing)?|slams?|slammed|breakthroughs?|miracles?|"
        r"unbreakable|landmark|literally|rosetta|zero-copy|sealedbank|hardened|"
        r"negative controls?|tectonic|mutants?|brutal|revolutionary|massive)\b",
        re.I,
    )
    front_row_md = [
        p for p in md_files
        if re.search(r"paper(?:6|8|9|10|14|15|18)-", os.path.basename(p))
    ]
    for path in portal_files + front_row_md:
        if not os.path.isfile(path):
            continue
        txt = open(path, encoding="utf-8").read()
        rel = os.path.relpath(path, ROOT)
        bm = style_banned_rx.search(txt)
        if bm:
            issues.append(f"Disallowed style term ({bm.group(0)!r}) in {rel}")
        prose = _strip_for_prose_bang_check(txt, is_html=path.endswith(".html"))
        if "!" in prose:
            issues.append(f"Disallowed prose exclamation mark in {rel}")

    front_row_tex = [
        p for p in tex_files
        if re.search(r"paper(?:6|8|9|14|15)-", os.path.basename(p))
    ]
    for path in front_row_tex:
        txt = open(path, encoding="utf-8").read()
        rel = os.path.relpath(path, ROOT)
        am = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", txt, flags=re.DOTALL)
        if not am:
            issues.append(f"Missing abstract block in {rel}")
            continue
        ab = am.group(1)
        bm = style_banned_rx.search(ab)
        if bm:
            issues.append(f"Disallowed style term ({bm.group(0)!r}) in abstract of {rel}")
        if "---" in ab:
            issues.append(f"Disallowed TeX em-dash '---' in abstract of {rel}")
        if "!" in _strip_for_prose_bang_check(ab, is_html=False):
            issues.append(f"Disallowed prose exclamation mark in abstract of {rel}")

    # 3b. README.md length cap and llms.txt byte-identity
    readme_path = os.path.join(ROOT, "README.md")
    if os.path.isfile(readme_path):
        readme_words = len(open(readme_path, encoding="utf-8").read().split())
        if readme_words >= 850:
            issues.append(f"README.md exceeds 850-word cap ({readme_words} words)")

    llms_root = os.path.join(ROOT, "llms.txt")
    llms_docs = os.path.join(ROOT, "docs", "llms.txt")
    if os.path.isfile(llms_root) and os.path.isfile(llms_docs):
        if open(llms_root, "rb").read() != open(llms_docs, "rb").read():
            issues.append("llms.txt and docs/llms.txt differ (must be byte-for-byte identical)")

    # 4. Relative link check + GitHub Pages and GitHub blob/tree URL checks
    md_link_rx = re.compile(r"\[[^\]]*\]\(([^)]+)\)")
    html_href_rx = re.compile(r'href="([^"]+)"')
    gh_pages_prefix = "https://monadic.github.io/complexity/"
    gh_repo_rx = re.compile(r"^https://github\.com/monadic/complexity/(?:blob|tree)/main/(.+)$")
    for path in portal_files + md_files:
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
            gm = gh_repo_rx.match(target)
            if gm:
                sub = gm.group(1).split("#")[0].split("?")[0].rstrip("/")
                if sub:
                    resolved = os.path.normpath(os.path.join(ROOT, sub))
                    if not os.path.exists(resolved):
                        issues.append(
                            f"Broken GitHub repo link in {os.path.relpath(path, ROOT)}: {target} "
                            f"(missing {sub})"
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

    # 5. Markdown table column-count & GitHub-Math validator across all public .md files
    all_public_md = [p for p in portal_files if p.endswith(".md")] + md_files
    for path in all_public_md:
        if not os.path.isfile(path):
            continue
        txt = open(path, encoding="utf-8").read()
        rel = os.path.relpath(path, ROOT)
        issues.extend(_audit_markdown_tables_and_math(path, txt, rel))

    dt = time.time() - t0
    if issues:
        return False, f"Hygiene audit failed ({len(issues)} issues, {dt:.2f}s):\n  - " + "\n  - ".join(issues[:25])
    return True, f"21/21 papers, 0 bytecode files, 0 broken links/tables/math, 0 hygiene issues ({dt:.2f}s)"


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
        print(f"[PASS] {fname:44s} | {loc:4d} LOC | {thms:3d} thms | {len(seen):2d} exported | {dt:5.2f}s")

    print(
        f"ALL {len(EXPECTED_LEAN_MODULES)}/{len(EXPECTED_LEAN_MODULES)} LEAN 4 MODULES PASSED "
        f"({total_loc:,} LOC, {total_thms:,} thms/lemmas, {total_flagships} #print axioms exports, "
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
    parser.add_argument("--full", action="store_true", help="Include the 4 heavy Paper 19-20 live recursive catalytic suites (~10 min).")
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
            f"Note: {len(skipped)} heavy Paper 19-20 live recursive catalytic suites skipped in default mode "
            f"(~10 min total). Run with --full to include:"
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
