#!/usr/bin/env python3
"""
Prose hygiene, LaTeX structural integrity, Pangram-ready prose export,
and optional Pangram Labs API checker for all manuscripts in published-papers/.

Usage:
  python3 -B prose_hygiene_and_pangram.py                  # local LaTeX + AI-tell audit
  python3 -B prose_hygiene_and_pangram.py --export-pangram # also export stripped .txt + 1,800-word free-tier chunks
  PANGRAM_API_KEY=... python3 -B prose_hygiene_and_pangram.py --pangram
"""
import argparse
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TEX_FILES = [
    os.path.join(HERE, "paper1-certainty-vs-approximation-trees.tex"),
    os.path.join(HERE, "paper2-order-dissipation-and-hard-deadline-cliffs.tex"),
    os.path.join(HERE, "paper3-renyi-entropy-phase-transition.tex"),
    os.path.join(HERE, "paper4-structural-vs-semantic-certainty-bounded-state.tex"),
]

# Common LLM / AI-writing tells in mathematical preprints
AI_TELL_PATTERNS = [
    (r"\bin stark contrast\b", "AI-cliché phrase ('in stark contrast')"),
    (r"\bsurprisingly deep\b", "AI-cliché phrase ('surprisingly deep')"),
    (r"\bstriking dichotomy\b", "AI-cliché phrase ('striking dichotomy')"),
    (r"\bdelve\b", "AI-cliché verb ('delve')"),
    (r"\btapestry\b|\blandscape\b|\bparadigm shift\b", "AI-cliché metaphor"),
    (r"\bnot merely\b.*\bbut\b", "AI rhetorical formula ('not merely ... but')"),
    (r"\bremarkably,\b", "AI filler adverb ('Remarkably,')"),
    (r"\bfascinating\b|\bgroundbreaking\b|\bcompelling\b", "Promotional adjective"),
    (r"---", "Em-dash count (keep minimal in formal math prose)"),
]


def strip_latex_to_prose(tex: str) -> str:
    """Extract clean readable body prose (equations replaced by placeholders) for Pangram."""
    m = re.search(r"\\begin\{document\}(.*)\\end\{document\}", tex, re.S)
    body = m.group(1) if m else tex
    body = re.sub(r"\\begin\{thebibliography\}.*", "", body, flags=re.S)
    body = re.sub(r"(?<!\\)%.*", "", body)
    body = re.sub(r"\\\[.*?\\\]", " [EQUATION] ", body, flags=re.S)
    body = re.sub(
        r"\\begin\{(?:align\*?|equation\*?|tabular)\}.*?\\end\{(?:align\*?|equation\*?|tabular)\}",
        " [DISPLAY] ",
        body,
        flags=re.S,
    )
    body = re.sub(r"\\texorpdfstring\{[^}]*\}\{([^}]*)\}", r"\1", body)
    body = re.sub(r"\$[^$]+\$", " X ", body)
    body = re.sub(r"\\(?:cite|ref|eqref|label)\{[^}]*\}", "", body)
    body = re.sub(r"\\(?:begin|end)\{[^}]*\}(?:\[[^\]]*\])?", "\n\n", body)
    body = re.sub(r"\\[a-zA-Z]+\*?(?:\[[^\]]*\])?(?:\{([^}]*)\})?", lambda g: g.group(1) or " ", body)
    body = re.sub(r"[{}]", "", body)
    body = re.sub(r"[ \t]+", " ", body)
    body = re.sub(r"\n{3,}", "\n\n", body).strip()
    return body


def lint_tex(path: str) -> list[str]:
    errs = []
    name = os.path.basename(path)
    with open(path, "r", encoding="utf-8") as f:
        raw = f.read()
    lines = raw.splitlines()
    clean = [ln[: m.start()] if (m := re.search(r"(?<!\\)%", ln)) else ln for ln in lines]
    text = "\n".join(clean)

    # Zero proof sketches allowed
    if re.search(r"proof sketch", text, flags=re.I):
        errs.append(f"{name}: contains 'Proof sketch' — expand to full proof")

    # Balanced {}
    depth = 0
    for idx, ln in enumerate(clean, 1):
        i = 0
        while i < len(ln):
            if ln[i] == "\\" and i + 1 < len(ln):
                i += 2
                continue
            if ln[i] == "{":
                depth += 1
            elif ln[i] == "}":
                depth -= 1
                if depth < 0:
                    errs.append(f"{name}:{idx}: unmatched '}}'")
                    depth = 0
            i += 1
    if depth != 0:
        errs.append(f"{name}: unclosed '{{' at EOF (depth={depth})")

    # Environments
    stack = []
    for idx, ln in enumerate(clean, 1):
        for m in re.finditer(r"\\(begin|end)\{([^}]+)\}", ln):
            kind, env = m.group(1), m.group(2)
            if kind == "begin":
                stack.append((env, idx))
            else:
                if not stack or stack[-1][0] != env:
                    errs.append(f"{name}:{idx}: mismatched \\end{{{env}}}")
                else:
                    stack.pop()
    if stack:
        errs.append(f"{name}: unclosed envs {stack}")

    # Optional theorem brackets safety (catch unbraced [...] inside [...])
    for idx, ln in enumerate(clean, 1):
        m = re.search(r"\\begin\{(theorem|lemma|proposition|corollary|definition|remark)\}\[([^\n]+)", ln)
        if m:
            arg = m.group(2)
            d = 0
            for pos, ch in enumerate(arg):
                if ch == "{":
                    d += 1
                elif ch == "}":
                    d -= 1
                elif ch == "]" and d == 0:
                    rest = arg[pos + 1 :].strip()
                    if rest and not rest.startswith("\\label"):
                        errs.append(f"{name}:{idx}: unbraced ']' inside optional theorem title: {arg}")
                    break

    # Dollar parity
    no_esc = text.replace(r"\$", "")
    if no_esc.count("$") % 2 != 0:
        errs.append(f"{name}: odd number of '$' math delimiters")

    # Labels / refs
    labels = set(re.findall(r"\\label\{([^}]+)\}", text))
    refs = set(re.findall(r"\\(?:eq|auto|page)?ref\{([^}]+)\}", text))
    if refs - labels:
        errs.append(f"{name}: unresolved refs {sorted(refs - labels)}")

    # Cites / bibitems
    bibs = set(re.findall(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", text))
    cites = {c.strip() for g in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", text) for c in g.split(",")}
    if cites - bibs:
        errs.append(f"{name}: unresolved cites {sorted(cites - bibs)}")
    if bibs - cites:
        errs.append(f"{name}: unused bibitems {sorted(bibs - cites)}")

    # Pure ASCII
    non_ascii = [(i, repr(ch)) for i, ln in enumerate(lines, 1) for ch in ln if ord(ch) > 127]
    if non_ascii:
        errs.append(f"{name}: non-ASCII chars {non_ascii[:5]}")

    # AI-tell audit
    tells = []
    for pat, desc in AI_TELL_PATTERNS:
        hits = re.findall(pat, text, flags=re.I)
        if hits:
            if pat == "---" and len(hits) <= 2:
                continue
            tells.append(f"{desc}: {len(hits)} hit(s)")

    # Check no internal repo leakage in arXiv body
    internal_leaks = re.findall(r"ag/\d+|astra/codex-outputs|Astra-pebble|AGPebble|AGRenyi|hostile cross-audit", text)
    if internal_leaks:
        errs.append(f"{name}: internal archive references left in arXiv text: {internal_leaks[:5]}")

    words = len(strip_latex_to_prose(raw).split())
    print(f"[LINT] {name}: {len(lines)} lines, ~{words} prose words, {len(labels)} labels, {len(refs)} refs, {len(bibs)} bibitems, AI-tells={tells}")
    return errs


def export_pangram_text(path: str, out_dir: str, chunk_words: int = 1800) -> None:
    os.makedirs(out_dir, exist_ok=True)
    stem = os.path.splitext(os.path.basename(path))[0]
    with open(path, "r", encoding="utf-8") as f:
        prose = strip_latex_to_prose(f.read())
    full_path = os.path.join(out_dir, f"{stem}.txt")
    with open(full_path, "w", encoding="utf-8") as f:
        f.write(prose + "\n")
    words = prose.split()
    n_chunks = max(1, (len(words) + chunk_words - 1) // chunk_words)
    for c in range(n_chunks):
        chunk = " ".join(words[c * chunk_words : (c + 1) * chunk_words])
        chunk_path = os.path.join(out_dir, f"{stem}.part{c + 1}of{n_chunks}.txt")
        with open(chunk_path, "w", encoding="utf-8") as f:
            f.write(chunk + "\n")
    print(f"[EXPORT] {stem}: {len(words)} words -> {full_path} (+ {n_chunks} free-tier <=1800-word chunks)")


def run_pangram(path: str) -> None:
    api_key = os.environ.get("PANGRAM_API_KEY")
    if not api_key:
        print(f"[PANGRAM] Skipped {os.path.basename(path)}: PANGRAM_API_KEY not set.")
        return
    try:
        from pangram import Pangram
    except ImportError:
        print("[PANGRAM] Install SDK first: pip install pangram-sdk")
        return
    with open(path, "r", encoding="utf-8") as f:
        prose = strip_latex_to_prose(f.read())
    client = Pangram(api_key=api_key)
    if hasattr(client, "predict"):
        res = client.predict(prose, model="pangram-4")
    else:
        res = client.predict_sliding_window(text=prose)
    print(
        f"[PANGRAM] {os.path.basename(path)}: stage={res.get('stage')} "
        f"prediction={res.get('prediction_short')} "
        f"fraction_ai={res.get('fraction_ai')} fraction_human={res.get('fraction_human')}"
    )


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--export-pangram", action="store_true", help="Export stripped prose + 1,800-word free-tier chunks to pangram-ready/")
    ap.add_argument("--pangram", action="store_true", help="Run Pangram Labs API check (requires PANGRAM_API_KEY + pangram-sdk)")
    args = ap.parse_args()

    all_errs = []
    out_dir = os.path.join(HERE, "pangram-ready")
    for path in TEX_FILES:
        all_errs.extend(lint_tex(path))
        if args.export_pangram:
            export_pangram_text(path, out_dir)
        if args.pangram:
            run_pangram(path)

    if all_errs:
        print("FAILURES:")
        for e in all_errs:
            print("  -", e)
        return 1
    print("ALL PROSE HYGIENE & LATEX LINT CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
