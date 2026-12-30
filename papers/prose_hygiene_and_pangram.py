#!/usr/bin/env python3
"""
Prose hygiene, LaTeX structural integrity, clean Pangram-ready prose export,
and optional Pangram Labs API checker for all manuscripts in published-papers/.

Usage:
  python3 -B prose_hygiene_and_pangram.py                  # local LaTeX + AI-tell audit
  python3 -B prose_hygiene_and_pangram.py --export-pangram # export clean .txt, .narrative.txt & <=1,800-word chunks
  PANGRAM_API_KEY=... python3 -B prose_hygiene_and_pangram.py --pangram
"""
import argparse
import glob
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TEX_FILES = [
    os.path.join(HERE, "paper1-certainty-vs-approximation-trees.tex"),
    os.path.join(HERE, "paper2-order-dissipation-and-hard-deadline-cliffs.tex"),
    os.path.join(HERE, "paper3-renyi-entropy-phase-transition.tex"),
    os.path.join(HERE, "paper4-structural-vs-semantic-certainty-bounded-state.tex"),
    os.path.join(HERE, "paper5-explicit-shannon-layouts.tex"),
    os.path.join(HERE, "paper6-catalytic-algebraic-pebbling.tex"),
    os.path.join(HERE, "paper7-dirty-cross-char-and-mixed-radix-crt.tex"),
    os.path.join(HERE, "paper8-nondet-alternating-catalytic-and-witness-work.tex"),
    os.path.join(HERE, "paper9-exact-algebraic-sat-ph-separator-bounds.tex"),
    os.path.join(HERE, "paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.tex"),
    os.path.join(HERE, "paper11-reread-surprises-stack-book-and-crossing-depth-sat.tex"),
    os.path.join(HERE, "paper12-possible-worlds-path-calculus-williams-boards-and-motion-entropy.tex"),
    os.path.join(HERE, "paper13-constructive-holonomy-nonabelian-sheaves-and-weakly-terminal-orbits.tex"),
    os.path.join(HERE, "paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.tex"),
    os.path.join(HERE, "paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.tex"),
    os.path.join(HERE, "paper16-nonlinear-certificates-skip-tree-rounds-and-nonabelian-forecasting.tex"),
    os.path.join(HERE, "paper17-algebraic-alternation-trading-phase-map-and-frobenius-rounds.tex"),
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

# Single-pass lookup table for bare LaTeX math commands (eliminates sequential concatenation bugs)
MATH_CMD_MAP = {
    "DFS": "DFS",
    "OPT": "OPT",
    "AND": "AND",
    "OR": "OR",
    "MAJ": "MAJ",
    "APebble": "APebble",
    "MPebble": "MPebble",
    "BPebCert": "BPebCert",
    "BPebApprox": "BPebApprox",
    "YES": "YES",
    "NO": "NO",
    "Bern": "Bern",
    "Unif": "Unif",
    "Bin": "Bin",
    "Hypergeom": "Hypergeom",
    "KL": "KL",
    "Prb": "P",
    "Pr": "Pr",
    "E": "E",
    "Var": "Var",
    "Cov": "Cov",
    "F": "F",
    "Z": "Z",
    "Q": "Q",
    "R": "R",
    "C": "C",
    "N": "N",
    "1": "1",
    "PGL": "PGL",
    "PSL": "PSL",
    "SL": "SL",
    "GL": "GL",
    "AGL": "AGL",
    "Sym": "Sym",
    "Syl": "Syl",
    "TC": "TC^0",
    "NC": "NC^1",
    "DTIME": "DTIME",
    "DSPACE": "DSPACE",
    "DTISP": "DTISP",
    "NTIME": "NTIME",
    "coNTIME": "coNTIME",
    "PSPACE": "PSPACE",
    "PH": "PH",
    "SAT": "SAT",
    "TQBF": "TQBF",
    "SC": "SC",
    "FL": "FL",
    "CVP": "CVP",
    "SEPTIME": "SEP-TIME",
    "PReread": "P-Reread",
    "TReread": "TIME-Reread",
    "AuxPDA": "AuxPDA",
    "CrossD": "Cross_D",
    "BUF": "BUF",
    "VBUF": "VBUF",
    "HBUF": "HBUF",
    "CONST": "CONST",
    "NAND": "NAND",
    "NOT": "NOT",
    "XOR": "XOR",
    "Anc": "Anc",
    "Reach": "Reach",
    "Side": "Side",
    "TileOutcome": "TileOutcome",
    "Materialize": "Materialize",
    "Replay": "Replay",
    "Verify": "Verify",
    "Surv": "Surv",
    "Out": "Out",
    "band": "band",
    "base": "base",
    "blank": "_",
    "cur": "cur",
    "depth": "depth",
    "dist": "dist",
    "interior": "int",
    "parp": "par",
    "polylog": "polylog",
    "pos": "pos",
    "rep": "rep",
    "rot": "rot",
    "sz": "sz",
    "tw": "tw",
    "pw": "pw",
    "intv": "int",
    "crnum": "cr",
    "Irr": "Irr",
    "Conj": "Conj",
    "End": "End",
    "Aut": "Aut",
    "tr": "tr",
    "codim": "codim",
    "Hol": "Hol",
    "Sem": "Sem",
    "Lan": "Lan",
    "DynAlign": "DynAlign",
    "GlobalDynAlign": "GlobalDynAlign",
    "GlobalDynConj": "GlobalDynConj",
    "DynConj": "DynConj",
    "Drev": "D_rev",
    "DTS": "DTS",
    "DLBA": "DLBA-ACC",
    "Eq": "Eq",
    "Eval": "Eval",
    "Tile": "Tile",
    "UpdateTile": "UpdateTile",
    "ReachZ": "Reach_0",
    "ReachO": "Reach_1",
    "PADACC": "PAD_ACC",
    "PADREJ": "PAD_REJ",
    "START": "START",
    "LEFT": "LEFT",
    "RIGHT": "RIGHT",
    "NONE": "NONE",
    "HALTACC": "HALT_ACC",
    "HALTREJ": "HALT_REJ",
    "CROSS": "CROSS",
    "MISMATCH": "RAM_MISMATCH",
    "GIP": "GIP",
    "MutWalk": "MutWalk",
    "HubMutWalk": "HubMutWalk",
    "QBF": "QBF",
    "CapOp": "Cap",
    "Valmin": "Val_min",
    "chain": "chain",
    "dl": "dl",
    "flatop": "flat",
    "join": "join",
    "pers": "pers",
    "pop": "pop",
    "red": "red",
    "WordProd": "WordProd",
    "TreeEval": "TreeEval",
    "CarryOut": "CarryOut",
    "Tr": "Tr",
    "id": "id",
    "det": "det",
    "ord": "ord",
    "sgn": "sgn",
    "gcd": "gcd",
    "rank": "rank",
    "diag": "diag",
    "supp": "supp",
    "poly": "poly",
    "rev": "rev",
    "CatReg": "CatReg",
    "CatBilin": "CatReg_bilin",
    "TMAC": "T_MAC",
    "Tread": "T_read",
    "IP": "IP",
    "EQ": "EQ",
    "DISJ": "DISJ",
    "MUX": "MUX",
    "PJ": "PJ",
    "CatComm": "CatComm",
    "NCatComm": "NCatComm",
    "coNCatComm": "coNCatComm",
    "ACatComm": "ACatComm",
    "MACat": "MA-CatBWPeb",
    "AMCat": "AM-CatBWPeb",
    "BPeb": "BPeb",
    "BWPeb": "BWPeb",
    "CatBWPeb": "CatBWPeb",
    "INTERSECT": "INTERSECT",
    "TV": "TV",
    "diam": "diam",
    "dom": "dom",
    "dim": "dim",
    "deg": "deg",
    "ker": "ker",
    "arg": "arg",
    "im": "im",
    "row": "row",
    "col": "col",
    "Wclean": "W_clean",
    "Lag": "Lag_3",
    "RMM": "R_MM",
    "lfloor": "floor(",
    "rfloor": ")",
    "lceil": "ceil(",
    "rceil": ")",
    "langle": "<",
    "rangle": ">",
    "le": "<=",
    "leq": "<=",
    "ge": ">=",
    "geq": ">=",
    "neq": "!=",
    "ne": "!=",
    "subseteq": "subset of",
    "subset": "subset of",
    "subsetneq": "strict subset of",
    "supseteq": "superset of",
    "supset": "superset of",
    "succeq": ">=",
    "preceq": "<=",
    "prec": "<",
    "gg": ">>",
    "ll": "<<",
    "approx": "~",
    "sim": "~",
    "asymp": "~",
    "cong": "~=",
    "propto": "proportional to",
    "equiv": "=",
    "to": "->",
    "rightarrow": "->",
    "xrightarrow": "->",
    "hookrightarrow": "->",
    "twoheadrightarrow": "->",
    "leftarrow": "<-",
    "gets": "<-",
    "downarrow": "->",
    "uparrow": "up",
    "rightharpoonup": "->",
    "mapsto": "->",
    "iff": "iff",
    "Longleftrightarrow": "iff",
    "implies": "implies",
    "leftrightarrow": "<->",
    "in": "in",
    "ni": "contains",
    "notin": "not in",
    "setminus": "minus",
    "times": "x",
    "otimes": "x",
    "rtimes": "x",
    "odot": "*",
    "circ": "o",
    "cdot": "*",
    "pm": "+/-",
    "mp": "-/+",
    "oplus": "XOR",
    "bigoplus": "XOR",
    "wedge": "AND",
    "bigwedge": "AND",
    "land": "AND",
    "vee": "OR",
    "bigvee": "OR",
    "lor": "OR",
    "neg": "NOT",
    "cap": "intersect",
    "bigcap": "intersect",
    "cup": "union",
    "bigcup": "union",
    "bigsqcup": "union",
    "sqcup": "union",
    "sum": "sum",
    "prod": "prod",
    "int": "integral",
    "partial": "d",
    "nabla": "grad",
    "prime": "'",
    "square": "",
    "min": "min",
    "max": "max",
    "sup": "sup",
    "inf": "inf",
    "liminf": "liminf",
    "limsup": "limsup",
    "lim": "lim",
    "log": "log",
    "ln": "ln",
    "exp": "exp",
    "arcsin": "arcsin",
    "cos": "cos",
    "sin": "sin",
    "bmod": "mod",
    "pmod": "mod",
    "dots": "...",
    "ldots": "...",
    "cdots": "...",
    "infty": "infinity",
    "varnothing": "empty",
    "emptyset": "empty",
    "bot": "bot",
    "top": "T",
    "perp": "perp",
    "parallel": "||",
    "nmid": "does not divide",
    "forall": "for all",
    "exists": "exists",
    "ell": "l",
    "alpha": "alpha",
    "beta": "beta",
    "gamma": "gamma",
    "Gamma": "Gamma",
    "delta": "delta",
    "Delta": "Delta",
    "varepsilon": "epsilon",
    "epsilon": "epsilon",
    "eta": "eta",
    "theta": "theta",
    "Theta": "Theta",
    "iota": "iota",
    "kappa": "kappa",
    "lambda": "lambda",
    "Lambda": "Lambda",
    "mu": "mu",
    "nu": "nu",
    "xi": "xi",
    "pi": "pi",
    "Pi": "Pi",
    "rho": "rho",
    "sigma": "sigma",
    "Sigma": "Sigma",
    "tau": "tau",
    "phi": "phi",
    "varphi": "phi",
    "Phi": "Phi",
    "chi": "chi",
    "psi": "psi",
    "Psi": "Psi",
    "omega": "omega",
    "Omega": "Omega",
    "Vert": "||",
    "mid": "|",
}

_STRUCTURED_MATH_RULES = [
    (r"\\xrightarrow(?:\[[^\]]*\])?\{[^{}]*\}", " -> "),
    (r"\\stackrel\{[^{}]*\}\{\\sim\}", " ~ "),
    (r"\\not\\subseteq(?![a-zA-Z])", " not subset of "),
    (r"\\not\\subset(?![a-zA-Z])", " not subset of "),
    (r"\\not\\equiv(?![a-zA-Z])", " != "),
    (r"\\not\\parallel(?![a-zA-Z])", " not || "),
    (r"\\(?:t|d)?frac\{([^{}]+)\}\{([^{}]+)\}", r" (\1)/(\2) "),
    (r"\\binom\{([^{}]+)\}\{([^{}]+)\}", r" C(\1,\2) "),
    (r"\\sqrt(?:\[[^\]]*\])?\{([^{}]+)\}", r" sqrt(\1) "),
    (r"\\(?:mathbb|mathcal|mathfrak|mathtt|mathrm|operatorname|text|texttt|mathbf|widehat|widetilde|overline|hat|check|bar|tilde|vec|mathrel)\{([^{}]*)\}", r" \1 "),
    (r"\\(?:vec|tilde|bar|hat|check)\s+([A-Za-z])", r" \1 "),
    (r"\\(?:big|Big|bigg|Bigg)[lr]?\||\\Big\|", " | "),
    (r"\\(?:big|Big|bigg|Bigg)[lr]?(?![a-zA-Z])", " "),
    (r"\\(?:left|right)(?![a-zA-Z])", " "),
    (r"\\(?:quad|qquad)(?![a-zA-Z])", " "),
    (r"\\[!;,:]", " "),
]


def _inline_math_to_text(expr: str) -> str:
    s = expr
    s = s.replace(r"\{", "\x00LB\x00").replace(r"\}", "\x00RB\x00")
    s = s.replace("||", " || ")
    for _ in range(4):
        prev = s
        for pat, rep in _STRUCTURED_MATH_RULES:
            s = re.sub(pat, rep, s)
        if s == prev:
            break
    # Single-pass replacement of every bare LaTeX command so adjacent macros never merge
    s = re.sub(
        r"\\([A-Za-z]+|1)(?![a-zA-Z])",
        lambda m: f" {MATH_CMD_MAP[m.group(1)]} " if m.group(1) in MATH_CMD_MAP else " ",
        s,
    )
    s = re.sub(r"\\[a-zA-Z0-9]+", " ", s)
    s = s.replace("{", "").replace("}", "")
    s = s.replace("\x00LB\x00", "{").replace("\x00RB\x00", "}")
    # Clean spacing around punctuation, delimiters, and sub/superscripts
    s = re.sub(r"\s+", " ", s).strip()
    s = re.sub(r"\s*([_^])\s*", r"\1", s)
    s = re.sub(r"\(\s+", "(", s)
    s = re.sub(r"\s+\)", ")", s)
    s = re.sub(r"\[\s+", "[", s)
    s = re.sub(r"\s+\]", "]", s)
    s = re.sub(r"\{\s+", "{", s)
    s = re.sub(r"\s+\}", "}", s)
    s = re.sub(r"\s+([,.;:?!])", r"\1", s)
    return s


def _build_label_map(tex: str) -> dict[str, str]:
    """Assign lightweight section/theorem numbers to labels so prose refs stay grammatical."""
    labels = {}
    sec = 0
    subsec = 0
    thm = 0
    eq = 0
    in_app = False
    for line in tex.splitlines():
        if re.search(r"\\appendix\b", line):
            in_app = True
            sec = 0
        if re.search(r"\\section\{", line):
            sec += 1
            subsec = 0
            thm = 0
            sec_str = chr(ord("A") + sec - 1) if in_app else str(sec)
            for m in re.finditer(r"\\label\{([^}]+)\}", line):
                labels[m.group(1)] = sec_str
        elif re.search(r"\\subsection\{", line):
            subsec += 1
            sec_str = chr(ord("A") + sec - 1) if in_app else str(sec)
            for m in re.finditer(r"\\label\{([^}]+)\}", line):
                labels[m.group(1)] = f"{sec_str}.{subsec}"
        elif re.search(r"\\begin\{(theorem|lemma|proposition|corollary|definition|remark)\}", line):
            thm += 1
            sec_str = chr(ord("A") + sec - 1) if in_app else str(sec)
            for m in re.finditer(r"\\label\{([^}]+)\}", line):
                labels[m.group(1)] = f"{sec_str}.{thm}"
        elif re.search(r"\\begin\{equation\}", line):
            eq += 1
            for m in re.finditer(r"\\label\{([^}]+)\}", line):
                labels[m.group(1)] = str(eq)
        else:
            for m in re.finditer(r"\\label\{([^}]+)\}", line):
                if m.group(1) not in labels:
                    eq += 1
                    labels[m.group(1)] = str(eq)
    return labels


def _clean_latex_fragment(body: str, label_map: dict[str, str]) -> str:
    body = re.sub(r"(?<!\\)%.*", "", body)
    # Remove layout/spacing directives cleanly before generic macro stripping
    body = re.sub(r"\\emergencystretch\s*=\s*[^\s]+", "", body)
    body = re.sub(r"\\setlength\{[^}]*\}\{[^}]*\}", "", body)
    body = re.sub(r"\\maketitle\b", "", body)
    body = re.sub(r"\\(?:noindent|medskip|smallskip|bigskip|raggedright|qedhere|allowbreak)\b", "", body)
    body = re.sub(r"\\begin\{tabular\}.*?\\end\{tabular\}", "\n\n", body, flags=re.S)
    body = re.sub(r"\\\[.*?\\\]", " ", body, flags=re.S)
    body = re.sub(
        r"\\begin\{(?:align\*?|equation\*?|gather\*?|gathered)\}.*?\\end\{(?:align\*?|equation\*?|gather\*?|gathered)\}",
        " ",
        body,
        flags=re.S,
    )
    body = re.sub(r"\\texorpdfstring\{[^}]*\}\{([^}]*)\}", r"\1", body)
    # Resolve refs and strip cites cleanly (including leading ~)
    body = re.sub(r"~?\\cite(?:\[[^\]]*\])?\{[^}]*\}", "", body)
    body = re.sub(r"\\label\{[^}]*\}", "", body)
    body = re.sub(r"\\eqref\{([^}]+)\}", lambda m: f"({label_map.get(m.group(1), '1')})", body)
    body = re.sub(r"\\ref\{([^}]+)\}", lambda m: label_map.get(m.group(1), "1"), body)
    # Strip LaTeX nonbreaking space ties BEFORE converting inline math (so math '~' from \approx/\sim survives)
    body = body.replace("~", " ")
    # Convert inline math to readable plain math text
    body = re.sub(r"\$([^$]+)\$", lambda m: _inline_math_to_text(m.group(1)), body)
    # Preserve section / paragraph / item structure with paragraph breaks
    body = re.sub(r"\\item\b\s*", "\n\n", body)
    body = re.sub(r"\\(?:section|subsection|paragraph)\*?\{([^}]*)\}", r"\n\n\1\n\n", body)
    body = re.sub(r"\\begin\{(?:abstract|quote|itemize|enumerate|center|proof|theorem|lemma|proposition|corollary|definition|remark)\}(?:\[[^\]]*\])?", "\n\n", body)
    body = re.sub(r"\\end\{(?:abstract|quote|itemize|enumerate|center|proof|theorem|lemma|proposition|corollary|definition|remark)\}", "\n\n", body)
    # Unwrap simple formatting macros (emph, textbf, texttt, etc.)
    for _ in range(3):
        body = re.sub(r"\\(?:emph|textbf|textit|texttt|textrm|mathrm)\{([^{}]*)\}", r"\1", body)
    # Accents and escaped punctuation
    body = body.replace(r"\'e", "e").replace(r"\'a", "a").replace(r"\'c", "c").replace(r"\"u", "u").replace(r"\"o", "o").replace(r"\`e", "e").replace(r"\v{C}", "C").replace(r"\v{c}", "c")
    body = body.replace(r"\%", "%").replace(r"\&", "&").replace(r"\#", "#").replace(r"\_", "_")
    body = body.replace(r".\ ", ". ").replace(r"\\", "\n")
    body = re.sub(r"\\[a-zA-Z]+\*?(?:\[[^\]]*\])?(?:\{([^{}]*)\})?", lambda g: g.group(1) or " ", body)
    body = body.replace("``", '"').replace("''", '"').replace("--", "-")
    body = re.sub(r"[{}]", "", body)
    # Clean each paragraph while preserving paragraph breaks!
    paras = []
    for raw_p in re.split(r"\n\s*\n", body):
        p = re.sub(r"\s+", " ", raw_p).strip()
        p = re.sub(r"\s+([,.;:?!\)])", r"\1", p)
        p = re.sub(r"(\()\s+", r"\1", p)
        if p:
            paras.append(p)
    return "\n\n".join(paras)


def strip_latex_to_prose(tex: str) -> str:
    """Extract clean, paragraph-preserving readable body prose for Pangram."""
    label_map = _build_label_map(tex)
    m = re.search(r"\\begin\{document\}(.*)\\end\{document\}", tex, re.S)
    body = m.group(1) if m else tex
    body = re.sub(r"\\begin\{thebibliography\}.*", "", body, flags=re.S)
    return _clean_latex_fragment(body, label_map)


def strip_latex_narrative_only(tex: str) -> str:
    """Extract only Abstract, Introduction/Related Work, Open Problems, and Acknowledgments."""
    label_map = _build_label_map(tex)
    m = re.search(r"\\begin\{document\}(.*)\\end\{document\}", tex, re.S)
    body = m.group(1) if m else tex
    body = re.sub(r"\\begin\{thebibliography\}.*", "", body, flags=re.S)
    body = re.sub(r"\\appendix\b.*", "", body, flags=re.S)
    chunks = []
    abs_m = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", body, flags=re.S)
    if abs_m:
        chunks.append("Abstract\n\n" + abs_m.group(1))
    # Capture \section{Introduction} up to the next \section{
    intro_m = re.search(r"(\\section\{Introduction\}.*?)(?=\\section\{)", body, flags=re.S)
    if intro_m:
        chunks.append(intro_m.group(1))
    # Capture \section{Open Problems} through end of main body (before bibliography/appendix)
    open_m = re.search(r"(\\section\{Open Problems\}.*)", body, flags=re.S)
    if open_m:
        chunks.append(open_m.group(1))
    return _clean_latex_fragment("\n\n".join(chunks), label_map)


def chunk_paragraphs(prose: str, max_words: int = 1800) -> list[str]:
    """Split prose into <= max_words chunks while preserving paragraph breaks."""
    paras = [p for p in prose.split("\n\n") if p.strip()]
    chunks: list[str] = []
    cur: list[str] = []
    cur_words = 0
    for p in paras:
        pw = len(p.split())
        if cur and cur_words + pw > max_words:
            chunks.append("\n\n".join(cur))
            cur = [p]
            cur_words = pw
        else:
            cur.append(p)
            cur_words += pw
    if cur:
        chunks.append("\n\n".join(cur))
    return chunks or [""]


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

    # Package / custom macro sanity checks (catches Tectonic failures like missing mathrsfs or \OR/\AND)
    if r"\mathscr" in text and "mathrsfs" not in text:
        errs.append(f"{name}: uses \\mathscr without \\usepackage{{mathrsfs}}")
    for mac in ("\\OR", "\\AND"):
        if re.search(re.escape(mac) + r"\b", text) and not re.search(
            r"\\(?:newcommand|providecommand)\{" + re.escape(mac) + r"\}", text
        ):
            errs.append(f"{name}: uses {mac} without defining it")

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
    internal_leaks = re.findall(r"ag/\d+|AG-\d+|astra/codex-outputs|Astra-pebble|AGPebble|AGRenyi|hostile cross-audit", text)
    if internal_leaks:
        errs.append(f"{name}: internal archive references left in arXiv text: {internal_leaks[:5]}")

    words = len(strip_latex_to_prose(raw).split())
    print(f"[LINT] {name}: {len(lines)} lines, ~{words} prose words, {len(labels)} labels, {len(refs)} refs, {len(bibs)} bibitems, AI-tells={tells}")
    return errs


def export_pangram_text(path: str, out_dir: str, chunk_words: int = 1800) -> None:
    os.makedirs(out_dir, exist_ok=True)
    stem = os.path.splitext(os.path.basename(path))[0]
    # Remove any stale part files for this stem before exporting
    for old in glob.glob(os.path.join(out_dir, f"{stem}.part*of*.txt")):
        os.remove(old)
    with open(path, "r", encoding="utf-8") as f:
        raw = f.read()
    prose = strip_latex_to_prose(raw)
    narrative = strip_latex_narrative_only(raw)
    full_path = os.path.join(out_dir, f"{stem}.txt")
    narr_path = os.path.join(out_dir, f"{stem}.narrative.txt")
    with open(full_path, "w", encoding="utf-8") as f:
        f.write(prose + "\n")
    with open(narr_path, "w", encoding="utf-8") as f:
        f.write(narrative + "\n")
    chunks = chunk_paragraphs(prose, max_words=chunk_words)
    n_chunks = len(chunks)
    for c, chunk in enumerate(chunks):
        chunk_path = os.path.join(out_dir, f"{stem}.part{c + 1}of{n_chunks}.txt")
        with open(chunk_path, "w", encoding="utf-8") as f:
            f.write(chunk + "\n")
    print(
        f"[EXPORT] {stem}: {len(prose.split())} words ({len(narrative.split())} narrative words) "
        f"-> {full_path} + .narrative.txt + {n_chunks} paragraph-preserved chunks"
    )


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
    ap.add_argument("--export-pangram", action="store_true", help="Export clean prose, narrative-only .txt & <=1,800-word chunks")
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
