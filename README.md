# `monadic/complexity` · Preprints & Reproducible Verification Suites

Private research repository containing four standalone arXiv-ready LaTeX manuscripts (each with a transparent AI-assistance disclosure and a terse facts-only author rewrite outline), Pangram-ready stripped prose exports, self-contained Python 3 verification suites (zero external dependencies), C++17 large-scale tree drivers, Lean 4 formalization modules, and cross-audited technical research reports.

## Manuscripts (`papers/`)

| Paper | Target arXiv | LaTeX Source | Rewrite Outline | Summary |
|---|---|---|---|---|
| **Paper 1** | `cs.DS`, `cs.CC`, `math.CO` | [`paper1-certainty-vs-approximation-trees.tex`](papers/paper1-certainty-vs-approximation-trees.tex) | [`paper1-outline.md`](papers/rewrite-outlines/paper1-outline.md) | Certainty vs. approximation on balanced alternating trees under hard query deadlines (minimum-rank priority, unrestricted max-partner priority Thm 5.3 + 8/12/16-leaf shattering Prop 5.4, tilted-variance leading-log equivalence, myopic MI vs. lookahead). |
| **Paper 2** | `cs.CC`, `cs.DS` | [`paper2-order-dissipation-and-hard-deadline-cliffs.tex`](papers/paper2-order-dissipation-and-hard-deadline-cliffs.tex) | [`paper2-outline.md`](papers/rewrite-outlines/paper2-outline.md) | Discovery-order dissipation and tight expected-work vs. hard-cap certainty cliffs in adaptive mixed-test queries (with Lean 4 dual-quotient counting module). |
| **Paper 3** | `cs.IT`, `math.CO`, `cs.CC` | [`paper3-renyi-entropy-phase-transition.tex`](papers/paper3-renyi-entropy-phase-transition.tex) | [`paper3-outline.md`](papers/rewrite-outlines/paper3-outline.md) | Exact discontinuous Rényi entropy phase transition at $\alpha_c=1$ across rearranged perspectives, exact 3-class critical-window variational formula $V_{k,c}(\lambda)$ (full Appendix A), and exact $m=2$ closed form. |
| **Paper 4** | `cs.CC`, `cs.DS` | [`paper4-structural-vs-semantic-certainty-bounded-state.tex`](papers/paper4-structural-vs-semantic-certainty-bounded-state.tex) | [`paper4-outline.md`](papers/rewrite-outlines/paper4-outline.md) | Structural short-circuiting black pebbling vs. order-free bounded-state semantic certainty (explicit `MPebble` conventions, 2-pebble 16/16 exact predictor on `Cyclic-Butterfly-4`, $\mathbb{Z}/4\mathbb{Z}[X]$ $O(n\log n\log\log n)$-gate Hankel reduction, and Schur-complement binomial-CDF / CRVW–Cohen–MDS $O(N)$-gate $\mathbb{F}_q$-DAG calibration up to $T=\lfloor(1/2-\varepsilon)n\log_2(n/S)\rfloor$ symbol probes). |

## Cross-Audited Phase 2 Research Reports (`reports/`)

In addition to Papers 1–4, `reports/` and `verification/python/` include three cross-audited and Round-3 repaired Phase 2 research tracks (all self-contained, zero external dependencies):

- **`UNRESTRICTED_SPLITTING_REPORT.md` + `verify_unrestricted_splitting.py`** (Paper 1 Open Problem #1 — core U2/U3 results now folded into Paper 1!): Universal Max-Partner Priority settling exact 2D-slice $\mathrm{OPT}_U=\mathrm{DFS}$ (YES/NO/BOTH on arbitrary unbalanced states) for all depth-3 $(f_1,2,f_3)$ and depth-4 $(f_1,f_2,2,f_4)$ both-children verdicts; exact 8L tie-break ($p^2(1-p)$) and 12L/16L min-rank shattering thresholds ($p^3(1-p)$ gap); 0 counterexamples across 44+ balanced trees, full 32L $\mathcal{T}_5$, and 64L $\mathcal{T}_6$ 4-block / 8-block probes.
- **`EXPLICIT_SHANNON_LAYOUTS_REPORT.md` + `verify_explicit_shannon_layouts.py`** (Paper 3 Open Problem #1): Unconditional explicit $O(\log N)$-space 2-layout bounds $>2$ and growing-entropy bound $H_1(U)+H_1(V)\ge(1-o(1))\log_2\min(\sqrt{m}, N)$ uniformly for all large even $N$ and growing $m\le N^2$ via $\mathrm{PGL}_2(\mathbb{F}_q)$ LPS pair-graphs (both Legendre symbols, single-norm coupling proof); signed-Ramanujan $m=3$ barrier; refutation of all 3 direct-product architectures; constant-$k$ $(k-\lceil 2\sqrt{k}\rceil+1)m$ layouts (sharpening $k=3$ to $t_{**}=(15-\sqrt{113})/8\approx 0.5462318$ and all odd $k=1+2r_0$); exact $m+1$ matroid bound against affine functions (and $\Omega(\eta^2 m)$ for Fourier-correlated / juntas).
- **`CATALYTIC_ALGEBRAIC_PEBBLING_REPORT.md` + `verify_catalytic_algebraic_pebbling.py`** (Direction B Wave 1): Zero-oracle reversible catalytic register machines (`CatLin`, `CatReg`) over $\mathbb{F}_q$; exact width thresholds ($w=3$ in $\mathrm{char}=2$, $w=2$ in $\mathrm{char}\neq 2$) + faster 32-step ($O(N^{\log_4 12})$) width-3 product tree; exact broadcast-read snapshot optimum $T_{\mathrm{read}}^*=n+\lfloor(n-1)/s\rfloor(n-s)$ + adaptive catalytic Borodin–Cook uniform in finite $c$; exact formal $\mathrm{IP}_r$ `MAC` theorem via quadratic-part polar transport ($r+2$ for $c\ge 2$, except $r+3$ over $\mathbb{F}_2$ for odd $r$; $2r+2$ for $c=1, \mathrm{char}\neq 2$); post-pass Bayesian MI cap $s\log_2 q$ (with online refutation documented) and exact 12-step formal+functional threshold for $A_4$ over $\mathbb{F}_5$.

## One-Command Verification

Requires Python 3 (standard library only, no third-party packages):

```bash
python3 -B verify_all.py
```

This runs every Python verification suite under `verification/python/` AND runs the strict LaTeX/AI-tell hygiene linter across all manuscripts under `papers/`. For the large-scale 32-leaf and 64-leaf Paper 1 Bellman tables, see `verification/cpp/README.md`.

## Pangram Labs AI-Detection & Rewrite Outlines (`papers/pangram-ready/`, `papers/rewrite-outlines/`)

Readable inline-math-converted prose exports, narrative-only excerpts (`*.narrative.txt`), and paragraph-preserved `<=1,800`-word chunks are pre-generated in `papers/pangram-ready/`. Terse facts-only author rewrite outlines (zero drafted prose) live in `papers/rewrite-outlines/`. To re-export or run via the Pangram Labs developer API (`pangram-sdk`):

```bash
python3 -B papers/prose_hygiene_and_pangram.py --export-pangram
# With API key (pip install pangram-sdk):
export PANGRAM_API_KEY="<your-key>"
python3 -B papers/prose_hygiene_and_pangram.py --pangram
```

## Lean 4 Formalization Modules (`verification/lean/`)

- `AvoidanceCount.lean` — binary dual-quotient counting lemma (`covered_uT_bound`, `dual_closure_injection`, `dual_closure_sum_cor`) used in Paper 2 Lemma 2.1.
- `AutomatonCounterexample.lean` — canonical filtration and stopping-time $1/8$ violation lemma (`canonical_filtration`, `stopping_time_violation_eighth`) used in Paper 2 Section 3.
