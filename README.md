# `monadic/complexity` · Preprints & Reproducible Verification Suites

Private research repository containing four standalone arXiv-ready LaTeX manuscripts, Pangram-ready stripped prose exports, self-contained Python 3 verification suites (zero external dependencies), Lean 4 formalization modules, and technical research reports.

## Manuscripts (`papers/`)

| Paper | Target arXiv | LaTeX Source | Summary |
|---|---|---|---|
| **Paper 1** | `cs.DS`, `cs.CC`, `math.CO` | [`paper1-certainty-vs-approximation-trees.tex`](papers/paper1-certainty-vs-approximation-trees.tex) | Certainty vs. approximation on balanced alternating trees under hard query deadlines (minimum-rank priority, tilted-variance leading-log equivalence, myopic MI vs. lookahead). |
| **Paper 2** | `cs.CC`, `cs.DS` | [`paper2-order-dissipation-and-hard-deadline-cliffs.tex`](papers/paper2-order-dissipation-and-hard-deadline-cliffs.tex) | Discovery-order dissipation and tight expected-work vs. hard-cap certainty cliffs in adaptive mixed-test queries (with Lean 4 dual-quotient counting module). |
| **Paper 3** | `cs.IT`, `math.CO`, `cs.CC` | [`paper3-renyi-entropy-phase-transition.tex`](papers/paper3-renyi-entropy-phase-transition.tex) | Exact discontinuous Rényi entropy phase transition at $\alpha_c=1$ across rearranged perspectives, exact 3-class critical-window variational formula $V_{k,c}(\lambda)$ (full Appendix A), and exact $m=2$ closed form. |
| **Paper 4** | `cs.CC`, `cs.DS` | [`paper4-structural-vs-semantic-certainty-bounded-state.tex`](papers/paper4-structural-vs-semantic-certainty-bounded-state.tex) | Structural short-circuiting black pebbling vs. order-free bounded-state semantic certainty ($\mathbb{Z}/4\mathbb{Z}[X]$ $O(n\log n\log\log n)$-gate Hankel reduction + Schur-complement binomial-CDF / CRVW–Cohen–MDS $O(N)$-gate $\mathbb{F}_q$-DAG calibration up to $T=\lfloor(1/2-\varepsilon)n\log_2(n/S)\rfloor$ symbol probes). |

## Phase 2 Research Reports (`reports/`)

In addition to Papers 1–4, `reports/` and `verification/python/` include three newly completed Phase 2 research tracks (all self-contained, zero external dependencies, awaiting independent cross-audit):

- **`UNRESTRICTED_SPLITTING_REPORT.md` + `verify_unrestricted_splitting.py`** (Paper 1 Open Problem #1): Universal Max-Partner Priority settling exact 2D-slice $\mathrm{OPT}_U=\mathrm{DFS}$ for all depth-3 $(f_1,2,f_3)$ and depth-4 $(f_1,f_2,2,f_4)$ both-children verdicts; exact 12L/16L min-rank shattering threshold ($p^3(1-p)$ gap); 0 counterexamples across 44 balanced trees (22,740 slices), full 32L $\mathcal{T}_5$, and 64L $\mathcal{T}_6$ 4-grandchild / 8-great-grandchild probes.
- **`EXPLICIT_SHANNON_LAYOUTS_REPORT.md` + `verify_explicit_shannon_layouts.py`** (Paper 3 Open Problem #1): First unconditional explicit $O(\log N)$-space 2-layout bounds $>2$ and growing-entropy bound $H_1(U)+H_1(V)\ge(\frac{1}{2}-o(1))\log_2 m$ via 2-transitive $\mathrm{PSL}_2(\mathbb{F}_q)$ LPS pair-graphs (reaching $(1-o(1))\log_2 N$); signed-Ramanujan $m=3$ barrier; refutation of all 3 direct-product tensorization architectures; constant-$k$ $(k-2\sqrt{k}+O(1))m$ layouts (sharpening $6/11\to 0.5458$); exact $m+1$ matroid bound against affine/Fourier-sparse/junta adversaries.
- **`CATALYTIC_ALGEBRAIC_PEBBLING_REPORT.md` + `verify_catalytic_algebraic_pebbling.py`** (Direction B Wave 1): Zero-oracle reversible catalytic register machines (`CatLin`, `CatReg`) over $\mathbb{F}_q$; exact width thresholds ($w=3$ in $\mathrm{char}=2$, $w=2$ in $\mathrm{char}\neq 2$); zero-oracle catalytic Borodin–Cook surviving $c=\infty$; exact $s=1, c=\infty$ `MAC` penalty $T_{\mathrm{MAC}}(x_1 x_2)\ge 3$ (tight via 3-point Lagrange over $|\mathbb{F}|\ge 3$, $4$ over $\mathbb{F}_2$); and Bayesian/hard-deadline catalytic tradeoffs.

## One-Command Verification

Requires Python 3 (standard library only, no third-party packages):

```bash
python3 -B verify_all.py
```

This runs every Python verification suite under `verification/python/` AND runs the strict LaTeX/AI-tell hygiene linter across all manuscripts under `papers/`.

## Pangram Labs AI-Detection (`papers/pangram-ready/`)

Clean math-stripped prose exports and free-tier `<=1,800`-word chunks are pre-generated in `papers/pangram-ready/`. To re-export or run via the Pangram Labs developer API (`pangram-sdk`):

```bash
python3 -B papers/prose_hygiene_and_pangram.py --export-pangram
# With API key (pip install pangram-sdk):
export PANGRAM_API_KEY="<your-key>"
python3 -B papers/prose_hygiene_and_pangram.py --pangram
```

## Lean 4 Formalization Modules (`verification/lean/`)

- `AvoidanceCount.lean` — binary dual-quotient counting lemma (`covered_uT_bound`, `dual_closure_injection`, `dual_closure_sum_cor`) used in Paper 2 Lemma 2.1.
- `AutomatonCounterexample.lean` — canonical filtration and stopping-time $1/8$ violation lemma (`canonical_filtration`, `stopping_time_violation_eighth`) used in Paper 2 Section 3.
