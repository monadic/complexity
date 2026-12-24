# `monadic/complexity` · Preprints & Reproducible Verification Suites

Private research repository containing four standalone arXiv-ready LaTeX manuscripts, Pangram-ready stripped prose exports, self-contained Python 3 verification suites (zero external dependencies), Lean 4 formalization modules, and technical research reports.

## Manuscripts (`papers/`)

| Paper | Target arXiv | LaTeX Source | Summary |
|---|---|---|---|
| **Paper 1** | `cs.DS`, `cs.CC`, `math.CO` | [`paper1-certainty-vs-approximation-trees.tex`](papers/paper1-certainty-vs-approximation-trees.tex) | Certainty vs. approximation on balanced alternating trees under hard query deadlines (minimum-rank priority, tilted-variance leading-log equivalence, myopic MI vs. lookahead). |
| **Paper 2** | `cs.CC`, `cs.DS` | [`paper2-order-dissipation-and-hard-deadline-cliffs.tex`](papers/paper2-order-dissipation-and-hard-deadline-cliffs.tex) | Discovery-order dissipation and tight expected-work vs. hard-cap certainty cliffs in adaptive mixed-test queries (with Lean 4 dual-quotient counting module). |
| **Paper 3** | `cs.IT`, `math.CO`, `cs.CC` | [`paper3-renyi-entropy-phase-transition.tex`](papers/paper3-renyi-entropy-phase-transition.tex) | Exact discontinuous Rényi entropy phase transition at $\alpha_c=1$ across rearranged perspectives, exact 3-class critical-window variational formula $V_{k,c}(\lambda)$ (full Appendix A), and exact $m=2$ closed form. |
| **Paper 4** | `cs.CC`, `cs.DS` | [`paper4-structural-vs-semantic-certainty-bounded-state.tex`](papers/paper4-structural-vs-semantic-certainty-bounded-state.tex) | Structural short-circuiting black pebbling vs. order-free bounded-state semantic certainty ($\mathbb{Z}/4\mathbb{Z}[X]$ $O(n\log n\log\log n)$-gate Hankel reduction + Schur-complement / Edmonds matroid-intersection $O(N)$-gate $\mathbb{F}_q$-DAG calibration). |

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
