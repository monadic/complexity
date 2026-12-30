# Paper 2 · Discovery-Order Dissipation and Tight Hard-Deadline Certainty Cliffs in Adaptive Mixed-Test Queries

**Author:** Alexis Richardson, ConfigHub Inc. (`github.com/monadic/complexity`), with AI research assistance from Gemini Neon, ChatGPT Astra, and Claude Fable (December 2026)  
**Target arXiv Categories:** `cs.CC`, `cs.DS`  
**arXiv LaTeX Source:** [`paper2-order-dissipation-and-hard-deadline-cliffs.tex`](paper2-order-dissipation-and-hard-deadline-cliffs.tex) · **PDF:** [`paper2-order-dissipation-and-hard-deadline-cliffs.pdf`](https://monadic.github.io/complexity/pdfs/paper2-order-dissipation-and-hard-deadline-cliffs.pdf)

---

## 1. The New Idea in Plain English

Suppose a solver tries to certify a hidden fact using adaptive linear-plus-nonlinear mixed queries $Z_i = c_i \oplus \langle U_i, V_i\rangle$ against a public deterministic note $Y=Y(U)$, with unlimited workspace and private coins. Even when the *information* required to certify the answer is already fixed in principle, must the solver pay extra query work purely because it does not know **which order** to discover the hidden components in? And how sharply does certification collapse when an *expected-work* query budget is tightened into a *per-instance hard deadline*?

Paper 2 isolates both phenomena quantitatively in the adaptive mixed-test query model:
- **Discovery-Order Dissipation:** On a compact linear-form note encoding a hidden $m$-gadget automaton walk, hiding the discovery order inflates exact zero-false-positive query cost by $\Theta(S\log S)$ at linear block length $a=S$ (and $\Omega(S\log\log S)$ at polylogarithmic block length $a=\lceil(\log S)^p\rceil$).
- **Expected-Work vs. Hard-Deadline Cliff:** At budget $B = R(A+(1-\eta)D)\pm CRm$, an algorithm allowed *expected* work $\mathbb{E}[t\mid Y=y]\le B$ achieves true-positive certification probability tending to $1$, whereas imposing the identical budget as a *hard per-instance cap* $t\le B$ drops the zero-false-positive true-positive rate exponentially to $2^{-\Theta(Rm^\eta)}$.

---

## 2. Headline Results (Compared to Prior Work)

Extending information-theoretic query lower bounds and decision-tree fluctuation arguments to adaptive mixed affine/nonlinear tests with arbitrary public notes $Y(U)$ and unlimited workspace, Paper 2 proves three core results:

| Paper Result | Core Statement | Quantitative Highlight |
|---|---|---|
| **Zero-False-Positive Fluctuation Inequalities (Lem. 2.1; Thm. 2.2)** | $\mathbb{E}[t\mid E,Y=y]\ge \mathbb{E}[J_y\mid E,Y=y]-\log_2(1/p_y)-S\log_2(3/2)$, with an ordered refinement on $E'=E\cap\{U\in\mathcal{C}(\vec B)\}$. | Proved via the dual-quotient realizable-set bound $\sum_{T\in\mathcal{T}(H)} 2^{p_T-\rho}\le (3/2)^S$ (mechanized in Lean 4) and independent primed resampling $\mu'$. |
| **Discovery-Order Dissipation (Thm. 3.1)** | On the $R$-round hidden-$m$-gadget automaton note, $Q_\alpha - J_\alpha = \beta RD + O(Rm)$ for fixed $\beta=2\alpha-1>0$. | Attains $\Theta(S\log S)$ at $a=S$ and $\Omega_{p,\beta}(S\log\log S)$ at $a=\lceil(\log S)^p\rceil$ ($R=\lceil 16\log_2 m\rceil$). |
| **Tight Expected-Work vs. Hard-Deadline Cliff (Thm. 4.3)** | At $B = R(A+(1-\eta)D)\pm CRm$ ($\eta\in(0,1]$), conditional expected work $\mathbb{E}[t\mid Y=y]\le B$ achieves zero-FP true-positive rate $1-o(1)$, whereas a hard cap $t\le B$ drops it to $2^{-\Theta(Rm^\eta)}$. | Two-sided advantage $\gamma$ drops to $2^{-\Theta(1+RD/a)}$ ($-\log_2\gamma\sim\eta RD/a$), and $R=1$ accuracy is bounded by $3/4+2^{-\Omega(m^\eta)}$. |

---

## 3. Why It Works (Conceptual Mechanism)

1. **Dual-Quotient Avoidance Counting:** Whenever an adaptive query selects a row outside the linear span of earlier rows and logical masks, it yields a fresh fair reply even conditioned on the logical bits. Processing the binary realization choices sequentially in the dual quotient space $H_T^*$ deletes forbidden branches so every surviving two-way branch adds a dimension, proving $N_T\le 2^{p_T}$ and bounding the weighted partition function above by $(3/2)^S$.
2. **Run-Number Reconstruction vs. Interleaving:** In the hidden-order automaton game, the run number of each gadget together with first-touch times within each run suffices to reconstruct a compatible hidden order. Few order violations restrict the solver to a small set of compatible permutations; many violations expose disjoint fresh pairs whose replies make a sound low-budget certificate exponentially unlikely even when the solver interleaves copies.
3. **Tail-Cost Concentration:** Under expected work, a solver can gamble on an order and pay a large tail cost only on rare wrong guesses; under a hard cap $t\le B$, that tail is truncated completely, turning a smooth average-case gamble into an exponential certainty cliff.

---

## 4. Scope and Open Questions

- **Scope:** Bounds hold unconditionally in the adaptive mixed-test query model (arbitrary nonlinear $f_s(U)$ plus affine $\ell_s(V,c)$, private coins, unlimited workspace) with public deterministic note $Y=Y(U)$.
- **Open Questions:**
  1. **Non-oracle realizations:** Can discovery-order dissipation (Theorem 3.1) or the tight expected-work versus hard-cap transition (Theorem 4.3) be realized in an explicit non-oracle model such as bounded-pass streaming or algebraic branching programs?
  2. **Sharp constants in the hard-cap exponent:** Tighten the leading constant in $-\log_2(\Pr[\mathrm{YES}\mid F=1,Y=y]) = \Theta(Rm^\eta)$ at $t\le B$ by sharpening the factor-$3$ maximal path-matching bound of Lemma 4.2.

---

## 5. Executable & Formal Verification (PDF, Python, Pure Lean 4)

- **Manuscript & PDF:** [`paper2-order-dissipation-and-hard-deadline-cliffs.tex`](paper2-order-dissipation-and-hard-deadline-cliffs.tex) (compiled cleanly via Tectonic to `paper2-order-dissipation-and-hard-deadline-cliffs.pdf`).
- **Python 3 Verification Suites (stdlib only, `python3 -B`):**
  - `verify_bayesian_pebble_games.py` and `verify_track1_track2_extensions.py`: finite controls, exact rational checks, and automaton witness verifications.
- **Pure Lean 4.37.1 Mechanization (zero Mathlib, zero `sorry`, standard Lean core axioms only):**
  - `AvoidanceCount.lean` (`2,680` lines, `118` theorems and lemmas): fully parametric proofs of `duality_perp_perp`, `spanCard_eq_pow_dim`, `perpCard_eq_pow`, `avoidance_count_le`, `covered_uT_bound`, `BVec_card_le_dim`, `dual_closure_injection`, `dual_closure_sum_bound`, `dual_closure_sum_cor`, and `dual_closure_weighted_bound`.
  - `AutomatonCounterexample.lean` (`1,047` lines, `44` theorems and lemmas): parametric `canonical_filtration` and `automaton_families_distinct`, plus finite witnesses `gadget_symm`, `gadget_balanced`, `gadget_bias_profile`, `gadget_two_3certs`, `stopping_time_violation_eighth` (exact $32/256=1/8$), and the $[7,4]$ Hamming code refutation (`hamming7_all_5subsets_covered`, `hamming7_weight2_gt_pow4`, `hamming7_refutation_witness`).
