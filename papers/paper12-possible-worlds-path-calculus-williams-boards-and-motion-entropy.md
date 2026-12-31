# Paper 12 · Compositional Possible-Worlds Path Calculus, Williams-Board Trees, Forward Meetings, and Motion-Entropy Blocker Conservation

**Author:** Alexis Richardson, ConfigHub Inc. (`github.com/monadic/complexity`), with AI research assistance from Gemini Neon, ChatGPT Astra, and Claude Fable (December 2026)  
**Target arXiv Categories:** `cs.CC`, `cs.DS`, `cs.IT`, `math.CO`  
**arXiv LaTeX Source:** [`paper12-possible-worlds-path-calculus-williams-boards-and-motion-entropy.tex`](paper12-possible-worlds-path-calculus-williams-boards-and-motion-entropy.tex) · **PDF:** [`paper12-possible-worlds-path-calculus-williams-boards-and-motion-entropy.pdf`](https://monadic.github.io/complexity/pdfs/paper12-possible-worlds-path-calculus-williams-boards-and-motion-entropy.pdf)

---

## 1. The New Idea in Plain English

At any moment during a run, many different inputs still look identical to a machine's past reads, yet they demand opposite future verdicts. Can the geometry of these surviving **possible input worlds** force every deterministic multitape machine to perform many layers of costly physical reconciliation? Paper 12 asks whether that reconciliation cost remains unavoidable even after minimizing over *every* possible implementation of the same task.

To answer this, Paper 12 builds an associative path calculus for deterministic execution fragments ($P_{AC} = P_{AB}\circ P_{BC}$). It proves five sharp structural laws, each paired with an explicit control showing exactly where the law stops:

1. **Path Calculus and Long-Return Geometry:** A single one-free-return profile $\Lambda(\pi)$ characterizes both $\mathrm{DSPACE}(s)$ and $\mathrm{P}$. Granting a *second* free return collapses the long-return charge $F_r \equiv 0$ for every machine.
2. **Bayesian Cylinders, Single-Bank Replay, and Head Hierarchy:** Per-book cylinder concentration and positive semidefinite (PSD) covariance laws pair with Watanabe total-correlation identities and single-bank catalytic replay. The same framework yields one explicit language with exact optimal time $\Theta_h(n^{1+1/(h+2)})$ at $\sqrt{n}$ space for every head count $h$.
3. **Recursive Call Trees (Williams Boards) and Torus Networks:** Building on Ryan Williams's 2025 simulation architecture and Cook-Mertz (2024), one global refundable allowance counter replays mutually recursive call trees in $O_M(R(x))$ space. On the diagonal judge $J_a$, this forces balanced call-tree lower bounds of $(n^{2a}/\log n)^k$ (narrow) and $n^{ak}$ (wide messages), alongside exact traffic laws on weighted trees and bounded-treewidth networks.
4. **Forward Meetings and Span-Time Coarea:** Doubled-graph Menger thinning proves $k/2 \le p \le k$ and high-probability $TB = \Omega_M(n^2)$ span-time tradeoffs. In contrast, an explicit 7-sweep expander solver rules out superlinear time lower bounds from unsigned cut capacity alone.
5. **Unrestricted Motion-Entropy Blocker Conservation:** Even with **zero time or space cap**, head-motion entropy $H(\Sigma)$ and prescribed-meeting blockers $K$ obey $(H(\Sigma) + c_M(\mathbb{E}K + 1))(\mathbb{E}K + 1) \ge m/2$ across $L$ recursive levels. Two linear-time solvers for $F^{(2)}$ then pinpoint the exact missing bridge for superlinear multitape time lower bounds: a separate *travel-per-blocker* amplification law.

---

## 2. Headline Results (Compared to Prior Work)

Building on Williams (2025), Cook-Mertz (2024), Beame-Vee (2002), Buhrman-Cleve-Koucký-Loff-Speelman (2014), and Menger's duality:

| Paper Result | Core Statement | Tight Controls & Structural Boundaries |
|---|---|---|
| **Path Calculus, Long Returns, & Multi-Stretch Cliffs (Sec. 2: Thms. 2.4-2.8; Props. 2.2, 2.6, 2.9)** | Associative fragment algebra $P_{AC}=P_{AB}\circ P_{BC}$: $\Lambda(\pi)=\min_{r\ge 1}(r+\sqrt{F_r\log_2(F_r+2)})$ characterizes $\mathrm{DSPACE}(s)$ and polynomial $F_{\lceil C\log_2(n+2)\rceil}$ characterizes $\mathrm{P}$. On diagonal judge $J_a$, $F_{\lceil\delta_M n^a\rceil}\ge c_M n^{2a}/\log_2 n$. On a planar Cauchy grid of arity $p$, post-hoc adaptive partition memory jumps from $\Theta_{p,\varepsilon}(b\sqrt{m})$ ($r<p$) to $\Theta_p(b)$ / $\Theta_p(\log b)$ ($r\ge p$), giving physical time $\Theta(nbK/S)$ ($\Theta(n^{5/4})$ at $\sqrt{n}$ space). | A second free return collapses $F_r\equiv 0$ via a 3-visit retained-row relay; local single-coordinate return erasure fails via a $(2j+1)$ copy majority TM and blind sweeps; a single-head shared-base counterexample visits $\Theta(N^2)$ divergent views in $\le 6$ moves/view and $O(N)$ wear. |
| **Bayesian Cylinders, Single-Bank Replay, & Head Hierarchy (Sec. 3: Thms. 3.1-3.4, 3.6; Prop. 3.5)** | Per-book concentration $\lvert b_t\rvert \le \min(1,2^{B_t-E})$, PSD covariance $0\preceq G\preceq\Sigma$, $\frac{p}{1-p}\Delta\Delta^\top\preceq\Sigma$, and Watanabe TC identity. One $\mathbb{F}_{Q^2}$ catalytic bank yields $O(C+g+((m+1)^2 v^2 g)^{1/3})$ sparse-clock replay and $O(C+(e+1)^{2/3}g)$ error replay. Hidden-fresh causal replay forces $m^\circ=\Omega_M(n^a/\log n)$ on $J_a$. One explicit total language achieves exact optimal time $\Theta_h(n^{1+1/(h+2)})$ at $\Theta(\sqrt{n})$ space for every head count $h\ge 1$. | Sharp at $f=2$ via $(Z_1,Z_2,Z_1 Z_2)$; causal reachable-action replay collapses under one free effective return via a 3-role 3-tape relay; 2-cut witness shows joint $H_\infty(Z_1,Z_2)=E$ need not force marginal $H_\infty(Z_j)\ge 1$. |
| **Williams-Board Call Trees, Torus Networks, & Episodes (Sec. 4: Thms. 4.1-4.2, 4.4-4.6; Rem. 4.3)** | Refundable global allowance counter $\mathrm{rem}$ replays recursive call trees (*Williams boards*) in $O_M(R(x))$ space, forcing balanced depth $k$ lower bounds $\Omega((n^{2a}/\log n)^k)$ (narrow) and $\Omega(n^{ak})$ (wide-message, $k>K/a$) on $J_a$. On the 2D torus shear expander (injective 1 bit/site), expected weighted tree traffic is $\Theta(\sum\ell_e(1+s_e/w))$ and bounded-treewidth traffic is $\Theta_\Delta(n+nD/(w+L))$ when $L\le\sqrt{wD}$ or $w\ge L$, unified with delay-insensitive 2-head distance conservation and reach $\Theta(n+n\log n/(1+R))$. Multitape $J_1$ runs split into $\Theta(\sqrt{n})$ disjoint episodes with $\Omega(\log n)$ shared-dictionary join levels ($s-\log_2 P(Z_I)\ge\Omega(n^{1/4})$). | Unconditional bounded-treewidth bounds leave an explicit $w<L,L>\sqrt{wD}$ gap; arrival-order races / global clocks break delay-insensitive conservation; overlay per $A$ fixes an oblivious-`KEEP` counterexample. |
| **Forward Meetings, Span-Time Coarea, & Expander Obstruction (Sec. 5.1-5.2: Lem. 5.1; Thms. 5.2-5.4; Prop. 5.5)** | Doubled-graph Menger + earliest-intersection thinning prove $k/2\le p\le k$, high-probability middle-half $p=\Omega_M(n/\log_2(2+S/n))$ on two-page $\mathrm{IP}$, matched across all $2m+1$ cuts and 4 regimes by an 8-tape prepared-tape solver. Submodular coarea $\min_\lambda\sum_t L_t=\sum_i b_i$ yields high-probability $TB=\Omega_M(n^2)$. | Tight on general DAGs at 5-tick ($p=1,k=2$), chronology-closed $p=1\implies k=1$, and 10-tick chronology-closed ($p=2,k=3$). Seven successive parallel-tape sweeps solve symmetrized 3-monotone-matching expanders in linear time with congestion $\le 14$, ruling out superlinear time from unsigned cut capacity alone. |
| **Zero-Cap Motion-Entropy Conservation & $L$ Level Recursion (Sec. 5.3-5.4: Thms. 5.6-5.9)** | With **zero time or space cap**, $-\log_2\Pr[\Sigma=\sigma]+c_M(k+1)\ge\frac{m}{2(k+1)}$ and $(H(\Sigma)+c_M(\mathbb{E}K+1))(\mathbb{E}K+1)\ge m/2$ (matching $\Theta_M(\max\{\sqrt{m/\log m},m/(\sqrt{m}+h)\})$), with asymptotic tightness $2^{3\ell/2-2}$ and finite deficit $\ge\log_2(4/3)$ bits ($H(x,y)\le\frac{3}{2}\ell-\log_2(4/3)$). Extends to simultaneous recursive conservation across $L$ levels (Cauchy-Schwarz $(1-2^{-n})^2$, level-by-level expected active fraction $2^{-(L-\ell)}$). | Proves 3 obstructions to schedule-free reversal first-exit compression (silent-skip FSM, $2^\ell$ inward spiral, swallowed deletion) and $h=o(m^{2/3}(\log m)^{1/3})$ threshold. Two $O(N)$ time, $O(N)$ space $F^{(2)}$ solvers (and $M_{\mathrm{leak}}$) show multi-level blocker + entropy conservation coexists with linear time. |

---

## 3. Why It Works (Conceptual Mechanism)

1. **Compositional Replay and Refundable Global Allowances:** Every execution fragment logs its interface displacements and touched offsets. These fragments compose associatively into a monoid whose long-return charge bounds Cook-Mertz replay space. When recursive Williams boards invoke child boards, charging one global refundable counter `rem` avoids multiplying space by depth logarithms. Each finished child immediately refunds its unused allowance before the next sibling starts.
2. **Orderless Excursion Splicing and Doubled-Graph Thinning:** On trees and bounded-treewidth networks, a single return edge or small separator lets excursions be spliced regardless of chronological order. That yields expected edge traffic $\Omega(1 + s_e/w)$, which sums cleanly across edges by linearity of expectation. In two-head motion, each synchronization crosses every cut on the path between the heads, charging its distance once. For directed forward meetings, Menger's theorem applies directly to the doubled DAG, and greedily picking the earliest remaining intersection loses at most a factor of 2 when returning to ticks.
3. **Opposite Chain Rules on Ordered Rectangles:** Fixing the head-motion schedule $\Sigma = \sigma$, exterior bits, and deletion record leaves an ordered non-meeting rectangle. Factoring that rectangle with two opposite chain rules bounds $2H(x,y) \le 3\ell$. A finite deficit of at least $\log_2(4/3)$ appears because $x_1 = 0$ on every fixed first-pivot slice where $y_1$ varies. Summing over all surviving schedules produces the unconditional zero-cap tradeoff between $H(\Sigma)$ and $\mathbb{E}K$ across all $L$ recursive levels.

---

## 4. Scope and Open Questions

- **Scope:** All machine constants depend on the fixed program; single-head-per-work-tape conventions govern long-return, two-stack, and forward-meeting theorems; delay-insensitivity governs clockless two-head conservation. No result herein separates $\mathrm{P}$ from $\mathrm{PSPACE}$ or proves a superlinear unrestricted multitape time lower bound for an explicit language.
- **Open Questions:**
  1. **Closing the $[\frac{1}{3},\frac{1}{2}]$ exponent gap for reversed pages:** Does every polynomial-space multitape solver of $F_{\mathrm{rev}}$ (or general fixed $\pi$) incur $\mathbb{E}K=\Omega_{M,A}(\sqrt{m/\log m})$, or can a high-entropy protocol attain $\mathbb{E}K=o(\sqrt{m/\log m})$?
  2. **Content-sensitive causal returns & rewrite-invariant board decompositions:** Can a window-read provenance charge survive both $(2j+1)$ copy majority and the 3-role relay? Does every polynomial-time multitape solver of $J_1$ admit a balanced depth $k$ Williams-board decomposition?
  3. **Route-identifier cost in bounded-treewidth networks:** Close the gap between $\Omega_\Delta(n+nD/(w+L))$ and $O(n+nD/(w+\min(L,\sqrt{wD})))$ when $w<L$ and $L>\sqrt{wD}$.
  4. **The time-per-blocker geometric amplification bridge:** What structural property forces $\Omega(K)$ low-load prescribed meetings to consume $\omega(N/K)$ ticks of unavoidable head travel apiece, converting simultaneous blocker/entropy conservation into superlinear time?

---

## 5. Executable & Formal Verification (PDF, Python, Pure Lean 4)

- **Manuscript & PDF:** [`paper12-possible-worlds-path-calculus-williams-boards-and-motion-entropy.tex`](paper12-possible-worlds-path-calculus-williams-boards-and-motion-entropy.tex) · [`paper12-possible-worlds-path-calculus-williams-boards-and-motion-entropy.pdf`](https://monadic.github.io/complexity/pdfs/paper12-possible-worlds-path-calculus-williams-boards-and-motion-entropy.pdf) (recompiled cleanly via Tectonic with `0` errors and `0` warnings).
- **Python 3 Verification Suites (stdlib only, `python3 -B`):**
  - Consolidated self-contained suite: [`verify_paper12_path_calculus_and_motion_entropy.py`](../verification/python/verify_paper12_path_calculus_and_motion_entropy.py) (`7` sub-suites consolidating the path-calculus monoid, multi-stretch cliff, Bayesian cylinder and Watanabe total-correlation, Williams-board refundable replay, doubled-graph thinning and 5-tick/10-tick witnesses, motion-entropy $3\ell/2$ sharpness and reversal obstructions, and recursive conservation checks of Section 6.1).
- **Pure Lean 4.37.1 Mechanization (zero imports, zero Mathlib, zero `sorry`, standard Lean core axioms only):**
  - `PossibleWorldsPathAndEntropy.lean` (`6,332` lines, `242` theorems and lemmas, `6` flagship theorem bundles):
    1. `thm_triangular_rectangle_three_halves` (pure-`Nat` $\lvert S\rvert^2 \le 8^\ell$ + $\ell=2, \lvert S\rvert=5$ witness `witnessTriRect2`);
    2. `thm_doubled_graph_thinning_and_tightness` ($k/2\le p\le k$ + exact `Fin 5` 5-tick witness);
    3. `thm_path_calculus_monoid_and_lambda` (monoid laws, `execFrag`/`stepFrag` equivalence, `freeReturn1` & `lambdaCost` bounds);
    4. `thm_bayesian_cylinder_and_total_correlation` (cylinder concentration, PSD Gram & branch covariance, multiplicative Watanabe TC);
    5. `thm_distance_weighted_tree_reconciliation` (centroid traffic identity, edge-credit inequality, delay-insensitive 2-head conservation);
    6. `thm_williams_board_composition_and_wide_message` (refundable global `rem` invariant, narrow $(n^{2a}/\log n)^k$, and wide-message $n^{ak}$ strengthening).
