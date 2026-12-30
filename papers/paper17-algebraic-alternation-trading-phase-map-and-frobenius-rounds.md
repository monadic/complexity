# Paper 17 (Rev. 2) · An Algebraic Phase Map of Alternation-Trading Calculi and Frobenius-Power Composed Catalytic Rounds

**Authors:** Technical review copy (author review and public staging pending, December 2026)  
**Target arXiv Categories:** `cs.CC`, `math.CO`, `math.NT`, `cs.LO`  
**Compiled PDF:** [`paper17-algebraic-alternation-trading-phase-map-and-frobenius-rounds.pdf`](../docs/pdfs/paper17-algebraic-alternation-trading-phase-map-and-frobenius-rounds.pdf) (`48 pp.`)  
**arXiv LaTeX Source:** [`paper17-algebraic-alternation-trading-phase-map-and-frobenius-rounds.tex`](paper17-algebraic-alternation-trading-phase-map-and-frobenius-rounds.tex)

---

## 1. The New Idea in Plain English

Two recurring algebraic engines govern modern time-space tradeoffs and catalytic space compression:
1. **Alternation-trading proof calculi ($\mathcal{B}_1^+$ and $\mathcal{S}_4^+$):** Following Fortnow, Lipton-Viglas, Williams, and Buss-Williams, unconditional lower bounds for $\mathrm{SAT}$ and $\Sigma_k\mathrm{SAT}$ proceed by chaining time-space speedups and bounded-alternation eliminations inside a small stack machine until a contradiction is reached. What is the *exact* algebraic boundary of what these proof calculi can and cannot prove across every alternation level $k$, space exponent $\gamma$, overhead $\tau$, and boundary tax $\theta$?
2. **Frobenius-power composed catalytic rounds over $\mathbb{F}_{2^k}$:** When a catalytic evaluator composes $R$ rounds of two interacting tiles under one interpolation variable $\lambda \in \mathbb{F}_{2^k}$, plain multilinear reads blow up exponentially as Fibonacci degrees $F_{R+2}$, forcing $k = \Omega(R)$. Can free in-place Frobenius powers $x \mapsto x^{2^a}$ beat that Fibonacci bottleneck across *all* circuit schedules?

Paper 17 (Rev. 2) draws the exact algebraic phase map on both fronts. On alternation trading, we prove the exact universal cubic law for $\mathcal{B}_1^+$ across all $k \ge 1, \gamma \in [0, 1)$, close the re-entry calculus $\mathcal{S}_4^+$ completely at $k \in \{2, 3, 4\}$ (leaving zero open integers: the classical top-level law is exact across all $(c, e, \tau, \theta)$ **if and only if $k \in \{2, 3, 4\}$**), establish universal refutation for every $k \ge 5$ with sharp full-tax onset $k_{\min}(1) = 13$, prove the exact universal envelope iff law $(\widehat{\mathrm{H1}})$--$(\widehat{\mathrm{H3}})$, and determine the exact large-$k$ inner-re-entry supremum $2 - \sqrt{2/3} \approx 1.183503$ uniquely achieved by $r = 2$ chained inner re-entries. On catalytic round composition, we prove the exact $O(k^2)$ cyclic-value iff oracle $\mathrm{Val}_{\min}(E) \le 2^k - 2$, introduce the closed-form Lucas recombination rule $\mathcal{R}_{\mathrm{half}}$ beating plain evaluation across $32.77\%$ of all field dimensions $k \ge 5$, and prove the unconditional non-wrapping barrier $R < 2.885 k + 1$.

---

## 2. Headline Results (Compared to Prior Work)

| Paper Result | Prior Benchmark | New Theorem / Exact Law | Tight Control / Boundary |
|---|---|---|---|
| **Universal $\mathcal{B}_1^+$ Cubic Law & Stack-Machine Bijection** (Sec. 2: Lem. 2.2, Prop. 2.3, Thm. 2.4) | Classical $\gamma = 0$ system $\mathrm{R0}$--$\mathrm{R2}$ ($\sqrt{2}, 1.60048, \varphi, 2\cos(\pi/7)$) | Exact typed-tree bijection via Invariant $(H)$; contradiction iff $c < c_k^+(\gamma)$, unique root in $(\beta_k, 1+\delta\beta_k)$ of $P_k(c) = c^3 - \delta\beta_k c^2 - (1+\delta)\beta_k c + \delta\beta_k^2 = 0$ | Recovers $2\cos(\pi/7)$ at $k = 1, \gamma = 0$ via cyclotomic identity; $c_k^+(\gamma) \to 1/\gamma$ as $k \to \infty$ |
| **Complete $\mathcal{S}_4^+$ Closure at $k \in \{2, 3, 4\}$, $c \ge k - 2$, & $\tau = 0$** (Sec. 3: Prop. 3.2, Lems. 3.3, 3.5, Thms. 3.4, 3.6--3.8) | Partial $k = 2$ and $k = 3$ regimes; unscaled $m < 1$ normalization pitfall | Universal $m$-valid $\zeta$-dichotomy $\nu/m \le \max(L_g, M_g)$; complete closure at $k = 3$ and $k = 4$ for all $(c, e, \tau, \theta)$; unconditional closure for $c \ge k - 2$ ($k \ge 5$) and all $\tau = 0, \theta \ge 0$ ($k \ge 2$) | $k = 3$ Sub-case 2c certificate $-t(135+803t+616t^2+48t^3)$; $k = 4$ $G_h$-canceling proof and bivariate Taylor certificates $P_L, P_M > 0$ |
| **All-$k$ Dichotomy, Full-Tax Onset $k_{\min}(1) = 13$, & Ridge Supremum $2 - \sqrt{2/3}$** (Sec. 4: Lem. 4.1, Thm. 4.2, Cor. 4.3, Prop. 4.4, Thms. 4.7--4.9) | Open whether inner re-entry beats $(H1)$--$(H3)$ at $k \ge 4$ | Exact iff: top-level law exact for all $(c, e, \tau, \theta)$ **iff $k \in \{2, 3, 4\}$**; uniform zero-tax refutation for every $k \ge 5$ ($T_0 - T_1 = 1/10201$, $9$ positive polynomials); full-tax $\theta = 1$ onset $k_{\min}(1) = 13$ ($65$ rules); universal iff envelope $(\widehat{\mathrm{H1}})$--$(\widehat{\mathrm{H3}})$; ridge supremum $2 - \sqrt{2/3}$ uniquely at $r = 2$ | Sharp onset $\Phi(4, j) < 0$ vs. $\Phi(k, 3) \ge 1$ ($k \ge 5$); $e \to 0^+$ ceiling $(c+\tau)(c-1) \ge 1 + (k-1)c$ is unbreakable; inner re-entry helps only when $k \ge 5, \tau > 0, e > 0$ |
| **Frobenius Composed Rounds: Cyclic-Value Iff, $\mathcal{R}_{\mathrm{half}}$, & Non-Wrapping Barrier** (Sec. 5: Lem. 5.2, Thms. 5.3--5.4, Cor. 5.5, Thms. 5.7--5.8) | Plain direct-read Zeckendorf bound $2^k > F_{R+2}$ ($\kappa \ge \log_2\varphi \approx 0.6942$) | Exact $O(k^2)$ iff oracle $\mathrm{Val}_{\min}(E) \le 2^k - 2$ and $2$-adic rotation bound $2^s \mathrm{red}_k(2^{k-s}x) \ge x$; closed-form Lucas rule $\mathcal{R}_{\mathrm{half}}$ ($L_{r^*(k)+1} + 1 \le 2^k - 2$, density $32.77\%$, `32/96` winners in $[5, 100]$); unconditional non-wrapping barrier $F_{R+2} - 1 \le 2^{k-1}(2^k - 2)$ ($R < 2.885 k + 1$, $R < 3k$, $9R \le 26k + 87$) | Strict improvement $L_{r+1} + 1 < F_{r+3} - 1$ for all $r \ge 5$; simultaneously dirty content and history under $L_{r^*+1} + 2 \le 2^k - 2$; isolates modular wrap-around modulo $2^k - 1$ (resolved in Paper 18) |

---

## 3. Why It Works (Conceptual Mechanism)

1. **Invariant $(H)$ and Exact Degree-1 Homogeneity:** In $\mathcal{B}_1^+$, maintaining $a_i \le b_i$, $d > 0$, and $p \le b_m \le \max(p, \gamma d)$ identifies literal stack executions bijectively with typed recursion trees, turning optimal alternation schedules into concave polygons governed by one cubic polynomial $P_k(c)$. In $\mathcal{S}_4^+$, degree-1 homogeneity collapses arbitrary nested re-entries onto a least fixed-point capacity envelope $\widehat{\mathcal{P}}$.
2. **Sharp Onset Polynomial $\Phi(k, j)$ and Concavity at $r = 2$:** Feeding an inner re-entry $X$ inside self-shrinking top-level $X$ rounds creates a quadratic gain governed by $\Phi(k, j) = k^2 j - k j^2 + 2 k j - j^2 - 2 k^2$, which is strictly negative at $k = 4$ yet turns positive at $j = 3$ for every $k \ge 5$. Along the large-$k$ ridge, chaining $r = 2$ inner re-entries hits $2 - \sqrt{2/3} \approx 1.183503$, while $r \ge 3$ strictly loses by concavity and $24 < 25$.
3. **Cyclic-Value Rotation Oracle and Lucas Halving:** In characteristic $2$ over $\mathbb{F}_{2^k}$, a monomial $\prod_v (1 + \lambda\tau_v)^{E_v}$ avoids hitting residue $0 \pmod{2^k - 1}$ across all dirty bank contents if and only if some global Frobenius shift $s \in \mathbb{Z}_k$ keeps the integer sum of rotated exponents at most $2^k - 2$. Halving absorbed history exponents once inside $\mathcal{R}_{\mathrm{half}}$ replaces Fibonacci growth $F_{r+3} - 1$ with Lucas growth $L_{r+1} + 1$, winning on $32.77\%$ of field dimensions, while any rule whose exponents never wrap modulo $2^k - 1$ stays trapped below $2^{k-1}(2^k - 2)$, forcing $R < 2.885 k + 1$.

---

## 4. Scope and Open Questions

- **Scope Boundaries:** The alternation-trading bounds govern the formal proof calculi $\mathcal{B}_1^+$ and $\mathcal{S}_4^+$ (including complete characterization of when inner re-entry strictly surpasses the classical top-level law); they do not rule out new complexity-theoretic speedup primitives outside these calculi. Section 5's unconditional $R < 2.885 k + 1$ bound governs *non-wrapping* Frobenius rules (whose unreduced $\mathrm{AND}$-chain exponents stay below $2^k - 1$ in the relay-flat gauge).
- **Open Frontiers:**
  1. *Per-$k$ symbolic $\theta = 1$ certificates at $k = 5, \dots, 12$:* Exact-rational testing gives $0/2{,}174$ Case (c) violations at full standard tax $\theta = 1$ for $k = 5, \dots, 12$ (with sharp onset $k_{\min}(1) = 13$); formal symbolic certificates for those eight finite values remain open (Remark 4.5).
  2. *Arbitrary modular wrap-around modulo $2^k - 1$:* Allowing exponents to wrap freely modulo $2^k - 1$ is addressed directly in **Paper 18** (`BoundedReversalAndFrobeniusSubexpLaws.lean`), which proves an unconditional all-$k$ subexponential barrier and polynomial $O(k^6)$ barriers on all Mersenne-prime fields.

---

## 5. Executable & Formal Verification (PDF, Python, Pure Lean 4)

- **Compiled PDF & LaTeX Source:** [`paper17-algebraic-alternation-trading-phase-map-and-frobenius-rounds.pdf`](../docs/pdfs/paper17-algebraic-alternation-trading-phase-map-and-frobenius-rounds.pdf) (`48 pp.`, compiled cleanly via Tectonic with `0` errors and `0` warnings) from [`paper17-algebraic-alternation-trading-phase-map-and-frobenius-rounds.tex`](paper17-algebraic-alternation-trading-phase-map-and-frobenius-rounds.tex).
- **Standalone Zero-Dependency Python 3 Verification Suites (`python3 -B`):**
  - [`verify_paper17_alternation_phase_map_and_frobenius_rounds.py`](../verification/python/verify_paper17_alternation_phase_map_and_frobenius_rounds.py): verifies all 24 $\mathcal{B}_1^+$ cubic roots to 15 digits, $2\cos(\pi/7)$ recovery, literal stack-machine Invariant $(H)$, $k = 3$ certificates, $k \ge 5$ miracle identity and 9 positive polynomials, live accepted proofs across $k = 5 \dots 20$, and Frobenius $\mathrm{Val}_{\min}$, $\mathcal{R}_{\mathrm{half}}$, and $2.885 k + 1$ laws.
  - [`verify_paper17_rev2_s4plus_k4_and_inner_reentry.py`](../verification/python/verify_paper17_rev2_s4plus_k4_and_inner_reentry.py): `31,130` exact-rational checks verifying all four $k = 4$ closure certificates, $2,245$ $k = 4$ stress points, $360$ live $k = 4$ runs, all $11$ literal fresh-machine proofs across $k = 5 \dots 15$ (including $\theta = 1$ at $k = 13, 14, 15$), $2,174$ $\theta = 1$ Case (c) checks for $k = 5 \dots 12$, universal envelope homogeneity, $10$ literal proofs beating $c_{\mathrm{top}}$, exact $\mathbb{Q}[\sqrt{2}]$ and $\mathbb{Q}[\sqrt{6}]$ optimality certificates, and the finite $k = 2500$ $2X$-vs-$1X$ separation.
- **Pure Zero-Mathlib Lean 4.37.1 Mechanization:** [`AlgebraicAlternationAndFrobeniusLaws.lean`](../verification/lean/AlgebraicAlternationAndFrobeniusLaws.lean) (`2,554` LOC, `118` theorems and lemmas, `6` `#print axioms` flagships, zero imports, zero `sorry`, zero warnings, standard core axioms only):
  1. `frobenius_cyclic_value_and_rotation_law` (Theorem 5.4 and Corollary 5.5)
  2. `lucas_fibonacci_rhalf_recombination_law` (Theorem 5.7)
  3. `nonwrapping_frobenius_composed_round_barrier` (Theorem 5.8)
  4. `s4plus_k3_shortened_and_subcase2c_closure` (Theorem 3.4)
  5. `s4plus_all_k5_onset_and_miracle_identities` (Lemma 4.1 and Theorem 4.2)
  6. `s4plus_tau0_theta0_and_b1plus_cubic_law` (Theorem 3.8 specialization and Theorem 2.4(1)--(2))
