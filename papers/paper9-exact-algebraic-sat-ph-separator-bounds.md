# Paper 9 · Exact Algebraic Time Lower Bounds for Satisfiability and the Polynomial Hierarchy on Non-Oblivious Multidimensional Single-Tape Machines

**Author:** Alexis Richardson, ConfigHub Inc. (`github.com/monadic/complexity`), with AI research assistance from Gemini Neon, ChatGPT Astra, and Claude Fable (December 2026)  
**Target arXiv Categories:** `cs.CC`  
**arXiv LaTeX Source:** [`paper9-exact-algebraic-sat-ph-separator-bounds.tex`](paper9-exact-algebraic-sat-ph-separator-bounds.tex) · **PDF:** [`paper9-exact-algebraic-sat-ph-separator-bounds.pdf`](https://monadic.github.io/complexity/pdfs/paper9-exact-algebraic-sat-ph-separator-bounds.pdf)

---

## 1. The New Idea in Plain English

Can we prove superlinear time lower bounds for $\mathrm{SAT}$ and the Polynomial Hierarchy ($\Sigma_k\mathrm{SAT}$) on **unrestricted-space, non-oblivious single-work-tape Turing machines in dimension $d\ge 1$ with a separate random-access or two-way read-only input tape**? Here the machine may allocate arbitrary physical space $S_{\mathrm{phys}}\le T$ and reread tape cells without restriction. (On combined single-tape machines where the input sits on the work tape, classical crossing-sequence arguments of Hennie 1965/1966 and Maass 1985 already give $\Omega(n^{1+1/d})$.)

Small-space alternation-trading proofs (Fortnow and van Melkebeek 2000; Williams 2008; Buss and Williams 2015) operate at $\gamma=0$, while van Melkebeek and Raz (2005) and Williams (*ACM Trans. Comput. Theory* 5(2), 2013, Art. 6, Thm. 7.5: exponents $1.3009$, $1.1887$, $1.1372$ for $d=1,2,3$) extended alternation trading to separate-input single-work-tape machines in dimension $d$.

Paper 9 shows that on a single-tape machine in $d$ dimensions, geometric boundary locality enforces a positive separator exponent $\gamma = d/(d+1)$. **That positive boundary tax causes the entire alternation-trading Bellman operator to close in finite exact algebraic form:**
- For every dimension $d\ge 2$ ($\gamma=d/(d+1)\ge 2/3$), the optimal exponent of the proof calculus `(S1)` to `(S3)` satisfies one closed **degree-6 algebraic equation** across every level $k\ge 1$ of $\mathrm{PH}$.
- For $d=1$ ($\gamma=1/2$), it satisfies a closed **degree-10 algebraic equation**. That exact law refutes the natural rational candidates $4/3$, $47/39$, and $39/34$ inside `(S1)` to `(S3)`. It certifies plain $\mathrm{SAT}$ floors up to $1.33359$ ($d=1$), $1.20528$ ($d=2$), and $1.14679$ ($d=3$), and lifts $\Sigma_k\mathrm{SAT}$ to the RAM-simulation limit $1+1/d-\varepsilon$.

---

## 2. Headline Results (Compared to Prior Work)

Building on Hennie (1965/1966), Maass (1985), Maass-Schorr (1987), Lipton-Tarjan (1979), Batcher (1968), Fortnow and van Melkebeek (2000), Williams (2013, Thm. 7.5), and Buss and Williams (2015), Paper 9 strictly separates (i) finite exact-rational literal lower-bound floors, (ii) 10-digit truncated algebraic roots of `(S1)` to `(S3)`, and (iii) continuous zero-epsilon monotone-invariant ceilings on `(S1)` to `(S3)`:

| Paper Result | Core Statement | Tight Controls & Benchmarks |
|---|---|---|
| **Box Self-Reducibility & Planar Circuit Dichotomy (Thms. 1.3, 2.4, 2.7; Lem. 2.1)** | Dual heavy-cut Hennie shift decomposition on clipped axis-aligned boxes embeds $\mathrm{DTIME}_{d\text{-}\mathrm{D}}(T)\subseteq\mathrm{SEP\text{-}TIME}_{d/(d+1)}(T)$ across Models A, B1, and B2. Paired with a Batcher bitonic $O(U\log^4 U)$ $\Sigma_k\mathrm{SAT}$ reduction, oracle-free uniform planar and $\gamma$ separator circuits admit sound Depth-1 Seed-BFS verification (excluding plain $\mathrm{SAT}$ below $\lambda(\gamma)=((1-\gamma)+\sqrt{(1-\gamma)^2+4})/2$, i.e. $c<(1+\sqrt{17})/4\approx 1.2807764$ for planar). | Depth $\ge 2$ oracle-free universal duals fail soundness via the explicit $\partial=\{v_{\mathrm{out}}\}$ oversized-region counterexample; explicit-region or $s$ division oracle circuits enter full $\mathrm{SEP\text{-}TIME}_\gamma(T)$. Model A's jump cap in dimension $d$ is separated cleanly from Model B1's $\Theta(n(L')^d)$ input-head shuttle obstruction. |
| **Exact Degree-6 ($d\ge 2$) & Degree-10 ($d=1$) Algebraic Laws (Thms. 1.2, 3.8, 3.10; Cor. 3.11; Table 1)** | Exact scaling $M_j=\alpha_{k-j+1}M_k$ ($\alpha_k=(1-(1-\gamma)^k)/\gamma$) solves the 3-case Bellman operator $T$ in closed form: degree-6 $\gamma c^2(c^2-\alpha_k)(c-(1-\gamma)\alpha_k)^2=(1-\gamma)\alpha_k^3$ ($d\ge 2$, above phase boundary $\gamma\approx 0.614$ to $0.634$) and degree-10 $2c^3(c^2-\alpha_k)u^5=\alpha_k^3(4cu^3+(u^2+2\alpha_k)^2)$ ($d=1, u=2c-\alpha_k$). | Continuous zero-epsilon anchor reduction (Lem. 3.7) locates all 18 pairs $(d,k)\in\{1..6\}\times\{1..3\}$ within $10^{-6}$. Exact literal floors: $\mathrm{SAT}$ $1.33359$ ($d=1$), $1.20528$ ($d=2$), $1.14679$ ($d=3$); $\Sigma_2/\Sigma_3$ up to $1.68405/1.84518$ ($d=1$). Refutes $4/3$ (63 rules) & $47/39$ (31 rules) from below and $39/34$ from above ($\Psi_1(1,0)=1.0007009>1$). At $\gamma=0,k=2$: cubic $c^3-2c^2-4c+4=0$ ($2.9032119\dots$; floor $2.9030$ in 4,898 rules; no finite-piece ceiling). |
| **Unconditional Machine Transfer (Thms. 1.1, 4.1)** | Every finite literal proof satisfying strict shrinkage $0<\sigma<t$ and $d_1<1$ at explicit $u_0=1/D>0$ transfers unconditionally to Models A, B1, and B2, proving $\Sigma_k\mathrm{SAT}\notin\mathrm{DTIME}_{d\text{-}\mathrm{D}}(O(n^c))$ for every fixed $c<c^*(d/(d+1),k)$. | Sibling-branch global verification (`branch in {0,1}`) is charged via `below = max(b_m, w)` on pop. |
| **Simulation-Tight Optimality at $1/\gamma=1+1/d$ (Thms. 1.4, 4.2)** | Deterministic Word-RAMs running in time $t$ simulate on single-tape TMs in dimension $d$ in $\tilde{O}_d(t^{1+1/d})$ time (sparse AVL tree + dragged pebble of $O(d\log t)$ bits), and bounded-degree circuits of $t$ gates embed into hereditary $O(n^\gamma)$ separator circuits of $\Theta(t^{1/\gamma})$ gates via wire subdivision. | Exceeding $1+1/d$ for any $\Sigma_k\mathrm{SAT}$ (or $\mathrm{TQBF}$) would separate $\mathrm{PH}$ (or $\mathrm{PSPACE}$) from $\mathrm{DTIME}_{\mathrm{RAM}}(O(n))$, while our $\Sigma_k\mathrm{SAT}$ ladder reaches $1+1/d-\varepsilon$ for every $\varepsilon>0$ at finite $k$. |

---

## 3. Why It Works (Conceptual Mechanism)

1. **Clipped Heavy-Cut Box Decomposition:** Averaging over $(L')^d$ shifts of a grid of side $L'$ saves a factor of $L'$ in crossing count relative to run length. Clipping keeps every child an axis-aligned box, while heavy snapshots cap single-box volume. Recording `EARLY_VISIT` and single-cell `FINAL_CELL` witnesses closes $\mathsf{TileOutcome}\in\{0,1\}$ under recursion on Models A, B1, and B2.
2. **Homogeneous Scaling & Finite-Piece Closure:** Because each base elimination adds one unit to the discounted capacity ($v\mapsto 1+\delta v$), quantifier levels $j<k$ are exact rescaled copies of level $k$ by $\alpha_{k-j+1}$. When $\gamma\ge 2/3$, the witness tax $\gamma\sigma$ dominates split points early enough that the Bellman fixed point closes in 4 linear pieces (degree 6). At $d=1$ ($\gamma=1/2$), the active constraint shifts and closes in 7 linear pieces (degree 10).
3. **Zero-Epsilon Anchor Dualization:** Positive homogeneity and concavity of the piecewise-linear capacity functions $\Psi_j(d,y)$ ensure that $\Psi_j\le T(\Psi)_j$ holds across the entire continuous quadrant $[0,\infty)^2$ if and only if it holds on finitely many rational corner rays. That equivalence certifies exact proof-calculus ceilings with zero discretization error.

---

## 4. Scope and Open Questions

- **Scope:** All machine exclusions are fixed-exponent contradictions ($c<c^*(\gamma,k)$) on single-work-tape ($p=1$) machines in dimension $d$ (with $p\ge 2$ tapes, distant heads can link distant tiles in one transition, driving $\gamma\to 1$). Monotone-invariant ceilings bound the two-variable proof calculus `(S1)` to `(S3)`, not the true optimal running time of $\mathrm{SAT}$ or $\Sigma_k\mathrm{SAT}$.
- **Open Questions:**
  1. **Moving beyond the `(S1)` to `(S3)` plain $\mathrm{SAT}$ ceiling:** Can arguments outside homogeneous full-boundary alternation trading push plain $\mathrm{SAT}$ above $1.333595$ at $d=1$ or above $1.205281$ at $d=2$?
  2. **Symbolic fixed-point proof for all $k$ & phase map below $\gamma\approx 0.614$:** Prove symbolically that $T(\Psi)=\Psi$ holds for the 4-piece ($d\ge 2$) and 7-piece ($d=1$) ansätze at every $k\ge 1$, and classify the transitions as $\gamma\downarrow 0$.
  3. **Oracle-free depth $\ge 2$ planar circuit verification:** Can uniform planar circuits refute oversized regions without an explicit $s$ division oracle, lifting oracle-free planar $\mathrm{SAT}$ from $1.2807764\dots$ to $1.3335949\dots$ and $\Sigma_k\mathrm{SAT}\to 2$?

---

## 5. Executable & Formal Verification (PDF, Python, Pure Lean 4)

- **Manuscript & PDF:** [`paper9-exact-algebraic-sat-ph-separator-bounds.tex`](paper9-exact-algebraic-sat-ph-separator-bounds.tex) · [`paper9-exact-algebraic-sat-ph-separator-bounds.pdf`](https://monadic.github.io/complexity/pdfs/paper9-exact-algebraic-sat-ph-separator-bounds.pdf).
- **Python 3 Exact-Rational Verification Suites (`fractions.Fraction`, stdlib only, `python3 -B`):**
  - `verify_separator_and_ddim_sat_ph.py` (`5/5` suites, `4,303` checks): `152` live 2D/3D TM runs (Models A/B1/B2), `98` match + `89` mismatch two-level nested box certificates, `1,110` adversarial forgeries rejected, `90` guarded exact-`Fraction` DAGs, live Batcher bitonic networks, depth-1 Seed-BFS planar circuits (including the $\partial=\{v_{\mathrm{out}}\}$ rejection), and RAM/wire-subdivision controls.
  - Exact algebraic-law and continuous-ceiling verification suite (`6/6` suites, `2,160` checks) plus independent grid-bracket/random-tree stress suite (`34,459` assertions): `19` continuous zero-epsilon Lemma 3.7 ceilings (`min(T(Psi)-Psi) == 0`), exact literal refutations of `4/3` (`63` rules), `47/39` (`31` rules), and `39/34`, `18` `50`-digit algebraic roots, `4,898`-rule $\gamma=0,k=2$ floor at `2.9030`, and `15` $\Sigma_2/\Sigma_3$ literal proofs across $d=1..6$ at $u_0=10^{-6}$.
- **Pure Lean 4.37.1 Mechanization (zero imports, zero Mathlib, zero `sorry`, standard Lean core axioms only):**
  - `SeparatorAlternationLaws.lean` (`2,976` lines, `143` theorems and lemmas, `8` checked theorems): `thm_tree_stack_equivalence_and_T_mono` (including `literalRun_flattenTree_root`), `thm_alpha_scaling_law`, `ceiling_one_over_gamma`, `thm_deg6_and_deg10_algebraic_laws`, `thm_refute_four_thirds` (`63` rules), `thm_refute_47_39` (`31` rules), `thm_refute_39_34_ceiling` (continuous invariant over all rationals via `lemma_stack_machine_sound`), and `thm_sigma2_d1_beats_16814` (`38` rules) inside `(S1)` to `(S3)` at $u_0=0$ (positive $u_0=10^{-6}$ checked in Python; Theorem 4.1 machine transfer proved by hand).
