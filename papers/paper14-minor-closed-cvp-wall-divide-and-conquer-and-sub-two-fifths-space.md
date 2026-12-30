# Minor-Closed Circuit Evaluation in Sub-$\sqrt{T}$ Space: Vortices, Universal $T^{2/5}$ Nesting Conservation, $T^{1/3}$ Bounded-Pass Bounds, $T^{3/8}$ Seam Divide-and-Conquer, and $o(D)$ Serret-Tower Nesting

**Author:** Alexis Richardson, ConfigHub Inc. (`github.com/monadic/complexity`), with AI research assistance from Gemini Neon, ChatGPT Astra, and Claude Fable (December 2026)  
**Target arXiv Categories:** `cs.CC`, `cs.DS`, `math.CO`  
**Compiled PDF:** [`paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.pdf`](https://monadic.github.io/complexity/pdfs/paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.pdf)  
**arXiv LaTeX Source:** [`paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.tex`](paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.tex)

---

## 1. The New Idea in Plain English

Williams's $O(\sqrt{T\log T})$ time-to-space simulation and Shalunov's $O(\sqrt{S\log S})$ general-circuit evaluation brought unstructured computation all the way down to the square-root barrier, yet classical Lipton--Tarjan planar separators still left planar circuit evaluation ($\mathrm{CVP}$) sitting at $O(\sqrt{T})$. Can graph structure such as planarity, excluding a clique minor $K_h$, bounded causal passes, or sweeping one-tape spacetime geometry drive deterministic evaluation space polynomially below $\sqrt{T}$?

This paper maps the complete sub-$\sqrt{T}$ exponent spectrum $\frac{1}{4} < \frac{1}{3} < \frac{3}{8} < \frac{2}{5} < \frac{1}{2}$ through one unifying lens: in polynomial-interpolation catalytic evaluation over $\mathbb{F}_{2^{2w}}$, each live stack frame represents a suspended counterfactual trajectory waiting for a subcomputation to return and restore borrowed dirty memory banks. Using a new single-tree root-path separator theorem with vortices, we evaluate every $K_h$-minor-free circuit in $O_h(T^{2/5}(\log T)^{1/5})$ space without any given embedding. We prove that arbitrary $k$-level nesting of $r$-divisions is locked identically at $T^{2/5}$, and then break past $T^{2/5}$ by stepping outside $r$-divisions via bounded-pass evaluation ($T^{1/3}$), single-$\lambda$ seam divide-and-conquer ($T^{3/8}$ on square grids, sweeping one-tape TMs, and non-grid planar strips), and $k$-level nested Serret trinomial towers ($o(D)$ on wide rectangular grids), while showing via Goldschlager's diagonal grid that $T^{1/4}$ is literally the general-circuit $\sqrt{S}$ threshold written in planar area coordinates.

---

## 2. Headline Results (Compared to Prior Work)

| Circuit / Machine Class | Prior Benchmark | New Space Bound | Mechanism & Scope (Ref.) |
|---|---|---|---|
| **General $\mathrm{CVP}(S)$ & $\mathrm{DTIME}(T)$** (Sec. 3: Thm. 3.1) | $O(\sqrt{S\log S})$ (Williams 2025; Shalunov 2026) | $O(\sqrt{S\log S})$ geometric re-proof + exact $T^{1/4}$ planar threshold | $\mathrm{FL}$ orthogonal $1$-page arches (no triple concurrences) $\to$ skewed diagonal grid ($T = O(S^2)$, $D = O(\sqrt{T})$) + $3$-bank eval.; $\beta < 1/4$ refines all general circuits, $\beta = o(1) \implies \mathrm{P} \neq \mathrm{PSPACE}$ |
| **$K_h$-Minor-Free $\mathrm{CVP}(T)$ (arbitrary fan-out, no embedding)** (Sec. 2: Props. 2.2, 2.4, 2.6; Lem. 2.3; Thms. 2.5, 2.7) | $O_h(\sqrt{T})$ (Lipton--Tarjan 1980; Alon--Seymour--Thomas 1990) | $O_h(T^{2/5}(\log T)^{1/5})$ | Cyclic-to-linear vortex apex lift ($C_{20}^2$ witness), zero-extra-vertex cellular triangulation, single-tree vortex path separator ($c_x = 2\tilde{g}+4+a(2\tilde{g}+4)(w+1)$), $O_h(\log T)$-bit descriptor oracle + $4$-bank epoching |
| **$k$-Level Nested Catalytic $r$-Divisions** (Sec. 4: Prop. 4.1; Thm. 4.2) | Open whether deep $r$-division nesting beats $T^{2/5}$ | Universal floor $\Omega_\gamma(T^{2\gamma/(2+\gamma)}\ell^{\gamma/(2+\gamma)})$ (uniformly $T^{2/5}(\log T)^{1/5}$ at $\gamma = 1/2$) | Telescoping LP dual with $k$-independent constant; exact architectural conservation law across all $k \ge 1$ |
| **$\kappa$-Pass, Shallow-Boundary-DAG, & Proper Leveled Planar $\mathrm{CVP}(T)$** (Sec. 4: Thms. 4.3, 4.6; Prop. 4.4; Lem. 4.5) | $O_h(\sqrt{T})$ / $O(\min(\sqrt{T}, D\log T))$ | $O_h(T^{1/3}(\log T)^{1/3})$ ($\kappa = O(1)$ passes); $\min_s O_h(s^{1/2} + D_\partial(s)\log T + \log^3 T)$ ($1$-bank); $O(C^{\frac{1}{\alpha+1}}(D\log T)^{\frac{\alpha}{\alpha+1}} + \log^2 T)$ (leveled) | $3$-bank pass evaluation (zero round guessing), oracle-free $\mathtt{EvalVertex}$, Blocker-Graph proof $\mathrm{pw}(H) \le h - 1$; contrasted with Hamiltonian-serpentine $\Omega(\sqrt{T})$ acyclic obstruction |
| **Square Grids, Sweeping $1$-Tape TMs, & Non-Grid Planar Strips** (Sec. 5: Thms. 5.1--5.3, 5.5; Cor. 5.4) | $O(\sqrt{T})$ (Paterson 1972; Lipton--Tarjan 1980) | $O(T^{3/8}\log^{1/2} T)$ on square grids, arbitrary-direction grids, & planar strips; $o(T^{2/5})$ on sweeping $1$-tape TMs for all $\alpha \neq 3/5$ | $\mathrm{FL}$ $3$-$\mathrm{XOR}$ equivalence to sweeping $1$-tape TMs; packed $4$-bank single-$\lambda$ seam D\&C with degree-$7$ sharpness witness; true polylog peak $W_{\mathrm{peak}} = \Theta(T^{2/5}(\log T)^{1/5})$ |
| **Wide Rectangular Serpentine Grids ($D = T^\alpha$, $\alpha \in (0, 7/17)$)** (Sec. 6: Thms. 6.1--6.2, 6.4; Lem. 6.3; Prop. 6.5) | Savitch $O(D\log T)$ (1970) | $O_k(D^{\frac{2k^2}{2k^2+k+1}} W_c^{\frac{1}{2k^2+k+1}}\log T) = o(D)$ across all $\alpha \in (0, 1/2]$ ($T^{19/55}\log T$, $T^{10/33}\log T$, $T^{35/148}\log T$) | Exact Fibonacci degree law $F_{r+3} - 1$ proves $k = 1$ ($T^{3/8}$) unique square optimum; $k$-level nesting over odd-degree Serret trinomial towers $\Phi_{3^{c+1}}$ with $O(1)$-space sparse trace beats Savitch on wide grids |

---

## 3. Why It Works (Conceptual Mechanism)

- **Single-Tree Vortex Separators Without Embeddings:** By lifting cyclic vortices into linear ones at an additive apex cost $a(w+1)$ and surgering empty handles/crosscaps out of non-disc faces without adding vertices, every $K_h$-minor-free induced subgraph admits a balanced separator formed by a constant number of root paths inside a *single* spanning tree. Truncating those paths inside one BFS band of width $2\lceil\sqrt{m}\rceil$ gives an $O_h(\log T)$-bit descriptor searchable in logspace with no given surface embedding.
- **Why $r$-Divisions Lock at $T^{2/5}$ and How Seam Divide-and-Conquer Breaks Past It:** When directed paths cyclically re-enter regions of boundary $B$, each boundary epoch depends on $\Omega(\min(B^2, T/B))$ earlier-epoch bits and must proceed in rounds of $u$ guessed bits, incurring per-epoch stack $\frac{B}{u}\log T + u \ge 2\sqrt{B\log T}$. A telescoping LP dual shows nesting $r$-divisions merely shifts work without breaking $T^{2/5}(\log T)^{1/5}$. Along a causal chain of tiles separated by vertical seams, however, a $u$-row round factors as a matrix-like product $\prod_J M_J(s_J, s_{J+1})$; divide-and-conquer over the $N - 1$ seams keeps only $u\lceil\log_2 N\rceil$ live guess bits instead of $uN$, compressing space to $O(T^{3/8}\log^{1/2} T)$.
- **Fibonacci Degree Growth vs.\ Serret Trinomial Towers:** Nesting seam divide-and-conquer across $k$ levels forces an all-$\mathrm{AND}$ tile reading a dirty outer bank to reach exact characteristic-free Fibonacci degree $F_{r+3} - 1 = \Theta(\varphi^r)$. On square grids this makes $k = 1$ ($T^{3/8}$) uniquely optimal; on wide grids ($D = T^\alpha \ll W_c$), reducing the width-bank floor from $\sqrt{W_c}$ to $W_c^{1/(k+1)}$ outpaces the Fibonacci field extension, realized explicitly in zero-copy space over Serret trinomial towers $\Phi_{3^{c+1}}(x) = x^{2\cdot 3^c} + x^{3^c} + 1$.

---

## 4. Scope and Open Questions

- **Scope Boundaries:** All upper bounds measure deterministic workspace with unrestricted (super-polynomial) simulation time, with fixed constants $h$ (inheriting Robertson--Seymour structure-theorem constants) and nesting depth $k$. Every conservation lower bound in Sections 4--6 is an exact *architectural* conservation law for its defined evaluator family rather than an unconditional circuit-space lower bound. No claim is made regarding $\mathrm{P}$ vs.\ $\mathrm{PSPACE}$, $\mathrm{L}$ vs.\ $\mathrm{P}$, or nonuniform circuit lower bounds.
- **Open Frontiers:**
  1. *Causal anti-concentration for general planar circuits:* Does every explicit planar fan-in-$2$ circuit admit an $O(\log^2 T)$-space decomposition whose rounds avoid worst-case tile concentration, lifting $O(T^{3/8}\log^{1/2} T)$ from planar strips to arbitrary planar circuits?
  2. *Beating $T^{3/8}$ on square serpentine grids:* Can a non-polynomial catalytic mechanism bypass the characteristic-free Fibonacci degree explosion $F_{r+3} - 1$ on $W \times W$ alternating grids?
  3. *Breaking the $T^{2/5}$ sweeping-TM peak:* At the tall aspect ratio $W_c = T^{2/5}, D = T^{3/5}$, even an ideal degree-free nested seam hierarchy stays at $T^{2/5}$; can sweeping one-tape TMs be simulated in $O(T^{2/5-\varepsilon})$ space uniformly across all $(W, D)$?
  4. *Sharper dependence on $h$ and fan-in:* Can the vortex path count avoid the multiplicative factor $a(2\tilde{g}+4)$, and does $O_h(T^{2/5}(\log T)^{1/5})$ extend to unbounded-fan-in threshold or $\mathrm{AND}/\mathrm{OR}$ circuits?

---

## 5. Executable & Formal Verification (PDF, Python, Pure Lean 4)

- **Compiled PDF & LaTeX Source:** [`paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.pdf`](https://monadic.github.io/complexity/pdfs/paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.pdf) compiled cleanly with `tectonic` (`0` errors, `0` warnings) from [`paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.tex`](paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.tex).
- **Standalone Zero-Copy Python 3 Suites (`23,429,970` live zero-copy catalytic calls across randomized dirty initial banks + over `3.45M` finite structural assertions, all exiting `0`):**
  1. *Suite 1 (Vortex Oracle & Triangulation, Sec. 2):* `3,343` independent checks + `3,440,009` assertions (`4,744` Theorem 2.5 runs, torus & $\mathbb{R}P^2$ cellular triangulation surgeries, $C_{20}^2$ cyclic lift, width lower bounds, fan-out $\ge 30$ minor density).
  2. *Suite 2 (Goldschlager, Duals, $T^{1/3}$ & Leveled, Secs. 3--4):* `561` checks + `1,918,195` live zero-copy calls (`5.72s`; orthogonal $1$-page arches, skewed-grid $3$-bank evaluator, $105$ exact rational $k$-level duals, $\kappa=2$-pass & $1$-bank $\mathtt{EvalVertex}$, $200$ Blocker-Graph sweeps).
  3. *Suite 3 (Serpentine TM, $\tau$-Summary & Isoperimetry, Sec. 5):* `573` checks + `529,104` live $3$-bank calls (`6.80s`; $\mathrm{FL}$ sweeping TM compiler, $\sigma(\tau)=2^{\tau+1}-2$, isoperimetric duals).
  4. *Suite 4 (Seam D\&C, Sweeping TMs & Planar Strips, Sec. 5):* `2,700` checks + `7,721` assertions + `11,749,446` live $4$-bank calls (zero-copy seam D\&C, degree-$7$ sharpness witness, packed $\mathbb{F}_4 \subset \mathbb{F}_{16}$, $4$-regime LP duals, live non-grid planar strip evaluation).
  5. *Suite 5 (Fibonacci Degree, Serret Towers & Nesting, Sec. 6):* `483` checks + `9,233,225` live zero-copy calls (`11.50s`; exact Fibonacci degrees, $k=1..15$ rational duals, $\Phi_{3^{c+1}}$ irreducibility & sparse trace, live $7$-bank $2$-level nested seam D\&C, $4$-term bilinear matrix tree).
- **Pure Zero-Mathlib Lean 4.37.1 Mechanization:** `ConstructiveHolonomyAndSubTwoFifths.lean` (`2,822` lines, zero external imports, zero `sorry`/`axiom`/`native_decide`, `0` errors, `0` warnings) mechanizing:
  1. `k_level_telescoping_dual_conservation` (Theorem 4.2)
  2. `hamiltonian_acyclic_region_iff_interval` (Theorem 4.3(3))
  3. `blocker_graph_greedy_sweep_pathwidth` (Lemma 4.5)
