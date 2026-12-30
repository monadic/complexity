# Paper 19 · Quantitative Catalytic Linear-Nonlinear Type Theory, Path-Calculus Board Algebras, Deterministic-Cache Bit-RAM Compression, and Non-Abelian $A_5$ Holonomy

**Author:** Alexis Richardson, ConfigHub Inc. (`github.com/monadic/complexity`), with AI research assistance from Gemini Neon, ChatGPT Astra, and Claude Fable (December 2026)  
**Target arXiv Categories:** `cs.CC`, `cs.LO`, `cs.DS`, `math.GR`, `math.CO`  
**Compiled PDF:** [`paper19-quantitative-catalytic-type-theory-board-algebras-and-cache-compression.pdf`](https://monadic.github.io/complexity/pdfs/paper19-quantitative-catalytic-type-theory-board-algebras-and-cache-compression.pdf) (`45 pp.`)  
**arXiv LaTeX Source:** [`paper19-quantitative-catalytic-type-theory-board-algebras-and-cache-compression.tex`](paper19-quantitative-catalytic-type-theory-board-algebras-and-cache-compression.tex)

---

## 1. The New Idea in Plain English

Across Papers 1 through 18, five technical themes kept recurring. They were borrowing dirty catalytic memory without bit corruption, bounding auxiliary long-return profiles $F_r$, composing spacetime Williams boards, compressing Bit-RAM runs below $\sqrt{T}$ space, and showing how non-abelian $A_5$ holonomy defeats abelian gauge escapes.

Paper 19 unifies all five inside one Curry-Howard-Lambek foundation: **Quantitative Catalytic Linear-Nonlinear Dependent Type Theory ($\mathsf{QCLNL}$)**. Every **catalytic space-compression upper bound** becomes a linear morphism $C \otimes A \multimap C \otimes B$ (`CatBoard C A B`) carrying an exact bit-for-bit restoration witness. Every **complexity lower bound** becomes a quantitative logical relation proving that the solver type `Solver Y budget` is **uninhabited** (`IsEmpty`).

Instantiating $\mathsf{QCLNL}$ yields four major new complexity theorems:

1. **Path-calculus multi-tape lift and Beneš cliff:** We lift bounded-reversal compression to the exact path-calculus $!_1$ free-return polygon **$4\rho + 6\phi < 1$**. Right beside it sits a sharp **$!_2$ Beneš treewidth cliff** ($\mathrm{tw} \ge m/4 - 1$) with zero movement entropy ($H = 0$).
2. **Doubly-catalytic board trees:** A **7-bank Cook-Mertz $\times$ Williams-board binary tree** removes the depth multiplier $d$ on interface width $I$. On direct sums, it achieves an $m^{2/5}$ polynomial gain, reaching $O(T^{1/5}\log^{3/5} T)$ space.
3. **Deterministic-cache Bit-RAM compression:** Our **3-bank Catalytic Cache-Carry** (`Design C`) and **4- and 6-bank Hybrid Cache-RAM** simulators compress deterministic past-only caches (`LRU(s)`, `FIFO(s)`, `Clock(s)`) strictly below $\sqrt{T}$ even at $W = M = T$. Exact characteristic 2 `L2`-annihilation barriers simultaneously block non-oblivious Belady guessing.
4. **Non-abelian gauge collapse:** We prove the universal outer-factorable stabilizer law **$\lvert\mathcal{G}_{\mathrm{out}}(G)\rvert = \lvert Z_2(G)\rvert \cdot \lvert Z(G)\rvert$**, giving full collapse whenever $C_G([G, G]) = \{e\}$ ($A_5, S_3, A_4$). On $A_5$, a constructive 58-step Maurer-Rhodes build explodes to all $60^{60}$ word maps, while matrix representation enforces an exact $16\times$ Wedderburn-Artin bilinear multiplier.

---

## 2. Headline Results (Compared to Prior Work)

| Paper Result | Prior Benchmark | New Theorem / Exact Law in Paper 19 | Tight Control / Boundary |
|---|---|---|---|
| **$\mathsf{QCLNL}$ Logical Relations & Uninhabitedness** (Sec. 2: Defs. 2.1-2.2, Thm. 2.3, Cor. 2.4) | Separate ad-hoc catalytic bank proofs & lower-bound arguments | Linear morphisms `CatBoard C A B`, bounded-exponential grades $!_0, !_1, !_2$, Fundamental Lemma $\varphi(p) \le \mathrm{cap}(\mathrm{grade}(p)) \implies \mathsf{IsEmpty}(\mathsf{Solver}(Y, w))$ | Instantiated constructively on `xorBorrow`, catalytic bank transparency, and graded free-return solvers; mechanized in Lean 4 |
| **$F_r$ Polygon $4\rho + 6\phi < 1$ & $!_2$ Beneš Treewidth Cliff** (Sec. 3: Lem. 3.1, Thms. 3.2-3.3) | Reversal-bounded $k < T^{1/6}$ (Paper 18); $O(\sqrt{T\log T})$ 2-tape (Williams 2025) | Sharp Extrema-Cut Lemma ($\sum R_{2r}(I_j) \le 2 F_r^{\mathrm{cell}}$) lifts compression to $!_1$ open polygon $4\rho + 6\phi < 1$ (including $k = \Theta(T), F_r = 0$ zig-zag zone) & parameter-free $16\lambda < 1$; explicit oblivious $H = 0, F_r^{(2)} = 0$ 3-visit Beneš TM satisfies $\mathrm{tw}(G_{\mathrm{Ben}}(m)) \ge m/4 - 1 \implies \Omega(\sqrt{T/\log T})$ | Exact $!_1$ vs. $!_2$ cliff separating zero movement entropy from compression below $\sqrt{T}$; $m = 1$ live-frontier cutwidth escape; 4-line polytope proof in Lean 4 |
| **Doubly-Catalytic Williams-Board Algebra & $\oplus < \& < \times_T$** (Sec. 4: Thm. 4.1, Prop. 4.2) | Savitch $O(I\log m)$ chains; clean-pebble DFS $O(d I)$ trees | Shared-bank ping-pong chains $O(I + \log m + S_{\max})$, 7-bank doubly-catalytic CM $\times$ packed-tile trees $O(I + d\log(I+2) + S_{\max})$, direct sums $O(\log m + I_{\mathrm{agg}} + S_{\max})$ ($m^{2/5}$ gain, $O(T^{1/5}\log^{3/5} T)$ at $m = \sqrt{T}$), refundable `rem`; strict tenth-power hierarchy $T^2 < T^4 < T^5$ | Eliminates Savitch $\log m$ on chains and depth $d$ on binary trees; live 7-bank zero-copy restoration verified |
| **Deterministic-Cache Bit-RAM, Hybrids `H-A`/`H-B`, & Belady Barrier** (Sec. 5: Prop. 5.1, Thms. 5.2-5.5) | $O(T^{2/3}\log^{1/3} T)$ general RAM; naive $E \cdot s L$ cache stack blowup | 3-bank Design C (`LRU(s)`/`FIFO(s)`/`Clock(s)`) keeps $C_s$ in dirty banks with `0` stack bits via $S_3$ header carry, achieving purely additive $s L$ and space below $\sqrt{T}$ even at $W = M = T$; 4-bank `H-A` & 6-bank `H-B` hybrids (strict 4-way orthogonality); all-poly-clock $\mathrm{DSPACE}(n)$ cache-miss lower bounds | Sleator-Tarjan $T^{2/9}$ gap on $R_{s+1}$; characteristic 2 `L2`-annihilation (even $s \ge 2$) & XOR-superposition corruption (odd $s \ge 3$) block non-oblivious Belady guessing; zero-advice $\mathrm{MIN}(s)$ escape on oblivious RAMs |
| **Non-Abelian $A_5$ Collapse of Stage-Hiding Escapes** (Sec. 6: Thms. 6.1-6.3) | Abelian $\mathbb{Z}_2$ stage-hiding $+5$ at $r = 6$ (Paper 13) | Universal outer-factorable stabilizers ($Y = h c h$: $g_L g_R^{-1} \in Z$; $Y = [h, c]$: $g_L g_R \in Z$), universal cardinality $\lvert Z_2(G)\rvert \cdot \lvert Z(G)\rvert$ (`16` on $D_4, Q_8$ vs. `1` on $S_3, A_5$), full arbitrary-mask commutator collapse whenever $C_G([G, G]) = \{e\}$; 58-step Maurer-Rhodes explosion to $60^{60}$ maps on $A_5$ vs. `162` on $S_3$; $16\times$ matrix-bilinear multiplier ($+80$ vs. $+5$) | Lean 4 sharpens exact sign $g_L g_R^{-1}$ vs. $g_L g_R$ (coinciding on 2-groups, distinct on $\mathrm{Heis}(\mathbb{F}_3)$); exhaustive 7-group verification plus conjugacy-class leakage |

---

## 3. Why It Works (Conceptual Mechanism)

1. **Catalytic Morphisms as Linear Logic:** Viewing dirty bank restoration as a Benton linear-nonlinear morphism $C \otimes A \multimap C \otimes B$ turns board composition into algebra. Sequential ping-pong reuses one bank pair without Savitch recursion. Nesting Cook-Mertz polynomial interpolation outside an inner 4-bank atomic evaluator (7 dirty banks total) strips the depth factor $d$ off binary board trees.
2. **Rolling Radius $2r$ Caches and Two-Bit $S_3$ Header Carry:** Inside each phase of Theorem 3.2, a rolling cache of radius $2r$ absorbs all short back-and-forth zig-zags, so phase cuts occur only at long returns counted by $F_r$. On cached Bit-RAMs (Design C), storing the entire $s$ slot write-back cache inside dirty banks and carrying a 2-bit $S_3$ header keeps every hit and same-epoch short miss free inside the clean leaf. This eliminates the multiplicative $E \cdot s L$ stack blowup.
3. **Why Centerless Perfection Destroys Gauge Symmetry:** On quadratic and commutator verdicts, outer-factorable gauge symmetries must land in the second center $Z_2(G)$ with their product or quotient in $Z(G)$. That forces exact orbit size $\lvert Z_2(G)\rvert \cdot \lvert Z(G)\rvert$. For $A_5$ ($Z(A_5) = \{e\}$ and $[A_5, A_5] = A_5$), every outer gauge collapses to the identity. Word maps then explode to all $60^{60}$ functions by Maurer-Rhodes, and the faithful embedding $A_5 \hookrightarrow \mathrm{GL}_4(\mathbb{F}_2)$ inflates linear hiding costs by $16\times$.

---

## 4. Scope and Open Questions

- **Scope Boundaries:** Catalytic workspace bounds run in super-polynomial deterministic time and do not feed simultaneous $\mathrm{DTISP}$ alternation trading; unrestricted two-tape machines violating all four orthogonal auxiliary criteria remain at Williams's $O(\sqrt{T\log T})$ bound; tape, head, and cell-arity counts ($q, h, k$) are fixed constants; non-oblivious working-set compression applies to deterministic past-only policies (while Belady $\mathrm{MIN}(s)$ applies zero-advice to logspace-uniform oblivious RAMs and hits characteristic 2 `L2`-annihilation under non-oblivious victim guessing); and full arbitrary-mask commutator collapse is proved universally for $C_G([G, G]) = \{e\}$ plus $S_3, A_4$.
- **Open Frontiers:**
  1. *The $!_2 + \mathrm{AND}$ frontier:* Constructing an explicit compositional quantitative logical relation inside $\mathsf{QCLNL}$ simultaneously handling bounded-exponential grade $!_2$ and nonlinear $\mathrm{AND}$ / non-abelian $A_5$ holonomy.
  2. *Doubly-catalytic phase decomposition:* Replacing sequential $(F_r + 1)^{3/5}$ phase stacking with a doubly-catalytic binary tree of phases to surpass $4\rho + 6\phi < 1$.
  3. *Bridging past-only caches and live-cell cutwidth:* Bypassing `L2`-annihilation on non-oblivious Bit-RAMs and tightening the hybrid cross-term $T^{1/4}\hat{s}^{1/4} M_a^{1/4} L^{3/4}$.

---

## 5. Executable & Formal Verification (PDF, Python, Pure Lean 4)

- **Compiled PDF & LaTeX Source:** [`paper19-quantitative-catalytic-type-theory-board-algebras-and-cache-compression.pdf`](https://monadic.github.io/complexity/pdfs/paper19-quantitative-catalytic-type-theory-board-algebras-and-cache-compression.pdf) (`45 pp.`, compiled cleanly via Tectonic with `0` errors and `0` warnings) from [`paper19-quantitative-catalytic-type-theory-board-algebras-and-cache-compression.tex`](paper19-quantitative-catalytic-type-theory-board-algebras-and-cache-compression.tex).
- **Standalone Zero-Dependency Python 3 Verification Suites (`22,664` exact checks + `92,892,053` live zero-copy recursive catalytic calls, AST-verified `0` bank copies across all `7` live evaluator classes, `python3 -B`, exit status `0`):**
  1. [`verify_paper19_path_calculus_boards_and_a5_holonomy.py`](../verification/python/verify_paper19_path_calculus_boards_and_a5_holonomy.py) (`16,962` checks, `69,648,756` live zero-copy calls, `~91s`): live multi-phase $F_r$ simulation (including strict zero-cache stress test and Subcases A/B), literal 3-visit oblivious Beneš TMs and cyclic-shift routing, live 7-bank doubly-catalytic Cook-Mertz $\times$ packed-tile binary trees, all 7 groups ($\mathbb{Z}_2, \mathbb{Z}_{60}, D_4, Q_8, S_3, A_4, A_5$), and constructive 58-step Maurer-Rhodes spike on $A_5$.
  2. [`verify_paper19_non_oblivious_cache_compression.py`](../verification/python/verify_paper19_non_oblivious_cache_compression.py) (`5,702` checks, `23,243,297` live zero-copy calls, `~449s`): live 3-bank Design C (`LRU(2)`, `FIFO(2)`, packed $\mathbb{F}_4 \subset \mathbb{F}_{64}$, free short misses, `0` cache bits on stack), live 4-bank `H-A` and 6-bank strictly factored `H-B`, 196-point exact rational LP duals, live Belady `L2`-annihilation negative control, and live 3-bank oblivious Belady $\mathrm{MIN}(2)$ on $R_3$.
- **Pure Zero-Mathlib Lean 4.37.1 Mechanization:** [`CatalyticLinearTypeWitnesses.lean`](../verification/lean/CatalyticLinearTypeWitnesses.lean) (`2,264` LOC, `118` theorems and lemmas, `6` `#print axioms` flagships, zero imports, zero `sorry`, zero warnings, standard core axioms only):
  1. `catalytic_board_chain_restoration_and_pingpong_space` (line `371`; Definition 2.1, Corollary 2.4(1), Theorem 4.1(1))
  2. `doubly_catalytic_board_tree_restoration_and_space_advantage` (line `657`; Theorem 4.1(2)-(3))
  3. `bounded_exponential_free_return_polygon_and_space_lift` (line `890`; Theorem 3.2)
  4. `benes_polytope_treewidth_quarter_bound_and_coupling_cliff` (line `1159`; Theorem 3.3(1), Proposition 4.2)
  5. `quantitative_logical_relation_fundamental_lemma_and_uninhabitedness` (line `1357`; Theorem 2.3, Corollary 2.4(2))
  6. `universal_outer_gauge_stabilizer_and_centerless_collapse` (line `2232`; Theorems 6.2 and 6.3(2))
