# Oracle-Free Sub-Square-Root Space Evaluation of Bounded-Genus Circuits and Dimension-Free $T^{2/3}$ Space Simulation of Multidimensional Turing Machines and RAMs

**Authors:** Technical review copy (Author review and public staging pending, December 2026)  
**Target arXiv Categories:** `cs.CC`, `cs.DS`, `math.CO`  
**arXiv LaTeX Source:** [`paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.tex`](paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.tex)

---

## Abstract

We establish two families of deterministic catalytic space-efficient simulations over characteristic-$2$ finite fields:

1. **Catalytic Separator-to-Space Law and Directed Incoming Boundaries (Theorem 1.1 & Section 2):** For any $T$-vertex bounded-fan-in DAG admitting an $O(B)$-space hereditary $\gamma$-separator and $s$-division oracle ($\gamma\in(0,1)$, incoming region boundaries $|\partial_{\mathrm{in}}(R_j)|=O_\gamma(s^\gamma)$), four-bank $\mathbb{F}_{2^{2w}}$ catalytic epoch-batching with bit-level `LinearExtract` evaluates the DAG in space $O_\gamma(T^{\frac{2\gamma}{2+\gamma}}(\log T)^{\frac{\gamma}{2+\gamma}})$, breaking $T^{1/2}$ strictly whenever $\gamma<2/3$ and improving non-catalytic $O(T^\gamma)$ for all $\gamma\in(0,1)$. We resolve a five-vertex counterexample to undirected region boundaries (`0->2, 1->3, 2->3, 2->4, 3->4`) via the exact directed incoming boundary $D(v)$, canonical $O(\log^2 T)$-space longest-path topological ordering `depth(v)`, and single-region recursive separator leaf evaluation. At $\gamma=2/3$, an explicit square-tile $s$-division yields $O(T^{1/2}(\log T)^{1/4})$ space for oblivious single-tape $2$D Turing machines, including the $O(B)$-space trajectory oracle.
2. **Oracle-Free Bounded-Genus and Minor-Free Circuit Evaluation (Theorem 1.2 & Section 3):** Removing all uniformity oracles, pre-given surface embeddings, and bounded-fan-out restrictions, every explicitly given $T$-gate fan-in-$2$ Boolean circuit of fixed Euler genus at most $\tilde{g}$ (arbitrary fan-out, arbitrary depth) evaluates in $\mathrm{DSPACE}(O_{\tilde{g}}(T^{2/5}(\log T)^{1/5}))$, beating Lipton--Tarjan $O(\sqrt{T})$ and Shalunov (CCC 2026, Thm 2) $O(\sqrt{T\log T})$ by $T^{1/10}$. For planar circuits ($\tilde{g}=0$), we give both a logspace (`FL`) embedding plus cyclic-arc planar fan-out-$\le 2$ reduction ($\Delta\le 4$, $|V'|\le 3T$) paired with a canonical $O(\log^3 T)$-space Lipton--Tarjan Phase 1+2 oracle (deleting non-tree edges inside $\{\ell\le l_0\}$ prior to plane-tree contraction $T_{\le l_0}\to r^*$ to avoid cycle-pinching, canonical anchor-corner triangulation $M^+$, connectivity-free $T_M$-dart `SideOfCycle`, and exact disjoint-window separator bound $|S|<3\sqrt{2m}<6\sqrt{m}$ for all $m\ge 1$), and an embedding-free construction for all fixed Euler genera via $\le 2\tilde{g}$ root-path planarization, BFS radial-cut bands, a fan-in-$2$ minor-contraction in-boundary $s$-division, and our connected-component leaf encoding `(Phase1_leaf_path, min(R))` repairing a $\Theta(T)$ potential blowup exhibited on planar checkerboard faces. For bounded-degree ($\deg\le\Delta$) $K_h$-minor-free circuits, coarse spanning-tree cluster quotients and Alon--Seymour--Thomas yield $\mathrm{DSPACE}(O_{h,\Delta}(T^{2/5}(\log T)^{7/5}))$ (with uniform finite-$T$ parameter $s=\Theta(B^2/(h^3\Delta^3\log^4 T))$ and Phase-2 boundary cost $O_{h,\Delta}(T\log^3 T/B)$), while a $K_6$-minor-free apex-grid vertex-splitting counterexample isolates the unbounded-fan-out case as an open problem.
3. **Multidimensional Turing Machines, Multi-Head Obstruction, and Dimension-Free $T^{2/3}$ RAM Simulation (Theorem 1.3 & Sections 4.1--4.3):** Pure single-tape $1$D Turing machines (no separate moving input head) run in $\mathrm{DSPACE}(O(T^{2/5}(\log T)^{1/5}))$, and single-writable-head $d$-dimensional single-tape machines with a fixed number of read-only input heads run in $\mathrm{DSPACE}(O_d(T^{\frac{2d}{3d+2}}(\log T)^{\frac{3d}{3d+2}}))$ for all $d\ge 1$ ($O(T^{2/5}(\log n)^{2/5}(\log T)^{1/5})=O(T^{2/5}(\log T)^{3/5})$ at $d=1$), unified with an elementary $(3^d+1)n^{\frac{d}{d+1}}$ spacetime separator bound. Adding a second writable head yields an exact $2T$-step simulation of $2$-tape $1$D TMs by $2$-head $1$-tape $1$D TMs and breaks single-tile intra-epoch revisit replay (Proposition 4.2). Switching to three-bank sparse time epochs with a tail-iterative clean backward last-write scanner (`CleanLastWrite`, maintaining one combined last-write map per aliased physical tape, completed address sums $\prod_{t,j}(\sum_x \widetilde{P}_{r,t,j})$, reusable $O(B)$ scratch outside recursive lifetimes, and whole-chunk disjoint-slot projection) proves $\mathrm{DTIME}_{p\text{-tape},\,h\text{-head},\,d\mathrm{D}}(T)\subseteq\mathrm{DSPACE}(O_{k,d}(T^{2/3}(\log T)^{1/3}))$ ($k=ph$) for all fixed $d\ge 1$, strictly improving Williams (STOC 2025, Thm 1.5) for every $d\ge 2$. The same method simulates non-oblivious Bit-RAMs in $O(T^{2/3}(\log T)^{1/3})$ space and logarithmic Word-RAMs in $O(T^{2/3}\log T)$ space (sharpening by a $\log T$ factor the $O(T^{2/3}\log^2 T)$ bound of the December 2026 RAM space note, Anthropic crypto-notes 000162 Thm 1.1, while making no priority claim on the $2/3$ exponent), and Remark 4.3 records single-bank compression and the sparse-clock bound $O(C+g+((m+1)^2 v^2 g)^{1/3})$ for $C\le(n+T+2)^{O(1)}$.
4. **Oblivious Multidimensional TMs, Bit-RAMs, and Word-RAMs via Compulsory Read-Modify-Write (Theorem 1.4 & Section 4.4):** Resolving a conditional-store last-writer counterexample via compulsory read-modify-write normalization continuing the public address schedule past halt, three-bank `LinearExtract` simulates oblivious $p$-tape/$h$-head $d$-dimensional Turing machines and oblivious Bit-RAMs (including $O(\log T)$-bit CPU registers) in $\mathrm{DSPACE}(O_k(\sqrt{T\log T}))$ uniformly in $d\ge 1$, and oblivious logarithmic Word-RAMs in $\mathrm{DSPACE}(O(\sqrt{T}\log T))$.

---

## Theorem Summary Table

| Paper Result | Source Lineage | Core Statement | Key Audited Contract / Repair |
|---|---|---|---|
| **Theorem 1.1** | `ag/65A` Z1-3B, `strike1.md` | 4-bank $\mathbb{F}_{2^{2w}}$ epoch-batching (bounded fan-in, arbitrary fan-out): $O_\gamma(T^{\frac{2\gamma}{2+\gamma}}(\log T)^{\frac{\gamma}{2+\gamma}})$ ($\beta<1/2$ for $\gamma<2/3$) + oblivious 2D-tape $O(T^{1/2}(\log T)^{1/4})$ | Five-vertex witness fixed by directed $D(v)$; incoming boundaries $|\partial_{\mathrm{in}}(R_j)|=O_\gamma(s^\gamma)$; single-region leaf eval with topological separator order; $O(B)$ trajectory oracle charged explicitly |
| **Theorem 1.2(1)** | `ag/67B` M2-1, `A.1`--`A.4`, `ag/67C` | Oracle-free fan-in-$2$ bounded-Euler-genus $\mathrm{CVP}(T)\in\mathrm{DSPACE}(O_{\tilde{g}}(T^{2/5}(\log T)^{1/5}))$ (arbitrary fan-out, no embedding) | Planar route: `FL` cyclic-arc fan-out-$\le 2$ ($\Delta\le 4, |V'|\le 3T$) + $T_{\le l_0}\to r^*$ avoiding cycle-pinching + $M^+$ + $T_M$-dart `SideOfCycle` + exact $|S|<3\sqrt{2m}<6\sqrt{m}$; genus route: `(Phase1_leaf_path, min(R))` fixes checkerboard $\Theta(T)$ blowup + $v_{\mathrm{out}}\in\partial$ |
| **Theorem 1.2(2) & Prop. 3.9** | `A.6`--`A.9`, `ag/67C` | Bounded-degree $K_h$-minor-free $\mathrm{CVP}(T)\in\mathrm{DSPACE}(O_{h,\Delta}(T^{2/5}(\log T)^{7/5}))$ + apex-grid splitting counterexample | Finite-$T$ uniform $s=\Theta(B^2/(h^3\Delta^3\log^4 T))$; Phase-2 boundary $\le\frac{\Delta}{3}|\partial_{\mathrm{init}}|=O_{h,\Delta}(T\log^3 T/B)$; explicit $\Delta\le 5$ $K_h$ minor from $K_6$-minor-free apex grid framing Open Problem 1 |
| **Theorem 1.3(1) & Prop. 4.1--4.2** | `ag/65A` Z1-3A, `ag/67B` Prop. M2-2.0 | Pure 1D $O(T^{2/5}(\log T)^{1/5})$; $d\ge 1$ with fixed read-only input heads $O_d(T^{\frac{2d}{3d+2}}(\log T)^{\frac{3d}{3d+2}})$ + elementary $(3^d+1)n^{\frac{d}{d+1}}$ separator + $h\ge 2$ obstruction | Moving read-only input head at $d=1$ gives $O(T^{2/5}(\log n)^{2/5}(\log T)^{1/5})=O(T^{2/5}(\log T)^{3/5})$; exact $2T$-step 2-tape $\to$ 2-head 1D interleaving; cross-tile intra-epoch coupling blocks naive multi-head spatial tiling |
| **Theorem 1.3(2)--(3) & Rem. 4.3** | `ag/67B` M2-2A, `audit.md`, `bank.md` | Non-oblivious $p$-tape/$h$-head $d$-D TMs & Bit-RAMs in $O_{k,d}(T^{2/3}(\log T)^{1/3})$; Word-RAMs in $O(T^{2/3}\log T)$ | Shared combined last-write map per aliased tape; full Bit-RAM opening record; completed address sum $\prod_{t,j}(\sum_x\widetilde{P}_{r,t,j})$ at step $(r-1)u+t$; zero bank copy; 1-bank compression ($C\le(n+T+2)^{O(1)}$) & credit to crypto-note 000162 |
| **Theorem 1.4** | `ag/67B` Cor. M2-2B, `audit.md §3` | Oblivious $p$-tape/$h$-head $d$-D TMs & Bit-RAMs in $O_k(\sqrt{T\log T})$ for all $d\ge 1$; oblivious Word-RAMs in $O(\sqrt{T}\log T)$ | Conditional-store counterexample resolved via compulsory RMW continuing public schedule past halt; $B=\max(|H_e|,|Z_e|)$; $O(\log T)$ stack/epoch incl. epoch ID $e\in[E]$ |

---

## Verification and Reproducibility Guide

All executable checks are standalone, zero-dependency Python 3 scripts (standard library only, run with `python3 -B`) accompanied by a zero-Mathlib Lean 4.37.1 module:

1. **Four-Bank Epoch-Batching, Five-Vertex Witness, Single-Head $d$-D TMs, & Oblivious 2D Square-Tile Cuts:**
   ```bash
   python3 -B ag/65-breakthroughs-wall-strike/verify_strike1_williams_and_a5.py
   ```
   `135,809` checks (`1,075,623` nested 4-bank $\mathbb{F}_{16}$ calls + `56,448` two-epoch $\mathbb{F}_8$ catalytic `EvalHistory`/`EvalTile` calls with masked address sums and intra-epoch revisits; 24 oblivious 2D trajectories; 5-vertex directed-boundary witness).

2. **Planar `FL` Fan-Out Reduction, 10/10 Lipton--Tarjan Branches, Multi-Head 2D TM, Zero-Copy Bit-RAM, & Oblivious RMW:**
   ```bash
   python3 -B ag/67-major-standalone-theorems/verify_planar_cvp_multihead_and_stack_book.py
   ```
   `4,871` de-inflated checks and over `4.79M` live zero-copy catalytic calls (`849,014` 4-bank $\mathbb{F}_{16}$ planar `CVP`, `412,870` aliased 2-head 2D TM, `3,378,996` literal in-bank Bit-RAM with multi-epoch `CleanLastWrite`, and `154,160` oblivious `LinearExtract` calls; 10/10 Lipton--Tarjan branches; Euler genus-0 fan-out reduction).

3. **Non-Orientable/Orientable Genus Planarization, Checkerboard Counterexample, Cluster Partitions, & Apex-Grid $K_h$ Minor:**
   ```bash
   python3 -B ag/67-major-standalone-theorems/verify_claude_standalone_audit_and_unification.py
   python3 -B claude/standalone-challenges/challenge_a_separator_checks.py
   ```
   `2,160` de-inflated audit checks (incl. `210` adversarial DFS/random/BFS trees on non-orientable $\mathbb{R}P^2$/Klein-bottle and orientable signed maps, diameter-180 torus+tail, 40 local cluster-naming trees, fan-out-480 hub minor, and two-scale $q=12, 24$ checkerboard counterexample) plus `46,452` separator/minor assertions.

4. **Companion Pure Lean 4.37.1 Mechanization (Module 18):**
   `ag/34-lean4-mechanization/GeometricCatalyticSimulation.lean` (zero Mathlib) mechanizes core algebraic and combinatorial component lemmas ($\mathbb{F}_{16}$ characteristic-$2$ extraction, 3-bank and 1-bank restoration, M2-2A degree safety, 5-vertex directed-boundary collision and uniqueness, planar fan-out degree/size bounds, exact rational exponent hierarchy, AM--GM saddle balances, and cellular Euler-characteristic cutting).
