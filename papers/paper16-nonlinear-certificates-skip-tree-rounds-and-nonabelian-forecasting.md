# Nonlinear Certificates, Overlapping Skip-Tree Rounds, Basis-Leaving $A_5$ Forecasting, and Self-Modifying Non-Abelian Table Walks

**Author:** Alexis Richardson, ConfigHub Inc. (`github.com/monadic/complexity`), with AI research assistance from Gemini Neon, ChatGPT Astra, and Claude Fable (December 2026)  
**Target arXiv Categories:** `cs.CC`, `cs.DS`, `cs.IT`, `math.CO`, `math.GR`  
**Compiled PDF:** [`paper16-nonlinear-certificates-skip-tree-rounds-and-nonabelian-forecasting.pdf`](https://monadic.github.io/complexity/pdfs/paper16-nonlinear-certificates-skip-tree-rounds-and-nonabelian-forecasting.pdf)  
**arXiv LaTeX Source:** [`paper16-nonlinear-certificates-skip-tree-rounds-and-nonabelian-forecasting.tex`](paper16-nonlinear-certificates-skip-tree-rounds-and-nonabelian-forecasting.tex)

---

## 1. The New Idea in Plain English

Suppose a non-abelian $A_5$ computation hides its Boolean output behind canceling block products so that every linear sketch and every bounded-round parity query looks completely uniform. First instincts pull in opposite directions. One might guess that nonlinear AND or quadratic follow-up certificates break parity blindness, that overlapping sibling rounds compress skip-tree depth to logarithmic, or that any non-abelian $A_5$ table walk defeats fast multi-tape algorithms.

Every one of those first instincts turns out to be half-true and half-false. Paper 16 settles all six regimes through sharp conservation laws paired with matching algorithmic escapes:

- **Derived-Length Ladder and Zero-Gain Plateaus:** We prove an exact derived-length extinction ladder and basis-leaving $A_5$ closure. We lift the zero-accuracy-gain plateau exponent on the unmodified $A_5$ binary tree to `0.720955576`, and reach $\gamma = 1$ via block-holonomy and $\mathbb{F}_{2^n}$ multi-inner-products.
- **Nonlinear Follow-Up Obstructions:** One-input topological splitting rules out nonlinear follow-up certificates with $g$ AND gates as well as Dickson quadratic suffixes.
- **Overlapping Skip-Tree Rounds:** We prove polynomial round lower bounds for arbitrarily overlapping skip-tree schedules. At the same time, asymmetric Hölder phase allocation lowers the literal $A_5$ upper-bound exponent from about $1.27 \times 10^7$ (balanced split, depth 8) to $201.85$ (asymmetric split, depth 22).
- **Tree Batch Pricing and Mixer-Free ROBPs:** We settle overlapped tree-schedule batch pricing and collapse mixer-free binary-tree ROBPs to polynomial width.
- **Static vs. Self-Modifying Table Walks:** Three-tape pointer doubling collapses every static walk, while basis-leaving self-modifying hub walks $\mathrm{HubMutWalk}_{A_5}$ defeat all known three-tape shortcuts.

---

## 2. Headline Results (Compared to Prior Work)

| Problem / Theorem Group | Prior Benchmark | New Bound / Result | Tight Control & Scope |
|---|---|---|---|
| **Basis-Leaving $A_5$ Commutator Rings & ROBP** (Sec. 2: Thms. 2.1, 2.3-2.4; Lem. 2.2) | Barrington derived-length depth; width-4 ($S_4$) accumulators | Exact extinction ladder $C_2, \mathbb{Z}/60\mathbb{Z}\,(1) < S_3, A_4\,(2) < S_4\,(3) < \mathrm{GL}_2(\mathbb{F}_3)\,(4) < A_5\,(\infty)$ (solvable collapse times hold for all $N \ge 4$; for $A_5$, non-collapse is proved at $N \in \{5, 7, 9, 10\}$ and $N = 2^k \ge 8$, with finite survival 18 at $N=4$ and 24 at $N=6$); constant $c=(2\,3\,4)$ 5-cycle closure $\mathcal{Q}_c(D)$ (degree $2^D$ over $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5, \mathbb{Q}$, all coarser products $= e$); exact ROBP width `60` ($> \lvert S_4\rvert = 24$) | Sylow $50/60$ escape; exhaustive $3{,}481$/$7{,}080$ background classification; aligned chains/trees run in $O(n)$ one-pass ($E_o = 0$); two-way $E_o = 0$; 3-tape adaptive $O(dn)$ & $O(dM\log^2 M)$ |
| **Zero-Accuracy-Gain Plateaus & Bias Law** (Sec. 3: Thms. 3.1, 3.3; Prop. 3.2) | Fair-coin random-order plateau $\log_2(4/3) \approx 0.4150$ | Heavy-First renewal reaches `0.6341` ($M=3$) and `0.6376` ($M=5$); 15-state rational automaton certifies $\gamma_{15} = 0.720955576$; height-3 $A_5$ ($\Omega(m/\log m)$) and $\mathbb{F}_{2^n}$ Multi-IP ($\Omega(m)$) achieve $\gamma = 1$; Universal Bias-Threshold Law $B \le \log_2((\delta 2^m + 1)/(1+\delta))$ | Random-order cap `0.4216`; $k = 4$ binary-subtree trap (`0.4955`); 1-bit `1-of-3` Boolean attractor ($\gamma = 0.5858$); exact equality on $\mathrm{AND}_m$ ($B = m - 1$) |
| **Nonlinear Follow-Up Certificates & Multi-Subtree Bellman** (Sec. 4: Thms. 4.1, 4.3-4.4; Prop. 4.2) | Naive $2g + r$ gate splitting; parity-only suffixes; $R < \infty$ bounds | One-input topological AND-splitting into disjoint affine subcells of codim $\le g + r$, precluding $g$ AND-gate and Dickson quadratic follow-up certificates ($2^{-c_R U}$ tail); first-batch lower bound, direct-sum local-marginal cap ($R = \infty$), zero-double-charging Bellman; height-5 $A_5$ ($\rho_5 = 0.5136$) & $\mathbb{F}_{2^n}$ Multi-IP hit $\gamma = 1, \kappa = \infty, R = \infty$ | Witness-identity side channel ($g = 1$, intrinsic $\mathrm{TV} = 0$); nonlinear prefix mass collapse $(2^g+1)^{-1}$; $\mathbb{F}_{2^n}$ Multi-IP has 0 exception prob. for $q < m/2$ and drops to $U = t$ at $q = m/2$ |
| **Overlapping Skip-Tree Rounds & Asymmetric Hölder Splits** (Sec. 5: Thms. 5.1, 5.3; Prop. 5.2) | Balanced $(R/2, R/2)$ split: $s^{12{,}674{,}691}$ at $L = 8$ | Five-line submartingale potential $\Psi(e) = (\sum k^{e_j})^{-\gamma}$ proves $R \ge s^{\ln k/\ln(1/(1-p))}$ for arbitrary overlapping schedules; asymmetric Hölder split on $L = 22$ bands lowers $s^{12{,}674{,}691}$ (balanced, $L = 8$) to $O(s^{201.85})$ (asymmetric, $L = 22$) | Strict small $k$ overlap gain $17/32 < 9/16$ ($k=2, p=1/2, r=R=4$); 1-round $q(v) \le c(v)$ & depth-2 identity; $O(s^{201.85})$ sits within `6.6%` of $L = 22$ lower bound $s^{189.40}$ |
| **Selector Batch Pricing & Mixer-Free Binary-Tree Collapse** (Sec. 6: Lem. 6.1; Thms. 6.2-6.4) | Naive non-overlapped tree schedules; fixed-order $2^{\Omega(N/\log N)}$ ROBP | Unconditional $R + Q \ge 2L - 2c$ ($d \le 2$); exact slope 1 for $s = 2$ (all $d \ge 2$); overlapped tree-schedule bound $Q(T) + \lvert B(T)\rvert \ge 2L$ + pipelined equality down to $R_{\min}(d)/L \to 0$; order-free bit-reversed binary-tree ROBP collapse $2^{\Omega(N/\log N)} \to O(N^3)$ | Residual $d = 3$ frontier narrowed to $\{(2,\le 13),(3,\le 12),(4,\le 11)\}$; physical cut $a \mid R$ retains full cross rank $m$ on `50%` of $l$ and preserves $\Omega(N^2/s_{\mathrm{space}})$ |
| **Self-Modifying $A_5$ Table Walks & Multitape Thresholds** (Sec. 7: Thms. 7.1-7.5) | Naive $O(dn)$ static walk; $C_5$ trapped naive mutation | Literal 3-tape pointer doubling collapses every static walk to $O(M\log^2 M\min(\log d,\log M) + \log d\log M)$; basis-leaving $\mathrm{MutWalk}_{A_5}$ & $\mathrm{HubMutWalk}_{A_5}$ close `Coll-Epoch-PD` and `SpecTree`; sparse-write space transitions $O(\sqrt{n}\log n) \to O(n^{2/3}\log^{1/3} n)$; single-constant $\mathrm{IP}_2$/$\mathrm{GIP}_p$ lower bounds | Uniform `Coll-Epoch-PD` $O((n+d\sqrt{n})\log^3 n)$ and `SpecTree` $O(dn/\log n)$; 20-sweep 3-tape Fibonacci $F_1 = 0$ relay vs. Sweep 21 jump; offline 2-tape $\Omega(n^{1+\epsilon})$ meets $\mathrm{DTIME}_{\mathrm{RAM}}$ threshold |

---

## 3. Why It Works (Conceptual Mechanism)

- **Topological AND-Splitting and Potential-Function Conservation:** Fixing a single affine input $u_j$ of each gate $G_j = u_j \land v_j$ in topological order reduces $G_j$ to either $0$ (when $u_j = 0$) or $v_j$ (when $u_j = 1$). Any fiber of $g$ AND gates and $r$ outputs therefore splits into at most $2^g$ disjoint affine subcells of codimension at most $g + r$. On skip trees, the weighted power-sum potential $\Psi(e) = (\sum_j k^{e_j})^{-\gamma}$ stays a submartingale under every overlapping sibling split by discrete Chebyshev, AM-GM, and two-weight Hölder inequalities. Asymmetric Hölder allocation then concentrates rounds on the heavy trigger branch instead of splitting 50/50.
- **Basis-Leaving Mutation and Pointer-Doubling Defenses:** Every proper subgroup of $A_5$ misses at least one conjugacy class of 5-cycles. Multiplying by a basis-leaving constant $\beta$ therefore escapes the absorbing $C_5$ trap that stalls naive mutations. Static pointer doubling breaks once table entries mutate along the walk. Adding an $O(\log n)$ cell alternating hub with pointer payloads shrinks collision-free epochs to $O(\log n)$ and defeats Four-Russians tree-batching at the same time.

---

## 4. Scope and Open Questions

- **Scope Boundaries:** Asymptotic probability, communication, and Turing-machine bounds are proved mathematically in Sections 2-7, while the six Python suites verify finite certificates, exact rational DPs, and literal three-tape runs, and the Lean 4 file mechanizes three parametric combinatorial/potential theorems rather than continuous real analysis or asymptotic TM semantics. Theorems 5.1 and 5.3 govern the band-skip and overlapping-sibling architecture. No super-quasilinear bound is claimed for unrestricted offline two-tape TMs, nor any claim on $\mathrm{L}$ vs. $\mathrm{P}$ or $\mathrm{P}$ vs. $\mathrm{PSPACE}$.
- **Open Frontiers:**
  1. *Unrestricted adaptive skip-tree rounds:* Outside the band-skip architecture, does saving factor $s = m/\mathbb{E}[Q]$ at $90\%$ accuracy on the $A_5$ binary tree still require $R = s^{\Omega(1)}$ rounds, or can an unrestricted adaptive protocol reach $R = O(\log s)$?
  2. *Full $d \ge 3$ slope-1 conservation:* Can multi-coset agreement families at $h \ge 2C - 1$ be ruled out to establish $R + Q \ge 2L$ for arbitrary global parities at every depth $d \ge 3$?
  3. *Exact plateau supremum $\gamma^*$ on the unmodified $A_5$ binary tree:* Narrow the remaining gap between certified $\gamma_{15} = 0.720955576$ (27-state `0.721129`) and sublinear first-gain witnesses ($\le 0.994842$).
  4. *Offline two-tape complexity of $\mathrm{HubMutWalk}_{A_5}(n, n)$:* Can a faster offline 2-tape or 3-tape algorithm beat naive $O(n^2\log n)$ scanning, or can $\mathrm{HubMutWalk}_{A_5}$ guide new offline time-space separations?

---

## 5. Executable & Formal Verification (PDF, Python, Pure Lean 4)

- **Compiled PDF & LaTeX Source:** [`paper16-nonlinear-certificates-skip-tree-rounds-and-nonabelian-forecasting.pdf`](https://monadic.github.io/complexity/pdfs/paper16-nonlinear-certificates-skip-tree-rounds-and-nonabelian-forecasting.pdf) compiled cleanly with `tectonic` (`0` errors, `0` warnings) from [`paper16-nonlinear-certificates-skip-tree-rounds-and-nonabelian-forecasting.tex`](paper16-nonlinear-certificates-skip-tree-rounds-and-nonabelian-forecasting.tex).
- **Standalone Python 3 Suites (6 suites, all exiting `0` under `python3 -B` in `10.97s` combined):**
  1. *Basis-Leaving $A_5$ Conjugation Suite* (`120` checks, `2.56s`): derived series ($N = 4..32$), 576-pair Sylow lemma, $\mathcal{Q}_c(1..3)$, $3{,}481$/$7{,}080$ exhaustive classification, ROBP width `60`, literal $O(n)$ and 3-tape adaptive TMs.
  2. *Zero-Gain Renewal & Bias Suite* (`56` checks, `0.49s`): exact $69/128$ block norm, $m = 1024$ Walsh entropy-drop witness, exact rational Heavy-First renewal ($M = 3, 5$), $k$ ary trap & `1-of-3` Boolean attractor, height-3 $A_5$ trace cert, Universal Bias-Threshold Law.
  3. *Nonlinear Splitting & Bellman Suite* (`5,654` checks, `1.81s`): `2,028` online erasure refinements, `191` nonlinear $g$ AND-gate fibers + side-channel and prefix controls, height-5 $A_5$ trace cert ($\rho_5 = 0.5136$), $\mathbb{F}_{2^n}$ $q = m/2$ phase transition.
  4. *Skip-Tree & 15-State Automaton Suite* (`23` groups, `4.48s`): 15-state rational automaton ($\gamma_{15} = 0.720955576$), exact rational DP verifying $\Psi(e) \le F(r, e)$ and $17/32 < 9/16$, depth-2 identity, asymmetric Hölder splits ($L = 8..22$).
  5. *Selector Batch-Price & Mixer-Free Suite* (`17,001` checks, `0.69s`): `1,022` $d=2$ hyperplanes, $s=2$ closure ($d=3..9$), overlapped tree DP, pipelined $R_{\min}(1..11)$, bit-reversed preorder-DFS ROBP, physical cut $a \mid R$ rank counts.
  6. *Self-Modifying $A_5$ Walk Suite* (`271` checks, `0.94s`): literal 3-tape tagged-merge-sort pointer doubling + $F_v$ shortcut, $C_5$ trap vs. basis-leaving orbits, `Coll-Epoch-PD`/`SpecTree` vs. $\mathrm{HubMutWalk}_{A_5}$, 20-sweep Fibonacci $F_1 = 0$ relay, single-constant $\mathrm{IP}_2$/$\mathrm{GIP}_p$ gadgets.
- **Pure Zero-Mathlib Lean 4.37.1 Mechanization:** `NonObliviousOneTapeAndBayesianLaws.lean` (`2,159` lines, zero external imports, zero `sorry`/`admit`/`axiom`/`unsafe`/`partial`/`opaque`/`native_decide`, `0` errors, `0` warnings under standard Lean core axioms only) mechanizing:
  1. `overlapped_tree_schedule_batch_bound` (Theorem 6.3(1))
  2. `and_splitting_affine_fiber_partition` (Theorem 4.1(1))
  3. `skip_tree_submartingale_and_dp_lower_bound` (Theorem 5.1)
