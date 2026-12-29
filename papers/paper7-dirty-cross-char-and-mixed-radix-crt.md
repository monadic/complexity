# Pure Dirty-Tape Catalytic Tree Evaluation: Cross-Characteristic Conversion, Mixed-Radix MSB Folding, Constant-Depth $\mathrm{TC}^0$ Space Bounds, and Non-Polynomial Group-Program Obstructions

**Authors:** Technical review copy (Author review and public staging pending, December 2026)  
**arXiv LaTeX Source:** [`paper7-dirty-cross-char-and-mixed-radix-crt.tex`](paper7-dirty-cross-char-and-mixed-radix-crt.tex)

---

## Abstract

We develop pure dirty-tape catalytic evaluators (arbitrary starting words in $\{0,1\}^M$, zero forbidden codewords, bit-for-bit restoration) for structured $\mathrm{TreeEval}(h,b)$ instances and prove sharp algebraic obstructions governing non-polynomial catalytic group programs:

1. **Cross-Characteristic Dirty-to-Dirty Conversion and Exact Companion Thresholds (Theorems 2.1 & 2.2):** For nonzero $\sigma\in E^b$ on finite nonempty ancillary sets $R$, $1$ call suffices in the unrestricted permutation model iff $p_s=p_j$ and every $\sigma_\ell\neq 0$ (distinct primes suffice for the order obstruction, not necessary when some $\sigma_\ell=0$, e.g. $(1,0)$ over $\mathbb{F}_3$ forces $L^*=2$), and odd-to-lone-$\mathbb{F}_2$ conversion is impossible for any finite $L$ whenever $|R|$ is odd (including bare $|R|=1$) by permutation parity. Whenever $|E|\ge 3$, a uniform five-line $\mathrm{AGL}_1(E)$ coloring converter (whose fiber maps align with examples in $D_{2p_j}$, $A_4$, and $\mathrm{AGL}_1(\mathbb{F}_{p_j})$, with arbitrary $\sigma_\ell\in E$, and acting on an invariant $\mathbb{F}_2$-plane $V\subset\mathbb{F}_{2^e}$ via additive identification $V\cong\mathbb{F}_4$ fixing a complement) achieves exact $L^*=2$ whenever $\sigma\neq 0$ and either $p_s\neq p_j$ or some $\sigma_\ell=0$. Targeting $\mathbb{F}_2^b\times R$ from any odd-order Abelian product $\prod_{i=1}^b A_i$ with nonzero shifts $g_i\neq 0$ succeeds in $2$ calls iff $2^b\mid |R|$ (sufficiency holds for arbitrary composite odd orders via $R\cong\mathbb{F}_2^b\times R'$ and cyclic $3$-coloring). At $3$ calls, an overlapping construction with fiber updates in $A_4$ sharing $\langle\pi_0\rangle$ (the full generated groups contain $M_1 X_1, Z_2 M_2$ of order $2p\ge 6$, impossible in $A_4$) proves exact $L^*(K^b\times\mathbb{F}_2^b)=3$ with zero companion bits ($|R|=1$) for every even $b\ge 2$, every odd $p\ge 3$, and every sign pattern; for odd $b\ge 3$, $|R|=2$ suffices in $3$ calls, while $|R|=1$ obeys upper bounds $L^*\le 5$ universally (pre-scalings $(1,1,-2^{-1})$ inducing zero-sum shifts $(1,1,-2)$) and $L^*\le 4$ at $p=7$ (using alternate-target $2$-call passes on remaining pairs).
2. **Global Mixed-Radix MSB Folding, Wilson Telescoping, and Linear-Width $\mathrm{TC}^0$ $\mathrm{TreeEval}$ (Theorems 3.1 & 3.2):** After proving a per-coordinate transitive-$p_s$-cycle obstruction against coordinatewise bank compression, we combine global $b$-coordinate high-bit (MSB) folding (undoing the saved entry flag after original digits and quotient are restored, zero $B_{\mathrm{good}}$ cutoff table, zero residual scratch, always-run inverse second call), Wilson homogenized telescoping over $\mathbb{F}_{p_s}$ (zero scaling, $p_s$ shifts, no $\mathbb{F}_{p_s^2}$ in Mode~2, half-width $M=\lceil b\log_2 p_r\rceil + 1$), and a fused two's-complement whole-word 3-to-2 CSA ($n'-2\le\frac{2}{3}(n-2)$; exact $7$ whole-word rounds at $r=7$ primes) plus parallel carry-out, nested-threshold XOR, dense before/after difference step, and $6$-call homogenized $\mathbb{F}_4$ gates. This evaluates all constant-depth linear-width $\mathrm{TC}^0$ and full-rank dense linear-equality $\mathrm{TreeEval}(h,b)$ instances on pure dirty $\{0,1\}^{6b+3M}$ bit-tapes (zero extra banks for multi-layer $\mathrm{TC}^0$, Mode~1 using $O(b\log b+h\log\log b)$ generally and $\Theta(b\log b+h\log\log b)$ when $M_{\mathrm{range}}=b^{\Theta(1)}$, up to $8.00\times$ bank reduction at $M_{\mathrm{range}}=2b, b=2^{20}$ excluding scratch, exact compiled C++17 single-layer frame widths `42, 52, 63, 67, 80, 97` bits for $r=3..8$) in $O((b+h)\log\log b)$ bits, giving $O(\sqrt{T}\log\log T)$ under the structural tree-geometry substitution $T:=bh, b=\sqrt{T}$ (specifically for structured $\mathrm{TC}^0$, where $T$ is a tree-size parameter rather than evaluator running time, not unrestricted $\mathrm{DTIME}(T)$).
3. **Graded Nested $L=4$ $\mathrm{NC}^1$ Compilation, AM--GM Conservation, and Group-Program Obstructions (Theorems 4.1 & 4.2):** Graded quotients $G_m^{\mathrm{grad}}(\Delta)$ (full-ring $3$-step-solvable $2$-group proof; linear $c(m,3)=m+1$ for cubics $x_0 g(x')$; full ANF extraction $f=f(0)\oplus\ell(x)\oplus\bigoplus_{i=1}^{m-3} x_i g_i\oplus f_{\mathrm{tail}}$ folding $z^{\ell(x)}$ into one central output-flip factor at all arities $m\ge 2$ with zero extra width, giving $c_2=1, c_3=3, c_m$ for $m\ge 3$) and a zero-recursion nested $L=4$ (simultaneous direct-product layer lift on shared source $H$, plus hybrid $L=3$ Dickson with $2r$-bit workspace and direct $r=0$ linear output, leaving $3/4$ remaining calls per quadratic layer) compiler evaluate leveled linear-width $\mathrm{NC}^1$ $\mathrm{TreeEval}$ on pure $\{0,1\}^M$ bit-tapes, yet obey an explicit tree-composition AM--GM conservation law $\widetilde{\Phi}_{\mathrm{deg}}(m,\Delta)\ge 2/\log_2 3\approx 1.26186 > 1$ (necessary single-block condition $\max(1,c/b)\log_2 L = o(\log b)$). Complementing this, we prove exact-$\mathbb{Z}$ general $L=4$ metabelian module structure ($M_{\mathrm{gen}}(4)=\ker\partial/N_{\mathrm{gen}}(4)\cong\mathbb{Z}^{450}$ torsion-free with explicit Magnus cocycle $v_{gh}=v_g+\pi(g)v_h$, $s, N_{\mathrm{gen}}$ definitions and rational-span verification, exact $c_{2\text{-grp}}^*(3,L=4)=3$), a universal nilpotency-class degree bound $\deg_{\mathbb{F}_2}(f)\le\kappa(G)$ for all $L\ge 1$ forcing $c\ge\lceil\log_2 b\rceil$ lifted bits (sharp for every $b\ge 2$ on $\mathbb{F}_2\times\mathbb{Z}_{2^{\lceil\log_2 b\rceil}}$), and an exact all-$L$ metabelian call theorem proving $L^*_{\mathrm{metab}}(f) = d + 1$ for every normalized Boolean function $f$ of degree $d\ge 2$ ($L^*=b+1$ on $\mathrm{AND}_b,\mathrm{OR}_b$ for $b\ge 2$).
4. **Component-Level Lean~4 Scope and Companion Extensions (Section 5):** Table 3 records the exact component-level scope of zero-Mathlib Lean~4.37.1 Modules~11 and~13 (separating kernel-checked algebraic lemmas from surrounding hand arguments); Remark 5.1 summarizes the blocked fixed-degree-$d$ multi-layer threshold bound $O_d(b+h\ell)$ (defining $J, F_{J,k}, H, U$, $O_d(\log\log b)$ suspended labels, and the before/after XOR root-output buffer trick, eliminating the $\log\log b$ factor on dirty banks for structured inputs), the cyclic $2(d+1)$-call reduction cutting height-$2$ cubic $P=30$ two-root calls from $66{,}366{,}722$ to $29{,}498{,}882$ at $37\text{ b/lv}$, the separate historical pre-cyclic internal-child MSB telemetry probe ($14{,}896$ internal-child high-bit observations / $12{,}184$ entry-flag-zero out of $114.87\mathrm{M}$ total, distinct from the revised cyclic build), and accurately scoped finite solvable-group unrolling (where $A_5$ marks where the derived-series method stops, without giving a general $A_5$ space lower bound).

---

## Theorem Summary Table

| Paper Result | Source Report Theorem | Core Statement | Key Audited Constant / Repair |
|---|---|---|---|
| **Theorem 2.1** | `ag/38` N38-4 & `ag/41A` N41-1(1) | Exact $L=1$ iff ($p_s=p_j$ and $\forall\ell,\sigma_\ell\neq 0$), $\mathbb{F}_2$ parity limit (odd $|R|$ / bare), uniform $5$-line $\mathrm{AGL}_1(E)$ coloring converter | Finite nonempty $R$; $(1,0)$ over $\mathbb{F}_3$ needs $2$ calls; invariant $\mathbb{F}_2$-plane $V\subset\mathbb{F}_{2^e}$ via additive $V\cong\mathbb{F}_4$ fixing a complement; monodromies as fiber examples |
| **Theorem 2.2** | `ag/41A` N41-1(2) & `ag/41B` N41-3 | Exact $2$-call companion iff $2^b\mid |R|$ (all odd-order Abelian $\prod A_i$ with $g_i\neq 0$) and exact $L^*=3$ bare even-width resolution | Sufficiency via $R\cong\mathbb{F}_2^b\times R'$ + cyclic $3$-coloring; fiber updates in $A_4$ ($M_1 X_1, Z_2 M_2$ have order $2p\ge 6$, impossible in $A_4$); odd $b\ge 3$ pre-scalings $(1,1,-2^{-1})$ inducing shifts $(1,1,-2)$ + alternate-target $2$-call passes at $p=7$ |
| **Theorem 3.1** | `ag/40` N40-1(1--2) & `ag/41A` N41-2(1) | Per-coordinate transitive-$p_s$-cycle obstruction, Wilson homogenized telescoping over $\mathbb{F}_{p_s}$, half-width global MSB folding | Undo saved MSB flip after restoring digits & quotient; $B_{\mathrm{good}}>2^M-Q\ge 2^{M-1}$; extension masks $U$ with $W\in\mathbb{F}_{p_s}$ |
| **Theorem 3.2** | `ag/40` N40-1(3--4) & `ag/41A` N41-2(2--4) | Whole-word 3-to-2 CSA ($n'-2\le\frac{2}{3}(n-2)$, $7$ rounds at $r=7$) + carry-out + nested XOR + dense before/after diff $\implies O((b+h)\log\log b)$ | Mode~1 $O(b\log b+h\log\log b)$ generally ($\Theta$ for $M_{\mathrm{range}}=b^{\Theta(1)}$); exact compiled C++17 frame table `42,52,63,67,80,97` b/lv ($r=3..8$); $O(d_0\log(W/b))$ superlinear width; audited zero-cache C++ scope |
| **Theorem 4.1** | `ag/38` N38-1 & N38-2 | Graded $G_m^{\mathrm{grad}}(\Delta)$ (full-ring solvability, $c(m,3)=m+1$ for $x_0 g(x')$, full ANF linear extraction + $z^{\ell(x)}$ at all $m\ge 2$), simultaneous layer lift & $2r$-bit Dickson, AM--GM | Self-contained factorization + separate source charge; $r=0$ linear direct; $2r$-bit Dickson workspace distinct from $4$-call $c_2=1$; $3/4$ remaining fraction; necessary condition $\max(1,c/b)\log_2 L = o(\log b)$ |
| **Theorem 4.2** | `ag/38` N38-3, `ag/41B` N41-4A/4B, `metabelian.md` | Exact-$\mathbb{Z}$ $L=4$ metabelian ($M_{\mathrm{gen}}(4)=\ker\partial/N_{\mathrm{gen}}(4)\cong\mathbb{Z}^{450}$), all-$L$ nilpotent ($\deg\le\kappa$, sharp all $b\ge 2$), exact all-$L$ metabelian $L^*=d+1$ | Explicit Magnus cocycle $v_{gh}=v_g+\pi(g)v_h$, $s,N_{\mathrm{gen}}$ + rational-span check; $f=0$ dispatched; sharp nilpotent lifted width for every $b\ge 2$; exact metabelian $L^*=d+1$ ($b+1$ on $\mathrm{AND}_b,\mathrm{OR}_b$); $L=1,2,3$ degree sequence `1,1,2` |

---

## Verification and Reproducibility Guide

All executable suites are standalone zero-dependency C++17 (strict zero-recursion explicit `BitStack`, compiled with `g++ -O3 -std=c++17 -Wall -Wextra -Werror`), Python~3 (stdlib only, `python3 -B`), and zero-Mathlib Lean~4.37.1 files:

1. **Graded Nested $L=4$ $\mathrm{NC}^1$, Magnus $b=4$, and $L=2$ Converters (`ag/38`):**
   ```bash
   g++ -O3 -std=c++17 -Wall -Wextra -Werror ag/38-nested-nonpoly-treeeval-and-group-walls/nested_l4_and_dirty_lift.cpp -o /tmp/ag38 && /tmp/ag38 && rm -f /tmp/ag38
   python3 -B ag/38-nested-nonpoly-treeeval-and-group-walls/verify_nested_nonpoly_and_dirty_lift.py
   ```
2. **Global Mixed-Radix MSB Folding (`ag/40`):**
   ```bash
   g++ -O3 -std=c++17 -Wall -Wextra -Werror ag/40-alternation-ph-and-crt-bank-compression/mixed_radix_crt_treeeval.cpp -o /tmp/ag40 && /tmp/ag40 && rm -f /tmp/ag40
   python3 -B ag/40-alternation-ph-and-crt-bank-compression/verify_alternation_and_crt_compression.py
   ```
3. **Unified 5-Line Converter, Wilson Half-Width Folding, and Linear-Width $\mathrm{TC}^0$ $\mathrm{TreeEval}$ (`ag/41A`):**
   ```bash
   g++ -O3 -std=c++17 -Wall -Wextra -Werror ag/41-tc0-mixed-radix-and-open-frontiers/tc0_threshold_mixed_radix.cpp -o /tmp/ag41a && /tmp/ag41a && rm -f /tmp/ag41a
   python3 -B ag/41-tc0-mixed-radix-and-open-frontiers/verify_tc0_mixed_radix.py
   ```
4. **Bare $3$-Call Companion Resolution, Nilpotent & All-$L$ Metabelian Obstructions (`ag/41B`), and Height-$2$ Cubic Tiles Verification (`ag/41C`):**
   ```bash
   python3 -B ag/41-tc0-mixed-radix-and-open-frontiers/verify_open_frontiers_41b.py
   g++ -O3 -std=c++17 -Wall -Wextra -Werror ag/41-tc0-mixed-radix-and-open-frontiers/tiles_height2_cubic_audit.cpp -o /tmp/ag41c && /tmp/ag41c && rm -f /tmp/ag41c
   python3 -B ag/41-tc0-mixed-radix-and-open-frontiers/verify_tiles_audit.py
   ```
5. **Zero-Mathlib Lean~4.37.1 Mechanization (`ag/34`, Modules~11 & 13):**
   ```bash
   lean ag/34-lean4-mechanization/DirtyCrossCharLift.lean
   lean ag/34-lean4-mechanization/UnifiedConverterAndCompanion.lean
   ```
