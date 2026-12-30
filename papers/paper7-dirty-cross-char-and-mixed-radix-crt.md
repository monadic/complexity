# Paper 7 · Pure Dirty-Tape Catalytic Tree Evaluation: Cross-Characteristic Conversion, Mixed-Radix MSB Folding, Constant-Depth $\mathrm{TC}^0$ Space Bounds, and Non-Polynomial Group-Program Obstructions

**Author:** Alexis Richardson, ConfigHub Inc. (`github.com/monadic/complexity`), with AI research assistance from Gemini Neon, ChatGPT Astra, and Claude Fable (December 2026)  
**Target arXiv Categories:** `cs.CC`, `math.GR`  
**arXiv LaTeX Source:** [`paper7-dirty-cross-char-and-mixed-radix-crt.tex`](paper7-dirty-cross-char-and-mixed-radix-crt.tex) · **PDF:** [`paper7-dirty-cross-char-and-mixed-radix-crt.pdf`](https://monadic.github.io/complexity/pdfs/paper7-dirty-cross-char-and-mixed-radix-crt.pdf)

---

## 1. The New Idea in Plain English

Cook and Mertz's catalytic tree evaluation algorithm (STOC 2024) stores intermediate node values inside borrowed "dirty" finite-field registers of prime power size. Williams (STOC 2025) then used tree evaluation to simulate deterministic time $T$ in $O(\sqrt{T\log T})$ space.

A subtle physical obstacle appears when you try to pack small-prime Chinese Remainder Theorem (CRT) digits onto **pure raw binary dirty tapes** $\{0,1\}^M$ with zero forbidden codewords. An odd prime $p_s$ never divides $2^K$, so naive coordinatewise packing leaves illegal bit strings that cannot be restored from arbitrary starting words.

Paper 7 solves pure dirty-tape binary tree evaluation for structured $\mathrm{TC}^0$ and $\mathrm{NC}^1$ node maps while charting exact algebraic obstructions on group-program evaluators:
- **Exact Cross-Characteristic Converters:** Whenever the target field has size at least 3, a uniform 2-call dirty-to-dirty converter succeeds. For binary targets, exact 2-call conversion satisfies the sharp companion threshold $2^b\mid\lvert R\rvert$, while bare binary ($\lvert R\rvert=1$) resolves in exactly 3 calls for all even widths $b\ge 2$.
- **Global Mixed-Radix MSB Folding:** Replacing per-coordinate field banks with three globally folded dirty tapes of $M$ bits evaluates constant-depth linear-width $\mathrm{TC}^0$ $\mathrm{TreeEval}(h,b)$ on pure $\{0,1\}^{6b+3M}$ tapes in $O((b+h)\log\log b)$ total bits. Under the tree-geometry parameter $T:=bh$ with $b=\sqrt{T}$, that bound becomes $O(\sqrt{T}\log\log T)$.
- **Non-Polynomial Group-Program Obstructions:** Paper 7 resolves the exact integer ($\mathbb{Z}$) $L=4$ metabelian module structure ($\mathbb{Z}^{450}$) and proves the universal nilpotency-class degree bound $\deg_{\mathbb{F}_2}(f)\le\kappa(G)$. It also establishes the exact metabelian call law $L^*_{\mathrm{metab}}(f) = d + 1$ across all $L$ for every normalized Boolean function of degree $d\ge 2$.

---

## 2. Headline Results (Compared to Prior Work)

Building on Cook and Mertz (2024), Williams (2025), Barrington (1989), and Ben-Or and Cleve (1992):

| Paper Result | Core Statement | Tight Controls & Boundaries |
|---|---|---|
| **Cross-Characteristic Converters & Bare Companion Thresholds (Thms. 2.1 and 2.2)** | In the unrestricted permutation model on finite nonempty $R$, 1 call suffices iff $p_s=p_j$ and every $\sigma_\ell\neq 0$; odd-prime to single-bit $\mathbb{F}_2$ conversion is impossible for any finite $L$ whenever $\lvert R\rvert$ is odd. Whenever $\lvert E\rvert\ge 3$, a uniform 5-line $\mathrm{AGL}_1(E)$ coloring converter achieves exact $L^*=2$. Targeting $\mathbb{F}_2^b\times R$ from any odd-order Abelian product $\prod A_i$ ($g_i\neq 0$) succeeds in 2 calls iff $2^b\mid\lvert R\rvert$. | At $L=3$, overlapping $A_4$ fiber updates prove exact $L^*(K^b\times\mathbb{F}_2^b)=3$ with zero companion bits ($\lvert R\rvert=1$) for every even $b\ge 2$ and odd $p\ge 3$. For odd $b\ge 3$, $\lvert R\rvert=2$ suffices in 3 calls; $\lvert R\rvert=1$ obeys $L^*\le 5$ universally and $L^*\le 4$ at $p=7$. |
| **Global Mixed-Radix MSB Folding & Linear-Width $\mathrm{TC}^0$ $\mathrm{TreeEval}$ (Thms. 3.1 and 3.2)** | Proves a per-coordinate transitive $p_s$ cycle obstruction against coordinatewise compression, then combines global MSB folding over all $b$ coordinates, Wilson homogenized telescoping over $\mathbb{F}_{p_s}$ (half-width $M=\lceil b\log_2 p_r\rceil+1$), fused two's-complement whole-word 3-to-2 CSA ($n'-2\le\frac{2}{3}(n-2)$), nested-threshold XOR, and 6-call homogenized $\mathbb{F}_4$ gates to evaluate constant-depth linear-width $\mathrm{TC}^0$ and full-rank linear-equality $\mathrm{TreeEval}(h,b)$ in $O((b+h)\log\log b)$ pure dirty bits. | Zero extra dirty banks across multi-layer $\mathrm{TC}^0$; Mode 1 uses $O(b\log b+h\log\log b)$ ($\Theta$ when $M_{\mathrm{range}}=b^{\Theta(1)}$); $8.00\times$ bank reduction at $M_{\mathrm{range}}=2b, b=2^{20}$ (excluding scratch); exact compiled C++17 frame widths `42, 52, 63, 67, 80, 97` b/lv for $r=3..8$. Under tree-geometry parameter $T:=bh, b=\sqrt{T}$, gives $O(\sqrt{T}\log\log T)$ (not unrestricted $\mathrm{DTIME}(T)$). |
| **Graded $L=4$ $\mathrm{NC}^1$ Compiler & Group-Program Obstructions (Thms. 4.1 and 4.2)** | Graded 3-step-solvable quotients $G_m^{\mathrm{grad}}(\Delta)$ and zero-recursion nested $L=4$ (plus hybrid $L=3$ Dickson with $2r$ bits of workspace) compile leveled linear-width $\mathrm{NC}^1$ $\mathrm{TreeEval}$ on pure $\{0,1\}^M$ tapes, obeying the AM-GM conservation law $\widetilde{\Phi}_{\mathrm{deg}}(m,\Delta)\ge 2/\log_2 3\approx 1.26186 > 1$ (necessary condition $\max(1,c/b)\log_2 L=o(\log b)$). | Exact integer ($\mathbb{Z}$) $L=4$ metabelian module $M_{\mathrm{gen}}(4)\cong\mathbb{Z}^{450}$ ($c_{2\text{-grp}}^*(3,L=4)=3$); universal nilpotent bound $\deg_{\mathbb{F}_2}(f)\le\kappa(G)$ forcing $c\ge\lceil\log_2 b\rceil$ lifted bits (sharp for all $b\ge 2$); exact metabelian law $L^*_{\mathrm{metab}}(f)=d+1$ for all $L$ and every normalized Boolean $f$ of degree $d\ge 2$ ($L^*=b+1$ on $\mathrm{AND}_b,\mathrm{OR}_b$). |
| **Companion Extensions (Rem. 5.1)** | Blocked fixed degree $d$ polynomial-threshold layers run in $O_d(b+h\log\log b)$ total space (eliminating $\log\log b$ from dirty banks via before/after root-buffer XOR); cyclic stepping of $2(d+1)$ calls cuts height-2 cubic $P=30$ calls from $66{,}366{,}722$ to $29{,}498{,}882$ at $37\text{ b/lv}$; derived-series unrolling covers fixed finite solvable groups ($A_5$ marks where derived-series unrolling stops). | Separate historical pre-cyclic telemetry (`14,896` internal-child high-bit observations / `12,184` entry-flag-zero out of `114.87M`) kept distinct from the cyclic build; no general $A_5$ space lower bound claimed. |

---

## 3. Why It Works (Conceptual Mechanism)

1. **Three-Element Field Coloring & Permutation Parity:** Consider targeting a lone $\mathbb{F}_2$ bit from an odd source prime when $\lvert R\rvert$ is odd. Odd cycles can never compose into an odd-parity transposition, ruling out any finite call count. Adding a third field element ($\lvert E\rvert\ge 3$) enables an explicit 5-line $\mathrm{AGL}_1(E)$ coloring whose two calls cancel the dirty shift cleanly. For even binary widths $b\ge 2$, pairing coordinates lets $A_4$ fiber updates reach $L^*=3$ with zero extra companion bits.
2. **Global Half-Width MSB Folding & CRT Compression:** For an odd prime, complete cycles cannot cover all $2^M$ binary words of fixed length. Complementing a word of $M$ bits whenever its high bit is set guarantees $B_{\mathrm{good}}>2^{M-1}$, and saving one entry flag lets us undo the fold after restoring digits and quotient. CRT splits polynomial-range threshold sums across $r=O(\log b/\log\log b)$ small primes of size $O(\log b)$. Whole-word 3-to-2 CSA and nested-threshold XOR compile reconstruction into depth $O(\log\log b)$ over $\mathbb{F}_4^b$, holding shared dirty banks to $O(b\log\log b)$ total bits and per-level stack control to $O(\log\log b)$ bits.
3. **Commutator Degree Ceilings:** Nilpotent groups of class $\kappa$ annihilate every iterated commutator of length $\kappa+1$, capping computed Boolean degree at $\kappa$. Metabelian groups have an Abelian derived subgroup, forcing at least $d+1$ calls to synthesize a normalized monomial of degree $d$. Any group program beating that call count must therefore leave the metabelian class.

---

## 4. Scope and Open Questions

- **Scope:** The $O((b+h)\log\log b)$ and $O(\sqrt{T}\log\log T)$ bounds hold specifically for structured constant-depth linear-width $\mathrm{TC}^0$ and fixed degree threshold (plus full-rank linear-equality) node maps under the geometric parameter $T:=bh$; they do not improve Williams's $O(\sqrt{T\log T})$ bound for unrestricted $\mathrm{DTIME}(T)$. Theorem 4.2(2)'s $c\ge\lceil\log_2 b\rceil$ governs lifted permutation actions on $\mathbb{F}_2\times\{0,1\}^c$ (not bank-entangling actions on all $2^{b+c+1}$ states).
- **Open Questions:**
  1. **Exact bare odd-width call complexity:** For odd $b\ge 3$ and $\lvert R\rvert=1$, close the gap $3\le L^*(K^b\times\mathbb{F}_2^b)\le 5$ ($\le 4$ at $p=7$).
  2. **Eliminating the remaining $\log\log b$ stack factor:** Can constant-depth linear-width $\mathrm{TC}^0$ $\mathrm{TreeEval}(h,b)$ run on pure dirty bit-tapes in $O(b+h)$ bits overall, removing the $O(\log\log b)$ per-level stack factor as well?
  3. **Group programs meeting the AM-GM composition condition:** Does any family of single-block catalytic group programs on $\mathrm{AND}_b$ satisfy $\max(1,c(b)/b)\log_2 L(b) = o(\log b)$ (necessarily non-nilpotent, derived length $\ge 3$ or non-solvable, exponential linear dimension, and 2-rank $b^{1-o(1)}$)?

---

## 5. Executable & Formal Verification (PDF, Python, Pure Lean 4)

- **Manuscript & PDF:** [`paper7-dirty-cross-char-and-mixed-radix-crt.tex`](paper7-dirty-cross-char-and-mixed-radix-crt.tex) (compiled cleanly via Tectonic to `paper7-dirty-cross-char-and-mixed-radix-crt.pdf`).
- **Python 3 & Zero-Recursion C++17 Verification Suites (`python3 -B`; `g++ -O3 -std=c++17 -Wall -Wextra -Werror`):**
  - `nested_l4_and_dirty_lift.cpp` & `verify_nested_nonpoly_and_dirty_lift.py`: graded $G_m^{\mathrm{grad}}(\Delta)$, nested $L=4$ / hybrid $L=3$ `TreeEval`, AM-GM scan, exact Magnus $b=4$ module checks, $c_{2\text{-grp}}^*(3,L=4)=3$, and `110/110` prime-pair $L=2$ checks.
  - `mixed_radix_crt_treeeval.cpp` & `verify_alternation_and_crt_compression.py` (Suite 1): global MSB folding, zero residual scratch, always-run inverse call (`70,308` flips).
  - `tc0_threshold_mixed_radix.cpp` & `verify_tc0_mixed_radix.py`: unified 5-line converter (`162,672` checks), Wilson telescoping, fused CSA+carry-out DAGs at $P=6,30,210,2310$ (compiled frame widths `42, 52, 63, 67, 80, 97` b/lv across $r=3..8$), multi-limb $M=76$ (`191,457` flips), and depth-2 $\mathrm{TC}^0$ zero-extra-bank verification.
  - `verify_open_frontiers_41b.py` (Suites 1 to 3): `112,432` bare 3-call even/odd companion checks, nilpotent $W_3$ $\mathrm{AND}_4$ sharpness, and metabelian annihilation.
  - `tiles_height2_cubic_audit.cpp` & `verify_tiles_audit.py`: Wilson $7.11\times$ comparison and cyclic $2(d+1)$ call reduction (`66,366,722` $\to$ `29,498,882` calls at $37\text{ b/lv}$).
- **Pure Lean 4.37.1 Mechanization (`3,461` LOC combined, `113` theorems/lemmas, zero imports, zero Mathlib, zero `sorry`, standard Lean core axioms only; scoped line-by-line in Paper 7 Table 2):**
  - `DirtyCrossCharLift.lean` (`1,725` lines, `43` theorems, `7` flagships): `case1_dihedral_L2_exact`, `case2_a4_monodromy_L2_exact`, `case3_agl1_monodromy_L2_exact`, `agl1_uv_exists_all_odd_primes`, `L1_order_obstruction`, `odd_to_F2_parity_obstruction`, and `global_mixed_radix_complement_safe`.
  - `UnifiedConverterAndCompanion.lean` (`1,736` lines, `70` theorems, `5` flagships): the unified 5-line coloring converter (`L323 to 342` + negation conjugacy `shiftBwd_eq_negSrc_shiftFwd_negSrc` at `L279`), `homogenized_deg2_6call_gate_exact` (`[propext]` only), `companion_commuting_subgroups_exact`, `nested_threshold_xor_and_twos_complement_exact`, and `wilson_homogenized_degree_extraction`.
