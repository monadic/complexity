# Paper 6 · Catalytic Multiply-Accumulate Complexity: Exact Scalar Quadratics, Clean-Slack Thresholds, and Sub-$\log_2 3$ Width-3 Product Trees

**Author:** Alexis Richardson, ConfigHub Inc. (`github.com/monadic/complexity`), with AI research assistance from Gemini Neon, ChatGPT Astra, and Claude Fable (December 2026)  
**Target arXiv Categories:** `cs.CC`, `math.AC`  
**arXiv LaTeX Source:** [`paper6-catalytic-algebraic-pebbling.tex`](paper6-catalytic-algebraic-pebbling.tex) · **PDF:** [`paper6-catalytic-algebraic-pebbling.pdf`](https://monadic.github.io/complexity/pdfs/paper6-catalytic-algebraic-pebbling.pdf)

---

## 1. The New Idea in Plain English

Cook and Mertz (STOC 2024) showed that borrowing "dirty" registers initialized to arbitrary unknown values $\tau_0,\dots,\tau_{c-1}$ (and restoring them identically at the end) lets algebraic straight-line programs evaluate trees using far less clean space than classical black pebbling suggests; Williams (STOC 2025) applied tree evaluation to deterministic time simulation. But what is the **exact multiplicative cost** (number of reversible multiply-accumulate steps $R_i \leftarrow R_i + \alpha R_j R_k$, $i\notin\{j,k\}$) of computing formal polynomials in this zero-oracle catalytic register model $\mathrm{CatReg}_{\mathbb{F}}(s,c)$ over an arbitrary field $\mathbb{F}$?

Paper 6 develops an all-degree homogeneous Jacobian transport calculus valid in every field characteristic, pinning down exact MAC optima for scalar and multi-output quadratics, improving Ben-Or and Cleve's classical width-$3$ $O(N^2)$ product-tree bound strictly below $O(N^{\log_2 3})$ over **every** field including $\mathbb{F}_2$, and proving an unconditional all-characteristic $+1$-MAC separation $T_{\mathrm{MAC}}(f;1,c)\ge 2M$ on degree-$2^M$ polynomials against clean zero-garbage's exact $2M-1$.

---

## 2. Headline Results (Compared to Prior Work)

Building on Ben-Or and Cleve (1992), Bennett's reversible pebbling (1989), Buhrman--Cleve--Koucký--Loff--Speelman (2014), Cook--Mertz (2024), and Strassen (1969):

| Paper Result | Core Statement | Comparison / Sharp Boundary |
|---|---|---|
| **Exact Scalar Homogeneous Quadratics (Thm. 3.1; Lem. 3.3)** | For every nonzero scalar homogeneous quadratic $Q(z)$ of product length $p$ and square-only length $d$: exact MAC optimum is $p+2$ at $(s=1,c\ge 2)$ strict ($p+3$ over $\mathbb{F}_2$ for odd $p$), $p+1$ at $(s=2,c\ge 1)$ strict, $\min(p+1,d)$ at $(s=2,c\ge 1)$ with squares, $d$ (or impossible) at $(s=2,c=0)$, and $p$ at $s\ge 3$, uniformly in finite $c$. | Active-column polar-saturation rigidity characterizes $\mathrm{IP}_r$ at $s=2$. Arbitrary $Q$ at $s=1$ with squares allowed is left open in general, while $\mathrm{IP}_r$ settles both regimes. |
| **Multi-Output Clean-Slack Thresholds & Binary $(x_1 y_1, x_2 y_2)$ (Thms. 4.1, 4.4; Prop. 4.2)** | For $k$ disjoint inner products $(\mathrm{IP}_{r_0},\dots,\mathrm{IP}_{r_{k-1}})$ ($R=\sum r_a$), clean slack $\sigma=s-k$ yields exact $R$ ($\sigma\ge 2$), exact $R+1$ ($\sigma=1$, except $k=1,c=0$), and $\ge R+2$ ($\sigma=0$), uniformly in finite $c$. For $(x_1 y_1, x_2 y_2)$ at $s=2$: $\ge 5$ unconditionally (exact $5$ for $|\mathbb{F}|\ge 3,c\ge 1$), exact $6$ over $\mathbb{F}_2$ at $c=1$. | $n\times n$ MatMul achieves $\le R_{\mathrm{MM}}(n)+2n+4$ even at $\sigma=0,c=0$ ($9$ MACs for $2\times 2$ MatMul at $s=5,c=1$ over $\mathbb{F}_5$). Binary $c=1$ checked exhaustively across all $5$-MAC configurations (including zero products and all $121$ unretained clean products); $(3,2,0)$ ruled out analytically for all $c\ge 1$. |
| **Twin-Pass Linear Compiler (Thm. 5.2)** | Over every field including $\mathbb{F}_2$, $P_d=x_1\cdots x_d$ takes $7d-10$ MACs at $(s=1,c=d)$ and $O(N^{1+\varepsilon})$ MACs at constant catalytic width $c=m$. | Rules out uniform-in-$c$ superlinear MAC lower bounds on $P_N$. |
| **Sub-$\log_2 3$ Three-Tier Width-3 Compiler & Nonlinear DAGs (Thms. 5.3--5.4)** | Three-tier $(\mathcal{T},\mathcal{S},\mathcal{D})$ parallelogram-cancellation compiler in $\mathrm{CatReg}_{\mathrm{bilin},\mathbb{F}}(1,2)$ evaluates $P_N$ in $O(N^{1.545701})$ MACs and complete binary product-sum trees $F_h$ in $O(M^{1.654175})$ MACs over every field including $\mathbb{F}_2$. | Strictly improves both Ben-Or--Cleve's $O(N^2)$ and $\log_2 3\approx 1.584963$ at minimal strict width $w=3$. On iterated squaring $S_M$: $4M-2$ MACs in char $2$ ($c=M$); in other cases ($S_M$ in char $\neq 2$ or bilinear $B_M$), current $s=1$ constructions use exponentially many MACs ($O(3^M)$, $O(3.147431^M)$, or $O(M\cdot 2^M)$ at $c=M+1$) vs. Bennett's $O(M^{\log_2 3})$ clean log-width bound; the gap to the linear lower bound remains open. |
| **Higher-Degree Lower Bounds & All-Char $+1$-MAC Separation (Thms. 6.3--6.4; Rem. 6.5)** | Exact restoration forces $T_{\mathrm{MAC}}(P_3;1,c)\ge 5$ (ruling out double-dirty last MACs at $m=5$), $T_{\mathrm{MAC}}(P_4;1,c)\ge 5$, $T_{\mathrm{MAC}}(P_d;1,c)\ge d$, and unconditionally $T_{\mathrm{MAC}}(f;1,c)\ge 2M$ for every nonzero degree-$2^M$ formal polynomial ($M\ge 2$) over **every** characteristic (incl. char $2$ with squares), uniformly in finite $c$. | Strictly separates catalytic $s=1$ ($\ge 2M$) from all-clean zero-garbage's exact $2M-1$ on $x_0^{2^M}, S_M, B_M$. Remark 6.5 notes that $\tau=0$ compiles any $m$-MAC program into an $O((m+1)(n^2+m+1))$-gate arithmetic circuit, transferring conditional formal circuit lower bounds (e.g. for $\mathrm{HC}_n$) directly to $m$. |

---

## 3. Why It Works (Conceptual Mechanism)

1. **Homogeneous Jacobian Transport & Clean Subspace:** Tracking the linearized transition matrices $J_t$ back from the final clean output registers projects the entire program onto a clean subspace of dimension $s$. With two clean registers, at least one distinct source of a retained MAC carries a nonzero dirty direction; with one clean register, both dirty parts are independent, letting us impose independent constraints across two retained gates to eliminate products and force $+1$ or $+2$ extra MACs.
2. **Parallelogram Shift Cancellation (Three-Tier Width 3):** Classical Ben-Or--Cleve commutators recurse on four full sub-calls ($O(N^2)$) because each child call restores all auxiliary registers before the next product. Introducing two lighter helper tiers $\mathcal{S}$ and $\mathcal{D}$ that leave controlled input-only shifts $(Q_P,R_P)$ behind (and cancelling those shifts pairwise around an asymmetric parallelogram where $R_U R_V = 0$) lowers the MAC exponent to $\alpha_3\approx 1.545701 < \log_2 3$ over every field.
3. **Homogeneous Tail Collapse & Transcendental Linearization:** Undoing a MAC leaves its sources unchanged, so stepping backward from a degree-$2^M$ target at $s=1$ caps surviving lower degrees by repeated doubling. At $2M-1$ MACs, the homogeneous tail collapse (mechanized in Lean 4) forces pure leading forms in the inputs alone, and introducing a transcendental parameter $t\in\mathbb{F}(t)$ exposes an irreconcilable coefficient dependence in the final inverse product, forcing $\ge 2M$ MACs in every characteristic.

---

## 4. Scope and Open Questions

- **Scope:** All lower bounds apply to formal polynomial computation in the zero-oracle reversible register model $\mathrm{CatReg}_{\mathbb{F}}(s,c)$ with linear operations free in the MAC count; Remark 6.5's superpolynomial discussion is conditional on formal arithmetic circuit lower bounds in fixed characteristic.
- **Open Questions:**
  1. **Tight $P_3$ MAC complexity at $s=1$:** Close the bracket $5\le T_{\mathrm{MAC}}^*(x_1 x_2 x_3;1,2)\le 9$ ($|\mathbb{F}|\ge 3$; $\le 10$ over $\mathbb{F}_2$), starting with non-double-dirty last MACs at $m=5$.
  2. **Remaining $\sigma=0$ multi-output subcases:** Settle $(x_1 y_1,x_2 y_2)$ over $\mathbb{F}_2$ at $s=2,c\ge 2$ (non-block-separated schedules such as $(2,2,1)$) and the remaining narrow subcases of $(\mathrm{IP}_{r_0},\mathrm{IP}_{r_1})$ and $(x_1 y_1,x_2 y_2,x_3 y_3)$.
  3. **Superlinear lower bounds at fixed strict width $w=3$:** Does $P_N$ require $\omega(N)$ MACs in $\mathrm{CatReg}_{\mathrm{bilin},\mathbb{F}}(1,2)$?
  4. **High-$\tau$-degree exponential-degree DAGs:** Bridge the gap on $S_M$ ($\mathrm{char}\neq 2$) and $B_M$ at $s=1$ between the linear lower bound $2M$ (Theorem 6.4) and the exponential constructions $O(M\cdot 2^M)$ / $O(3^M)$ / $O(3.147431^M)$.

---

## 5. Executable & Formal Verification (PDF, Python, Pure Lean 4)

- **Manuscript & PDF:** [`paper6-catalytic-algebraic-pebbling.tex`](paper6-catalytic-algebraic-pebbling.tex) (compiled cleanly via Tectonic to `paper6-catalytic-algebraic-pebbling.pdf`).
- **Python 3 Verification Suites (stdlib only, `python3 -B`):**
  - `verify_catalytic_algebraic_pebbling.py`, `verify_catalytic_pebbling_wave2.py`, and `verify_catalytic_pebbling_wave3.py`: exact symbolic finite-field verification of scalar quadratics, clean-slack thresholds, Twin-Pass linear compilers, Three-Tier width-$3$ schedules, and degree-$2^M$ lower-bound controls.
- **C++17 Exhaustive Binary Search:** `wave3_search.cpp` / `p6binary.cpp` confirming the exact $6$-MAC binary optimum for $(x_1 y_1,x_2 y_2)$ at $s=2,c=1$ over $\mathbb{F}_2$.
- **Pure Lean 4.37.1 Mechanization (zero imports, zero Mathlib, zero `sorry`, standard Lean core axioms only):**
  - `CatalyticTailCollapse.lean` (`332` lines, `8` theorems and lemmas; `4` `#print axioms` flagships): `MacStep.backward_collapse`, `MacProgram.homogeneous_tail_collapse`, `MacProgram.forward_degree_doubling`, and `MacProgram.front_and_tail_zero_for_deg_ge3`.
  - `ThreeTierWidth3.lean` (`557` lines, `23` theorems and lemmas; `5` `#print axioms` flagships, `4` axiom-free and `three_tier_correct_all` using `[propext]` only): `tierD_step_exact`, `tierT_step_exact`, `tierS_step_exact`, `three_tier_correct_all` (parametric over every `CRing R`, every `ExprTree R`, and arbitrary dirty `(A,B,D)`), and `macT_fullBinTree_values` (`4, 20, 68, 220` for $h=1,2,3,4$).
