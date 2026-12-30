# Constructive Holonomy, Non-Abelian $A_5$ Fiber Sheaves, Weakly-Terminal Gauge Orbits, and Physical Work Conservation

**Author:** Alexis Richardson, ConfigHub Inc. (`github.com/monadic/complexity`), with AI research assistance from Gemini Neon, ChatGPT Astra, and Claude Fable (December 2026)  
**Target arXiv Categories:** `cs.CC`, `cs.DS`, `cs.IT`, `math.CO`, `math.CT`  
**Compiled PDF:** [`paper13-constructive-holonomy-nonabelian-sheaves-and-weakly-terminal-orbits.pdf`](https://monadic.github.io/complexity/pdfs/paper13-constructive-holonomy-nonabelian-sheaves-and-weakly-terminal-orbits.pdf)  
**arXiv LaTeX Source:** [`paper13-constructive-holonomy-nonabelian-sheaves-and-weakly-terminal-orbits.tex`](paper13-constructive-holonomy-nonabelian-sheaves-and-weakly-terminal-orbits.tex)

---

## 1. The New Idea in Plain English

Two information spaces can share the exact same Shannon entropies, the same conditional mutual informations, and identically uniform marginal views for every individual reader. Yet one task finishes in a handful of bits while the other forces linear communication, high algebraic degree, and linear physical machine work. Why? Classical information theory prices uncertainty by counting how many input worlds remain consistent with a summary. It ignores the *relational curvature* linking those worlds to the target verdict.

Twisting each page with an independent local one-time pad erases every single-reader statistical clue. Even so, the ordered group product around closed alternating walks, called the *walk holonomy*, stays invariant (or conjugate-invariant in a non-abelian group). Flat fibers carry trivial holonomy and factor across pages in constant communication. Curved fibers carry canceling holonomies that block cheap reconciliation across every protocol and every compiler rewrite of the same task.

Paper 13 turns constructive holonomy into unconditional lower bounds across abelian cocycles, Čech covers, non-abelian $A_5$ commutator sheaves, interchangeable optimal summaries, sparse signed graphs, and literal physical Turing machines. Every lower bound is paired with its exact matching control or algorithmic escape.

---

## 2. Headline Results (Compared to Prior Work)

| Problem / Model | Prior Benchmark | New Bound / Result | Scope & Tight Control |
|---|---|---|---|
| **Categorical Execution & Orbits** (Sec. 2: Defs. 2.1, 2.3; Props. 2.2, 2.4) | Single fixed-algorithm witness; unconstrained terminal verdict $Y$ | Exact pullback in $\mathbf{Set}$ on total histories $\mathcal{F}_{\mathrm{tot}}$ vs. non-difunctional partial-map path category $\mathcal{F}_{\mathrm{part}}$; Left Kan Extension $\mathrm{Lan}_{\mathrm{Sem}}\Phi$; conservation fractures terminal $Y$ into a weakly-terminal gauge orbit | Abstract and 2-cell TM non-difunctionality witnesses; explicit 1-bit joint-oracle flat control $M_0$ on $Y_{A_5}$ |
| **Interchangeable Menus & Rewrite-Closure Infima** (Sec. 3: Lem. 3.1; Thms. 3.2-3.5, 3.7-3.8; Prop. 3.6) | Single-summary bounds; $O(\sqrt{n})$ 2-pass stream; $O(N)$ 2-tape | Two-half cap $r_{\max} = 2$ vs. $r$ way independent linear-time menus ($I(\Sigma_a;\Sigma_{-a}) = 0$); 1-tape $\Omega(N^2)$ (standard) and $\Omega(N^2/\log N)$ (write-only); 1-pass $H(\Sigma) + S \ge (\frac{1}{4}-o(1))n$; linear over $\mathbb{F}_2$ bound $s \ge (\frac{1}{8}-o(1))n$ on $F_{\mathrm{quad}}$ ($\Omega(n^{2/3})$ blowup); cross-half degree $D$ bound $s = \Omega_D(q)$; $\mathrm{NC}^0_d$ $s \ge (\frac{1}{2}-o(1))n/d$ | Single-transversal bypass on $\mathcal{H}_2^{(1)}$; 1-bit write-only parity control; aligned linear row-reconstruction shortcut; Necessary Coupling Inequality & high-blocker $O(n)$ witness |
| **Closed-Walk Converse & Sparse Density** (Sec. 4: Prop. 4.1; Thms. 4.2-4.3) | Naive trace converse; elementary dense $\ell_\infty$ truncation $\delta^3/27$ | Explicit $d$ regular converse refutations ($\mathcal{G}_{\mathrm{spike}}$ and $\mathcal{G}_{\mathrm{hom}}$ lifted to a full $2^h$ class partition); Unified Sparse Density Law $\kappa_{\mathrm{edge}} \ge c_K \frac{d}{L}(J_2^{\mathrm{deg}})^{1/2} \ge \frac{c_K}{K}(J_t^{\mathrm{deg}})^{1/t}$ ($c_K = \frac{2\ln(1+\sqrt{2})}{\pi} \approx 0.5611$) | Sharp $k = 21$ edge disjointness ($E$) onset; exact $1/K$ sharpness ($d \gg K^2$); optimal $K = 1$ exponent on planted-row Walsh matrices |
| **Constructive Holonomy, Higher Cocycles, Čech $C_6$, & $A_5$ Sheaves** (Sec. 5: Thms. 5.1-5.4) | Shannon cardinality and abelian Fourier/Walsh invariants | $\mathbb{Z}/2\mathbb{Z}$ curvature conservation $\sum p_\tau^2 \overline{\mathrm{Hol}}_\tau \le 2^{-m}$; for all $p$, $\mathbb{F}_2$ degree-drop order $(p-1)$ blind cocycles (2-bit NOF vs. $(3/4)^{m/2}$ and $\Omega(m/4^p)$); 3-chart $C_6$ Čech $\check{H}^1 \neq 0$; abelian-blind $A_5$ commutator sheaf with 77-orbit Krylov spectral radius $< 1/20$ and Peter-Weyl $c = \Omega(m)$ | Exact $c = m$ flattening vs. $m+1$ / $m+2$ certainty; $t = 2$ girth-blindness ($9/8$) vs. $t = 3$ ($33/32$ vs. $27/32$); $[A_5, A_5] = A_5$; $c = 12$ advantage $\le 0.0886$ at $m = 8$ |
| **Physical Work Bridges** (Sec. 6: Prop. 6.3; Thms. 6.1-6.2, 6.4-6.5) | Barrington $\mathrm{NC}^1$; naive $\log\log T$ noisy binary search; 2-stack planar ($h \le 4$) | Matched order-60 $\mathbb{Z}/60\mathbb{Z}$ vs. $A_5$ coupled $b$ lane stack-books (solvable $\in \mathrm{L}$ vs. complete for $\mathrm{NC}^1$ on $A_5$); $\mathrm{DynAlign}_{A_5}$ all $\sigma$ $[x_0,z]$ mixing, $\Omega(r^j)$ speculative tracks, single-head $T = \Theta(n(1+r^j/S))$; $\log\log T$ free one-pass reread-surprise bound $s + \log_2\lvert Q\rvert + O(p(k+1)\log_2(p\lvert\Gamma\rvert T+2)) = \Omega(m)$; 3-stack Gabber-Galil Hadwiger number $\Omega((m/\log m)^{1/3})$ | Adaptive 3-tape $O(dn)$ & $O(dM\log^2 M)$ merge-sort escapes; 1-pass $\mathrm{EQ}$ ($E_o \le 1$) & 2-way Painted-Unary ($E_o = 0$) controls; explicit $K_6$ minor at $q = 4$ |

---

## 3. Why It Works (Conceptual Mechanism)

- **Orbit-Level Rewrite Invariance:** Expressing semantic lower bounds as the Left Kan Extension $\mathrm{Lan}_{\mathrm{Sem}}\Phi(f)$ captures compiler rewrites that trade freely between mutually independent optimal menus. Thickening each transversal to $k+1$ pages blocks single-deletion bypasses. Meanwhile, symplectic-rank duality with a maximal violating subset defeats column-mixing linear summaries over $\mathbb{F}_2$ through Gauss-sum cancellation.
- **Density-Aware Grothendieck-Krivine Rounding:** Degree-normalized traces add singular values across all $K = L/d$ connected components, whereas uniform edge priors average over $\lvert E\rvert = Ld$ edges. Factoring $W W^\top$ through optimal SDP row and column weights $(a_i, b_j)$ preserves $\|C\|_F^2 \le S^2$ on sparse supports because $W_{ij}^2 \in \{0,1\}$. This yields the exact $1/K$ attenuation factor and recovers complete-support optimality at $K = 1$.
- **Non-Abelian Peter-Weyl Decay and Monotone-Stream Search:** Because $A_5$ is simple and perfect, every abelian character vanishes on commutators while every nontrivial unitary representation $\rho$ is faithful. Those representations strictly contract on the 118 identity-axis pairs of the 77-orbit Burnside transfer operator. On literal one-pass machines with $p$ work tapes, unit-speed heads restrict all Phase 1 cell revisits to $2p$ contiguous monotone streams. Feige-Peleg-Raghavan-Upfal tree-walk noisy binary search with 3-bit public-coin equality checks then eliminates the $\log\log T$ overhead and plugs directly into the Peter-Weyl floor.

---

## 4. Scope and Open Questions

- **Scope Boundaries:** All asymptotic Turing-machine, streaming, and communication bounds are proved mathematically in Sections 2-6; the Python suites verify finite identities, exact rational Krylov certificates, literal unit-speed TM runs, and explicit controls, while the Lean 4 module mechanizes three parametric algebraic kernels rather than asymptotic TM semantics. Nothing in this paper claims $\mathrm{P} \neq \mathrm{PSPACE}$, $\mathrm{L} \neq \mathrm{P}$, or an unconditional superlinear lower bound on unrestricted multitape Turing machines. Theorem 6.5(2) requires $o(n)$ space uniformity and is stated conditional on $K_h$ minor-free $O_h(T^{2/5}\log^{1/5} T)$ space circuit evaluation.
- **Open Frontiers:**
  1. *Closing both arms of the Necessary Coupling Inequality:* Can an explicit non-abelian sheaf game prevent both the low-blocker self-simulation escape (Arm 1) and the high-blocker zero-entropy escape (Arm 2) simultaneously?
  2. *Adaptive non-local rounds beyond three-tape merge-sort:* Can an alignment game with $d = \omega(\log^2 M)$ adaptive rounds rule out cross-round pipelining and batching on unrestricted multitape machines?
  3. *Optimal constant and uniform rounding in the Unified Sparse Density Law:* Can $c_K \approx 0.5611$ be tightened toward $1/K_G^{\mathbb{R}}$, and under what structural assumptions does a *uniform* fast algorithm recover $\Omega(\delta^2)$ correlation?
  4. *Higher-order $p$ party non-abelian sheaves:* Does a single $m\log_2 60$ bit $p$ party $A_5$ sheaf ($p \ge 3$) combine order $(p-1)$ marginal blindness, complete abelian blindness, $O(1)$ bit flat NOF protocols, and exponential curved-fiber decay?

---

## 5. Executable & Formal Verification (PDF, Python, Pure Lean 4)

- **Compiled PDF & LaTeX Source:** [`paper13-constructive-holonomy-nonabelian-sheaves-and-weakly-terminal-orbits.pdf`](https://monadic.github.io/complexity/pdfs/paper13-constructive-holonomy-nonabelian-sheaves-and-weakly-terminal-orbits.pdf) compiled cleanly with `tectonic` (`0` errors, `0` warnings) from [`paper13-constructive-holonomy-nonabelian-sheaves-and-weakly-terminal-orbits.tex`](paper13-constructive-holonomy-nonabelian-sheaves-and-weakly-terminal-orbits.tex).
- **Standalone Python 3 Suites (`8,546` total checks, `17.78s` combined, all exiting `0` under `python3 -B`):**
  1. `verify_interchangeable_summaries.py` (`6,922` checks, `0.17s`): transversal bypass/thickening, $r_{\max}=2$, literal $r=3,4$ $F^{(r)}$ and 11-tape aligned TMs, symplectic-rank duality, BNS, $\mathrm{NC}^0_2$, 1-tape augmented crossing sequences, 1-pass streaming, high-blocker linear-time witness.
  2. `verify_summary_price_audit.py` (`208` checks, `3.98s`): two-sided stalks, original-degree pruning, sharp $k = 21$ edge disjointness ($E$) onset, $\mathcal{G}_{\mathrm{spike}}$ and $\mathcal{G}_{\mathrm{hom}}$ ($2^h$ class lift), dense $\delta^3/27$ rounding.
  3. `verify_constructive_holonomy_sheaves.py` (`1,126` exact `int`/`Fraction`/$\mathbb{Z}[\phi]$ checks, `1.66s`): $\mathbb{Z}/2\mathbb{Z}$ holonomy and $\mathrm{GL}_m(\mathbb{F}_2)$ orbits, degree drop for all $p$, 77-orbit $A_5$ moments and Krylov $\rho_{\mathrm{spec}} < 1/20$, total-config pullbacks vs. non-difunctional partial fragments, 3-chart $C_6$ Čech $\check{H}^1 \neq 0$ and girth-blindness.
  4. `verify_book_dependent_audit.py` (`135` checks, `3.68s`): Grothendieck SDP relaxation, Krivine rounding, `512` switching classes, and Unified Sparse Density Law checks.
  5. `verify_arrangement_and_nonabelian_work.py` (`155` checks, `8.29s`): matched $\mathbb{Z}/60\mathbb{Z}$ vs. $A_5$ stalks, $M_0$ control, live zero-copy 2-bank catalytic $S_3$ stack-book evaluator, all $\sigma$ $[x_0,z]$ mixing, literal 3-tape shift and merge-sort, 1-pass $\mathrm{EQ}$ and 2-way Painted-Unary controls, monotone-stream tree-walk noisy binary search, and explicit 3-stack LIFO $K_6$ minor.
- **Pure Zero-Mathlib Lean 4.37.1 Mechanization:** `ConstructiveHolonomyAndSubTwoFifths.lean` (`2,822` lines, zero external imports, zero `sorry`/`axiom`/`native_decide`, `0` errors, `0` warnings) mechanizing:
  1. `holonomy_gauge_invariance_and_flat_iff_section` (Theorem 5.1(1)-(3))
  2. `joint_oracle_one_bit_summary_flatness_and_orbit_transport` (Proposition 2.4(3), Theorem 6.1(2))
  3. `separating_index_commutator_identity_all_groups` (Theorem 6.2(1))
