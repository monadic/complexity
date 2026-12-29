# Paper 5 · Facts-Only Rewrite Outline (Zero Drafted Prose)

**Target LaTeX:** `published-papers/paper5-explicit-shannon-layouts.tex`  
**How to use:** Write or voice-dictate the Abstract (~170–220 words), Introduction, Related Work, Scope, and Open Problems fresh from these raw facts — do not look at the existing drafted paragraphs. Keep all theorem labels, exact hypotheses, audited constants, and citations unchanged.

---

## Abstract (Target: 100–140 words — fits cleanly on page 1)
- **Setup:** Given $m$ balanced signs on $N$ points, a layout permutes each sign's input separately; maximize $\min_f\sum_{j=1}^k H_1(U^{(j)})$ using $O(\log N)$ bits of workspace.
- **Core results:**
  1. $k=2$: ordered-pair spectral bound + marginal-preserving Hamming coupling gives $(1-o(1))\log_2\min(\sqrt{m},N)$ for all large even $N$ and growing $m\le N^2$; signed expansion bounds for $m=3,4$ + random $6$-vertex $L$-lift showing limitation.
  2. Fixed $k\ge 3$, $N=2^r$, $m\le(1-\varepsilon)\log_2\log_2 N$: expander walks + small-block search give linear bounds, and for odd $k=1+2r_0$, $\min((2r_0-1)(15-\sqrt{113})/8,r_0)m-o(1)$.
  3. Structured adversaries & obstructions: sharp $m+1$ matroid bound against affine signs on $\mathbb{F}_2^r$; obstructions from nonlinear signs, projective invariants ($\lambda_2^{(3)}=\lambda_2^{(4)}=1$ for $d\ge 3$, $\lambda_2^{(4)}=1$ for $d=2, q\ge 4$), and uniform moment estimates.

## Section 1 · Introduction
- **Setup:** $U^{(j)}(X)=(f_i(\pi_i^{(j)}X))_{i=1}^m$, normalization $\pi_i^{(1)}=\mathrm{id}$ and $\pi_1^{(j)}=\mathrm{id}$ (Paper 3), $k=2$ shorthand $U,V,E(\pi_1,\dots,\pi_m)$. Recall Paper 3's exact limits: $(k-1)m+o(1)$ for fixed $\alpha\in(0,1], m\ge 2, 2^m=o(N)$; converges (fixed $k,\alpha$, $m,N\to\infty, \log m=o(N)$) to $\frac{\alpha}{\alpha-1}C_\infty^{(k)}$ for $\alpha>1$; exact $m=2$ value $2+h_2(2/N)$; Open Problem 1 ($O(\log N)$-space explicit layouts).
- **Section map:** Sec 2 (Thms 2.1, 2.2, Table 1); Sec 3 (Thms 3.1, 3.2, Rem 3.3, Thm 3.4); Sec 4 (Thms 4.1, 4.2, Table 2); Sec 5 (Thms 5.1, 5.2, Rem 5.3); Sec 6 (Scope & Open Problems).

## Section 1.1 · Related Work (17 citations total — keep all cited)
- Congruence expansion, Ramanujan Cayley graphs, & quaternion strong approximation: Selberg `\cite{Selberg1965}`, Lubotzky `\cite{Lubotzky1994}`, Lubotzky survey `\cite{LubSurvey}`, Voight Ch. 28 `\cite{Voight}`, Lubotzky--Phillips--Sarnak `\cite{LPS1988}`, Davidoff--Sarnak--Valette `\cite{DSV2003}`.
- Affine torus expanders: Gabber--Galil `\cite{GabberGalil1981}`, Jimbo--Maruoka `\cite{JimboMaruoka1987}`, Hoory--Linial--Wigderson `\cite{HLW2006}`.
- Random lifts / matrix polynomials: Bordenave--Collins `\cite{BordenaveCollins2019}`.
- Matroid intersection: Edmonds `\cite{Edmonds1970}`.
- Multiply transitive groups: Jordan `\cite{Jordan1873}`, Cameron `\cite{Cameron1981}`, Dixon--Mortimer `\cite{DixonMortimer1996}`.
- Multi-permutation discrepancy & companion Rényi phase transition: Spencer `\cite{Spencer1987}`, Newman--Neiman--Nikolov `\cite{NNN2012}`, companion Paper 3 `\cite{Paper3}`.

## Section 2 · Small-$m$ Bounds & Signed-Ramanujan Spectral Limit
- **Thm 2.1 (`thm:small-m`):** (1) Signed-expander $2+h_2((1-\lambda_{\mathrm{sgn}})/2)$ ($>2$ when $\lambda_{\mathrm{sgn}}<1$) & $m=3$ triangle bound $2+h_2(3(1-\lambda_6^*)/7)$ (repaired composition $d(f\circ\sigma,f\circ\tau)=d(f,f\circ\tau\sigma^{-1})$); (2) Squaring lemma & pair-graph signed-norm lemma (signs attached to indexed multiset pairs); (3) Explicit $m=3$ ($\overline{\Gamma(2)}$, level-$4p$ twist, no numerical $c_3$, $p=59,179$ lower bounds $>0.8587,0.8658$) & $m=4$ (LPS $p=5$, every odd prime $q\ge 11 \implies \to 2.3596603654$).
- **Table 1 (`tab:finite-n`):** Exact unrestricted minima $N=8,12,14,20,24$ on $\mathbb{P}^1(\mathbb{F}_p)$ (incl.\ exact $E(\mathrm{id},A^2,B^2)=3$ at $N=24$, mask `0xc69437`), downward-truncated fraction-free `LB4` brackets, $m=4$ witness UBs (`0xb65`, `0x95555`, `0x355555`), $\mathbb{F}_{16}=\mathbb{F}_2[t]/(t^4+t+1)$ Möbius row ($(a,b,c)\in\{(1,3,2),(5,7,11),(9,13,6)\}$).
- **Thm 2.2 (`thm:ram-barrier`):** $6$-vertex correlated $L$-lift, witness $f(x,c,b)=(-1)^b\implies 2+h_2(1/3)\approx 2.918296<3$ (exact at $L=1$), old spectrum $\le(1+\sqrt{33})/8<\sqrt{3}/2$, Bordenave--Collins Thms 2--3 $\implies \lambda_{\mathrm{sgn}}\le\sqrt{3}/2+o_L(1)$ w.h.p.

## Section 3 · Pair-Graph Coupling, $\mathrm{PGL}_2(\mathbb{F}_q)$ LPS Multiset, & Product Refutations
- **Thm 3.1 (`thm:coupling`):** Single-norm $\lambda_1\le\lambda_2^{(2)}$, $d\mu\nu\le C:=m\kappa$, exact coupling $Q=2d_H\mu\nu/m\implies H_1(U)+H_1(V)\ge\log_2\frac{m}{2C}$, robust $\eta$-imbalance bound.
- **Thm 3.2 (`thm:lps-grow`):** Indexed multiset $S_p\subset\mathrm{PGL}_2(\mathbb{F}_q)$ ($O(\log N)$ workspace for $p\le N^{O(1)}$, safe time $O((p^{3/2}+q^2)\mathrm{poly}(\log(pq)))$, all odd $q\neq p$ justified via congruence quotient `\cite[Cor. 1.3.2]{LubSurvey}` and strong approximation `\cite[Ch. 28]{Voight}`, both Legendre symbols via $\chi_{\det}\perp\iota(L^2_0(\Omega_2))$, $p=37,q=3$ deduplication counterexample); uniform all-even-$N$, growing $m\le N^2$ construction via fixed-modulus PNT mod $4$ ($q>2\sqrt{p}$) giving $(1-o(1))\log_2\min(\sqrt{m},N)$.
- **Rem 3.3 (`rem:random-log`):** Non-explicit uniform random permutations ($m\le N$) give $d\mu\nu\le 3$ w.h.p.\ and $\log_2 m - \log_2 3 - 1$.
- **Thm 3.4 (`thm:direct-products`):** Refutes coordinate-disjoint ($E\le 4$ on unrestricted $f_{r,i}$, $E_{\mathrm{ident}}\le m_0+2$), Cartesian tensor ($E\le E(\sigma)\le m_0+1$), and diagonal product (exact $1+H_1((7,6,1,1,1)/16)<2.802422$ on $N=16$ via $\sigma=(\mathrm{id},(1\,2\,3),(0\,1\,2))$, $\tau=(\mathrm{id},(0\,1\,2),(0\,2\,1\,3))$).

## Section 4 · Constant-$k$ Layouts, $t_{**}$, & Ramanujan--Cheeger Gap
- **Thm 4.1 (`thm:const-k`) & Table 2:** Fixed $k\ge 3$, odd $r$ (even $r$ via even $b$), $m\le(1-\varepsilon)\log_2\log_2 N$, deterministic $q$-step MGG fiber bijections with distinct $j$-bit labels $a-1$ and pairwise-independent Toeplitz seeds (deterministic $\Psi_1=\mathrm{id}$ for $s=2$) + exact-integer $O(r)$-space local oracle (exhaustive space, no fast-time guarantee): (1) shared $(k-s-k/s+1)m-o(1)$; (2) balanced unshared $(k-\lceil 2\sqrt{k}\rceil+1)m-o(1)$ ($k\ge 4$); (3) odd $k=1+2r_0$ retained-variance bound $\min((2r_0-1)t_{**},r_0)m-o(1)$ (linear at $r_0=1$, strictly concave for $r_0\ge 2$; $F(h,1)=h(9-h)\ge 0$; strictly improves $t_*$ through $k=11$ and improves the other displayed bounds for $k=3,5,7$), $t_{**}=(15-\sqrt{113})/8\approx 0.5462318$.
- **Thm 4.2 (`thm:cheeger-gap`):** Subset heredity; $\Phi_{\mathrm{bal}}(\pi_I)\ge h_2^{-1}(\max(0,1-\frac{1+\delta}{s-1}))>\phi_{\mathrm{Ram}}(s)$ for all $s\ge 3$ ($0\le\delta<\frac{3}{4\ln 2}-1$; asymptotic ratio $1/\sqrt{\ln 2}\approx 1.20112$ at $\delta=0$); one-way support implication + $L=1,N=6,m=3$ converse counterexample.

## Section 5 · Matroid Affine Bound, $\Omega_3/\Omega_4$ Obstructions, Explicit $A_N$, & Moment Obstructions
- **Thm 5.1 (`thm:matroid`):** $P_k(t)=t^{2\cdot 3^k}+t^{3^k}+1$ ($O(r)$ time on trinomials, $O(r^2)$ general, Rabin gcd test rejecting `0x5bd67`), binary-power shifts $t^{2^{i-2}}$: (1) exact $m+1$ affine via Edmonds's matroid intersection; (2) $\Omega(\eta^2 m)$ Fourier-correlated / sparse / juntas; (3) strict affine boundary (`Maj_3` $=3.655639<4$ at $r=4,m=3$) & flat-spectrum $\langle t\rangle$-coset control in $\mathbb{F}_2[t]/(t^8+t^4+t^3+t+1)$ ($\mathrm{ord}(t)=51$, $5$ cosets; $2.2475$, max peak $0.125$).
- **Thm 5.2 (`thm:omega4`):** All $N\ge 4$: (1) Trace floor & monotonicity $\lambda_2^{(1)}\le\lambda_2^{(r)}\le\lambda_2^{(k)}$, exact $15$-partition $\Omega_4$ identity, $D=(N)_{2t}$ trace bound $(\lambda_2^{(2t)})^2\ge(D/m-1)/(D-1)\ge 1/(2m)$ ($m\le D/2$) + nonnegative $S_N$-averaged projection term showing the full single-operator numerical test cannot exclude $\mu\nu=c_t m^{-1/(2t)}$ at $d=\Theta(m)$ ($1\le t\le N/2$, capping at $(\log_2 m)/(2t)+O_t(1)$); (2) $\mathrm{PGL}_2(\mathbb{F}_q)$ ($q-2$ $\mathrm{PGL}_2$ / $\gcd(2,q-1)(q-2)$ $\mathrm{PSL}_2$ orbits, $\lambda_2^{(4)}=1$ for $q\ge 4$, sharply 3-transitive), $\mathrm{PGL}_d(\mathbb{F}_q)$ ($d\ge 3$, exact $2$ $\Omega_3$-orbits, $\lambda_2^{(3)}=\lambda_2^{(4)}=1$), $N\ge 25\implies A_N,S_N$ for $\lambda_2^{(4)}<1$; (3) explicit $O(1)$-size $O(\log N)$-space inverse-closed $A_N$ generator ($p\ge 5$ via $\mathrm{PSL}_2(\mathbb{F}_p)+\gamma_3$ or $N=2^r,r\ge 4$ via shift $+\gamma_3$, $O(\log N)$-gate $3$-cycle) giving $\lambda_2^{(4)}<1$ (noting generation alone does not force a strict singular gap via the even-$N\ge 8$ cyclic-gap counterexample, inverse closure is sufficient not necessary, and uniform asymptotic gap remains open).
- **Rem 5.3 (`rem:rosenthal-obstruction`):** (1) Simplified two-orientation Rosenthal certificate ($R=\max(1,R_{2t}(\pi),R_{2t}(\pi^{-1}))$, orient larger fiber as $B$, $d^t(\mu\nu)^{(t+1)/2}\le t R m^{t/2}$, Hamming coupling $\mathbb{E}\log_2 d\ge\log_2 m-1$, giving $\frac{t\log_2 m-2t-2\log_2(tR)}{t+1}$) + unconditional $R_{2t}\ge c_t m^{t/2-t/(2t-1)}$ capping coefficient at $\frac{2t}{(2t-1)(t+1)}\le\frac{4}{9}$; (2) per-pair fixed-moment test $\nu\mu^{2t}\le\mathbb{E}[Z_D^{2t}]$ admits $\mu=\nu=c_t m^{-t/(t+1)}$ at $d=\lfloor m/2\rfloor$ (pointwise guarantee $\le\frac{2t}{t+1}\log_2 m+O_t(1)$); (3) $N\ge 4m$ counterexample to uniform pointwise exponential fiber-pair decay ($\mu\nu\ge 1/(8m)$ at $d=m$).

## Section 6 · Honest Scope Boundaries & Open Problems (4 items)
- **Honest scope:** $k=2$ explicit remains logarithmic ($(1-o(1))\log_2\min(\sqrt{m},N)$); constant-$k$ oracle is logspace exhaustive (not polytime) and requires $m\le(1-\varepsilon)\log_2\log_2 N$; exact $m+1$ is strictly affine; $A_N$ gives finite-$N$ $\lambda_2^{(4)}<1$ without uniform asymptotic gap.
- **4 open problems:** (1) Exceeding $\log_2 m$ explicitly at $k=2$; (2) Polytime / larger-$m$ constant-$k$ layouts & pushing $k=3$ past $t_{**}m$; (3) Explicit $m=3$ layouts with $\liminf E\ge 3$; (4) Uniform $O(\log N)$-space $\Omega_4$ spectral gap on $A_N$.

## Standard Back Matter (Pending Public Staging & Human Author Review)
- `Code and Reproducibility` (`verify_explicit_shannon_layouts.py`, `verify_boolean_dag_2layout.py`, `dag_2layout_probe.cpp`, `test_split_layouts.py`, `layouts_check.py`; public archive pending staging).
- `Acknowledgments and AI-Assistance Disclosure` (standard LLM collaboration disclosure; final human author review and attestation pending).
