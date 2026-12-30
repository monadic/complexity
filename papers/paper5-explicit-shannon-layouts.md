# Paper 5 · Explicit $O(\log N)$ Space Multi-Layout Shannon Expanders: Pair-Graph Coupling, Constant $k$ Amplification, Affine Matroid Bounds, and Higher-Moment Obstructions

**Author:** Alexis Richardson, ConfigHub Inc. (`github.com/monadic/complexity`), with AI research assistance from Gemini Neon, ChatGPT Astra, and Claude Fable (December 2026)  
**Target arXiv Categories:** `cs.IT`, `math.CO`, `cs.CC`  
**arXiv LaTeX Source:** [`paper5-explicit-shannon-layouts.tex`](paper5-explicit-shannon-layouts.tex) · **PDF:** [`paper5-explicit-shannon-layouts.pdf`](https://monadic.github.io/complexity/pdfs/paper5-explicit-shannon-layouts.pdf)

---

## 1. The New Idea in Plain English

Paper 3 proved that random permutation layouts can force the sum of marginal Shannon entropies $\sum_{j=1}^k H_1(U^{(j)})$ of $m$ balanced sign functions on $N$ points up to $(k-1)m - o(1)$. This holds even though all $k$ outputs share one uniform input $X\sim\mathrm{Unif}([N])$.

That existence proof relies on non-explicit random permutations. Can we replace them with **explicit $O(\log N)$ space** algorithms that compute $\pi_i^{(j)}(x)$ and its inverse deterministically, while still certifying unconditional growing entropy bounds?

Paper 5 delivers explicit $O(\log N)$ space constructions across all main regimes: small $m$ and growing $m$ at $k=2$, constant $k\ge 3$, and balanced affine adversaries. It also maps sharp spectral, direct-product, projective-geometry, and higher-moment obstructions. Those barriers explain exactly why pushing $k=2$ from $\log_2 m$ all the way to linear $m - o(1)$ resists standard spectral and moment techniques.

---

## 2. Headline Results (Compared to Prior Work)

Addressing Open Problem 1 of Paper 3 using Lubotzky-Phillips-Sarnak (LPS) Ramanujan quotients, Margulis-Gabber-Galil expanders, Edmonds's matroid intersection theorem, and the classification of 4-transitive groups:

| Paper Result | Core Statement | Tight Controls & Obstructions |
|---|---|---|
| **Small $m$ Explicit $k=2$ Bounds & 6-Vertex Spectral Limit (Thms. 2.1 and 2.2; Table 1)** | Universal squaring ($\lambda_{\mathrm{sgn}}\le\sqrt{(1+\lambda_+(\sigma_1^2,\dots,\sigma_d^2))/2}$) and pair-graph signed-norm lemmas yield $E>2$ whenever $\lambda_{\mathrm{sgn}}<1$: explicit $m=3$ on $\mathbb{P}^1(\mathbb{F}_p)$ ($E\ge 2+c_3$ via projective $\overline{\Gamma(2)}$ and Selberg expansion) and $m=4$ via LPS $p=5$ ($E\to 2.3596603654\dots$), plus 6-regular triangle bound $2+h_2(3(1-\lambda_6^*)/7)$. | Exact finite $N$ minima on $\mathbb{P}^1(\mathbb{F}_p)$ ($N=8,12,14,20,24$, exact $E=3$ at $N=24$, mask `0xc69437`). Conversely, an explicit correlated 6-vertex lift of degree $L$ satisfies $\lambda_{\mathrm{sgn}}\le\sqrt{3}/2+o_L(1)$ w.h.p. (old spectrum $\le(1+\sqrt{33})/8$) yet has witness cost $2+h_2(1/3)\approx 2.918296<3$. |
| **Single-Norm Pair-Graph Coupling & All Even $N$ LPS Layouts (Thms. 3.1, 3.2, and 3.4)** | Exact marginal-preserving Hamming coupling $Q(u,v)=2d_H(u,v)\mu(u)\nu(v)/m$ with $d\mu\nu\le m\kappa$ yields $H_1(U)+H_1(V)\ge\log_2\frac{m}{2C}$ (zero log loss). Indexed multiset LPS generators in $\mathrm{PGL}_2(\mathbb{F}_q)$ across both Legendre symbols $(p/q)=\pm 1$ prove $H_1(U)+H_1(V)\ge (1-o(1))\log_2\min(\sqrt{m},N)$ for all large even $N$ and all growing $m\le N^2$ without Mersenne primes. | Counterexamples rule out three direct products on $[N_0]^t$: coordinate-disjoint ($E\le 4$, $E_{\mathrm{ident}}\le m_0+2$), Cartesian tensor ($E\le m_0+1$), and same $m$ diagonal ($N=16$ exact $1+H_1((7,6,1,1,1)/16)\approx 2.8024213<3$, giving lower entropy than any nonproportional two-layout assignment since $2+2h_2(2/16)>2.8025$). |
| **Constant $k\ge 3$ Layouts & Bisection Gap (Thms. 4.1 and 4.2; Table 2)** | For fixed $k\ge 3$ and $m\le(1-\varepsilon)\log_2\log_2 N$, deterministic Margulis-Gabber-Galil fiber bijections of $q$ steps with Toeplitz seeds and $O(r)$ space small-block oracles achieve $(k-\lceil 2\sqrt{k}\rceil+1)m-o(1)$ ($k\ge 4$), and retained Jensen variance yields $\min((2r_0-1)t_{**},r_0)m-o(1)$ for odd $k=1+2r_0$ with $t_{**}=(15-\sqrt{113})/8\approx 0.5462318$. | Bound is linear at $r_0=1$ and strictly concave for $r_0\ge 2$; strictly improves $t_*$ through $k=11$ and leads displayed rates for $k=3,5,7$. For $k=2$, $E(\pi)\ge m-o(1)$ forces bisection conductance strictly above $\phi_{\mathrm{Ram}}(s)=\frac{1}{2}-\frac{\sqrt{2s-3}}{2(s-1)}$ on every subset of size $s$ ($s\ge 3$) simultaneously (limiting ratio $1/\sqrt{\ln 2}$); support-cap converse fails at $L=1,N=6,m=3$. |
| **Affine Matroid Bounds, $\Omega_4$ Projective Obstructions, & Moment Limits (Thms. 5.1 and 5.2; Rem. 5.3)** | Explicit binary-power shifts $t^{2^{i-2}}$ in $\mathbb{F}_2[t]/(P_k(t))$ ($P_k(t)=t^{2\cdot 3^k}+t^{3^k}+1$) achieve exact $H_1(U)+H_1(V)\ge m+1$ against all balanced affine functions via Edmonds's matroid intersection theorem (and $\Omega(\eta^2 m)$ against Fourier-correlated functions and juntas). Exact 15-partition $\Omega_4$ identity and explicit $O(\log N)$ space symmetric $A_N$ generator with 3-cycle $\gamma_3=(0\,1\,2)$ giving $\lambda_2^{(4)}<1$. | Strictly fails for nonlinear 3-juntas (`Maj_3`: $3.655639<4$ at $r=4,m=3$) and $\langle t\rangle$ coset arcs ($2.2475$); $\mathrm{PGL}_d(\mathbb{F}_q)$ has $\lambda_2^{(3)}=\lambda_2^{(4)}=1$ ($d\ge 3$) and $\lambda_2^{(4)}=1$ ($d=2,q\ge 4$); $N\ge 25\implies A_N,S_N$ required for strict $\Omega_4$ gap; Rosenthal $R_{2t}$ capped at $\le 4/9$, fixed $t$ per-pair moments capped at $O(\log m)$, and uniform pointwise fiber-pair bounds fail for $N\ge 4m$. |

---

## 3. Why It Works (Conceptual Mechanism)

1. **Marginal-Preserving Hamming Coupling:** Union bounds over Hamming balls normally discard logarithmic factors. Weighting each word pair $(u,v)$ proportionally to $d_H(u,v)\mu(u)\nu(v)$ builds an exact coupling $Q$ that preserves both marginals $\mu$ and $\nu$. Pairing $Q$ with the single pair-graph norm $\lambda_2^{(2)}$ turns disagreement bounds directly into $H_1(U)+H_1(V)\ge\log_2(m/(2C))$ with zero logarithmic loss. Because $\chi_{\det}$ is orthogonal to pair-stabilizer cosets in $\mathrm{PGL}_2(\mathbb{F}_q)$, LPS multiset generators expand across *both* Legendre symbols $(p/q)=\pm 1$, covering all large even $N$.
2. **Factoring Domains into Selectors and Expander Fibers ($k\ge 3$):** Splitting $\{0,1\}^r$ into a coarse selector of $b$ bits and Gabber-Galil torus fibers spreads out any sign assignment that concentrates in one layout block. Across the remaining blocks, that concentration diffuses cleanly, turning local small-block optimality into global linear growth $\Omega(m)$ in $O(\log N)$ workspace.
3. **Why Higher Moments and Projective Groups Stall at $k=2$:** Copying a retained sign into dropped coordinates proves subset heredity. Consequently, reaching $E(\pi)\ge m-o(1)$ requires exceeding the Ramanujan-Cheeger bisection bound on every subset size at once. Moving to 4-tuples $\Omega_4$ exposes collinear triples ($d\ge 3$) and cross-ratios ($d=2, q\ge 4$) that pin $\lambda_2^{(4)}=1$ for every projective group. Meanwhile, the trace floor $(\lambda_2^{(2t)})^2\ge 1/(2m)$ and opposite-fiber constructions at $N\ge 4m$ cap fixed-moment routes at $O(\log m)$.

---

## 4. Scope and Open Questions

- **Scope:** Theorem 3.2 gives logarithmic growth $(1-o(1))\log_2\min(\sqrt{m},N)$ at $k=2$; Theorem 4.1 certifies $O(\log N)$ workspace via exhaustive small-block search on $\{0,1\}^b$ (no polynomial-time guarantee) for $m\le(1-\varepsilon)\log_2\log_2 N$; Theorem 5.1 applies specifically to balanced affine and Fourier-correlated functions; Theorem 5.2(3) establishes $\lambda_2^{(4)}<1$ for every finite $N$ without a uniform asymptotic spectral gap.
- **Open Questions:**
  1. **Explicit growth beyond $\log_2 m$ at $k=2$:** Construct an explicit $O(\log N)$ space family achieving $E(\pi)=\omega(\log m)$ (ultimately $cm$ or $m-o(1)$) for $2^m=o(N)$.
  2. **Polynomial-time and larger $m$ constant $k$ layouts:** Derandomize Theorem 4.1's small-block oracle to $\mathrm{poly}(\log N)$ time, extend $m$ past $\log_2\log_2 N$, and push $k=3$ closer to $2m$ beyond $t_{**}m\approx 0.5462318m$.
  3. **Explicit $m=3$ layouts with limiting bound 3:** Does an explicit $O(\log N)$ space triple $(\mathrm{id},\sigma,\tau)$ satisfy $\liminf_{N\to\infty} E(\mathrm{id},\sigma,\tau)\ge 3$?
  4. **Uniform $O(\log N)$ space $\Omega_4$ spectral gap on $A_N$:** Does a constant-size explicit $O(\log N)$ space inverse-closed generating set $S\subset A_N$ achieve $\sup_N\lambda_2^{(4)}(S)<1$?

---

## 5. Executable & Formal Verification (PDF, Python, Pure Lean 4)

- **Manuscript & PDF:** [`paper5-explicit-shannon-layouts.tex`](paper5-explicit-shannon-layouts.tex) (compiled cleanly via Tectonic to `paper5-explicit-shannon-layouts.pdf`).
- **Python 3 Verification Suites (stdlib only, `python3 -B`):**
  - `verify_explicit_shannon_layouts.py` (7 suites): balanced conditional entropy, squaring and pair-graph lemmas, 6-vertex lift spectrum of degree $L$, LPS pair-graph norms and 9 cross-ratio levels, direct-product counterexamples, universal Ramanujan-Cheeger gap through $s=1000$, Toeplitz pairwise independence, $t_{**}$ concavity, and Rabin gcd irreducibility plus `Maj_3` and $\langle t\rangle$ coset controls.
  - `verify_boolean_dag_2layout.py` (Suites 4 to 6): 15-partition $\Omega_4$ identity, $\mathrm{PSL}_3(\mathbb{F}_q)$ collinear orbits, exact BFS $\Omega_4$ orbit counts, and Lanczos spectral norms.
  - Independent integer-certified controls `test_split_layouts.py` and `layouts_check.py`: exact unrestricted branch-and-bound minima ($N=8,12,14,20,24$), exact $N=16$ diagonal optimum (`2.8024212838`), $(p,q)=(37,3)$ multiset deduplication witness, $R_4$ blowup witnesses, and the asymmetric $S_8$ cyclic-gap witness.
- **Large-Scale C++17 Driver:** `dag_2layout_probe.cpp` (`-O3 -std=c++17 -Wall -Wextra -pthread`, full-reorthogonalized Lanczos norms through $N=32$).
- **Pure Lean 4.37.1 Mechanization:** None for Paper 5; all finite controls, exact integer certificates, and algebraic checks are executed in Python 3 and C++17.
