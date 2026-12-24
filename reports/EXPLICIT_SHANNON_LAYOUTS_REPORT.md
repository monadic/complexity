# Phase 2D: Explicit $O(\log N)$-Space Shannon Permutation Layouts

**Date:** 24 December 2026  
**Target:** Paper 3 / Paper 2 Open Problem #1 — explicit $O(\log N)$-space computable permutation layouts $\pi \in (S_N^m)^k$ maximizing $\min_{f_1,\dots,f_m \text{ balanced}} \sum_{j=1}^k H_1(U^{(j)})$ (with primary focus on $k = 2$ layouts $H_1(U) + H_1(V)$, plus constant $k \ge 3$ layouts and restricted function classes).  
**Verification Suite:** [`verify_explicit_shannon_layouts.py`](../verification/python/verify_explicit_shannon_layouts.py) (**ALL 7 SUITES PASSED in 2.23s, EXIT 0**).

---

## 0. Baseline Audit (`ag/09` & `ag/19`) and Master Summary of Strictly New Results

### Baseline Already Established (Not Re-Claimed Here)
Prior work in [`ag/09-two-editions/`](../README.md), Astra's audit ([`audit.md`](../README.md), [`many.md`](../README.md)), and [`ag/19-renyi-phase-transition/RENYI_PHASE_TRANSITION_REPORT.md`](../README.md) established the nonuniform $k$-layout Rényi phase transition across all $\alpha \in [0,\infty]$ ($M_k(\alpha; N, m) = (k-1)m + o(1)$ for $0 \le \alpha \le 1$, collapsing to $\frac{\alpha}{\alpha-1}C_\infty^{(k)}$ for $\alpha > 1$), the exact $m = 2$ formula $M_2(\alpha; N, 2) = 1 + H_\alpha(\frac{N/2-1}{N}, \frac{1}{N}, \frac{1}{N}, \frac{N/2-1}{N})$ via the $(N-1)$-cycle plus fixed point, and exact tiny maximin values up to $(8, 4)$. On the explicit $O(\log N)$-space side, `ag/09` Track 2 proved the $3$-layout bound $2H_1(U) + H_1(V) + H_1(W) \ge m - O(r^{-0.058})$ on $N = 2^r$ (so $\sum H_1 \ge \frac{1}{2}m - o(1)$, sharpened by Astra to $\frac{11}{6}H_1(U)+H_1(V)+H_1(W) \ge m - o(1)$ giving $\sum H_1 \ge \frac{6}{11}m - o(1)$, and extended to $2^{8m}$ indexed layouts in `many.md`), while Tracks 2–3 proved $2$-layout ceilings for black-box EML / empty-biclique / subspace / pair-sampler arguments ($\Theta(\log m)$), explicit collapses for all Abelian/commuting, hyperoctahedral $B_r$, affine $\mathrm{Aff}(\mathbb{F}_{2^r})$ (via amenable Følner co-area), orthogonal, 1-/key-alternating 2-round Feistel, and identical-block actions, plus Counterexamples A and B separating signed/unsigned spectral expansion from $E(\pi) = \omega(1)$. Crucially, **zero unconditional explicit $O(\log N)$-space lower bounds strictly above $2$ existed for $k = 2$ layouts** (not even for $m = 3$, let alone $H_1(U)+H_1(V) \to \infty$ as $m \to \infty$), no explicit constant-$k$ layout family approached the nonuniform $(k-1)m$ rate, and no explicit $O(\log N)$-space construction beat random $\mathrm{GL}_r(\mathbb{F}_2)$ against linear or Fourier-sparse adversaries.

### Strictly New Unconditional Theorems Proved in Phase 2D

| Track | Theorem | Status | Headline Quantitative Result | Suite |
|---|---|---|---|---|
| **D1** | **Theorem D1.1** | **PROVED** | First unconditional explicit $O(\log N)$-space $2$-layout lower bounds above $2$ for $m = 3$ ($\mathbb{P}^1(\mathbb{F}_p)$ via Exact Squaring Lemma + Selberg $\Gamma(2)$) and $m = 4$ (LPS $p=5$ via Pair-Graph Signed-Norm Lemma: $E \ge 2 + h_2(\frac{1-5^{1/4}/\sqrt{3}}{2}) - o(1) = \mathbf{2.359660 - o(1)}$); sharpened $6$-regular triangle bound $2 + h_2(\frac{3(1-\lambda_6^*)}{7})$; finite-$N$ exact/SA audit ($N=8,12,14,16,20,24$). | Suite 1 |
| **D1** | **Theorem D1.2** | **PROVED BARRIER** | **Exact $m = 3$ Signed-Ramanujan Barrier:** Explicit $6$-vertex base graph $H_0 = G_0 \times \{0,1\}$ (old spectrum $\le \frac{1+\sqrt{33}}{8} < \frac{\sqrt{3}}{2}$) whose random $L$-lifts on $N = 6L$ satisfy $\lambda_{\mathrm{sgn}}(\sigma,\tau) \le \frac{\sqrt{3}}{2} + o(1)$ w.h.p. (Bordenave–Collins 2019, Thm 3), yet satisfy $E(\mathrm{id},\sigma,\tau) \le 2 + h_2(1/3) = \mathbf{2.918296 < 3}$ via $f(x,c,b) = (-1)^b$. | Suite 2 |
| **D2** | **Theorem D2.1** | **PROVED** | **Pair-Graph Disagreement Inequality** (replacing Track 2's $2^m$ subset-expander hypothesis by ONE single spectral norm $\lambda_2^{(2)}$ on $\Omega_2 = [N]^2\setminus\Delta$) + **Sharp Balanced-Marginal Entropy Lemma** (doubling Track 2 Thm 3.1(a) from $(\frac{1}{2}-o(1))\log_2 m$ to $(1-o(1))\log_2(m/C)$, asymptotically matching the Hadamard ceiling). | Suite 3 |
| **D2** | **Theorem D2.2** | **PROVED** | **First Unconditional Explicit $O(\log N)$-Space $2$-Layout Growing-Entropy Theorem:** LPS generators $S_p \subset \mathrm{PSL}_2(\mathbb{F}_q)$ on $\mathbb{P}^1(\mathbb{F}_q)$ ($N=q+1$ even, including Mersenne $N=2^r$, and extended to every large even $N$ via $O(\log N)$-space prime search) unconditionally force $|\mathrm{supp}(U)||\mathrm{supp}(V)| \ge \frac{\sqrt{m}}{4+o(1)}$ and **$H_1(U)+H_1(V) \ge (\frac{1}{2}-o(1))\log_2 m$** (reaching **$(1-o(1))\log_2 N$** at $m = \Theta(N^2)$, matching the universal ceiling $1+\log_2 N$); plus proof of the $\Omega_4$ cross-ratio barrier ($\lambda^{(4)} = 1$). | Suite 3 |
| **D2** | **Theorem D2.3** | **EXPLICIT REFUTATIONS** | **Complete Refutation of All Three Direct-Product / Tensorization Architectures** on $[N_0]^t$: coordinate-disjoint ($m=tm_0$) collapses to exact $E = 4$ (distinct $f$) and $E_{\mathrm{ident}} \le m_0 + 2$ (identical $f$, despite Shearer's $\sum_r H(f\mid X_{-r}) \ge 1$); full Cartesian tensor ($m=m_0^t$) collapses to $E \le E(\sigma) \le m_0 + 1$. | Suite 4 |
| **D3** | **Theorem D3.1** | **PROVED BARRIER** | **Subset Heredity** $E(\pi_I) \ge E(\pi_{[m]}) - (m-|I|)$ + **Universal Ramanujan-Cheeger Bisection Gap:** achieving $E(\pi) \ge m - o(1)$ forces minimum signed bisection conductance $\Phi_{\mathrm{bal}}(\pi_I) \ge h_2^{-1}(1 - \frac{1+o(1)}{s-1}) > \frac{1}{2} - \frac{\sqrt{2s-3}}{2(s-1)} = \phi_{\mathrm{Ram}}(s)$ on **every** $s$-subset $I \subseteq [m]$ ($s \ge 3$) simultaneously (proved analytically in 1 line via $2s-3 > (2\ln 2)(s-1)$). | Suite 5 |
| **D3** | **Theorem D3.2** | **PROVED** | **Explicit $O(\log N)$-Space Constant-$k$ Layout Amplification:** For every fixed $k \ge 3$ and all $m \le (1-\varepsilon)\log_2\log_2 N$, achieves $\sum_{j=1}^k H_1(U^{(j)}) \ge (k - 2\sqrt{k} + O(1))m - o(1)$ (fraction $1 - \frac{2}{\sqrt{k}+1}$ of nonuniform $(k-1)m$, using constant $k$ layouts instead of $2^{8m}$), AND **strictly sharpens** Astra's $k=3$ rate from $\frac{6}{11} = 0.54545$ to $t_* = \frac{13-\sqrt{117}}{4} = \mathbf{0.5458365}$ (and $k=5$ to $3t_* = 1.63751$). | Suite 6 |
| **D3** | **Theorem D3.3** | **PROVED** | **Exact $m+1$ Optimal Linear-Adversary & $\Omega(\eta^2 m)$ Fourier-Sparse / Junta Theorem:** Explicit $O(r)$-space $\pi_i(x) = t^{2^{i-2}}x$ in $\mathbb{F}_2[t]/(P_k(t))$ ($P_k(t)=t^{2\cdot 3^k}+t^{3^k}+1$ provably irreducible, $m \le \lfloor\log_2 r\rfloor + 1$) achieves **exact $H_1(U)+H_1(V) \ge m + 1$** via Edmonds's Matroid Intersection Theorem against all balanced affine functions (strictly beating random $\mathrm{GL}_r$), and $H_1(U)+H_1(V) \ge (1 - h_2(\frac{1-\eta}{2}))(m+1) \ge \frac{\eta^2}{2\ln 2}(m+1)$ against all balanced functions with $\max_{\alpha\neq 0}|\widehat{f_i}(\alpha)| \ge \eta$ (covering all $s$-Fourier-sparse functions and $d$-juntas); honest nonlinear control confirms collapse to $2.2475$ on flat-spectrum $\langle t\rangle$-coset arcs ($\max|\widehat{f}| = 0.125$). | Suite 7 |

---

## 1. Track D1: Explicit $2$-Layout Bounds for Small $m$ ($m = 3, 4$), Exact Finite-$N$ Audit, and the $m = 3$ Signed-Ramanujan Barrier

For even $N \ge 4$ and $\pi = (\pi_1, \dots, \pi_m) \in S_N^m$ normalized with $\pi_1 = \mathrm{id}$ (strictly WLOG by `ag/09` Track 1 Theorem 1.1), write
$$E(\pi_1, \dots, \pi_m) \;:=\; \min_{f_1, \dots, f_m : [N] \to \{-1,+1\} \text{ balanced}} \bigl(H_1(U) + H_1(V)\bigr),$$
where $U(X) = (f_1(X), \dots, f_m(X))$ and $V(X) = (f_1(X), f_2(\pi_2 X), \dots, f_m(\pi_m X))$ for $X \sim \mathrm{Unif}([N])$. For $m = 2$, $M_2(1; N, 2) = 2 + h_2(2/N)$ is attained by $\pi_2 = (1\,\dots\,N-1)(N)$; thus $m = 3$ is the smallest nontrivial case.

### 1.1 Theorem D1.1 (Signed-Expander Lower Bounds for $m = 3, 4$, Exact Squaring & Pair-Graph Lemmas, and Explicit $O(\log N)$-Space Realizations)

For any permutation tuple $(\sigma_1, \dots, \sigma_d) \in S_N^d$, define its **signed** and **unsigned** spectral norms on $L^2_0([N]) := \{v \in \mathbb{R}^N : \sum_x v_x = 0\}$:
$$\lambda_{\mathrm{sgn}}(\sigma_1, \dots, \sigma_d) \;:=\; \max_{s \in \{-1,+1\}^d} \left\| \frac{1}{2d}\sum_{j=1}^d s_j \bigl(P_{\sigma_j} + P_{\sigma_j}^{-1}\bigr)\Big|_{L^2_0([N])} \right\|_{\mathrm{op}}, \qquad \lambda_+(\sigma_1, \dots, \sigma_d) \;:=\; \left\| \frac{1}{2d}\sum_{j=1}^d \bigl(P_{\sigma_j} + P_{\sigma_j}^{-1}\bigr)\Big|_{L^2_0([N])} \right\|_{\mathrm{op}},$$
where $(P_\sigma v)(x) := v(\sigma(x))$. For a symmetric subset $S \subseteq S_N$ ($S = S^{-1}$), define the off-diagonal pair-graph norm on $\Omega_2 := [N]^2 \setminus \Delta$ ($\Delta = \{(x, x) : x \in [N]\}$):
$$\lambda_2^{(2)}(S) \;:=\; \left\| \frac{1}{|S|}\sum_{g \in S} (P_g \otimes P_g)\Big|_{L^2_0(\Omega_2)} \right\|_{\mathrm{op}}.$$

**Theorem D1.1.**
1. *(Signed-Expander Lower Bound for All $m \ge 3$)* For every $m \ge 3$ and every $(\sigma_2, \dots, \sigma_m) \in S_N^{m-1}$,
   $$E(\mathrm{id}, \sigma_2, \dots, \sigma_m) \;\ge\; 2 + h_2\!\left(\frac{1 - \lambda_{\mathrm{sgn}}(\sigma_2, \dots, \sigma_m)}{2}\right).$$
   Moreover, for $m = 3$, letting $\lambda_6^* := \max\bigl(\lambda_{\mathrm{sgn}}(\sigma, \tau, \sigma^{-1}\tau),\; \lambda_{\mathrm{sgn}}(\sigma^{-1}, \tau^{-1}, \sigma\tau^{-1})\bigr)$,
   $$E(\mathrm{id}, \sigma, \tau) \;\ge\; 2 + h_2\!\left(\frac{3\bigl(1 - \lambda_6^*\bigr)}{7}\right).$$
2. *(Universal Squaring Lemma and Pair-Graph Signed-Norm Lemma)* For every $(\sigma_1, \dots, \sigma_d) \in S_N^d$,
   $$\lambda_{\mathrm{sgn}}(\sigma_1, \dots, \sigma_d) \;\le\; \sqrt{\frac{1 + \lambda_+(\sigma_1^2, \dots, \sigma_d^2)}{2}}.$$
   Furthermore, if $S = \{\sigma_1, \sigma_1^{-1}, \dots, \sigma_d, \sigma_d^{-1}\}$ (counted with multiplicity $2d$), then for every balanced $f : [N] \to \{-1,+1\}$ and every $s \in \{-1,+1\}^d$,
   $$\left| \frac{1}{2d}\sum_{j=1}^d s_j \cdot \frac{1}{N}\big\langle f,\, (P_{\sigma_j} + P_{\sigma_j}^{-1}) f \big\rangle \right| \;\le\; \sqrt{\lambda_2^{(2)}(S) + \frac{1}{N - 1}}.$$
3. *(Explicit $O(\log N)$-Space Realizations)*
   - **($m = 3$, all odd primes $p \ge 5$, $N = p + 1$ even):** On $\mathbb{P}^1(\mathbb{F}_p)$, let $\sigma(x) = x + 1$ and $\tau(x) = \frac{x}{x + 1}$ ($A = \bigl(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\bigr)$, $B = \bigl(\begin{smallmatrix}1&0\\1&1\end{smallmatrix}\bigr)$). Then $\sigma^2 = A^2, \tau^2 = B^2$ generate the Sanov subgroup $\Gamma(2) \le \mathrm{SL}_2(\mathbb{Z})$, so by Selberg's $3/16$ theorem (Selberg 1965; Brooks 1986; Lubotzky 1994), there is an absolute constant $c_{\mathrm{Sel}} > 0$ such that $\lambda_+(\sigma^2, \tau^2) \le 1 - c_{\mathrm{Sel}}$ for all primes $p \ge 5$; hence $E(\mathrm{id}, \sigma, \tau) \ge 2 + c_3$ for an explicit constant $c_3 > 0$ uniformly across all $p \ge 5$ (numerically $\lambda_+(\sigma^2,\tau^2) \le 0.857$ for $p \le 199$).
   - **($m = 4$, explicit closed-form constant via LPS $p = 5$):** For every odd prime $q > 2\sqrt{5}$ ($q \ge 11$) with $\left(\frac{5}{q}\right) = +1$ (in particular $q \equiv 1 \pmod 4$ in canonical LPS 1988, and $q \equiv 3 \pmod 4$ via $x^2 + y^2 \equiv -1 \pmod q$), the $p + 1 = 6$ LPS generators $S_5 \subset \mathrm{PSL}_2(\mathbb{F}_q)$ acting on $\mathbb{P}^1(\mathbb{F}_q)$ ($N = q + 1$ even) have no involutions (since $2a_0 \in \{2\} \not\equiv 0 \pmod q$), forming $3$ inverse pairs $\{g_1^{\pm 1}, g_2^{\pm 1}, g_3^{\pm 1}\}$ computable in $O(\log N)$ space. By 2-transitivity of $\mathrm{PSL}_2(\mathbb{F}_q)$ on $\mathbb{P}^1(\mathbb{F}_q)$ and LPS (1988, Theorem 4.1), $\lambda_2^{(2)}(S_5) \le \frac{\sqrt{5}}{3}$, giving unconditionally:
     $$E(\mathrm{id}, g_1, g_2, g_3) \;\ge\; 2 + h_2\!\left(\frac{1 - \sqrt{\frac{\sqrt{5}}{3} + \frac{1}{N - 1}}}{2}\right) \;=\; 2 + h_2\!\left(\frac{1 - 5^{1/4}/\sqrt{3}}{2}\right) - o_N(1) \;=\; \mathbf{2.359660 - o_N(1)}.$$

**Proof.**
*(Part 1)* For any two balanced functions $g, h : [N] \to \{-1,+1\}$, define $d(g, h) := \min_{s \in \{-1,+1\}} \Pr_X[g(X) \neq s h(X)] \in [0, 1/2]$. First, $d$ is a permutation-invariant pseudometric: $d(g \circ \pi, h \circ \pi) = d(g, h)$, and if $d(g, h) = \Pr[g \neq s_1 h]$ and $d(h, k) = \Pr[h \neq s_2 k]$, then $d(g, k) \le \Pr[g \neq s_1 s_2 k] \le \Pr[g \neq s_1 h] + \Pr[s_1 h \neq s_1 s_2 k] = d(g, h) + d(h, k)$. Second, let $a := \Pr[g=+1, h=+1]$. Balancedness forces $\Pr[g=+1, h=-1] = \Pr[g=-1, h=+1] = \frac{1}{2} - a$ and $\Pr[g=-1, h=-1] = a$, so conditioned on $h = +1$ (resp. $h = -1$), $g$ has distribution $(2a, 1-2a)$ (resp. $(1-2a, 2a)$). Since $\Pr[g \neq h] = 1 - 2a$, this yields the exact identity
$$H_1(g \mid h) \;=\; h_2(1 - 2a) \;=\; h_2(d(g, h)).$$
Now fix any balanced $(f_1, \dots, f_m)$ and put $p_j := d(f_1, f_j)$, $q_j := d(f_1, f_j \circ \sigma_j)$ ($2 \le j \le m$), $P := \max_{j \ge 2} p_j$, and $Q := \max_{j \ge 2} q_j$. Because $h_2$ is strictly increasing on $[0, 1/2]$,
$$H_1(U) \;\ge\; \max_{j \ge 2} H_1(f_1, f_j) \;=\; 1 + h_2(P), \qquad H_1(V) \;\ge\; \max_{j \ge 2} H_1(f_1, f_j \circ \sigma_j) \;=\; 1 + h_2(Q).$$
By permutation invariance and the triangle inequality, $d(f_1, f_1 \circ \sigma_j) \le d(f_1, f_j \circ \sigma_j) + d(f_j \circ \sigma_j, f_1 \circ \sigma_j) = q_j + p_j \le P + Q$. Choose $s_j \in \{-1,+1\}$ so that $\frac{1}{N}\langle f_1, s_j P_{\sigma_j} f_1 \rangle = 1 - 2 d(f_1, f_1 \circ \sigma_j)$ (since $\frac{1}{N}\langle f_1, P_{\sigma_j} f_1 \rangle = 1 - 2\Pr[f_1 \neq f_1 \circ \sigma_j]$ and $\langle f_1, P_{\sigma_j}^{-1} f_1\rangle = \langle f_1, P_{\sigma_j} f_1\rangle$ for real $f_1$). Because $f_1 \in L^2_0([N])$ with $\|f_1\|_2^2 = N$,
$$1 - \frac{2}{m-1}\sum_{j=2}^m d(f_1, f_1 \circ \sigma_j) \;=\; \frac{1}{N}\left\langle f_1,\, \frac{1}{2(m-1)}\sum_{j=2}^m s_j(P_{\sigma_j} + P_{\sigma_j}^{-1}) f_1 \right\rangle \;\le\; \lambda_{\mathrm{sgn}}(\sigma_2, \dots, \sigma_m).$$
Hence $P + Q \ge \frac{1}{m-1}\sum_{j=2}^m (p_j + q_j) \ge \frac{1 - \lambda_{\mathrm{sgn}}}{2}$. On $[0, 1/2]$, concavity of $h_2$ with $h_2(0) = 0$ implies $h_2(P) + h_2(Q) \ge h_2(P + Q)$ if $P + Q \le 1/2$, while if $P + Q > 1/2$ then $h_2(P) + h_2(Q) \ge 2(P + Q) > 1 \ge h_2(\frac{1-\lambda_{\mathrm{sgn}}}{2})$. Thus $H_1(U) + H_1(V) \ge 2 + h_2(\frac{1 - \lambda_{\mathrm{sgn}}}{2})$.

For the $m = 3$ triangle bound, set $\widetilde{P} := \max(p_2, p_3, d(f_2, f_3))$ and $\widetilde{Q} := \max(q_2, q_3, d(f_2 \circ \sigma, f_3 \circ \tau))$. Then $H_1(U) \ge 1 + h_2(\widetilde{P})$ and $H_1(V) \ge 1 + h_2(\widetilde{Q})$. Moreover,
$$d(f_1, f_1 \circ \sigma^{-1}\tau) = d(f_1 \circ \sigma, f_1 \circ \tau) \le d(f_1 \circ \sigma, f_2 \circ \sigma) + d(f_2 \circ \sigma, f_3 \circ \tau) + d(f_3 \circ \tau, f_1 \circ \tau) = p_2 + d(f_2 \circ \sigma, f_3 \circ \tau) + p_3 \le 2\widetilde{P} + \widetilde{Q}.$$
Summing with $d(f_1, f_1 \circ \sigma) \le \widetilde{P} + \widetilde{Q}$ and $d(f_1, f_1 \circ \tau) \le \widetilde{P} + \widetilde{Q}$ gives $4\widetilde{P} + 3\widetilde{Q} \ge \frac{3}{2}(1 - \lambda_{\mathrm{sgn}}(\sigma, \tau, \sigma^{-1}\tau)) \ge \frac{3}{2}(1 - \lambda_6^*)$. Replacing $(f_1, f_2, f_3)$ by $(f_1, f_2 \circ \sigma, f_3 \circ \tau)$ and $(\sigma, \tau)$ by $(\sigma^{-1}, \tau^{-1})$ swaps $U \leftrightarrow V$ and $\widetilde{P} \leftrightarrow \widetilde{Q}$, giving $3\widetilde{P} + 4\widetilde{Q} \ge \frac{3}{2}(1 - \lambda_{\mathrm{sgn}}(\sigma^{-1}, \tau^{-1}, \sigma\tau^{-1})) \ge \frac{3}{2}(1 - \lambda_6^*)$. Adding yields $\widetilde{P} + \widetilde{Q} \ge \frac{3(1 - \lambda_6^*)}{7}$, and concavity of $h_2$ finishes the bound.

*(Part 2 — Squaring Lemma)* Fix any unit vector $v \in L^2_0([N])$ and any signs $s_1, \dots, s_d \in \{-1, +1\}$. For each unitary permutation matrix $P_{\sigma_j}$, let $\mu_j$ be the spectral probability measure of $P_{\sigma_j}$ at $v$ on the unit circle $e^{i\theta}$, and put $x_j := \frac{1}{2}\langle v, s_j(P_{\sigma_j} + P_{\sigma_j}^{-1}) v \rangle = \int s_j \cos\theta\, d\mu_j(\theta) \in [-1, 1]$. By the identity $\cos(2\theta) = 2(s_j\cos\theta)^2 - 1$ and Jensen's inequality (first on $\mu_j$, then across $j = 1, \dots, d$),
$$\lambda_+(\sigma_1^2, \dots, \sigma_d^2) \;\ge\; \frac{1}{d}\sum_{j=1}^d \int \cos(2\theta)\, d\mu_j(\theta) \;\ge\; \frac{1}{d}\sum_{j=1}^d \bigl(2x_j^2 - 1\bigr) \;\ge\; 2\left(\frac{1}{d}\sum_{j=1}^d x_j\right)^2 - 1.$$
Solving for $|\frac{1}{d}\sum_j x_j|$ and taking the supremum over $v$ and $s$ yields $\lambda_{\mathrm{sgn}}(\sigma_1, \dots, \sigma_d) \le \sqrt{(1 + \lambda_+(\sigma_1^2, \dots, \sigma_d^2))/2}$.

*(Part 2 — Pair-Graph Signed-Norm Lemma)* Let $f \in \{-1,+1\}^N$ be balanced and $s_1, \dots, s_d \in \{-1,+1\}$, setting $s(\sigma_j) = s(\sigma_j^{-1}) = s_j$. By Cauchy–Schwarz,
$$\left(\frac{1}{2d}\sum_{g \in S} s(g) \cdot \frac{1}{N}\langle f, P_g f\rangle\right)^2 \;\le\; \frac{1}{2d}\sum_{g \in S} \left(\frac{1}{N}\langle f, P_g f\rangle\right)^2 \;=\; \frac{1}{N^2}\Big\langle f \otimes f,\, T^{(2)} (f \otimes f) \Big\rangle,$$
where $T^{(2)} := \frac{1}{2d}\sum_{g \in S} (P_g \otimes P_g)$. Split $[N]^2 = \Delta \sqcup \Omega_2$ (both $T^{(2)}$-invariant):
- On $\Delta$: $f(z)^2 = 1$ identically, so the diagonal contribution is exactly $\frac{1}{N^2}\sum_{z=1}^N 1 = \frac{1}{N}$.
- On $\Omega_2$ (size $N(N-1)$): $\sum_{u \neq v} f(u)f(v) = (\sum_u f(u))^2 - \sum_u f(u)^2 = -N$, so the constant-component projection has mean $-\frac{1}{N-1}$ and contributes $\frac{1}{N^2}\cdot\frac{(-N)^2}{N(N-1)} = \frac{1}{N(N-1)}$. The centered residual $(f\otimes f)|_{\Omega_2} + \frac{1}{N-1}\mathbf{1}_{\Omega_2} \in L^2_0(\Omega_2)$ has squared norm $N(N-1) - \frac{N}{N-1} < N^2$, so it contributes at most $\lambda_2^{(2)}(S)$.
Summing $\frac{1}{N} + \frac{1}{N(N-1)} = \frac{1}{N-1}$ gives the exact bound $\le \lambda_2^{(2)}(S) + \frac{1}{N-1}$; taking square roots finishes the proof.

*(Part 3)* The $\mathbb{P}^1(\mathbb{F}_p)$ claim is immediate from Parts 1–2 and Selberg's theorem on $\Gamma(2) = \langle A^2, B^2\rangle$ acting on $\mathrm{SL}_2(\mathbb{F}_p)$ (and hence its quotient $\mathbb{P}^1(\mathbb{F}_p)$). For LPS $p = 5$, any $M_\alpha \in S_5$ satisfies $\mathrm{Tr}(M_\alpha) = 2a_0$ with $a_0 > 0$ odd and $a_0^2 \le 5 \implies a_0 = 1$, so $2a_0 = 2 \not\equiv 0 \pmod q$ for all $q \ge 11$, ruling out involutions; 2-transitivity of $\mathrm{PSL}_2(\mathbb{F}_q)$ on $\mathbb{P}^1(\mathbb{F}_q)$ (proved in §2.2 below) embeds $L^2_0(\Omega_2) \hookrightarrow L^2_0(\mathrm{PSL}_2(\mathbb{F}_q))$ isometrically, so LPS (1988, Theorem 4.1) gives $\lambda_2^{(2)}(S_5) \le \frac{2\sqrt{5}}{6} = \frac{\sqrt{5}}{3}$. Substituting into Part 2 (with $s_j$ aligning $d(f_1, f_1 \circ g_j)$) and Part 1 yields the stated bound. $\square$

### 1.2 Theorem D1.2 (Exact $m = 3$ Signed-Ramanujan Spectral Barrier via a $6$-Vertex $L$-Lift)

Can signed Ramanujan spectral expansion ($\lambda_{\mathrm{sgn}}(\sigma, \tau) \le \frac{\sqrt{3}}{2} + o(1)$) alone prove $E(\mathrm{id}, \sigma, \tau) \ge 3 - o(1)$ at $m = 3$? **No!**

**Theorem D1.2 (Exact $m = 3$ Signed-Ramanujan Barrier).**
*For every integer $L \ge 1$ ($N = 6L$), identify $[N] = [L] \times \{0, 1, 2\} \times \{0, 1\}$ and, given six permutations $p_1, \dots, p_6 \in S_L$, define two bijections $\sigma, \tau \in S_N$ by:*
$$\begin{aligned}
\sigma(x, 0, b) &= (p_1(x), 1, b), & \sigma(x, 1, b) &= (p_2(x), 2, b), & \sigma(x, 2, b) &= (p_3(x), 0, b), \\
\tau(x, 0, b) &= (p_4(x), 0, b \oplus 1), & \tau(x, 1, b) &= (p_5(x), 2, b), & \tau(x, 2, b) &= (p_6(x), 1, b).
\end{aligned}$$
*Then:*
1. *(Deterministic Sub-$3$ Collapse)* For **every** choice of $p_1, \dots, p_6 \in S_L$, setting $f_1 = f_2 = f_3 = f(x, c, b) := (-1)^b$ ($O(1)$ space, exact balance) yields
   $$H_1(U) = 1, \qquad H_1(V) = 1 + h_2(1/3), \qquad E(\mathrm{id}, \sigma, \tau) \;\le\; 2 + h_2(1/3) \;=\; \frac{4}{3} + \log_2 3 \;\approx\; \mathbf{2.918296 \;<\; 3}.$$
2. *(Asymptotically Optimal Signed Ramanujan Expansion)* When $p_1, \dots, p_6 \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}(S_L)$, with probability $1 - o_L(1)$ as $L \to \infty$,
   $$\lambda_{\mathrm{sgn}}(\sigma, \tau) \;\le\; \frac{\sqrt{3}}{2} + o_L(1) \;\approx\; 0.866025 + o_L(1).$$

**Proof.**
(1) Since $\sigma$ preserves $b$, $f(\sigma(x, c, b)) = f(x, c, b)$ everywhere, while $f(\tau(x, c, b)) = -f(x, c, b)$ iff $c = 0$ (exact probability $1/3$, independent of $b$). Hence $U(X) = (-1)^b(1,1,1)$ ($H_1(U) = 1$) and $V(X) = (-1)^b(1, 1, (-1)^{\mathbf{1}[c=0]})$ has exact distribution $(\frac{1}{3}, \frac{1}{3}, \frac{1}{6}, \frac{1}{6})$ with $H_1(V) = 1 + h_2(1/3)$.

(2) Decompose $L^2_0([N]) = \bigl(L^2_0([3L]) \otimes \mathbf{1}_+\bigr) \oplus \bigl(L^2([3L]) \otimes \mathbf{1}_-\bigr)$ under the sheet-flip involution $b \mapsto b \oplus 1$ (which commutes with both $\sigma$ and $\tau$). On $\mathbb{C}^3 \otimes L^2([L]) \cong L^2([3L])$, the two operators $T_\pm := \frac{1}{4}((P_\sigma + P_\sigma^{-1}) \pm (P_\tau + P_\tau^{-1}))$ act on the $\mathbf{1}_+$ sheet as $A_\pm$ and on the $\mathbf{1}_-$ sheet as $\mathcal{M}_\pm$:
$$A_\pm = \frac{1}{4}\bigl(E_{01} P_1 + E_{12} P_2 + E_{20} P_3 \pm (E_{00} P_4 + E_{12} P_5 + E_{21} P_6) + \mathrm{h.c.}\bigr),$$
$$\mathcal{M}_\pm = \frac{1}{4}\bigl(E_{01} P_1 + E_{12} P_2 + E_{20} P_3 \pm (-E_{00} P_4 + E_{12} P_5 + E_{21} P_6) + \mathrm{h.c.}\bigr),$$
where $E_{ab} \in M_3(\mathbb{C})$ is the standard matrix unit and $P_k := P_{p_k} \in M_L(\mathbb{C})$. Each operator preserves the orthogonal splitting $\bigl(\mathbb{C}^3 \otimes \mathbf{1}_L\bigr) \oplus \bigl(\mathbb{C}^3 \otimes L^2_0([L])\bigr)$:
- **Old subspace $\mathbb{C}^3 \otimes \mathbf{1}_L$ ($P_k \mapsto 1$):** The four exact $3\times 3$ quotient matrices are
  $$A_+^{(0)} = \frac{1}{4}\!\begin{pmatrix}2&1&1\\1&0&3\\1&3&0\end{pmatrix},\quad A_-^{(0)} = \frac{1}{4}\!\begin{pmatrix}-2&1&1\\1&0&-1\\1&-1&0\end{pmatrix},\quad \mathcal{M}_+^{(0)} = \frac{1}{4}\!\begin{pmatrix}-2&1&1\\1&0&3\\1&3&0\end{pmatrix},\quad \mathcal{M}_-^{(0)} = \frac{1}{4}\!\begin{pmatrix}2&1&1\\1&0&-1\\1&-1&0\end{pmatrix}.$$
  Their exact spectra (verified to $10^{-12}$ in Suite 2) are: $A_+^{(0)}|_{\mathbf{1}^\perp}: \{+\frac{1}{4}, -\frac{3}{4}\}$; $A_-^{(0)}: \{0, +\frac{1}{4}, -\frac{3}{4}\}$; $\mathcal{M}_+^{(0)}: \{-\frac{3}{4}, \frac{1 \pm \sqrt{33}}{8}\}$; $\mathcal{M}_-^{(0)}: \{+\frac{1}{4}, \frac{1 \pm \sqrt{17}}{8}\}$. Every single nontrivial old eigenvalue satisfies
  $$|\lambda_{\mathrm{old}}| \;\le\; \frac{1 + \sqrt{33}}{8} \;\approx\; 0.843070 \;<\; \frac{\sqrt{3}}{2} \;\approx\; 0.866025.$$
- **New subspace $\mathbb{C}^3 \otimes L^2_0([L])$:** All four operators are degree-$1$ self-adjoint matrix polynomials in six independent uniform random permutation matrices $P_1, \dots, P_6$. By Bordenave–Collins (2019, *Annals of Mathematics* 190(3), Theorem 3 — strong asymptotic freeness of independent random permutation matrices), with probability $1 - o_L(1)$ the operator norm of each of $A_\pm, \mathcal{M}_\pm$ on $\mathbb{C}^3 \otimes L^2_0([L])$ converges to the norm of the corresponding free operator on $\mathbb{C}^3 \otimes \ell^2(F_6)$, which is the normalized signed adjacency operator of the universal cover $\widetilde{G_0} = \mathbb{T}_4$ (the infinite $4$-regular tree). Because every $\pm 1$ edge signing on a tree is unitarily gauge-equivalent (by flipping vertex signs along BFS layers) to all $+1$, the universal-cover norm is identically the Kesten–McKay spectral radius $\rho(\mathbb{T}_4) = \frac{2\sqrt{3}}{4} = \frac{\sqrt{3}}{2}$. Combining old and new subspaces proves $\lambda_{\mathrm{sgn}}(\sigma, \tau) \le \frac{\sqrt{3}}{2} + o_L(1)$ w.h.p. $\square$

### 1.3 Finite-$N$ Explicit Benchmark Table ($N = 8, 12, 14, 16, 20, 24$; $m = 3, 4$)

Verified in Suite 1 (exact exhaustive minimization over all $\frac{1}{2}\binom{N}{N/2}$ identical balanced functions for $N \le 16$, multi-start identical + distinct adversarial simulated annealing for all $N$, and certified proved spectral lower bounds `LB4` from Theorem D1.1(1)):

| $N$ | Explicit $O(\log N)$-Space Family | $m=3$ $(A, B)$ min | $m=3$ $(A^2, B^2)$ min | Proved `LB4` $(A^2, B^2)$ | $m=4$ min |
|---:|---|---:|---:|---:|---:|
| $8$ | $\mathbb{P}^1(\mathbb{F}_7)$ (exact ident + SA) | $3.0000$ | $3.0000$ | $2.6009$ | $3.0000$ |
| $12$ | $\mathbb{P}^1(\mathbb{F}_{11})$ (exact ident + SA) | $2.9183$ | $2.9508$ | $2.3967$ | $3.4591$ |
| $14$ | $\mathbb{P}^1(\mathbb{F}_{13})$ (exact ident + SA) | $2.8631$ | **$3.1488$** | $2.4545$ | $3.6106$ |
| $16$ | $\mathbb{F}_{2^4}$ Möbius $\alpha_i+\beta_i(x+\gamma_i)^{-1}$ (exact + SA) | — | $2.9544$ (Möb) | $2.4089$ | $3.5000$ |
| $20$ | $\mathbb{P}^1(\mathbb{F}_{19})$ (SA ident + distinct) | $2.7219$ | **$3.2261$** | $2.4868$ | $3.5219$ |
| $24$ | $\mathbb{P}^1(\mathbb{F}_{23})$ (SA ident + distinct) | $2.9183$ | **$3.1148$** | $2.4083$ | $3.7213$ |

**Key finite-$N$ diagnostic:** On $\mathbb{P}^1(\mathbb{F}_p)$, the elementary modular pair $(A, B) = (x+1, \frac{x}{x+1})$ drops strictly below $3$ at $N = 12, 14, 20, 24$ (down to $2.7219$ at $N = 20$) due to the short relation $(A B^{-1} A)^4 = I$, whereas the free Sanov pair $(A^2, B^2) = (x+2, \frac{x}{2x+1})$ eliminates short relations and stays strictly above $3.11$ across $N = 14, 20, 24$!

---

## 2. Track D2: Unconditional Explicit $O(\log N)$-Space $2$-Layout Growing-Entropy Theorem & Refutation of All Direct-Product Variants

### 2.1 Theorem D2.1 (Pair-Graph Disagreement Bound & Sharp Balanced-Marginal Entropy Upgrade)

In `ag/09` Track 2 Theorem 3.1(a), getting $H_1(U) + H_1(V) \ge (\frac{1}{2}-o(1))\log_2 m$ required bounding $\lambda(G_I) \le C/\sqrt{|I|}$ simultaneously for all $2^m - 1$ subsets $I \subseteq [m]$ — a hypothesis no explicit construction was known to satisfy. By passing to the **second moment** over $i \in [m]$, we replace all $2^m$ subset spectral gaps by **one single spectral norm** $\lambda_2^{(2)}$ on $\Omega_2 = [N]^2 \setminus \Delta$, AND we **double** the entropy conversion constant from $\frac{1}{2}$ to the sharp $1$.

**Theorem D2.1.**
1. *(Pair-Graph Zero-Edge Disagreement Bound)* Let $\pi = (\pi_1, \dots, \pi_m) \in S_N^m$ have $1$-point norm $\lambda_1 := \|\frac{1}{m}\sum_{i=1}^m P_{\pi_i}|_{L^2_0([N])}\|_{\mathrm{op}}$ and off-diagonal pair-graph norm $\lambda_2^{(2)} := \|\frac{1}{m}\sum_{i=1}^m (P_{\pi_i}\otimes P_{\pi_i})|_{L^2_0(\Omega_2)}\|_{\mathrm{op}}$. Then for **every** tuple $f_1, \dots, f_m : [N] \to \{-1,+1\}$ (not even requiring balance!) and every $(u, v) \in \mathrm{supp}(U) \times \mathrm{supp}(V)$ with $d := d_H(u, v) \ge 1$,
   $$\mu(u)\,\nu(v) \;\le\; A(d) + \frac{B(d)}{\sqrt{A(d)}}, \qquad A(d) := \frac{m}{d}\!\left(\lambda_2^{(2)} + \frac{1}{N - 1}\right),\quad B(d) := \frac{m \lambda_1}{d N}.$$
2. *(Sharp Balanced-Marginal Entropy Upgrade)* Let $\mu, \nu$ be **any** two distributions on $\{-1,+1\}^m$ whose $1$-bit marginals satisfy $\min(\Pr[U_i=+1], \Pr[U_i=-1]) \ge \frac{1}{2} - \eta$ and $\min(\Pr[V_i=+1], \Pr[V_i=-1]) \ge \frac{1}{2} - \eta$ for all $i \in [m]$ (for exact balance, $\eta = 0$). Fix $\alpha \in (0, \frac{1}{2} - \eta)$ and set $p := \frac{1/2 - \eta - \alpha}{1 - \alpha} \in (0, \frac{1}{2})$. If $\mu(u)\nu(v) \le 2^{-L}$ holds for every $(u, v)$ with $d_H(u, v) \ge \alpha m$, then
   $$H_1(U) + H_1(V) \;\ge\; 2p\, L \;+\; 2(1 - 2p)\log_2\!\left(\frac{2}{1 + 2\eta}\right).$$
   In particular, for balanced marginals ($\eta = 0$) and $\mu(u)\nu(v) \le C / d_H(u, v)$ ($\forall u \neq v$), choosing $\alpha = 1 / \log_2(m / C)$ yields
   $$H_1(U) + H_1(V) \;\ge\; \frac{1 - 2\alpha}{1 - \alpha}\log_2\!\left(\frac{\alpha m}{C}\right) + \frac{2\alpha}{1 - \alpha} \;=\; \bigl(1 - o(1)\bigr)\log_2\!\left(\frac{m}{C}\right).$$

**Proof.**
*(Part 1)* Put $A := L_v$ ($\nu := |A|/N > 0$), $B := R_u$ ($\mu := |B|/N > 0$), $\tilde{a} := \mathbf{1}_A - \nu\mathbf{1} \in L^2_0([N])$, and $\tilde{b} := \mathbf{1}_B - \mu\mathbf{1} \in L^2_0([N])$, so $\|\tilde{a}\|_2^2 = \nu(1-\nu)N$ and $\|\tilde{b}\|_2^2 = \mu(1-\mu)N$. By Track 2 Theorem 1.1, $e_{G_{D(u,v)}}(A, B) = 0$, so for every $i \in D(u, v)$,
$$0 \;=\; \frac{1}{N}\langle \mathbf{1}_A, P_{\pi_i}\mathbf{1}_B\rangle \;=\; \nu\mu + \frac{1}{N}\langle \tilde{a}, P_{\pi_i}\tilde{b}\rangle \;\Longrightarrow\; \frac{1}{N}\langle \tilde{a}, P_{\pi_i}\tilde{b}\rangle \;=\; -\nu\mu.$$
Squaring, summing over $i \in D(u, v)$ ($|D(u, v)| = d$), and extending to all $i \in [m]$ gives
$$d\,(\nu\mu)^2 \;\le\; \sum_{i=1}^m \left(\frac{1}{N}\langle \tilde{a}, P_{\pi_i}\tilde{b}\rangle\right)^2 \;=\; \frac{m}{N^2}\Big\langle \tilde{a}\otimes\tilde{a},\, T^{(2)}(\tilde{b}\otimes\tilde{b}) \Big\rangle.$$
Split $[N]^2 = \Delta \sqcup \Omega_2$ (both preserved by every $P_{\pi_i}\otimes P_{\pi_i}$):
- *Diagonal $\Delta$:* Since $\tilde{a}(z)^2 = \nu(1-\nu) + (1-2\nu)\tilde{a}(z)$ and $\tilde{b}(z)^2 = \mu(1-\mu) + (1-2\mu)\tilde{b}(z)$,
  $$\frac{1}{N^2}\sum_{z=1}^N \tilde{a}(z)^2 \bigl(T^{(1)} \tilde{b}^2\bigr)(z) \;=\; \frac{1}{N}\!\left[\nu(1-\nu)\mu(1-\mu) + (1-2\nu)(1-2\mu)\frac{1}{N}\langle \tilde{a}, T^{(1)}\tilde{b}\rangle\right] \;\le\; \frac{1}{N}\bigl[\nu\mu + \lambda_1\sqrt{\nu\mu}\bigr].$$
- *Off-diagonal $\Omega_2$:* Let $\hat{a}_2 := (\tilde{a}\otimes\tilde{a})|_{\Omega_2}$ and $\hat{b}_2 := (\tilde{b}\otimes\tilde{b})|_{\Omega_2}$. Since $\sum_{z \neq z'} \tilde{a}(z)\tilde{a}(z') = (\sum_z \tilde{a}(z))^2 - \sum_z \tilde{a}(z)^2 = -\nu(1-\nu)N$, the constant-component contribution on $\Omega_2$ is $\frac{1}{N^2}\cdot\frac{\nu(1-\nu)\mu(1-\mu)N^2}{N(N-1)} \le \frac{\nu\mu}{N(N-1)}$. The centered projections $\hat{a}_{2,0}, \hat{b}_{2,0} \in L^2_0(\Omega_2)$ obey $\|\hat{a}_{2,0}\|_2 \le \|\tilde{a}\otimes\tilde{a}\|_2 = \nu(1-\nu)N \le \nu N$ and $\|\hat{b}_{2,0}\|_2 \le \mu N$, contributing at most $\lambda_2^{(2)}\nu\mu$.

Combining both pieces and using $\frac{1}{N} + \frac{1}{N(N-1)} = \frac{1}{N-1}$ yields $x^2 \le A(d)\,x + B(d)\sqrt{x}$ for $x := \mu\nu > 0$. Setting $x_0 := A(d) + B(d)/\sqrt{A(d)}$, if $x > x_0$ then $\sqrt{x}(x - A(d)) > \sqrt{x_0}(x_0 - A(d)) \ge \sqrt{A(d)}\cdot(B(d)/\sqrt{A(d)}) = B(d)$, contradicting $x^2 - A(d)x \le B(d)\sqrt{x}$. Hence $x \le x_0$.

*(Part 2)* Set $x_0 := \min_{u \in \mathrm{supp}(U)} \log_2(1/\mu(u))$ (attained at $u^*$) and $y_0 := \min_{v \in \mathrm{supp}(V)} \log_2(1/\nu(v))$ (attained at $v^*$). Since every coordinate marginal is at most $\frac{1}{2} + \eta$, $x_0, y_0 \ge c_\eta := \log_2(\frac{2}{1+2\eta}) > 0$, so $H_1(U) + H_1(V) \ge x_0 + y_0 \ge 2 c_\eta$. If $L \le 2 c_\eta$, then $2p L + 2(1-2p)c_\eta \le 2 c_\eta \le H_1(U) + H_1(V)$ trivially; if $L > 2 c_\eta$ and $x_0 + y_0 \ge L$, then since $2p < 1$ we have $H_1(U)+H_1(V) \ge x_0 + y_0 \ge L > 2p L + 2(1-2p)c_\eta$.

It remains to check $x_0 + y_0 < L$. For any fixed $v^*$, $\mathbb{E}_U[d_H(U, v^*)] = \sum_{i=1}^m \Pr[U_i \neq v^*_i] \ge (\frac{1}{2} - \eta) m$. By Markov's inequality on $m - d_H(U, v^*) \ge 0$, the set $E_U := \{u : d_H(u, v^*) \ge \alpha m\}$ satisfies
$$\mu(E_U) \;=\; 1 - \Pr\bigl[m - d_H(U, v^*) > (1-\alpha)m\bigr] \;\ge\; 1 - \frac{(1/2 + \eta)m}{(1-\alpha)m} \;=\; \frac{1/2 - \eta - \alpha}{1 - \alpha} \;=\; p.$$
For every $u \in E_U$, $\mu(u)\nu(v^*) \le 2^{-L} \implies \log_2(1/\mu(u)) \ge L - y_0 > x_0$; on $E_U^c$, $\log_2(1/\mu(u)) \ge x_0$. Thus
$$H_1(U) \;=\; \sum_{u \in E_U} \mu(u)\log_2\frac{1}{\mu(u)} + \sum_{u \notin E_U} \mu(u)\log_2\frac{1}{\mu(u)} \;\ge\; x_0 + \mu(E_U)(L - x_0 - y_0) \;\ge\; x_0 + p(L - x_0 - y_0).$$
Symmetrically, $H_1(V) \ge y_0 + p(L - x_0 - y_0)$. Adding the two inequalities gives
$$H_1(U) + H_1(V) \;\ge\; 2p L + (1 - 2p)(x_0 + y_0) \;\ge\; 2p L + 2(1 - 2p)c_\eta. \quad \square$$

*(Remark: Plugging Track 2 Theorem 3.1(a)'s hypothesis $\mu(u)\nu(v) \le C^2/d_H(u, v)$ into Part 2 immediately improves Track 2 Theorem 3.1(a) from $(\frac{1}{2}-o(1))\log_2 m$ to $(1-o(1))\log_2 m$, asymptotically matching Track 2 Theorem 3.1(b)'s Hadamard ceiling $\log_2 m + 2$.)*

### 2.2 Theorem D2.2 (First Unconditional Explicit $O(\log N)$-Space $2$-Layout Growing-Entropy Theorem)

**Theorem D2.2 (Explicit $O(\log N)$-Space LPS Pair-Graph Construction).**
*Let $p \equiv 1 \pmod 4$ be a prime ($m := p + 1 \ge 6$), and let $q \neq p$ be any odd prime with Legendre symbol $\left(\frac{p}{q}\right) = +1$ (covering canonical $q \equiv 1 \pmod 4$ in LPS 1988, and $q \equiv 3 \pmod 4$ including Mersenne primes $q = 2^r - 1 \implies N = 2^r$). On $\Omega := \mathbb{P}^1(\mathbb{F}_q) = \mathbb{F}_q \cup \{\infty\}$ ($N = q + 1$ even), let $\pi_1, \dots, \pi_m \in S_N$ be the Möbius actions of the $p + 1$ LPS generators $S_p \subset \mathrm{PSL}_2(\mathbb{F}_q)$ (defined by $a_0 + a_1\mathbf{i} + a_2\mathbf{j} + a_3\mathbf{k}$ with $a_0 > 0$ odd, $a_1, a_2, a_3$ even, $\sum a_j^2 = p$, mapped to $M_2(\mathbb{F}_q)$ via the lexicographically first $(x, y) \in \mathbb{F}_q^2$ with $x^2 + y^2 \equiv -1 \pmod q$). Then:*
1. *(Uniformity & Space)* Given $(q, p, i, z)$, both $\pi_i(z)$ and $\pi_i^{-1}(z)$ are deterministically computable in **$O(\log N)$ bits of workspace** (and $O(\sqrt{p}\cdot \mathrm{poly}(\log N))$ time; or $O(\mathrm{poly}(\log N))$ time for $q \equiv 1 \pmod 4$ given $i_q$).
2. *(Exact Ramanujan Pair-Graph Norm)* $\lambda_1 \le \lambda_2^{(2)}(S_p) \le \frac{2\sqrt{p}}{p + 1} < \frac{2}{\sqrt{m}}$.
3. *(Unconditional Support & Shannon Amplification)* For **every** balanced $(f_1, \dots, f_m) : \mathbb{P}^1(\mathbb{F}_q) \to \{-1,+1\}$:
   $$|\mathrm{supp}(U)|\cdot |\mathrm{supp}(V)| \;\ge\; \frac{m}{2\bigl(2\sqrt{m} + \frac{m}{N-1} + \frac{\sqrt{2}\,m^{5/4}}{N}\bigr)} \;=\; \frac{\sqrt{m}}{4 + O(\sqrt{m}/N)},$$
   and for every growing $m = p + 1$:
   $$H_1(U) + H_1(V) \;\ge\; \begin{cases} \left(\frac{1}{2} - o(1)\right)\log_2 m & \text{whenever } m = o(N^2), \\[4pt] \bigl(1 - o(1)\bigr)\log_2 N & \text{when } m = \Theta(N^2)\ \bigl(\text{matching the universal ceiling } 1 + \log_2 N\text{!}\bigr). \end{cases}$$
4. *(Extension to Every Large Even $N$, Including Every $N = 2^r$, and Every $m \ge 6$)* For any constant $A \ge 1$ and $6 \le m \le (\log N)^A$: deterministically find in $O(\log N)$ space the largest prime $p \le m - 1$ with $p \equiv 1 \pmod 4$ and the largest prime $q \le N - 1$ with $q \equiv 1 \pmod 4$ and $\left(\frac{p}{q}\right) = +1$; act by $S_p$ on $\{0,\dots,q\} \cong \mathbb{P}^1(\mathbb{F}_q)$, fix $\{q+1,\dots,N-1\}$, and pad the remaining $m - (p+1)$ coordinates with $\mathrm{id}$. Then $H_1(U) + H_1(V) \ge (\frac{1}{2} - o(1))\log_2 m$ holds unconditionally for **every** sufficiently large even $N$!

**Proof.**
(1) Scanning $(x, y) \in \mathbb{F}_q^2$ for $x^2 + y^2 \equiv -1 \pmod q$ (guaranteed to exist by pigeonhole since $|\{x^2\}| = |\{-1 - y^2\}| = \frac{q+1}{2}$), enumerating integer quaternions with $|a_j| \le \sqrt{p}$ until index $i$, and performing $\mathbb{F}_q$-arithmetic and inversion $z \mapsto z^{q-2} \bmod q$ all use $O(\log q + \log p) = O(\log N)$ bits of workspace.

(2) We verify directly that $G := \mathrm{PSL}_2(\mathbb{F}_q)$ acts **2-transitively** on $\mathbb{P}^1(\mathbb{F}_q)$: given any distinct $(u, v) \in \Omega_2$, the matrix $M \in \mathrm{SL}_2(\mathbb{F}_q)$ defined by $\bigl(\begin{smallmatrix}1&v\\0&1\end{smallmatrix}\bigr)$ if $u=\infty$, $\bigl(\begin{smallmatrix}u&-1\\1&0\end{smallmatrix}\bigr)$ if $v=\infty$, and $\bigl(\begin{smallmatrix}u & v(u-v)^{-1}\\ 1 & (u-v)^{-1}\end{smallmatrix}\bigr)$ if $u,v\in\mathbb{F}_q$ has $\det M = 1$ and maps $(\infty, 0) \mapsto (u, v)$. The stabilizer $T := \mathrm{Stab}_G(\infty, 0) = \{\mathrm{diag}(a, a^{-1})\}/\{\pm I\}$ has order $\frac{q-1}{2}$, so $\Omega_2 \cong G/T$ as a $G$-set (size $\frac{q(q^2-1)/2}{(q-1)/2} = q(q+1) = N(N-1)$). The map $(\iota\phi)(g) := |T|^{-1/2}\phi(gT)$ is a $G$-equivariant linear isometry $L^2_0(\Omega_2) \hookrightarrow L^2_0(G)$. Because $S_p = S_p^{-1}$ is symmetric, $T^{(2)}$ intertwines with the Cayley averaging operator $T_{\mathrm{Cay}} = \frac{1}{m}\sum_{s \in S_p} P_s^{(G)}$ on $L^2_0(G)$. Since $\left(\frac{p}{q}\right) = +1$, the quaternion algebra $H(\mathbb{F}_q) \cong M_2(\mathbb{F}_q)$ places $S_p$ inside the simple group $\mathrm{PSL}_2(\mathbb{F}_q)$ (hence non-bipartite for all $q \ge 5$), and by the LPS / Deligne Hecke-operator Ramanujan theorem (Lubotzky–Phillips–Sarnak 1988, Theorem 4.1; Davidoff–Sarnak–Valette 2003, §4.2), $\|T_{\mathrm{Cay}}|_{L^2_0(G)}\|_{\mathrm{op}} \le \frac{2\sqrt{p}}{p+1} < \frac{2}{\sqrt{m}}$. Hence $\lambda_2^{(2)}(S_p) \le \frac{2\sqrt{p}}{p+1}$, and identically $\Omega \cong G/B \implies \lambda_1 \le \frac{2\sqrt{p}}{p+1}$.

(3) By Theorem D2.1(1) with $\lambda_1, \lambda_2^{(2)} < \frac{2}{\sqrt{m}}$, every $(u, v)$ with $d = d_H(u, v) \ge 1$ satisfies
$$d\,\mu(u)\nu(v) \;\le\; 2\sqrt{m} + \frac{m}{N - 1} + \frac{\sqrt{d}\,\sqrt{2}\,m^{3/4}}{N} \;\le\; 2\sqrt{m} + \frac{m}{N - 1} + \frac{\sqrt{2}\,m^{5/4}}{N}.$$
Summing over $\mathrm{supp}(U)\times\mathrm{supp}(V)$ and using $\sum_{u,v}\mu(u)\nu(v)d_H(u,v) = \mathbb{E}_{U\perp V}[d_H(U, V)] = \frac{m}{2}$ gives the support bound. For Shannon entropy, on $d \ge \alpha m$, $A(d) \le \frac{1}{\alpha}(\frac{2}{\sqrt{m}} + \frac{1}{N-1})$ and $B(d)/\sqrt{A(d)} \le \frac{\sqrt{2}}{\sqrt{\alpha}\,m^{1/4}N}$, so $\mu(u)\nu(v) \le \frac{1}{\alpha}(\frac{2}{\sqrt{m}} + \frac{1}{N-1} + \frac{\sqrt{2}}{m^{1/4}N}) =: 2^{-L}$. Applying Theorem D2.1(2) with $\alpha = 1/\log_2(\min(\sqrt{m}, N))$ gives $(\frac{1}{2}-o(1))\log_2 m$ for $m = o(N^2)$ and $(1-o(1))\log_2 N$ for $m = \Theta(N^2)$.

(4) By the Prime Number Theorem in Arithmetic Progressions and Siegel–Walfisz (uniform for moduli $4p \le 4(\log N)^A$), $p = (1-o(1))m$ and $\varepsilon := 1 - \frac{q+1}{N} = o(1)$; deterministic trial division and Euler's criterion $p^{(q-1)/2} \bmod q$ find $(p, q)$ in $O(\log N)$ space. Letting $E := \mathbf{1}[X \in \Omega_q]$ ($\Pr[E=1] = 1 - \varepsilon$), balance on $[N]$ implies every coordinate positive fraction on $\Omega_q$ lies in $[\frac{1/2-\varepsilon}{1-\varepsilon}, \frac{1/2}{1-\varepsilon}]$, so $\eta := \frac{\varepsilon}{2(1-\varepsilon)} \to 0$. Conditioning on $E$ and dropping the padded coordinates yields $H_1(U)+H_1(V) \ge (1-\varepsilon)\bigl(H_1(U_{[p+1]}\mid E=1)+H_1(V_{[p+1]}\mid E=1)\bigr) \ge (1-\varepsilon)\cdot(\frac{1}{2}-o(1))\log_2(p+1) = (\frac{1}{2}-o(1))\log_2 m$. $\square$

**Honest Barrier Diagnosis (Why $\Omega_4$ Higher Moments Fail on $\mathbb{P}^1(\mathbb{F}_q)$):** Theorem D2.2 hits the exact $\Theta(\log m)$ pair-graph spectral ceiling of `ag/09` Track 2 Remark 3.4. Attempting to boost the second moment $\sum_i \langle \tilde{a}, P_{\pi_i}\tilde{b}\rangle^2$ to the fourth moment $\sum_i \langle \tilde{a}, P_{\pi_i}\tilde{b}\rangle^4$ on $\Omega_4 = \mathbb{P}^1(\mathbb{F}_q)^{(4)}$ fails strictly: every Möbius map in $\mathrm{PGL}_2(\mathbb{F}_q)$ preserves the cross-ratio $\frac{(x_1-x_3)(x_2-x_4)}{(x_1-x_4)(x_2-x_3)} \in \mathbb{F}_q\setminus\{0,1\}$, partitioning $\Omega_4$ into $q - 2$ disconnected invariant orbits and forcing $\lambda^{(4)} = 1$ (verified in Suite 3).

### 2.3 Theorem D2.3 (Complete Refutation of All Three Direct-Product / Tensorization Architectures)

Given an optimal base layout $\sigma = (\sigma_1, \dots, \sigma_{m_0}) \in S_{N_0}^{m_0}$ achieving $E(\sigma) \ge \gamma m_0$, can taking direct products on $[N_0]^t$ ($N = N_0^t$) amplify entropy linearly in $t$? **No — all three natural product architectures fail completely:**

**Theorem D2.3 (Refutation of Direct-Product Amplification).**
*Let $\sigma \in S_{N_0}^{m_0}$ be any tuple on $[N_0]$ ($N_0 \ge 2$ even) and let $t \ge 2$, $N = N_0^t$.*
1. *(Coordinate-Disjoint Growing-$m$ Product)* Define $m = t m_0$ permutations $\pi_{r,i}(x_1,\dots,x_t) := (x_1,\dots,\sigma_i(x_r),\dots,x_t)$ ($r \in [t], i \in [m_0]$). Then:
   - *(Distinct balanced $f_{r,i}$ — constant collapse to $4$):* Pick any balanced $g : [N_0] \to \{-1,+1\}$, set $f_{1,i}(x) := g(x_2)$ for all $i \in [m_0]$, and set $f_{r,i}(x) := g(x_1)$ for all $r \ge 2, i \in [m_0]$. Every $f_{r,i}$ is exactly balanced on $[N_0]^t$, $U(x) = V(x)$ identically is determined by $(g(x_1), g(x_2))$, and **$H_1(U) + H_1(V) = 4$** for all $t$ and $m_0$.
   - *(Identical balanced $f_{r,i} = f$ — zero amplification in $t$):* Setting $f(x) := g(x_1)$ gives $H_1(U) = 1$ and $V(x)$ determined by $(g(x_1), g(\sigma_1 x_1), \dots, g(\sigma_{m_0} x_1))$, so **$E_{\mathrm{ident}}(\pi) \le m_0 + 2$** (zero growth with $t$). *(Note: Although Shearer's inequality $\sum_{r=1}^t H_1(f(X) \mid X_{-r}) \ge H_1(f(X)) = 1$ holds universally via $H_1(X\mid f) = \sum_r H_1(X_r\mid X_{<r}, f) \ge \sum_r H_1(X_r\mid X_{-r}, f)$, the coordinate blocks satisfy $H_1(V) \ge \max_r H_1(V^{(r)}\mid X_{-r})$ rather than $\sum_r$, yielding only $(m_0-1)/t$ instead of $t m_0$!)*
2. *(Full Cartesian Tensor Product)* Define $m = m_0^t$ permutations $\pi_{(i_1,\dots,i_t)}(x_1,\dots,x_t) := (\sigma_{i_1}(x_1), \dots, \sigma_{i_t}(x_t))$. Because $q(x) = x_1$ is an equal-fiber common quotient, lifting any optimal balanced tuple $(\bar{f}_1, \dots, \bar{f}_{m_0})$ for $\sigma$ via $f_{(i_1,\dots,i_t)}(x) := \bar{f}_{i_1}(x_1)$ gives **$E(\pi) \le E(\sigma) \le m_0 + 1$** (zero amplification in $t$, even across $m_0^t$ coordinates).
3. *(Same-$m$ Diagonal Product)* For $\pi_i(x) = (\sigma_{i,1}(x_1), \dots, \sigma_{i,t}(x_t))$, projecting onto any factor gives $E(\pi) \le \min_j E(\sigma_{\cdot,j}) \le 1 + \log_2 N_0$, and even for optimal $N_0=4, m_0=3$ factors ($E(\sigma) = E(\tau) = 3$), exact exhaustive evaluation on $N = 16$ certifies $E(\sigma\times\tau) \le 2.802421 < 3$ (`ag/09` Track 3 Counterexample 5.4, re-verified in Suite 4). $\square$

**Root-cause lesson:** Global balance on $[N_0]^t$ does not enforce balance on individual fibers $X_{-r} = x_{-r}$; any adversary concentrating $f$ onto a single coordinate projection $x_1$ collapses the entire product back to one base block.

---

## 3. Track D3: Structural Implications, Explicit Constant-$k$ Layouts Approaching $(k-1)m$, and Exact $m+1$ Linear / Fourier-Sparse / Junta Bounds

### 3.1 Theorem D3.1 (Subset Heredity & Universal Ramanujan-Cheeger Bisection Barrier)

What combinatorial objects does solving Open Problem #1 ($E(\pi) \ge m - o(1)$) rigorously imply?

**Theorem D3.1 (Subset Heredity & Universal Ramanujan-Cheeger Gap).**
1. *(Subset Heredity)* For every $\pi = (\pi_1, \dots, \pi_m) \in S_N^m$ and every nonempty subset $I \subseteq [m]$,
   $$E(\pi_I) \;\ge\; E(\pi_{[m]}) - (m - |I|).$$
2. *(Universal Ramanujan-Cheeger Bisection Gap)* Let $\pi \in S_N^m$ achieve $E(\pi) \ge m - \delta$. Then simultaneously for **every** subset $I \subseteq [m]$ of size $s := |I| \ge 3$, the $2(s-1)$-regular bipartite/Schreier graph $G_I$ (normalized with one $\pi_{i_0} = \mathrm{id}$ for $i_0 \in I$) has minimum signed balanced bisection conductance satisfying
   $$\Phi_{\mathrm{bal}}(\pi_I) \;\ge\; h_2^{-1}\!\left(1 - \frac{1 + \delta}{s - 1}\right).$$
   Moreover, for **every** integer $s \ge 3$ (at $\delta = 0$, and hence for all sufficiently small $\delta = o_s(1)$), the required bisection conductance $\phi_{\mathrm{req}}(s) := h_2^{-1}(1 - \frac{1}{s-1})$ **strictly exceeds** the $2(s-1)$-regular Ramanujan spectral Cheeger bound $\phi_{\mathrm{Ram}}(s) := \frac{1}{2} - \frac{\sqrt{2s-3}}{2(s-1)}$:
   $$\phi_{\mathrm{req}}(s) \;>\; \phi_{\mathrm{Ram}}(s) \qquad (\forall\, s \ge 3), \qquad \text{with } \frac{\frac{1}{2} - \phi_{\mathrm{Ram}}(s)}{\frac{1}{2} - \phi_{\mathrm{req}}(s)} \;\xrightarrow{s \to \infty}\; \frac{1}{\sqrt{\ln 2}} \;\approx\; 1.20112.$$

**Proof.**
(1) Fix $i_0 \in I$ and any balanced tuple $(f_i)_{i \in I}$ attaining $E(\pi_I)$. Extend to $[m]$ by setting $f_j := f_{i_0}$ for all $j \notin I$. Then $U_{[m]}(X)$ is uniquely determined by $U_I(X)$, so $H_1(U_{[m]}) = H_1(U_I)$, while $H_1(V_{[m]}) \le H_1(V_I) + (m - |I|)$ by subadditivity. Hence $E(\pi_{[m]}) \le H_1(U_{[m]}) + H_1(V_{[m]}) \le E(\pi_I) + (m - |I|)$.

(2) By Part 1 and `ag/09` Track 3 Theorem 1.3, $s - \delta \le E(\pi_I) \le 2 + (s - 1) h_2(\Phi_{\mathrm{bal}}(\pi_I))$, giving $\Phi_{\mathrm{bal}}(\pi_I) \ge h_2^{-1}(1 - \frac{1+\delta}{s-1})$. To prove $\phi_{\mathrm{req}}(s) > \phi_{\mathrm{Ram}}(s)$ for every $s \ge 3$, set $\epsilon := \frac{\sqrt{2s-3}}{s-1} \in (0, 1)$, so $\phi_{\mathrm{Ram}}(s) = \frac{1-\epsilon}{2}$. By the exact Taylor expansion $1 - h_2(\frac{1-\epsilon}{2}) = \frac{1}{\ln 2}\sum_{t=1}^\infty \frac{\epsilon^{2t}}{2t(2t-1)} > \frac{\epsilon^2}{2\ln 2}$, it suffices that $\frac{\epsilon^2}{2\ln 2} \ge \frac{1}{s-1}$, equivalently:
$$2s - 3 \;\ge\; (2\ln 2)(s - 1) \;\Longleftrightarrow\; (2 - 2\ln 2)\,s \;\ge\; 3 - 2\ln 2.$$
Since $\frac{3 - 2\ln 2}{2 - 2\ln 2} \approx 2.6294 < 3$, this holds strictly for **every** integer $s \ge 3$! As $s \to \infty$, $\frac{1}{2} - \phi_{\mathrm{req}}(s) \sim \sqrt{\frac{\ln 2}{2(s-1)}}$ whereas $\frac{1}{2} - \phi_{\mathrm{Ram}}(s) \sim \frac{1}{\sqrt{2(s-1)}}$, giving ratio $1/\sqrt{\ln 2}$. $\square$

*(Structural takeaway: Any explicit $O(\log N)$-space solution to $E(\pi) \ge m - o(1)$ MUST simultaneously certify above-Ramanujan-Cheeger bisection conductance on all $\sum_{s=3}^m \binom{m}{s}$ subgraphs $G_I$ — in particular, $> 0.11003$ vs. $0.06699$ on every $4$-regular triple $G_{\{i,j,\ell\}}$. Conversely, proving $E(\pi) \ge c m$ is equivalent via Track 2 Theorem 1.1 to ruling out any balanced bipartite $K$-partition with $K < 2^{cm/2}$ and $e_{G_{D(u,v)}}(L_v, R_u) = 0$, and implies $\varepsilon$-robust exponential support $\max(|S_U|, |S_V|) \ge 2^{\frac{(c/2-\varepsilon)m - h_2(\varepsilon)}{1-\varepsilon}}$ for every $\varepsilon < c/2$.)*

### 3.2 Theorem D3.2 (Explicit $O(\log N)$-Space Constant-$k$ Layout Amplification Approaching $(k-1)m$ & Sharpening of Astra's $6/11$ Constant)

While $k = 2$ currently stops at $(\frac{1}{2}-o(1))\log_2 m$ explicitly, for **every fixed constant $k \ge 3$** we close the gap to the nonuniform optimal $(k-1)m$ rate up to a $O(1/\sqrt{k})$ relative loss (using **constant $k$** layouts rather than `many.md`'s $2^{8m}$ layouts, and working all the way up to $m \le (1-\varepsilon)\log_2\log_2 N$!).

**Theorem D3.2 (Explicit $O(\log N)$-Space Constant-$k$ Layout Theorem).**
*Fix any constant $k \ge 3$, odd $r \ge 3$ ($N = 2^r$), and any $m = m(r) \ge 1$ with $2^m \log r = o\!\bigl(\frac{r}{k m \log r}\bigr)$ (holding for all $m \le (1 - \varepsilon)\log_2 r = (1 - \varepsilon)\log_2\log_2 N$). Let $s \ge 2$, $r_0 \ge 1$ be integers with either $k = 1 + s r_0$ (shared base layout $U$) or $k = s r_0$ (unshared). Let $b = b(r)$ be the largest odd integer $\le r - 2$ with $k m b 2^b \le r$ ($M := 2^b$, $r - b = 2t$ even, $M_0 := 2^t$). Set $j := \lceil\log_2 s\rceil$, $d_* := \lfloor(b-j+1)/2\rfloor$, and $q := \lfloor d_*/3\rfloor$ (for $s = 2$, use $\Psi_1 = \mathrm{id}$ and $\Psi_2 = \Psi$ with $q_{\mathrm{walk}} = \lfloor b/3\rfloor$). Define:*
- *the $s$ Toeplitz pairwise-independent $q$-step MGG fiber bijections $\Psi_a(y, z) := (y,\, W_{s_a(y)}(z))$ on $\{0,1\}^b \times \mathbb{Z}_{M_0}^2$ ($1 \le a \le s$), with $Z_a(x) := (\Psi_a(x))_Z$ and pairwise spectral norm $\rho \le (5\sqrt{2}/8)^{2q} = r^{-0.05935\dots + o(1)}$ (or $(5\sqrt{2}/8)^{\lfloor b/3\rfloor}$ for $s=2$);*
- *the lexicographically first small-block oracle tuple $(\sigma^{(1)}, \dots, \sigma^{(r_0)}) \in (S_M^m)^{r_0}$ passing the exact-integer $(r_0+1)$-layout (resp. $r_0$-layout) marginal-entropy inequality on $\{0,1\}^b$ in $O((r_0 m M + r_0 2^m)b) \le O(r)$ bits of workspace.*

*Conjugating $(\sigma^{(1)}, \dots, \sigma^{(r_0)})$ by each $\Psi_a$ produces $k$ explicit $O(r)$-space layouts $U^{(1)}, \dots, U^{(k)}$ (with $U^{(1)} = U$ when $k = 1 + s r_0$) satisfying, for **every** balanced $(f_1, \dots, f_m)$:*
1. *(Shared Base Layout, $k = 1 + s r_0$)*
   $$\sum_{j=1}^k H_1\bigl(U^{(j)}\bigr) \;\ge\; \frac{s - 1}{s}(k - s)\,(1 - \rho)\, m \;-\; s\,\delta_{r_0 + 1}(M, m) \;=\; \left(k - s - \frac{k}{s} + 1\right) m - o(1).$$
2. *(Unshared Layouts, $k = s r_0$)*
   $$\sum_{j=1}^k H_1\bigl(U^{(j)}\bigr) \;\ge\; (s - 1)(r_0 - 1)(1 - \rho)\, m \;-\; s\,\delta_{r_0}(M, m) \;=\; (k - s - r_0 + 1)\, m - o(1).$$
3. *(Constant-$k$ Asymptotic Near-Optimality)* Choosing $s = \lfloor\sqrt{k}\rfloor$ achieves
   $$\sum_{j=1}^k H_1\bigl(U^{(j)}\bigr) \;\ge\; \bigl(k - 2\sqrt{k} + O(1)\bigr)\, m - o(1) \;=\; \left(1 - \frac{2}{\sqrt{k}} + O(1/k)\right)(k - 1)\,m - o(1).$$
4. *(Strict Sharpening for $s = 2$, $k = 1 + 2 r_0$)* Letting $t_* := \frac{13 - \sqrt{117}}{4} \approx \mathbf{0.5458365}$ (the unique root in $[1/2, 1]$ of $2t - \frac{4}{9}(1-t)^2 = 1$),
   $$\sum_{j=1}^{1 + 2 r_0} H_1\bigl(U^{(j)}\bigr) \;\ge\; \min\bigl((2 r_0 - 1)\, t_*,\; r_0\bigr)\, m \;-\; O(m \rho + \delta_{r_0+1}).$$
   In particular:
   - For $k = 3$ ($r_0 = 1$): $H_1(U) + H_1(V) + H_1(W) \ge t_*\, m - o(1) \approx \mathbf{0.5458365\, m}$ (**strictly sharpening** Track 2's $0.5000\, m$ and Astra `audit.md`'s $\frac{6}{11} m \approx 0.5454545\, m$ on the exact same $3$ layouts!).
   - For $k = 5$ ($r_0 = 2$): $\sum_{j=1}^5 H_1(U^{(j)}) \ge 3 t_*\, m - o(1) \approx \mathbf{1.637510\, m}$!
   - For $k = 7$ ($r_0 = 3$): $\sum_{j=1}^7 H_1(U^{(j)}) \ge 5 t_*\, m - o(1) \approx \mathbf{2.729183\, m}$!

**Proof.**
*(Pairwise-Expanding Partitions)* Write $y = (u, v, y_{\mathrm{rem}})$ with $|u| = d_*$, $|v| = d_* + j - 1$, and $s_a(y)[\ell] = u[\ell] \oplus \bigoplus_{t=0}^{j-1} a[t] v[\ell + t]$ ($0 \le \ell < d_*$). For any $a \neq a' \in \{0,1\}^j$, let $t^*$ be the largest index with $a[t^*] \neq a'[t^*]$; fixing $u$ and $v[0..t^*-1]$, the map $(v[t^*], \dots, v[d_*+t^*-1]) \mapsto s_a \oplus s_{a'}$ is lower-triangular with $1$'s on the diagonal, hence a bijection, so $s_a(Y) \oplus s_{a'}(Y)$ is uniform independent of $u$, while conditioned on $v$, $s_a(Y)$ is uniform. Thus $(s_a(Y), s_{a'}(Y))$ is exact uniform on $\{0,1\}^{d_*} \times \{0,1\}^{d_*}$. Since $Y$ remains uniform given $Z_a = z$, the transition $Z_a \to Z_{a'}$ applies an independent reversed $q$-step MGG walk followed by a forward $q$-step MGG walk, giving Markov operator $A_{\mathrm{GG8}}^{2q}$ with centered norm $\rho \le (5\sqrt{2}/8)^{2q}$ (Gabber–Galil 1981; Jimbo–Maruoka 1987). For any balanced $f$, letting $g_a := \mathbb{E}[f \mid Z_a] \in L^2_0(\Omega)$, expanding $\|\sum_{a=1}^s g_a\|_2^2 = \sum_a \|g_a\|_2^2 + \sum_{a \neq a'}\langle g_a, g_{a'}\rangle \le (1 + (s-1)\rho)\sum_a \|g_a\|_2^2$ and combining with $\sum_a \|g_a\|_2^2 = \langle f, \sum_a g_a\rangle \le \|f\|_2 \|\sum_a g_a\|_2$ gives $\sum_{a=1}^s \|g_a\|_2^2 \le 1 + (s-1)\rho$. By `ag/09` Track 2 Lemma 2.3 ($h_2(\frac{1+t}{2}) \ge 1 - t^2$),
$$\sum_{a=1}^s H_1(f \mid Z_a) \;\ge\; \sum_{a=1}^s \bigl(1 - \|g_a\|_2^2\bigr) \;\ge\; s - \bigl(1 + (s - 1)\rho\bigr) \;=\; (s - 1)(1 - \rho).$$

*(Part 1 — Exact Column-by-Column Minimization)* By `ag/09` Track 1 §2.4, $> 1/2$ of all tuples $(\sigma^{(1)},\dots,\sigma^{(r_0)}) \in (S_M^m)^{r_0}$ satisfy $H_1(U_g) + \sum_{\ell=1}^{r_0} H_1(V_g^{(\ell)}) \ge r_0 \sum_i h_2(p_i) - \delta_{r_0+1}(M, m)$ simultaneously for all (unbalanced!) $g \in \{-1,+1\}^{M\times m}$ with $\delta_{r_0+1}(M, m) = \frac{((r_0+1)2^m + r_0 m)\log_2(M+1)+1}{M}$, testable via an exact positive-integer product inequality in $O((r_0 m M + r_0 2^m)b) \le O(r)$ bits of space. Averaging over fibers of $Z_a$ gives
$$\sum_{\ell=1}^{r_0} H_1\bigl(V^{(a,\ell)}\bigr) \;\ge\; \sum_{\ell=1}^{r_0} H_1\bigl(V^{(a,\ell)} \mid Z_a\bigr) \;\ge\; r_0 \sum_{i=1}^m H_1(f_i \mid Z_a) - H_1(U \mid Z_a) - \delta_{r_0+1}(M, m).$$
Put $c_i := H_1(f_i \mid f_{<i})$ and $h_{i,a} := H_1(f_i \mid Z_a)$. By the chain rule, $H_1(U) = \sum_{i=1}^m c_i$, and $H_1(U \mid Z_a) = \sum_{i=1}^m H_1(f_i \mid f_{<i}, Z_a) \le \sum_{i=1}^m \min(c_i, h_{i,a})$. Summing over $a = 1, \dots, s$ and adding $H_1(U)$ yields
$$\sum_{j=1}^k H_1\bigl(U^{(j)}\bigr) \;\ge\; \sum_{i=1}^m \Phi\bigl(c_i;\; h_{i,1}, \dots, h_{i,s}\bigr) - s\,\delta_{r_0+1}(M, m), \qquad \Phi(c; h_1, \dots, h_s) := c + \sum_{a=1}^s \bigl(r_0 h_a - \min(c, h_a)\bigr).$$
Sorting $0 \le h_1 \le h_2 \le \dots \le h_s \le 1$, the piecewise-linear function $c \mapsto \Phi(c)$ has slope $1 - (s - \ell) \le 0$ on $(h_\ell, h_{\ell+1})$ for $0 \le \ell \le s - 2$, slope $0$ on $(h_{s-1}, h_s)$, and slope $+1$ on $(h_s, 1)$. Thus its exact global minimum over $c \in [0, 1]$ is attained at $c = h_{s-1}$ with value
$$\min_{c \in [0,1]} \Phi(c; h_1, \dots, h_s) \;=\; (r_0 - 1)\sum_{a=1}^{s-1} h_a + r_0 h_s \;=\; (r_0 - 1)\sum_{a=1}^s h_a + h_s.$$
Since $h_s \ge \frac{1}{s}\sum_{a=1}^s h_a$, this is at least $\bigl(r_0 - 1 + \frac{1}{s}\bigr)\sum_{a=1}^s h_a \ge \bigl(r_0 - 1 + \frac{1}{s}\bigr)(s - 1)(1 - \rho) = \frac{s-1}{s}(k - s)(1 - \rho)$. Summing over $i = 1, \dots, m$ proves Part 1. Parts 2–3 follow identically by omitting $U$ (yielding $(r_0-1)\sum_a h_a \ge (r_0-1)(s-1)(1-\rho)$) and setting $s = \lfloor\sqrt{k}\rfloor$.

*(Part 4 — Self-Contained Variance Sharpening & Concavity)* Fix $s = 2$ and any balanced column $f$, with $p := \mathbb{E}[f\mid Z_1]$, $q := \mathbb{E}[f\mid Z_2]$, $a := \mathbb{E}[p^2]$, $b_* := \mathbb{E}[q^2]$, $h := H_1(f\mid Z_1)$, $j := H_1(f\mid Z_2)$ (WLOG $h \le j$). Following Astra's `audit.md`, for any bounded $u(Z_1), v(Z_2) \in [-1,1]$, $|\mathrm{Cov}(u, v)| \le \rho$, so $|\mathbb{E}[pq]|, |\mathbb{E}[p^3 q]|, |\mathbb{E}[pq^3]| \le \rho$ and $\mathbb{E}[p^2q^2] \ge a b_* - \rho$. Using $|f + p + q| \le 3$ and $f^2 = 1$,
$$9(1 - a - b_* + 2\rho) \;\ge\; 9\,\mathbb{E}[(f - p - q)^2] \;\ge\; \mathbb{E}[((p+q)^2 - 1)^2] \;=\; \mathbb{E}[(p^2+q^2-1)^2 + 4p^2q^2 + 4pq(p^2+q^2-1)] \;\ge\; 4ab_* - 16\rho.$$
Rearranging gives $(1-a) + (1-b_*) - \frac{4}{9}ab_* \ge 1 - \frac{34}{9}\rho$. Since $\psi(x, y) := x + y - \frac{4}{9}(1-x)(1-y)$ is strictly increasing in both coordinates on $[0, 1]^2$ and $h \ge 1 - a, j \ge 1 - b_*$ (Lemma 2.3), we obtain $h + j - \frac{4}{9}(1-h)(1-j) \ge 1 - \frac{34}{9}\rho$. Now minimize $(r_0 - 1)h + r_0 j$ over $0 \le h \le j \le 1$ subject to $\psi(h, j) \ge 1$ (handling the $-\frac{34}{9}\rho$ shift by Lipschitz continuity, losing $O(\rho)$). At equality $\psi(h, j) = 1$, $h = \frac{13(1-j)}{13 - 4j}$ for $j \in [t_*, 1]$ where $t_* = \frac{13-\sqrt{117}}{4}$ solves $2t_* - \frac{4}{9}(1-t_*)^2 = 1$. The objective $g(j) := (r_0 - 1)\frac{13(1-j)}{13-4j} + r_0 j$ has second derivative $g''(j) = -\frac{936(r_0 - 1)}{(13 - 4j)^3} \le 0$ on $[t_*, 1]$, so **$g$ is concave**! Therefore its global minimum on $[t_*, 1]$ is attained at an endpoint: $\min(g(t_*), g(1)) = \min\bigl((2r_0 - 1)t_*,\, r_0\bigr)$. $\square$

| $k$ | Explicit $O(\log N)$-Space Rate (coeff. of $m$) | % of Nonuniform $(k-1)m$ | Realization |
|---:|---:|---:|---|
| $3$ | **$0.5458\, m$** ($t_* = \frac{13-\sqrt{117}}{4}$, beating $0.5$ & $\frac{6}{11}$) | $27.29\%$ | shared-sharp $s=2, r_0=1$ |
| $4$ | **$1.0000\, m$** | $33.33\%$ | unshared $s=2, r_0=2$ |
| $5$ | **$1.6375\, m$** ($3 t_*$) | $40.94\%$ | shared-sharp $s=2, r_0=2$ |
| $7$ | **$2.7292\, m$** ($5 t_*$) | $45.49\%$ | shared-sharp $s=2, r_0=3$ |
| $9$ | **$4.0000\, m$** | $50.00\%$ | unshared $s=3, r_0=3$ |
| $10$ | **$4.6667\, m$** | $51.85\%$ | shared $s=3, r_0=3$ |
| $16$ | **$9.0000\, m$** | $60.00\%$ | unshared $s=4, r_0=4$ |
| $25$ | **$16.0000\, m$** | $66.67\%$ | unshared $s=5, r_0=5$ |
| $100$ | **$81.0000\, m$** | $81.82\%$ | unshared $s=10, r_0=10$ |

### 3.3 Theorem D3.3 (Exact $m+1$ Optimal Linear-Adversary & $\Omega(\eta^2 m)$ Fourier-Sparse / Junta Lower Bound in $O(\log N)$ Space)

Recall `ag/09` Track 3 Theorem 4.4 proved only *probabilistically* that random $\mathrm{GL}_r(\mathbb{F}_2)$ matrices force $H_1(U)+H_1(V) \ge m$ against linear adversaries (dropping to $m$ with prob $\approx 0.975$ at $m=3$, and requiring $r^2$ bits to store). Using **Edmonds's Matroid Intersection Theorem** and binary-power multipliers in $\mathbb{F}_{2^r}$, we construct an explicit $O(r)$-space, $O(r)$-time family achieving the **exact universal maximum $m + 1$** against all linear/affine adversaries AND linear $\Omega(\eta^2 m)$ amplification against all Fourier-correlated / $s$-Fourier-sparse / $d$-junta adversaries!

**Theorem D3.3 (Matroid-Intersection Optimal Linear & Fourier-Sparse Theorem).**
*For any $r \ge 2$ ($N = 2^r$) and any irreducible polynomial $P(t) \in \mathbb{F}_2[t]$ of degree $r$ — in particular, the explicit zero-search family $r = 2 \cdot 3^k$ ($k \ge 0$) with $P_k(t) := t^{2\cdot 3^k} + t^{3^k} + 1$, which is provably irreducible over $\mathbb{F}_2$ for every $k \ge 0$ — identify $\{0,1\}^r \cong \mathbb{F}_{2^r} = \mathbb{F}_2[t]/(P(t))$. For any $1 \le m \le \lfloor\log_2 r\rfloor + 1$ (covering the entire `strip.md` schedule $m \sim \frac{2\log_2 r}{\log_2\log_2 r}$), define the explicit $O(r)$-space (and $O(r)$-time) linear bijections:*
$$\pi_1(x) \;:=\; x, \qquad \pi_i(x) \;:=\; g_i \cdot x, \qquad g_1 := 1,\quad g_i := t^{2^{i - 2}} \quad (2 \le i \le m).$$
*Then:*
1. *(Exact Optimal Linear / Affine Bound)* For **every** tuple of balanced affine functions $f_i(x) = (-1)^{\mathrm{Tr}(\alpha_i x) + c_i}$ ($\alpha_i \in \mathbb{F}_{2^r} \setminus \{0\}$, $c_i \in \{0, 1\}$),
   $$H_1(U) + H_1(V) \;=\; \dim_{\mathbb{F}_2}\mathrm{span}\{\alpha_1, \dots, \alpha_m\} + \dim_{\mathbb{F}_2}\mathrm{span}\{g_1\alpha_1, \dots, g_m\alpha_m\} \;\ge\; \mathbf{m + 1},$$
   *attaining the exact universal maximum $m + 1$ (tight at $f_1 = \dots = f_m = \chi_1$).*
2. *(Linear Amplification for All Fourier-Correlated / $s$-Fourier-Sparse / $d$-Junta Adversaries)* For **every** tuple of balanced functions $f_1, \dots, f_m : \mathbb{F}_2^r \to \{-1,+1\}$ satisfying $\max_{\alpha \neq 0} |\widehat{f_i}(\alpha)| \ge \eta > 0$ for all $i \in [m]$,
   $$H_1(U) + H_1(V) \;\ge\; \left(1 - h_2\!\left(\frac{1 - \eta}{2}\right)\right)(m + 1) \;\ge\; \frac{\eta^2}{2\ln 2}\,(m + 1).$$
   In particular:
   - All balanced **$s$-Fourier-sparse** functions ($|\mathrm{supp}(\widehat{f_i})| \le s \implies \eta \ge s^{-1/2}$ by Parseval): $H_1(U) + H_1(V) \ge \frac{m + 1}{(2\ln 2)\,s}$.
   - All balanced **$d$-juntas** (even over arbitrary linear functionals, so $s \le 2^d - 1$): $H_1(U) + H_1(V) \ge \frac{m + 1}{(2\ln 2)(2^d - 1)}$.

**Proof.**
*(Irreducibility of $P_k(t)$)* $P_k(t) = \frac{t^{3^{k+1}} - 1}{t^{3^k} - 1} = \Phi_{3^{k+1}}(t)$ is the $3^{k+1}$-th cyclotomic polynomial of degree $\varphi(3^{k+1}) = 2\cdot 3^k$. Since $2^2 = 4 \equiv 1 \pmod 3$ and $2^2 = 4 \not\equiv 1 \pmod 9$, lifting-the-exponent gives $\mathrm{ord}_{3^{k+1}}(2) = 2\cdot 3^k = \varphi(3^{k+1})$ for every $k \ge 0$; hence $2$ is a primitive root modulo $3^{k+1}$, so $\Phi_{3^{k+1}}(t)$ is irreducible over $\mathbb{F}_2$.

*(Part 1 — Matroid-Intersection Proof)* Because $\mathrm{Tr}(x y)$ is a nondegenerate symmetric $\mathbb{F}_2$-bilinear form on $\mathbb{F}_{2^r}$, $\mathrm{Tr}(\alpha_i \pi_i(x)) = \mathrm{Tr}((g_i\alpha_i) x)$, so $H_1(U) = d_1 := \dim\mathrm{span}\{\alpha_i\}$ and $H_1(V) = d_2 := \dim\mathrm{span}\{g_i\alpha_i\}$. Write $e_1 = 0$ and $e_i = 2^{i-2}$ ($2 \le i \le m$), so $g_i = t^{e_i}$. Notice the **fixed-size distinct-sum property**: if $J_1, J_2 \subseteq [m]$ satisfy $|J_1| = |J_2|$ and $\sum_{j \in J_1} e_j = \sum_{j \in J_2} e_j$, then $\sum_{j \in J_1\setminus\{1\}} 2^{j-2} = \sum_{j \in J_2\setminus\{1\}} 2^{j-2}$, forcing $J_1\setminus\{1\} = J_2\setminus\{1\}$ by uniqueness of binary representation, and hence $J_1 = J_2$ because $|J_1| = |J_2|$; moreover every subset sum is at most $2^{m-1} - 1 < r$.

Suppose for contradiction that some nonempty subset $S \subseteq [m]$ admits nonzero $(\alpha_i)_{i \in S}$ with $d_1(S) + d_2(S) \le |S|$. Choose a counterexample of **minimal cardinality** $s := |S| \ge 1$ (relabeling $S = [s]$). Clearly $s \ge 2$ since $s = 1$ gives $d_1 + d_2 = 2 > 1$. Let $C_1 \in \mathbb{F}_2^{d_1 \times s}$ and $C_2 \in \mathbb{F}_2^{d_2 \times s}$ be the coordinate matrices of $(\alpha_i)_{i=1}^s$ and $(g_i\alpha_i)_{i=1}^s$ in bases of $W_1 = \mathrm{span}\{\alpha_i\}$ and $W_2 = \mathrm{span}\{g_i\alpha_i\}$, with full-row-rank parity-check matrices $M_1 \in \mathbb{F}_2^{(s - d_1)\times s}$ and $M_2 \in \mathbb{F}_2^{(s - d_2)\times s}$ ($M_1 \alpha = 0$ and $M_2 \mathrm{diag}(g)\alpha = 0$).

Consider the two linear matroids $\mathcal{M}_1 := \mathcal{M}(C_1)$ (rank $d_1$) and the dual matroid $\mathcal{M}_2^* := \mathcal{M}(M_2)$ (rank $s - d_2 \ge d_1$) on ground set $[s]$. By the dual-matroid rank identity $r_{\mathcal{M}_2^*}(\bar{T}) = s - |T| - d_2 + r_{\mathcal{M}_2}(T)$, for every $T \subseteq [s]$:
$$r_{\mathcal{M}_1}(T) + r_{\mathcal{M}_2^*}(\bar{T}) - d_1 \;=\; \bigl(r_{\mathcal{M}_1}(T) + r_{\mathcal{M}_2}(T) - |T|\bigr) + (s - d_1 - d_2).$$
- At $T = \emptyset$: $0 + (s - d_1 - d_2) \ge 0$ (since $d_1 + d_2 \le s$).
- At $T = [s]$: $(d_1 + d_2 - s) + (s - d_1 - d_2) = 0$.
- At every proper nonempty $T \subsetneq [s]$: minimality of $s$ guarantees $r_{\mathcal{M}_1}(T) + r_{\mathcal{M}_2}(T) \ge |T| + 1$, so the expression is $\ge 1 + (s - d_1 - d_2) > 0$.

Hence $r_{\mathcal{M}_1}(T) + r_{\mathcal{M}_2^*}(\bar{T}) \ge d_1$ for all $T \subseteq [s]$. By **Edmonds's Matroid Intersection Theorem** (Edmonds 1970), there exists a subset $J^* \subseteq [s]$ of size $d_1$ that is simultaneously a basis of $C_1$ (equivalently $\det(M_1[:, \bar{J}^*]) = 1$ in $\mathbb{F}_2$) and independent in $M_2$ (so $M_2[:, J^*]$ has full column rank $d_1$). Select $d_1$ rows of $M_2$ forming $\tilde{M}_2 \in \mathbb{F}_2^{d_1 \times s}$ with $\det(\tilde{M}_2[:, J^*]) = 1$, and form the $s \times s$ matrix
$$N(g) \;:=\; \begin{pmatrix} M_1 \\ \tilde{M}_2\,\mathrm{diag}(g_1, \dots, g_s) \end{pmatrix}.$$
Expanding $\det N(g)$ in characteristic $2$ by Laplace expansion along the bottom $d_1$ rows gives
$$\det N(g) \;=\; \sum_{\substack{J \subseteq [s] \\ |J| = d_1}} \det\!\bigl(M_1[:, \bar{J}]\bigr)\,\det\!\bigl(\tilde{M}_2[:, J]\bigr)\, t^{\sum_{j \in J} e_j} \;\in\; \mathbb{F}_2[t]/(P(t)).$$
By the fixed-size distinct-sum property, the monomials $t^{\sum_{j \in J} e_j}$ ($|J| = d_1$) are pairwise distinct basis elements of $\{1, t, \dots, t^{r-1}\}$, and the term $J = J^*$ has coefficient $1 \cdot 1 = 1$. Therefore $\det N(g) \neq 0$ in $\mathbb{F}_{2^r}$ — contradicting $N(g)\alpha = 0$ with $\alpha \neq 0$!

*(Part 2 — Basis-Restriction Mutual Information Bound)* For each $i \in [m]$, pick $\alpha_i \neq 0$ and a sign $s_i \in \{-1,+1\}$ so that $L_i := s_i \chi_{\alpha_i}(X)$ satisfies $\mathbb{E}[f_i(X) L_i] = |\widehat{f_i}(\alpha_i)| \ge \eta$. Let $J_1 \subseteq [m]$ ($|J_1| = d_1$) be an $\mathbb{F}_2$-basis of $\mathrm{span}\{\alpha_1, \dots, \alpha_m\}$, and $J_2 \subseteq [m]$ ($|J_2| = d_2$) be a basis of $\mathrm{span}\{g_1\alpha_1, \dots, g_m\alpha_m\}$. Because $\{L_i : i \in J_1\}$ are $d_1$ mutually independent fair bits ($H_1(L_{J_1}) = d_1$), and each balanced pair $(L_i, U_i)$ satisfies $H_1(L_i \mid U_i) = h_2(\frac{1 - |\widehat{f_i}(\alpha_i)|}{2}) \le h_2(\frac{1-\eta}{2})$ (from §1.1),
$$H_1(U) \;\ge\; H_1(U_{J_1}) \;\ge\; I(U_{J_1}; L_{J_1}) \;=\; H_1(L_{J_1}) - H_1(L_{J_1} \mid U_{J_1}) \;\ge\; d_1 - \sum_{i \in J_1} H_1(L_i \mid U_i) \;\ge\; d_1\!\left(1 - h_2\!\left(\frac{1 - \eta}{2}\right)\right).$$
Symmetrically, $H_1(V) \ge d_2\bigl(1 - h_2(\frac{1-\eta}{2})\bigr)$. Adding and applying Part 1 ($d_1 + d_2 \ge m + 1$) plus $1 - h_2(\frac{1-\eta}{2}) \ge \frac{\eta^2}{2\ln 2}$ (`ag/09` Track 1 Thm 1.2(3)) completes the proof. $\square$

**Honest Nonlinear Boundary Check (Suite 7):** Against unrestricted *flat-spectrum* nonlinear adversaries, $\pi_i(x) = t^{2^{i-2}}x$ collapses via Track 3 Theorem 3.3: on $\mathbb{F}_{2^8} = \mathbb{F}_2[t]/(t^8+t^4+t^3+t+1)$ ($m = 4$), coloring two whole cosets of $\langle t\rangle$ $+1$, two $-1$, $\{0\}$ as $+1$, and a $25$-element arc of the fifth coset $+1$ produces an exact balanced $f_{\mathrm{nl}}$ with $H_1(U) + H_1(V) = \mathbf{2.2475} < 2.4$ and $\max_{\alpha \neq 0}|\widehat{f_{\mathrm{nl}}}(\alpha)| = \mathbf{0.1250}$ (still consistent with Theorem D3.3(2)'s bound $5(1 - h_2(\frac{1-0.125}{2})) = 0.0566 \le 2.2475$). Thus the remaining obstacle to full unrestricted $2$-layout linear amplification $E(\pi) \ge c m$ lies **exclusively in Fourier-flat ($\|\widehat{f_i}\|_\infty = o(1)$) nonlinear adversaries**.

---

## 4. Verification Summary (`verify_explicit_shannon_layouts.py`)

Running `python3 -B ../verification/python/verify_explicit_shannon_layouts.py` exits cleanly with **code 0** in **2.23 seconds**, verifying all 7 suites:
- **Suite 1:** Exact balanced identity $H_1(g\mid h) = h_2(d(g,h))$, Exact Squaring Lemma across $\mathbb{P}^1(\mathbb{F}_p)$ ($p = 7..47$), Pair-Graph Signed-Norm Lemma and asymptotic bound $2.359660$ on LPS $p = 5$ ($q = 11, 19, 29$), and the full finite-$N$ exact/SA table ($N = 8, 12, 14, 16, 20, 24$; $m = 3, 4$).
- **Suite 2:** Exact $3\times 3$ old spectrum of $H_0$ ($\max|\lambda_{\mathrm{old}}| = \frac{1+\sqrt{33}}{8} = 0.84307 < 0.86603$) and finite $L$-lifts at $L = 200, 500$ ($N = 1200, 3000$) certifying $\lambda_{\mathrm{sgn}} \approx 0.866$ alongside exact $E = 2.918296 < 3$.
- **Suite 3:** Exact $2$-transitivity of $\mathrm{PSL}_2(\mathbb{F}_q)$ on $\Omega_2$, LPS Ramanujan pair-graph norms $\lambda_2^{(2)} \le \frac{2\sqrt{p}}{p+1}$ across $9$ pairs $(p, q)$ (both $q \equiv 1, 3 \pmod 4$, Mersenne $N = 32 = 2^5$, and $p > q$ up to $p = 53, q = 13$), exact diagonal/off-diagonal identity to $10^{-12}$, algebraic inequality $x^2 \le Ax + B\sqrt{x} \implies x \le A + B/\sqrt{A}$, sharp entropy lemma, and the $q - 2 = 9$ invariant cross-ratio orbits on $\Omega_4$ ($q = 11$).
- **Suite 4:** Exact base certification $E(\sigma) = 3$ on $N_0=4, m_0=3$; exact coordinate-disjoint collapse $E = 4$ (distinct) and $3$ (identical) on $N=64, m=9$ + Shearer check; exact Cartesian tensor collapse $E = 3$ on $N=16, m=9$; and exact same-$m$ product drop $2.802421 < 3$ on $N = 16$.
- **Suite 5:** Subset Heredity identity and Universal Ramanujan-Cheeger gap $\phi_{\mathrm{req}}(s) > \phi_{\mathrm{Ram}}(s)$ verified for every $s \in [3, 1000]$.
- **Suite 6:** Exhaustive Toeplitz pairwise independence ($b=7, s=4$), exact transition identity $A_{Z_0\to Z_1} = A_{\mathrm{GG8}}^2$ on $\mathbb{Z}_4^2$ (max diff $0.00$), exact column-by-column minimization, concavity & sharpening $t_* = 0.5458365 > 6/11$, and constant-$k$ rate table ($k = 3..100$).
- **Suite 7:** Certified irreducibility of $P_k(t) = t^{2\cdot 3^k}+t^{3^k}+1$ ($k=0..3$), exhaustive $\min(d_1+d_2) = 4$ at $(r, m) = (4, 3)$ and $(8, 3)$, adversarial $\ge m+1$ at $(8, 4)$ and $(18, 5)$, balanced $3$-junta bound ($6.4412 \ge 0.9436$) on $\mathbb{F}_{2^8}$, and honest nonlinear flat-spectrum control ($H_1(U)+H_1(V) = 2.2475$, $\max|\widehat{f}| = 0.125$).

---

## References
- **Bordenave, C., & Collins, B. (2019).** *Eigenvalues of random lifts and polynomials of random permutation matrices.* Annals of Mathematics, 190(3), 937–995.
- **Brooks, R. (1986).** *The spectral geometry of a tower of coverings.* Journal of Differential Geometry, 23(1), 97–107.
- **Davidoff, G., Sarnak, P., & Valette, A. (2003).** *Elementary Number Theory, Group Theory, and Ramanujan Graphs.* Cambridge University Press.
- **Edmonds, J. (1970).** *Submodular functions, matroids, and certain polyhedra.* In Combinatorial Structures and Their Applications, 69–87.
- **Gabber, O., & Galil, Z. (1981).** *Explicit constructions of linear-sized superconcentrators.* JCSS, 22(3), 407–420.
- **Jimbo, S., & Maruoka, A. (1987).** *Expanders obtained from affine transformations.* Combinatorica, 7(4), 343–355.
- **Lubotzky, A. (1994).** *Discrete Groups, Expanding Graphs and Invariant Measures.* Birkhäuser.
- **Lubotzky, A., Phillips, R., & Sarnak, P. (1988).** *Ramanujan graphs.* Combinatorica, 8(3), 261–277.
- **Selberg, A. (1965).** *On the estimation of Fourier coefficients of modular forms.* Proc. Sympos. Pure Math., VIII, 1–15.
