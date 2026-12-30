# Paper 3 · A Discontinuous Rényi Entropy Phase Transition Across Rearranged Perspectives

**Author:** Alexis Richardson, ConfigHub Inc. (`github.com/monadic/complexity`), with AI research assistance from Gemini Neon, ChatGPT Astra, and Claude Fable (December 2026)  
**Target arXiv Categories:** `cs.IT`, `math.CO`, `cs.CC`  
**arXiv LaTeX Source:** [`paper3-renyi-entropy-phase-transition.tex`](paper3-renyi-entropy-phase-transition.tex) · **PDF:** [`paper3-renyi-entropy-phase-transition.pdf`](https://monadic.github.io/complexity/pdfs/paper3-renyi-entropy-phase-transition.pdf)

---

## 1. The New Idea in Plain English

Draw one uniform random index $X\in\{1,\dots,N\}$ and evaluate $m$ balanced sign functions $f_1,\dots,f_m$ taking values in $\{-1,+1\}$. Now view those same functions through $k$ different coordinate-wise permutations ("layouts") $\pi^{(1)},\dots,\pi^{(k)}$.

Because all $k$ output words $U^{(1)}(X),\dots,U^{(k)}(X)\in\{-1,+1\}^m$ stem from the *same* input $X$, rearranging coordinates adds zero new joint randomness. Yet how large can good layouts force the **sum of marginal Rényi entropies** $\sum_{j=1}^k H_\alpha(U^{(j)})$ to be simultaneously against *every* choice of balanced signs $f_1,\dots,f_m$?

Paper 3 establishes an exact **discontinuous phase transition at Shannon entropy $\alpha_c = 1$**:
- For every Rényi order $0\le\alpha\le 1$, well-chosen layouts push the normalized maximin entropy sum $M_k(\alpha;N,m)/L$ all the way to $k-1$. That delivers nearly $m$ full bits per extra layout.
- The instant $\alpha$ crosses strictly above 1, the normalized limit $M_k(\alpha;N,m)/L$ drops discontinuously from $k-1$ to 0. Even the unnormalized sum freezes at the constant $\frac{\alpha}{\alpha-1}C_\infty^{(k)}$, independent of $m$.
- Zooming into the critical window $\alpha = 1 + \lambda/m$ resolves the jump completely through an exact three-class variational formula $V_{k,c}(\lambda)$.

---

## 2. Headline Results (Compared to Prior Work)

For fixed $k\ge 2$, even $N\ge 4$, $L=\min(m,\log_2 N)$, $\alpha_k=1-2^{-1/k}$, and $C_\infty^{(k)}=k\log_2(1/\alpha_k)$, Paper 3 completely determines the maximin Rényi entropy sum $M_k(\alpha;N,m)=\max_\pi\min_f\sum_{j=1}^k H_\alpha(U^{(j)})$ across all $\alpha\in[0,\infty]$:

| Regime | Exact Asymptotic / Finite Law | Key Quantitative Benchmarks |
|---|---|---|
| **Subcritical & Critical ($0\le\alpha\le 1$, Thm. 3.1)** | Uniformly $M_k(\alpha;N,m) = (k-1)L + O_k(1)$. If $2^m=o(N)$, then $(k-1)m-o(1)\le M_k\le (k-1)m+1$; if also $m\ge 2$ and $\alpha\in(0,1]$ is fixed, $M_k=(k-1)m+o(1)$. | Sharp finite upper bound $M_k\le (k-1)m+H_\alpha(\mathrm{Bern}(2/N))$. |
| **Supercritical ($1<\alpha\le\infty$, Thm. 3.1)** | Whenever $m,N\to\infty$ with $\log m=o(N)$ and $(\alpha-1)L\to\infty$, $(1-1/\alpha)M_k(\alpha;N,m)\to C_\infty^{(k)}$ (with $1/\infty=0$). | Pointwise limit of $M_k/L$ jumps discontinuously at $\alpha_c=1$ from $k-1$ to $0$. |
| **Critical Window ($\alpha=1+\lambda/m$, Thm. 4.1 & App. A)** | With $L/m\to c\in[0,1]$, $\lim M_k/m = V_{k,c}(\lambda)$ via an exact three-class variational optimization over label weights, kernels, and priority orders. | At $c=1,\lambda>0$: $V_{k,1}(\lambda)$ lies strictly below $k-1$ ($\approx 0.8312<0.832$ at $k=2,\lambda=2$) and every independent-tail rate $G(d)$, with exact right derivative $-\frac{(k-1)\ln 2}{4k}$ at $\lambda=0^+$ and limit $C_\infty^{(k)}/\lambda$ as $\lambda\to\infty$. For $0<c<1$, exact initial plateau at $(k-1)c$. |
| **Exact $k=m=2$ Closed Form (Cor. 4.2)** | $M_2(\alpha;N,2)=1+H_\alpha(\frac{N/2-1}{N},\frac{1}{N},\frac{1}{N},\frac{N/2-1}{N})$ for every even $N\ge 4$ and all $\alpha\in[0,\infty]$. | Attained by $\pi_1^{(1)}=\pi_2^{(1)}=\pi_1^{(2)}=\mathrm{id}$ and $\pi_2^{(2)}=(1\,2\,\dots\,N-1)(N)$. |

---

## 3. Why It Works (Conceptual Mechanism)

1. **Why Reuse Changes at Order One:** At $\alpha=1$, counting shuffled column histograms forces the Shannon entropy sum up to $(k-1)m-o(1)$. Because $H_\alpha$ decreases in $\alpha$, that lower bound holds for every $\alpha\le 1$. Above $\alpha=1$, however, $H_\alpha$ is governed by the heaviest outcome rather than the full support. An adversary can plant a single shared heavy word across all $k$ layouts by making balanced sign assignments agree on a constant fraction of $[N]$, capping $\sum_{j=1}^k H_\alpha(U^{(j)})$ at $\frac{\alpha}{\alpha-1}C_\infty^{(k)}$ independently of $m$.
2. **Three-Class Variational Compression:** Inside the critical scaling window $\alpha=1+\lambda/m$, the adversary balances one heavy atom against high-entropy tail mass. Three linear constraints on label allocations guarantee an extreme-point minimizer with at most three label classes per layout. This compresses an infinite-dimensional minimax problem into the finite variational formula $V_{k,c}(\lambda)$.
3. **Cycle-Plus-Fixed-Point Majorization ($k=m=2$):** Pairing an odd cycle of length $N-1$ with a single fixed point rules out both constant colorings on cycles and complete sign reversals. That forces at least two sign transitions around the cycle. By Schur-concavity, this pins down the extremal pair distribution $(\frac{N/2-1}{N},\frac{1}{N},\frac{1}{N},\frac{N/2-1}{N})$ uniformly for all $\alpha\in[0,\infty]$.

---

## 4. Scope and Open Questions

- **Scope:** Theorem 3.1 establishes existence of near-optimal layouts via probabilistic counting (non-explicit permutations). Explicit $O(\log N)$ space constructions and obstructions at $\alpha=1$ are developed in Paper 5.
- **Open Questions:**
  1. **Explicit low-space Shannon layouts:** For $m\ge 2$ and $2^m=o(N)$, construct an explicit $O(\log N)$ space permutation family $\pi\in S_N^m$ achieving $\min_f(H_1(U^{(1)})+H_1(U^{(2)}))\ge m-o(1)$, derandomizing Theorem 3.1 at $\alpha=1$.
  2. **Analytic structure of $V_{k,c}(\lambda)$:** Characterize the exact minimizing tables $(w,q,\prec)$ of Theorem 4.1 analytically; in particular, for $k=2,c=1$, determine whether two labels per layout always suffice for every $\lambda>0$.

---

## 5. Executable & Formal Verification (PDF, Python, Pure Lean 4)

- **Manuscript & PDF:** [`paper3-renyi-entropy-phase-transition.tex`](paper3-renyi-entropy-phase-transition.tex) (compiled cleanly via Tectonic to `paper3-renyi-entropy-phase-transition.pdf`).
- **Python 3 Verification Suite (stdlib only, `python3 -B`):**
  - `verify_renyi_phase_transition.py`: verifies the $\alpha_c=1$ phase transition, finite bounds, exact $k=m=2$ formula across even $N\ge 4$, and critical-window variational evaluations (including $V_{2,1}(2)\approx 0.8312<0.832$ and the $0<c<1$ plateau).
- **Pure Lean 4.37.1 Mechanization:** None for Paper 3; all finite controls and variational numerical checks are executed in Python 3.
