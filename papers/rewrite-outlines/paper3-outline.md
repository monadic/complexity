# Paper 3 · Facts-Only Rewrite Outline (Zero Drafted Prose)

**Target LaTeX:** `published-papers/paper3-renyi-entropy-phase-transition.tex`  
**How to use:** Write or voice-dictate the Abstract (~120–150 words), Introduction, Related Work, and Open Problems fresh from these raw facts — do not look at the existing drafted paragraphs. Keep all theorem labels, exact hypotheses, and citations unchanged.

---

## Abstract (Target: 120–150 words)
- **Setup:** Even $N\ge 4$, $m\ge 1$, fixed $k\ge 2$ layouts $\pi=(\pi^{(1)},\dots,\pi^{(k)})\in(S_N^m)^k$, balanced sign functions $f_1,\dots,f_m:[N]\to\{-1,+1\}$, $U^{(j)}(X)=(f_i(\pi_i^{(j)}X))_{i=1}^m$ ($X\sim\mathrm{Unif}([N])$), maximin sum $M_k(\alpha;N,m)=\max_\pi\min_f\sum_{j=1}^k H_\alpha(U^{(j)})$. Notation: $L=\min(m,\log_2 N)$, $\alpha_k=1-2^{-1/k}$, $C_\infty^{(k)}=k\log_2(1/\alpha_k)$.
- **Full-spectrum phase transition (Thm 3.1):**
  - $0\le\alpha\le 1$: uniformly $M_k=(k-1)L+O_k(1)$; if $2^m=o(N)$, $(k-1)m-o(1)\le M_k\le (k-1)m+1$; if also $m\ge 2$ and $\alpha\in(0,1]$ fixed, $M_k=(k-1)m+o(1)$.
  - $m,N\to\infty$ with $\log m=o(N)$ and $(\alpha-1)L\to\infty$: $(1-1/\alpha)M_k\to C_\infty^{(k)}$ ($1/\infty=0$).
  - Discontinuity: pointwise limit of $M_k/L$ jumps at $\alpha_c=1$ from $k-1$ to $0$.
- **Critical window $\alpha=1+\lambda/m$, $L/m\to c\in[0,1]$ (Thm 4.1, App. A):**
  - $\lim M_k/m = V_{k,c}(\lambda)$ via exact variational formula with $\le 3$ row classes per layout.
  - $c=1, \lambda>0$: falls strictly below both $k-1$ (two-label priority table, $\approx 0.8312$ at $k=2,\lambda=2$) and every independent-tail benchmark $G(d)$ including $\Phi_k(\lambda)$; small-$\lambda$ slope $-\frac{(k-1)\ln 2}{4k}$; large-$\lambda$ asymptotic $V_{k,1}(\lambda)\sim C_\infty^{(k)}/\lambda$.
  - $0<c<1$: exact initial plateau at $(k-1)c$.
- **Exact finite-$N$ formula (Cor 4.2):** $k=m=2$, all even $N\ge 4$, all $\alpha\in[0,\infty]$.

## Section 1 · Introduction
- **Motivating phenomenon:** Permuting the same $m$ balanced functions across $k$ layouts adds zero new source bits, yet forces $(k-1)L-O_k(1)$ Shannon entropy ($\alpha=1$) regardless of $f$. Does linear amplification survive at $\alpha>1$ (collision entropy $\alpha=2$, min-entropy $\alpha=\infty$)?
- **Answer:** Discontinuous collapse right at $\alpha_c=1$ — drops from linear $(k-1)L$ to constant $\frac{\alpha}{\alpha-1}C_\infty^{(k)}$ (with sharp $\frac{1}{\alpha-1}$ pole) for $m,N\to\infty, \log m=o(N)$.
- **Critical-window surprise:** At $\alpha=1+\lambda/m$, $c=1$ departs linearly from $k-1$ right at $\lambda=0^+$, whereas $0<c<1$ stays flat on a nontrivial initial plateau at $(k-1)c$.

## Section 1.1 · Related Work (5 citations — keep all cited)
- Rényi entropies: Rényi `\cite{Renyi1961}`.
- Multi-permutation discrepancy: Spencer `\cite{Spencer1987}`, Newman–Neiman–Nikolov `\cite{NNN2012}`.
- Hypergeometric / sampling-without-replacement concentration: Hoeffding `\cite{Hoeffding1963}`, Chvátal `\cite{Chvatal1979}`.
- Note: no prior work known determining $M_k(\alpha;N,m)$, its $\alpha_c=1$ jump, or its 3-class critical profile $V_{k,c}(\lambda)$.

## Section 5 · Open Problems (2 items)
1. Explicit $O(\log N)$-space computable layouts $\pi\in S_N^m$ (binary index representations) achieving $\min_f(H_1(U^{(1)})+H_1(U^{(2)}))\ge m-o(1)$ in the regime $m\ge 2, 2^m=o(N)$ (derandomizing Thm 3.1 at $\alpha=1$).
2. Analytic characterization of minimizing tables $(w,q,\prec)$ of $V_{k,c}(\lambda)$: at $k=2,c=1$, do 2 labels per layout always suffice, and does optimal table structure change with $\lambda$?

## Standard Back Matter (Already Inserted)
- `Code and Reproducibility` (Python 3 stdlib suites in `github.com/monadic/complexity`).
- `Acknowledgments and AI-Assistance Disclosure` (arXiv-compliant).
