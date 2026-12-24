# A Discontinuous Rényi Entropy Phase Transition Across Rearranged Perspectives

**Authors:** Alexis *et al.* (`github.com/monadic/complexity` — Draft Preprint, December 2026)  
**arXiv LaTeX Source:** [`paper3-renyi-entropy-phase-transition.tex`](paper3-renyi-entropy-phase-transition.tex)

---

## Abstract

For $k\ge 2$ layouts $\pi\in(S_N^m)^k$ and balanced sign functions $f_1,\dots,f_m:[N]\to\{-1,+1\}$, with $L=\min(m,\log_2 N)$, $\alpha_k=1-2^{-1/k}$, and $C_\infty^{(k)}=k\log_2(1/\alpha_k)$, we determine the maximin Rényi entropy sum $M_k(\alpha;N,m)=\max_\pi\min_f\sum_{j=1}^k H_\alpha(U^{(j)})$ across $[0,\infty]$:
- $0\le\alpha\le 1$: $M_k(\alpha;N,m) = (k-1)L + O_k(1)$ (and $(k-1)m+o(1)$ when $2^m=o(N)$);
- $1<\alpha<\infty$: $\lim_{m\to\infty}\liminf/\limsup_{N\to\infty} M_k(\alpha;N,m) = \frac{\alpha}{\alpha-1}C_\infty^{(k)}$ (and $\frac{\alpha-1}{\alpha}M_k\to C_\infty^{(k)}$ whenever $(\alpha-1)L\to\infty$ and $\log m=o(N)$);
- $\alpha=\infty$: limit equals $C_\infty^{(k)}$.

In the critical window $\alpha=1+\lambda/m$ ($\min(1,\log_2 N/m)\to c\in[0,1]$), $\lim M_k/m = V_{k,c}(\lambda)$ via an exact three-class variational optimization (proved in full in Appendix A), strictly beating both $k-1$ and the single-atom benchmark $\Phi_k(\lambda)$ at every $\lambda>0$ when $c=1$, with exact right derivative $-\frac{(k-1)\ln 2}{4k}$ at $\lambda=0^+$, large-$\lambda$ limit $C_\infty^{(k)}/\lambda$, and an exact initial plateau at $(k-1)c$ when $0<c<1$. For $m=2$, we obtain an exact finite-$N$ closed form for all even $N\ge 4$ and all $\alpha\in[0,\infty]$.
