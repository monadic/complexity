# A Discontinuous Rényi Entropy Phase Transition Across Rearranged Perspectives

**Authors:** Alexis *et al.* (`github.com/monadic/complexity` — Draft Preprint, December 2026)  
**arXiv LaTeX Source:** [`paper3-renyi-entropy-phase-transition.tex`](paper3-renyi-entropy-phase-transition.tex)

---

## Abstract

For fixed $k\ge 2$, even $N\ge 4$, $k$ layouts $\pi\in(S_N^m)^k$, and balanced sign functions $f_1,\dots,f_m:[N]\to\{-1,+1\}$, with $L=\min(m,\log_2 N)$, $\alpha_k=1-2^{-1/k}$, and $C_\infty^{(k)}=k\log_2(1/\alpha_k)$, we determine the maximin Rényi entropy sum $M_k(\alpha;N,m)=\max_\pi\min_f\sum_{j=1}^k H_\alpha(U^{(j)})$ across $[0,\infty]$:
- $0\le\alpha\le 1$: uniformly $M_k(\alpha;N,m) = (k-1)L + O_k(1)$; if $2^m=o(N)$, then $(k-1)m-o(1)\le M_k\le (k-1)m+1$; if also $m\ge 2$ and $\alpha\in(0,1]$ is fixed, then $M_k=(k-1)m+o(1)$ (with sharp finite bound $M_k\le (k-1)m+H_\alpha(\mathrm{Bern}(2/N))$);
- $1<\alpha<\infty$ and $\alpha=\infty$: whenever $m,N\to\infty$ with $\log m=o(N)$ and $(\alpha-1)L\to\infty$, $(1-1/\alpha)M_k(\alpha;N,m)\to C_\infty^{(k)}$ (with $1/\infty=0$). Hence the pointwise limit of $M_k/L$ jumps discontinuously at $\alpha_c=1$ from $k-1$ to $0$.

In the critical window $\alpha=1+\lambda/m$ ($L/m\to c\in[0,1]$), $\lim M_k/m = V_{k,c}(\lambda)$ via an exact three-class variational optimization (proved in full in Appendix A). At $c=1$ and every fixed $\lambda>0$, $V_{k,1}(\lambda)$ strictly beats both $k-1$ (via a two-label priority table, $\approx 0.8312<0.832$ at $k=2,\lambda=2$) and every independent-tail rate benchmark $G(d)$ including $\Phi_k(\lambda)$, with exact right derivative $-\frac{(k-1)\ln 2}{4k}$ at $\lambda=0^+$ and large-$\lambda$ limit $C_\infty^{(k)}/\lambda$; for $0<c<1$, it exhibits an exact initial plateau at $(k-1)c$. Corollary 4.2 solves $k=m=2$ exactly for all even $N\ge 4$ and all $\alpha\in[0,\infty]$.
