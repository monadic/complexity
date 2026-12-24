# Structural versus Semantic Certainty Under Hard Deadlines and Bounded State

**Authors:** Alexis *et al.* (`github.com/monadic/complexity` — Draft Preprint, December 2026)  
**arXiv LaTeX Source:** [`paper4-structural-vs-semantic-certainty-bounded-state.tex`](paper4-structural-vs-semantic-certainty-bounded-state.tex)

---

## Abstract

We contrast structural pebble games on shared-node DAGs against order-free bounded-state semantic computation (branching programs charging every persistent state bit) when comparing near-perfect Bayesian prediction against sound logical certainty under a linear hard deadline:
1. **Structural Black-Pebbling Separation (Theorems 3.2–3.3 & Proposition 3.5):** Tight Bit-Reversal lower bound $T(BR_n,s)\ge n+\frac{2n^2}{9(s+1)}$ (valid with sliding for $3(s+1)\le n$); unconditional uniform-family separation on $\mathcal{M}_{n-1,n}(1/\log_2 n)$ where $4$ memoryless marker pebbles (`MPebble`) achieve Bayes accuracy $1-\frac{1}{\pi}\arcsin\sqrt{q}+O(m^{-1/2})\to 1$ in $m(n+2)$ placements while every $O(N^{1/2-\delta})$-pebble certifier suffers schedule-free collapse $-\ln P_{\mathrm{cert}}\sim q^2 m/2$; plus pure-Boolean structural controls, golden-tree percolation contrast ($z'=p^*-(t-2tz+z^2)^2$), and the pure-Boolean XOR countercontrol showing structural pebbling does not imply semantic certainty hardness.
2. **Order-Free Boolean Semantic Certainty & $O(n\log n\log\log n)$-Gate Hankel Reduction (Theorems 4.1–4.2):** Shifted-Hankel checksum exception rule $F=a\oplus\mathbf{1}[Q(x,y)=z]$ achieves 1-bit accuracy $1-2^{-\lceil\sqrt{n}\rceil}$ vs. $2^{-\Omega_C(n)}$ sound certification for every $Cn$-probe $o(n)$-bit Boolean BP (with repaired parameter $q\le 2^{-64}k^{-10}$ and growing $k=\Theta(\sqrt{\log n/\log\log n})$). One squaring in $(\mathbb{Z}/4\mathbb{Z})[X]$ + Cantor–Kaltofen shrinks explicit fan-in-2 Boolean gate count from $O(n^2)$ down to $O(n\log n\log\log n)$ gates.
3. **Exact Linear-Gate $\mathbb{F}_q$-DAG Calibration (Lemmas 5.1–5.2 & Theorem 5.3):** Exact 6-line Schur-complement rank theorem $\Pr[\mathrm{rank}(W+\mathrm{diag}(y))\le r]\le\binom{m}{r}q^{-(m-r)}$ + explicit $O(n)$-gate Spielman/Ramanujan-MDS linear code ($\delta>45/64>1/2$) + Edmonds Matroid Intersection yields a single explicit $O(N)$-gate $\mathbb{F}_q$-DAG ($q=\Theta(n^2)$, $Q(x,y)=\sum_r y_r(Ex)_r^2$) solving exact linear-gate calibration against every $kN$-symbol-probe, $N^{1-\xi}$-bit $q$-way BP up to $k=\Theta(\sqrt{\log N/\log\log N})$.
