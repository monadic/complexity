# Discovery-Order Dissipation and Tight Hard-Deadline Certainty Cliffs in Adaptive Mixed-Test Queries

**Authors:** Alexis *et al.* (`github.com/monadic/complexity`, Preprint, December 2026)  
**arXiv LaTeX Source:** [`paper2-order-dissipation-and-hard-deadline-cliffs.tex`](paper2-order-dissipation-and-hard-deadline-cliffs.tex)

---

## Abstract

In the adaptive mixed-test query model ($Z_i = c_i \oplus \langle U_i, V_i\rangle$ with $U_i,V_i\in\mathbb{F}_2^a$, public deterministic note $Y=Y(U)$ with hidden $U$, arbitrary nonlinear $f_s(U)$ plus affine $\ell_s(V,c)$, private coins, and unlimited workspace), we use a Lean-4-verified binary dual-quotient counting lemma (`AvoidanceCount.lean`) inside a $(3/2)^S$ exponential-moment bound and a compact linear-form note encoding a hidden $m$-gadget automaton walk to prove:
1. **Zero-False-Positive Fluctuation Inequalities (Lemma 2.1 & Theorem 2.2):** $\mathbb{E}[t\mid E,Y=y]\ge \mathbb{E}[J_y\mid E,Y=y]-\log_2(1/p_y)-S\log_2(3/2)$ and the ordered refinement on $E'=E\cap\{U\in\mathcal{C}(\vec B)\}$, proved via the realizable-set bound $\sum_{T\in\mathcal{T}(H)} 2^{p_T-\rho}\le (3/2)^S$ and independent primed resampling $\mu'$.
2. **Discovery-Order Dissipation (Theorem 3.1):** $Q_\alpha - J_\alpha = \beta RD + O(Rm)$ for fixed $\beta=2\alpha-1>0$ (via $\mathcal{G}$-factorization and $\mathbb{E}_{\mu'_j}[2^{L_j}]\le 2$), attaining $\Theta(S\log S)$ at linear block length $a=S$ and $\Omega_{p,\beta}(S\log\log S)$ at polylogarithmic $a=\lceil(\log S)^p\rceil$ (with $R=\lceil 16\log_2 m\rceil$).
3. **Tight Expected-Work vs. Hard-Deadline Cliff (Theorem 4.3):** At budget $B = R(A + (1-\eta)D) \pm CRm$ ($\eta\in(0,1]$), optimal zero-FP true-positive rate under conditional expected work $\mathbb{E}[t\mid Y=y]\le B$ tends to $1$, whereas a per-instance hard cap $t\le B$ reduces this rate to $2^{-\Theta(Rm^\eta)}$ (and reduces the two-sided advantage $\gamma$ to $2^{-\Theta(1+RD/a)}$, with $-\log_2\gamma\sim\eta RD/a$ as $RD/a\to\infty$, and $R=1$ accuracy $3/4+2^{-\Omega(m^\eta)}$).
