# Certainty versus Approximation on Balanced Alternating Trees Under Hard Query Deadlines

**Authors:** Alexis *et al.* (`github.com/monadic/complexity` — Draft Preprint, December 2026)  
**arXiv LaTeX Source:** [`paper1-certainty-vs-approximation-trees.tex`](paper1-certainty-vs-approximation-trees.tex)

---

## Abstract

Tarsi (JACM 1983) proved that depth-first search ($\mathrm{DFS}$) minimizes the *expected* number of leaf queries needed to evaluate any level-balanced read-once alternating $\mathrm{AND}$–$\mathrm{OR}$ game tree with i.i.d. $\mathrm{Bern}(p)$ leaves. We study the same trees under a *hard deterministic query deadline* $B$, comparing the probability of achieving *logical certainty* against Bayes prediction accuracy and posterior Shannon entropy.

Five main results:
1. **All-Heights, Arbitrary-$k$-ary Slice No-Abandonment (Theorem 3.2):** For every level-balanced alternating tree $B$ of depth $d\ge 0$ and arbitrary level fan-ins $(f_1,\dots,f_d)$ ($f_i\ge 2$) and every unresolved local-$\mathrm{DFS}$ residual $A'$ of $B$, $\Delta(A',B)\succeq 0$ in every 2D Hamming-weight slice $(b,j)$, with $\Delta(A',B)\equiv 0 \iff r(A')=r(B) \iff A'$ admits an all-zero $\mathrm{DFS}$ prefix.
2. **All-Heights Minimum-Rank Priority Theorem for Interleaved $\mathrm{DFS}$ (Theorem 5.1):** On the $\mathrm{OR}$ of finitely many disjoint copies of $B$ (each advanced in local $\mathrm{DFS}$ with arbitrary switching across copies), advancing any copy of minimum 1-certificate rank $r(s)$ is exact-optimal in every 2D slice $(b,j)$ simultaneously for YES, NO, and two-sided certification, and every $p\in(0,1)$ (proved via Attempt Stopping-Word Invariance). Hence pure $\mathrm{DFS}$ beats arbitrary interleaved switching across children at every height and fan-in, even though serial orders shatter at $64$ leaves (32 incomparable pairs, 20 common-budget prior reversals).
3. **Discounted, Endpoint, and Leading-Log Optimality for Unrestricted Policies (Theorems 4.1–4.3):** On even-height complete binary $\mathcal{T}_{2h}$ ($\mathrm{AND}$ root, bottom $\mathrm{OR}$), $\mathrm{DFS}$ maximizes $\mathbb{E}[z^T\mathbf{1}_{\{\mathrm{root}=v\}}]$ ($0<z<1$) and exact hard-deadline probability at $B\in\{2^h, 2^h+1, 2^h+2, N-2, N-1\}$ for all $h\ge 1, p\in(0,1)$, and satisfies $-\ln D\sim -\ln P$ whenever certification becomes rare across this family (golden exponent $\alpha=\ln 2/\ln(\phi^2/2)\approx 2.57411$).
4. **Four Structural Obstructions (Theorem 5.3, with complete proof recurrences):** Active balanced pairs violate $\max(V_{s_1\to s_2},V_{s_2\to s_1})$ (`1/16`, `1029/10000` on $\mathcal{T}_5$); exact minimal read-once interleaving threshold (internal arity $\ge 2$) is **7 leaves** among reduced alternating trees ($T_7$ beats by `1/8` on YES and two-sided, ties on NO; all reduced trees $\le 6$L match for all $p$) and **6 leaves** under unreduced syntax ($\mathrm{OR}(C,C)$ with $C=\mathrm{OR}(L,\mathrm{AND}_2)$); across local-$\mathrm{DFS}$-prefix residuals ($\varnothing$ fresh), $T_{13}$ (13L, 142 histories, fixed-$p$ monotonicity) and $T_9$ (9L, 31 histories, slice $\Delta(s,\varnothing)\succeq 0$ without single-tree optimality) quantify the gaps for $\mathrm{OPT}_I$ and $\mathrm{OPT}_U$ (while probing leaf 3 first shows why the local-$\mathrm{DFS}$-prefix restriction is necessary).
5. **Myopic Information Gain vs. Multi-Step Lookahead (Theorem 6.1 & Proposition 6.2):** Greedy 1-step Maximum Mutual Information coincides with $\mathrm{DFS}$ at every height and every $p\in(0,1)$ (sharp golden boost $M_{\mathrm{act}}(u)\ge\phi^{1-k}$), whereas multi-step lookahead on $\mathcal{T}_4(\phi^{-2})$ strictly outperforms $\mathrm{DFS}$ on Bayes accuracy ($B=4,\dots,12$, exact peak $1398-2262q\approx 0.0071174$ in $\mathbb{Z}[q]$ at $B=7$) and posterior entropy ($B=3,\dots,12$, peak $\approx -0.0109151$ bits at $B=6$; exact ties certified via identical terminal minority distributions and strict gains via $U=2^{130}$ 32-term Taylor enclosures).

---

## Open Problems
1. **Unrestricted internal probing at depth $\ge 6$:** For complete binary alternating trees, does $\mathrm{OPT}_U=\mathrm{DFS}$ hold at all heights when a policy may split a single child into multiple partially explored descendants simultaneously?
2. **Unbalanced read-once trees:** What structural characterization governs $\mathrm{OPT}_I=\mathrm{DFS}$ on unbalanced read-once formulas?
3. **Bounded-state semantic certainty on shared-node DAGs:** How do semantic certification and Bayesian approximation separate when every persistent state bit is charged?
