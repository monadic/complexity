# Paper 1 · Certainty versus Approximation on Balanced Alternating Trees Under Hard Query Deadlines

**Author:** Alexis Richardson, ConfigHub Inc. (`github.com/monadic/complexity`), with AI research assistance from Gemini Neon, ChatGPT Astra, and Claude Fable (December 2026)  
**Target arXiv Categories:** `cs.DS`, `cs.CC`, `math.CO`  
**arXiv LaTeX Source:** [`paper1-certainty-vs-approximation-trees.tex`](paper1-certainty-vs-approximation-trees.tex) · **PDF:** [`paper1-certainty-vs-approximation-trees.pdf`](https://monadic.github.io/complexity/pdfs/paper1-certainty-vs-approximation-trees.pdf)

---

## 1. The New Idea in Plain English

Imagine evaluating a balanced read-once AND-OR game tree whose leaves are independent random bits drawn from $\mathrm{Bern}(p)$. You must stop after inspecting at most $B$ leaves. Tarsi (1983) proved that plain depth-first search ($\mathrm{DFS}$) minimizes the *expected* number of probes needed to find the root's exact value.

Two natural questions arise once a hard deterministic deadline $B$ replaces expected cost. Does $\mathrm{DFS}$ also maximize the probability of reaching *logical certainty* within $B$ probes, or can jumping across subtrees improve the odds? And how does searching for *logical certainty* differ from maximizing *Bayesian prediction accuracy* or minimizing *posterior Shannon entropy*?

Paper 1 separates **certainty** from **prediction** on the exact same balanced alternating trees:
- **Hard-deadline certainty rewards finishing what you start:** Finishing an already-opened child strictly dominates switching to a fresh sibling on every 2D Hamming-weight slice, across arbitrary heights and arbitrary level fan-ins. As a result, $\mathrm{DFS}$ is exact-optimal under arbitrary interleaved switching across top-level children, for every geometric discount, at exact boundary deadlines, and in the leading rare-event log-probability.
- **Bayesian approximation rewards spreading probes across subtrees:** For Bayes accuracy and posterior entropy, multi-step lookahead strictly beats both $\mathrm{DFS}$ and greedy 1-step Maximum Mutual Information. This separation already appears on the 16-leaf complete binary tree $\mathcal{T}_4(\phi^{-2})$. Even when the posterior strongly favors one outcome, two unprobed completions can still rule out a logical certificate.

---

## 2. Headline Results (Compared to Prior Work)

Building on Tarsi's classical expected-cost optimality of $\mathrm{DFS}$ on level-balanced alternating trees (JACM 1983) and Saks and Wigderson's randomized game-tree analysis, Paper 1 establishes five main results:

| Paper Result | Core Statement | Comparison / Boundary |
|---|---|---|
| **All-Heights Slice No-Abandonment (Thm. 3.2)** | For every level-balanced alternating tree $B$ of depth $d\ge 0$, arbitrary fan-ins $(f_1,\dots,f_d)$ ($f_i\ge 2$), and every unresolved local $\mathrm{DFS}$ residual $A'$, finishing $A'$ before opening $B$ satisfies $\Delta(A',B)\succeq 0$ in every 2D Hamming-weight slice $(b,j)$. | Equality across all slices holds iff $r(A')=r(B)$ (equivalently $A'$ admits an all-zero $\mathrm{DFS}$ prefix). |
| **Minimum-Rank & Unrestricted Max-Partner Priority (Thms. 5.1, 5.3; Prop. 5.4)** | On any $\mathrm{OR}$ of finitely many copies of $B$ advanced in local $\mathrm{DFS}$, advancing a minimum 1-certificate rank copy is exact-optimal in every 2D slice for YES, NO, and two-sided certification and all $p\in(0,1)$ (Thm. 5.1). Beyond local $\mathrm{DFS}$, max-partner priority proves unrestricted 2D-slice $\mathrm{OPT}_U=\mathrm{DFS}$ on all depth-3 $(f_1,2,f_3)$ and depth-4 $(f_1,f_2,2,f_4)$ both-children verdicts (Thm. 5.3). | Serial orders become incomparable at 64 leaves (32 incomparable pairs, 20 common-budget reversals). Minimum-rank priority fails on reachable unrestricted residuals at 8 leaves (ties) and at 12 mixed or 16 binary leaves ($S_{\mathrm{split}}$, gap $p^3(1-p)$; Prop. 5.4). |
| **Discounted, Endpoint, & Rare-Event Optimality (Thms. 4.1 to 4.3)** | On even-height complete binary $\mathcal{T}_{2h}$, unrestricted $\mathrm{DFS}$ maximizes $\mathbb{E}[z^T\mathbf{1}_{\{\mathrm{root}=v\}}]$ ($0<z<1$), exact hard-deadline certification at $B\in\{2^h,2^h+1,2^h+2,N-2,N-1\}$ for all $h\ge 1,p\in(0,1)$, and satisfies $-\ln D\sim -\ln P$ in the rare-event regime. | Extends Tarsi's expected-cost theorem to all geometric discounts and leading rare-event exponents (golden exponent $\alpha=\ln 2/\ln(\phi^2/2)\approx 2.57411$). |
| **Four Structural Obstructions (Thm. 5.5)** | Active balanced pairs violate $\max(V_{s_1\to s_2},V_{s_2\to s_1})$ (`1/16`, `1029/10000` on $\mathcal{T}_5$). Exact minimal read-once interleaving threshold (internal arity $\ge 2$) is **7 leaves** among reduced alternating trees (`1/8` YES and two-sided gain on $T_7$) and **6 leaves** under unreduced syntax ($\mathrm{OR}(C,C)$). | $T_{13}$ (142 histories / 13 ordered formulas) and $T_9$ (31 histories / 9 ordered formulas) show neither fixed $p$ monotonicity nor single-copy slice dominance implies $\mathrm{OPT}_I=\mathrm{DFS}$ on unbalanced trees. |
| **Myopic MI vs. Multi-Step Lookahead (Thm. 6.1; Prop. 6.2)** | Greedy 1-step Maximum Mutual Information selects a depth-first move at every height and every $p\in(0,1)$ (sharp golden-ratio influence bound $M_{\mathrm{act}}(u)\ge\phi^{1-k}$). | On $\mathcal{T}_4(\phi^{-2})$, multi-step lookahead strictly outperforms $\mathrm{DFS}$ on Bayes accuracy ($B=4,\dots,12$, exact peak $1398-2262q\approx 0.0071174$ in $\mathbb{Z}[q]$ at $B=7$) and posterior entropy ($B=3,\dots,12$, peak reduction $\approx 0.0109151$ bits at $B=6$). |

---

## 3. Why It Works (Conceptual Mechanism)

1. **2D Hamming-Weight Slice Ring:** Grouping certification outcomes by both query budget $b$ and leaf Hamming weight $j$ turns probability inequalities across all priors $p\in(0,1)$ into exact nonnegative integer polynomial comparisons. Comparing the two orders shows that finishing an active residual $A'$ before opening a fresh sibling $B$ certifies at least as many input streams on every slice $(b,j)$.
2. **Rank Reduction vs. Partner Capacity:** Under local $\mathrm{DFS}$, each active copy's one-attempt stopping behavior is captured by its minimum 1-certificate rank $r(s)$, yielding an exact exchange argument at all heights. In unrestricted search, splitting an AND of ORs leaves two asymmetric partners. After the smaller side succeeds, every leaf of the larger partner remains free to supply the second success, so max-partner priority (not minimum rank) governs unrestricted optimality at depth 3 and depth 4.
3. **Tilted-Variance Rare-Event Tightness:** Exponentially tilting the stopping-time law connects hard deadlines to the exact geometric-discount optimality of $\mathrm{DFS}$. The variance bound $s^2\sigma_s^2\le 2H(s)$ keeps enough probability mass near the target cost that undoing the tilt alters the logarithmic probability estimate only by a lower-order term.
4. **Influence vs. Portfolio Hedging:** Single-step mutual information measures individual leaf influence, which always favors the active branch under the golden-ratio bound $M_{\mathrm{act}}(u)\ge\phi^{1-k}$. Multi-step lookahead breaks away because a Bayesian predictor can hedge across two fresh subtrees, trimming the minority-outcome probability without ever certifying either subtree.

---

## 4. Scope and Open Questions

- **Scope:** All optimality results govern read-once level-balanced alternating AND-OR trees with independent $\mathrm{Bern}(p)$ leaves; ties among symmetric leaves permit different depth-first orders unless a common tie-breaking rule is fixed.
- **Open Questions:**
  1. **Unrestricted internal probing at depth $\ge 6$:** On complete binary alternating trees, does unrestricted $\mathrm{OPT}_U=\mathrm{DFS}$ hold at all heights when a policy may split a single child into multiple partially explored descendants simultaneously?
  2. **Unbalanced read-once trees:** What structural characterization governs $\mathrm{OPT}_I=\mathrm{DFS}$ on unbalanced read-once formulas?
  3. **Bounded-state semantic certainty on shared-node DAGs:** How do semantic certification and Bayesian approximation separate when nodes are shared and every persistent state bit is charged? (Addressed in Paper 4.)

---

## 5. Executable & Formal Verification (PDF, Python, Pure Lean 4)

- **Manuscript & PDF:** [`paper1-certainty-vs-approximation-trees.tex`](paper1-certainty-vs-approximation-trees.tex) (compiled cleanly via Tectonic to `paper1-certainty-vs-approximation-trees.pdf`).
- **Python 3 Verification Suites (stdlib only, `python3 -B`):**
  - `verify_either_child_certainty.py`: exact integer 2D-slice checks, $\mathbb{Z}[q]$ accuracy certificates ($1398-2262q$ at $B=7$), $U=2^{130}$ 32-term Taylor entropy enclosures (peak $\approx 0.0109151$ bits at $B=6$), and the four exact rational counterexamples ($T_7$, unreduced 6-leaf tree, $T_9$, $T_{13}$).
  - `verify_unrestricted_splitting.py`: exact 2D-slice verification of max-partner priority and the 8-, 12-, and 16-leaf minimum-rank failure witnesses (`S_split`, gap $p^3(1-p)$).
- **Large-Scale C++17 Drivers:** `slice.cpp` (32-leaf exact slice tables) and `sixtyfour.cpp` (64-leaf fixed-prior Bellman tables archived as `fair64.txt` and `golden64.txt`, certifying 32 incomparable pairs and 20 common-budget reversals).
- **Pure Lean 4.37.1 Mechanization:** None for Paper 1; all finite rational, 2D-slice, and interval-certified checks are executed in Python 3 and C++17.
