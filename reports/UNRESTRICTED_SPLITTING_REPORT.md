# Phase 2C · Attacking Unrestricted Internal Splitting (`OPT_U` vs. DFS, Paper 1 Open Problem #1)

**Date:** 24 December 2026  
**Author:** AG (Phase 2C, `ag/23-unrestricted-splitting-depth6/`)  
**Verifier:** [`verify_unrestricted_splitting.py`](../verification/python/verify_unrestricted_splitting.py) (**ALL 5 SUITES PASS, EXACT INTEGER/RATIONAL ARITHMETIC, ~12.7s, EXIT 0**)  
**Foundations Built On:** [`EITHER_CHILD_CERTAINTY_REPORT.md`](EITHER_CHILD_CERTAINTY_REPORT.md), [`SEMANTIC_WAVE2_REPORT.md`](SEMANTIC_WAVE2_REPORT.md) (§1.2), `either.md`, and `slice.md`.

---

## 0. Executive Summary

Astra’s Theorem 5.1 (`either.md`) completely settles the **interleaved local-DFS** game ($\mathrm{OPT}_I = \mathrm{DFS}$ at every height and arity via minimum-rank priority and Attempt Stopping-Word Invariance), while the parallel-composition convolution envelope (`slice.md`) settles the **both-children-needed** step (`AND`-YES / `OR`-NO) whenever fresh children attain $\mathrm{OPT}_U = \mathrm{DFS}$ in 2D slices. Paper 1 Open Problem #1 asks whether **unrestricted adaptive internal splitting** ($\mathrm{OPT}_U$) — which can simultaneously maintain multiple partially explored subtrees inside a child (such as the split-grandchild state $\mathrm{OR}(L, L)$ inside $\mathrm{OR}(\mathrm{AND}_2, \mathrm{AND}_2)$) — can *ever* strictly beat fresh DFS on a complete level-balanced alternating tree under a hard query deadline $b$.

We report **zero counterexamples** across 44 exact 2D-slice balanced trees (depths 2–4, binary and mixed arities), full 20,806-state unrestricted 32-leaf binary $\mathcal{T}_5$, and deep multi-grandchild exact probes on 64-leaf $\mathcal{T}_6$, and we prove **three sharp new mathematical theorems** mapping the exact structure of internal splitting:

1. **Theorem U1 (All-Arities Depth-2 Unrestricted Optimality & Depth-3 Both-Children Unrestricted Optimality):**
   For **every** depth-2 level-balanced tree $(f_1, f_2)$ ($f_1, f_2 \ge 2$, AND-root or OR-root), $\mathrm{OPT}_U = \mathrm{OPT}_I = \mathrm{DFS}$ in every 2D slice $(b, j)$ for YES, NO, and TWO-SIDED. Consequently, by parallel-composition convolution, for **every** depth-3 level-balanced tree $(f_1, f_2, f_3)$ ($f_1, f_2, f_3 \ge 2$), $\mathrm{OPT}_U = \mathrm{DFS}$ in every 2D slice $(b, j)$ for **OR-root NO** and **AND-root YES**.

2. **Theorem U2 (Universal Max-Partner Priority on Disjunctions of Pairs of ORs Joined by AND & Exact Unrestricted Optimality for All Depth-3 $(f_1, 2, f_3)$ and Depth-4 $(f_1, f_2, 2, f_4)$ Trees — Unconditional Hand Proof):**
   For **any** (not even balanced!) disjunction of lone leaves and disjoint pairs of OR-gates joined by AND (expanding to a monotone 2-DNF with optional repeated variables),
   $$S \;=\; \mathrm{OR}\!\Bigl(L^s,\;\; \mathrm{AND}\bigl(\mathrm{OR}(L^{a_1}),\; \mathrm{OR}(L^{c_1})\bigr),\;\; \dots,\;\; \mathrm{AND}\bigl(\mathrm{OR}(L^{a_q}),\; \mathrm{OR}(L^{c_q})\bigr)\Bigr) \qquad (1 \le a_i \le c_i),$$
   for every $b \ge 1$, probing a lone leaf (if $s \ge 1$) or probing the smaller side $\mathrm{OR}(L^{a^*})$ of any clause attaining $c^* = \max_i c_i$ (if $s = 0$) is **universally optimal in every 2D slice $(b, j)$** simultaneously for **YES, NO, and TWO-SIDED** certification under unrestricted search with dummy probes (§2; the NO and two-sided strengthening on arbitrary unbalanced states $S$ is due to Astra's Round-3 audit and independently verified here).
   - **Corollary U2.1:** For **every** $f_1, f_3 \ge 2$ (AND-root or OR-root), fresh DFS attains $\mathrm{OPT}_U$ simultaneously in every 2D slice $(b, j)$ (hence at every $p \in (0, 1)$ and every budget $b \ge 0$) for **YES, NO, and TWO-SIDED** on the depth-3 level-balanced tree $(f_1, 2, f_3)$.
   - **Corollary U2.2:** By parallel-composition convolution, for **every** $f_1, f_2, f_4 \ge 2$, fresh DFS attains $\mathrm{OPT}_U$ in every 2D slice $(b, j)$ for **AND-root YES** and **OR-root NO** on the depth-4 level-balanced tree $(f_1, f_2, 2, f_4)$.

3. **Theorem U3 (Exact 8L Tie-Break & 12L/16L Shattering Thresholds of Minimum-Rank Priority under $\mathrm{OPT}_U$ & Split-Setup Penalties):**
   Whereas Astra’s Theorem 5.1 guarantees universal minimum-rank priority across all reachable $\mathrm{OPT}_I$ states at every height, under unrestricted search $\mathrm{OPT}_U$ on reduced OR residuals:
   - *Arbitrary minimum-rank tie-breaking* already fails at **8 leaves `O(2, 2, 2)`** (residual $\mathrm{OR}(\mathrm{AND}_2, \mathrm{AND}(L, \mathrm{OR}_2))$ after `0` on leaves $1, 3, 5$: both children have rank $2$, yet at $b = 3$ probing $\mathrm{AND}_2$ gives $(0,0,2,1)$ vs. $(0,0,3,1)$ for the second child's singleton, gap $p^2(1-p)$ — matching Theorem U2's max-partner rule!).
   - *Existence of ANY optimal minimum-rank move* and *existence of a single budget-independent optimal first action* hold across all depth-2 and depth-3 $(f_1, 2, f_3)$ trees (Theorems U1–U2), and shatter at **12 leaves `O(2, 3, 2)`** (first level-balanced tree with $f_2 \ge 3$; 3 canonical failing residuals) and **16 leaves `O(2, 2, 2, 2)`** (first binary balanced tree; 4 canonical failing residuals), via the exact 6-leaf reachable split witness
     $$S_{\mathrm{split}} \;=\; \mathrm{OR}\!\bigl(\mathrm{AND}(L, L),\;\; \mathrm{AND}(L, L, \mathrm{OR}(L, L))\bigr)$$
     (rank 2 vs. rank 3). At $b = 2$ rank-2 uniquely wins ($p^2 > 0$), while at $b = 4$ probing a **rank-3 singleton** strictly beats probing rank-2 **simultaneously at every prior $p \in (0, 1)$** by exact **$p^3(1 - p)$** (slice $(4, 3)$: $4$ vs. $3$, both achieved by unannounced policies). Separate split-setup experiments quantify the cost of departing from DFS after the first `1`: in 16L, forcing the bottom `OR(L, L)` split loses 12 slices (max $1/8$ at $3$ remaining probes, $p = 1/2$) while splitting the sibling $\mathrm{OR}_4$ inside the active $\mathrm{AND}_8$ ties DFS; in the 64L 4-grandchild model, splitting the sibling $\mathrm{OR}_{16}$ inside the active $\mathrm{AND}_{32}$ ties DFS across all 2,145 slices while abandoning to the other $\mathrm{AND}_{32}$ child loses 36 slices (first $(7, 7)$).

4. **Deep Exact Computational Certification (Zero Balanced Counterexamples Through 64 Leaves):**
   [`verify_unrestricted_splitting.py`](../verification/python/verify_unrestricted_splitting.py) verifies using **100% exact integer and scaled-integer rational arithmetic** (zero floating-point tolerances):
   - Full $\mathrm{OPT}_U = \mathrm{DFS}$ in **22,740 exact 2D slices** across **44** depth 2–4 binary and mixed-arity balanced trees (up to 27L `(3,3,3)` and 24L depth-4 mixed, both roots, YES/NO/BOTH; Astra's independent `test_split_tree.py` extended this to 56 trees / 34,440 slices);
   - Full **20,806-state unrestricted 32-leaf binary $\mathcal{T}_5$** (`O(2^5)` and `A(2^5)`: 13 direct combinations in Suite 2 covering all 30 root/prior/objective cases by exact 0/1 duality and YES+NO addition; Astra's independent `test_split_tree.py` also verified all 2D slices through $b = 64$ on the full 20,806-state 32L graph);
   - On **64-leaf $\mathcal{T}_6 = \mathrm{OR}(\mathrm{AND}_{32}, \mathrm{AND}_{32})$**:
     - **4-grandchild non-DFS splitting** (`11,782` states, arbitrary adaptive interleaving/splitting across all four `OR_16` grandchildren): **FULL $b \le 64$ exact 2D integer slices (`2,145` slices)** for YES (proving exact equality simultaneously for the entire continuum $p \in (0, 1)$, and hence NO and TWO-SIDED via convolution!) plus exact scaled-integer rational verification for BOTH at $p \in \{1/10, 1/2, 9/10\}$;
     - **Asymmetric 8-block splitting (Suite 5b):** splitting four 8-leaf blocks inside Child 1 (`1,036` states) while keeping Child 2 in local DFS (`34` states; `35,224` allocated pairs, `33,916` reachable) passes YES at $p \in \{1/10, 1/2, 9/10\}$, $b \le 64$. Moreover, Astra's Round-3 independent **symmetric 8-block** exact 2D-slice run (`536,131` canonical states, allowing adaptive switching across all eight 8-leaf blocks on both sides) matched fresh DFS in all 2,145 YES slices through $b = 64$ (hence also NO and TWO-SIDED by convolution). Full unrestricted splitting *inside* those eight 8-leaf blocks remains open.

---

## 1. Preliminaries & Theorem U1 (Depth 2 & Depth-3 Both-Children)

### 1.1 Exact 2D-Slice Unrestricted Game

Following `slice.md` and `either.md`, let $T$ be a monotone read-once formula. A state $s$ is a reduced residual formula obtained by replacing queried leaves by their outcomes, propagating decisive inputs, eliminating neutral inputs, flattening adjacent equal gates, and sorting sibling subtrees by isomorphism class. For a target verdict set $H \subseteq \{0, 1\}$ (`YES`: $\{1\}$, `NO`: $\{0\}$, `TWO-SIDED`: $\{0, 1\}$), let $V_H(s; b, j)$ be the maximum number of length-$b$, Hamming-weight-$j$ binary strings $w \in \{0, 1\}^b_j$ on which an adaptive deterministic policy (allowed to know $(b, j)$ in advance and to take dummy draws that leave $s$ unchanged) logically certifies a verdict in $H$ on all completions of unread leaves:
- $V_H(v; b, j) = \mathbf{1}[v \in H]\binom{b}{j}$ for constants $v \in \{0, 1\}$ (taking $\binom{b}{j} = 0$ outside $0 \le j \le b$);
- $V_H(s; 0, j) = 0$ for every unresolved state $s$;
- for $b \ge 1$ and unresolved $s$,
  $$V_H(s; b, j) \;=\; \max_{(u_0, u_1) \in A_s \cup \{(s, s)\}} \bigl(V_H(u_0; b - 1, j) + V_H(u_1; b - 1, j - 1)\bigr),$$
  where $A_s$ lists the $(0\text{-successor}, 1\text{-successor})$ pairs of all distinct unread leaves of $s$.

Because every fixed-$p$ i.i.d. policy has success probability at most $\sum_{j=0}^b V_H(s; b, j)\, p^j (1 - p)^{b - j}$, proving $V_H(T; b, j) = F_H^{\mathrm{DFS}}(T; b, j)$ in every slice $(b, j)$ simultaneously certifies $\mathrm{OPT}_U(T; b, p) = \mathrm{DFS}(T; b, p)$ across the **entire continuum** $p \in (0, 1)$. For readability we write $V(s; b, j) := V_{\{1\}}(s; b, j)$ for YES certification throughout §2.

### 1.2 Proof of Theorem U1

**Theorem U1.**
1. *For every depth-$2$ level-balanced alternating tree $T$ with arbitrary arities $(f_1, f_2)$ ($f_1, f_2 \ge 2$, AND-root or OR-root), every $H \in \{\{1\}, \{0\}, \{0, 1\}\}$, every $b \ge 0$, and every $0 \le j \le b$,*
   $$V_H(T;\; b, j) \;=\; F_H^{\mathrm{DFS}}(T;\; b, j).$$
2. *For every depth-$3$ level-balanced alternating tree $T$ with arbitrary arities $(f_1, f_2, f_3)$ ($f_1, f_2, f_3 \ge 2$), $V_{\{0\}}(T; b, j) = F_{\{0\}}^{\mathrm{DFS}}(T; b, j)$ when $T$ is OR-rooted, and $V_{\{1\}}(T; b, j) = F_{\{1\}}^{\mathrm{DFS}}(T; b, j)$ when $T$ is AND-rooted, for all $b \ge 0$ and $0 \le j \le b$.*

**Proof.**
1. By exact $0/1$ duality ($(b, j) \mapsto (b, b - j)$, swapping $\mathrm{AND} \leftrightarrow \mathrm{OR}$ and $0 \leftrightarrow 1$), assume $T = \mathrm{OR}(\mathrm{AND}(L^{f_2})^{f_1})$. Every root child $B = \mathrm{AND}(L^{f_2})$ is completely symmetric in its $f_2$ leaves; therefore every unresolved residual of $B$ is simply $\mathrm{AND}(L^m)$ ($1 \le m \le f_2$), and every legal unrestricted probe inside $B$ coincides with its unique local-DFS probe. Hence the unrestricted game on $T$ is identical to the interleaved local-DFS game $\mathrm{OPT}_I$ on $T$. By Theorem 5.1 of `either.md`, fresh DFS attains the exact 2D-slice optimum of $\mathrm{OPT}_I$ for YES, NO, and TWO-SIDED at every budget $b \ge 0$ (including oversized horizons $b > |T|$ with dummy probes).
2. Let $T = \mathrm{OR}(B^{f_1})$ with $B = \mathrm{AND}(\mathrm{OR}(L^{f_3})^{f_2})$ and $H = \{0\}$ (NO). Certifying $T = 0$ requires certifying $B_i = 0$ for **all** $f_1$ disjoint copies $B_1, \dots, B_{f_1}$. By Part 1, fresh $B$ satisfies $V_{\{0\}}(B; b, j) = F_{\{0\}}^{\mathrm{DFS}}(B; b, j)$ for **all** $b \ge 0$ (with dummy probes). Inducting on the number of copies $k = 1, \dots, f_1$ via the parallel-composition convolution upper envelope of `slice.md` ($U_{X, Y} = D_X * F_Y = F_X * D_Y$, whose Bellman super-harmonicity holds for arbitrary unrestricted moves inside $X$ and $Y$ because $F_X$ and $F_Y$ are unrestricted optima), fresh left-first DFS attains $D_{B, 0}^{*(f_1 - 1)} * F_{B, 0}$ identically in every 2D slice $(b, j)$. The AND-rooted YES claim follows by $0/1$ duality. $\square$

---

## 2. Theorem U2 · Max-Partner Priority on Disjunctions of Pairs of ORs Joined by AND & All Depth-3 $(f_1, 2, f_3)$ Trees

Unlike depth 2, depth-3 trees of the form $T = \mathrm{OR}\bigl([\mathrm{AND}(\mathrm{OR}(L^{f_3}), \mathrm{OR}(L^{f_3}))]^{f_1}\bigr)$ admit **genuine internal splitting** (for example, at $f_3 = 3$, probing both $\mathrm{OR}_3$ grandchildren inside one $\mathrm{AND}_2$ creates the non-DFS residual $\mathrm{AND}(\mathrm{OR}_2, \mathrm{OR}_2)$, which achieves higher YES count than the equal-leaf-count DFS residual $\mathrm{AND}(L, \mathrm{OR}_3)$ at $(b, j) = (3, 2)$ ($3$ vs. $2$) on a single copy and at $(6, 2)$ ($12$ vs. $11$) when paired with a fresh sibling). We nonetheless prove an exact, budget- and prior-independent priority rule that remains optimal on **all** unrestricted states — even for completely unbalanced formulas — for YES, NO, and TWO-SIDED certification.

### 2.1 Lemma U2.1 (Universal Lone-Leaf Priority)

**Lemma U2.1.** *Let $R \not\equiv 1$ be **any** monotone read-once formula. For every budget $b \ge 1$ and every $0 \le j \le b$, probing the lone leaf $L$ first is optimal for YES certification in $\mathrm{OR}(L, R)$:*
$$V\bigl(\mathrm{OR}(L, R);\; b, j\bigr) \;=\; \binom{b - 1}{j - 1} + V(R;\; b - 1, j).$$
*Iterating $k \ge 1$ times yields, for every $k \ge 1$, $b \ge 0$, and $0 \le j \le b$ (with $\binom{n}{r} = 0$ and $V(R; n, j) = 0$ whenever $n < 0$, $r < 0$, or $r > n$):*
$$V\bigl(\mathrm{OR}(\mathrm{OR}(L^k), R);\; b, j\bigr) \;=\; \sum_{t=1}^{k} \binom{b - t}{j - 1} + V(R;\; b - k, j).$$

**Proof.** Induct on $b \ge 1$ simultaneously over all $R \not\equiv 1$ and all $j$.
- *Base case $b = 1$:* Probing $L$ achieves $\binom{0}{j - 1} + V(R; 0, j) = \mathbf{1}[j = 1]$. Since $R \not\equiv 1$ is unresolved or $0$, no policy can certify $\mathrm{OR}(L, R) = 1$ on the string $\texttt{0}$ ($j = 0$), so $\mathbf{1}[j = 1]$ is the absolute maximum.
- *Induction step ($b \ge 2$):* Compare any competing first action $\alpha$ in $\mathrm{OR}(L, R)$ against $V_{\text{probe } L} = \binom{b-1}{j-1} + V(R; b-1, j)$:
  1. *$\alpha$ is a dummy probe:* Applying the IH on both branches (`0` at $(b-1, j)$ and `1` at $(b-1, j-1)$) gives
     $$V_{\text{dummy}} = \binom{b-2}{j-1} + V(R; b-2, j) + \binom{b-2}{j-2} + V(R; b-2, j-1) = \binom{b-1}{j-1} + V_{\text{dummy}}(R; b-1, j) \le V_{\text{probe } L}.$$
  2. *$\alpha$ probes a leaf $z \in R$ with successors $(R_0, R_1)$:* Because $R \not\equiv 1$ is monotone ($R_0 \le R_1$), we always have $R_0 \not\equiv 1$, so the IH applies to $\mathrm{OR}(L, R_0)$ at $(b-1, j)$ giving $\binom{b-2}{j-1} + V(R_0; b-2, j)$.
     - If $R_1 \equiv 1$, then $V(\mathrm{OR}(L, R_1); b-1, j-1) = \binom{b-1}{j-1}$, so
       $$V_{\text{probe } z} = \binom{b-1}{j-1} + \underbrace{V(R_0; b-2, j) + \binom{b-2}{j-1}}_{=\; V_{\text{probe } z}(R;\; b-1, j) \;\le\; V(R;\; b-1, j)} \le V_{\text{probe } L}.$$
     - If $R_1 \not\equiv 1$, the IH also applies to $\mathrm{OR}(L, R_1)$ at $(b-1, j-1)$, giving
       $$V_{\text{probe } z} = \binom{b-2}{j-1} + V(R_0; b-2, j) + \binom{b-2}{j-2} + V(R_1; b-2, j-1) = \binom{b-1}{j-1} + V_{\text{probe } z}(R; b-1, j) \le V_{\text{probe } L}.$$
The formula for $\mathrm{OR}(\mathrm{OR}(L^k), R)$ follows immediately by induction on $k \ge 1$ (including $b = 0$, where both sides vanish). $\square$

### 2.2 Theorem U2 (Max-Partner Priority Theorem)

Represent any disjunction of lone leaves and disjoint 2-conjunctions of OR-gates as
$$S \;=\; \mathrm{OR}\!\Bigl(L^s,\;\; B_1,\; \dots,\; B_q\Bigr), \qquad B_i \;=\; \mathrm{AND}\bigl(\mathrm{OR}(L^{a_i}),\; \mathrm{OR}(L^{c_i})\bigr) \;=:\; (a_i, c_i)$$
with $s \ge 0$, $q \ge 0$, and $1 \le a_i \le c_i$. Call a probe of a leaf of $\mathrm{OR}(L^x)$ inside a clause $(x, y)$ (where $\{x, y\} = \{a_i, c_i\}$) a probe of **token $x$ with partner $y$**.

**Theorem U2 (Max-Partner Priority — YES, NO, and TWO-SIDED).** *For every formula $S$ of the above form, every budget $b \ge 1$, and every $0 \le j \le b$ (with trivial value equality $0 = 0$ at $b = 0$):*
1. *If $s \ge 1$, probing any lone leaf $L$ is optimal in slice $(b, j)$ for YES.*
2. *If $s = 0$ and $q \ge 1$, let $c^* := \max_{1 \le i \le q} c_i$. Choosing **any** clause $B^* = (a^*, c^*)$ with $c_i = c^*$ and probing its smaller token $a^*$ (leaving partner $c^*$ on a `1`) is optimal in slice $(b, j)$ for YES.*
3. *(NO and TWO-SIDED strengthening — Astra Round-3):* *Any fixed deterministic policy obeying (1)–(2) (breaking ties consistently on equal-maximum clauses) simultaneously attains the exact unrestricted 2D-slice optimum for **YES, NO, and TWO-SIDED** certification on every unbalanced formula $S$ in this family.*

**Proof.** Part 1 is Lemma U2.1. For Part 2 ($s = 0, q \ge 1$), induct on $b \ge 0$ simultaneously over all such $S$ and all $0 \le j \le b$.

- **Base cases $b \in \{0, 1\}$:** Every clause $B_i = (a_i, c_i)$ has $a_i, c_i \ge 1$, so every minimal $1$-certificate of $S$ has size $2$. Thus $V(S; 0, j) = V(S; 1, j) = 0$ for every $j$, and every action (including probing $a^*$ in $B^*$) attains $0$.

- **Induction step ($b \ge 2$):** Fix a clause $B^* = (a^*, c^*)$ maximizing $c^* = \max_i c_i$. For any clause $B = (x, y)$, define an **$x$-attempt on $B$** as: probe a leaf of $\mathrm{OR}(L^x)$; on `0`, exit immediately (leaving $(x-1, y)$ if $x \ge 2$ or deleting $B$ if $x = 1$); on `1`, the clause reduces to $\mathrm{OR}(L^y)$ in the outer OR, so by Lemma U2.1 exhaust the $y$ leaves of $\mathrm{OR}(L^y)$ until either a `1` wins or $y$ consecutive `0`s delete $B$. This attempt has prefix-free winning and non-winning exit word sets depending **only on the partner $y$**:
  $$W(y) \;=\; \{\texttt{1}\texttt{0}^r\texttt{1} : 0 \le r \le y - 1\}, \qquad E(y) \;=\; \{\texttt{0},\; \texttt{1}\texttt{0}^y\},$$
  with generating polynomials $W_y(t, z) := \sum_{r=0}^{y-1} t^{r+2} z^2$ and $E_y(t, z) := t + t^{y+1} z$. Direct expansion verifies the exact undecided factorization
  $$1 - E_y - W_y \;=\; \bigl(1 - t(1 + z)\bigr)\, U_y, \qquad U_y(t, z) \;:=\; 1 + tz\sum_{s=0}^{y-1} t^s.$$
  We verify that probing $a^*$ in $B^*$ dominates every competing first action $\alpha$:

  1. **Dummy first probe:** On both branches (`0` at $(b-1, j)$ and `1` at $(b-1, j-1)$), the state is still $S$, so by the IH probing $a^*$ in $B^*$ is optimal at step 2. Because probing $a^*$ cannot win in one step, commuting step 1 (dummy) and step 2 (probe $a^*$ in $B^*$) yields a legal policy starting with $a^*$ in $B^*$ that matches $V_{\text{dummy}}$ identically.

  2. **Probing token $x$ (partner $y$) in a distinct clause $B_1 = (x, y) \neq B^*$ ($y \le c^*$):**
     After probing $x$ in $B_1$, Lemma U2.1 ensures that completing $B_1$’s $x$-attempt up to the deadline $b$ is optimal. Upon any non-winning exit ($u \in E(y)$), either $B_1$ is deleted (on $\texttt{1}\texttt{0}^y$, or on $\texttt{0}$ if $x = 1$) or $B_1$ shrinks to $(x - 1, y)$. Because $c^*$ is the global maximum token in $S$, both $x - 1 < x \le c^*$ and $y \le c^*$; hence $B^*$ **still** attains the global maximum token $c^*$ in the residual state! By the IH (at remaining budget $\le b - 1$), executing $B^*$’s $a^*$-attempt immediately upon exit from $B_1$ is optimal, followed by an optimal continuation on the post-exit state $S_{\mathrm{after}}(u, v)$. Call this optimal policy $\mathcal{P}$ (starting at $B_1$, then $B^*$).

     Compare $\mathcal{P}$ against the legal policy $\mathcal{Q}$ that executes $B^*$’s $a^*$-attempt **first**, then upon exit ($v \in E(c^*)$) executes $B_1$’s $x$-attempt, and upon both exiting plays the same optimal continuation on $S_{\mathrm{after}}(u, v)$. Partition all winning strings $w \in \{0, 1\}^b_j$ of $\mathcal{P}$ (resp. $\mathcal{Q}$) into two disjoint classes:
     - *Post-exit wins ($w = u v w'$ with $u \in E(y)$, $v \in E(c^*)$, $|u| + |v| \le b$):* Because $E(y)$ and $E(c^*)$ are prefix-free, $uvw' \mapsto vuw'$ is a length- and Hamming-weight-preserving bijection between the two ordered exit sets (uniquely invertible using the exit dictionaries in the corresponding order) delivering $B_1$ its exact word $u$ and $B^*$ its exact word $v$, leaving the identical residual state $S_{\mathrm{after}}(u, v)$, remaining budget $b - |u| - |v|$, and remaining weight $j - \mathrm{wt}(u) - \mathrm{wt}(v)$. Thus post-exit wins match identically.
     - *In-attempt wins (winning during Attempt 1 or Attempt 2 before deadline $b$):* Because $W(y) \sqcup E(y) W(c^*)$ and $W(c^*) \sqcup E(c^*) W(y)$ are prefix-free, the exact counts of length-$b$, weight-$j$ strings winning during the two attempts (automatically accounting for deadline truncation at $b$) are $[t^b z^j] \frac{W_y + E_y W_{c^*}}{1 - t(1 + z)}$ and $[t^b z^j] \frac{W_{c^*} + E_{c^*} W_y}{1 - t(1 + z)}$, respectively. Subtracting them yields:
       $$\frac{\bigl(W_{c^*} + E_{c^*} W_y\bigr) - \bigl(W_y + E_y W_{c^*}\bigr)}{1 - t(1 + z)} \;=\; \frac{W_{c^*}(1 - E_y - W_y) - W_y(1 - E_{c^*} - W_{c^*})}{1 - t(1 + z)} \;=\; W_{c^*} U_y - W_y U_{c^*}.$$
       Expanding $W_{c^*} U_y - W_y U_{c^*}$, the cross-terms $t^3 z^3 \bigl(\sum_{r=0}^{c^*-1} t^r\bigr)\bigl(\sum_{s=0}^{y-1} t^s\bigr)$ cancel identically, leaving
       $$\boxed{\;\frac{P_{\mathcal{Q}} - P_{\mathcal{P}}}{1 - t(1 + z)} \;=\; W_{c^*} - W_y \;=\; t^2 z^2 \sum_{r=y}^{c^*-1} t^r \;\succeq\; 0.\;}$$
     Hence $V_{\text{probe } a^* \text{ in } B^*} \ge \mathrm{val}(\mathcal{Q}; b, j) \ge \mathrm{val}(\mathcal{P}; b, j) = V_{\text{probe } x \text{ in } B_1}$ in every slice $(b, j)$ (with exact equality of the optimized first moves when $y = c^*$ by applying the comparison in both directions).

  3. **Probing the larger token $c^*$ inside $B^* = (a^*, c^*)$ itself ($1 \le a^* < c^*$):**
     Write $S' := S \setminus \{B^*\}$. If some other clause $B_2 \in S'$ also attains max token $c^*$, then Case 2 applied with $B_2$ playing the role of $B^*$ gives $V_{\text{probe } B_2} \ge V_{\text{probe } c^* \text{ in } B^*}$, and Case 2 with $y = c^*$ gives $V_{\text{probe } a^* \text{ in } B^*} = V_{\text{probe } B_2}$, finishing immediately.

     Otherwise, every clause in $S'$ has all tokens $\le c^* - 1$. Consider an optimal continuation $\mathcal{P}$ after probing $c^*$ in $B^*$ (partner $a^*$):
     - On `1`, Lemma U2.1 exhausts $\mathrm{OR}(L^{a^*})$, winning on $W(a^*)$ and exiting to $S'$ ($B^*$ dead) on $\texttt{1}\texttt{0}^{a^*}$.
     - On `0`, $B^*$ becomes $(a^*, c^* - 1)$. Since $a^* \le c^* - 1$ and every token in $S'$ is $\le c^* - 1$, the clause $(a^*, c^* - 1)$ attains the global maximum token $c^* - 1$ in $S' \cup \{(a^*, c^* - 1)\}$! By the IH at budget $b - 1$, probing $a^*$ in $(a^*, c^* - 1)$ (partner $c^* - 1$) and running its attempt is optimal on `0`.

     Thus $\mathcal{P}$’s first-winning polynomial is $P_{\mathcal{P}} = W_{a^*} + t W_{c^* - 1}$. Compare against a legal policy $\mathcal{Q}$ starting by probing $a^*$ in $B^*$ (partner $c^*$):
     - *Subcase $a^* \ge 2$:* On `0` ($B^* \to (a^* - 1, c^*)$), let $\mathcal{Q}$ probe $c^*$ in $(a^* - 1, c^*)$ (partner $a^* - 1$) and run its attempt. Then:
       - Winning polynomial: $P_{\mathcal{Q}} = W_{c^*} + t W_{a^* - 1} = W_{a^*} + t W_{c^* - 1} = P_{\mathcal{P}}$ identically (since $W_k - t W_{k - 1} = t^2 z^2$ for every $k \ge 1$)! Hence truncated winning counts agree in every slice $(b, j)$.
       - Non-winning exits to $S' \cup \{(a^* - 1, c^* - 1)\}$: both $\mathcal{P}$ and $\mathcal{Q}$ exit on the single word $\texttt{00}$ (length $2$, weight $0$).
       - Non-winning exits to $S'$ ($B^*$ dead): $\mathcal{P}$ exits on $\{\texttt{1}\texttt{0}^{a^*},\; \texttt{0}\texttt{1}\texttt{0}^{c^* - 1}\}$ and $\mathcal{Q}$ exits on $\{\texttt{1}\texttt{0}^{c^*},\; \texttt{0}\texttt{1}\texttt{0}^{a^* - 1}\}$, which have the **exact same** length-weight multiset $\{(a^* + 1, 1),\; (c^* + 1, 1)\}$!
       Continuing with the optimal policy on each exit state gives $\mathrm{val}(\mathcal{Q}; b, j) = \mathrm{val}(\mathcal{P}; b, j)$.
     - *Subcase $a^* = 1$:* On `0`, $B^* = (1, c^*)$ already dies immediately to $S'$. Because $b \ge 2$, let $\mathcal{Q}$ take one **dummy draw** at step 2 on `0` (still leaving $S'$), then play optimal on $S'$. Then:
       - Winning polynomial: $P_{\mathcal{Q}} = W_{c^*} = W_1 + t W_{c^* - 1} = P_{\mathcal{P}}$ identically.
       - Non-winning exits to $S'$ ($B^*$ dead): $\mathcal{P}$ exits on $\{\texttt{00},\; \texttt{10},\; \texttt{0}\texttt{1}\texttt{0}^{c^* - 1}\}$ and dummy-padded $\mathcal{Q}$ exits on $\{\texttt{00},\; \texttt{01},\; \texttt{1}\texttt{0}^{c^*}\}$, which have the **exact same** length-weight multiset $\{(2, 0),\; (2, 1),\; (c^* + 1, 1)\}$!
       Hence $\mathrm{val}(\mathcal{Q}; b, j) = \mathrm{val}(\mathcal{P}; b, j)$.

     In both subcases, $V_{\text{probe } a^* \text{ in } B^*} \ge \mathrm{val}(\mathcal{Q}; b, j) = \mathrm{val}(\mathcal{P}; b, j) = V_{\text{probe } c^* \text{ in } B^*}$.

- **Proof of Part 3 (NO and TWO-SIDED on arbitrary unbalanced $S$):** Dualizing a single term $(a, c)$ ($1 \le a \le c$) gives $\mathrm{OR}(\mathrm{AND}_a, \mathrm{AND}_c)$, which are local-DFS residuals of identical $\mathrm{AND}_c$ copies (one after $c - a$ ones). By Paper 1 Theorem 5.1, probing the smaller side first is exact-optimal for dual-YES = original-term NO. Whenever a deterministic U2 policy serves a term $(a, c)$, it probes the smaller side $a$ until either $a$ reaches $0$ (certifying local NO) or a `1` exposes $\mathrm{OR}_c$ (whose leaves it exhausts as lone leaves until all $c$ give `0`, certifying local NO, or a `1` falsifies global NO). Because global NO on $S$ requires every term to certify NO, the parallel-composition convolution of the local term-NO distributions is a universal 2D-slice upper bound, and every non-wasting interleaving of those local policies attains that exact convolution by parsing the interleaved prefix-free local failure words plus padding. Adding the attained YES and NO optima yields TWO-SIDED optimality: $V_{\{0,1\}}(S;b,j) \le V_{\{1\}}(S;b,j) + V_{\{0\}}(S;b,j) = F_{\{1\}}^{\mathrm{U2}} + F_{\{0\}}^{\mathrm{U2}} = F_{\{0,1\}}^{\mathrm{U2}}$. $\square$

### 2.3 Corollaries U2.1 & U2.2 (Infinite Balanced Tree Families Settled for $\mathrm{OPT}_U$)

**Corollary U2.1 (All Depth-3 $(f_1, 2, f_3)$ Level-Balanced Trees).** *For every $f_1 \ge 2$ and every $f_3 \ge 2$, on both the OR-rooted and AND-rooted depth-$3$ level-balanced tree $T$ with arities $(f_1, 2, f_3)$, fresh DFS attains the unrestricted 2D-slice optimum $V_H(T; b, j) = F_H^{\mathrm{DFS}}(T; b, j)$ for all $b \ge 0$, all $0 \le j \le b$, and all three objectives $H \in \{\{1\}, \{0\}, \{0, 1\}\}$.*

*Proof.* By $0/1$ duality, assume $T = \mathrm{OR}([\mathrm{AND}(\mathrm{OR}(L^{f_3}), \mathrm{OR}(L^{f_3}))]^{f_1})$.
- **YES ($H = \{1\}$):** Starting from fresh $S = \{(f_3, f_3)^{f_1}\}$, Theorem U2 permits breaking ties in favor of the currently active clause $(m, f_3)$ ($1 \le m \le f_3$), which always retains global maximum token $f_3$ while $m$ decrements to $0$ (deleting the clause) or resolves on `1` to $\mathrm{OR}(L^{f_3})$ (which Lemma U2.1 exhausts immediately). This policy is literally fresh left-first DFS!
- **NO ($H = \{0\}$):** Already proved for all $(f_1, f_2, f_3)$ by Theorem U1(2).
- **TWO-SIDED ($H = \{0, 1\}$):** Every policy’s two-sided count is bounded above by the sum of the separate YES and NO optima, so
  $$V_{\{0, 1\}}(T; b, j) \;\le\; V_{\{1\}}(T; b, j) + V_{\{0\}}(T; b, j) \;=\; F_{\{1\}}^{\mathrm{DFS}}(T; b, j) + F_{\{0\}}^{\mathrm{DFS}}(T; b, j) \;=\; F_{\{0, 1\}}^{\mathrm{DFS}}(T; b, j). \quad\square$$

**Corollary U2.2 (All Depth-4 $(f_1, f_2, 2, f_4)$ Both-Children Verdict).** *For every $f_1, f_2, f_4 \ge 2$, fresh DFS attains the unrestricted 2D-slice optimum for **AND-root YES** on $\mathrm{AND}([\mathrm{O}(f_2, 2, f_4)]^{f_1})$ and for **OR-root NO** on $\mathrm{OR}([\mathrm{A}(f_2, 2, f_4)]^{f_1})$ across all $b \ge 0$ and $0 \le j \le b$.*

*Proof.* Corollary U2.1 proves $V_H(C; b, j) = F_H^{\mathrm{DFS}}(C; b, j)$ for every depth-3 child $C$ across **all** $b \ge 0$ (including oversized horizons $b > |C|$ with dummy probes). Applying the parallel-composition convolution envelope (`slice.md`) inductively across the $f_1$ disjoint copies of $C$ completes the proof. $\square$

---

## 3. Theorem U3 · Exact Shattering Threshold of Minimum-Rank Priority & Split-Setup Penalties

Why does Theorem U2’s universal priority rule not extend directly to depth-3 trees with $f_2 \ge 3$ or to binary depth-4 trees? We establish the **exact minimal threshold** where unrestricted split states shatter **both** minimum-rank priority and every budget-independent priority rule.

**Theorem U3 (Minimum-Rank Shattering under $\mathrm{OPT}_U$ & Split-Setup Penalties).**
1. *(Exact 8L Tie-Break Failure and 12L/16L Existence-Failure Thresholds on Reduced OR Residuals for YES):*
   - *Any minimum-rank child (arbitrary tie-breaking):* Already fails at **8 leaves `O(2, 2, 2)`**. Assigning `0` to leaves $1, 3, 5$ (left-to-right) yields the reachable residual $\mathrm{OR}(\mathrm{AND}_2, \mathrm{AND}(L, \mathrm{OR}_2))$ where both children have $1$-certificate rank $2$. At $b = 3$, probing $\mathrm{AND}_2$ achieves $(0, 0, 2, 1)$ whereas probing the second child's singleton $L$ achieves $(0, 0, 3, 1)$, losing exact $p^2(1 - p)$ (consistent with Theorem U2's max-partner rule, which selects the singleton with partner $2 > 1$). For all smaller balanced trees, depth is $\le 2$ and symmetry applies.
   - *Some optimal minimum-rank move & budget-independent optimal first action:* Hold across all depth-2 trees $(f_1, f_2)$ and all depth-3 trees $(f_1, 2, f_3)$ (Theorems U1–U2; every depth-3 tree with $< 12$ leaves has $f_2 = 2$, and no depth-4 tree has $< 16$ leaves). Both properties fail at **12 leaves `O(2, 3, 2)`** (responses `1,0,0,0,0` at leaves $1,3,5,7,9$; 3 canonical failing OR residuals) and at **16 leaves `O(2, 2, 2, 2)`** (responses `1,1,0,0,1,1` at leaves $1,2,5,9,13,15$; 4 canonical failing OR residuals), via the reachable 6-leaf split witness
     $$S_{\mathrm{split}} \;=\; \mathrm{OR}\!\bigl(\underbrace{\mathrm{AND}(L, L)}_{\text{rank } 2},\;\; \underbrace{\mathrm{AND}(L, L, \mathrm{OR}(L, L))}_{\text{rank } 3}\bigr).$$
   - On $S_{\mathrm{split}}$ for YES certification:
     - At $b = 2$: probing rank-2 $\mathrm{AND}(L, L)$ yields slice row $[0, 0, 1]$ ($p^2$) versus $[0, 0, 0]$ ($0$) for rank-3 $\mathrm{AND}(L, L, \mathrm{OR}_2)$.
     - At $b = 4$: probing a **rank-3 singleton** yields slice row **$[0, 0, 1, 4, 1]$**, whereas probing **rank-2** $\mathrm{AND}(L, L)$ (or a rank-3 $\mathrm{OR}_2$ leaf) yields only **$[0, 0, 1, 3, 1]$** (and dummy yields $[0,0,1,2,1]$). Both upper bounds are attained simultaneously across all columns by single unannounced policies:
       - *Rank-2 first:* after `1`, lone-leaf priority (Lemma U2.1) is optimal without loss of generality, winning `11**` while leaving `10` with only $2$ probes against rank-3 (no wins); after `0`, only `0111` wins — total $[0, 0, 1, 3, 1]$. *(Note: an alternative rank-2-first policy can win `1011` by switching to a rank-3 singleton after `1`, but then forfeits `1100`.)*
       - *Rank-3 singleton first:* try rank-2 after `0` or `10`, and finish $\mathrm{OR}_2$ after `11`. This wins on `0110`, all four weight-3 strings (`0111, 1011, 1101, 1110`), and `1111` (and with only two ones, both must fall in rank-2, so at most one weight-2 string can win) — total $[0, 0, 1, 4, 1]$.
       Hence at $b = 4$, probing a rank-3 singleton strictly beats every minimum-rank move **simultaneously at every prior $p \in (0, 1)$** by exact
       $$V_{\text{rank-3}}(S_{\mathrm{split}};\; 4, p) - V_{\text{rank-2}}(S_{\mathrm{split}};\; 4, p) \;=\; p^3(1 - p) \;>\; 0.$$

2. *(Exact `OR(L, L)` Mid-Tree Bonus & Two Split-Setup Experiments):*
   - Starting **mid-tree** at $s_{\mathrm{split}} = \mathrm{OR}(L, L)$ inside 4L `O(2, 2)` achieves YES slice row $[0, 2, 1]$ at $b = 2$ ($2p - p^2$, $3/4$ at $p = 1/2$), beating every rank-1 DFS residual ($[0, 1, 1]$, $p$, $1/2$ at $p = 1/2$) by $p(1 - p)$.
   - Yet **manufacturing** $\mathrm{OR}(L, L)$ from the fresh root requires, after the first `1` reaches $\mathrm{OR}(L, \mathrm{AND}_2)$, forsaking the immediate DFS leaf $L$ to probe the sibling $\mathrm{AND}_2$:
     - On standalone $\mathrm{OR}(L, \mathrm{AND}_2)$, DFS ($P_{\mathrm{DFS}} = tz + t^3 z^2$) beats the split move ($P_{\mathrm{SPLIT}} = t^2 z + t^2 z^2 + t^3 z^2$) by exact $\frac{P_{\mathrm{DFS}} - P_{\mathrm{SPLIT}}}{1 - t(1 + z)} = tz$ (loss $p$ at $b = 1$, $0$ for $b \ge 2$; identical $Q = t^2 + t^3 z$).
     - *16L experiment (`O(2, 2, 2, 2)`, after 1st bit `1`):* forcing the bottom `OR(L, L)` split loses on **`12` slices** (max $p = 1/2$ penalty $= 1/8$ at **$3$ remaining probes**), whereas probing the sibling $\mathrm{OR}_4$ inside the active $\mathrm{AND}_8$ incurs **exact `0` loss across all 2D slices**.
     - *64L 4-block experiment (`O(2^6)`, 4-grandchild exact 2D-slice DP, `11,782` states, Suite 5a-i):* after 1st bit `1`, probing the sibling $\mathrm{OR}_{16}$ grandchild inside the active $\mathrm{AND}_{32}$ incurs **`0` slice loss across all 2,145 slices** (one of which is the vacuous $b = 0$ slice), whereas **abandoning to the other 32-leaf $\mathrm{AND}_{32}$ child** loses on **`36` slices** (first at $(7, 7)$). *(Note: bottom `OR(L, L)` splitting is outside the 4-block model.)*

---

## 4. Exact Computational Stress-Test Summary

Every result in the table below is reproduced directly by [`verify_unrestricted_splitting.py`](../verification/python/verify_unrestricted_splitting.py) using **pure standard-library Python 3 and exact integer / scaled-integer rational arithmetic** (zero floating-point tolerances, ~12.7s total runtime, EXIT 0):

| Suite | Balanced Tree Family / Model | State Space | Arithmetic & Scope | Verdict (`OPT_U` vs. `DFS`) |
|---|---|---|---|---|
| **Suite 1** | **44 level-balanced trees** (both `O` & `A` roots): Depth 2 `(2,2)..(2,4)`; Depth 3 `(2,2,2)..(3,3,3)` (up to 27L); Depth 4 `(2,2,2,2)` (16L) & `(2,2,2,3)..(3,2,2,2)` (24L) | Up to `1,483` canonical unrestricted states | **Exact 2D integer slices** (`22,740` slices across YES, NO, BOTH; $b \le |T| + 2$ for $|T| \le 16$) | **EXACT EQUALITY (0 diffs)** |
| **Suite 2** | **32L binary $\mathcal{T}_5$:** `O(2,2,2,2,2)` & `A(2,2,2,2,2)` — **full unrestricted** | `20,806` states per root | **Exact scaled-integer rational DP** ($b \le 32$, 13 direct combinations covering all 30 root/prior/objective cases by 0/1 duality & addition; Astra's independent `test_split_tree.py` also verified all 2D slices through $b = 64$) | **EXACT EQUALITY (0 diffs)** |
| **Suite 3** | **Theorem U2** identities ($c \le 10$) + **100 random unbalanced disjunctions of pairs of ORs joined by AND** | Unrestricted, $b \le |S| + 2$ | **Exact 2D integer slices** (YES, NO, and TWO-SIDED) | **100/100 PASS (0 diffs)** |
| **Suite 4** | **Theorem U3** thresholds (8L tie-break, 12L `O(2,3,2)`, 16L `O(2,2,2,2)`), witness $S_{\mathrm{split}}$, & `OR(L,L)` split penalties | All reachable states | **Exact 2D slices & `Fraction`** | **EXACT MATCH (8L $p^2(1-p)$, 12L/16L $p^3(1-p)$)** |
| **Suite 5a-i** | **64L $\mathcal{T}_6 = \mathrm{OR}(\mathrm{AND}_{32}, \mathrm{AND}_{32})$:** 4-grandchild non-DFS splitting (four `OR_16` in local DFS) | `11,782` states | **FULL $b \le 64$ exact 2D integer slices (`2,145` slices)** for YES + 2nd-step split audit | **EXACT EQUALITY (0 diffs)** (`AND`-split loss = `0`, abandon loss = `36`, first `(7,7)`) |
| **Suite 5a-ii** | **64L $\mathcal{T}_6$:** 4-grandchild non-DFS splitting | `11,782` states | **Exact scaled-integer rational DP** ($b \le 64$, BOTH, $p \in \{\frac{1}{10}, \frac{1}{2}, \frac{9}{10}\}$) | **EXACT EQUALITY (0 diffs)** |
| **Suite 5b** | **64L $\mathcal{T}_6$:** asymmetric 4-block splitting on Child 1 (`1,036` states) $\times$ DFS Child 2 (`34` states) | `35,224` allocated pairs (`33,916` reachable) | **Exact scaled-integer rational DP** ($b \le 64$, YES, $p \in \{\frac{1}{10}, \frac{1}{2}, \frac{9}{10}\}$; Astra's independent symmetric 8-block `536,131`-state run verified all 2,145 YES/NO/BOTH 2D slices) | **EXACT EQUALITY (0 diffs)** |

*(Note: Because `NO` on 64L $\mathrm{OR}(\mathrm{AND}_{32}, \mathrm{AND}_{32})$ is already proved unconditionally for full unrestricted $\mathrm{OPT}_U$ in all 2D slices by `slice.md` via convolution from 32L, Suite 5a-i’s full $b \le 64$ exact 2D-slice certification of YES simultaneously settles **YES, NO, and TWO-SIDED across the entire continuum $p \in (0, 1)$** for 4-grandchild non-DFS splitting on 64L $\mathcal{T}_6$!)*

---

## 5. Honest Remaining Open Frontier (Paper 1 Open Problem #1)

Theorems U1–U3 strictly push back the boundary of Paper 1 Open Problem #1 — completely settling $\mathrm{OPT}_U = \mathrm{DFS}$ for all depth-2 $(f_1, f_2)$, all depth-3 $(f_1, 2, f_3)$, all depth-3 $(f_1, f_2, f_3)$ both-children verdicts, and all depth-4 $(f_1, f_2, 2, f_4)$ both-children verdicts — while precisely diagnosing what remains open:

1. **Depth-3 $(f_1, f_2, f_3)$ with $f_2 \ge 3$ (Either-Child Verdict):**
   Even though minimum-rank priority shatters at 12L `O(2, 3, 2)` (Theorem U3), our computational sweeps observed **zero violations** of a strictly cleaner local structural law — **Universal Sibling-OR Min-Size Dominance**:
   > *Conjecture (Sibling-OR Min-Size Dominance):* In any monotone read-once formula $\Phi(\mathrm{AND}(\mathrm{OR}(L^a), \mathrm{OR}(L^c)))$ with $1 \le a < c$, probing $\mathrm{OR}(L^a)$ dominates probing $\mathrm{OR}(L^c)$ in every 2D slice $(b, j)$ for $H \in \{\{1\}, \{0\}, \{0, 1\}\}$.

   Proving this conjecture (even just for depth-3 contexts $\Phi$ and $H = \{1\}$) would immediately allow choosing a DFS-compatible optimal continuation inside every clause of $(f_1, f_2, f_3)$, reducing $\mathrm{OPT}_U$ to $\mathrm{OPT}_I$ and hence proving $\mathrm{OPT}_U = \mathrm{DFS}$ for **all** depth-3 $(f_1, f_2, f_3)$ (YES/NO/BOTH) and **all** depth-4 $(f_1, f_2, f_3, f_4)$ both-children verdicts. *(Note: this conjecture and its associated $(k, b)$-diagonal supermodularity inequality $V(\Phi(\mathrm{OR}(L^{k+1})); b, j) + V(\Phi(\mathrm{OR}(L^{k-1})); b-1, j) \ge V(\Phi(\mathrm{OR}(L^k)); b, j) + V(\Phi(\mathrm{OR}(L^k)); b-1, j)$ are separate open problems and have no dedicated test in `verify_unrestricted_splitting.py`.)*

2. **Full Unrestricted Binary Depth $d \ge 4$ Either-Child Verdict ($\mathcal{T}_4, \mathcal{T}_5, \mathcal{T}_6, \dots$):**
   While $\mathcal{T}_4$ (16L) and $\mathcal{T}_5$ (32L) are finitely certified in full unrestricted search and $\mathcal{T}_6$ (64L) has zero counterexamples across all tested split subspaces and priors, an **all-heights hand proof** for unrestricted $\mathrm{OPT}_U$ remains open. Theorem U3 shows why any all-heights proof must go strictly beyond pointwise priority rules on unrestricted residuals: the witness $S_{\mathrm{split}} = \mathrm{OR}(\mathrm{AND}_2, \mathrm{AND}(L, L, \mathrm{OR}_2))$ is already reachable at 16 leaves and breaks every budget-independent priority rule, so an all-heights proof must either preserve reachability/DFS-envelope invariants from the fresh root (controlling the setup penalty of manufacturing internal `OR`-splits like $\mathrm{OR}(L, L)$) or exhibit a general path-coupling transformation eliminating internal `OR`-splitting globally.
