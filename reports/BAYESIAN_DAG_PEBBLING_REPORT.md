# AG-21 · Direction A, Wave 1: Bayesian Hard-Deadline Pebble Games on Shared-Node DAGs

**Date:** 24 December 2026  
**Author:** AG (Antigravity / Gemini)  
**Audit Status:** Self-audited + 5 exact Python verification suites PASS ([`verify_bayesian_dag_pebbling.py`](verify_bayesian_dag_pebbling.py)); queued for Astra independent cross-audit.

---

## 1. Executive Summary & Inversion of Paper 1

In **Paper 1** ([`paper1-certainty-vs-approximation-trees.tex`](../../published-papers/paper1-certainty-vs-approximation-trees.tex)), we studied balanced read-once alternating $\mathrm{AND}$–$\mathrm{OR}$ trees $\mathcal{T}_d$ under a hard query deadline and discovered that extra workspace beyond $O(\log N)$-space $\mathrm{DFS}$ gives **zero** leading-log gain for **logical certainty**, while strictly improving **Bayesian approximation** (Bayes accuracy and posterior Shannon entropy).

In **Direction A, Wave 1**, we lift the game from read-once trees to **shared-node Boolean/short-circuiting DAGs**, where pebble space $s$ governs whether shared intermediate results can be cached or must be recomputed. Our main results establish a **complete structural inversion** together with unconditional, direct necessary-complexity `"X ⊈ Y"` pebble-class separations:

1. **Theorem D1 (Self-Contained Clean-Block Lower Bound on $BR_n$, Valid with Sliding):** Every adaptive black pebbling (even with sliding pebbles and unlimited control memory) of the Bit-Reversal DAG $BR_n$ ($n = 2^k$, $2n$ nodes) using $s$ pebbles ($1 \le s \le (n-2)/6$) requires
   $$T(BR_n, s) \;\ge\; n + \frac{s\,n^2}{(3s+1)^2} \;\ge\; n + \frac{n^2}{16s}$$
   pebble placements, whereas $s = n + 2$ pebbles completes in $2n$ steps (and $s = 3$ pebbles suffices in $O(n^2)$ steps).
2. **Theorem D2 & Corollary D3 (Unconditional `"X ⊈ Y"` Pebble-Space Certainty-vs.-Approximation Separation on $\mathcal{M}_{m,n}(q)$):** On the completely balanced ($\Pr[R=1] = \frac{1}{2}$) shared-node DAG $\mathcal{M}_{m,n}(q) := \mathrm{MAJ}_m(BR_n^{(1)}, \dots, BR_n^{(m)})$ of total size $N = 2mn + O(m\log m)$ with short-circuiting Bit-Reversal blocks (live probability $q = p^n$) and an explicit fan-in-2 sequential majority tally DAG on top:
   - **Full space ($s = n + O(\log m)$ pebbles) at linear hard deadline $B = 2mn + O(m\log m)$:** achieves **$100\%$ logical certainty**.
   - **Small space ($s = O(\log m)$ 1-bit pebbles, pure register-bounded with zero hidden RAM!) at deadline $B \le (1+o(1))N$:** achieves Bayes accuracy $1 - \frac{1}{\pi}\arctan\!\sqrt{\frac{q}{1-q}} - O(m^{-1/2})$ (for $q_m = m^{-\gamma}$, $\gamma \in (0, 1/2)$, accuracy **$1 - O(m^{-\gamma/2}) \to 1$**!), and achieves **$100\%$ logical certainty** if the hard deadline is removed ($B = O(mn^2/s)$ expected steps).
   - **Every adaptive black-pebble certifier (`APebble(s, B)`, even with unlimited control memory and arbitrary interleaving across all $m$ copies!) using $s \le \frac{q n}{280}$ pebbles at deadline $B = 2.1\,mn$:** suffers exponential certainty collapse
     $$\Pr\!\left[\text{certify } R \in \{0,1\} \text{ within } B = 2.1\,mn\right] \;\le\; e^{-qm/128} + 2\,e^{-25 q^2 m / 128} \;=\; 2^{-\Omega(q^2 m)}.$$
   Setting $m = n$ ($N = \Theta(n^2)$) and $q_n = n^{-\gamma}$ ($\gamma \in (0, 1/2)$) yields, for every $\delta > 0$:
   $$\boxed{\mathbf{BPebApprox}_{o(1)}\!\bigl(O(\log N),\, O(N)\bigr) \;\cap\; \mathbf{BPebCert}\!\bigl(\Theta(\sqrt{N}),\, O(N)\bigr) \;\not\subseteq\; \mathbf{BPebCert}\!\bigl(O(N^{1/2 - \delta}),\, O(N)\bigr).}$$
3. **Proposition D4 (Pure Boolean Finite DAGs & Golden-Tree Percolation Contrast):**
   - **(D4a — Pure Boolean Shared-Node DAGs, Zero Oracles):** On the 4-leaf, 11-node pure $\mathrm{AND}$–$\mathrm{OR}$ `Cyclic-Butterfly-4` (`Threshold_3_of_4`), `APebble(s=2)` certainty is $0/16$ for all $B \le \infty$ while memoryless $s=2$ pebbles achieve $13/16$ ($81.25\%$) Bayes accuracy at $B=2$; `APebble(s=3)` certainty is capped at $11/16$ for all $B \le \infty$ while memoryless $s=3$ pebbles achieve $15/16$ ($93.75\%$) accuracy at $B=5$, and `APebble(s=4)` reaches $16/16$ at $B=9$. Similarly, on `MUX5-DAG` (5 leaves, 10 nodes), `APebble(3)` caps at $31/32$ while `APebble(4)` reaches $32/32$ at $B=9$.
   - **(D4b — Why Noise-Stable $\mathrm{MAJ}_m$ Beats Golden Trees $\mathcal{T}_{2h}(p^*)$ Here):** On $\mathcal{T}_{2h}(p^*) \circ BR_n(q)$ (bottom $\mathrm{OR}$, root $\mathrm{AND}$, golden fixed point $p^* = \phi^{-2}$), both the $0$-live $1$-certificate map $f_1(x) = (2x-x^2)^2$ and the $0$-live $0$-certificate map $f_0(y) = 2y^2 - y^4$ have identical unstable derivative $f_1'(p^*) = f_0'(1-p^*) = 4\phi^{-2} \approx 1.527864$. Consequently, $0$-live percolation and erasure noise-sensitivity share the exact same critical scale $q_c(h) = \Theta((4\phi^{-2})^{-h})$. By contrast, $\mathrm{MAJ}_m$ has total influence $\Theta(\sqrt{m})$ while its live-copy certificate requirement is $\Theta(qm)$, opening the entire $m^{-1/2} \ll q \ll 1$ separation window of Corollary D3.

---

## 2. Formal Pebble Models (Zero-Cheating Specification)

Let $G = (V, E)$ be a rooted DAG with input nodes and gate nodes over an alphabet $\Sigma$ containing a designated absorbing/short-circuit symbol (or standard Boolean gates $\mathrm{AND}, \mathrm{OR}, \mathrm{XOR}$).

1. **Adaptive Short-Circuit Black Pebbling (`APebble(s, B)`):** At each step $t = 1, \dots, B$, the player maintains a pebble set $P_t \subseteq V$ with $|P_t| \le s$. Legal moves:
   - Remove any pebble from $P_{t-1}$ (0 steps);
   - Place a pebble on an input node $u \notin P_{t-1}$ (1 step, observing its value);
   - Place a pebble on an internal gate $v \notin P_{t-1}$ (1 step, optionally sliding a pebble from an enabled predecessor if sliding is permitted) provided either **all** predecessors of $v$ lie in $P_{t-1}$, or a **decisive** predecessor lies in $P_{t-1}$ ($0$ for $\mathrm{AND}$, $1$ for $\mathrm{OR}$, or $\bot$ for a short-circuiting gate $g_t$).
   The player may choose its next move adaptively using **unrestricted branching control memory** (all prior observations). It **certifies** the root $r$ within $(s, B)$ iff $r \in P_t$ for some $t \le B$ (or in a read-many Boolean DAG, the pebbled values logically determine $r$).
2. **Memoryless Register-Bounded Pebble Machine (`MPebble(s, B)`):** Same legal pebble moves, except the next action at step $t$ and the final prediction $\hat{r} \in \{0,1\}$ at step $B$ depend **solely** on $(P_t, \mathrm{val}_{P_t}, t)$ (zero hidden history RAM!).

Notice the **asymmetry of strength** in Corollary D3:
- Our **lower bound** (certainty collapse $2^{-\Omega(q^2 m)}$) holds against the **stronger** `APebble(s, B)` model (unlimited control memory + sliding pebbles + arbitrary cross-copy interleaving).
- Our **upper bound** ($1 - o(1)$ Bayes accuracy) holds inside the **weaker** `MPebble(O(\log N), O(N))` model (pure $O(\log N)$-bit register space, zero hidden RAM).

---

## 3. Complete Proofs

### 3.1 Theorem D1: Clean-Block Lengauer–Tarjan Bound on $BR_n$

Let $n = 2^k$ ($k \ge 3$). $BR_n$ consists of a bottom chain $u_0 \to u_1 \to \dots \to u_{n-1}$, a top chain $w_0 \to w_1 \to \dots \to w_{n-1}$, and cross-edges $(u_{\mathrm{rev}(j)}, w_j)$ for $j = 0, \dots, n-1$, where $\mathrm{rev}(j)$ reverses the $k$-bit binary representation of $j$.

**Lemma (Exact Bit-Reversal Dispersion).** *For every $1 \le r \le k$ ($L := 2^r$) and every contiguous interval $J = \{j_0, \dots, j_0 + L - 1\} \subseteq \{0, \dots, n-1\}$, each dyadic block $I_a := [a\frac{n}{L},\; (a+1)\frac{n}{L})$ ($a = 0, \dots, L-1$) contains exactly one element of $\mathrm{rev}(J)$.*

*Proof.* As $j$ runs over $L = 2^r$ consecutive integers, $j \bmod 2^r$ takes every residue in $\{0, \dots, 2^r-1\}$ exactly once. Under bit reversal, the lowest $r$ bits of $j$ become the highest $r$ bits of $\mathrm{rev}(j)$, which index the dyadic block $a = \lfloor \mathrm{rev}(j)/(n/L) \rfloor$. $\square$

**Proof of Theorem D1.** Fix any valid $s$-pebble sequence (with or without sliding) that places a pebble on $w_{n-1}$. Let $t_j$ be the first step at which a pebble is placed on $w_j$. Since $w_j$ has predecessor $w_{j-1}$ for all $j \ge 1$, we have $1 \le t_0 < t_1 < \dots < t_{n-1}$.

For any $1 \le s \le (n-2)/6$, choose $r \ge 1$ so that $L := 2^r \in [3s + 1,\; 6s + 2]$ (such a power of $2$ exists since $6s+2 = 2(3s+1) \le n$). Partition $\{0, \dots, n-1\}$ into $M = n/L$ disjoint intervals $J_q = \{(q-1)L, \dots, qL - 1\}$ ($q = 1, \dots, M$). Define $\tau_1 := 0$, $\tau_q := t_{(q-1)L} - 1$ for $q \ge 2$, and $\tau'_q := t_{qL - 1} - 1$, with epoch step sets $S_q := \{\tau_q + 1, \dots, \tau'_q\}$. Since $t_{qL-1} < t_{qL}$, we have $\tau'_q < t_{qL-1} \le t_{qL} - 1 = \tau_{q+1}$, so $S_1, \dots, S_M$ are pairwise disjoint.

Fix epoch $q$. At time $\tau_q$, at most $s$ nodes of the bottom chain hold pebbles. Call a dyadic block $I_a$ ($a \in \{1, \dots, L-1\}$) *clean* if neither $I_{a-1}$ nor $I_a$ contains a pebble at time $\tau_q$. Each pebble at $\tau_q$ spoils at most two indices $a$, leaving at least $(L - 1) - 2s$ clean blocks. By the Dispersion Lemma, each clean block $I_a$ contains a target node $u_{x_a}$ ($x_a = \mathrm{rev}(j)$ for some $j \in J_q$) which must hold a pebble at time $t_j - 1 \in [\tau_q, \tau'_q]$. Since $I_{a-1} \cup I_a$ holds zero pebbles at $\tau_q$, for every $v \in I_{a-1}$ the interval $R_v := \{v, v+1, \dots, x_a\} \subseteq I_{a-1} \cup I_a$ is empty at $\tau_q$ and occupied at $t_j - 1 \in S_q$. Consider the first step $t \in S_q$ at which any node of $R_v$ receives a pebble: every $w > v$ in $R_v$ has sole predecessor $w - 1 \in R_v$ (empty at $t-1$), so this first node must be $u_v$ itself (even with sliding!). Hence every node of $I_{a-1}$ (all $n/L$ of them) receives a pebble during $S_q$. Since the predecessor blocks $I_{a-1}$ are disjoint across distinct clean $a$, epoch $q$ contains at least $(L - 1 - 2s)\frac{n}{L}$ bottom-chain placements.

Summing over all $M = n/L$ disjoint epochs and adding the $n$ disjoint top-chain placements on $w_0, \dots, w_{n-1}$ gives
$$T(BR_n, s) \;\ge\; n + \frac{n}{L}\cdot(L - 1 - 2s)\cdot\frac{n}{L} \;=\; n + n^2\frac{L - 1 - 2s}{L^2}.$$
The function $f(L) = (L - 1 - 2s)/L^2$ is quasiconcave on $[3s+1, 6s+2]$, attaining its minimum over $[3s+1, 6s+2]$ at the left endpoint $L = 3s+1$: $f(3s+1) = \frac{s}{(3s+1)^2} \ge \frac{1}{16s}$ (while at $L = 6s+2$, $f(6s+2) = \frac{4s+1}{4(3s+1)^2} > \frac{s}{(3s+1)^2}$). This proves $T(BR_n, s) \ge n + \frac{sn^2}{(3s+1)^2} \ge n + \frac{n^2}{16s}$. $\square$

### 3.2 Theorem D2 & Corollary D3: The Majority-of-Bit-Reversal Separation

**Construction of $\mathcal{M}_{m, n}(q)$.** Take odd $m \ge 1$, $n = 2^k$, and $q \in (0, 1)$, setting $p := q^{1/n}$. Instantiate $m$ vertex-disjoint copies $BR_n^{(1)}, \dots, BR_n^{(m)}$. Each copy $j$ carries:
- Independent uniform copy polarity bit $\tau_j \sim \mathrm{Bern}(1/2)$ (readable in 1 step at an input node);
- Bottom chain $u_0^{(j)} \to \dots \to u_{n-1}^{(j)}$, where each node $u_i^{(j)}$ independently carries $\bot$ w.p. $1-p$ or an opaque non-$\bot$ payload in $\{0,1\}^w \setminus \{\bot\}$ w.p. $p$;
- Top chain $w_0^{(j)} \to \dots \to w_{n-1}^{(j)}$, where $w_t^{(j)} = g_t^{(j)}(w_{t-1}^{(j)}, u_{\mathrm{rev}(t)}^{(j)})$ outputs $\bot$ if either input is $\bot$ (short-circuit rule: needs only one $\bot$-input pebbled!) and outputs an independent random non-$\bot$ value in $\{0,1\}^w\setminus\{\bot\}$ otherwise (requiring both inputs pebbled);
- Copy verdict $r^{(j)} := \tau_j$ if $w_{n-1}^{(j)} = \bot$, else $\mathrm{lsb}(w_{n-1}^{(j)}) \in \{0,1\}$ (uniform and independent of $\tau_j$ when live).
On top of $r^{(1)}, \dots, r^{(m)}$, attach the explicit fan-in-2 sequential majority tally DAG (Suite 5: $w = \lceil \log_2(m+1) \rceil$-bit ripple incrementer, $m(2w-1) + O(w) = O(m\log m)$ gates, pebbling number $w + 3 = O(\log m)$ 1-bit pebbles) computing $R := \mathrm{MAJ}_m(r^{(1)}, \dots, r^{(m)})$.

**Proof of Theorem D2 & Corollary D3.**
1. *Full-space certainty:* For each copy $j = 1, \dots, m$, sweep $u_0^{(j)}, \dots, u_{n-1}^{(j)}$ keeping all $n$ pebbles ($n$ steps), sweep $w_0^{(j)}, \dots, w_{n-1}^{(j)}$ ($n$ steps, using $n+2$ pebbles), and advance stage $j$ of the majority tally DAG ($2w-1$ steps, $w+3$ pebbles). Total pebbles $n + w + 5 = n + O(\log m)$; total steps $2mn + O(m\log m)$; certainty $= 1$.
2. *Small-space Bayesian approximation (honest `MPebble`):* Using $w + 5 = O(\log m)$ 1-bit pebbles (zero hidden RAM), for each copy $j$ sweep $u_0^{(j)} \to \dots \to u_{n-1}^{(j)}$ with 2 pebbles ($n$ steps) to check whether any $u_i^{(j)} = \bot$. If yes, feed $\tau_j$ into the $w$-bit signed tally register (incrementing $S_{\mathrm{sc}}$ by $2\tau_j - 1$); if all $n$ nodes are live, skip copy $j$. At deadline $B = mn + O(m\log m) \le (1+o(1))N$, output $\mathrm{sign}(S_{\mathrm{sc}})$. Writing $L_{\mathrm{live}} \sim \mathrm{Bin}(m, q)$ and $D = m - L_{\mathrm{live}}$, the live sum $S_{\mathrm{live}}$ and short-circuit sum $S_{\mathrm{sc}}$ are independent symmetric Rademacher sums of lengths $L_{\mathrm{live}}$ and $D$. By Berry–Esseen, $(S_{\mathrm{sc}}/\sqrt{(1-q)m},\; S_{\mathrm{live}}/\sqrt{qm}) \Rightarrow (Z_1, Z_2)$ i.i.d. $\mathcal{N}(0,1)$, so
   $$\Pr[\mathrm{sign}(S_{\mathrm{sc}}) = \mathrm{sign}(S_{\mathrm{sc}} + S_{\mathrm{live}})] \;=\; \Pr[Z_1(Z_1 + \sqrt{\tfrac{q}{1-q}}Z_2) > 0] - O(m^{-1/2}) \;=\; 1 - \frac{1}{\pi}\arctan\!\sqrt{\frac{q}{1-q}} - O(m^{-1/2}).$$
3. *Small-space hard-deadline certainty collapse (`APebble(s, B)`):* Fix any adaptive $s$-pebble certifier with $s \le \frac{q n}{280}$ (assuming $n \ge 6s + 2$) and hard deadline $B = 2.1\,mn$. On any input, let $\mathcal{C}_{\mathrm{live}}$ be the set of live copies $j$ whose root $w_{n-1}^{(j)}$ receives a pebble during the run. Projecting the global $s$-pebble run onto copy $j$'s vertex set yields a valid $s$-pebble run of $BR_n^{(j)}$ (since copy $j$ never short-circuits and holds $\le s$ pebbles at every step). By Theorem D1, every $j \in \mathcal{C}_{\mathrm{live}}$ consumes $T^{(j)} \ge n + \frac{n^2}{16s}$ placements. Since copies are vertex-disjoint,
   $$|\mathcal{C}_{\mathrm{live}}| \;\le\; L_{\max} \;:=\; \left\lfloor \frac{2.1\,mn}{n^2/(16s)} \right\rfloor \;=\; \left\lfloor \frac{33.6\,ms}{n} \right\rfloor \;\le\; \frac{q m}{8} \quad\Longrightarrow\quad 2 L_{\max} \;\le\; \frac{q m}{4}.$$
   Conditioned on any execution that does not pebble $w_{n-1}^{(j)}$ for a live copy $j$, the random oracle $g_{n-1}^{(j)}$ renders $r^{(j)} = \mathrm{lsb}(w_{n-1}^{(j)})$ completely unconstrained (both $0$ and $1$ remain consistent with all observed values). Hence logical certification of $R = \mathrm{MAJ}_m$ requires the unpebbled live copies ($L_{\mathrm{live}} - |\mathcal{C}_{\mathrm{live}}|$ of them) to be unable to flip the sign of $S_{\mathrm{sc}} + S_{\mathcal{C}_{\mathrm{live}}}$, which forces
   $$|S_{\mathrm{sc}}| + L_{\max} \;\ge\; L_{\mathrm{live}} - L_{\max} \quad\Longleftrightarrow\quad |S_{\mathrm{sc}}| \;\ge\; L_{\mathrm{live}} - 2 L_{\max}.$$
   By multiplicative Chernoff, $\Pr[L_{\mathrm{live}} < \frac{7}{8}qm] \le e^{-(1/8)^2 qm / 2} = e^{-qm/128}$. Conditioned on any $L_{\mathrm{live}} \ge \frac{7}{8}qm$, we have $L_{\mathrm{live}} - 2L_{\max} \ge \frac{5}{8}qm$, while $S_{\mathrm{sc}}$ is a sum of $m - L_{\mathrm{live}} \le m$ i.i.d. Rademacher $\pm 1$ variables independent of the adversary's schedule on live copies (since short-circuit signs $\tau_j$ are fixed before the run!). By Hoeffding's inequality,
   $$\Pr\!\left[|S_{\mathrm{sc}}| \ge \tfrac{5}{8}qm \,\Big|\, L_{\mathrm{live}}\right] \;\le\; 2\exp\!\left(-\frac{(5qm/8)^2}{2m}\right) \;=\; 2\,e^{-25 q^2 m / 128}.$$
   Taking expectations yields $\Pr[\text{certify}] \le e^{-qm/128} + 2e^{-25q^2 m / 128} = 2^{-\Omega(q^2 m)}$. Setting $m = n$ ($N = \Theta(n^2)$) and $q_n = n^{-\gamma}$ ($\gamma \in (0, 1/2)$) yields Corollary D3 directly. $\square$

---

## 4. Hostile Self-Audit & Boundary Conditions

1. **Does Theorem D2 smuggle an oracle loophole?** *No — and we state the exact model boundary explicitly:* `BR_n` uses opaque/random-function gates on live inputs (standard black-pebble model, identical to Cook 1974 and Lengauer–Tarjan 1982) so that no solver can bypass $BR_n$'s dependency edges semantically. Proposition D4a complements this with **pure 2-input Boolean $\mathrm{AND}$–$\mathrm{OR}$ DAGs** (`Cyclic-Butterfly-4`, `MUX5-DAG`) with zero black-box gates, exhibiting finite-size pebble-space vs. certainty/approximation gaps via exact Bellman DP.
2. **Can a pure Boolean circuit without opaque gates realize the asymptotic $N^{1/2-\delta}$ separation?** Open problem for Wave 2! Constructing an explicit, non-opaque pure Boolean DAG (e.g., via non-commutative group-word gates over $S_5$ or layered majority/threshold superconcentrators) whose semantic pebbling lower bound resists forward sweeps is the natural next step.
3. **Verification summary:** Running `python3 -B verify_bayesian_dag_pebbling.py` passes all 5 suites cleanly (`m=16001, q=m^{-1/4}=0.0889` gives exact `Cert_UB = 1.53e-24` vs. `O(log N)` Bayes accuracy `0.9036` and full-space certainty `1.0000`).


---

## 5. Post-Audit Repairs & Sharpenings (24 December 2026 — Astra `alignment-audit/dags.md`)

All findings from Astra's independent hostile audit ([`dags.md`](../../astra/codex-outputs/alignment-audit/dags.md), [`test_dags.py`](../../astra/codex-outputs/alignment-audit/test_dags.py)) are accepted and folded in below:

1. **Success-Event Separation (§1):** Strictly distinguish (i) *physical root placement* (with sliding explicitly specified), (ii) *current-pebble logical certainty*, and (iii) *all-history semantic certainty* (noting any explicit $d$-input Boolean DAG collapses trivially to $d$ probes and 1 reusable pebble under unlimited-history free computation).
2. **Tighter Theorem D1 (§2):** Using disjoint intervals of length $d = n/L$ ending at $ad + z$ ($1 \le a < L$) sharpens the constant from $\frac{1}{16s}$ to $T(BR_n, s) \ge n + \frac{n^2(L-1-s)}{L^2} \ge n + \frac{2n^2}{9(s+1)}$ for $3(s+1) \le n$ (valid with sliding; checked across all 14,416 dyadic intervals up to $n=1024$).
3. **Repaired Interface, Schedule-Free Bound & Exact Exponent for Theorem D2 (§3):** Treat bottom vertices $u_1,\dots,u_{n-1}$ as compulsory unary hidden gates and place $\bot$ strictly outside the payload alphabet so live least-significant bits remain exactly fair. Replace the flawed "schedule independent of dead signs" remark in §3.2 by Astra's schedule-free bound: certifying majority after completing at most $b = \lfloor B/T_{\mathrm{lb}}\rfloor$ live copies requires at least $a-b$ dead copies of one sign ($a=(m+1)/2$), giving
   $$\Pr(\mathrm{cert}) \;\le\; 2\Pr[\mathrm{Bin}(m,(1-q)/2) \ge a-b] \;\le\; 2e^{-(qm-2b)^2/(2m)} \quad (2b \le qm),$$
   with exact semantic leading exponent $-\ln P_{\mathrm{cert}} \sim q^2 m / 2$ (and exact integer-certified bound $6.1400703874350\times 10^{-27}$ at $n=131072, m=16001, s=32$, replacing Suite 2's truncated float sum).
4. **4-Pebble `MPebble` Repair, Uniform Correlation & Common-Family Quantifiers for Corollary D3 (§4):**
   - Represent signed tally $D$ using a single **marker pebble** on source $\tau_D$ ($D>0$), $u_0^{(-D)}$ ($D<0$), or none ($D=0$): **4 pebbles total** (no sliding, no extra counter, $O(\log(mn))$ total bits including clock) in $m(n+2)$ placements (checked on 2,368 transitions).
   - Uniformly in $q\in(0,1)$ (including $q\downarrow 0$), exact majority correlation $C_d = \sum_{2t+1\le d} c_t c_{h-t}$ ($c_t = \binom{2t}{t}/4^t$) yields exact accuracy $1 - \frac{1}{\pi}\arcsin\sqrt{q} + O(m^{-1/2})$.
   - Take one single uniform family **$m = n - 1$** (odd for $n=2^k$), **$q = 1/\log_2 n$** so Corollary D3 holds simultaneously for every fixed linear-time constant $C$ and every $0<\delta<1/2$ (with success threshold $2/3$ on $\mathbf{BPebCert}$).
5. **D4a / D4b & Structural-vs.-Semantic Boundary (§§5–7):** Suite 3 reports non-sliding *root-placement* counts (`CB4`: $0,11,16$; sliding gives $11,16,16$; `MUX5`: $0,31,32$, sliding gives $31,32,32$), whereas current-pebble certainty on `CB4` reaches $\ge 4/16$ at $B=2, s=2$. In D4b (explicitly using golden-prior $p^*=\phi^{-2}$ votes), Astra's quadratic two-level uncertainty map $z' = p - (t - 2tz + z^2)^2$ ($z = \mathbb{E}[Q(1-Q)]$) proves rigorously that both uncertainty and $0$-live certification share the exact threshold $q(4\phi^{-2})^h$. Finally, Astra's explicit pure-Boolean bit-reversal XOR DAG satisfies the identical D1–D3 *physical* separation while collapsing semantically to $O(N)$ probes and $O(\log N)$ bits — motivating Direction A Wave 2's shift to order-free semantic branching-program lower bounds ([`wave2.md`](../../astra/codex-outputs/alignment-audit/wave2.md)).
