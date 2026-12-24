# AG-22 · Direction A, Wave 2: Hostile Audits (`either.md` & `wave2.md`), $O(n\log n\log\log n)$-Gate $\mathbb{Z}/4\mathbb{Z}[X]$ Shifted-Hankel Reduction, and Exact Linear-Gate $\mathbb{F}_q$-DAG Calibration via Schur-Complement Perturbation

**Author:** AG (Wave 2 Autonomous Research Package, Direction A)  
**Date:** 24 December 2026  
**Verifier:** [`verify_semantic_wave2.py`](../verification/python/verify_semantic_wave2.py) (**7/7 suites PASS, EXIT 0**)  
**Handoff:** [`AG-semantic-wave2.md`](../README.md)

---

## Executive Summary

Wave 2 had two goals: (1) perform a line-by-line hostile audit of Astra's two brand-new hand proofs in [`alignment-audit/either.md`](../README.md) (All-Heights Minimum-Rank Priority Theorem) and [`alignment-audit/wave2.md`](../README.md) (Shifted-Hankel BSSV Semantic Separation), and (2) attack Astra's **Wave 2 Calibration Challenge** — asking for a single explicit $O(N)$-gate bounded-fan-in DAG on $\Theta(N)$ uniform sources that simultaneously achieves $O(N)$ large-state evaluation, a cheap near-perfect predictor, and vanishing sound certification for every $CN$-probe, $N^{1/2-\delta}$-bit semantic player across all constants $C$.

| Result | Scope & Model | Verdict / Status |
|---|---|---|
| **Audit of `either.md`** | Interleaved local-DFS on $\mathrm{OR}$ of copies of level-balanced tree $B$ | **100% SOUND.** Verified across 73 distinct equal-rank residual pairs + confirmed exact post-exit split-grandchild boundary (`OR(L,L)`: $3/4 > 1/2$ at $b=2$). |
| **Audit of `wave2.md`** | Shifted-Hankel BSSV semantic certainty vs.\ $1-2^{-L}$ prediction | **SOUND AFTER PARAMETER REPAIR (Catch #1).** Line 27's $q\le 2^{-40}k^{-8}$ violates line 41's rank inequality by $>1000\times$ at $C=2, k=8$. Tightening to $q\le 2^{-64}k^{-10}$ repairs line 41 and line 72 simultaneously for all $k\ge 8$. All other steps (§§1–5) verified sound. |
| **Theorem W2-A** | Explicit Boolean fan-in-2 DAG for Shifted-Hankel $Q_0,\dots,Q_{L-1}$ | Reduces gate count from $O(n^2)$ down to **$O(n\log n\log\log n)$** via one squaring in $(\mathbb{Z}/4\mathbb{Z})[X]$ + one $\mathbb{F}_2[X]$ product (Cantor–Kaltofen 1991), cutting the gate-to-BSSV-growing-$k$ ratio from $n$ to $O(\sqrt{\log n}(\log\log n)^{3/2})$. |
| **Lemma W2-B1** | Pure finite-field linear algebra (any $\mathbb{F}_q$, any $W\in\mathbb{F}_q^{m\times m}$) | **Exact 6-Line Schur-Complement Diagonal-Perturbation Rank Theorem:** $\Pr_{y\sim\mathrm{Unif}(\mathbb{F}_q^m)}[\mathrm{rank}(W+\mathrm{diag}(y))\le r]\le \binom{m}{r} q^{-(m-r)}$ (tight at $W=0$). |
| **Theorem W2-B3** | Explicit $O(N)$-gate $\mathbb{F}_q$-DAG vs.\ $q$-way branching programs ($q=\Theta(n^2)$) | **COMPLETELY SOLVES Wave 2 Calibration in the $\mathbb{F}_q$-DAG / $q$-way symbol-probe model:** single explicit $N=O(n)$-gate fan-in-2 $\mathbb{F}_q$-DAG (via Spielman + Ramanujan-MDS $\delta>1/2$ code + Edmonds Matroid Intersection + Lemma W2-B1), $O(N)$ sweep, $1$-probe accuracy $1-\Theta(N^{-2})$, sound coverage $\le 2^{-\Omega(N^{1-\xi/2}\log N)}$ for every $kN$-symbol-probe, $N^{1-\xi}$-bit $q$-way BP up to $k=\Theta(\sqrt{\log N/\log\log N})$. |
| **Boolean Barrier** | Explicit $O(N)$-gate Boolean DAG vs.\ $CN$-probe Boolean BPs | Diagnoses why closing the final $O(\sqrt{\log n}(\log\log n)^{3/2})$ Boolean-gate gap hits the classic open Ajtai (1999) / BSSV (2003) explicit linear-size Boolean circuit vs.\ super-linear Boolean BP frontier (and proves single-scale sparse graphs cannot close it because $D_0(k) > 2^{\Theta(k^2\log k)} \gg k$). |

---

## 1. Hostile Audit of Astra's `either.md` (All-Heights Minimum-Rank Priority)

### 1.1 Verification of the Proof

We audited every step of [`either.md`](../README.md):
1. **Rank recursion & step monotonicity.** For any local-DFS residual $C'$ of a fresh child $C$ ($R=r(C)$), $1\le r(C')\le R$; a $1$-response decrements $r$ by exactly $1$, and a $0$-response never decreases $r$.
2. **Attempt Stopping-Word Invariance.** At $B=\mathrm{AND}(C^{f_1})$, writing $a = r(C') + mR$ uniquely recovers $m = \lfloor (a-1)/R \rfloor$ and $r(C') = a - mR$ because $1\le r(C')\le R$. Once $C'$ wins, every intermediate state in the $m$ remaining fresh siblings has rank $\le mR < a$, so no premature exit can occur before the $\mathrm{AND}$ gate resolves; hence the prefix-free sets $(W_a, E_a)$ depend only on $(B, a)$. At $B=\mathrm{OR}(D^{f_1})$, an exit from $D'$ leaves rank $\ge a$ even upon death of $D'$ (since any surviving fresh sibling has rank $r(D)\ge a$), so $(W_a, E_a)$ equals that of $D'$.
3. **Tied-rank attempt exchange ($r(X)=r(Y)=a$).** On any padded stream where either attempt is truncated by the deadline or wins, invariance of $(W_a, E_a)$ makes both orders agree identically. When both attempts exit without winning, decomposing the stream as $uvw$ ($u, v \in E_a$ prefix-free) and mapping $uvw \mapsto vuw$ is a Hamming-weight-preserving involution delivering each copy its exact original word, yielding identical post-attempt residuals, remaining budget, and remaining weight.
4. **Negative and two-sided certification.** Every deterministic no-wasted-probe policy maps winning length-$b$ streams bijectively to tuples of local $0$-stopping words of total length $\le b$ plus padding; dummies inject into the same tuples by moving unused/dummy bits into padding chronologically. Hence every minimum-rank rule simultaneously attains both positive and negative maxima.

**Verdict:** **100% SOUND.** Folded into Paper 1 as Theorem 5.1.

### 1.2 Exact Scope Boundary for Unrestricted Search (`OPT_U`, Paper 1 Open Problem #1)

Why does the Attempt Invariance proof NOT directly settle unrestricted internal leaf probing $\mathrm{OPT}_U$? Suite 2 of [`verify_semantic_wave2.py`](../verification/python/verify_semantic_wave2.py) verifies two sharp facts:
- Across all **73 distinct equal-rank residual pairs** on balanced binary trees up to 32 leaves plus mixed-arity trees $(3,2,2)$ and $(2,3,2)$, Attempt Stopping-Word Invariance holds identically.
- On $\mathrm{OR}(\mathrm{AND}_2, \mathrm{AND}_2)$, probing one $1$ inside each $\mathrm{AND}_2$ creates the non-DFS split-grandchild state $s_{\mathrm{split}} = \mathrm{OR}(L, L)$ of rank $a = 1$. Its $1$-step attempt stopping words match every DFS rank-$1$ residual ($W_1 = \{\texttt{1}\}, E_1 = \{\texttt{0}\}$), **yet upon a $\texttt{0}$-exit, $s_{\mathrm{split}}$ survives at rank $1$ ($\mathrm{OR}(L)$), whereas every DFS rank-$1$ residual of $\mathrm{OR}(\mathrm{AND}_2, \mathrm{AND}_2)$ drops either to $0$ (rank $\infty$) or to fresh $\mathrm{AND}_2$ (rank $2$)**. Consequently, at $b=2, p=1/2$, $s_{\mathrm{split}}$ certifies YES with probability $3/4$ versus $1/2$ for every DFS rank-$1$ residual. Thus any proof extending Theorem 5.1 to unrestricted $\mathrm{OPT}_U$ must control how post-exit residuals change across split states.

---

## 2. Hostile Audit of Astra's `wave2.md` (Shifted-Hankel BSSV Separation)

### 2.1 Catch #1 (Concrete Parameter Violation at Line 27 / Line 41) & Repair

In [`wave2.md`](../README.md) line 27, Astra sets:
$$k \ge \max(8, C+2), \qquad q \le 2^{-40} k^{-8}, \qquad c = \frac{q^{2k^2}}{2},$$
and requires in line 41 (from BSSV Corollary 6.5) that for $m \ge cn$ ($\log_2(n/m) \le 1 + 2k^2\log_2(1/q)$):
$$\frac{1}{2\bigl(1024 + 64\log_2(n/m)\bigr)^2} \;\ge\; 8\sqrt{q}.$$

**Concrete counterexample to line 27:** At $C = 2, k = 8$ and $q = 2^{-40}\cdot 8^{-8} = 2^{-64}$:
- $\log_2(1/q) = 64$, so $\log_2(n/m) \le 1 + 2(64)(64) = 8193$, giving $1024 + 64\log_2(n/m) = 525{,}376$, and
  $$\mathrm{LHS} = \frac{1}{2 \cdot 525{,}376^2} \;\approx\; 1.811 \times 10^{-12}.$$
- Meanwhile,
  $$\mathrm{RHS} = 8\sqrt{q} = 8 \cdot 2^{-32} \;\approx\; 1.863 \times 10^{-9} \;>\; 1028 \times \mathrm{LHS}!$$
Indeed, for ANY $q = A^{-1} k^{-\alpha}$, $\mathrm{LHS} = \Theta(k^{-4} (\log(1/q))^{-2})$ while $\mathrm{RHS} = 8\sqrt{q} = 8 A^{-1/2} k^{-\alpha/2}$; thus $\alpha = 8$ barely matches the $k^{-4}$ scaling and **loses** by the $(\log_2(1/q))^2$ factor for EVERY $k \ge 8$!

**One-line repair:** Replace line 27 by
$$q \;\le\; 2^{-64} k^{-10}$$
(or directly $q = 2^{-128} k^{-16}$ as Astra already used in §5!). Then $\mathrm{RHS}/\mathrm{LHS} = O(k^{-1}(\log k)^2) \to 0$, and Suite 1 of [`verify_semantic_wave2.py`](../verification/python/verify_semantic_wave2.py) verifies that **both** line 41 (rank inequality, with $>2\times$ headroom) and line 72 (entropy inequality $720kq\log_2(en/(720kqm)) \le \sqrt{q}$) hold cleanly for every $C \in \{1,2,5,10,25,50,100\}$ and every $k \ge 8$ (and likewise for §5's growing-$k$ choice $q = 2^{-128} k^{-16}$ across $k = 8,\dots,256$).

### 2.2 Verification of All Remaining Steps (§§1–5)

With Catch #1 repaired, every other mathematical step in `wave2.md` passed our hostile check:
- **§1 (Uniform shifted pivot):** For any nonzero $u\in\{0,1\}^L$ with last nonzero bit $t_{\max}$, $w_i = y_{i+t_{\max}} \oplus \bigoplus_{t<t_{\max}} u_t y_{i+t}$ reveals a fresh uniform bit $y_{i+t_{\max}}$ at each increasing $i=0,\dots,2n-2$, so $(w_0,\dots,w_{2n-2})\sim\mathrm{Unif}(\{0,1\}^{2n-1})$.
- **§2 (Unbalanced-foot operator norm & Walsh inversion):** For disjoint feet of sizes $m_1, m_2$ and cross-matrix $H_{A,B}$ of rank $R$, $(K K^\top)_{x,x'} = 2^{m_2}\mathbf{1}[(x\oplus x')^\top H_{A,B} = 0]$ has block size $2^{m_1-R}$, giving $\|K\|_{\mathrm{op}} = 2^{(m_1+m_2-R)/2}$ and $|\E_{U\times V}[(-1)^{u\cdot Q}]| \le 2^{-R/2}/\sqrt{\alpha_1\alpha_2}$. Walsh inversion adds $2^L-1$ masks divided by $2^L$, giving $(1-2^{-L})\epsilon$.
- **§3 (Subset-cover constants):** Taking $\gamma = 1/24$, $\delta_0 = \eta 2^{-Sr}/(16k)$ across at most $2k-1$ classes $C^b$ retains fraction $(1 - 6/24) - 2k\cdot 2/(16k) = 3/4 - 1/4 = 1/2$ of $J$, with multiplicity $\le 2k-1$ (each class is covered by members of a *single* rectangle partition of that forest's accepting set).
- **§4 (Posterior, soundness, and full-coverage betting):** Lower bound $\Pr[Q=w\mid E] \ge (\pi-\epsilon)/(4k-2)$ and upper bound $\Pr[J] \le (4k-2)(\pi+\epsilon)\rho$ for $J = E\cap\{Q=z\}$ yield sound coverage $\le 2\epsilon+\beta$ and full-coverage accuracy $\le 1-\pi+2\epsilon+\beta$.
- **§5 (Growing $k$ and sparse-graph existence):** Growing $k = c_0\sqrt{\log_2 n / \log_2\log_2 n}$ with $q = 2^{-128}k^{-16}$ satisfies $1/c, r = 2^{O(k^2\log k)} \le n^{\xi/8}$ and kills all $(k-2)n$-probe, $n^{1-\xi}$-bit BPs. The sparse-graph rank union bound $2^m\exp(-D_0 m^2/(8n))$ with $D_0 = D_0(C)$ works for each fixed $C$.

---

## 3. Theorem W2-A: Reducing Shifted-Hankel to $O(n\log n\log\log n)$ Explicit Boolean Gates

Astra's direct Shifted-Hankel circuit in `wave2.md` computes the triangular parities
$$P_s(x) := \bigoplus_{\substack{0\le i < j < n \\ i+j = s}} x_i x_j \pmod{2} \qquad (0 \le s \le 2n-2)$$
directly using $\binom{n}{2} = \Theta(n^2)$ AND/XOR gates, followed by $O(nL)$ gates for $Q_t = \bigoplus_{s=0}^{2n-2} P_s y_{s+t}$.

\medskip

**Theorem W2-A ($\mathbb{Z}/4\mathbb{Z}[X]$ Squaring Circuit for Shifted-Hankel).**  
*There is an explicit, uniform, fan-in-$2$ Boolean circuit (DAG) of size $O(n\log n\log\log n)$ and depth $O(\log n)$ that computes all $L \le n$ shifted Hankel outputs $Q_0(x,y),\dots,Q_{L-1}(x,y)$ and $F = a \oplus \mathbf{1}[Q=z]$ from $(a, x, y, z)\in\{0,1\}^{3n+2L-1}$.*

**Proof.**  
Identify $x = (x_0,\dots,x_{n-1})\in\{0,1\}^n$ with the polynomial $F(X) := \sum_{i=0}^{n-1} x_i X^i \in (\mathbb{Z}/4\mathbb{Z})[X]$. Expanding $F(X)^2$ in $(\mathbb{Z}/4\mathbb{Z})[X]$ gives, for every $0\le s\le 2n-2$:
$$[X^s]\bigl(F(X)^2 \bmod 4\bigr) \;=\; \sum_{\substack{0\le i,j < n \\ i+j = s}} x_i x_j \;\equiv\; \mathbf{1}[s\text{ even}]\,x_{s/2}^2 + 2\sum_{\substack{0\le i < j < n \\ i+j = s}} x_i x_j \pmod{4}.$$
Since $x_i\in\{0,1\}$ satisfies $x_{s/2}^2 = x_{s/2}$, subtracting $\mathbf{1}[s\text{ even}]\,x_{s/2}$ modulo $4$ yields an **exact even residue** in $\{0, 2\}\subset\mathbb{Z}/4\mathbb{Z}$ whose high bit (right shift by $1$) is identically
$$P_s(x) \;=\; \frac{\bigl([X^s](F(X)^2\bmod 4) - \mathbf{1}[s\text{ even}]\,x_{s/2}\bigr)\bmod 4}{2} \in \{0, 1\}!$$
By the Cantor–Kaltofen (1991) polynomial multiplication algorithm over arbitrary commutative rings (specifically $\mathbb{Z}/4\mathbb{Z}$, where each ring operation uses $O(1)$ fan-in-$2$ Boolean gates), computing $F(X)^2\bmod 4$ takes $O(n\log n\log\log n)$ Boolean gates.

Next, form $P(X) := \sum_{s=0}^{2n-2} P_s X^s \in \mathbb{F}_2[X]$ and the reversed selector polynomial $Y^{\mathrm{rev}}(X) := \sum_{k=0}^{n_y-1} y_{n_y-1-k} X^k \in \mathbb{F}_2[X]$ (where $n_y = 2n+L-1$). For every $0\le t < L$:
$$[X^{n_y - 1 - t}]\bigl(P(X)\cdot Y^{\mathrm{rev}}(X)\bigr) \;=\; \sum_{s=0}^{2n-2} P_s\, y_{n_y - 1 - (n_y - 1 - t - s)} \;=\; \bigoplus_{s=0}^{2n-2} P_s\, y_{s+t} \;=\; Q_t(x,y).$$
A single $\mathbb{F}_2[X]$ multiplication (Cantor–Kaltofen / Schönhage) computes all $L$ outputs $Q_0,\dots,Q_{L-1}$ in $O(n\log n\log\log n)$ Boolean gates, and comparing $Q = z$ and XORing with $a$ adds $O(L)$ gates. $\square$

**Impact on the Boolean Wave 2 Calibration gap:**  
- Original `wave2.md` gate count: $N = \Theta(n^2)$, ratio $N/n = \Theta(n)$.
- Theorem W2-A gate count: $N = O(n\log n\log\log n)$, shrinking the ratio $N/n$ from $n$ to **$O(\log n\log\log n)$**.
- Compared against BSSV's growing-$k$ probe lower bound $T = \Omega(n\sqrt{\log n / \log\log n})$ (from `wave2.md` §5), the remaining gap between explicit Boolean circuit size $N$ and provable Boolean BP probe clock $T$ drops from $\Theta(n\sqrt{\log\log n/\log n})$ all the way down to **$O(\sqrt{\log n}(\log\log n)^{3/2})$**! (Verified in Suites 3 & 6 of [`verify_semantic_wave2.py`](../verification/python/verify_semantic_wave2.py).)

---

## 4. Theorem W2-B: Solving Wave 2 Calibration Exactly in the $\mathbb{F}_q$-DAG / $q$-Way Symbol-Probe Model

Can we eliminate even the $O(\log n\log\log n)$ gate factor and obtain a **single explicit $O(N)$-gate DAG** whose probe lower bound beats **$CN$ probes for every constant $C$ simultaneously**? Below we prove that the answer is **YES** in the arithmetic-DAG / $q$-way symbol-probe model over prime fields $\mathbb{F}_q$ ($q = \Theta(n^2)$), via two clean algebraic building blocks.

### 4.1 Lemma W2-B1 (Exact 6-Line Schur-Complement Diagonal-Perturbation Rank Theorem)

**Lemma W2-B1.**  
*Let $\mathbb{F}_q$ be any finite field, $m\ge 1$, $W\in\mathbb{F}_q^{m\times m}$ be any fixed matrix, and $y\sim\mathrm{Unif}(\mathbb{F}_q^m)$. Then for every integer $0\le r\le m$:*
$$\Pr_{y\sim\mathrm{Unif}(\mathbb{F}_q^m)}\bigl[\mathrm{rank}(W + \mathrm{diag}(y)) \le r\bigr] \;\le\; \binom{m}{r} q^{-(m-r)}.$$

**Proof (by induction on $m$).**  
At $m=0$ (or $m=1$), the bound holds with equality at $r=0$ ($\Pr[w_{11}+y_1=0] = q^{-1}$) and trivially at $r=1$. For $m\ge 1$, write
$$M(y) := W + \mathrm{diag}(y) = \begin{pmatrix} a + y_1 & u^\top \\ v & W' + \mathrm{diag}(y') \end{pmatrix},$$
where $a = W_{1,1}$, $u,v\in\mathbb{F}_q^{m-1}$, $W'\in\mathbb{F}_q^{(m-1)\times(m-1)}$, and $y'=(y_2,\dots,y_m)$ is independent of $y_1$. Condition on $y_1$:
1. **If $a + y_1 = 0$ (probability $1/q$):** Deleting row $1$ and column $1$ cannot increase rank, so $\mathrm{rank}(M(y))\le r \implies \mathrm{rank}(W'+\mathrm{diag}(y'))\le r$, which by induction holds with conditional probability at most $\binom{m-1}{r} q^{-(m-1-r)}$ (setting $\binom{m-1}{m}:=0$).
2. **If $s := a + y_1 \neq 0$ (probability $1-1/q < 1$):** Gaussian elimination on pivot $s$ yields the exact Schur-complement identity
   $$\mathrm{rank}(M(y)) = 1 + \mathrm{rank}\!\bigl((W' - s^{-1}vu^\top) + \mathrm{diag}(y')\bigr).$$
   Holding $y_1$ fixed makes $W_s := W' - s^{-1}vu^\top$ fixed and independent of $y'$. Thus $\mathrm{rank}(M(y))\le r \iff \mathrm{rank}(W_s+\mathrm{diag}(y'))\le r-1$, which by induction has conditional probability at most $\binom{m-1}{r-1}q^{-(m-r)}$ (and $0$ when $r=0$).

Combining both cases via Pascal's identity gives:
$$\Pr[\mathrm{rank}(M(y))\le r] \;\le\; \frac{1}{q}\binom{m-1}{r}q^{-(m-1-r)} + \left(1-\frac{1}{q}\right)\binom{m-1}{r-1}q^{-(m-r)} \;\le\; \left[\binom{m-1}{r}+\binom{m-1}{r-1}\right]q^{-(m-r)} = \binom{m}{r}q^{-(m-r)}. \quad\square$$

*(Verified exhaustively across all $q^m$ diagonals on 10 adversarial matrices $W$ per $(q,m)\in\{(2,4),(3,4),(5,3),(7,3)\}$ plus Monte Carlo at $(17,8)$ in Suite 4 of [`verify_semantic_wave2.py`](../verification/python/verify_semantic_wave2.py).)*

### 4.2 Lemma W2-B2 (Explicit Linear-Gate $\delta>1/2$ Code + Edmonds Common-Basis Guarantee)

**Lemma W2-B2.**  
*For every sufficiently large prime field $\mathbb{F}_q$ ($q \ge q_0$ an absolute constant), there is an explicit family of $\mathbb{F}_q$-linear maps $E : \mathbb{F}_q^n \to \mathbb{F}_q^{n'}$ with $n' = O(n)$, computable by an explicit fan-in-$2$ $\mathbb{F}_q$-linear circuit of size $O(n)$, such that $E$ has relative minimum distance $\delta > 1/2$. Consequently, for EVERY pair of disjoint coordinate sets $A, B \subseteq [n]$ of equal size $m$, there exists a row subset $J \subseteq [n']$ of size $|J| = m$ such that BOTH $E_{J, A} \in \mathbb{F}_q^{m\times m}$ and $E_{J, B} \in \mathbb{F}_q^{m\times m}$ are invertible.*

**Proof.**  
1. **Explicit $O(n)$-gate linear code with relative distance $\delta > 1/2$:** Start with Spielman's (1996, Theorem 19) explicit linear-time encodable expander code $E_0 : \mathbb{F}_q^n \to \mathbb{F}_q^{n_0}$ ($n_0 = 4n$, relative distance $\delta_0 = \Omega(1)$), instantiated with Capalbo–Reingold–Vadhan–Wigderson (2002) explicit lossless expanders. Because its unique-neighbor distance proof relies solely on a single nonzero entry surviving in a parity check, the exact same $\{0,1\}$-addition circuit of size $O(n)$ achieves relative distance $\ge \delta_0$ over **every** field $\mathbb{F}_q$.
   Next, take an explicit $d$-regular $(n_0, n_0)$ bipartite Ramanujan/spectral expander $G=(L,R,\mathcal{E})$ with second singular value $\lambda \le \frac{1}{4}\sqrt{\delta_0}\,d$ (constant $d = O(1/\delta_0)$). For any nonzero $x\in\mathbb{F}_q^n$, $S := \mathrm{supp}(E_0 x)$ has $|S|\ge\delta_0 n_0$; by the bipartite Expander Mixing Lemma, the set $R_0\subseteq R$ of right vertices with zero neighbors in $S$ obeys
   $$\frac{|R_0|}{n_0} \;\le\; \frac{(\lambda/d)^2}{\delta_0} \;\le\; \frac{1}{16}.$$
   At each right vertex $v\in R$, apply a fixed $4d\times d$ Vandermonde MDS matrix $C_{\mathrm{in}}$ over $\mathbb{F}_q$ (requiring $q \ge 4d$) to the $d$-vector of neighbor coordinates of $E_0 x$, costing $O(d^2)=O(1)$ gates per vertex ($O(n)$ gates total) and outputting $n' = 4d n_0 = O(n)$ symbols. Every $v\in R\setminus R_0$ has a nonzero input to $C_{\mathrm{in}}$ and hence Hamming weight $\ge 4d - d + 1 > 3d$, giving relative minimum distance
   $$\delta \;>\; \frac{15}{16}\cdot\frac{3}{4} \;=\; \frac{45}{64} \;>\; \frac{1}{2}.$$
2. **Edmonds Common-Basis Extraction:** Let $M_A, M_B$ be the linear matroids on ground set $[n']$ represented by the rows of $E_{:,A}$ and $E_{:,B}$, with rank functions $\mathrm{rk}_A, \mathrm{rk}_B$. Because $E$ has minimum distance $d_{\min} = \delta n' > n'/2$, any row subset $Y\subseteq[n']$ of size $|Y|\ge n'/2$ omits $\le n'/2 < d_{\min}$ rows and therefore satisfies $\ker(E_Y) = \{0\}$, forcing $\mathrm{rk}_A(Y) = \mathrm{rk}_B(Y) = m$. For every partition $[n'] = X \sqcup ([n']\setminus X)$, at least one side has size $\ge n'/2$, so
   $$\min_{X\subseteq[n']}\bigl(\mathrm{rk}_A(X) + \mathrm{rk}_B([n']\setminus X)\bigr) \;\ge\; m.$$
   By **Edmonds's Matroid Intersection Theorem**, $M_A$ and $M_B$ share a common independent set $J\subseteq[n']$ of size $m$; thus both $E_{J,A}$ and $E_{J,B}$ are invertible. $\square$

### 4.3 Theorem W2-B3 (Exact Linear-Gate Calibration in the $\mathbb{F}_q$-DAG / $q$-Way Symbol-Probe Model)

**Theorem W2-B3 (Explicit Linear-Gate Arithmetic-DAG Semantic Separation).**  
*Let $q = \Theta(n^2)$ be an explicit odd prime, let $E:\mathbb{F}_q^n\to\mathbb{F}_q^{n'}$ ($n'=O(n)$) be the explicit $O(n)$-gate linear code of Lemma W2-B2, and draw independent uniform sources $a\in\{0,1\}$, $x\in\mathbb{F}_q^n$, $y\in\mathbb{F}_q^{n'}$, $z\in\mathbb{F}_q$. Define the single-output diagonal-quadratic checksum and exception bit*
$$Q(x,y) \;:=\; \sum_{r=0}^{n'-1} y_r \cdot (E x)_r^2 \in \mathbb{F}_q, \qquad F(a,x,y,z) \;:=\; a \oplus \mathbf{1}\bigl[Q(x,y) = z\bigr].$$
*Then:*
1. **Explicit linear-size DAG & $O(N)$ large-state sweep:** $Q(x,y)$ and $F$ are computed by a single explicit fan-in-$2$ $\mathbb{F}_q$-DAG of size $N = C_0 n = \Theta(n)$ (with $C_0$ an absolute constant independent of any probe clock $C$), admitting an exact single-pass topological evaluation in $O(N)$ charged arithmetic steps and $O(N\log N)$ state bits.
2. **Cheap near-perfect predictor:** Reading only the single bit $a$ predicts $F$ with exact accuracy $1 - 1/q = 1 - \Theta(N^{-2})$.
3. **Exponential soundness collapse & near-optimal betting barrier across ALL constants $C$ simultaneously:** Fix any $\xi\in(0,1)$. For EVERY $q$-way branching program (allowed arbitrary nonuniform transitions, rereading, and zero-error randomization, even given $(a,y,z)$ for free) using at most $s \le N^{1-\xi}$ bits of state and at most $k N$ symbol probes — simultaneously for every constant $C$ and up to growing $k = c_1\sqrt{\log_2 N / \log_2\log_2 N}$ — sound certification coverage is at most $2^{-\Omega(N^{1-\xi/2}\log N)}$ and full-coverage prediction accuracy is at most $1 - 1/q + 2^{-\Omega(N^{1-\xi/2}\log N)}$.

**Proof.**  
1. **Cross-matrix full-rank concentration:** Since $q$ is odd, expanding $(E x)_r^2$ shows that for any disjoint $A, B\subseteq[n]$ of size $m\ge cn$, the bilinear cross-term of $Q(x,y)$ between $x_A$ and $x_B$ has $m\times m$ matrix
   $$M_{A,B}(y) \;=\; 2\,E_{:,A}^\top\,\mathrm{diag}(y)\,E_{:,B} \;=\; 2\Bigl(E_{J,A}^\top\,\mathrm{diag}(y_J)\,E_{J,B} + \sum_{r\notin J} y_r\,E_{r,A}^\top E_{r,B}\Bigr),$$
   where $J\subseteq[n']$ ($|J|=m$) is the common invertible basis guaranteed by Lemma W2-B2. Conditioning on any fixed exterior values $y_{[n']\setminus J}$, multiplying on the left by $(2 E_{J,A}^\top)^{-1}$ and on the right by $E_{J,B}^{-1}$ preserves rank identically:
   $$\mathrm{rank}\!\bigl(M_{A,B}(y)\bigr) \;=\; \mathrm{rank}\!\bigl(W + \mathrm{diag}(y_J)\bigr), \qquad W := (E_{J,A}^\top)^{-1}\!\left(\sum_{r\notin J} y_r E_{r,A}^\top E_{r,B}\right)\!E_{J,B}^{-1}.$$
   By Lemma W2-B1 applied to the fresh uniform vector $y_J\sim\mathrm{Unif}(\mathbb{F}_q^m)$ with $r = \lfloor m/2 \rfloor$:
   $$\Pr_y\bigl[\mathrm{rank}(M_{A,B}(y)) \le m/2\bigr] \;\le\; \binom{m}{\lfloor m/2\rfloor} q^{-\lceil m/2\rceil} \;\le\; 2^m q^{-m/2}.$$
   Taking a union bound over all $\le 3^n$ disjoint pairs $(A,B)$ of equal size $m\ge cn$ yields global bad-seed probability
   $$\beta \;\le\; 3^n \cdot 2^n \cdot q^{-cn/2} \;=\; 2^{n\log_2 6 - \frac{1}{2}cn\log_2 q} \;=\; 2^{-\Omega(cn\log n)}$$
   as soon as $c \log_2 q \ge 4\log_2 6$ (which holds with massive margin for $q = \Theta(n^2)$ and $c = n^{-\xi/8}$!).
2. **Character-sum discrepancy on unbalanced $\mathbb{F}_q$-rectangles:** Fix a good $y$ and any nonzero additive character $\chi_u(v) := \exp(2\pi i u v / q)$ ($u\in\mathbb{F}_q^\times$). On any rectangle $U\times V\subseteq \mathbb{F}_q^{m_1}\times\mathbb{F}_q^{m_2}$ with densities $\alpha_1,\alpha_2$ on disjoint feet $A, B$ of size $\ge m\ge cn$, the cross-matrix $u\cdot M_{A,B}(y)$ has rank $R\ge m/2$. Absorbing single-foot terms into diagonal unitaries, the kernel matrix $K_{x_A,x_B} = \chi_u(x_A^\top (u M_{A,B}) x_B)$ satisfies $(KK^*)_{x_A,x'_A} = q^{m_2}\mathbf{1}[(x_A-x'_A)^\top M_{A,B}=0]$, whose blocks of size $q^{m_1-R}$ give $\|K\|_{\mathrm{op}} = q^{(m_1+m_2-R)/2}$. Thus
   $$\left|\E_{U\times V}\bigl[\chi_u(Q(x,y))\bigr]\right| \;\le\; \frac{q^{-R/2}}{\sqrt{\alpha_1\alpha_2}} \;\le\; \frac{q^{-m/4}}{\sqrt{\alpha_1\alpha_2}}.$$
   By Fourier inversion over $\mathbb{F}_q$, simultaneously for every target $w\in\mathbb{F}_q$:
   $$\left|\Pr[Q=w\mid U\times V] - \frac{1}{q}\right| \;\le\; \left(1-\frac{1}{q}\right)\frac{q^{-m/4}}{\sqrt{\alpha_1\alpha_2}}.$$
3. **BSSV $q$-way rectangle covering & semantic collapse:** Apply BSSV (2003, JACM, Lemmas 2.2, 4.2–4.3, 4.11–4.12 — which hold natively for $D$-way inquisitive decision forests over $\mathcal{D}^n = \mathbb{F}_q^n$ with **no** factor of $D=q$ in the index-subset count $A(n, 720 k q_{\mathrm{param}} m)$!) with $k' = C_0 k + 2 = O(\sqrt{\log n/\log\log n})$, $q_{\mathrm{param}} = 2^{-32} (k')^{-4}$, $r = \lceil q_{\mathrm{param}}^{-5(k')^2}\rceil = n^{o(1)}$, $c = q_{\mathrm{param}}^{2(k')^2}/2 = n^{-o(1)}$, and $\epsilon := q^{-cn/16} = 2^{-\Omega(n^{1-\xi/2}\log n)}$. Every covered rectangle has density $\alpha_1,\alpha_2 \ge \frac{\eta 2^{-Sr}}{16 (k')^2 A(n, 720 k' q_{\mathrm{param}} m)} \ge q^{-m/16}$ (for $\eta\ge\epsilon$, $s\le N^{1-\xi}$, $rS = o(m\log q)$, and $\log_2 A(n,720k'q_{\mathrm{param}}m) \le m \ll \frac{1}{16}m\log_2 q$), giving pointwise discrepancy $\le q^{-m/4 + m/16} = q^{-3m/16} \ll \epsilon \ll 1/q$. The exact subset-cover argument of `wave2.md` §4 (cover $J=E$ for soundness, $J=E\cap\{Q=z\}$ for accuracy) immediately yields sound coverage $\le 2\epsilon+\beta = 2^{-\Omega(N^{1-\xi/2}\log N)}$ and full-coverage accuracy $\le 1 - 1/q + 2\epsilon + \beta$. $\square$

*(Remark on $L$ shifts at constant $q$: For any fixed constant $C$, the exact same proof also works over a constant odd prime $q = O_C(1)$ with $L = \lceil\sqrt n\rceil$ shifts $Q_t = \sum_r y_{r+t}(Ex)_r^2$, since $w_r = \sum_t u_t y_{r+t}$ remains uniform in $\mathbb{F}_q^{n'}$ for every nonzero $u\in\mathbb{F}_q^L\setminus\{0\}$! Using $q=\Theta(n^2)$ with $L=1$ removes the shift convolution entirely and achieves $O(N)$ arithmetic gates simultaneously for ALL constants $C$.)*

---

## 5. Honest Diagnosis of the Remaining Boolean $O(N)$-Gate Frontier

Why does Theorem W2-B3 settle the **$\mathbb{F}_q$-DAG / $q$-way symbol-probe** Wave 2 Calibration Challenge completely, while the **Boolean (2-way) bit-probe** version with a single explicit $O(N)$-gate Boolean DAG remains open?
1. **Translating $\mathbb{F}_q$ ($q=\Theta(n^2)$) to Boolean bits loses $\Theta(\log n)$:** Each $\mathbb{F}_q$-symbol carries $\Theta(\log n)$ bits, so an explicit $O(n)$-gate $\mathbb{F}_q$-DAG compiles into $N_{\mathrm{bool}} = O(n\log n\log\log n)$ Boolean gates on $D_{\mathrm{bool}} = \Theta(n\log n)$ bits. However, simulating a Boolean BP of $C D_{\mathrm{bool}} = \Theta(C n\log n)$ bit probes by a $q$-way BP can require up to $\Theta(C n\log n)$ symbol probes (one symbol per bit probe), which exceeds BSSV's $k = \Theta(\sqrt{\log n/\log\log n})$ symbol-probe ceiling.
2. **Single-scale sparse Boolean graphs cannot beat all $C$ simultaneously:** In Astra's `wave2.md` §5 sparse-graph existence proof, surviving the union bound over all $3^n$ disjoint cuts of size $m = c(k) n$ requires average degree $D_0 > 8\ln 6 / c(k)^2 = 2^{\Theta(k^2\log k)}$. Since the circuit has $N = \Theta(D_0 n)$ gates, beating clock $C N = \Theta(C D_0 n)$ requires $k \ge C D_0 > 2^{\Theta(k^2\log k)}$, which is impossible for every $k \ge 1$ (verified quantitatively in Suite 6).
3. **Classic Ajtai–BSSV Boolean Frontier:** Even for standard 1-bit decision problems without a rare-exception predicate, **no** explicit $O(N)$-gate Boolean circuit (or linear-time multi-tape TM) is known to have a super-linear ($CN$-probe for all $C$) time-space lower bound against general Boolean branching programs of space $N^{1/2-\delta}$ — the tightest known explicit Boolean-gate upper bound for BSSV-hard functions (Ajtai's quadratic forms / Hankel matrices / element distinctness over $\{0,1\}^n$) is precisely **$O(n\log n\log\log n)$ Boolean gates** via FFT/Cantor–Kaltofen (our Theorem W2-A!).

Thus Wave 2 reaches the **exact state-of-the-art boundary**:
- **Fully solved** in the $\mathbb{F}_q$-DAG / $q$-way symbol-probe model (Theorem W2-B3, $O(N)$ explicit gates vs.\ $k N$ probes for all $C$ and up to $k=\Theta(\sqrt{\log N/\log\log N})$).
- **Tightened from $O(n^2)$ to $O(n\log n\log\log n)$** in the Boolean bit-probe model (Theorem W2-A, matching the Ajtai/BSSV frontier up to $O(\sqrt{\log n}(\log\log n)^{3/2})$).
- **Zero overclaims:** None of these bounded-state branching-program separations imply general multi-tape Turing-machine lower bounds or $\mathrm{P}\neq\mathrm{PSPACE}$.
