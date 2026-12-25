# AG-22 · Direction A, Wave 2: Hostile Audits (`either.md` & `wave2.md`), $O(n\log n\log\log n)$-Gate $\mathbb{Z}/4\mathbb{Z}[X]$ Shifted-Hankel Reduction, and Exact Linear-Gate $\mathbb{F}_q$-DAG Calibration via Schur-Complement Perturbation

**Author:** AG (Wave 2 Autonomous Research Package, Direction A — updated with Astra Round-2 Audit & Stronger W2-B3 Proof)  
**Date:** 25 December 2026  
**Verifier:** [`verify_semantic_wave2.py`](../verification/python/verify_semantic_wave2.py) (**7/7 suites PASS, EXIT 0**)  
**Handoff:** `AG-semantic-wave2.md`  
**Cross-Audit Source:** `astra/codex-outputs/round2-audit/wave2-round2.md`

---

## Executive Summary

Wave 2 had two goals: (1) perform a line-by-line hostile audit of Astra's two brand-new hand proofs in `alignment-audit/either.md` (All-Heights Minimum-Rank Priority Theorem) and `alignment-audit/wave2.md` (Shifted-Hankel BSSV Semantic Separation), and (2) attack Astra's **Wave 2 Calibration Challenge** — asking for a single explicit $O(N)$-gate bounded-fan-in DAG on $\Theta(N)$ uniform sources that simultaneously achieves $O(N)$ large-state evaluation, a cheap near-perfect predictor, and vanishing sound certification for every $CN$-probe, $N^{1/2-\delta}$-bit semantic player across all constants $C$.

| Result | Scope & Model | Verdict / Status |
|---|---|---|
| **Audit of `either.md`** | Interleaved local-DFS on $\mathrm{OR}$ of copies of level-balanced tree $B$ | **100% SOUND.** Verified across 73 distinct equal-rank residual pairs + confirmed exact post-exit split-grandchild boundary (`OR(L,L)`: $3/4 > 1/2$ at $b=2$). |
| **Audit of `wave2.md`** | Shifted-Hankel BSSV semantic certainty vs.\ $1-2^{-L}$ prediction | **SOUND AFTER PARAMETER REPAIR (Catch #1, accepted by Astra for all $k\ge 8$).** Line 27's $p\le 2^{-40}k^{-8}$ violates line 41's rank inequality by $>1000\times$ at $C=2, k=8$. Tightening to $p\le 2^{-64}k^{-10}$ repairs line 41 (analytic ratio $<0.069$) and line 72 ($<7.4\times 10^{-7}$) simultaneously for all $k\ge 8$. All other steps (§§1–5) verified sound. |
| **Theorem W2-A** | Explicit Boolean fan-in-2 DAG for Shifted-Hankel $Q_0,\dots,Q_{L-1}$ ($n_y=2n+L-2$) | Reduces gate count from $O(n^2)$ down to **$O(n\log n\log\log n)$** and depth $O(\log n)$ via one squaring in $(\mathbb{Z}/4\mathbb{Z})[X]$ (high bit already equals $P_s$ directly) + one $\mathbb{F}_2[X]$ product (Cantor–Kaltofen 1991), cutting the gate-to-BSSV-growing-$k$ ratio from $n$ to $O(\sqrt{\log n}(\log\log n)^{3/2})$. |
| **Lemma W2-B1** | Pure finite-field linear algebra (any $\mathbb{F}_q$, any $W\in\mathbb{F}_q^{m\times m}$) | **Exact Schur-Complement Diagonal-Perturbation Rank Supremum (Repaired & Sharpened):** $\Pr_{y\sim\mathrm{Unif}(\mathbb{F}_q^m)}[\mathrm{rank}(W+\mathrm{diag}(y))\le r]\le q^{-m}\sum_{j=0}^r\binom{m}{j}(q-1)^j \le \binom{m}{r} q^{-(m-r)}$ ($0\le r\le m$, boundary $r\ge m, r<0$ disposed before recursion; middle binomial CDF attained by every diagonal $W$). |
| **Lemma W2-B2 & Theorem W2-B3** | Explicit $O(N)$-gate $\mathbb{F}_q$-DAG vs.\ $q$-way branching programs ($q=\Theta(n^2)$) | **SOLVES Wave 2 Calibration up to $T=\lfloor(1/2-\varepsilon)n\log_2(n/S)\rfloor$ probes (Astra Round-2 Stronger Replacement):** field-independent CRVW doubling code + Cohen (2016) explicit bipartite expander + Vandermonde MDS ($\delta>45/64>1/2$) + elementary greedy strict-majority common basis + random stretch coloring and Cauchy–Schwarz disjoint-rectangle sum gives $\Omega_\xi(N\log N)$ symbol-probe hardness at $S\le N^{1-\xi}$ (sound coverage and advantage $\le 2^{-\Omega_\varepsilon(m_0\log n)}$). |
| **Boolean Barrier** | Explicit $O(N)$-gate Boolean DAG vs.\ $CN$-probe Boolean BPs | Diagnoses both the elementary bounded-average-degree zero-cross-matrix obstruction ($(D_0+2)m\le n \implies \exists$ zero $m\times m$ cut) and why closing the final $O(\sqrt{\log n}(\log\log n)^{3/2})$ Boolean-gate ratio hits the open Ajtai (1999) / BSSV (2003) frontier. |

---

## 1. Hostile Audit of Astra's `either.md` (All-Heights Minimum-Rank Priority)

### 1.1 Verification of the Proof

We audited every step of `either.md`:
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

In `wave2.md` line 27, Astra sets:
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
Since $x_i\in\{0,1\}$ satisfies $x_{s/2}^2 = x_{s/2}$, the diagonal term $\mathbf{1}[s\text{ even}]\,x_{s/2}\in\{0,1\}$ affects only the low bit of the two-bit residue in $\mathbb{Z}/4\mathbb{Z}$; hence the high bit of $[X^s](F(X)^2\bmod 4)$ already equals the triangular parity $P_s(x)$ directly, with no subtraction or division by a nonunit:
$$P_s(x) \;=\; \bigl\lfloor \bigl([X^s](F(X)^2\bmod 4)\bigr) / 2 \bigr\rfloor \in \{0, 1\}.$$
By the Cantor–Kaltofen (1991) polynomial multiplication algorithm over arbitrary commutative algebras (specifically $\mathbb{Z}/4\mathbb{Z}$, where each ring operation uses $O(1)$ fan-in-$2$ Boolean gates), computing $F(X)^2\bmod 4$ takes $O(n\log n\log\log n)$ Boolean gates and $O(\log n)$ depth.

Next, form $P(X) := \sum_{s=0}^{2n-2} P_s X^s \in \mathbb{F}_2[X]$ and the reversed selector polynomial $Y^{\mathrm{rev}}(X) := \sum_{k=0}^{n_y-1} y_{n_y-1-k} X^k \in \mathbb{F}_2[X]$, where **$n_y = 2n+L-2$** (matching the original $3n+2L-1$ total source bits, since $s\le 2n-2$ and $t\le L-1$ satisfy $s+t\le n_y-1$). For every $0\le t < L$:
$$[X^{n_y - 1 - t}]\bigl(P(X)\cdot Y^{\mathrm{rev}}(X)\bigr) \;=\; \sum_{s=0}^{2n-2} P_s\, y_{n_y - 1 - (n_y - 1 - t - s)} \;=\; \bigoplus_{s=0}^{2n-2} P_s\, y_{s+t} \;=\; Q_t(x,y).$$
A single $\mathbb{F}_2[X]$ multiplication (Cantor–Kaltofen) computes all $L$ outputs $Q_0,\dots,Q_{L-1}$ in $O(n\log n\log\log n)$ Boolean gates and $O(\log n)$ depth, and a balanced equality tree for $Q = z$ followed by XOR with $a$ adds $O(L)$ gates and $O(\log L)$ depth. $\square$

**Impact on the Boolean Wave 2 Calibration gap:**  
- Original `wave2.md` gate count: $N = \Theta(n^2)$, ratio $N/n = \Theta(n)$.
- Theorem W2-A gate count: $N = O(n\log n\log\log n)$, shrinking the ratio $N/n$ from $n$ to **$O(\log n\log\log n)$**.
- Compared against BSSV's growing-$k$ probe lower bound $T = \Omega(n\sqrt{\log n / \log\log n})$ (from `wave2.md` §5), the remaining gap between explicit Boolean circuit size $N$ and provable Boolean BP probe clock $T$ drops from $\Theta(n\sqrt{\log\log n/\log n})$ all the way down to **$O(\sqrt{\log n}(\log\log n)^{3/2})$**! (Verified in Suites 3 & 6 of [`verify_semantic_wave2.py`](../verification/python/verify_semantic_wave2.py).)

---

## 4. Theorem W2-B: Solving Wave 2 Calibration Exactly in the $\mathbb{F}_q$-DAG / $q$-Way Symbol-Probe Model

Can we eliminate even the $O(\log n\log\log n)$ gate factor and obtain a **single explicit $O(N)$-gate DAG** whose probe lower bound beats **$CN$ probes for every constant $C$ simultaneously**? Below we prove that the answer is **YES** in the arithmetic-DAG / $q$-way symbol-probe model over prime fields $\mathbb{F}_q$ ($q = \Theta(n^2)$), via two clean algebraic building blocks.

### 4.1 Lemma W2-B1 (Exact Schur-Complement Diagonal-Perturbation Rank Supremum)

**Lemma W2-B1 (Repaired & Sharpened per Round-2 Audit).**  
*Let $\mathbb{F}_q$ be any finite field, $m\ge 1$, $W\in\mathbb{F}_q^{m\times m}$ be any fixed matrix, and $y\sim\mathrm{Unif}(\mathbb{F}_q^m)$. Then for every integer $0\le r\le m$:*
$$\Pr_{y\sim\mathrm{Unif}(\mathbb{F}_q^m)}\bigl[\mathrm{rank}(W + \mathrm{diag}(y)) \le r\bigr] \;\le\; q^{-m}\sum_{j=0}^r \binom{m}{j}(q-1)^j \;\le\; \binom{m}{r} q^{-(m-r)}.$$
*The middle expression (the $\mathrm{Bin}(m, 1-1/q)$ CDF) is the exact supremum over all $W\in\mathbb{F}_q^{m\times m}$, attained by every diagonal matrix $W$.*

**Proof (by induction on $m$).**  
Put $F_m(r) := \sup_{W\in\mathbb{F}_q^{m\times m}} \Pr[\mathrm{rank}(W+\mathrm{diag}(y))\le r]$. Dispose of boundary cases first: $F_m(r) = 1$ for $r \ge m$ and $F_m(r) = 0$ for $r < 0$. For $m\ge 1$ and $0\le r < m$, write
$$M(y) := W + \mathrm{diag}(y) = \begin{pmatrix} a + y_1 & u^\top \\ v & W' + \mathrm{diag}(y') \end{pmatrix},$$
where $a = W_{1,1}$, $u,v\in\mathbb{F}_q^{m-1}$, $W'\in\mathbb{F}_q^{(m-1)\times(m-1)}$, and $y'=(y_2,\dots,y_m)$ is independent of $y_1$. Condition on $y_1$:
1. **If $a + y_1 = 0$ (probability $1/q$):** Deleting row $1$ and column $1$ cannot increase rank, so $\mathrm{rank}(M(y))\le r \implies \mathrm{rank}(W'+\mathrm{diag}(y'))\le r$, occurring w.p. $\le F_{m-1}(r)$.
2. **If $s := a + y_1 \neq 0$ (probability $1-1/q$):** Gaussian elimination on pivot $s$ yields $\mathrm{rank}(M(y)) = 1 + \mathrm{rank}((W' - s^{-1}vu^\top) + \mathrm{diag}(y'))$, so $\mathrm{rank}(M(y))\le r \iff \mathrm{rank}(W_s+\mathrm{diag}(y'))\le r-1$, occurring w.p. $\le F_{m-1}(r-1)$.

Thus $F_m(r) \le q^{-1}F_{m-1}(r) + (1-q^{-1})F_{m-1}(r-1)$, which is solved identically by the binomial CDF $B_m(r) = q^{-m}\sum_{j=0}^r \binom{m}{j}(q-1)^j$ with the same boundaries, attained by every diagonal $W$. The coarser right-hand inequality follows by a union bound over $m-r$ prescribed zeros (and is not generally attained even at $W=0$, e.g.\ $3/4 < 1$ at $q=m=2, r=1$). $\square$

### 4.2 Lemma W2-B2 (Field-Independent Explicit $O(n)$-Gate $\delta>45/64$ Code + Greedy Common Basis)

**Lemma W2-B2 (Repaired Field-Independent Construction per Round-2 Audit).**  
*There is an absolute constant $q_0$ such that for every field $\mathbb{F}_q$ with $q \ge q_0$ and every $n\ge 1$, there is an explicit polynomial-time constructible fan-in-$2$ $\mathbb{F}_q$-linear circuit of size $O(n)$ computing $E : \mathbb{F}_q^n \to \mathbb{F}_q^{n'}$ ($n' = O(n)$) with relative minimum distance $\delta > 45/64 > 1/2$. Consequently, for EVERY pair of disjoint coordinate sets $A, B \subseteq [n]$ of equal size $m$, there exists $J \subseteq [n']$ of size $|J| = m$ such that BOTH $E_{J, A}$ and $E_{J, B}$ are invertible.*

**Proof.**  
1. **Field-independent CRVW doubling code:** For sufficiently large dyadic $b$, take a CRVW (2002, §1.1) lossless expander with $b$ left vertices, $b/2$ right vertices, constant left degree $d_0\ge 3$, and $|\Gamma(S)|\ge (7/8)d_0|S|$ for $|S|\le\tau b$ (for an absolute constant $\tau > 0$). Summing incident inputs at each right vertex defines $H_b:\mathbb{F}_q^b\to\mathbb{F}_q^{b/2}$ with at least $2|\Gamma(S)|-d_0|S|\ge 2|S|$ unique-neighbor outputs surviving over **every** field $\mathbb{F}_q$ in $O(b)$ additions. Taking small bases to $(x,x,x,x)$ and setting $v = E^0_{b/2}(H_b x)$, $E^0_b(x) = (x, v, H_{2b}v)$ (lengths $b, 2b, b$) yields relative distance $\delta_0 \ge \tau/4$ and size $T(b)=T(b/2)+O(b)=O(b)$ over every field (zero-padding non-dyadic $n$; for general fields, explicit construction time scales polynomially in $n$ and the field representation length, with prime $q=\Theta(n^2)$ in Theorem W2-B3).
2. **Cohen (2016) spectral amplification + Vandermonde MDS:** Take Cohen's (2016, arXiv:1604.03544) explicit polynomial-time $d$-regular $(n_0,n_0)$-bipartite expander ($n_0=4b$, $d\ge 64/\delta_0$, singular ratio $\le 2\sqrt{d-1}/d\le\sqrt{\delta_0}/4$). By bipartite Expander Mixing, untouched right vertices have fraction $\le 1/16$. Evaluating the degree-$\le(d-1)$ polynomial of incident slots at $4d$ distinct points of $\mathbb{F}_q$ ($q\ge 4d$) gives $\ge 3d+1$ nonzeros per touched vertex, hence $\delta > \frac{15}{16}\cdot\frac{3}{4} = \frac{45}{64} > \frac{1}{2}$ in $O(n)$ gates.
3. **4-line greedy strict-majority common basis:** Given $r<m$ rows simultaneously independent in $A$ and $B$, pick a nonzero annihilator in the $A$-projection and extend by zeros; by $\delta>1/2$, $>n'/2$ rows lie outside the $A$-span. Repeating for $B$ gives a second strict majority; their intersection adds a row simultaneously independent in both projections. Repeat $m$ times. (Also implied by Edmonds's Matroid Intersection Theorem.) $\square$

### 4.3 Theorem W2-B3 (Stronger Replacement up to $T = \lfloor(1/2-\varepsilon)n\log_2(n/S)\rfloor$ Symbol Probes)

*(Note: Astra's Round-2 audit caught two broken estimates in our original BSSV proof of W2-B3 — the $3^n$ cut union bound at $c=n^{-\xi/8}$ and double-spending the density budget — and supplied the following cleaner, strictly stronger 5-step proof that upgrades the symbol-probe bound all the way from $O(N\sqrt{\log N/\log\log N})$ to $\Omega_\xi(N\log N)$!)*

**Theorem W2-B3 (Explicit Linear-Gate $\mathbb{F}_q$-DAG Calibration up to $\Omega(n\log(n/S))$ Symbol Probes).**  
*Let $q = \Theta(n^2)$ be an explicit odd prime, let $E:\mathbb{F}_q^n\to\mathbb{F}_q^{n'}$ ($n'=O(n)$) be the explicit $O(n)$-gate linear code of Lemma W2-B2, and draw independent uniform sources $a\in\{0,1\}$, $x\in\mathbb{F}_q^n$, $y\in\mathbb{F}_q^{n'}$, $z\in\mathbb{F}_q$. Define*
$$Q(x,y) \;:=\; \sum_{r=0}^{n'-1} y_r \cdot (E x)_r^2 \in \mathbb{F}_q, \qquad F(a,x,y,z) \;:=\; a \oplus \mathbf{1}\bigl[Q(x,y) = z\bigr].$$
*Then:*
1. **Explicit linear-size DAG & $O(N)$ sweep:** $F$ is computed by a single explicit fan-in-$2$ $\mathbb{F}_q$-DAG of size $N = C_0 n = \Theta(n)$ (equality via $e=1-(Q-z)^{q-1}$, $F=a+e-2ae$ in $O(\log q)$ gates), admitting an exact sweep in $O(N)$ operations and $O(N\log N)$ bits.
2. **Cheap near-perfect predictor:** Reading only $a$ gives exact accuracy $1 - 1/q = 1 - \Theta(N^{-2})$.
3. **$\Omega(n\log(n/S))$-probe semantic collapse:** Let $1\le S=o(n)$ upper-bound log-width in bits (including persistent control), $\Delta:=n/S$, $\varepsilon\in(0,1/2)$, $a_0:=1/2-\varepsilon$, $T:=\lfloor a_0 n\log_2\Delta\rfloor$, and $m_0:=\lfloor n/(4\Delta^{a_0})\rfloor$. Every $q$-way branching program (even given $(a,y,z)$ for free, with arbitrary nonuniform transitions, rereading, and zero-error randomization) using at most $S$ state bits and $T$ adaptive probes to $x$ has sound coverage $\le 2^{-\Omega_\varepsilon(m_0\log n)}$ and full-coverage accuracy $\le 1-1/q+2^{-\Omega_\varepsilon(m_0\log n)}$. At $S\le N^{1-\xi}$ ($\varepsilon=1/4$), this achieves $T=\Omega_\xi(N\log N)$ symbol probes with both bounds $\le 2^{-\Omega_\xi(N^{1-\xi/2}\log N)}$.

**Proof (5-step random-coloring Cauchy–Schwarz argument, building on BSSV two-foot rectangles).**  
1. **Exact cut union bound:** For each equal-size cut $(A,B)$ of size $m\ge m_0$, fix the common basis $J$ from W2-B2, condition on $y_{[n']\setminus J}$, normalize $M_{A,B}(y)=2E_{:,A}^\top\mathrm{diag}(y)E_{:,B}$ to $W+\mathrm{diag}(y_J)$, and apply W2-B1: $\Pr[\exists m\ge m_0, A, B : \mathrm{rank}(M)\le m/2]\le\sum_{m=m_0}^{\lfloor n/2\rfloor}\binom{n}{m}^2 2^m q^{-m/2}\le 2^{-\Omega_\varepsilon(m_0\log n)}$ (since $\log_2(en/m)\le a_0\log_2 n+O(1)$ and $\log_2 q=2\log_2 n+O(1)$, giving coefficient $2a_0-1+o(1)=-2\varepsilon+o(1)<0$). Fix a good $y$.
2. **Random stretch coloring & Chebyshev balance:** Fix $(a,z)$ and coins (for zero-error randomization, almost every coin fixing is sound on the entire finite domain). Pad early halts and prepend an ignored full scan ($T+n$ slots); split into $R=\lceil\sqrt{\Delta}\rceil$ stretches of max length $b=\lceil(T+n)/R\rceil$; independently color each stretch red/blue. On every fixed input $x$, the red-only indices $A$ (and blue-only $B$) have mean $\mu=\sum_i 2^{-h_i}\ge n/(2\Delta^{a_0})$ and variance $\mathrm{Var}|A|\le b\sum_i h_i p_i\le b\mu\log_2(n/\mu)$, giving relative variance $O(\Delta^{-\varepsilon}(1+\log_2\Delta)^2)=o(1)$. By Chebyshev at tolerance $\Delta^{-\varepsilon/4}$, every individual input $x$ is eligible ($\min(|A|,|B|)\ge m_0$, ratio $\le(1+\Delta^{-\varepsilon/4})/(1-\Delta^{-\varepsilon/4})$) with probability $\ge 1-d$ ($d=o(1)$).
3. **Disjoint exact-exclusive-set rectangle partition:** Fix a coloring and recognized event $D$. Name each eligible run in $D$ by its $R$ boundary states, ordered exact exclusive pair $(A,B)$, and exterior values $x_{[n]\setminus(A\cup B)}$. Replaying red stretches requiring exact query union $[n]\setminus B$ (rejecting forbidden probes) and blue stretches requiring $[n]\setminus A$ uniquely partitions the eligible part of $D$ into at most $2^{SR}\binom{n}{m_1}\binom{n}{m_2}q^{n-m_1-m_2}$ disjoint rectangles per size pair $(m_1,m_2)$.
4. **Cauchy–Schwarz error sum without density cutoff:** Writing $m := \min(m_1, m_2)$, $w=q^{-(n-m_1-m_2)}$, and $p'_i=w\alpha_i\beta_i$, restricting $M_{A,B}$ to an $m \times m$ square minor yields $\mathrm{rank}(M_{A,B}) \ge m/2$, so the character kernel $\chi_u(x_A^\top M_{A,B} x_B)$ ($u\in\mathbb{F}_q^\times$) has squared operator norm $q^{m_1+m_2-\mathrm{rank}(M_{A,B})} \le q^{m_1+m_2-m/2}$, and Fourier inversion bounds conditional error on $R_i$ by $q^{-m/4}/\sqrt{\alpha_i\beta_i}$. By Cauchy–Schwarz and $\sum_i p'_i\le 1$,
   $$\sum_i\left|\Pr[R_i, Q=z] - \frac{p'_i}{q}\right| \;\le\; q^{-m/4}\sum_i\sqrt{w p'_i} \;\le\; q^{-m/4}\sqrt{2^{SR}\binom{n}{m_1}\binom{n}{m_2}},$$
   whose log is at most $(a_0-1/2+o(1))m\log_2 n$ (as $SR=O(n/\sqrt{\Delta})=o(m_0)$). Summing over $\le(n+1)^2$ eligible sizes yields $\tau=2^{-\Omega_\varepsilon(m_0\log n)}$ uniformly in the coloring.
5. **Multiplicative survival:** Letting $\rho=\Pr_x[D]$ and $\theta=\Pr_x[D, Q=z]$, averaging over colorings gives $(1-d)\rho/q - \tau \le \theta \le (\rho/q+\tau)/(1-d)$. Sound $a$ ($\theta=0$) forces $\rho\le q\tau/(1-d)$; sound $1-a$ ($\theta=\rho$) forces $\rho\le\tau/(1-d-1/q)$; full-coverage gain $2\theta-\rho\le 2\tau/(1-d)$. Averaging over coins and $(a,z)$ and adding the bad-seed probability completes the proof. $\square$

---

## 5. Honest Diagnosis of the Remaining Boolean $O(N)$-Gate Frontier

Why does Theorem W2-B3 settle the **$\mathbb{F}_q$-DAG / $q$-way symbol-probe** Wave 2 Calibration Challenge all the way to $\Omega(N\log N)$ symbol probes, while the **Boolean (2-way) bit-probe** version with a single explicit $O(N)$-gate Boolean DAG remains open?
1. **Growing alphabet vs. fixed $q$:** Compiling the $O(n)$-gate $\mathbb{F}_q$-DAG ($q=\Theta(n^2)$) to Boolean gates yields $O(n\log n\log\log n)$ gates on $\Theta(n\log n)$ bits (and encoding uniform field symbols in bits needs a distribution convention), while the Step 4 error sum loses its negative exponent at fixed $q$ with sublinear exclusive sets.
2. **Elementary bounded-degree zero-cross-matrix obstruction (Astra Round-2):** In ANY graph of average degree $D_0$, the $m$ lowest-degree vertices touch at most $D_0 m$ neighbors; whenever $(D_0+2)m \le n$, taking a disjoint $m$-set outside their neighborhood forces the cross-matrix to vanish identically for every edge labeling! Hence this all-cuts rank certificate fails for any fixed bounded-average-degree graph down to $m=o(n)$ (in addition to the $D_0(k) > 2^{\Theta(k^2\log k)} \gg k$ single-scale sparse barrier); this rules out the rank-certificate route on that graph, not arbitrary Boolean algorithms.
3. **Classic Ajtai–BSSV Boolean Frontier:** Even for standard 1-bit decision problems without a rare-exception predicate, **no** explicit $O(N)$-gate Boolean circuit is known to have a super-linear ($CN$-probe for all $C$) time-space lower bound against general Boolean branching programs of space $N^{1/2-\delta}$ — the tightest known explicit Boolean-gate upper bound for BSSV-hard functions is $O(n\log n\log\log n)$ Boolean gates via Cantor–Kaltofen (Theorem W2-A).

Thus Wave 2 reaches the **exact state-of-the-art boundary**:
- **Fully solved up to $T=\lfloor(1/2-\varepsilon)n\log_2(n/S)\rfloor$** ($\Omega_\xi(N\log N)$ at $S\le N^{1-\xi}$) in the $\mathbb{F}_q$-DAG / $q$-way symbol-probe model (Theorem W2-B3).
- **Tightened from $O(n^2)$ to $O(n\log n\log\log n)$** (depth $O(\log n)$) in the Boolean bit-probe model (Theorem W2-A).
- **Zero overclaims:** None of these bounded-state branching-program separations imply general multi-tape Turing-machine lower bounds or $\mathrm{P}\neq\mathrm{PSPACE}$.
