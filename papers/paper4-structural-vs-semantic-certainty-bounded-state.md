# Paper 4 · Structural versus Semantic Certainty Under Hard Deadlines and Bounded State

**Author:** Alexis Richardson, ConfigHub Inc. (`github.com/monadic/complexity`), with AI research assistance from Gemini Neon, ChatGPT Astra, and Claude Fable (December 2026)  
**Target arXiv Categories:** `cs.CC`, `cs.DS`  
**arXiv LaTeX Source:** [`paper4-structural-vs-semantic-certainty-bounded-state.tex`](paper4-structural-vs-semantic-certainty-bounded-state.tex) · **PDF:** [`paper4-structural-vs-semantic-certainty-bounded-state.pdf`](https://monadic.github.io/complexity/pdfs/paper4-structural-vs-semantic-certainty-bounded-state.pdf)

---

## 1. The New Idea in Plain English

Paper 1 separated Bayesian prediction from logical certainty on read-once game trees. What changes when nodes are shared in a **circuit (DAG)** and every bit of persistent memory is charged?

Two distinct models govern this setting:
- **Structural pebble games**, where a solver must follow the graph topology and physically place a pebble on the root node.
- **Order-free bounded-state semantic computation** (branching programs), where a solver can probe any input in any order and use arbitrary internal logic, paying only for its state bits $S$ and total probes $T$.

Paper 4 first shows that structural pebbling hardness does **not** automatically carry over to semantic certainty. In an explicit Boolean XOR example, pairing repeated parities permits an alternative evaluation order under direct state accounting.

Paper 4 then constructs explicit **order-free semantic separations** on low-gate Boolean and $\mathbb{F}_q$ DAGs. Reading a single bit already predicts the output with accuracy $1-2^{-\sqrt{n}}$ (or $1-1/q$). Yet every adaptive bounded-state branching program running under a linear probe deadline (or $\Omega(n\log(n/S))$ symbol probes over $\mathbb{F}_q$) achieves exponentially vanishing sound certification probability.

---

## 2. Headline Results (Compared to Prior Work)

Building on classical black-pebbling time-space tradeoffs (Lengauer-Tarjan, Hopcroft-Paul-Valiant), Cantor-Kaltofen polynomial multiplication, and CRVW/Cohen expander codes, Paper 4 proves three main separations:

| Model / Result | Core Separation | Explicit Construction & Parameters |
|---|---|---|
| **Structural Black-Pebbling Separation (Thms. 3.2 and 3.3; Cor. 3.4; Prop. 3.5)** | Bit-Reversal lower bound $T(\mathrm{BR}_n,s)\ge n+\frac{2n^2}{9(s+1)}$ (valid with sliding for $3(s+1)\le n$). On $\mathcal{M}_{n-1,n}(1/\log_2 n)$, 4 memoryless marker pebbles (`MPebble`) reach accuracy $1-\frac{1}{\pi}\arcsin\sqrt{q}+O(m^{-1/2})\to 1$ in $m(n+2)$ steps, whereas all-history semantic certification with $2\le s=O(N^{1/2-\delta})$ pebbles at clock $CN$ obeys $-\ln P_{\mathrm{cert}}\sim q^2 m/2$. | Includes pure-Boolean controls (`Cyclic-Butterfly-4`: 2-pebble, 4-read `16/16` predictor vs. `0/16` non-sliding root placement), golden-tree percolation ($z'=p^*-(t-2tz+z^2)^2$), and the Boolean XOR example separating structural pebbling from semantic certainty. |
| **Order-Free Boolean Semantic Certainty & $O(n\log n\log\log n)$ Gate Hankel Circuit (Thms. 4.1 and 4.2)** | Shifted-Hankel checksum exception rule $F = a \oplus \mathbf{1}[Q(x,y)=z]$ ($n_y=2n+L-2$) has 1-bit accuracy $1-2^{-\lceil\sqrt{n}\rceil}$ versus sound certification $\le 2^{-\Omega_C(n)}$ for every Boolean branching program using $Cn$ probes and $o(n)$ bits (and $2^{-n^{1-\xi/2}}$ at $n^{1-\xi}$ bits and $c_0 n\sqrt{\log n/\log\log n}$ probes). | One squaring in $(\mathbb{Z}/4\mathbb{Z})[X]$ (reading the high bit directly) plus Cantor-Kaltofen cuts explicit fan-in-2 Boolean size from $O(n^2)$ to $O(n\log n\log\log n)$ gates and depth $O(\log n)$. |
| **Linear-Gate $\mathbb{F}_q$ DAG Calibration up to $\Omega(n\log(n/S))$ Probes (Lems. 5.1 and 5.2; Thm. 5.3)** | Explicit $O(N)$ gate $\mathbb{F}_q$ DAG ($q=\Theta(n^2)$, $Q(x,y)=\sum_r y_r(Ex)_r^2$) where for any log-width $1\le S=o(n)$ and $\varepsilon\in(0,1/2)$, every branching program over $\mathbb{F}_q$ using $T=\lfloor(1/2-\varepsilon)n\log_2(n/S)\rfloor$ adaptive symbol probes has sound coverage and prediction advantage above $1-1/q$ bounded by $2^{-\Omega_\varepsilon(m_0\log n)}$. | Uses exact Schur-complement binomial-CDF rank bound $\Pr[\mathrm{rank}(W+\mathrm{diag}(y))\le r]\le q^{-m}\sum_{j=0}^r\binom{m}{j}(q-1)^j$, self-contained field-independent $O(n)$ gate CRVW/Cohen expander-MDS code ($\delta>45/64>1/2$), and greedy strict-majority common-basis extraction. |

---

## 3. Why It Works (Conceptual Mechanism)

1. **Aligned Power-of-Two Carry Blocks & Empty Segments:** Inside an aligned power-of-two block of a bit-reversal graph, the high address bits remain fixed while the low bits sweep all patterns. That creates widely spaced dependencies. A small pebble set cannot hold those dependencies simultaneously and must recompute earlier nodes from scratch.
2. **Rare-Checksum Exception Rule:** In $F = a \oplus \mathbf{1}[Q(x,y)=z]$, outputting the first bit $a$ directly is already accurate with probability $1-2^{-L}$. Certifying that answer, however, requires ruling out a checksum match across *every* compatible input. Squaring a binary polynomial over $(\mathbb{Z}/4\mathbb{Z})[X]$ isolates the cross-term carry directly in the high bit, eliminating the quadratic gate blowup.
3. **Random Stretch Coloring & Disjoint-Rectangle Cauchy-Schwarz:** For the linear-gate $\mathbb{F}_q$ DAG, randomly coloring time stretches and recording boundary states and query sets splits eligible inputs into disjoint rectangles. On each rectangle, the Schur-complement rank bound ensures the quadratic form retains high rank with high probability. Consequently, no small-width branching program can pack substantial mass into monochromatic certificates.

---

## 4. Scope and Open Questions

- **Scope:** Structural pebble separations compare policies under graph-topology pebbling; semantic separations govern arbitrary nonuniform adaptive branching programs charging all persistent state bits $S$ and probes $T$. The $\mathbb{F}_q$ DAG superlinear probe bound operates over a large alphabet $q=\Theta(n^2)$ with symbol probes of branching degree $q$.
- **Open Questions:**
  1. **Boolean gate count:** Can the $O(n\log n\log\log n)$ Boolean circuit size of Theorem 4.2 be reduced to $O(n)$ gates while matching the probe lower bound of Theorem 4.1(3)?
  2. **Multi-pass streaming:** Does an explicit $O(N)$ gate Boolean DAG achieve an exponential certainty-versus-prediction separation against every streaming algorithm making $C$ passes in space $N^{1/2-\delta}$ simultaneously for all constants $C$?
  3. **Algebraic catalytic pebbling:** How do structural pebble bounds behave when linear or low-degree catalytic register superpositions are permitted? (Developed in Paper 6.)

---

## 5. Executable & Formal Verification (PDF, Python, Pure Lean 4)

- **Manuscript & PDF:** [`paper4-structural-vs-semantic-certainty-bounded-state.tex`](paper4-structural-vs-semantic-certainty-bounded-state.tex) (compiled cleanly via Tectonic to `paper4-structural-vs-semantic-certainty-bounded-state.pdf`).
- **Python 3 Verification Suites (stdlib only, `python3 -B`):**
  - `verify_bayesian_dag_pebbling.py`: Bit-Reversal DAG pebbling bounds, `Cyclic-Butterfly-4` `16/16` vs. `0/16` controls, golden-tree percolation, and the Boolean XOR separation control.
  - `verify_semantic_wave2.py`: $(\mathbb{Z}/4\mathbb{Z})[X]$ shifted-Hankel squaring identity, exact Schur-complement binomial-CDF rank bounds, CRVW/Cohen expander-MDS distance checks ($\delta>45/64$), and random-coloring rectangle controls.
- **Pure Lean 4.37.1 Mechanization:** None for Paper 4; all finite controls, integer-certified binomial bounds, and algebraic checks are executed in Python 3.
