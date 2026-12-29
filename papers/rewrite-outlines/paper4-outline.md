# Paper 4 · Facts-Only Rewrite Outline (Zero Drafted Prose)

**Target LaTeX:** `published-papers/paper4-structural-vs-semantic-certainty-bounded-state.tex`  
**How to use:** Write or voice-dictate the Abstract (~140–180 words), Introduction, Related Work, and Open Problems fresh from these raw facts — do not look at the existing drafted paragraphs. Keep all theorem labels, exact hypotheses, and citations unchanged.

---

## Abstract (Target: 140–180 words)
- **Theme:** Workspace-limited separation between near-perfect Bayesian prediction and sound logical certainty under a linear hard deadline — contrasting *structural black pebbling* on shared-node DAGs against *order-free bounded-state semantic computation* (branching programs charging every persistent state bit).
- **Part 1 — Structural pebbling (Sec 3):**
  - Tightened Bit-Reversal DAG bound $T(BR_n,s)\ge n+\frac{2n^2}{9(s+1)}$ (valid with sliding, $3(s+1)\le n$; Thm 3.2).
  - Separation on uniform family $\mathcal{M}_{n-1,n}(1/\log_2 n)=\mathrm{MAJ}_{n-1}(BR_n)$ (Thm 3.3, Cor 3.4): $n+O(\log n)$ pebbles certify $100\%$ in $O(N)$; 4 memoryless marker pebbles achieve accuracy $1-\frac{1}{\pi}\arcsin\sqrt{q}+O(m^{-1/2})\to 1$ in $m(n+2)$ placements; optimal all-history semantic certification with $2\le s=O(N^{1/2-\delta})$ pebbles at clock $CN$ ($C\ge 2$) satisfies $-\ln P_{\mathrm{cert}}\sim q^2 m/2$.
  - Explicit pure-Boolean bit-reversal XOR DAG satisfies the identical physical separation while admitting a semantic evaluation using $O(N)$ probes and $O(\log N)$ bits (Prop 3.5, plus exact 2-pebble 4-read 16/16 prediction vs.\ 0/16 non-sliding root placement on `Cyclic-Butterfly-4`).
- **Part 2 — Boolean semantic certainty & $(\mathbb{Z}/4\mathbb{Z})[X]$ circuit (Sec 4):**
  - Shifted-Hankel checksum exception $F=a\oplus\mathbf{1}[Q(x,y)=z]$: 1-bit read of $a$ gives accuracy $1-2^{-\lceil\sqrt{n}\rceil}$; every $Cn$-probe $o(n)$-bit Boolean BP has sound coverage $\le 2^{-\Omega_C(n)}$, and at $n^{1-\xi}$ bits and $c_0 n\sqrt{\log n/\log\log n}$ probes $\le 2^{-n^{1-\xi/2}}$ (Thm 4.1).
  - Single squaring in $(\mathbb{Z}/4\mathbb{Z})[X]$ + Cantor–Kaltofen shrinks explicit Boolean DAG size from $O(n^2)$ to $O(n\log n\log\log n)$ gates and $O(\log n)$ depth (Thm 4.2; ratio to growing-$k$ clock $= O(\sqrt{\log n}(\log\log n)^{3/2})$).
- **Part 3 — Exact linear-gate $\mathbb{F}_q$-DAG calibration (Sec 5):**
  - Odd prime $q=\Theta(n^2)$: exact Schur-complement binomial-CDF rank supremum $\Pr[\mathrm{rank}(W+\mathrm{diag}(y))\le r]\le q^{-m}\sum_{j=0}^r\binom{m}{j}(q-1)^j\le\binom{m}{r}q^{-(m-r)}$ (Lemma 5.1) + field-independent CRVW doubling / Cohen expander / Vandermonde MDS code ($\delta>45/64>1/2$) + greedy strict-majority common basis (Lemma 5.2).
  - Single explicit $O(N)$-gate $\mathbb{F}_q$-DAG, $O(N)$ sweep, 1-probe accuracy $1-\Theta(N^{-2})$; random stretch coloring + disjoint-rectangle Cauchy–Schwarz proves sound coverage and advantage above $1-1/q$ are $\le 2^{-\Omega_\varepsilon(m_0\log n)}$ up to $T=\lfloor(1/2-\varepsilon)n\log_2(n/S)\rfloor$ adaptive symbol probes ($\Omega_\xi(N\log N)$ at $S\le N^{1-\xi}$; Thm 5.3).

## Section 1 · Introduction
- **Contrast with read-once trees:** On read-once balanced trees, $O(\log N)$-space DFS matches optimal leading-log certainty while multi-step lookahead interleaving improves Bayesian prediction on balanced examples. For the shared-node DAG families studied here, the picture inverts: tiny memory predicts with accuracy $1-o(1)$, while sound certainty demands polynomial memory.
- **Why structural $\neq$ semantic:** Classical black pebbling restricts physical evaluation order along edges; Prop 3.5(3) shows a pure-Boolean DAG with $\Omega(N^2/s)$ physical cost can still evaluate in $O(N)$ probes and $O(\log N)$ bits semantically. Genuine separations require charging every persistent state bit in an order-free branching program.
- **3-part roadmap:** Sec 3 (structural pebbling + XOR countercontrol), Sec 4 (Boolean shifted-Hankel + $O(n\log n\log\log n)$ circuit), Sec 5 (linear-gate $\mathbb{F}_q$-DAG up to $\Omega(n\log(n/S))$ probes + Boolean Ajtai–BSSV frontier in Rem 5.4).

## Section 1.1 · Related Work (11 citations — keep all cited)
- Black pebbling & Bit-Reversal DAG: Cook `\cite{Cook1974}`, Paul–Tarjan `\cite{PaulTarjan1978}`, Lengauer–Tarjan `\cite{LengauerTarjan1982}`.
- Branching-program time-space trade-offs: Ajtai `\cite{Ajtai1999}`, Beame–Saks–Sun–Vee `\cite{BSSV2003}`.
- Polynomial multiplication over arbitrary algebras: Cantor–Kaltofen `\cite{CantorKaltofen1991}`.
- Expander codes, lossless/spectral expanders & matroid intersection: Spielman `\cite{Spielman1996}`, Capalbo–Reingold–Vadhan–Wigderson `\cite{CRVW2002}`, Cohen `\cite{Cohen2016}`, Alon–Chung `\cite{AlonChung1988}`, Edmonds `\cite{Edmonds1970}`.
- Explicit scope boundary: black-pebble and bounded-state BP models only; does NOT imply unrestricted multitape Turing-machine separations.

## Section 6 · Open Problems (3 items)
1. Boolean gate count: reduce explicit Boolean circuit size in Thm 4.2 to match the probe lower bound in Thm 4.1(3).
2. Streaming: explicit $O(N)$-gate Boolean DAG separating $C$-pass streaming (or read-$C$ BPs) of space $N^{1/2-\delta}$ for all constants $C$.
3. Algebraic catalytic pebbling: lift Sec 3 structural bounds to algebraic pebble games with linear/low-degree catalytic superpositions.

## Standard Back Matter (Already Inserted)
- `Code and Reproducibility` (Python 3 stdlib suites in `github.com/monadic/complexity`).
- `Acknowledgments and AI-Assistance Disclosure` (arXiv-compliant).
