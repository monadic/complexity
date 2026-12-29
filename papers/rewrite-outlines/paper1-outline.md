# Paper 1 · Facts-Only Rewrite Outline (Zero Drafted Prose)

**Target LaTeX:** `published-papers/paper1-certainty-vs-approximation-trees.tex`  
**How to use:** Write or voice-dictate the Abstract (~120–150 words), Introduction, Related Work, and Open Problems fresh from these raw facts — do not look at the existing drafted paragraphs. Keep all theorem labels, exact numbers, and citations unchanged.

---

## Abstract (Target: 120–160 words)
- **Setting:** Level-balanced read-once alternating AND–OR game trees, i.i.d. $\mathrm{Bern}(p)$ leaves ($0<p<1$). Tarsi (JACM 1983): DFS minimizes *expected* leaf queries. Here: *hard deterministic query deadline* $B$, comparing logical certainty (forcing root to $1$, $0$, or $\{0,1\}$) vs.\ Bayesian approximation (Bayes accuracy, posterior Shannon entropy).
- **Headline theorems to mention:**
  1. All-heights, arbitrary-arity 2D-slice no-abandonment ($\Delta(A',B)\succeq 0$; $=0 \iff r(A')=r(B) \iff$ all-zero DFS prefix; Thm 3.2) & all-heights minimum-rank priority for interleaved local-DFS ($\mathrm{OPT}_I=\mathrm{DFS}$ at every height/arity, despite serial incomparability at 64L; Thm 5.1).
  2. Unrestricted max-partner priority settling 2D-slice $\mathrm{OPT}_U=\mathrm{DFS}$ for all depth-3 $(f_1,2,f_3)$ and depth-4 $(f_1,f_2,2,f_4)$ both-children verdicts (Thm 5.3), plus min-rank failure thresholds on unrestricted residuals (8L suboptimal choice among ties; 12L mixed / 16L binary forced higher-rank move at $b=4$, gap $p^3(1-p)$; Prop 5.4).
  3. Unrestricted $\mathrm{OPT}_U=\mathrm{DFS}$ on complete even-height binary $\mathcal{T}_{2h}$ under geometric deadlines (Thm 4.1), exact deadlines $\{2^h, 2^h+1, 2^h+2, N-2, N-1\}$ (Thm 4.2), and rare-event leading-log equivalence $-\ln D\sim -\ln P$ via $s^2\sigma_s^2\le 2H(s)$ (golden exponent $\alpha=\ln 2/\ln(\phi^2/2)\approx 2.57411$; Thm 4.3).
  4. Four structural obstructions (Thm 5.5): active pairs, exact minimal interleaving threshold = 7L reduced / 6L unreduced, $T_{13}$, $T_9$.
  5. Myopic 1-step Max-MI = DFS at all heights/priors (Thm 6.1), whereas multi-step lookahead on $\mathcal{T}_4(\phi^{-2})$ strictly outperforms DFS on Bayes accuracy ($B=4..12$, peak $1398-2262q\approx 0.0071174$ at $B=7$) and posterior entropy ($B=3..12$, peak reduction $\approx 0.0109151$ bits at $B=6$; Prop 6.2).

## Section 1 · Introduction
- **Model convention:** $\mathcal{T}_{2h}$, $N=4^h$ leaves, bottom OR, root AND. Golden point $p^*=\phi^{-2}=(3-\sqrt{5})/2$, $\Pr[\mathrm{root}=1]=p^*$.
- **5-resource table on $\mathcal{T}_{2h}(p^*)$:**
  - Deterministic space: $O(\log N)$ (DFS)
  - Nondeterministic query time: $\sqrt{N}=2^h$
  - Bayesian expected time: $\phi^{2h}=N^{\log_2\phi}\approx N^{0.6942}$ (Tarsi 1983)
  - Worst-case randomized zero-error time: $\Theta(N^{\log_2((1+\sqrt{33})/4)})$, exponent $\approx 0.7537$ (Saks–Wigderson 1986)
  - Worst-case deterministic time: $\Theta(N)$
- **Central question:** Under a fixed budget $B$, when does adaptive interleaving outperform DFS?
- **Contrast (2 key points):**
  - Certainty resists interleaving: leading-log equivalence (Thm 4.3), all-heights interleaved-DFS optimality (Thms 3.2, 5.1), unrestricted depth-3 $(f_1,2,f_3)$ / depth-4 $(f_1,f_2,2,f_4)$ (Thm 5.3), geometric & endpoint deadlines (Thms 4.1–4.2), exact computational checks through 32L slices + 64L YES slices + 64L 8-block symmetric slices + 64L fixed-$p$ ($p=1/2$ exact, $<8\times 10^{-18}$ at $p^*$).
  - Bayesian approximation rewards lookahead: Prop 6.2 outperforms DFS & myopic MI (Thm 6.1) on $\mathcal{T}_4(p^*)$. Scope caveat: separates policy families, NOT an all-$O(\log N)$-space lower bound.

## Section 1.1 · Related Work (13 citations — keep all cited)
- Game trees: Saks–Wigderson `\cite{SW1986}`, Santha `\cite{Santha1995}`, Tarsi `\cite{Tarsi1983}`.
- Stochastic Boolean Function Evaluation (SBFE): Boros–Ünlüyurt `\cite{BorosUnluyurt1999,BorosUnluyurt2000}`, Kaplan–Kushilevitz–Mansour `\cite{KaplanKM2005}`, Deshpande–Hellerstein–Kletenik `\cite{DHK2016}`, Allen–Hellerstein–Kletenik–Ünlüyurt `\cite{AHKU2017}`, Hellerstein–Kletenik–Liu–Witter `\cite{HKLW2022}`, Greiner–Hayward–Jankowska–Molloy `\cite{GHJM2006}` (unbalanced DFS suboptimality; DAG NP-hardness).
- Priority indices: Gittins `\cite{Gittins1979}`, Dumitriu–Tetali–Winkler `\cite{DTW2003}`.
- Budgeted active learning / adaptive submodularity: Golovin–Krause `\cite{GolovinKrause2011}`.

## Section 7 · Open Problems (3 items)
1. Complete binary alternating trees, unrestricted $\mathrm{OPT}_U=\mathrm{DFS}$ at depth $\ge 6$ (internal splitting inside 8-leaf blocks still open).
2. Structural characterization of $\mathrm{OPT}_I=\mathrm{DFS}$ on unbalanced read-once formulas (beyond Thm 5.5(3)–(4)).
3. Bounded-state semantic certainty vs.\ approximation on shared-node DAGs when every persistent state bit is charged.

## Standard Back Matter (Already Inserted)
- `Code and Reproducibility` (Python 3 stdlib + `slice.cpp`, `sixtyfour.cpp`, `fair64.txt`, `golden64.txt`).
- `Acknowledgments and AI-Assistance Disclosure` (arXiv-compliant).
