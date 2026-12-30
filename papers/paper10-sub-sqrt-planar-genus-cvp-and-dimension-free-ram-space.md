# Paper 10 · Oracle-Free Sub-Square-Root Space Evaluation of Bounded-Genus Circuits and Dimension-Free $T^{2/3}$ Space Simulation of Multidimensional Turing Machines and RAMs

**Author:** Alexis Richardson, ConfigHub Inc. (`github.com/monadic/complexity`), with AI research assistance from Gemini Neon, ChatGPT Astra, and Claude Fable (Rev. 2, December 2026)  
**Target arXiv Categories:** `cs.CC`, `cs.DS`, `math.CO`  
**arXiv LaTeX Source:** [`paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.tex`](paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.tex) · **PDF:** [`paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.pdf`](https://monadic.github.io/complexity/pdfs/paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.pdf)

---

## 1. The New Idea in Plain English

Williams (STOC 2025) combined Cook and Mertz's catalytic tree evaluation with block-respecting schedules to simulate 1D multitape $\mathrm{DTIME}(T)$ in $O(\sqrt{T\log T})$ deterministic space. For circuits, classical Lipton-Tarjan pebbling evaluates planar circuits of $T$ gates in $O(\sqrt{T})$ space, and Shalunov (CCC 2026) evaluates general circuits of $T$ gates in $O(\sqrt{T\log T})$ space.

Two natural questions arise immediately:
1. **Can planar and bounded-genus circuits be evaluated strictly below $T^{1/2}$ space with NO embedding, NO uniformity oracle, and arbitrary fan-out?**
2. **For Turing machines in dimension $d\ge 2$ and RAMs, where Williams's spatial-block bound $(T\log T)^{d/(d+1)}$ approaches $T^1$ as $d$ grows, can we decouple space from dimension completely?**

Paper 10 answers both questions affirmatively:
- Every explicitly given fan-in-2 $(\tilde{g},k)$ apex circuit (covering all planar, bounded-genus, orientable $(g,k)$ apex, and apex-grid circuits, with arbitrary fan-out and no embedding given) evaluates in deterministic space $O_{\tilde{g},k}(T^{2/5}(\log T)^{1/5})$. This lowers the polynomial exponent from $1/2$ to $2/5$.
- Slicing execution **temporally** into sparse epochs of $b$ steps bypasses spatial geometry altogether. This simulates non-oblivious multidimensional Turing machines (with $p$ tapes and $h$ heads in dimension $d$) and Bit-RAMs in $O_{k,d}(T^{2/3}(\log T)^{1/3})$ space, and Word-RAMs in $O(T^{2/3}\log T)$ space, uniformly across every dimension $d\ge 1$.
- The analysis isolates **short rereads** (reading a cell written fewer than $b$ steps earlier) as a sharp boundary: eliminating short rereads immediately restores $O_{k,d}(\sqrt{T\log T})$ space using only **two** catalytic banks.

---

## 2. Headline Results (Compared to Prior Work)

Building on Lipton-Tarjan (1979/1980), Reingold (2008), Allender-Mahajan (2004), Alon-Seymour-Thomas (1990), Cook and Mertz (2024), Williams (2025), Shalunov (2026), and Anthropic Crypto-Note 000162 (Dec. 2026, with explicit credit and zero priority claim on the $T^{2/3}$ RAM exponent):

| Paper Result | Core Statement | Comparison & Obstructions |
|---|---|---|
| **Catalytic Separator-to-Space Law (Thm. 1.1; Sec. 2)** | Any bounded-fan-in DAG of $T$ vertices with an $O(B)$ space hereditary $\gamma$ separator and incoming-boundary $s$ division oracle evaluates via 4-bank $\mathbb{F}_{2^{2w}}$ epoch-batching in $O_\gamma(T^{\frac{2\gamma}{2+\gamma}}(\log T)^{\frac{\gamma}{2+\gamma}})$ space. | Strictly below $T^{1/2}$ whenever $\gamma<2/3$; improves non-catalytic $O(T^\gamma)$ for all $\gamma\in(0,1)$. Resolves a 5-vertex undirected-boundary collision via directed incoming boundaries $D(v)$. Gives $O(T^{1/2}(\log T)^{1/4})$ for oblivious 2D single-tape TMs. |
| **Oracle-Free $(\tilde{g},k)$ Apex & Few-Hub Minor-Free `CVP` (Thm. 1.2; Sec. 3)** | Every explicitly given fan-in-2 $(\tilde{g},k)$ apex circuit of $T$ gates (arbitrary fan-out, no embedding or apex set) evaluates in $\mathrm{DSPACE}(O_{\tilde{g},k}(T^{2/5}(\log T)^{1/5}))$. Every $K_h$ minor-free circuit with $k_\Delta$ hubs of fan-out $>\Delta$ evaluates in $\mathrm{DSPACE}(O_{h,\Delta}(T^{2/5}(\log T)^{7/5})+k_\Delta+O(\log T))$. | Decreases the polynomial exponent from $1/2$ (Lipton-Tarjan planar $O(\sqrt{T})$; Shalunov general $O(\sqrt{T\log T})$) to $2/5$. Two obstructions sharpen the many-hub frontier: any connected gadget of degree $\le D$ replacing the $h\times h$ apex-grid hub forces a $K_{\Omega(\sqrt{h}/(D\sqrt{\log h}))}$ minor (Thm. 3.12), and Cauchy-Schwarz bounds the stored-list log factor from below by $(\log T)^{7/5}$ ($\kappa=7$ optimum; Prop. 3.13). |
| **Single-Head Dimension $d$ Ladder & Dimension-Free $T^{2/3}$ RAM Simulation (Thm. 1.3; Props. 4.1, 4.2, and 4.5)** | Single-writable-head TMs in dimension $d$ run in $O_d(T^{\frac{2d}{3d+2}}(\log T)^{\frac{3d}{3d+2}})$ ($O(T^{2/5}(\log T)^{1/5})$ at $d=1$). Non-oblivious TMs in dimension $d$ (with $p$ tapes and $h$ heads) and Bit-RAMs run in $O_{k,d}(T^{2/3}(\log T)^{1/3})$ space; logarithmic Word-RAMs run in $O(T^{2/3}\log T)$ space (sharpening Note 000162 Thm. 1.1 by $\log T$; single-bank compression in Rem. 4.3). | Improves Williams Thm. 1.5 for every $d\ge 2$. A second writable head simulates 2-tape 1D TMs in $2T$ steps and obstructs spatial tiling (Prop. 4.2). Inside the sparse-epoch round design, neither unequal rounds nor unequal epochs improve below $(3/2^{1/3})(\kappa agT^2)^{1/3}$ (Prop. 4.5). |
| **Oblivious RMW, Two-Bank No-Short-Reread Diagnostic, & $\mathrm{DSPACE}(n)$ Separations (Thms. 1.4 and 1.5; Cor. 1.6)** | Oblivious TMs in dimension $d$ and Bit-RAMs (via compulsory RMW normalization), as well as *non-oblivious* TMs in dimension $d$ and Bit-RAMs with no write-to-read gap $<b$, run in $O_{k,d}(\sqrt{T\log T})$ space (Word-RAMs in $O(\sqrt{T}\log T)$), using only **two** catalytic banks for Thm. 1.5. | Unconditional separations: $\mathrm{DSPACE}(n)\not\subseteq\mathrm{DTIME}_{\mathrm{Bit\text{-}RAM}}(o(n^{3/2}/\sqrt{\log n}))$ and $\not\subseteq\mathrm{DTIME}_{p,h,d\mathrm{D}}(o(n^{3/2}/\sqrt{\log n}))$ ($o(n^{3/2}/\log^{3/2}n)$ Word-RAM; $o(n^2/\log n)$ and $o(n^2/\log^2 n)$ without short rereads). |

---

## 3. Why It Works (Conceptual Mechanism)

1. **Four-Bank Catalytic Epoch-Batching & Directed Incoming Boundaries:** Batching $w$ boundary evaluations per epoch across four $\mathbb{F}_{2^{2w}}$ dirty banks trades bank width $B\sim s^\gamma$ against epoch-tree suspended-frame bits $(T/s^{1-\gamma})/\sqrt{B}$, optimizing at $T^{2\gamma/(2+\gamma)}$ ($T^{2/5}$ at $\gamma=1/2$). Directed incoming boundaries $D(v)$ eliminate undirected cycles. Tagging disconnected Phase-1 leaves by `(Phase1_leaf_path, min(R))` prevents the $\Theta(T)$ checkerboard potential blowup, while fan-in-2 minor contraction bounds total incoming boundaries without rewriting high-fan-out hubs.
2. **Embedding-Free $(\tilde{g},k)$ Apex Planarization:** Guessing $k$ apex vertices plus at most $2\tilde{g}$ root-to-endpoint tree paths slices every handle of a surface of genus $\tilde{g}$. The descriptor uses only $O_{\tilde{g},k}(\log T)$ bits and never builds a surface embedding.
3. **Sparse Time Epochs & Zero-Padding Lagrange Safety:** Slicing execution into time epochs of $b$ steps with tail-iterative `CleanLastWrite` bypasses spatial geometry in dimension $d$ completely. Zero-padding chunks so $w\mid B$ ensures $\sum_{a\in\mathbb{F}_Q} L_a\equiv 1$ cancels unused Lagrange chunks, avoiding a $Q-2^{n_b}$ partial-chunk degree leak. Eliminating short rereads ensures every read sees either an initial symbol or a write from a finished earlier epoch, collapsing the simulator to two banks and $O(\sqrt{T\log T})$ space.

---

## 4. Scope and Open Questions

- **Scope:** All results are deterministic *space* upper bounds (lexicographic descriptor searches run in superpolynomial time; fixed constants $(\tilde{g},k)$, $(h,\Delta)$, $(p,h,d)$). No bound improves Williams's $O(\sqrt{T\log T})$ for general 1D multitape $\mathrm{DTIME}(T)$, separates $\mathrm{P}$ from $\mathrm{NP}$, or supplies an alternation-trading speedup rule (Rem. 4.6).
- **Open Questions:**
  1. **Unbounded-fan-out $K_h$ minor-free circuits with many hubs:** Does every connected $K_h$ minor-free graph admit a verifiable separator descriptor of $O_h(\sqrt{N}\cdot\mathrm{polylog}\,n)$ bits (or $O_h(\log T)$ bits), removing both the hub cap and the $\log^{6/5}T$ gap? *(Resolved in Paper 14!)*
  2. **Improving below $T^{2/3}$ for Bit-RAMs or $d\ge 2$ multitape TMs:** Can an epoch of $b$ steps with arbitrary intra-window short rereads be simulated at stack cost $o(\sqrt{b\log T})$ per epoch?
  3. **Improving below $T^{1/2}$ for 2D single-tape TMs:** At $\gamma=2/3$, both Theorem 1.1 and Theorem 1.3(1) stall at exponent $1/2$; can 2D single-tape TMs (even oblivious ones) be simulated in $O(T^{1/2-\varepsilon})$ space?

---

## 5. Executable & Formal Verification (PDF, Python, Pure Lean 4)

- **Manuscript & PDF:** [`paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.tex`](paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.tex) · [`paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.pdf`](https://monadic.github.io/complexity/pdfs/paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.pdf) (recompiled cleanly via Tectonic with `0` errors and `0` warnings).
- **Python 3 Verification Suites (stdlib only, `python3 -B`):**
  - `verify_planar_cvp_multihead_and_stack_book.py` (`4,871` checks and over `4.79M` live zero-copy catalytic calls): all `10/10` Lipton-Tarjan Phase 1+2 branches, `849,014` planar `CVP` calls, `412,870` aliased 2-head 2D TM calls, `3,378,996` in-bank Bit-RAM calls, and `154,160` oblivious RMW `LinearExtract` calls.
  - `verify_paper10_11_rev2_apex_short_reread_and_golden_ratio.py` (Suites 1 to 3): $(\tilde{g},k)$ apex & few-hub `CVP`, apex-grid splitting, $\mathbb{F}_{64}$ partial-chunk DFT degree leak (`13>7`, `26>14`), round-design $2/3$ ceiling, and live 2-bank Theorem 1.5 execution (`14,669` calls, `1,035` mid-epoch restores, gap-1 negative control).
  - Companion standalone verification suites (Section 5.1): four-bank epoch-batching and dimension $d$ separator suite (`135,809` checks, `1,075,623` nested $\mathbb{F}_{16}$ calls), genus-planarization and cluster-partition suites (`2,160` + `46,452` checks), independent sparse-epoch and splitting suites (`4,693,426` + `36,350` assertions), and Rev. 2 control suite (`6,728` checks).
- **Pure Lean 4.37.1 Mechanization (zero imports, zero Mathlib, zero `sorry`, standard Lean core axioms only):**
  - `GeometricCatalyticSimulation.lean` (`2,842` lines, `109` theorems and lemmas, `8` flagship theorems): `thm_char2_catalytic_extraction` ($\mathbb{F}_{16}$ constant-term extraction), `thm_three_bank_restoration` (3-bank and 1-bank restoration), sparse-epoch degree safety (`eq:sparse-epoch-deg`), `thm_five_vertex_directed_boundary` (`[propext]` only), `thm_planar_fanout_size_degree` ($\lvert V'\rvert\le 3\lvert V\rvert, \Delta\le 4$), `thm_exponent_dominance_hierarchy`, `thm_saddle_balance` (AM-GM balances), and `thm_euler_genus_planarization_bound` (Euler-characteristic edge-partition arithmetic forcing $g_M=0,b=1$, plus BFS light-level bounds).
