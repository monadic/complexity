# Sub-Square-Root Deterministic Space for Non-Oblivious One-Tape Turing Machines, Serret-Tower Reversal Compression, and Hybrid-Memory Phase Diagrams

**Author:** Alexis Richardson, ConfigHub Inc. (`github.com/monadic/complexity`), with AI research assistance from Gemini Neon, ChatGPT Astra, and Claude Fable (December 2026)  
**Target arXiv Categories:** `cs.CC`, `cs.DS`, `math.CO`  
**Compiled PDF:** [`paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.pdf`](https://monadic.github.io/complexity/pdfs/paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.pdf)  
**arXiv LaTeX Source:** [`paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.tex`](paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.tex)

---

## 1. The New Idea in Plain English

Paterson's classic 1972 simulation evaluates every single-work-tape Turing machine running in time $T$ using $O(\sqrt{T})$ deterministic space, without catalytic memory. That matches the square-root exponent of Williams's 2025 general multitape theorem. Can catalytic memory break $O(\sqrt{T})$ polynomially for *arbitrary non-oblivious* offline single-work-tape machines, with no fixed head schedule, no planar circuit pre-compilation, and no external separator oracle?

Paper 15 answers yes and maps the surrounding hybrid-memory and reread-surprise frontier. Paterson's shifted tiling guarantees a low-crossing shift $r^*$ with at most $\lfloor T/a\rfloor$ tile crossings for every data-dependent head path. Testing candidate shifts directly alongside 4-bank characteristic 2 catalytic epoching gives space about $T^{2/5}$, a factor of about $T^{1/10}$ below Paterson's bound. The exponent $2/5$ for this model was first published by OpenAI (`github.com/openai/math`, October 2026); this paper gives the explicit logarithmic factor. Closed-form packed Lagrange indicators and 3-element $S_3$ extraction yield $O(T^{2/5}\log^{3/5} T)$ space (and $O(T^{2/5}\log^{1/5} T)$ on combined single-tape Model A).

Three further advances build directly on this engine:
- Layering seam crossings by global reversal count and nesting over odd-degree Serret trinomial towers breaks $T^{2/5}$ down to $T^{3/8}$ and $o(D_{\mathrm{rev}})$ without obliviousness.
- The same method maps the full non-oblivious hybrid-memory phase diagram across caches, sparse RAMs, asymmetric two-tape machines, and joint write-and-reread Bit-RAMs.
- Inverting these simulations yields unconditional lower bounds against $\mathrm{DSPACE}(n)$ that hold simultaneously across every polynomial clock.

---

## 2. Headline Results (Compared to Prior Work)

| Model / Theorem Group | Prior Benchmark | New Space / Separation Bound | Scope & Tight Control |
|---|---|---|---|
| **Non-Oblivious 1-Work-Tape TMs & $d$D / $k$ Tape Law** (Sec. 2: Lems. 2.1-2.2; Thm. 2.3; Prop. 2.4) | $O(T^{2/5}(\log T)^{e})$ with $e$ unspecified (OpenAI, October 2026); $O(\sqrt{T})$ (Paterson 1972); in $d \ge 2$ dimensions, $O((T\log T)^{d/(d+1)})$ (Williams 2025) | $O(T^{2/5}\log^{3/5} T)$ packed ($O(T^{2/5}\log^{1/5} T)$ Model A; $2^{-1/5}$ constant shave via increasing rounds); $d$D exponent $\gamma_d = \frac{2d}{3d+2}$ | For this tiling design, $d = 1$ is the only dimension with exponent below $1/2$; two short LP duals show the same design on $k \ge 2$ coupled work tapes cannot do better than $\sqrt{T\log T}$ or $T^{2/3}\log^{1/3} T$ |
| **$n^{5/2}$ Space-Time Separation & $\mathrm{DTISP}$ Boundary** (Sec. 2: Thm. 2.5) | $n^2$ threshold (Paterson 1972; Williams 2025) | $\mathrm{DSPACE}(n) \not\subseteq \mathrm{DTIME}_{1\text{-work-tape}, h}(o(n^{5/2}/\log^{3/2} n))$ (Model A: $o(n^{5/2}/\log^{1/2} n)$); below $n^{5/2}$ 1-tape $\mathrm{SAT} \implies \mathrm{DSPACE}(o(n))$ | Exponential-time $\mathrm{DSPACE}$ simulation does not supply polynomial-time $\mathrm{DTISP}$ alternation trading; unconditional $\mathrm{SAT}/\Sigma_k\mathrm{SAT}$ roots remain at $\gamma = 1/2$ (`1.3407, 1.6881, 1.8473`) |
| **Reversal-Layered Path-Seam D\&C & $k$ Level Serret Towers** (Sec. 3: Thms. 3.1, 3.3; Lem. 3.2) | Savitch $O(D_{\mathrm{rev}}\log W\log T)$ (1970); Paterson $O(\sqrt{T})$ | $O(D_{\mathrm{rev}}^{1/2} W^{1/4}(\log T)^{3/4}(\log W)^{1/4})$ ($O(T^{3/8}\log T)$ at $D_{\mathrm{rev}}=W=\sqrt{T}$); $k$ level Serret towers reach $o(D_{\mathrm{rev}})$ on all $\alpha \in (0, 1/2]$ ($\widetilde{O}(T^{19/55}), \widetilde{O}(T^{10/33}), \widetilde{O}(T^{35/148})$) | Exact outgoing exit-set equality precludes phantom heads; leaf `pending_entry` + sparse trace projection on $\Phi_{3^{c+1}}$ require zero obliviousness |
| **Non-Oblivious Hybrid-Memory Phase Diagram** (Sec. 4: Thms. 4.1-4.2; Rem. 4.3) | $O(\sqrt{T\log T})$ (2-tape) / $O(T^{2/3}\log^{1/3} T)$ (general RAM) | Cache of $s$ bits: $O((T(s+\log T))^{2/5}\log^{1/5} T) \to O(T^{1/3}(s+\log T)^{2/3}) \to O(T^{2/3}\log^{1/3} T)$; RAM with $W_2$ writes $+W_2\log T$; sparse RAM / asym. 2-tape $+W_2^{2/3}\log T + R_2^{2/3}\log^{2/3} T$ / $+M_2^{2/3}\log T$ | Below $\sqrt{T}$ up to $s = o(T^{1/4}/\log^{1/2} T)$, $\alpha_2 < 1/2$, and $\beta_2, \mu_2 < 3/4$; explicit leaf-enumeration stacking obstruction for backward RAM lookup |
| **Joint $(W, M)$ Bit-RAM & Dynamic Planar $1/3$ Threshold** (Sec. 5: Thm. 5.1; Prop. 5.2) | $O(T^{2/3}\log^{1/3} T)$ general RAM | $O_k(\min\{W\log T,\; \sqrt{W}\log T + (WM\ell)^{1/3}\log^{2/3} T\})$ ($T$ strictly inside logs); read-symbol compression $O_k(\sqrt{T\log T} + (TM\ell\log T)^{1/3})$ | Characteristic 2 parity on unused guesses; 12-step read-without-write $K_{3,3}$ minor; dynamic planar access-graph threshold at $\beta < 1/3$ ($< 1/4$ multitape) |
| **Reread-Surprise Spectrum & All-Polynomial-Clock $\mathrm{DSPACE}(n)$ Lower Bounds** (Secs. 6-7: Thms. 6.1-6.2, 7.1-7.2) | Naive $O(\sqrt{E_o\log T})$; fixed-clock $T$ hierarchy bounds | Non-oblivious 1-stack Dyck centroid $O((s+b+\log T)\log(E_o+2))$; bounded-pass 2-stack $(\log\mathcal{L}_o)^{1/4}$ shave; simultaneous all $T = n^K$ bounds: $D_{\mathrm{rev}} = \Omega_c(n^{1+1/(8(c-1))}/\log^2 n)$, $M_1, M_2 = \Omega(n^{3/2}/\log^{3/2} n)$, Bit-RAM $W = \Omega(n/\log n)$ ($\Omega(n^{3/2})$, $\Omega(n^2)$), 1-stack $E_o = 2^{\Omega(n/\log n)}$ | 1-tape batch-stack stays 2-page planar yet oblivious head paths yield non-oblivious schedules; general 2-stack hits $\Omega(\sqrt{\mathcal{L}_o})$ and 3-visit cross-slab coupling |

---

## 3. Why It Works (Conceptual Mechanism)

- **Shifted Tiling and Packed Characteristic 2 Interpolation:** Every unit-step head move crosses a tile boundary $Ja + r$ for exactly one shift $r \in \{0, \dots, a-1\}$. Averaging over all $a$ shifts guarantees a shift $r^*$ with at most $\lfloor T/a\rfloor$ crossings without knowing the head trajectory. Over $\mathbb{F}_{2^p} \subset \mathbb{F}_{2^{2p}}$, the closed-form indicator $L_y(z) = 1 \oplus (z \oplus y)^{2^p - 1}$ matches $p$ bit symbols in degree $2^p - 1$. The 3-element subset $S_3 = \{1, \alpha, \alpha \oplus 1\}$ then extracts degree-1 updates using only 2 bits of stack. Six strict invariants (slot 0, empty-tile $\mathrm{Eq}$ guard, bad-shift rejection, shifted $J_{\mathrm{init}}$, catalytic transparency, and $S_3$) keep all four dirty banks bit-exact on bad and good shifts alike.
- **Phantom-Free Reversal Seams and Serret Towers:** Tagging each tile-seam crossing with the global reversal index turns non-oblivious trajectories into monotone layers. Checking exact per-tile outgoing exit-set equality kills spurious phantom heads by minimum-timestamp induction. Embedding one `pending_entry` record inside leaf-tile states decouples inner and outer levels across explicit Serret trinomial towers $\Phi_{3^{c+1}}(x) = x^{2\cdot 3^c} + x^{3^c} + 1$, using $O(1)$ space sparse trace projection.
- **Why Time Drops Inside Logarithms:** In our reversal-tower, joint Bit-RAM, and reread-surprise evaluators, the clock $T$ appears only inside timestamp and address bit-widths. That allows simultaneous Space Hierarchy diagonalization against $\mathrm{DSPACE}(n)$ across *every* fixed polynomial clock $T = n^K$.

---

## 4. Scope and Open Questions

- **Scope Boundaries:** All catalytic evaluators use deterministic workspace with unrestricted (super-polynomial) simulation time and therefore do not supply simultaneous $\mathrm{DTISP}$ or polynomial-time $\Sigma_2$ speedup rules for $\mathrm{SAT}$ alternation trading. Machine parameters ($h, d, k, p$) and nesting depth $k$ are fixed constants. Nothing here improves Williams's $O(\sqrt{T\log T})$ bound for unrestricted general two-work-tape or multitape Turing machines, nor makes any claim regarding $\mathrm{L}$ vs. $\mathrm{P}$ or $\mathrm{P}$ vs. $\mathrm{PSPACE}$.
- **Open Frontiers:**
  1. *Time-preserving $\mathrm{DTISP}(T, T^{2/5})$:* Lifting Theorem 2.3 to polynomial-time $\Sigma_2$ witness decompositions at $\gamma = 2/5$ would immediately raise unconditional $\mathrm{SAT}/\Sigma_2\mathrm{SAT}/\Sigma_3\mathrm{SAT}$ bounds on one-work-tape machines from $(1.3407, 1.6881, 1.8473)$ to $(1.4267, 1.8856, 2.1384)$.
  2. *Uniform simulation below $T^{2/5}$:* Can deterministic space beat $T^{2/5}$ uniformly across all $(W, D_{\mathrm{rev}})$, including the worst-case aspect ratio $W = T^{2/5}, D_{\mathrm{rev}} = T^{3/5}$?
  3. *Tighter hybrid-memory thresholds:* Can a cache of $s$ bits stay below $\sqrt{T}$ past $s = T^{1/4}$, or can asymmetric two-work-tape machines improve upon $M_2^{2/3}$?
  4. *Below $\sqrt{E_o}$ for general non-oblivious two-stack schedules:* Can general non-oblivious two-stack or one-work-tape reread-surprise runs be simulated in $O(s + \log T + E_o^{1/2-\varepsilon}\mathrm{polylog}\, T)$ space without guessing the contact schedule?

---

## 5. Executable & Formal Verification (PDF, Python, Pure Lean 4)

- **Compiled PDF & LaTeX Source:** [`paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.pdf`](https://monadic.github.io/complexity/pdfs/paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.pdf) and [`paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.tex`](paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.tex).
- **Standalone Python 3 Suite** ([`verify_paper15_nonoblivious_one_tape_and_hybrids.py`](../verification/python/verify_paper15_nonoblivious_one_tape_and_hybrids.py), stdlib only, `python3 -B`, replaying the simulations on small machines across four sub-suites):
  1. *Non-Oblivious 1-Work-Tape & Reversal D\&C Sub-suite:* 4-bank simulator across $h = 1, 2$, bad-shift rejection, unequal $u = 2$ rounds, four controls, rational $d$D / $k \ge 2$ / alternation-trading certificates, 4-tile middle-seam D\&C + phantom-head control.
  2. *Serret Towers & Hybrid Phase-Diagram Sub-suite:* $\Phi_{3^{c+1}}$ irreducibility & sparse trace, 7-bank 2-level Serret evaluator (`pending_entry`, five controls), cache / write-log / 6-bank asymmetric 2-tape simulators, exact rational two-phase simplex LP duals.
  3. *Joint Bit-RAM & Planar Access-Graph Sub-suite:* induction rounds and end-to-end recursive runs, read-symbol compression, eight controls for characteristic 2 unused-entry parity, 169-point $\sigma(\alpha, \mu)$ check, 12-step $K_{3,3}$ minor witness.
  4. *Reread-Surprise Spectrum Sub-suite:* 3-bank, 4-bank, and 1-bank surprise-DAG evaluators, non-oblivious 1-stack Dyck-centroid simulator (no schedule storage), oblivious-TM non-oblivious-schedule witness, 3-visit cross-slab coupling witness.
- **Pure Zero-Mathlib Lean 4.37.1 Mechanization:** `NonObliviousOneTapeAndBayesianLaws.lean` (`2,159` lines, zero external imports, zero `sorry`/`admit`/`axiom`/`unsafe`/`partial`/`opaque`/`native_decide`, `0` errors, `0` warnings under standard Lean core axioms only) mechanizing:
  1. `paterson_shifted_tiling_pigeonhole` (Lemma 2.1)
  2. `ddim_single_tape_exponent_and_multitape_dual` (Theorem 2.3 and Proposition 2.4)
  3. `char2_packed_indicator_and_S3_linear_extraction` (Lemma 2.2)
