# Paper 8 · Nondeterministic and Alternating Catalytic Computation: Commitment-Order Fingerprint Separations, Witness-Work Thresholds, and Strict Multi-Round Communication Hierarchies

**Author:** Alexis Richardson, ConfigHub Inc. (`github.com/monadic/complexity`), with AI research assistance from Gemini Neon, ChatGPT Astra, and Claude Fable (December 2026)  
**Target arXiv Categories:** `cs.CC`, `cs.DS`  
**arXiv LaTeX Source:** [`paper8-nondet-alternating-catalytic-and-witness-work.tex`](paper8-nondet-alternating-catalytic-and-witness-work.tex) · **PDF:** [`paper8-nondet-alternating-catalytic-and-witness-work.pdf`](https://monadic.github.io/complexity/pdfs/paper8-nondet-alternating-catalytic-and-witness-work.pdf)

---

## 1. The New Idea in Plain English

Paper 6 analyzed deterministic catalytic registers. What happens when we add **nondeterminism, public-coin interaction, or bounded alternation** to catalytic pebbling, catalytic communication, and hard-deadline query games?

At first sight, borrowing an arbitrarily huge dirty tape ($c=\infty$) might seem to let Merlin cheat freely. Instead, exact bit-for-bit restoration imposes strict conservation laws linking witness bits $W$, clean bits $s$, catalytic bits $c$, and communication rounds $R$.

Paper 8 uncovers five sharp phase transitions across these models:
- **Commitment-Order Fingerprint Separation (`MA` vs. `AM`):** On iterated squaring $S_M$, requiring Merlin to commit his witness *before* Arthur's random challenge (`MA-CatBWPeb(1,2)`) succeeds in $M+2$ bilinear MACs with soundness error $1/\lvert\mathbb{F}\rvert$. For $M\ge 3$, that strictly improves upon deterministic $\mathrm{CatReg}(1,c)$'s $2M$ bound. Revealing the challenge first (`AM-CatBWPeb`) lets an adaptive helper pass the linear-combination fingerprint with probability 1 (`125/125` on $S_3/\mathbb{F}_5$).
- **All-Round Rectangle-Density Conservation & 3-Way $c=\infty$ Separation:** At $R\le 2$ rounds, catalytic width $c$ cancels out completely, even under YES-only restoration and a Merlin who knows $\tau$. This yields unconditional $\mathrm{P}$ vs. $\mathrm{NP}$ vs. $\mathrm{coNP}$ communication separations at $c=\infty$, before collapsing at $R=3$.
- **Strict Infinite Round Hierarchy & Exterior-Power Phase Transitions:** For bilateral group masking with XOR readout, rank stays bounded by subgroup-max 2-rank $d_{\max}(G)$ at $R\in\{3,4\}$, then jumps via exterior powers $\Lambda^d(\mathbb{F}_2^c)$ to $2\binom{c}{d}+2$ at $R=2^{d+1}-1$. Pointer chasing $\mathrm{PJ}_{R+1,K}$ proves a strict infinite exponential hierarchy between $R+1$ rounds and $R$ rounds of everywhere-restoring `CatComm` for every $R\ge 1$.

---

## 2. Headline Results (Compared to Prior Work)

Building on Babai-Frankl-Simon (1986), Buhrman-Cleve-Koucký-Loff-Speelman (2014), Cook and Mertz (2024), Williams (2025), and Shamir/Shen (1992):

| Paper Result | Core Statement | Tight Controls & Scope Boundaries |
|---|---|---|
| **Catalytic Black-White Pebbling & Commitment-Order Separation (Thm. 2.3)** | On pyramids $P_H$ of $H$ layers, black vs. black-white pebbling separates by $2\times$ against $w=3$ `CatReg`. In the random-oracle model, $S_{\mathrm{cat}}-S_{\mathrm{cat}}=0$ for both offline `RO-CatNP` and read-once `RO-CatNSPACE`. On $S_M$, `MA-CatBWPeb(1,2)` uses $M+2$ strict MACs ($\lvert\mathbb{F}\rvert\ge 3$ or even $M/\mathbb{F}_2$; $\lfloor M/2\rfloor+3$ on odd $\mathbb{F}_q$) with soundness error $1/\lvert\mathbb{F}\rvert$, strictly below deterministic $2M$ ($M\ge 3$). | Public-coin `AM-CatBWPeb` admits an explicit `125/125` cheat against the linear-combination fingerprint verifier $V_\alpha$ (separating commitment orders for $V_\alpha$, not all arbitrary AM verifiers). For odd $M/\mathbb{F}_2$, zero-offset $M+3$ equals $2M$ at $M=3$, while a separate 4-MAC Frobenius schedule improves on $2M$. |
| **Nondeterministic Catalytic Communication & Density Conservation (Thm. 3.1)** | Everywhere-restoring $R=2$ obeys $W+2s\ge n+1$ on $\mathrm{EQ}_n$ and $\mathrm{DISJ}_n$, whereas YES-only restoration solves $I_N$ at $s=1,W=0,c=N-1$ (Hypercube Complement Protocol). All-round conservation: $W+\frac{R}{2}s+\lfloor\frac{R-1}{2}\rfloor c \ge \frac{1}{2}\log_2(\mu(f^{-1}(1))^2/\alpha_\mu(f)) - \log_2(1/\rho)$. | Negative $-\log_2(1/\rho)$ sign verified necessary via $s=W=0,c=n+1,\rho=2^{-c}$ on $\mathrm{DISJ}_3$. Gives unconditional 3-way separation at $R=2,c=\infty$ across $\mathrm{DISJ}_n$ ($>0.12255\,n$; collapses at $R=3$ over $\mathbb{Z}_{2^s}$), $\mathrm{IP}_n$, and $\mathrm{ExpCode}\text{-}\mathrm{Syndrome}\text{-}\mathrm{IP}$. |
| **Hard-Deadline Witness Thresholds & 4-Quadrant Comparison (Thm. 4.1; Prop. 4.3)** | On $\mathrm{MUX}_h$, untrusted zero-FP $\mathrm{NP}$ gives zero relief below $2^h$ probes while trusted advice cuts queries to exact $2^{h-W}$. On $\mathrm{NAND}\text{-}\mathrm{MUX}_h$, address-surprise CLT pins coverage $1/2$ at $W=h H_2(1/\varphi)+O(1)$. On Paper 2's Hidden-Order Walk, selectors depending only on $U$ obey $u^*_\rho(B)=\eta RD+O(Rm)$ strictly above full $\mathrm{NP}$ witness cost $\Theta(Rm^\eta)$. | Prop. 4.3 compares `INTERSECT`, `SynIP`, Uniform 2-Opening (truthful helper wins w.p. 1, cheating helper exposed w.p. $\ge 49/64$), and `Beneš+MAJ` (exact machine-checked 107-line binary degree-2 PC across all $16{,}384$ inputs on Simplex $[7,3,4]$). |
| **Bounded-Alternation Hierarchies at $R=2$ & Query/ROM Models (Thms. 5.1 and 5.2)** | Greedy row-block peeling proves $D_2^{\mathrm{cc}}(g)\le 2s+\lceil\log_2 n\rceil+3$ uniformly in $c$ (collapsing everywhere-restoring $\Sigma_k\text{-}\mathrm{CatComm}_2$). $\mathrm{OR}_m\text{-}\mathrm{DISJ}_n$ separates $\Sigma_2,\Pi_2$ from $\Sigma_1\cup\Pi_1$ at $c=\infty$; parallel-copy bound $W_1+2s\cdot 2^{W_2}\ge m+1$. Non-monotone row peeling gives $\lvert Z(G)\rvert\le\min(B,m)^m$ at $k=2$; monotone induction for all $k$ ($243<256$) proves $\Sigma_1^{\mathrm{mon}}\subsetneq\cdots\subsetneq\Sigma_k^{\mathrm{mon}}$ and $\Sigma_k^{\mathrm{mon}}\neq\Pi_k^{\mathrm{mon}}$. | Explicitly scopes uniform vs. nonuniform `DSPACE` and preserves read-once ROM catalytic injectivity for all $k$ via full continuation state and splice restoration. |
| **Multi-Round Exterior Powers & Strict All-Round Hierarchy (Thms. 6.1 and 6.2)** | For bilateral group masking with XOR readout: per-rectangle even $R$ collapse, $R\in\{3,4\}$ rank $\le 2^{R(s-1)}(2 d_{\max}(G)+2)$ (forcing $c\ge 2^{n-W-R(s-1)-1}-1$ on $\mathrm{EQ}_n$), algebraic $\ker(C^\top)$ bound $\le 8$ over all $2^{528}$ full-grid $D_4$ $R=5$ solutions, and explicit $\Lambda^d(\mathbb{F}_2^c)$ protocols for $I_{2\binom{c}{d}+2}$ at $R=2^{d+1}-1,s=1$. Pointer chasing $\mathrm{PJ}_{R+1,K}$ proves a strict exponential separation between $R+1$ rounds and $R$ rounds for every $R\ge 1$ when $\lceil\log_2 K\rceil\le s=O(\log K)$ and $c=o(K/R^3)$. | Separations for all $c$ are also proved on $\mathrm{IP}_{n_{R+1}}$ via Cauchy-Schwarz zero-column saturation. Companion extension lifts Theorem 6.2 to multi-pass catalytic streaming (`p-CatStream`) and branching programs (`p-CatBP`). |

---

## 3. Why It Works (Conceptual Mechanism)

1. **Soundness + Restoration = Cancellation of $2^c$:** Fix a witness $w$ and a transcript $\vec{m}$ across $R$ rounds. Zero-false-positive soundness forces the accepting rectangle inside $f^{-1}(1)$. Exact restoration adds an independent injectivity condition on initial tapes $\tau$, causing one factor of $2^c$ to cancel identically whenever $R\le 2$. In read-once random-oracle pebbling, two accepting runs sharing a snapshot can splice unread suffixes, so restoration forces their initial tapes to agree and cancels $S_{\mathrm{cat}}$ completely.
2. **Row-Block Peeling & Monotone Subtree Induction:** At $R=2$, everywhere restoration bounds average Round-2 fiber sizes by $2^s$, collapsing alternating communication via greedy peeling. In depth-2 query games, each rejected maximal false assignment must falsify a literal of a chosen positive term, fixing a row and yielding $\lvert Z(G)\rvert\le\min(B,m)^m$. At general depth, monotonicity restricts to subtrees and triggers an exponential failure cliff below witness width $m/7$.
3. **Subgroup 2-Rank & Conditional Independence in Pointer Chasing:** At $R\in\{3,4\}$, normalized-generator telescoping confines bilateral group masking to abelian 2-rank $d_{\max}(G)$. At $R=2^{d+1}-1$, iterated differences synthesize exterior powers $\Lambda^d(\mathbb{F}_2^c)$ of degree $d$. In pointer chasing over $R+1$ hops, conditional independence restricts which messages reveal the next layer, and restoring the initial tape caps the payload information in the final message at its clean width.

---

## 4. Scope and Open Questions

- **Scope:** Communication separations independent of $c$ hold at $R\le 2$ (at $R\ge 3$, $\lfloor(R-1)/2\rfloor c$ enters positively). Theorem 6.1 governs bilateral group masking with XOR readout over $\mathbb{F}_2$ (rings other than $\mathbb{F}_2$, such as $\mathbb{Z}_{2^s}$, already solve $\mathrm{EQ}_n$ at $R=3$ in polynomial $c$). Theorem 6.2 requires $c=o(K/R^3)$ for pointer chasing.
- **Open Questions:**
  1. **Tight unrestricted $R=5,6$ group-masking rank ceiling:** Does $\mathrm{rank}_{\mathbb{F}_2}(M_f) = O_R(d_{\max}(G)^{\lfloor\log_2((R+1)/2)\rfloor})$ (in particular $4 d_{\max}(G)+2$ at $R=5,6$) hold for all finite $G$ and arbitrary shift grids?
  2. **Unrestricted nonlinear $R\ge 3$ superlinear $c$ lower bounds:** Does completely unrestricted nonlinear $R=3$ `CatComm` for $\mathrm{EQ}_n$ require superlinear $c$ at $s=O(1)$?
  3. **Non-monotone order-discovery hierarchy for all $k$:** Extend non-monotone row peeling from $k=2$ to general non-monotone $\Sigma_k\neq\Pi_k$ query separations at $k\ge 3$.
  4. **Closing the $S_M$ deterministic-vs.-MA MAC gap:** Does deterministic $\mathrm{CatReg}(1,c)$ require $\omega(M)$ MACs on $S_M$ in characteristic $\neq 2$ or strictly bilinear mode?

---

## 5. Executable & Formal Verification (PDF, Python, Pure Lean 4)

- **Manuscript & PDF:** [`paper8-nondet-alternating-catalytic-and-witness-work.tex`](paper8-nondet-alternating-catalytic-and-witness-work.tex) · [`paper8-nondet-alternating-catalytic-and-witness-work.pdf`](https://monadic.github.io/complexity/pdfs/paper8-nondet-alternating-catalytic-and-witness-work.pdf) (recompiled cleanly via Tectonic with `0` errors and `0` warnings).
- **Python 3 Verification Suites (stdlib only, `python3 -B`):**
  - `verify_nondet_catalytic_pebbles.py`: exact pyramid BFS ($P_2$ to $P_5$), `256/256` ROM injectivity, formal $\mathbb{F}_p[x,\xi,\tau]$ verification of $S_2$ to $S_6$, `25/125` vs. `125/125` fingerprint commitment-order checks on $S_3/\mathbb{F}_5$, Hypercube $I_3$ to $I_8$, $\mathrm{DISJ}_3$ density counterexample, Hidden-Order Walk finite simulations (`500/500`, `0` FP), and the `107`-line binary degree-2 PC derivation across all `16,384` inputs on Simplex $[7,3,4]$.
  - `verify_alternation_and_crt_compression.py` (Suites 2 to 4): greedy row-block peeling on $c=3$ protocols, $\mathrm{OR}_m\text{-}\mathrm{DISJ}_n$ and parallel-copy bounds, sharp row peeling, $m\ge 21$ $m/7$ invariant, 1-probe raw $\mathrm{MUX}_1$, and `400/400` read-once ROM cuts (`16/16` injective).
  - `verify_open_frontiers_41b.py` (Suites 4 and 5): exhaustive $R=2,s=1,c=0$ 3-row counterexample, $R=4$ collapse on $\mathbb{F}_2^2$ and $\mathbb{Z}_4$, $D_4$ $R=5$ $\ker(C^\top)$ projection across all `528` nullspace basis vectors, $\mathbb{F}_2^4\rtimes\mathbb{Z}_4$ (`6,400` checks), basis-changed $\Lambda^d$ exterior-power protocols across `318,768` states, and $\mathrm{PJ}_{R,K}$ trials across $R=1$ to $10$.
- **Pure Lean 4.37.1 Mechanization (zero imports, zero Mathlib, zero `sorry`, standard Lean core axioms only):**
  - `NondetCatalyticPebbles.lean` (`1,048` lines, `28` theorems and lemmas, `5` parametric flagship theorems): `hypercube_complement_protocol_exact` (Thm. 3.1(2)), `nondet_catalytic_injectivity_and_cut_bound` (Thm. 2.3(2b)), `r15_strong_sound_nondet_packing` (Thm. 3.1(1a)), `r2_yes_only_nondet_cauchy_schwarz_packing` (Thm. 3.1(3) at $R=2$), and `am_catbwpeb_exact_polynomial_identities` (Thm. 2.3(3)).
