# Paper 2 · Facts-Only Rewrite Outline (Zero Drafted Prose)

**Target LaTeX:** `published-papers/paper2-order-dissipation-and-hard-deadline-cliffs.tex`  
**How to use:** Write or voice-dictate the Abstract (~120–150 words), Introduction, Related Work, and Open Problems fresh from these raw facts — do not look at the existing drafted paragraphs. Keep all theorem labels, exact hypotheses, and citations unchanged.

---

## Abstract (Target: 120–150 words)
- **Model:** $S=4mR$ logical bits $Z_i = c_i \oplus \langle U_i, V_i\rangle$ ($U_i, V_i\in\mathbb{F}_2^a$, $c_i\in\mathbb{F}_2$ uniform), public deterministic note $Y=Y(U)$ with $U$ hidden, adaptive mixed queries $r_s = f_s(U) \oplus \ell_s(V,c)$ (arbitrary nonlinear $f_s$, affine $\ell_s$, independent private coins, unlimited workspace).
- **Tools:** Lean-4-verified binary dual-quotient avoidance count (`AvoidanceCount.lean`) inside $(3/2)^S$ weighted-leaf exponential-moment bound (Lemma 2.1) + compact linear-form note encoding a hidden $m$-gadget automaton walk.
- **3 main results:**
  1. Zero-false-positive fluctuation inequalities (Thm 2.2): $\mathbb{E}[t\mid E,Y=y]\ge\mathbb{E}[J_y\mid E,Y=y]-\log_2(1/p_y)-S\log_2(3/2)$ and ordered refinement on $E'=E\cap\{U\in\mathcal{C}(\vec B)\}$ adding $\Delta_{\mathrm{order}}$.
  2. Discovery-order dissipation (Thm 3.1): $Q_\alpha - J_\alpha = \beta RD + O(Rm)$ ($D=\log_2(m!)$, $\beta=2\alpha-1$), attaining $(\beta/4+o(1))S\log_2 S$ at $a=S$ (fixed $\beta>0$, $R=\lceil 16\log_2 m\rceil$) and $\Omega_{p,\beta}(S\log\log S)$ for fixed $p,\beta>0$ at $a=\lceil(\log S)^p\rceil$.
  3. Expected-work vs.\ hard-cap cliff (Thm 4.3, under its parameter hypotheses $a\ge 3b+d$, fixed $\eta\in(0,1], C$): at $B=R(A+(1-\eta)D)+O(Rm)$, zero-FP TPR under conditional expected work $\mathbb{E}[t\mid Y=y]\le B$ tends to $1$, whereas hard cap $t\le B$ reduces TPR to $2^{-\Theta(Rm^\eta)}$ and reduces two-sided advantage $\gamma$ to $2^{-\Theta(1+RD/a)}$ ($-\log_2\gamma\sim\eta RD/a$ as $RD/a\to\infty$).

## Section 1 · Introduction
- **Core conceptual thesis:** Posterior cylinder surprise $J_y(U,T)$ of the variables finally revealed does NOT bound the work required to discover *which* variables to read next; and replacing expected work by a hard per-instance cap produces an exponential certainty cliff.
- **Model summary:** Hide $U$, publish $Y(U)$, query arbitrary nonlinear $f_s(U)$ XORed with affine $\ell_s(V,c)$, arbitrary reorganization across all $S=4mR$ coordinates.
- **Map of sections:**
  - Sec 2: Mixed-test model, canonical simulator, $(3/2)^S$ weighted-leaf bound (Lemma 2.1), zero-FP fluctuation inequalities (Thm 2.2).
  - Sec 3: $m$-gadget automaton walk note, projection bounds, irreducible order cost $\beta RD + O(Rm)$ (Thm 3.1).
  - Sec 4: Chronological disjoint-pair martingale across arbitrarily interleaved copies (Lemmas 4.1–4.2) and tight expected-work vs.\ hard-cap cliff (Thm 4.3).

## Section 1.1 · Related Work (3 citations — keep all cited)
- Nonequilibrium fluctuation relations analogy for Eq. (1): Jarzynski `\cite{Jarzynski1997}`.
- Optional-stopping martingale bounds / sequential testing: Ville `\cite{Ville1939}`.
- Scope boundary: Ryan Williams's $\sqrt{t\log t}$ space simulation `\cite{Williams2025}` is a space upper bound for deterministic computation; our oracle mixed-test query lower bounds imply no corresponding lower bound for unrestricted deterministic Turing machines.

## Section 5 · Open Problems (2 items)
1. Realize discovery-order dissipation (Thm 3.1) or the expected-vs.-hard-cap cliff (Thm 4.3) in an explicit non-oracle model (bounded-pass streaming, algebraic branching programs).
2. Pin down the exact leading constant in $-\log_2\Pr[\mathrm{YES}\mid F=1,Y=y]=\Theta(Rm^\eta)$ (tightening the factor-$3$ path-matching constant in Lemma 4.2).

## Standard Back Matter (Already Inserted)
- `Code and Reproducibility` (Python 3 stdlib + Lean 4 modules `AvoidanceCount.lean`, `AutomatonCounterexample.lean`).
- `Acknowledgments and AI-Assistance Disclosure` (arXiv-compliant).
