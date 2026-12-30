# Paper 18 · Bounded-Reversal Multi-Tape Compression Below Square-Root Space and Arbitrary-Wrap Frobenius Barriers over $\mathbb{F}_{2^k}$

**Author:** Alexis Richardson, ConfigHub Inc. (`github.com/monadic/complexity`), with AI research assistance from Gemini Neon, ChatGPT Astra, and Claude Fable (December 2026)  
**Target arXiv Categories:** `cs.CC`, `cs.DS`, `math.NT`, `math.CO`  
**Compiled PDF:** [`paper18-bounded-reversal-multitape-and-frobenius-barriers.pdf`](https://monadic.github.io/complexity/pdfs/paper18-bounded-reversal-multitape-and-frobenius-barriers.pdf) (`47 pp.`)  
**arXiv LaTeX Source:** [`paper18-bounded-reversal-multitape-and-frobenius-barriers.tex`](paper18-bounded-reversal-multitape-and-frobenius-barriers.tex)

---

## 1. The New Idea in Plain English

Paper 15 compressed every deterministic *non-oblivious* single-work-tape Turing machine into $O(T^{2/5}\log^{3/5} T)$ space, strictly below Williams's $O(\sqrt{T\log T})$ multitape theorem. Yet adding a second unrestricted work tape pushed space right back to $\Omega(\sqrt{T\log T})$. Meanwhile, Paper 17 bounded *non-wrapping* Frobenius catalytic rounds over $\mathbb{F}_{2^k}$ at $R < 2.885 k + 1$, leaving open whether arbitrary wrap-around modulo $2^k - 1$ could compress single-tape space down toward $T^{1/3}$.

Paper 18 settles both sides of this sub-square-root frontier:

- **Outward into multi-tape computation:** Attach any fixed number $q \ge 1$ of full-speed, full-space, full-write auxiliary one-dimensional work tapes (or $q$ unbounded pushdown stacks) to an unrestricted non-oblivious work tape. Whenever those auxiliary tapes make at most $k$ combined head reversals, deterministic space stays at $O((k+1)^{3/5} T^{2/5}\log^{3/5} T + (k+1)\log T)$. This beats $O(\sqrt{T})$ up to $k = o(T^{1/6}/\log T)$ and beats $O(\sqrt{T\log T})$ up to $k = o(T^{1/6}/\log^{1/6} T)$. Diagonalizing against $\mathrm{DSPACE}(n)$ forces $\Omega(n^{5/3}/(T^{2/3}\log T))$ head reversals simultaneously on *both* tapes of any fast two-work-tape solver.
- **Downward on arbitrary-wrap Frobenius composition:** Three clean-history `AX` rows can pack an entire geometric progression $(1, x, \dots, x^{N-1})$ of $x = 1 + 2^u \pmod{2^k - 1}$. This yields the first unconditional subexponential arbitrary-wrap barrier for all $k$: $R_{\max}^{\mathrm{AX}}(k) \le 2^{O(\sqrt{k}(\log k)^2)}$, forcing super-logarithmic cell width $k(R) = \Omega((\log R)^2/(\log\log R)^4)$. On every Mersenne-prime and small-cofactor field, the barrier collapses unconditionally to polynomial $186 k^6 + 6 k^3$ (and $186 k^4 + 6 k$ for Toeplitz rules). That rules out $T^{1/3}$ space at $\Omega(T^{33/95})$ and $\Omega(T^{23/65})$. Every bounded-shift relay-flat Toeplitz rule closes at exact $O(k)$, locking peak space at $T^{2/5}$. Finally, universal polynomial closure for all composite $2^k - 1$ reduces to one explicit conjecture on short ternary annihilators non-vanishing at $z = 1$, verified with zero exceptions across `47,252` pairs.

---

## 2. Headline Results (Compared to Prior Work)

| Problem Axis & Theorem | Prior Benchmark | New Unconditional Bound in Paper 18 | Tight Control / Frontier |
|---|---|---|---|
| **Bounded-Reversal Multi-Tape & Pushdown Simulation** (Sec. 2: Lems. 2.1-2.2, Thm. 2.3, Cors. 2.4-2.5) | $O(\sqrt{T\log T})$ general multitape (Williams 2025); $O(T^{2/5}\log^{3/5} T + M_2^{2/3}\log T)$ fails at $M_2 = \Theta(T)$ (Paper 15) | $O((k+1)^{3/5} T^{2/5}\log^{3/5} T + (k+1)\log T)$ for 1 unrestricted tape $+$ $q$ full-speed aux tapes with $k$ reversals (or $k$ turn pushdowns); $o(\sqrt{T})$ up to $k = o(T^{1/6}/\log T)$; multi-tape $\ell$ level Serret towers reach $O(T^{3/8}\log T)$ and $\widetilde{O}(T^{10/33})$ | Online geometric doubling ($B_p = 1, 2, 4, \dots$), $\mathrm{cur\_cell}$ seam carry, automatic $\mathsf{INIT\_FLIP}$; exact clean-stack tightness on balanced sweeps |
| **Symmetric Multi-Tape Lower Bounds & Phase Orthogonality** (Sec. 3: Thm. 3.1, Prop. 3.2) | $T = \Omega(n^{5/2}/\log^{3/2} n)$ (1 tape); $M_1, M_2 = \Omega(n^{3/2}/\log^{3/2} n)$ moves (Paper 15) | $\mathrm{DSPACE}(n) \not\subseteq \mathrm{DTIME}_{1\text{-unrest.}+q\,k\text{-rev}, h}(o(n^{5/2}/((k+1)^{3/2}\log^{3/2} n)))$; every halting 2-work-tape solver of $\mathrm{DSPACE}(n)$ in $T = o(n^{5/2}/\log^{3/2} n)$ makes $\Omega(n^{5/3}/(T^{2/3}\log T))$ reversals simultaneously on *both* tapes i.o. | Explicit two-way and four-way space-cap dovetailing; orthogonal phase crossover $9\kappa < 10\mu_2 - 6$ separates sparse jitter from full-speed streaming sweeps |
| **Simultaneously Dirty $\mathcal{R}_{\mathrm{half}}$, $48.8\text{M}$ Census, & Exponential Baseline** (Sec. 4: Thm. 4.1, Prop. 4.2, Lem. 4.3, Thm. 4.4) | Non-wrapping $R < 2.885 k + 1$ only (Paper 17); naive $2^k - 3$ bound | Exact iff $L_{r^*(k)+1} + 2 \le 2^k - 2$ for simultaneously dirty content + history; exhaustive $k = 5$ census of $5^{11} = 48{,}828{,}125$ rules; Toeplitz lockdowns ($k = 3 \dots 8$, `418,429` nodes); first barrier below $2^k$ at $2^{(1/2 + O(1/\log k))k}$ | Explains why single-element circular carry fails: exact $k = 4c$ orbit trap $O(2^{7k/8})$ and breakdown of constant-density circular carry at exact $k = 53$ |
| **Unconditional Subexponential (All $k$) & Mersenne-Prime Polynomial Barriers** (Sec. 5: Lems. 5.1-5.6, Thms. 5.7-5.10) | No barrier below $2^k$ or polynomial arbitrary-wrap barrier known for any $k \ge 5$ | First unconditional subexponential barrier for all $k$: $R_{\max}^{\mathrm{AX}}(k) \le 2^{O(\sqrt{k}(\log k)^2)}$; unconditional polynomial $186 k^6 + 6 k^3$ (Toeplitz: $186 k^4 + 6 k$) on all Mersenne-prime & small-cofactor fields (ruling out $T^{1/3}$ at $\Omega(T^{33/95})$ / $\Omega(T^{23/65})$); $O(k)$ bounded-shift Toeplitz ($T^{2/5}$); $3 k^3 - 3 k^2 + 3$ for $k \in [4, 100]$ | Reduces universal polynomial closure for all $k$ on two-mode `AX` to Conjecture 5.11 (short ternary annihilator with $P(1) \neq 0$, verified with $0/47{,}252$ exceptions at $D(k) = k$) |

---

## 3. Why It Works (Conceptual Mechanism)

1. **Monotone Sweep Decoupling:** Partition the run into $m \le k + 1$ maximal monotone sweeps. Whenever an auxiliary head enters a new cell $y' = y + d_{p, \ell}$ during sweep $p$, that cell has never been modified earlier in sweep $p$. Its exact content therefore comes from the end of sweep $p - 1$ via a depth-decreasing cross-sweep oracle. Carrying the $q$ bit vector $\mathrm{cur\_cell}$ inside every Tape-1 crossing record handles stationary auxiliary writes across misaligned Tape-1 tile seams. Hölder's inequality then aggregates per-sweep space to $(k + 1)^{3/5} T^{2/5}\log^{3/5} T$.
2. **Three-Row Suffix-Power Packing and Six Elementary Lemmas:** Instead of hunting for one bad exponent $x^j$, three clean-history `AX` rows pack the full geometric progression $(1, x, \dots, x^{N-1})$ of $x = 1 + 2^u \pmod n$ into one exponent vector. The wrap-count identity allows at most one modular carry across the progression. Pigeonhole then produces a monic ternary annihilator $P_0 \in \{-1, 0, +1\}[z]$ enforcing an exact integer recurrence. Non-cyclotomic factors blow up via a self-contained Vandermonde-Hadamard-Fermat Mahler bound ($N' < 62 k^4 + k$), while cyclotomic factors with $Q(1) \neq 0$ collapse via nonnegative kernels ($N' < 2 k^2$). Factors vanishing at $z = 1$ are controlled by forward-difference cancellation and a five-line Chebyshev multiplicity bound. This gives $2^{O(\sqrt{k}(\log k)^2)}$ for all $k$, collapsing immediately to $N' < 2 k^2 C_0(k)$ whenever $2^k - 1$ has a large prime factor.

---

## 4. Scope and Open Questions

- **Scope Boundaries:** Catalytic simulations run in super-polynomial deterministic time and do not supply simultaneous $\mathrm{DTISP}$ speedup rules; unrestricted two-tape machines making $\Omega(T^{3/4})$ moves and $\Omega(T^{1/6})$ reversals on both tapes simultaneously remain at Williams's $O(\sqrt{T\log T})$; tape and head counts ($q, h, \ell$) are fixed constants; the unconditional arbitrary-wrap barriers govern the pure two-mode (`AX`) schedule class for fixed (circuit-independent) shift rules, whereas three-mode (`AXI`) ignore-mode receivers add an orthogonal rotation-steering mechanism studied separately.
- **Open Frontiers:**
  1. *Breaking $(k + 1)^{3/5}$ clean-stack stacking:* Can a balanced binary-tree decomposition of auxiliary reversals stay strictly below $O(\sqrt{T\log T})$ past $k = T^{1/6}$?
  2. *Proving Conjecture 5.11 (Non-Vanishing Ternary Annihilators at Unity):* Any polynomial degree bound $D(k)$ immediately upgrades Theorem 5.7 to an unconditional $\mathrm{poly}(k)$ arbitrary-wrap barrier for every composite $2^k - 1$ in the `AX` class.
  3. *Wrap-free run bound $M_{\max}(k) = O(k)$ and `AI`-gating exponential growth:* Settling these tightens general wrapping rules from $\mathrm{poly}(k)$ down to linear $O(k)$ and locks peak accounting at $T^{2/5}$.

---

## 5. Executable & Formal Verification (PDF, Python, Pure Lean 4)

- **Compiled PDF & LaTeX Source:** [`paper18-bounded-reversal-multitape-and-frobenius-barriers.pdf`](https://monadic.github.io/complexity/pdfs/paper18-bounded-reversal-multitape-and-frobenius-barriers.pdf) (`47 pp.`, compiled cleanly via Tectonic with `0` errors and `0` warnings) from [`paper18-bounded-reversal-multitape-and-frobenius-barriers.tex`](paper18-bounded-reversal-multitape-and-frobenius-barriers.tex).
- **Standalone Zero-Dependency Python 3 Verification Suites (`89,415` exact checks + `8,240,577` live zero-copy recursive catalytic calls, `python3 -B`, exit status `0`):**
  1. [`verify_paper18_non_oblivious_multitape_reversals.py`](../verification/python/verify_paper18_non_oblivious_multitape_reversals.py) (`175` checks, `8,240,577` live zero-copy calls, `~36s`): runtime-enforced `SealedBank` zero-snapshot wrapper (forbidding `__getitem__`, `__setitem__`, `__iter__`, slicing, `.copy()`, `copy`/`deepcopy`, and pickling, with one-way SHA-256 restoration digests), hardened AST zero-copy audit, runtime symmetric load/unload provenance checks, live 4-bank-per-sweep simulator ($k = 1$ misaligned seam, $E = 2$ multi-epoch over $\mathbb{F}_{16}$, online $B_p$ doubling + Paterson bad-shift rejection, automatic $\mathsf{INIT\_FLIP}$, 100% zero-cache stress test, $q = 2$ 3-work-tape skip-and-revisit, $q = 1, k = 3$ 4-sweep skip, live same-epoch earlier-visit tile replay on `TM_REVISIT_REPLAY`), and `6` strict negative controls (including `NC6` `bug_drop_earlier_tile_replay`).
  2. [`verify_paper18_frobenius_wrap_around.py`](../verification/python/verify_paper18_frobenius_wrap_around.py) (`15,255` checks, `~5.0s`): 4-row `AX` blocks vs. live $\mathbb{F}_{2^k}$, live $\mathbb{F}_{32}$ + real $7 \times 10$ serpentine grid failure at $k = 5$, live $\mathbb{F}_{128}$ $k = 7$ pass, exhaustive $k = 5$ census of $5^{11} = 48{,}828{,}125$ rules, Toeplitz lockdowns, and $k = 4c$ orbit trap.
  3. [`verify_paper18_unconditional_polynomial_frobenius_barrier.py`](../verification/python/verify_paper18_unconditional_polynomial_frobenius_barrier.py) (`73,985` checks, `~1.2s`): 3-row suffix powers, exact wrap-count identity, Bareiss integer resultant on Lehmer's degree-10 polynomial, deterministic Lucas-Lehmer primality up to $M_{127}$, $k = 53$ circular-carry refutation, exhaustive $k \in [3, 100]$ bounds, and `47,252`-pair zero-exception census of Conjecture 5.11.
- **Pure Zero-Mathlib Lean 4.37.1 Mechanization:** [`BoundedReversalAndFrobeniusSubexpLaws.lean`](../verification/lean/BoundedReversalAndFrobeniusSubexpLaws.lean) (`3,069` LOC, `136` theorems and lemmas, `6` `#print axioms` flagships, zero imports, zero `sorry`, zero warnings, standard core axioms only):
  1. `monotone_sweep_holder_aggregation_and_absorption_law` (line `589`; Theorem 2.3)
  2. `two_tape_phase_orthogonality_and_serret_exponents` (line `727`; Proposition 3.2, Theorem 3.1, Corollary 2.5)
  3. `odd_cyclic_min_and_binary_carry_conservation` (line `1591`; Lemma 4.3(3)-(4))
  4. `wrap_count_identity_and_wrap_free_run_law` (line `1888`; Lemma 5.2)
  5. `totient_square_bound_block_sum_and_chebyshev_cosh` (line `2825`; Lemmas 5.5-5.6, Theorem 5.8)
  6. `parametric_peak_accounting_lp_duals` (line `3027`; Theorem 5.10)
