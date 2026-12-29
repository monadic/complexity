# Paper 6 · Facts-Only Rewrite Outline (Zero Drafted Prose)

**Target LaTeX:** `published-papers/paper6-catalytic-algebraic-pebbling.tex`  
**How to use:** Write or voice-dictate the Abstract (~140–170 words), Introduction, Related Work, and Open Problems fresh from these raw facts — do not look at the existing drafted paragraphs. Keep all theorem labels, exact hypotheses, scope caveats, and citations unchanged.

---

## Abstract (Target: 140–170 words)
- **Model:** Reversible in-place catalytic straight-line register model $\mathrm{CatReg}_{\mathbb{F}}(s,c)$ (and strictly bilinear submodel $\mathrm{CatReg}_{\mathrm{bilin},\mathbb{F}}(s,c)$ forbidding $j=k$) over any field $\mathbb{F}$: $s$ clean zero-initialized registers, $c$ catalytic registers initialized to independent indeterminates $\tau_0,\dots,\tau_{c-1}$ restored identically, linear ops free in MAC count, reversible MACs $R_i \leftarrow R_i + \alpha R_j R_k$ ($i\notin\{j,k\}$), formal polynomial identities in $\mathbb{F}[z,\tau]$.
- **Core method:** All-degree homogeneous Jacobian transport valid in every characteristic without dividing by $2$ (preserving $\dim W_{\mathrm{clean}}(t) = s$).
- **5 main results:**
  1. Exact scalar homogeneous quadratics (Thm 3.1): for nonzero $Q(z)$ with product length $p$ and square-only length $d$, exact MAC count in the displayed table regimes is $p+2$ at $(s=1,c\ge 2)$ strict ($p+3$ over $\mathbb{F}_2$ odd $p$), $p+1$ at $(s=2,c\ge 1)$ strict, $\min(p+1,d)$ at $(s=2,c\ge 1)$ with squares, $d$/impossible at $(s=2,c=0)$, $p$ at $s\ge 3$, uniformly in finite $c$ (no general table claim for arbitrary $Q$ at $s=1$ with squares; $\mathrm{IP}_r$ also settled with squares).
  2. Multi-output clean-slack thresholds & two-output bounds (Thms 4.1, 4.4; Prop 4.2): for $k$ disjoint $\mathrm{IP}_{r_a}$ ($R=\sum r_a$, $\sigma=s-k$), exact $R$ ($\sigma\ge 2$), exact $R+1$ ($\sigma=1$, except $k=1,c=0$), $\ge R+2$ ($\sigma=0$); $n\times n$ MatMul ($n\ge 2$) at $\sigma=0,c=0$ costs $\le R_{\mathrm{MM}}(n)+2n+4=(1+o(1))R_{\mathrm{MM}}(n)$ ($9$ MACs for $2\times 2$ at $s=5,c=1$ over $\mathbb{F}_5$ via explicit diagonal rescaling); $(x_1 y_1, x_2 y_2)$ at $s=2$ costs $\ge 5$ all $c,\mathbb{F}$ (exact $5$ for $|\mathbb{F}|\ge 3,c\ge 1$), exact $6$ over $\mathbb{F}_2,c=1$ (exhaustive affine-span check incl.\ $\binom{15}{2}+15=120$ nonzero + $1$ zero = $121$ unretained clean products), and all-$c$ analytical binary $(3,2,0)$ impossibility.
  3. Linear twin-pass obstruction (Thm 5.2): $P_d=x_1\cdots x_d$ in $7d-10$ MACs at $(s=1,c=d)$ and $O(N^{1+\varepsilon})$ at constant width $c=m$ over every $\mathbb{F}$ including $\mathbb{F}_2$ (rules out uniform-in-$c$ superlinear bounds for $P_N$).
  4. Sub-$\log_2 3$ three-tier width-3 compiler (Thms 5.3, 5.4): $(\mathcal{T},\mathcal{S},\mathcal{D})$ parallelogram cancellation in $\mathrm{CatReg}_{\mathrm{bilin},\mathbb{F}}(1,2)$ over every $\mathbb{F}$ including $\mathbb{F}_2$ gives $O(N^{1.545701})$ for $P_N$ ($<\log_2 3\approx 1.584963$, proved with integer splits) and $O(M^{1.654175})$ for complete depth-$h$ binary trees $F_h$ ($M=2^h-1$); $S_M$ uses $4M-2$ MACs in char $2$ with squares ($c=M$), clean-root squaring at $(1,1,\mathrm{char}\neq 2)$ gives $3,10,34,102$ MACs ($O(3^M)$), plus explicit Bennett schedule for clean $O(M^{\log_2 3})$.
  5. Higher-degree lower bounds & all-characteristic $+1$-MAC separation (Thms 6.3, 6.4): under exact restoration, $T_{\mathrm{MAC}}(P_3;1,c)\ge 5$ (plus exact $r=2$ determinant obstruction against double-dirty last MAC at $m=5$), $T_{\mathrm{MAC}}(P_4;1,c)\ge 5$, $T_{\mathrm{MAC}}(P_d;1,c)\ge d$ ($d\ge 3$), and via degree-doubling split + inverse suffix from $(H,\tau)$, $T_{\mathrm{MAC}}(f;1,c)\ge 2M$ for EVERY nonzero formal degree-$2^M$ polynomial $f(z)$ ($M\ge 2$) over EVERY field (including char $2$ with squares allowed), uniformly in finite $c$, vs.\ all-clean zero-garbage exact $2M-1$ on $x_0^{2^M}, S_M, B_M$.

## Section 1 · Introduction
- **Two motivating questions:** (1) Exact formal MAC penalty of small clean space $s$ with arbitrary finite dirty space $c$ when linear ops are free; (2) Fastest width-$3$ strictly bilinear evaluation of $P_N$ and nonlinear DAGs over every field including $\mathbb{F}_2$.
- **Scope boundary (explicit!):** All MAC lower bounds concern formal polynomial identities in $\mathbb{F}[z,\tau]$ with linear ops free (except explicit read counts and the $\mathbb{F}_5$ functional $12$-step remark); they do not bound unrestricted Turing machines or general decision algorithms.
- **Section map:**
  - Sec 2: Formal model, zero-coeff MAC normalization, all-degree Jacobian transport (Lemma 2.2), char-2 width-2 Frobenius obstruction (Prop 2.3).
  - Sec 3: Exact scalar homogeneous quadratics via simultaneous dirty-row elimination (Thm 3.1) + $s=2$ active-column polar-saturation rigidity (Lemma 3.3).
  - Sec 4: Clean-slack $\sigma=s-k$ thresholds (Thm 4.1), broadcast-MAC & zero-catalytic MatMul (Prop 4.2), zero-slack transport + ordered syzygies (Lemma 4.3), $(x_1 y_1, x_2 y_2)$ bounds (incl.\ $\binom{15}{2}+15=120$ nonzero + $1$ zero = $121$ unretained clean products) & restricted-schedule $R,k=3$ extensions (Thm 4.4).
  - Sec 5: Lagrange DAG compiler (Prop 5.1), twin-pass $O(N^{1+\varepsilon})$ obstruction (Thm 5.2), three-tier $O(N^{1.545701})$ compiler with integer-split proof + $9$-MAC $P_3$ ($10$ over $\mathbb{F}_2$) / $15$-MAC $P_4$ (Thm 5.3), nonlinear DAGs $F_h, S_M, B_M$ + explicit Bennett schedule (Thm 5.4).
  - Sec 6: Reads, $r\ge 2$, homogeneous tail collapse (Lemma 6.1 + Lean bridge), $P_3/P_4/P_d$ & double-dirty $r=2$ obstruction (Thm 6.3), all-characteristic $2M$ degree-doubling split separation on degree-$2^M$ polynomials $x_0^{2^M},S_M,B_M$ vs.\ clean $2M-1$ (Thm 6.4), plus conditional width-3 superpolynomial formal-MAC Remark 6.5 for families in polynomially many variables / $\mathrm{HC}_n$ (via $\tau=0$ compilation to $O((m+1)(n^2+m+1))$ arithmetic circuits vs.\ exact-restoring $(1,2)$ feasibility, strictly formal-polynomial with fixed characteristic and explicit citations `\cite{HCAnth,HCOpen}` preserving exponential rates up to constants in the exponent).

## Section 1.1 · Related Work (8 citations total including Remark 6.5 — keep all cited)
- Three-register formula evaluation: Ben-Or & Cleve `\cite{BenOrCleve1992}`.
- Catalytic space framework: Buhrman, Cleve, Kouck\'y, Loff, & Speelman `\cite{BCKLS2014}`.
- Clean reversible pebbling ($O(M^{\log_2 3})$): Bennett `\cite{Bennett1989}`.
- Bilinear tensor rank / $2\times 2$ MatMul: Strassen `\cite{Strassen1969}`.
- Catalytic tree evaluation & square-root space time simulation: Cook & Mertz `\cite{CookMertz2024}`, Williams `\cite{Williams2025}`.
- Conditional formal arithmetic circuit lower bounds for $\mathrm{HC}_n$ (Remark 6.5): Anthropic preprint `\cite{HCAnth}`, OpenAI preprint `\cite{HCOpen}`.

## Section 7 · Open Problems (4 items)
1. Close $5 \le T_{\mathrm{MAC}}^*(P_3;1,2)\le 9$ ($10$ over $\mathbb{F}_2$), starting with non-double-dirty $m=5$.
2. Close binary $(2,2,1)$ at $c\ge 2$, the narrow $R\ge 3$ subcase at $s=2$, and interleaved $t_a=3$ / squaring for $k=3,c=0$.
3. Superlinear lower bound $\omega(N)$ for $P_N$ at fixed strict width $w=3$ ($\mathrm{CatReg}_{\mathrm{bilin}}(1,2)$).
4. Bridge $2M$ vs.\ $O(M\cdot 2^M)$ ($|\mathbb{F}|>2^M$) / $O(3^M)$ on $S_M$ ($\mathrm{char}\neq 2$) and $B_M$ at $s=1$ (including $2M\to 2M+1$ or $\omega(M)$).

## Standard Back Matter (Pending Public Staging & Human Author Review)
- `Code and Reproducibility` (Python 3 stdlib, two independent C++17 binary solvers incl.\ `p6binary.cpp`, Lean 4 `CatalyticTailCollapse.lean` and `ThreeTierWidth3.lean` checking selected statements; versioned public staging pending).
- `Acknowledgments and AI-Assistance Disclosure` (standard LLM collaboration disclosure; final human author review and attestation pending prior to public release).
