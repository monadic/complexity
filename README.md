# `monadic/complexity` · Preprints & Reproducible Verification Suites

Private research repository containing **eight continuous standalone arXiv-ready LaTeX manuscripts (`Papers 1–8`)** — each cross-audited mathematically, Tectonic-verified with zero warnings/overflows, equipped with a transparent pending-attestation AI-assistance disclosure and a terse facts-only author rewrite outline — plus Pangram-ready stripped prose exports, **20 self-contained Python 3 verification suites** (zero external dependencies), **9 C++17 large-scale drivers**, **7 pure zero-Mathlib Lean 4 formalization modules**, and cross-audited technical research reports.

## Continuous Manuscript Suite (`papers/` — `8/8` Complete & Lint-Clean)

| Paper | Target arXiv | LaTeX Source | Rewrite Outline | Summary |
|---|---|---|---|---|
| **Paper 1** | `cs.DS`, `cs.CC`, `math.CO` | [`paper1-certainty-vs-approximation-trees.tex`](papers/paper1-certainty-vs-approximation-trees.tex) | [`paper1-outline.md`](papers/rewrite-outlines/paper1-outline.md) | Certainty vs. approximation on balanced alternating trees under hard query deadlines (minimum-rank priority, unrestricted max-partner priority Thm 5.3 + 8/12/16-leaf shattering Prop 5.4, tilted-variance leading-log equivalence, myopic MI vs. lookahead). |
| **Paper 2** | `cs.CC`, `cs.DS` | [`paper2-order-dissipation-and-hard-deadline-cliffs.tex`](papers/paper2-order-dissipation-and-hard-deadline-cliffs.tex) | [`paper2-outline.md`](papers/rewrite-outlines/paper2-outline.md) | Discovery-order dissipation and tight expected-work vs. hard-cap certainty cliffs in adaptive mixed-test queries (with Lean 4 dual-quotient counting module). |
| **Paper 3** | `cs.IT`, `math.CO`, `cs.CC` | [`paper3-renyi-entropy-phase-transition.tex`](papers/paper3-renyi-entropy-phase-transition.tex) | [`paper3-outline.md`](papers/rewrite-outlines/paper3-outline.md) | Exact discontinuous Rényi entropy phase transition at $\alpha_c=1$ across rearranged perspectives, exact 3-class critical-window variational formula $V_{k,c}(\lambda)$ (full Appendix A), and exact $m=2$ closed form. |
| **Paper 4** | `cs.CC`, `cs.DS` | [`paper4-structural-vs-semantic-certainty-bounded-state.tex`](papers/paper4-structural-vs-semantic-certainty-bounded-state.tex) | [`paper4-outline.md`](papers/rewrite-outlines/paper4-outline.md) | Structural short-circuiting black pebbling vs. order-free bounded-state semantic certainty (explicit `MPebble` conventions, 2-pebble 16/16 exact predictor on `Cyclic-Butterfly-4`, $\mathbb{Z}/4\mathbb{Z}[X]$ Hankel reduction, and Schur-complement / CRVW–Cohen–MDS $O(N)$-gate $\mathbb{F}_q$-DAG calibration up to $T=\lfloor(1/2-\varepsilon)n\log_2(n/S)\rfloor$ symbol probes). |
| **Paper 5** | `cs.IT`, `math.CO`, `cs.CC` | [`paper5-explicit-shannon-layouts.tex`](papers/paper5-explicit-shannon-layouts.tex) | [`paper5-outline.md`](papers/rewrite-outlines/paper5-outline.md) | Explicit $O(\log N)$-space multi-layout Shannon expanders: signed-expander bounds ($m=3,4$), all-even-$N$ $\mathrm{PGL}_2(\mathbb{F}_q)$ LPS pair-graph coupling $(1-o(1))\log_2\min(\sqrt{m},N)$ (both Legendre symbols), refutation of direct products, concavity-sharpened odd-$k$ constant $t_{**}=(15-\sqrt{113})/8$, exact $m+1$ affine matroid bound, projective $\Omega_4$ collinearity barrier, and Rosenthal moment obstructions. |
| **Paper 6** | `cs.CC`, `math.AC` | [`paper6-catalytic-algebraic-pebbling.tex`](papers/paper6-catalytic-algebraic-pebbling.tex) | [`paper6-outline.md`](papers/rewrite-outlines/paper6-outline.md) | Catalytic algebraic pebbling & exact multiplication-accumulation (`MAC`) penalties in zero-oracle reversible register machines: exact scalar/multi-output clean-slack $\sigma=s-k$ cliffs, exact binary 6-MAC optimum for $(x_1y_1,x_2y_2)$, Three-Tier width-3 $O(N^{1.545701})$ compiler, all-characteristic $T_{\mathrm{MAC}}(x_0^{2^M};1,c)\ge 2M$ (with squares) & $2M+1$ (strict/odd-char), and conditional superpolynomial $\mathrm{HC}_n$ corollary (with Lean 4 modules). |
| **Paper 7** | `cs.CC`, `math.GR` | [`paper7-dirty-cross-char-and-mixed-radix-crt.tex`](papers/paper7-dirty-cross-char-and-mixed-radix-crt.tex) | [`paper7-outline.md`](papers/rewrite-outlines/paper7-outline.md) | Dirty-to-dirty cross-characteristic converters ($L^*=2$ unified $\mathrm{AGL}_1$ coloring, exact $2^b\mid|R|$ companion theorem, bare even $L^*=3$), Wilson Homogenized Telescoping + Global Half-Width MSB Folding giving $O((b+h)\log\log b)\implies O(\sqrt{T}\log\log T)$ pure dirty bits for structured $\mathrm{TC}^0$ `TreeEval`, nilpotent/metabelian walls, and blocked fixed-degree-$d$ polynomial-threshold evaluation (with zero-recursion C++17 drivers & Lean 4 modules). |
| **Paper 8** | `cs.CC`, `cs.DS` | [`paper8-nondet-alternating-catalytic-and-witness-work.tex`](papers/paper8-nondet-alternating-catalytic-and-witness-work.tex) | [`paper8-outline.md`](papers/rewrite-outlines/paper8-outline.md) | Nondeterministic and alternating catalytic computation & witness–work cliffs: sharp `MA-CatBWPeb` vs. `AM-CatBWPeb` separation, corrected rectangle-density law & 3-way `P`/`NP`/`coNP` at $c=\infty$, Hidden-Order Walk 3-way witness–cliff duality, all-$k$ monotone alternating hierarchy, subgroup-max $d_{\max}(G)$ wall, exterior-power $\Lambda^d$ phase transition, and strict infinite all-$R$ `CatComm` round hierarchy (with Lean 4 module). |

## One-Command Verification (`21/21` Suites)

Requires Python 3 (standard library only, no third-party packages):

```bash
python3 -B verify_all.py
```

This runs all **20 Python verification suites** under `verification/python/` (covering Papers 1–8) AND runs the strict LaTeX/AI-tell hygiene linter across all **8 manuscripts** under `papers/`. For large-scale C++17 companion drivers (Papers 1, 5, 6, 7), see [`verification/cpp/README.md`](verification/cpp/README.md).

## Pangram Labs AI-Detection & Rewrite Outlines (`papers/pangram-ready/`, `papers/rewrite-outlines/`)

Readable inline-math-converted prose exports (using our single-pass zero-corruption LaTeX converter), narrative-only excerpts (`*.narrative.txt`), and paragraph-preserved `<=1,800`-word chunks are pre-generated in `papers/pangram-ready/` for all 8 manuscripts. Terse facts-only author rewrite outlines (zero drafted prose) live in `papers/rewrite-outlines/`. To re-export or run via the Pangram Labs developer API (`pangram-sdk`):

```bash
python3 -B papers/prose_hygiene_and_pangram.py --export-pangram
# With API key (pip install pangram-sdk):
export PANGRAM_API_KEY="<your-key>"
python3 -B papers/prose_hygiene_and_pangram.py --pangram
```

## Pure Lean 4 Formalization Modules (`verification/lean/`)

Zero-Mathlib Lean 4 modules (standard axioms only, zero `sorry`):
- `AvoidanceCount.lean` & `AutomatonCounterexample.lean` — Paper 2 Lemma 2.1 dual-quotient avoidance count & Section 3 stopping-time violation lemma.
- `CatalyticTailCollapse.lean` & `ThreeTierWidth3.lean` — Paper 6 formal MAC tail collapse & Three-Tier width-3 catalytic identities.
- `DirtyCrossCharLift.lean` & `UnifiedConverterAndCompanion.lean` — Paper 7 parametric $L^*=2$ dirty-to-dirty converters ($\mathrm{AGL}_1$, $D_{2p}$, $A_4$), parity/companion obstructions, homogenized 6-call local gate, and global mixed-radix complement safety.
- `NondetCatalyticPebbles.lean` — Paper 8 Hypercube Complement Protocol, nondeterministic catalytic injectivity, $R=1.5$/$R=2$ packing bounds, and `AM-CatBWPeb` polynomial identities.
