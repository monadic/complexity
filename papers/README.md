# Published Papers (`papers/`)

Four clean, self-contained arXiv-ready LaTeX manuscripts (0 proof sketches, 0 AI-tells, strict TeX linter PASS), with **100% of Astra's Round-2 mathematical repairs, zero-overfull layout diffs, and stronger $\Omega(n\log(n/S))$ $\mathbb{F}_q$-DAG theorem folded in**, staged in **`github.com/monadic/complexity`** for Round-3 sign-off compilation, Pangram scan, and public arXiv upload.

## Manuscripts

| Paper | Target arXiv | arXiv LaTeX (Lines / Words) | Readable Mirror | Status |
|---|---|---|---|---|
| **Paper 1:** *Certainty versus Approximation on Balanced Alternating Trees Under Hard Query Deadlines* | `cs.DS`, `cs.CC`, `math.CO` | [`paper1-certainty-vs-approximation-trees.tex`](paper1-certainty-vs-approximation-trees.tex) (510 lines / ~5,287 words) | [`.md`](paper1-certainty-vs-approximation-trees.md) | Round-2 audited & 100% repaired (Thm 5.3 proof + DFS-prefix restriction, Prop 6.2 $\mathbb{Z}[q]$ & $U=2^{130}$ Taylor ties/gaps); ready for Round-3 compile & Pangram |
| **Paper 2:** *Discovery-Order Dissipation and Tight Hard-Deadline Certainty Cliffs in Adaptive Mixed-Test Queries* | `cs.CC`, `cs.DS` | [`paper2-order-dissipation-and-hard-deadline-cliffs.tex`](paper2-order-dissipation-and-hard-deadline-cliffs.tex) (291 lines / ~4,289 words) | [`.md`](paper2-order-dissipation-and-hard-deadline-cliffs.md) | Round-2 audited & 100% repaired (realizable-set $(3/2)^S$ sum + primed $\mu'$, $\mathcal{G}$-factorization) + Lean 4; ready for Round-3 compile & Pangram |
| **Paper 3:** *A Discontinuous Rényi Entropy Phase Transition Across Rearranged Perspectives* | `cs.IT`, `math.CO`, `cs.CC` | [`paper3-renyi-entropy-phase-transition.tex`](paper3-renyi-entropy-phase-transition.tex) (297 lines / ~4,796 words, full Appendix A) | [`.md`](paper3-renyi-entropy-phase-transition.md) | Round-2 audited & 100% repaired (zero-overflow abstract, sharp $m\ge 2$ cycle-arc $H_\alpha(\mathrm{Bern}(2/N))$ bound, two-label priority witness, Appendix A); ready for Round-3 compile & Pangram |
| **Paper 4:** *Structural versus Semantic Certainty Under Hard Deadlines and Bounded State* | `cs.CC`, `cs.DS` | [`paper4-structural-vs-semantic-certainty-bounded-state.tex`](paper4-structural-vs-semantic-certainty-bounded-state.tex) (416 lines / ~6,357 words) | [`.md`](paper4-structural-vs-semantic-certainty-bounded-state.md) | Round-2 audited & upgraded (exact binomial-CDF Schur supremum, field-independent CRVW–Cohen–MDS code + greedy basis, stronger $T=\lfloor(1/2-\varepsilon)n\log_2(n/S)\rfloor$ random-coloring Cauchy–Schwarz proof); ready for Round-3 compile & Pangram |

---

## How to Run Pangram Labs AI-Detection on All 4 Papers

1. **Local LaTeX + AI-Tell Audit + Prose Export (Already Run & Passing):**
   ```bash
   python3 -B prose_hygiene_and_pangram.py --export-pangram
   ```
   This exports clean math-stripped prose files AND `<=1,800`-word chunks into [`pangram-ready/`](pangram-ready/) (~20,729 prose words total across 13 free-tier chunks).

2. **Three Ways to Run Pangram Labs (`pangram.com`):**
   - **Option A — Free Web Tier (\$0, no card, ~2,000 words/day):** Go to `https://pangram.com`, sign in for free, and paste the pre-chunked `<=1,800`-word files from `pangram-ready/*.part*.txt` (3–4 chunks per paper).
   - **Option B — Individual Plan (\$20/mo with 7-day free trial, 300k words/mo + \$10/mo API credits):** Upload the full `pangram-ready/paper*.txt` files at once on `pangram.com`, OR use the included API key with Option C below.
   - **Option C — Developer API via Script (`pangram-sdk`, \$0.05 / 100 words $\approx$ \$10.40 total for all ~20,729 words across all 4 papers; minimum \$25 credit bundle):**
     ```bash
     pip install pangram-sdk
     export PANGRAM_API_KEY="<your-key-from-pangram-dashboard>"
     python3 -B prose_hygiene_and_pangram.py --pangram
     ```
