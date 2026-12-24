# Published Papers Hub (`complexity-research/published-papers/`)

Four clean, self-contained arXiv-ready LaTeX manuscripts (0 proof sketches, 0 AI-tells, strict TeX linter PASS), staged for the private repository **`github.com/monadic/complexity`** and public arXiv upload once Round-2 compilation, Pangram scan, and final author metadata are complete.

## Manuscripts

| Paper | Target arXiv | arXiv LaTeX (Lines / Words) | Readable Mirror | Status |
|---|---|---|---|---|
| **Paper 1:** *Certainty versus Approximation on Balanced Alternating Trees Under Hard Query Deadlines* | `cs.DS`, `cs.CC`, `math.CO` | [`paper1-certainty-vs-approximation-trees.tex`](paper1-certainty-vs-approximation-trees.tex) (486 lines / ~4,220 words) | [`.md`](paper1-certainty-vs-approximation-trees.md) | Cross-audited + full proofs restored; ready for Round-2 compile & Pangram |
| **Paper 2:** *Discovery-Order Dissipation and Tight Hard-Deadline Certainty Cliffs in Adaptive Mixed-Test Queries* | `cs.CC`, `cs.DS` | [`paper2-order-dissipation-and-hard-deadline-cliffs.tex`](paper2-order-dissipation-and-hard-deadline-cliffs.tex) (278 lines / ~4,089 words) | [`.md`](paper2-order-dissipation-and-hard-deadline-cliffs.md) | Cross-audited + Lean 4 + full proofs restored; ready for Round-2 compile & Pangram |
| **Paper 3:** *A Discontinuous Rényi Entropy Phase Transition Across Rearranged Perspectives* | `cs.IT`, `math.CO`, `cs.CC` | [`paper3-renyi-entropy-phase-transition.tex`](paper3-renyi-entropy-phase-transition.tex) (281 lines / ~4,208 words, full Appendix A) | [`.md`](paper3-renyi-entropy-phase-transition.md) | Cross-audited + full proofs & Appendix A restored; ready for Round-2 compile & Pangram |
| **Paper 4:** *Structural versus Semantic Certainty Under Hard Deadlines and Bounded State* | `cs.CC`, `cs.DS` | [`paper4-structural-vs-semantic-certainty-bounded-state.tex`](paper4-structural-vs-semantic-certainty-bounded-state.tex) (371 lines / ~5,090 words) | [`.md`](paper4-structural-vs-semantic-certainty-bounded-state.md) | Direction A Waves 1–2 packaged; `ag/21` & `wave2.md` cross-audited, `ag/22` queued for Astra audit |

*(The superseded combined Paper 2 draft is archived in [`archive/combined-paper2-superseded/`](../archive/combined-paper2-superseded/).)*

---

## How to Run Pangram Labs AI-Detection on All 4 Papers

1. **Local LaTeX + AI-Tell Audit + Prose Export (Already Run & Passing):**
   ```bash
   python3 -B papers/prose_hygiene_and_pangram.py --export-pangram
   ```
   This exports clean math-stripped prose files AND `<=1,800`-word chunks into [`pangram-ready/`](pangram-ready/).

2. **Three Ways to Run Pangram Labs (`pangram.com`):**
   - **Option A — Free Web Tier (\$0, no card, ~2,000 words/day):** Go to `https://pangram.com`, sign in for free, and paste the pre-chunked `<=1,800`-word files from `pangram-ready/*.part*.txt` (3 chunks per paper).
   - **Option B — Individual Plan (\$20/mo with 7-day free trial, 300k words/mo + \$10/mo API credits):** Upload the full `pangram-ready/paper*.txt` files at once on `pangram.com`, OR use the included API key with Option C below.
   - **Option C — Developer API via Script (`pangram-sdk`, \$0.05 / 100 words $\approx$ \$9 total for all ~17,600 words across all 4 papers; minimum \$25 credit bundle):**
     ```bash
     pip install pangram-sdk
     export PANGRAM_API_KEY="<your-key-from-pangram-dashboard>"
     python3 -B papers/prose_hygiene_and_pangram.py --pangram
     ```
