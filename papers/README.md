# Published Papers (`papers/`)

Eight continuous, self-contained arXiv-ready LaTeX manuscripts (`Papers 1–8` — zero proof sketches, zero AI-tells, strict TeX linter PASS across all 8, and zero-warning Tectonic PDF visual checks across all 8), staged in **`github.com/monadic/complexity`** for author voice rewrite, Pangram scan, and arXiv upload.

## Continuous Manuscript Suite (`8/8`)

| Paper | Target arXiv | arXiv LaTeX | Readable Mirror | Rewrite Outline |
|---|---|---|---|---|
| **Paper 1:** *Certainty versus Approximation on Balanced Alternating Trees Under Hard Query Deadlines* | `cs.DS`, `cs.CC`, `math.CO` | [`paper1-certainty-vs-approximation-trees.tex`](paper1-certainty-vs-approximation-trees.tex) | [`.md`](paper1-certainty-vs-approximation-trees.md) | [`paper1-outline.md`](rewrite-outlines/paper1-outline.md) |
| **Paper 2:** *Discovery-Order Dissipation and Tight Hard-Deadline Certainty Cliffs in Adaptive Mixed-Test Queries* | `cs.CC`, `cs.DS` | [`paper2-order-dissipation-and-hard-deadline-cliffs.tex`](paper2-order-dissipation-and-hard-deadline-cliffs.tex) | [`.md`](paper2-order-dissipation-and-hard-deadline-cliffs.md) | [`paper2-outline.md`](rewrite-outlines/paper2-outline.md) |
| **Paper 3:** *A Discontinuous Rényi Entropy Phase Transition Across Rearranged Perspectives* | `cs.IT`, `math.CO`, `cs.CC` | [`paper3-renyi-entropy-phase-transition.tex`](paper3-renyi-entropy-phase-transition.tex) | [`.md`](paper3-renyi-entropy-phase-transition.md) | [`paper3-outline.md`](rewrite-outlines/paper3-outline.md) |
| **Paper 4:** *Structural versus Semantic Certainty Under Hard Deadlines and Bounded State* | `cs.CC`, `cs.DS` | [`paper4-structural-vs-semantic-certainty-bounded-state.tex`](paper4-structural-vs-semantic-certainty-bounded-state.tex) | [`.md`](paper4-structural-vs-semantic-certainty-bounded-state.md) | [`paper4-outline.md`](rewrite-outlines/paper4-outline.md) |
| **Paper 5:** *Explicit $O(\log N)$-Space Multi-Layout Shannon Expanders* | `cs.IT`, `math.CO`, `cs.CC` | [`paper5-explicit-shannon-layouts.tex`](paper5-explicit-shannon-layouts.tex) | [`.md`](paper5-explicit-shannon-layouts.md) | [`paper5-outline.md`](rewrite-outlines/paper5-outline.md) |
| **Paper 6:** *Catalytic Algebraic Pebbling and Exact Multiplication-Accumulation Lower Bounds* | `cs.CC`, `math.AC` | [`paper6-catalytic-algebraic-pebbling.tex`](paper6-catalytic-algebraic-pebbling.tex) | [`.md`](paper6-catalytic-algebraic-pebbling.md) | [`paper6-outline.md`](rewrite-outlines/paper6-outline.md) |
| **Paper 7:** *Dirty Cross-Characteristic Converters and Mixed-Radix CRT Tree Evaluation* | `cs.CC`, `math.GR` | [`paper7-dirty-cross-char-and-mixed-radix-crt.tex`](paper7-dirty-cross-char-and-mixed-radix-crt.tex) | [`.md`](paper7-dirty-cross-char-and-mixed-radix-crt.md) | [`paper7-outline.md`](rewrite-outlines/paper7-outline.md) |
| **Paper 8:** *Nondeterministic and Alternating Catalytic Computation and Witness–Work Cliffs* | `cs.CC`, `cs.DS` | [`paper8-nondet-alternating-catalytic-and-witness-work.tex`](paper8-nondet-alternating-catalytic-and-witness-work.tex) | [`.md`](paper8-nondet-alternating-catalytic-and-witness-work.md) | [`paper8-outline.md`](rewrite-outlines/paper8-outline.md) |

---

## Running Local Hygiene & Pangram Labs AI-Detection (`8/8`)

```bash
python3 -B prose_hygiene_and_pangram.py --export-pangram
# Optional developer API check (pip install pangram-sdk):
export PANGRAM_API_KEY="<your-key>"
python3 -B prose_hygiene_and_pangram.py --pangram
```

Pre-exported clean prose (`*.txt`), narrative-only (`*.narrative.txt`), and paragraph-preserved `<=1,800`-word chunks (`*.part*of*.txt`) live in [`pangram-ready/`](pangram-ready/).
