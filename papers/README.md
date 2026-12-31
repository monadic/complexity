# Papers, notes and technical reports

**Status:** AI-assisted preprints; cross-checked by three AI systems; not peer reviewed.

Each document has a LaTeX source (`.tex`), a short summary (`.md`) in this directory, and a PDF at `https://monadic.github.io/complexity/pdfs/<name>.pdf`. The checking code is in [`../verification/`](../verification/) (see [`../verification/README.md`](../verification/README.md) for the paper-by-paper scope of Lean 4 and Python checks).

The 21 documents are sorted by how they should be read, not by number.

- **Papers** carry the five main results.
- **Notes** each hold one result that stands by itself. They are longer than they need to be and will be shortened.
- **Technical reports** record methods, limits of methods and work in progress. Read them for the constructions; do not cite their headline statements without reading the scope section.

## Papers

| Result | Document | Pages | Lean module |
|---|---|---:|---|
| 1. Circuits that exclude a fixed minor, in space O_h(T^{2/5} (log T)^{1/5}) | Paper 14: [summary](paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.md), [TeX](paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.pdf) | 47 | `ConstructiveHolonomyAndSubTwoFifths.lean` |
| 1, first part: bounded genus and apex gates (Sections 2 and 3). Section 4 is a note, listed below | Paper 10: [summary](paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.md), [TeX](paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.pdf) | 38 | `GeometricCatalyticSimulation.lean` |
| 2. SAT needs time n^{1.33359} on one work tape of unbounded size, with the input read-only on its own tape or by random access | Paper 9: [summary](paper9-exact-algebraic-sat-ph-separator-bounds.md), [TeX](paper9-exact-algebraic-sat-ph-separator-bounds.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper9-exact-algebraic-sat-ph-separator-bounds.pdf) | 25 | `SeparatorAlternationLaws.lean` |
| 3. One work tape in space O(T^{2/5} log^{3/5} T): an explicit log factor for the bound OpenAI published in October 2026, and bounds for few reversals | Paper 15: [summary](paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.md), [TeX](paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.pdf) | 43 | `NonObliviousOneTapeAndBayesianLaws.lean` |
| 3, extension: one unrestricted tape plus extra tapes with few reversals (Sections 2 and 3). Sections 4 and 5 are a technical report, listed below | Paper 18: [summary](paper18-bounded-reversal-multitape-and-frobenius-barriers.md), [TeX](paper18-bounded-reversal-multitape-and-frobenius-barriers.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper18-bounded-reversal-multitape-and-frobenius-barriers.pdf) | 47 | `BoundedReversalAndFrobeniusSubexpLaws.lean` |
| 4. A product of N variables with strictly three registers in O(N^{1.5457}) multiplications | Paper 6: [summary](paper6-catalytic-algebraic-pebbling.md), [TeX](paper6-catalytic-algebraic-pebbling.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper6-catalytic-algebraic-pebbling.pdf) | 28 | `CatalyticTailCollapse.lean`, `ThreeTierWidth3.lean` |
| 5. Two-round communication gains almost nothing from borrowed memory that is always restored, in the model of Pyne, Sheffield and Wang (ITCS 2025) with a more permissive restoration rule | Paper 8: [summary](paper8-nondet-alternating-catalytic-and-witness-work.md), [TeX](paper8-nondet-alternating-catalytic-and-witness-work.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper8-nondet-alternating-catalytic-and-witness-work.pdf) | 27 | `NondetCatalyticPebbles.lean` |

## Notes

| Subject | Document | Pages |
|---|---|---:|
| Certainty against approximation when evaluating trees under a query deadline | Paper 1: [summary](paper1-certainty-vs-approximation-trees.md), [TeX](paper1-certainty-vs-approximation-trees.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper1-certainty-vs-approximation-trees.pdf) | 24 |
| How the order of discovery changes expected work under a hard cap | Paper 2: [summary](paper2-order-dissipation-and-hard-deadline-cliffs.md), [TeX](paper2-order-dissipation-and-hard-deadline-cliffs.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper2-order-dissipation-and-hard-deadline-cliffs.pdf) | 11 |
| A jump in Rényi entropy at order 1 for rearranged sign functions | Paper 3: [summary](paper3-renyi-entropy-phase-transition.md), [TeX](paper3-renyi-entropy-phase-transition.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper3-renyi-entropy-phase-transition.pdf) | 12 |
| Certificates, checksums and pebbling with bounded state | Paper 4: [summary](paper4-structural-vs-semantic-certainty-bounded-state.md), [TeX](paper4-structural-vs-semantic-certainty-bounded-state.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper4-structural-vs-semantic-certainty-bounded-state.pdf) | 18 |
| Explicit layouts with near-maximal entropy from expander graphs | Paper 5: [summary](paper5-explicit-shannon-layouts.md), [TeX](paper5-explicit-shannon-layouts.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper5-explicit-shannon-layouts.pdf) | 23 |
| Tree evaluation using only borrowed memory | Paper 7: [summary](paper7-dirty-cross-char-and-mixed-radix-crt.md), [TeX](paper7-dirty-cross-char-and-mixed-radix-crt.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper7-dirty-cross-char-and-mixed-radix-crt.pdf) | 23 |
| Machines in more than one dimension and bit-level random-access machines in about T^{2/3} space (Section 4). Read with Anthropic's Note 000162 | Paper 10: links above | 38 |
| Rereading memory, and SAT thresholds for machines with stacks | Paper 11: [summary](paper11-reread-surprises-stack-book-and-crossing-depth-sat.md), [TeX](paper11-reread-surprises-stack-book-and-crossing-depth-sat.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper11-reread-surprises-stack-book-and-crossing-depth-sat.pdf) | 44 |
| A calculus of head paths, and hierarchies for input heads | Paper 12: [summary](paper12-possible-worlds-path-calculus-williams-boards-and-motion-entropy.md), [TeX](paper12-possible-worlds-path-calculus-williams-boards-and-motion-entropy.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper12-possible-worlds-path-calculus-williams-boards-and-motion-entropy.pdf) | 51 |
| Four-cycle products that tell apart summaries with equal entropy; the group A₅ | Paper 13: [summary](paper13-constructive-holonomy-nonabelian-sheaves-and-weakly-terminal-orbits.md), [TeX](paper13-constructive-holonomy-nonabelian-sheaves-and-weakly-terminal-orbits.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper13-constructive-holonomy-nonabelian-sheaves-and-weakly-terminal-orbits.pdf) | 49 |

## Technical reports

| Subject | Document | Pages |
|---|---|---:|
| Nonlinear certificates, skip trees and walks on A₅ | Paper 16: [summary](paper16-nonlinear-certificates-skip-tree-rounds-and-nonabelian-forecasting.md), [TeX](paper16-nonlinear-certificates-skip-tree-rounds-and-nonabelian-forecasting.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper16-nonlinear-certificates-skip-tree-rounds-and-nonabelian-forecasting.pdf) | 47 |
| Two formal systems of trading rules, solved exactly. These are results about the rule systems; no new bound for SAT is claimed. Also rounds that share one interpolation variable | Paper 17: [summary](paper17-algebraic-alternation-trading-phase-map-and-frobenius-rounds.md), [TeX](paper17-algebraic-alternation-trading-phase-map-and-frobenius-rounds.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper17-algebraic-alternation-trading-phase-map-and-frobenius-rounds.pdf) | 49 |
| Limits on sharing one interpolation variable across rounds (Sections 4 and 5) | Paper 18: links above | 47 |
| Borrowed-memory constructions written as typed programs; cached random-access machines | Paper 19: [summary](paper19-quantitative-catalytic-type-theory-board-algebras-and-cache-compression.md), [TeX](paper19-quantitative-catalytic-type-theory-board-algebras-and-cache-compression.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper19-quantitative-catalytic-type-theory-board-algebras-and-cache-compression.pdf) | 45 |
| Space bounds for three restricted machine models, limits of the epoch method, and monotone grid circuits | Paper 20: [summary](paper20-unified-non-oblivious-space-compression-and-frobenius-closure.md), [TeX](paper20-unified-non-oblivious-space-compression-and-frobenius-closure.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper20-unified-non-oblivious-space-compression-and-frobenius-closure.pdf) | 53 |
| Ten combined inequalities for multi-tape time. The time bounds are for machines that must bring each pair of cells under two heads at once | Paper 21: [summary](paper21-five-axis-compound-invariant-algebra-and-nonabelian-multicut-redundancy.md), [TeX](paper21-five-axis-compound-invariant-algebra-and-nonabelian-multicut-redundancy.tex), [PDF](https://monadic.github.io/complexity/pdfs/paper21-five-axis-compound-invariant-algebra-and-nonabelian-multicut-redundancy.pdf) | 47 |

## What the Lean modules check

The Lean files check finite and arithmetic steps: identities, inequalities between exponents, counting lemmas and small protocols. They do not model Turing machines or measure space. The reductions to machine models are proved on paper. Each paper says which of its steps is checked; [`../verification/README.md`](../verification/README.md) lists every paper side by side.

For worked examples before the proofs, start with [`../PRIMER.md`](../PRIMER.md).
