# Papers, notes and technical reports

**Status:** AI-assisted preprints; cross-checked by three AI systems; not peer reviewed.

Each document has a LaTeX source (`.tex`), a short summary (`.md`) in this directory, and a PDF at `https://monadic.github.io/complexity/pdfs/<name>.pdf`. The checking code is in [`../verification/`](../verification/) (see [`../verification/README.md`](../verification/README.md) for the paper-by-paper scope of Lean 4 and Python checks).

The 21 documents are sorted by reading priority rather than number.

- **Papers** carry the four main results.
- **Notes** each hold one standalone result. They are longer than they need to be and will be shortened.
- **Technical reports** record methods, limits of methods and work in progress. Read them for the constructions; check each document's scope section before citing headline statements.

## Papers

| Result | Document | Pages | Lean module |
|---|---|---:|---|
| 1. Circuits excluding a fixed minor K<sub>h</sub>, in space O<sub>h</sub>(T<sup>2/5</sup> (log T)<sup>1/5</sup>) | Paper 14: [PDF](https://monadic.github.io/complexity/pdfs/paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.pdf), [summary](paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.md), [TeX](paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.tex) | 47 | `ConstructiveHolonomyAndSubTwoFifths.lean` |
| 1, part A: bounded genus and apex gates (Sections 2 and 3). Section 4 is a note, listed below | Paper 10: [PDF](https://monadic.github.io/complexity/pdfs/paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.pdf), [summary](paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.md), [TeX](paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.tex) | 38 | `GeometricCatalyticSimulation.lean` |
| 2. SAT is not solvable in time O(n<sup>c</sup>) for c < 1.33359 (1D) on one unbounded work tape with separate read-only input | Paper 9: [PDF](https://monadic.github.io/complexity/pdfs/paper9-exact-algebraic-sat-ph-separator-bounds.pdf), [summary](paper9-exact-algebraic-sat-ph-separator-bounds.md), [TeX](paper9-exact-algebraic-sat-ph-separator-bounds.tex) | 25 | `SeparatorAlternationLaws.lean` |
| 3. One work tape in space O(T<sup>2/5</sup> log<sup>3/5</sup> T): explicit log factor for OpenAI (Oct. 2026) plus reversal-layered O(T<sup>3/8</sup> log T) bounds | Paper 15: [PDF](https://monadic.github.io/complexity/pdfs/paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.pdf), [summary](paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.md), [TeX](paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.tex) | 43 | `NonObliviousOneTapeAndBayesianLaws.lean` |
| 3, extension: one unrestricted tape plus extra tapes making k reversals (Sections 2 and 3). Sections 4 and 5 are a technical report below | Paper 18: [PDF](https://monadic.github.io/complexity/pdfs/paper18-bounded-reversal-multitape-and-frobenius-barriers.pdf), [summary](paper18-bounded-reversal-multitape-and-frobenius-barriers.md), [TeX](paper18-bounded-reversal-multitape-and-frobenius-barriers.tex) | 47 | `BoundedReversalAndFrobeniusSubexpLaws.lean` |
| 4. Product x<sub>1</sub>⋯x<sub>N</sub> with strictly three registers in O(N<sup>1.5457</sup>) multiplications | Paper 6: [PDF](https://monadic.github.io/complexity/pdfs/paper6-catalytic-algebraic-pebbling.pdf), [summary](paper6-catalytic-algebraic-pebbling.md), [TeX](paper6-catalytic-algebraic-pebbling.tex) | 28 | `CatalyticTailCollapse.lean`, `ThreeTierWidth3.lean` |

## Notes

| Subject | Document | Pages |
|---|---|---:|
| Catalytic communication: strict all-R pointer-chasing hierarchy Ω(K/R<sup>3</sup>) and extension of Pyne, Sheffield and Wang's (ITCS 2025) two-round collapse to receiver restoration | Paper 8: [PDF](https://monadic.github.io/complexity/pdfs/paper8-nondet-alternating-catalytic-and-witness-work.pdf), [summary](paper8-nondet-alternating-catalytic-and-witness-work.md), [TeX](paper8-nondet-alternating-catalytic-and-witness-work.tex) | 27 |
| Certainty against approximation when evaluating trees under a query deadline | Paper 1: [PDF](https://monadic.github.io/complexity/pdfs/paper1-certainty-vs-approximation-trees.pdf), [summary](paper1-certainty-vs-approximation-trees.md), [TeX](paper1-certainty-vs-approximation-trees.tex) | 24 |
| How the order of discovery changes expected work under a hard cap | Paper 2: [PDF](https://monadic.github.io/complexity/pdfs/paper2-order-dissipation-and-hard-deadline-cliffs.pdf), [summary](paper2-order-dissipation-and-hard-deadline-cliffs.md), [TeX](paper2-order-dissipation-and-hard-deadline-cliffs.tex) | 11 |
| A jump in Rényi entropy at order 1 for rearranged sign functions | Paper 3: [PDF](https://monadic.github.io/complexity/pdfs/paper3-renyi-entropy-phase-transition.pdf), [summary](paper3-renyi-entropy-phase-transition.md), [TeX](paper3-renyi-entropy-phase-transition.tex) | 12 |
| Certificates, checksums and pebbling with bounded state | Paper 4: [PDF](https://monadic.github.io/complexity/pdfs/paper4-structural-vs-semantic-certainty-bounded-state.pdf), [summary](paper4-structural-vs-semantic-certainty-bounded-state.md), [TeX](paper4-structural-vs-semantic-certainty-bounded-state.tex) | 18 |
| Explicit layouts with near-maximal entropy from expander graphs | Paper 5: [PDF](https://monadic.github.io/complexity/pdfs/paper5-explicit-shannon-layouts.pdf), [summary](paper5-explicit-shannon-layouts.md), [TeX](paper5-explicit-shannon-layouts.tex) | 23 |
| Tree evaluation using only borrowed memory | Paper 7: [PDF](https://monadic.github.io/complexity/pdfs/paper7-dirty-cross-char-and-mixed-radix-crt.pdf), [summary](paper7-dirty-cross-char-and-mixed-radix-crt.md), [TeX](paper7-dirty-cross-char-and-mixed-radix-crt.tex) | 23 |
| Machines in more than one dimension and bit-level random-access machines in about T<sup>2/3</sup> space (Section 4). Read alongside Anthropic's Note 000162 | Paper 10: links above | 38 |
| Rereading memory, and SAT thresholds for machines with stacks | Paper 11: [PDF](https://monadic.github.io/complexity/pdfs/paper11-reread-surprises-stack-book-and-crossing-depth-sat.pdf), [summary](paper11-reread-surprises-stack-book-and-crossing-depth-sat.md), [TeX](paper11-reread-surprises-stack-book-and-crossing-depth-sat.tex) | 44 |
| A calculus of head paths, and hierarchies for input heads | Paper 12: [PDF](https://monadic.github.io/complexity/pdfs/paper12-possible-worlds-path-calculus-williams-boards-and-motion-entropy.pdf), [summary](paper12-possible-worlds-path-calculus-williams-boards-and-motion-entropy.md), [TeX](paper12-possible-worlds-path-calculus-williams-boards-and-motion-entropy.tex) | 51 |
| Four-cycle products that distinguish summaries with equal entropy; the group A<sub>5</sub> | Paper 13: [PDF](https://monadic.github.io/complexity/pdfs/paper13-constructive-holonomy-nonabelian-sheaves-and-weakly-terminal-orbits.pdf), [summary](paper13-constructive-holonomy-nonabelian-sheaves-and-weakly-terminal-orbits.md), [TeX](paper13-constructive-holonomy-nonabelian-sheaves-and-weakly-terminal-orbits.tex) | 49 |

## Technical reports

| Subject | Document | Pages |
|---|---|---:|
| Nonlinear certificates, skip trees and walks on A<sub>5</sub> | Paper 16: [PDF](https://monadic.github.io/complexity/pdfs/paper16-nonlinear-certificates-skip-tree-rounds-and-nonabelian-forecasting.pdf), [summary](paper16-nonlinear-certificates-skip-tree-rounds-and-nonabelian-forecasting.md), [TeX](paper16-nonlinear-certificates-skip-tree-rounds-and-nonabelian-forecasting.tex) | 47 |
| Two formal systems of trading rules, solved exactly (no new SAT bound is claimed). Also rounds sharing one interpolation variable | Paper 17: [PDF](https://monadic.github.io/complexity/pdfs/paper17-algebraic-alternation-trading-phase-map-and-frobenius-rounds.pdf), [summary](paper17-algebraic-alternation-trading-phase-map-and-frobenius-rounds.md), [TeX](paper17-algebraic-alternation-trading-phase-map-and-frobenius-rounds.tex) | 49 |
| Limits on sharing one interpolation variable across rounds (Sections 4 and 5) | Paper 18: links above | 47 |
| Borrowed-memory constructions written as typed programs; cached random-access machines | Paper 19: [PDF](https://monadic.github.io/complexity/pdfs/paper19-quantitative-catalytic-type-theory-board-algebras-and-cache-compression.pdf), [summary](paper19-quantitative-catalytic-type-theory-board-algebras-and-cache-compression.md), [TeX](paper19-quantitative-catalytic-type-theory-board-algebras-and-cache-compression.tex) | 45 |
| Space bounds for three restricted machine models, limits of the epoch method, and monotone grid circuits | Paper 20: [PDF](https://monadic.github.io/complexity/pdfs/paper20-unified-non-oblivious-space-compression-and-frobenius-closure.pdf), [summary](paper20-unified-non-oblivious-space-compression-and-frobenius-closure.md), [TeX](paper20-unified-non-oblivious-space-compression-and-frobenius-closure.tex) | 53 |
| Ten combined inequalities for multi-tape time (time bounds govern direct-contact machines, not general multitape machines) | Paper 21: [PDF](https://monadic.github.io/complexity/pdfs/paper21-five-axis-compound-invariant-algebra-and-nonabelian-multicut-redundancy.pdf), [summary](paper21-five-axis-compound-invariant-algebra-and-nonabelian-multicut-redundancy.md), [TeX](paper21-five-axis-compound-invariant-algebra-and-nonabelian-multicut-redundancy.tex) | 47 |

## What the Lean modules check

The Lean files check finite and arithmetic steps: identities, inequalities between exponents, counting lemmas and small protocols. They do not model Turing machines or measure space. The reductions to machine models are proved on paper. Each paper says which of its steps is checked; [`../verification/README.md`](../verification/README.md) lists every paper side by side.

For worked examples before the proofs, start with [`../PRIMER.md`](../PRIMER.md).
