# Space-efficient simulation and related lower bounds

**Author:** Alexis Richardson, ConfigHub Inc. With AI research assistance from Gemini Neon, ChatGPT Astra and Claude Fable.

**Status:** AI-assisted preprints; cross-checked by three AI systems; not peer reviewed.

This repository contains 21 preprints in computational complexity and the code that checks their finite steps. Homepage and PDFs: [monadic.github.io/complexity](https://monadic.github.io/complexity/).

## The question

How much memory does a deterministic computer need to replay T steps? Williams (2025) showed that O(√(T log T)) space suffices for multitape Turing machines by borrowing pre-filled memory and restoring every bit on exit. We ask how far below √T that technique reaches on restricted machines and circuits, and which time lower bounds follow.

## Four main results

| # | Result | Model and hypotheses | Closest prior work | Machine-checked part |
|---|---|---|---|---|
| 1 | Any circuit of T gates is evaluated in space O<sub>h</sub>(T<sup>2/5</sup> (log T)<sup>1/5</sup>). [Paper 14 PDF](https://monadic.github.io/complexity/pdfs/paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.pdf) ([summary](papers/paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.md)), [Paper 10 PDF](https://monadic.github.io/complexity/pdfs/paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.pdf) part A | Explicit fan-in-2 circuit; graph excludes a fixed minor K<sub>h</sub>; no embedding supplied | O<sub>h</sub>(√T) by pebbling with separators (Lipton and Tarjan 1979, 1980; Alon, Seymour and Thomas 1990). All circuits: O(√(T log T)) (Shalunov, CCC 2026) | Arithmetic of the nesting bounds |
| 2 | SAT is not solvable in time O(n<sup>c</sup>) for any c < 1.33359 in 1D (1.20528 in 2D, 1.14679 in 3D), via exact closed algebraic Bellman roots (deg. 10 in 1D, deg. 6 in d ≥ 2) rather than finite-depth LP search. [Paper 9 PDF](https://monadic.github.io/complexity/pdfs/paper9-exact-algebraic-sat-ph-separator-bounds.pdf) ([summary](papers/paper9-exact-algebraic-sat-ph-separator-bounds.md)) | Separate read-only input (random access or own tape); one unbounded d-dimensional work tape | n<sup>1.3009</sup> (1D), 1.1887 (2D), 1.1372 (3D) (Williams 2013, ACM ToCT 5(2), Art. 6, Thm. 7.5) | Trading-rule system; machine reduction is on paper |
| 3 | Time T on one work tape fits in space O(T<sup>2/5</sup> log<sup>3/5</sup> T); with q extra tapes making k combined reversals: O((k+1)<sup>3/5</sup> T<sup>2/5</sup> log<sup>3/5</sup> T + (k+1) log T). [Paper 15 PDF](https://monadic.github.io/complexity/pdfs/paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.pdf) ([summary](papers/paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.md)), [Paper 18 PDF](https://monadic.github.io/complexity/pdfs/paper18-bounded-reversal-multitape-and-frobenius-barriers.pdf) | One read/write work tape; fixed number of read-only input heads | O(T<sup>2/5</sup> (log T)<sup>e</sup>) with e unspecified ([OpenAI](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/OneTapeSpace.lean), Oct. 2026); exponent 2/5 is theirs, explicit log factor and extensions are ours | Shift-averaging lemma and exponent arithmetic |
| 4 | The product x<sub>1</sub>⋯x<sub>N</sub> is computed in O(N<sup>1.5457</sup>) multiplications. [Paper 6 PDF](https://monadic.github.io/complexity/pdfs/paper6-catalytic-algebraic-pebbling.pdf) ([summary](papers/paper6-catalytic-algebraic-pebbling.md)) | Strictly three registers (one starting at zero, two borrowed and restored); additions free | O(N<sup>2</sup>) with three registers (Ben-Or and Cleve 1988, 1992); O(N<sup>1+ε</sup>) with register count growing as ε shrinks (Cleve, STOC 1990) | The three routines of the program |

All main proofs are on paper. The last column states what the Lean 4 modules actually check; Python suites replay the constructions on small instances. See [`verification/README.md`](verification/README.md) for the paper-by-paper breakdown.

## Recent work by others

- **OpenAI** (8 Oct. 2026), *"Simulating One-Tape Time in Two-Fifths-Power Space"*, [`openai/math` (`OneTapeSpace.lean`)](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/OneTapeSpace.lean): source of the 2/5 exponent in Result 3.
- **Anthropic** (22 Dec. 2026), Crypto-Notes [Note 000162](https://github.com/anthropics/crypto-notes/tree/main/notes/000162-ram-time-in-less-space): random-access time t in O(t<sup>2/3</sup> log(tw)) words. Read the T<sup>2/3</sup> bounds of Papers 10 and 20 alongside it.
- **Anthropic** (22 Dec. 2026), Crypto-Notes [Note 000163](https://github.com/anthropics/crypto-notes/tree/main/notes/000163-sat-time-space-lower-bound): SAT needs time n<sup>1.9087</sup> with small workspace. Result 2 is a separate setting with unbounded workspace on one tape.
- **Pyne, Sheffield and Wang** (ITCS 2025, LIPIcs 325, Art. 79), *"Catalytic Communication"*: borrowed bits are useless in two rounds when the last speaker restores, and three rounds with one clean bit compute every function. Our [Paper 8](papers/paper8-nondet-alternating-catalytic-and-witness-work.md) (in Notes) proves a strict all-R pointer-chasing hierarchy and extends their two-round collapse to receiver restoration.

## What is not claimed

> **Scope note:** This repository makes **no claims** on `P` vs. `NP`, `L` vs. `P`, or `P` vs. `PSPACE`. Every separation governs an explicit bounded-resource model, and every sub-√T simulation runs in super-polynomial time.

Nothing here improves Williams's O(√(T log T)) bound for two or more unrestricted work tapes. Result 2 excludes combined single-tape machines holding the input on the work tape, where Hennie (1965, 1966) and Maass (1985) give Ω(n<sup>1+1/d</sup>). Statements that a method cannot beat an exponent are limits of that method, not lower bounds.

## How to check

```bash
python3 -B verify_all.py
```

Runs 42 fast Python suites plus a text, table, math and link audit in one to two minutes. Add `--lean` (19 zero-import Lean 4.37.1 modules), `--cpp` (9 C++17 drivers), `--full` (4 long suites), or `--all`.

## Where to start

1. Open any PDF in **Four main results** above (Result 1 or Result 2 first).
2. [`PRIMER.md`](PRIMER.md): worked examples before any theorem.
3. [`papers/README.md`](papers/README.md): all 21 documents in Papers, Notes and Technical reports.

## Open problems

1. Can multitape Turing machines with two or more unrestricted work tapes be simulated in o(√(T log T)) space? (Even O(√T) is open.)
2. Can planar circuits be evaluated in space O(T<sup>2/5 − ε</sup>)? Current tiling methods stop at T<sup>2/5</sup>.
3. Is T<sup>2/5</sup> optimal for one work tape? No simulation-space lower bound is known.

## License

MIT for code and Lean; CC-BY-4.0 for manuscripts and documentation. See [`LICENSE`](LICENSE).
