# Space-efficient simulation and related lower bounds

**Author:** Alexis Richardson, ConfigHub Inc. With AI research assistance from Gemini Neon, ChatGPT Astra and Claude Fable.

**Status:** AI-assisted preprints; cross-checked by three AI systems; not peer reviewed.

This repository holds 21 preprints in computational complexity and the code that checks their finite steps. PDFs: [monadic.github.io/complexity](https://monadic.github.io/complexity/).

## The question

How much memory does a deterministic computer need to replay T steps? Williams (2025) showed that O(√(T log T)) space suffices for multitape Turing machines by borrowing pre-filled memory and restoring every bit on exit. We ask how far below √T that idea reaches on restricted machines and circuits, and which time lower bounds follow.

## Five main results

| # | Result | Model and hypotheses | Closest prior work | Machine-checked part |
|---|---|---|---|---|
| 1 | Circuit of T gates evaluated in space O_h(T^{2/5} (log T)^{1/5}). [Paper 14](papers/paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.md), [Paper 10](papers/paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.md) part A | Explicit fan-in-2 circuit; graph excludes a fixed minor K_h; no embedding supplied | O_h(√T) by pebbling with separators (Lipton and Tarjan 1979, 1980; Alon, Seymour and Thomas 1990). All circuits: O(√(T log T)) (Shalunov 2026) | Arithmetic of the nesting bounds |
| 2 | SAT needs time n^c for every c < 1.33359 (1.20528 in 2D, 1.14679 in 3D), solving the separator-alternation Bellman operator in exact closed algebraic form (deg. 10 in 1D, deg. 6 in d >= 2) rather than finite-depth LP search. [Paper 9](papers/paper9-exact-algebraic-sat-ph-separator-bounds.md) | Separate read-only input (random access or own tape); one work tape of unbounded size | n^{1.3009} in 1D, 1.1887 in 2D, 1.1372 in 3D (Williams 2013, Art. 6, Thm. 7.5) | Trading-rule system; step to machines is on paper |
| 3 | Time T on one work tape in space O(T^{2/5} log^{3/5} T); with q extra tapes making k reversals: O((k+1)^{3/5} T^{2/5} log^{3/5} T + (k+1) log T). [Paper 15](papers/paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.md), [Paper 18](papers/paper18-bounded-reversal-multitape-and-frobenius-barriers.md) | One read/write work tape; fixed number of read-only input heads | O(T^{2/5} (log T)^e), e unspecified (OpenAI, Oct. 2026); exponent 2/5 is theirs, explicit log factor and extensions are ours | Shift-averaging lemma and exponent arithmetic |
| 4 | Product x₁⋯x_N in O(N^{1.5457}) multiplications. [Paper 6](papers/paper6-catalytic-algebraic-pebbling.md) | Strictly three registers (one starting at zero, two borrowed and restored); additions free | O(N²) with three registers (Ben-Or and Cleve 1988, 1992); O(N^{1+ε}) with width growing as ε shrinks (Cleve 1990) | The three routines of the program |
| 5 | In two rounds, borrowed bits help almost nothing even when the last receiver restores them: ordinary protocol of 2s + ⌈log₂ n⌉ + 3 bits. [Paper 8](papers/paper8-nondet-alternating-catalytic-and-witness-work.md) | Catalytic communication: tape with s clean bits and unbounded borrowed bits, restored on every input | Pyne, Sheffield and Wang (ITCS 2025, Props. 3–4): useless in 2 rounds when last speaker restores; 3 rounds and 1 clean bit compute every function | Not this theorem |

All main proofs are on paper; the last column names the Lean 4 step, and Python replays small instances. See [`verification/README.md`](verification/README.md).

## Recent work by others

- OpenAI, "Simulating One-Tape Time in Two-Fifths-Power Space", `github.com/openai/math`, `lean/ComparatorChallenges/OneTapeSpace.lean`, 8 October 2026: source of the 2/5 exponent in row 3.
- Anthropic, Crypto-Notes Note 000162, `github.com/anthropics/crypto-notes`, `notes/000162-ram-time-in-less-space`, 22 December 2026: random-access time t in O(t^{2/3} log(tw)) words. Read the T^{2/3} bounds of Papers 10 and 20 next to it.
- Anthropic, Crypto-Notes Note 000163, `notes/000163-sat-time-space-lower-bound`, 22 December 2026: SAT needs time n^{1.9087} with small memory. Row 2 has unbounded memory on one tape.

## What is not claimed

> **Scope note:** This work makes **no claims** on `P` vs. `NP`, `L` vs. `P`, or `P` vs. `PSPACE`. Every separation governs an explicit bounded-resource model, and every sub-√T simulation runs in super-polynomial time.

Nothing here improves Williams's bound for machines with two or more unrestricted work tapes. Row 2 does not cover machines whose single tape also holds the input, where Hennie (1965, 1966) and Maass (1985) already give bounds of order n^{1+1/d}. Saying a method cannot do better than some bound states a limit of the method, not a lower bound.

## How to check

```bash
python3 -B verify_all.py
```

Runs 42 Python suites and a text/link audit in one to two minutes. Add `--lean` (19 Lean 4.37.1 modules, zero imports), `--cpp` (9 C++17 drivers), `--full` (4 long suites), or `--all`.

## Where to start

1. [`PRIMER.md`](PRIMER.md): worked examples before any theorem.
2. Row 1, then row 2.
3. [`papers/README.md`](papers/README.md): all 21 documents sorted into papers, notes and technical reports.

## Open problems

1. Can two unrestricted work tapes be simulated below √(T log T) space?
2. Can planar circuits be evaluated in space T^{2/5 − ε}? Current tiling stops at T^{2/5}.
3. Is T^{2/5} optimal for one work tape? No simulation-space lower bound is known.

## License

MIT for code and Lean; CC-BY-4.0 for manuscripts and documentation. See [`LICENSE`](LICENSE).
