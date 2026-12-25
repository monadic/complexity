# C++17 Large-Scale Verification Drivers (Paper 1)

These C++17 drivers and archived 64-leaf output tables reproduce the large-scale 32-leaf exact 2D-slice and 64-leaf fixed-prior Bellman verification reported in Paper 1 (*Certainty versus Approximation on Balanced Alternating Trees Under Hard Query Deadlines*, Section 5).

## Files

- `slice.cpp` — Exact 2D-slice DP driver for 32-leaf binary alternating trees (all priors) and 64-leaf convolution checks.
- `sixtyfour.cpp` — Exact 64-leaf fixed-prior Bellman enumeration driver (`p = 1/2` and golden fixed point `p* = (3 - sqrt(5))/2`).
- `fair64.txt` — Archived exact 64-leaf Bellman output table at `p = 1/2` (0 mismatch across all budgets).
- `golden64.txt` — Archived 64-leaf Bellman output table at `p* = phi^-2` (additive joint excess `< 8e-18`).

## Requirements & Build

Requires a C++17 compiler with POSIX threads (`-pthread`), 128-bit integer support (`__int128`), and several GiB of RAM to regenerate `fair64.txt` and `golden64.txt`:

```bash
c++ -O3 -std=c++17 -pthread slice.cpp -o slice
c++ -O3 -std=c++17 -pthread sixtyfour.cpp -o sixtyfour
```

*(Authored during independent cross-auditing of Paper 1 and mirrored here for full reproducibility.)*
