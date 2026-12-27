# C++17 Large-Scale Verification Drivers (Papers 1, 5, 6, & 7)

Self-contained C++17 companion drivers reproducing the large-scale Bellman DP, spectral Lanczos, exhaustive binary-MAC search, and zero-recursion pure dirty bit-tape `TreeEval` experiments reported across Papers 1, 5, 6, and 7.

## Paper 1 · Alternating-Tree Bellman Drivers
- `slice.cpp` — Exact 2D-slice DP driver for 32-leaf binary alternating trees (all priors) and 64-leaf convolution checks.
- `sixtyfour.cpp` — Exact 64-leaf fixed-prior Bellman enumeration driver (`p = 1/2` and golden fixed point `p* = (3 - sqrt(5))/2`).
- `fair64.txt` / `golden64.txt` — Archived exact 64-leaf Bellman output tables.

```bash
c++ -O3 -std=c++17 -pthread slice.cpp -o slice
c++ -O3 -std=c++17 -pthread sixtyfour.cpp -o sixtyfour
```

## Paper 5 · Explicit Shannon Layouts Driver
- `dag_2layout_probe.cpp` — Full-reorthogonalized Lanczos + QL spectral verification for explicit symmetric $A_N$ / $\Omega_4$ layouts and finite-$N$ entropy controls.

```bash
c++ -O3 -std=c++17 -Wall -Wextra -Werror dag_2layout_probe.cpp -o dag_2layout_probe
```

## Paper 6 · Catalytic Algebraic Pebbling Drivers
- `track2a_exact.cpp` — Exhaustive binary 5-MAC search over all `121` unretained clean product representatives certifying the exact 6-MAC optimum for $(x_1 y_1, x_2 y_2)$ over $\mathbb{F}_2$.
- `wave3_search.cpp` — Small-width catalytic polynomial compilation & multi-output search controls.

```bash
c++ -O3 -std=c++17 -Wall -Wextra -Werror track2a_exact.cpp -o track2a_exact
c++ -O3 -std=c++17 -Wall -Wextra -Werror wave3_search.cpp -o wave3_search
```

## Paper 7 · Zero-Recursion Pure Dirty Bit-Tape `TreeEval` Drivers
- `nested_l4_and_dirty_lift.cpp` — Graded nested $L=4$ / Dickson `TreeEval` and universal $L^*=2$ dirty-to-dirty cross-characteristic converters.
- `mixed_radix_crt_treeeval.cpp` — Global $b$-coordinate mixed-radix MSB-folded CRT `TreeEval` (`0` residual scratch, exact bit-packed stack).
- `tc0_threshold_mixed_radix.cpp` — Wilson Homogenized Telescoping + Global Half-Width MSB Folding evaluator for linear-width $\mathrm{TC}^0$ `TreeEval` in $O((b+h)\log\log b)$ pure dirty bits.
- `tiles_height2_cubic_audit.cpp` — Explicit `BitStack` height-2 signed-cubic incomplete-block (`b=5, w=2`) stress harness for blocked fixed-degree-$d$ polynomial thresholds.

```bash
c++ -O3 -std=c++17 -Wall -Wextra -Werror nested_l4_and_dirty_lift.cpp -o nested_l4_and_dirty_lift
c++ -O3 -std=c++17 -Wall -Wextra -Werror mixed_radix_crt_treeeval.cpp -o mixed_radix_crt_treeeval
c++ -O3 -std=c++17 -Wall -Wextra -Werror tc0_threshold_mixed_radix.cpp -o tc0_threshold_mixed_radix
c++ -O3 -std=c++17 -Wall -Wextra -Werror tiles_height2_cubic_audit.cpp -o tiles_height2_cubic_audit
```
