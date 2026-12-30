# Research Guide: Macro-Free Synthesis of `monadic/complexity` (Papers 1-19)

**Author:** Alexis Richardson, ConfigHub Inc. (`github.com/monadic/complexity`), with AI research assistance from Gemini Neon, ChatGPT Astra, and Claude Fable.

This guide gives a plain-text, macro-free overview of the 5 core ideas, all 19 standalone manuscripts, exact scope boundaries, and reproducible verification commands in `github.com/monadic/complexity`. For step-by-step toy examples and software analogies before diving into theorem statements, read [`PRIMER.md`](PRIMER.md) (or [`docs/primer.html`](docs/primer.html)). For the compact AI-agent index, see [`llms.txt`](llms.txt).

---

## 1. Five Core Ideas Driving the Suite

1. **Possible-Worlds Computing & Fractional Information (Papers 1-5, 12, 16):**
   An algorithm is modeled as partitioning the universe Omega of possible input books into consistent fibers. Distinguishing 100% logical certainty from 99% Bayesian accuracy uncovers hard-deadline cliffs, discontinuous Renyi phase transitions at alpha_c = 1, and additive Bayesian surprise conservation laws.

2. **Catalytic Memory & Sub-sqrt(T) Space Compression (Papers 6-8, 10, 14, 15, 18, 19):**
   Borrowing dirty memory filled with unknown data and restoring every bit on exit enables deterministic space strictly below sqrt(T). Combining Paterson's shifted spatial tiling with characteristic-2 catalytic epoching places non-oblivious single-work-tape Turing machines, all proper K_h-minor-free circuits, bounded-reversal and 1-free-return multi-tape machines, and working-set cached Bit-RAMs strictly below Williams's O(sqrt(T log T)) bound (reaching O(T^(2/5) log^(3/5) T), O(T^(3/8) log T), and O(T^(1/5) log^(3/5) T) on direct sums).

3. **Why Shannon Entropy Misses Work & Non-Abelian A_5 Holonomy (Papers 12, 13, 16, 19):**
   Two public summaries with identical Shannon entropy, identical mutual information with the verdict, and identical local marginal distributions can separate communication cost exponentially (2 bits vs. Omega(m) bits). The true invariant is 4-cycle holonomy and fiber curvature across counterfactual branches. Lifting headings from abelian Z_2 to the simple group A_5 collapses all outer-factorable gauge symmetries via |G_out(G)| = |Z_2(G)| * |Z(G)| -> 1, explodes interleaved word maps to all 60^60 functions (Maurer-Rhodes), and multiplies F_2-linear hiding cost by 16x.

4. **Unconditional SAT/PH Tradeoffs, Reread Surprises, & Arbitrary-Wrap Frobenius Barriers (Papers 9, 11, 17, 18):**
   Exact algebraic closure of alternation-trading proof calculi produces degree-6 and degree-10 SAT/PH time lower bounds, Golden Ratio phi = 1.618034 reread-surprise exclusions, complete S_4^+ algebraic closure iff k in {2, 3, 4}, and the exact p = 1 vs. p = 2 vs. p >= 3 Stack-Book phase transition. On single-variable Frobenius-power composed catalytic rounds over F_(2^k), three-row suffix-power packing proves an unconditional all-k subexponential arbitrary-wrap barrier 2^(O(sqrt(k) (log k)^2)) and polynomial O(k^6) barriers on every Mersenne-prime field, unconditionally ruling out T^(1/3) peak space.

5. **Quantitative Catalytic Linear-Nonlinear Type Theory QCLNL (Paper 19):**
   Unifies the entire program under Curry-Howard-Lambek: every upper bound is a typed linear morphism C (x) A -o C (x) B (`CatBoard`) with a kernel-checked restoration proof, auxiliary-tape regimes match Girard Bounded Linear Logic grades (!_0, !_1 flat ribbons vs. !_2 Benes wiring harness with treewidth >= m/4 - 1), linear connectives separate strictly in 10th-power space (T^2 < T^4 < T^5), and every lower bound is a quantitative logical relation proving `IsEmpty (Solver Y budget)`.

---

## 2. Paper-by-Paper Catalog (All 19 Refereed Manuscripts)

### Track 1: Possible Worlds, Bayesian Surprise, and Hard-Deadline Games

- **Paper 1:** *Certainty versus Approximation on Balanced Alternating Trees Under Hard Query Deadlines* ([PDF](docs/pdfs/paper1-certainty-vs-approximation-trees.pdf), [Summary](papers/paper1-certainty-vs-approximation-trees.md), 24 pp.)
  - **Headline:** Proves all-heights 2D Hamming-weight slice no-abandonment and minimum-rank DFS optimality under interleaved switching and geometric discounts, unrestricted max-partner priority at depths 3 and 4, four tight structural obstructions (exact 7-leaf reduced / 6-leaf unreduced interleaving thresholds), and strict separation between myopic 1-step Mutual Information (which follows DFS) and multi-step lookahead on 16-leaf Bayesian accuracy and posterior entropy.
  - **Verification:** `verification/python/verify_either_child_certainty.py`, `verification/python/verify_unrestricted_splitting.py`, C++17 `slice.cpp` & `sixtyfour.cpp`.

- **Paper 2:** *Discovery-Order Dissipation and Tight Hard-Deadline Certainty Cliffs in Adaptive Mixed-Test Queries* ([PDF](docs/pdfs/paper2-order-dissipation-and-hard-deadline-cliffs.pdf), [Summary](papers/paper2-order-dissipation-and-hard-deadline-cliffs.md), 11 pp.)
  - **Headline:** Quantifies discovery-order dissipation and tight expected-work versus hard-cap certainty cliffs in adaptive mixed-test query protocols, resolving exact dual-quotient avoidance counts and stopping-time obstructions.
  - **Verification:** `verification/python/verify_closeness_laws.py`; Pure Lean 4.37.1 `AvoidanceCount.lean` (2,689 LOC) & `AutomatonCounterexample.lean` (1,056 LOC).

- **Paper 3:** *A Discontinuous Renyi Entropy Phase Transition Across Rearranged Perspectives* ([PDF](docs/pdfs/paper3-renyi-entropy-phase-transition.pdf), [Summary](papers/paper3-renyi-entropy-phase-transition.md), 12 pp.)
  - **Headline:** Establishes an exact discontinuous phase transition in Renyi entropy H_alpha at critical order alpha_c = 1 across k rearranged perspectives of balanced sign functions, deriving the exact 3-class critical-window variational formula V_(k,c)(lambda) and exact m = 2 closed form.
  - **Verification:** `verification/python/verify_renyi_phase_transition.py`.

- **Paper 4:** *Structural versus Semantic Certainty Under Hard Deadlines and Bounded State* ([PDF](docs/pdfs/paper4-structural-vs-semantic-certainty-bounded-state.pdf), [Summary](papers/paper4-structural-vs-semantic-certainty-bounded-state.md), 17 pp.)
  - **Headline:** Separates structural short-circuiting black pebbling from order-free bounded-state semantic certainty on shared-node DAGs, giving an explicit 2-pebble 16/16 exact predictor on Cyclic-Butterfly-4, a Z/4Z[X] shifted-Hankel reduction, and Schur-complement linear-gate F_q-DAG calibration.
  - **Verification:** `verification/python/verify_bayesian_dag_pebbling.py`, `verification/python/verify_semantic_wave2.py`.

- **Paper 5:** *Explicit O(log N)-Space Multi-Layout Shannon Expanders* ([PDF](docs/pdfs/paper5-explicit-shannon-layouts.pdf), [Summary](papers/paper5-explicit-shannon-layouts.md), 23 pp.)
  - **Headline:** Replaces random permutations with explicit O(log N)-space PGL_2(F_q) LPS pair-graph couplings attaining (1 - o(1)) log_2 min(sqrt(m), N) Shannon entropy across all even N, refutes direct products, sharpens the odd-k constant to (15 - sqrt(113))/8, and proves exact m + 1 affine matroid, projective Omega_4 collinearity, and Rosenthal moment obstructions.
  - **Verification:** `verification/python/verify_explicit_shannon_layouts.py`, `verification/python/verify_boolean_dag_2layout.py`, C++17 `dag_2layout_probe.cpp`.

### Track 2: Catalytic Memory, Reversible Algebra, and Sub-sqrt(T) Space Compression

- **Paper 6:** *Catalytic Algebraic Pebbling and Exact Multiplication-Accumulation Lower Bounds* ([PDF](docs/pdfs/paper6-catalytic-algebraic-pebbling.pdf), [Summary](papers/paper6-catalytic-algebraic-pebbling.md), 28 pp.)
  - **Headline:** Determines exact multiplication-accumulation (MAC) costs in zero-oracle reversible catalytic register machines: exact scalar/multi-output clean-slack cliffs, exact 6-MAC binary optimum for (x_1 y_1, x_2 y_2), Three-Tier width-3 O(N^1.545701) compiler beating log_2(3), and all-characteristic 2M / 2M + 1 lower bounds for x_0^(2^M).
  - **Verification:** `verification/python/verify_catalytic_algebraic_pebbling.py`, C++17 `track2a_exact.cpp` & `wave3_search.cpp`; Pure Lean 4.37.1 `CatalyticTailCollapse.lean` & `ThreeTierWidth3.lean`.

- **Paper 7:** *Dirty Cross-Characteristic Converters and Mixed-Radix CRT Tree Evaluation* ([PDF](docs/pdfs/paper7-dirty-cross-char-and-mixed-radix-crt.pdf), [Summary](papers/paper7-dirty-cross-char-and-mixed-radix-crt.md), 23 pp.)
  - **Headline:** Proves L* = 2 unified AGL_1 dirty-to-dirty cross-characteristic converters, exact 2^b | |R| companion obstructions, and Wilson Homogenized Telescoping + Global Half-Width MSB Folding simulating structured TC^0 TreeEval in O((b + h) log log b) -> O(sqrt(T) log log T) pure dirty bits (zero residual clean scratch), alongside nilpotent and metabelian degree walls.
  - **Verification:** `verification/python/verify_tc0_mixed_radix.py`, `verification/python/verify_tiles_audit.py`, 4 C++17 drivers; Pure Lean 4.37.1 `DirtyCrossCharLift.lean` & `UnifiedConverterAndCompanion.lean`.

- **Paper 8:** *Nondeterministic and Alternating Catalytic Computation and Witness-Work Cliffs* ([PDF](docs/pdfs/paper8-nondet-alternating-catalytic-and-witness-work.pdf), [Summary](papers/paper8-nondet-alternating-catalytic-and-witness-work.md), 27 pp.)
  - **Headline:** Separates MA-CatBWPeb from AM-CatBWPeb, establishes a 3-way P/NP/coNP split at c = infinity, proves Hidden-Order Walk witness-cliff duality, all-k monotone alternating hierarchies, subgroup-max d_max(G) walls, exterior-power phase transitions, and a strict infinite all-R CatComm round hierarchy.
  - **Verification:** `verification/python/verify_nondet_catalytic_pebbles.py`; Pure Lean 4.37.1 `NondetCatalyticPebbles.lean`.

- **Paper 10 (Rev. 2):** *Oracle-Free Sub-Square-Root Space Evaluation of Bounded-Genus Circuits and Dimension-Free T^(2/3) Space Simulation of Multidimensional Turing Machines and RAMs* ([PDF](docs/pdfs/paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.pdf), [Summary](papers/paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.md), 38 pp.)
  - **Headline:** Evaluates every planar, fixed-Euler-genus, and (g, k)-apex fan-in-2 circuit (arbitrary fan-out, no embedding given) in deterministic space O_(g,k)(T^(2/5) log^(1/5) T), proves the single-head d-D ladder O_d(T^(2d/(3d+2)) log^(3d/(3d+2)) T), and simulates arbitrary non-oblivious d-D TMs and Bit-RAMs dimension-freely in O(T^(2/3) log^(1/3) T) space (Word-RAM: O(T^(2/3) log T)).
  - **Verification:** `verification/python/verify_planar_cvp_multihead_and_stack_book.py`, `verification/python/verify_paper10_11_rev2_apex_short_reread_and_golden_ratio.py`; Pure Lean 4.37.1 `GeometricCatalyticSimulation.lean`.

- **Paper 14:** *Minor-Closed Circuit Evaluation in Sub-sqrt(T) Space: Vortices, Universal T^(2/5) Nesting Conservation, T^(1/3) Bounded-Pass Bounds, T^(3/8) Seam Divide-and-Conquer, and o(D) Serret-Tower Nesting* ([PDF](docs/pdfs/paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.pdf), [Summary](papers/paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.md), 48 pp.)
  - **Headline:** Extends oracle-free O_h(T^(2/5) log^(1/5) T) space evaluation to every proper K_h-minor-free graph class via root-path vortex apex separators, proves a universal k-independent telescoping dual conservation barrier for nested r-divisions, achieves O(T^(3/8) log^(1/2) T) via four-bank single-lambda seam divide-and-conquer, and breaks o(D) across all alpha in (0, 1/2] using nested Serret trinomial towers Phi_(3^(c+1))(x) (down to T^(76/395) log T).
  - **Verification:** `verification/python/verify_paper14_minor_closed_cvp_seam_dc_and_serret_towers.py`; Pure Lean 4.37.1 `ConstructiveHolonomyAndSubTwoFifths.lean`.

- **Paper 15:** *Sub-Square-Root Deterministic Space for Non-Oblivious One-Tape Turing Machines, Serret-Tower Reversal Compression, and Hybrid-Memory Phase Diagrams* ([PDF](docs/pdfs/paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.pdf), [Summary](papers/paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.md), 44 pp.)
  - **Headline:** Simulates every deterministic non-oblivious offline h-input-head 1-work-tape Turing machine in deterministic space O(T^(2/5) log^(3/5) T) (Model A: O(T^(2/5) log^(1/5) T)) via Paterson shifted tiling, 4-bank char-2 catalytic epoching, packed Lagrange L_y(z), and 3-element S_3 extraction; proves d = 1 is the unique sub-sqrt(T) dimension; achieves non-oblivious reversal-layered O(T^(3/8) log T) and Serret-tower space; maps the complete hybrid-memory phase diagram; and derives all-polynomial-clock DSPACE(n) lower bounds.
  - **Verification:** `verification/python/verify_paper15_nonoblivious_one_tape_and_hybrids.py`; Pure Lean 4.37.1 `NonObliviousOneTapeAndBayesianLaws.lean`.

### Track 3: Non-Abelian A_5 Holonomy, Sheaves, and Counterfactual Gluing

- **Paper 12:** *Compositional Possible-Worlds Path Calculus, Williams-Board Trees, Forward Meetings, and Motion-Entropy Blocker Conservation* ([PDF](docs/pdfs/paper12-possible-worlds-path-calculus-williams-boards-and-motion-entropy.pdf), [Summary](papers/paper12-possible-worlds-path-calculus-williams-boards-and-motion-entropy.md), 52 pp.)
  - **Headline:** Constructs an associative Turing-machine path calculus (P_AC = P_AB o P_BC), characterizes DSPACE(s) and P geometrically via long-return complexity Lambda(pi) (showing 2 free returns per cell collapses the invariant), proves Bayesian cylinder concentration and PSD Gram/Watanabe TC laws, establishes doubled-graph forward-meeting thinning (k/2 <= p <= k), and proves unrestricted motion-entropy blocker conservation (H(Sigma) + O(E[K] + 1))(E[K] + 1) >= m/2.
  - **Verification:** `verification/python/verify_paper12_path_calculus_and_motion_entropy.py`; Pure Lean 4.37.1 `PossibleWorldsPathAndEntropy.lean` (6,332 LOC).

- **Paper 13:** *Constructive Holonomy, Non-Abelian A_5 Fiber Sheaves, Weakly-Terminal Gauge Orbits, and Physical Work Conservation* ([PDF](docs/pdfs/paper13-constructive-holonomy-nonabelian-sheaves-and-weakly-terminal-orbits.pdf), [Summary](papers/paper13-constructive-holonomy-nonabelian-sheaves-and-weakly-terminal-orbits.md), 49 pp.)
  - **Headline:** Proves 4-cycle holonomy gauge invariance and flatness-iff-1-bit-sections on bipartite graphs, constructs abelian-blind A_5 commutator fiber sheaves ([A_5, A_5] = A_5, exact 77-orbit Krylov spectral radius < 1/20, Peter-Weyl c = Omega(m)), formalizes Left Kan Extension rewrite-closure infima and weakly-terminal gauge orbits, proves the Grothendieck-Krivine Unified Sparse Density Law, constructs a 3-chart C_6 Cech H^1 != 0 obstruction, and proves zero-(log log T) literal 1-pass reread-surprise conservation.
  - **Verification:** `verification/python/verify_paper13_holonomy_nonabelian_sheaves_and_orbits.py`; Pure Lean 4.37.1 `ConstructiveHolonomyAndSubTwoFifths.lean`.

- **Paper 16:** *Nonlinear Certificates, Overlapping Skip-Tree Rounds, Basis-Leaving A_5 Forecasting, and Self-Modifying Non-Abelian Table Walks* ([PDF](docs/pdfs/paper16-nonlinear-certificates-skip-tree-rounds-and-nonabelian-forecasting.pdf), [Summary](papers/paper16-nonlinear-certificates-skip-tree-rounds-and-nonabelian-forecasting.md), 47 pp.)
  - **Headline:** Maps the exact derived-length extinction ladder C_2 < S_3, A_4 < S_4 < GL_2(F_3) < A_5, proves the 15-state exact rational signed-propagation automaton (gamma_15 = 0.720955576), 1-of-k bifurcation at k = 5 vs. k >= 6, 1-input topological AND-splitting into disjoint affine subcells, height-5 A_5 Peter-Weyl decay rho_5 = 0.513592, overlapping-sibling skip-tree DP (17/32 < 9/16) with a 5-line submartingale slashing the Holder exponent from 12.67M to 201.85, and self-modifying HubMutWalk_(A_5).
  - **Verification:** `verification/python/verify_paper16_nonlinear_certificates_skip_trees_and_forecasting.py`; Pure Lean 4.37.1 `NonObliviousOneTapeAndBayesianLaws.lean`.

### Track 4: Unconditional SAT/PH Tradeoffs, Reread Surprises, Frobenius Barriers, and QCLNL

- **Paper 9:** *Exact Algebraic Time Lower Bounds for Satisfiability and the Polynomial Hierarchy on Non-Oblivious Multidimensional Single-Tape Machines* ([PDF](docs/pdfs/paper9-exact-algebraic-sat-ph-separator-bounds.pdf), [Summary](papers/paper9-exact-algebraic-sat-ph-separator-bounds.md), 25 pp.)
  - **Headline:** Solves the two-variable (t, u) alternation-trading Bellman operator in exact closed algebraic form: degree-6 (d >= 2) and degree-10 (d = 1), refuting rational candidates 4/3, 47/39, and 39/34 inside the continuous zero-epsilon proof calculus, upgrading 1D single-tape Sigma_2 SAT (1.68405) and Sigma_3 SAT (1.84518), and proving barrier-tight convergence Sigma_k SAT -> 1 + 1/d.
  - **Verification:** `verification/python/verify_separator_and_ddim_sat_ph.py`; Pure Lean 4.37.1 `SeparatorAlternationLaws.lean`.

- **Paper 11 (Rev. 2):** *Reread Surprises, Stack-Book Phase Transitions, and Unlimited-Contact Bounded-Crossing-Depth Lower Bounds for Satisfiability* ([PDF](docs/pdfs/paper11-reread-surprises-stack-book-and-crossing-depth-sat.pdf), [Summary](papers/paper11-reread-surprises-stack-book-and-crossing-depth-sat.md), 44 pp.)
  - **Headline:** Establishes the reread-surprise <-> DTISP/DSPACE/SC spectrum (P-Reread subset SC), unconditional Golden Ratio phi = 1.618034 SAT and Metallic Mean (k + sqrt(k^2 + 4))/2 Sigma_k SAT bounds, unlimited-contact p-stack crossing-depth-D Materialized Source-Block Replay (<= 2^D -> RAM Golden Ratio), and the exact p = 1 vs. p = 2 vs. p >= 3 Stack-Book phase transition including a constructive 3-stack Gabber-Galil expander (tw = Omega(m / log m) in 32 n log_2 n + 33 n contacts).
  - **Verification:** `verification/python/verify_paper10_11_rev2_apex_short_reread_and_golden_ratio.py`; Pure Lean 4.37.1 `RereadSpaceSpectrum.lean`, `StackBookPhaseTransition.lean`, & `GoldenRatioReentryLaws.lean` (10,732 LOC combined).

- **Paper 17 (Rev. 2):** *An Algebraic Phase Map of Alternation-Trading Calculi and Frobenius-Power Composed Catalytic Rounds* ([PDF](docs/pdfs/paper17-algebraic-alternation-trading-phase-map-and-frobenius-rounds.pdf), [Summary](papers/paper17-algebraic-alternation-trading-phase-map-and-frobenius-rounds.md), 49 pp.)
  - **Headline:** Proves the universal cubic law P_k(c) = 0 of B_1^+ across all k >= 1, gamma in [0, 1) (recovering 2 cos(pi/7)), closes S_4^+ completely at k = 3 and k = 4 (proving the classical top-level law is exact across all (c, e, tau, theta) iff k in {2, 3, 4}), establishes uniform zero-tax refutation for all k >= 5 and the proved full-tax bracket 5 <= k_min(1) <= 13 (finite check k = 5..12 with 0/2,174 Case (c) violations; upgraded literal witnesses theta = 0.8977 at k = 12 and 1.0553 at k = 13), proves the exact universal envelope iff law and the exact chained depth-0/depth-1 ridge-family limit 2 - sqrt(2/3) uniquely at r = 2 (literal 9,999-rule k = 2500 replay certifying ratio 1.1364), and establishes the exact O(k^2) cyclic-value iff oracle Val_min(E) <= 2^k - 2, Lucas rule R_half (32.77% density), and non-wrapping Frobenius barrier R < 2.885 k + 1.
  - **Verification:** `verification/python/verify_paper17_alternation_phase_map_and_frobenius_rounds.py`, `verification/python/verify_paper17_rev2_s4plus_k4_and_inner_reentry.py` (31,084 standalone exact-rational checks); Pure Lean 4.37.1 `AlgebraicAlternationAndFrobeniusLaws.lean`.

- **Paper 18:** *Bounded-Reversal Multi-Tape Compression Below Square-Root Space and Arbitrary-Wrap Frobenius Barriers over F_(2^k)* ([PDF](docs/pdfs/paper18-bounded-reversal-multitape-and-frobenius-barriers.pdf), [Summary](papers/paper18-bounded-reversal-multitape-and-frobenius-barriers.md), 47 pp.)
  - **Headline:** Simulates 1 unrestricted non-oblivious work tape + q full-speed, full-space auxiliary tapes (or k-turn pushdowns) making <= k combined reversals in deterministic space O((k + 1)^(3/5) T^(2/5) log^(3/5) T + (k + 1) log T) (sub-sqrt(T) up to k = o(T^(1/6)/log T)), forces Omega(n^(5/3)/(T^(2/3) log T)) reversals simultaneously on both tapes of fast 2-tape DSPACE(n) solvers, proves the first unconditional all-k subexponential arbitrary-wrap Frobenius barrier 2^(O(sqrt(k) (log k)^2)) on two-mode AX schedules via three-row suffix-power packing and six elementary lemmas, collapses unconditionally to polynomial 186 k^6 + 6 k^3 (Toeplitz: 186 k^4 + 6 k) on every Mersenne-prime and small-cofactor field (unconditionally ruling out T^(1/3) at Omega(T^(33/95))), closes bounded-shift Toeplitz rules at O(k) (T^(2/5)), and reduces all composite 2^k - 1 to one ternary-annihilator conjecture (0/47,252 exceptions).
  - **Verification:** `verification/python/verify_paper18_non_oblivious_multitape_reversals.py` (175 checks, 8.24M live zero-copy SealedBank calls incl. TM_REVISIT_REPLAY & NC6), `verification/python/verify_paper18_frobenius_wrap_around.py`, `verification/python/verify_paper18_unconditional_polynomial_frobenius_barrier.py` (89,415 combined checks); Pure Lean 4.37.1 `BoundedReversalAndFrobeniusSubexpLaws.lean` (3,069 LOC, 136 thms).

- **Paper 19:** *Quantitative Catalytic Linear-Nonlinear Type Theory, Path-Calculus Board Algebras, Deterministic-Cache Bit-RAM Compression, and Non-Abelian A_5 Holonomy* ([PDF](docs/pdfs/paper19-quantitative-catalytic-type-theory-board-algebras-and-cache-compression.pdf), [Summary](papers/paper19-quantitative-catalytic-type-theory-board-algebras-and-cache-compression.md), 45 pp.)
  - **Headline:** Unifies the program in QCLNL (`CatBoard` linear catalytic morphisms, Girard grades !_0, !_1, !_2, Quantitative Logical Relations proving `IsEmpty (Solver Y budget)`): lifts multi-tape compression to the path-calculus !_1 free-return polygon 4 rho + 6 phi < 1 (and parameter-free 16 lambda < 1), proves the sharp !_2 Benes treewidth cliff (H = 0, 3 visits per cell, tw >= m/4 - 1 -> Omega(sqrt(T / log T))), builds a 7-bank doubly-catalytic Cook-Mertz x Williams-board binary tree eliminating depth d on interface I and achieving m^(2/5) direct-sum savings (O(T^(1/5) log^(3/5) T)), introduces 3-bank Design C and 4-/6-bank hybrid working-set cache compression beating sqrt(T) even at W = M = T alongside exact char-2 L2-annihilation Belady barriers, and proves universal non-abelian outer-factorable stabilizer laws |G_out(G)| = |Z_2(G)| * |Z(G)|, C_G([G, G]) = {e} full collapse, 58-step Maurer-Rhodes 60^60 word-map explosion on A_5, and the 16x matrix-bilinear multiplier.
  - **Verification:** `verification/python/verify_paper19_path_calculus_boards_and_a5_holonomy.py` (16,962 checks, 69.65M live zero-copy calls), `verification/python/verify_paper19_non_oblivious_cache_compression.py` (5,702 checks, 23.24M live zero-copy calls); Pure Lean 4.37.1 `CatalyticLinearTypeWitnesses.lean` (2,264 LOC, 118 thms).

---

## 3. Clear Scope Boundaries & Open Frontiers

- **No claims on P vs. NP, L vs. P, or P vs. PSPACE:** All unconditional separations govern bounded-resource models (single-work-tape, bounded-reversal / bounded-free-return multi-tape, working-set cached Bit-RAM, separator/reread-surprise models, and proof-calculus ceilings) against DSPACE(n) or fixed-time SAT/PH classes.
- **Super-polynomial catalytic simulation time:** All sub-sqrt(T) deterministic catalytic simulations (Papers 10, 14, 15, 18, 19) run in super-polynomial deterministic time and therefore do not feed simultaneous DTISP alternation-trading speedups.
- **The remaining !_2 + AND wall:** Breaking below Williams's O(sqrt(T log T)) deterministic space for unrestricted two-work-tape Turing machines sits squarely at the intersection of grade !_2 (3-visit Benes wiring harnesses) and nonlinear AND / non-abelian A_5 coupling.
- **Two-mode AX vs. three-mode AXI and composite 2^k - 1:** Paper 18's unconditional arbitrary-wrap barriers hold in the two-mode (AX) fixed-rule schedule class (with universal composite poly(k) reduction to Conjecture 5.11); linear O(k) closure for unrestricted non-Toeplitz wrapping rules and instance-adaptive shift tables remain open.

---

## 4. Exact Verification Commands

```bash
python3 -B verify_all.py          # 37 fast Python suites (Papers 1-18) + 19-paper hygiene audit
python3 -B verify_all.py --lean   # + compile & audit all 18 Pure Lean 4.37.1 modules (44,897 LOC)
python3 -B verify_all.py --cpp    # + compile all 9 C++17 companion drivers
python3 -B verify_all.py --full   # + both heavy Paper 19 live zero-copy suites (92.9M calls, ~9 min)
python3 -B verify_all.py --all    # Complete verification (39 Python + 18 Lean 4 + 9 C++17)
```
