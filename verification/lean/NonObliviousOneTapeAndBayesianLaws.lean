/-
  NonObliviousOneTapeAndBayesianLaws.lean
  =======================================
  Pure Lean 4.37.1 (zero Mathlib, zero `import`s, zero `sorry`, zero `admit`,
  zero `axiom`, zero `unsafe`, zero `partial`, zero `opaque`, zero `native_decide`,
  standard Lean axioms only!) formal mechanization of the core discrete,
  algebraic, combinatorial, and potential-function results of
  Paper 15 (Section 2) and Paper 16 (Sections 4–6):

  HONEST SCOPE STATEMENT:
    This module mechanizes the exact parametric discrete, algebraic, inductive,
    and potential-function theorems underlying Paper 15 (Lemmas 2.1–2.2,
    Theorem 2.3, Proposition 2.4) and Paper 16 (Theorem 4.1, Theorem 5.1,
    Theorem 6.3). It does NOT claim to mechanize asymptotic
    Turing-machine `DSPACE` hierarchy theorems or analytic probability spaces.

  SIX PARAMETRIC FLAGSHIP THEOREMS:
    1. `paterson_shifted_tiling_pigeonhole` (Paper 15 Lemma 2.1 & Prop. 2.4):
       For ANY tile width `a ≥ 1`, ANY step count `T`, and ANY 1D head
       trajectory `pos : Nat → Int` with `|pos (t + 1) - pos t| ≤ 1`, there
       exists a shift `r < a` with `a * wallCrossings a r pos T ≤ T`, along
       with initial-tile placement (`tileOf a 0 0 = 0`, `tileOf a r 0 = -1`
       for `1 ≤ r < a`), crossing-budget closure, and `d`-dimensional
       independent-shift face-crossing bound `a * totalCrossings ≤ d * T`.
    2. `ddim_single_tape_exponent_and_multitape_dual` (Paper 15 Thm. 2.3 & Prop. 2.4):
       Exact `d`-dimensional single-work-tape balance `S^{3d + 2} ≥ T^{2d}`
       (both hypercube side-length and tile-volume forms, plus packed/unpacked/
       Model-A log-exponent certificates and unique `d = 1` sub-`sqrt(T)`
       classification), and BOTH `k ≥ 2` tape-coupling LP duals (`S^2 ≥ T * L`
       and `S^3 ≥ T^2 * L`).
    3. `char2_packed_indicator_and_S3_linear_extraction` (Paper 15 Lemma 2.2):
       Over ANY characteristic-2 commutative ring `F`, exact Lagrange indicator
       characterization `L_y(z) = 1 + (z + y)^{q-1}` and `Fin m` interpolation,
       plus 3-element `S_3 = {1, a, a + 1}` linear extraction recovering BOTH
       `c_0 = f(1) + f(a) + f(a + 1)` and `c_1 = f(a) + f(a + 1)` (with
       pairwise distinctness and invertibility in `F^×` when `a ≠ 0, 1`).
    4. `overlapped_tree_schedule_batch_bound` (Paper 16 Theorem 6.3(1)):
       For EVERY finite binary tree `T` and EVERY batch-time assignment `b`,
       `Q(T) + |B(T)| ≥ 2 * leaves(T)` (specializing to `2 * 2^d` on complete
       depth-`d` binary trees).
    5. `and_splitting_affine_fiber_partition` (Paper 16 Theorem 4.1(1)):
       For ANY `n, g, r : Nat`, ANY `g`-AND Boolean circuit `C` over `Bool^n`
       with free affine wiring and `r` affine outputs, and ANY output `y`,
       1-input topological AND-splitting partitions `{x : C(x) = y}` into
       pairwise disjoint affine subcells each defined by `≤ g + r` affine
       linear equations (and preserves weighted average / TV bounds).
    6. `skip_tree_submartingale_and_dp_lower_bound` (Paper 16 Theorem 5.1):
       Exact arbitrary-`(k, m, n, A, B)` algebraic Hölder/submartingale laws
       including `(k - 1)(A + B)^m(A + kB)^m + A^m(A + B)^m ≥ k A^m(A + kB)^m`,
       and exact rational DP submartingale invariance `(skipDP r e)^n ≥ 1 /
       (sumPow k e)^m` yielding `(skipDP r 0^R)^n ≥ 1 / R^m` for EVERY arity
       `k ≥ 2`, EVERY rational exponent `γ = m / n`, EVERY band depth `r`,
       and EVERY round cap `R ≥ 1`.
-/

namespace NonObliviousOneTapeAndBayesianLaws

-- ============================================================================
-- Section 1: Paterson Shifted-Tiling Pigeonhole Bound (Paper 15 Lem. 2.1 & Prop. 2.4)
-- ============================================================================

section PatersonTiling

/-- Finite sum `∑_{i = 0}^{n - 1} f i`. -/
def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumRange_const (n c : Nat) : sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Nat.succ_mul]

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    rw [sumRange_const, Nat.mul_zero]
  | succ k ih =>
    simp only [sumRange, ih]
    rw [← sumRange_add]

theorem sumRange_indicator_le_one (a r0 : Nat) :
    sumRange a (fun r => if r = r0 then 1 else 0) ≤ 1 := by
  have h : ∀ n, sumRange n (fun r => if r = r0 then 1 else 0) = if r0 < n then 1 else 0 := by
    intro n
    induction n with
    | zero => simp [sumRange]
    | succ k ih =>
      simp only [sumRange, ih]
      by_cases h1 : k = r0
      · subst h1
        have hlt : ¬ (k < k) := Nat.lt_irrefl k
        have hlt2 : k < k + 1 := Nat.lt_succ_self k
        simp [hlt, hlt2]
      · have hiff : r0 < k + 1 ↔ r0 < k := by omega
        by_cases h2 : r0 < k
        · have h3 : r0 < k + 1 := hiff.mpr h2
          simp [h1, h2, h3]
        · have h3 : ¬ (r0 < k + 1) := fun hc => h2 (hiff.mp hc)
          simp [h1, h2, h3]
  rw [h a]
  split <;> omega

/-- Discrete averaging / pigeonhole principle: some `r < a` is at most the average. -/
theorem exists_le_average (a : Nat) (ha : 1 ≤ a) (f : Nat → Nat) :
    ∃ r, r < a ∧ a * f r ≤ sumRange a f := by
  have hmin : ∀ n, 1 ≤ n → ∃ r, r < n ∧ ∀ j, j < n → f r ≤ f j := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        refine ⟨0, Nat.lt_succ_self 0, fun j hj => ?_⟩
        have : j = 0 := by omega
        subst this; exact Nat.le_refl _
      | succ k' =>
        obtain ⟨r, hr, hle⟩ := ih (by omega)
        by_cases hcmp : f r ≤ f (k' + 1)
        · refine ⟨r, Nat.lt_succ_of_lt hr, fun j hj => ?_⟩
          by_cases hjeq : j = k' + 1
          · subst hjeq; exact hcmp
          · exact hle j (by omega)
        · refine ⟨k' + 1, Nat.lt_succ_self (k' + 1), fun j hj => ?_⟩
          by_cases hjeq : j = k' + 1
          · subst hjeq; exact Nat.le_refl _
          · exact Nat.le_trans (by omega) (hle j (by omega))
  obtain ⟨r, hr, hle⟩ := hmin a ha
  refine ⟨r, hr, ?_⟩
  calc
    a * f r = sumRange a (fun _ => f r) := (sumRange_const a (f r)).symm
    _ ≤ sumRange a f := sumRange_le (fun j hj => hle j hj)

/-- Shifted tile index `⌊(x - r) / a⌋` using Euclidean division (`Tile(J) = [Ja + r, (J+1)a + r)`). -/
def tileOf (a r : Nat) (x : Int) : Int :=
  Int.ediv (x - (r : Int)) (a : Int)

/-- Indicator of whether moving from `x` to `x'` crosses a wall under shift `r`. -/
def stepCrosses (a r : Nat) (x x' : Int) : Nat :=
  if tileOf a r x' = tileOf a r x then 0 else 1

/-- Total number of wall crossings along trajectory `pos` over steps `t = 0 .. T - 1`. -/
def wallCrossings (a r : Nat) (pos : Nat → Int) (T : Nat) : Nat :=
  sumRange T (fun t => stepCrosses a r (pos t) (pos (t + 1)))

/-- Key modular characterization: stepping `y → y + 1` changes `⌊y / a⌋` iff `(y + 1) mod a = 0`. -/
theorem ediv_succ_ne_iff_emod_zero (a : Nat) (ha : 1 ≤ a) (y : Int) :
    (y + 1) / (a : Int) ≠ y / (a : Int) ↔ (y + 1) % (a : Int) = 0 := by
  have ha0 : (a : Int) ≠ 0 := by omega
  have hapos : (0 : Int) < (a : Int) := by omega
  have h1 := Int.mul_ediv_add_emod y (a : Int)
  have h2 := Int.mul_ediv_add_emod (y + 1) (a : Int)
  have hr1_lo := Int.emod_nonneg y ha0
  have hr1_hi := Int.emod_lt_of_pos y hapos
  have hr2_lo := Int.emod_nonneg (y + 1) ha0
  have hr2_hi := Int.emod_lt_of_pos (y + 1) hapos
  let q1 := y / (a : Int)
  let r1 := y % (a : Int)
  let q2 := (y + 1) / (a : Int)
  let r2 := (y + 1) % (a : Int)
  change q2 ≠ q1 ↔ r2 = 0
  have h1' : (a : Int) * q1 + r1 = y := h1
  have h2' : (a : Int) * q2 + r2 = y + 1 := h2
  constructor
  · intro hne
    have hdiff : (a : Int) * (q2 - q1) = r1 + 1 - r2 := by
      have : (a : Int) * q2 - (a : Int) * q1 = r1 + 1 - r2 := by omega
      rw [← Int.mul_sub] at this
      exact this
    by_cases hq : q2 - q1 ≤ 0
    · by_cases hq0 : q2 - q1 = 0
      · exact absurd (by omega) hne
      · have hle : q2 - q1 ≤ -1 := by omega
        have hmul : (a : Int) * (q2 - q1) ≤ (a : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hle (by omega)
        omega
    · have hge : 1 ≤ q2 - q1 := by omega
      have hmul : (a : Int) * 1 ≤ (a : Int) * (q2 - q1) := Int.mul_le_mul_of_nonneg_left hge (by omega)
      omega
  · intro hr20 hqeq
    rw [hqeq] at h2'
    omega

/-- Stepping `x → x + 1` crosses a wall under shift `r < a` iff `(x + 1) mod a = r`. -/
theorem tileOf_succ_ne_iff (a r : Nat) (ha : 1 ≤ a) (hr : r < a) (x : Int) :
    tileOf a r (x + 1) ≠ tileOf a r x ↔ (x + 1) % (a : Int) = (r : Int) := by
  unfold tileOf
  change (x + 1 - (r : Int)) / (a : Int) ≠ (x - (r : Int)) / (a : Int) ↔ (x + 1) % (a : Int) = (r : Int)
  have hsub : x + 1 - (r : Int) = (x - (r : Int)) + 1 := by omega
  rw [hsub, ediv_succ_ne_iff_emod_zero a ha (x - (r : Int))]
  have ha0 : (a : Int) ≠ 0 := by omega
  have hapos : (0 : Int) < (a : Int) := by omega
  have h1 := Int.mul_ediv_add_emod (x + 1) (a : Int)
  have h2 := Int.mul_ediv_add_emod (x + 1 - (r : Int)) (a : Int)
  have hr1_lo := Int.emod_nonneg (x + 1) ha0
  have hr1_hi := Int.emod_lt_of_pos (x + 1) hapos
  have hsub2 : (x - (r : Int)) + 1 = x + 1 - (r : Int) := by omega
  rw [hsub2]
  let q1 := (x + 1) / (a : Int)
  let m1 := (x + 1) % (a : Int)
  let q2 := (x + 1 - (r : Int)) / (a : Int)
  let m2 := (x + 1 - (r : Int)) % (a : Int)
  change m2 = 0 ↔ m1 = (r : Int)
  have h1' : (a : Int) * q1 + m1 = x + 1 := h1
  have h2' : (a : Int) * q2 + m2 = x + 1 - (r : Int) := h2
  constructor
  · intro hm20
    have hdiff : (a : Int) * (q1 - q2) = (r : Int) - m1 := by
      have : (a : Int) * q1 - (a : Int) * q2 = (r : Int) - m1 := by omega
      rw [← Int.mul_sub] at this; exact this
    by_cases hq : q1 - q2 ≤ -1
    · have := Int.mul_le_mul_of_nonneg_left hq (by omega : (0 : Int) ≤ (a : Int))
      omega
    · by_cases hq2 : 1 ≤ q1 - q2
      · have := Int.mul_le_mul_of_nonneg_left hq2 (by omega : (0 : Int) ≤ (a : Int))
        omega
      · have : q1 - q2 = 0 := by omega
        rw [this, Int.mul_zero] at hdiff; omega
  · intro hm1r
    have hmul : (a : Int) * q1 = x + 1 - (r : Int) := by omega
    have hmod_eq : ((a : Int) * q1) % (a : Int) = 0 := Int.mul_emod_right (a : Int) q1
    rw [hmul] at hmod_eq
    exact hmod_eq

/-- Any unit move `|x' - x| ≤ 1` crosses a tile wall for at most ONE shift `r < a`. -/
theorem sumRange_stepCrosses_le_one (a : Nat) (ha : 1 ≤ a) (x x' : Int)
    (hstep : -1 ≤ x' - x ∧ x' - x ≤ 1) :
    sumRange a (fun r => stepCrosses a r x x') ≤ 1 := by
  have hcases : x' = x ∨ x' = x + 1 ∨ x = x' + 1 := by omega
  rcases hcases with heq0 | heq1 | hback
  · rw [heq0]
    have h0 : sumRange a (fun r => stepCrosses a r x x) = 0 := by
      rw [sumRange_congr (g := fun _ => 0) (fun r _ => by simp [stepCrosses]), sumRange_const]
      omega
    omega
  · rw [heq1]
    have ha0 : (a : Int) ≠ 0 := by omega
    have hr0_lo := Int.emod_nonneg (x + 1) ha0
    let r0 : Nat := ((x + 1) % (a : Int)).toNat
    have hr0_eq : (r0 : Int) = (x + 1) % (a : Int) := Int.toNat_of_nonneg hr0_lo
    have hcongr : sumRange a (fun r => stepCrosses a r x (x + 1)) =
        sumRange a (fun r => if r = r0 then 1 else 0) := by
      apply sumRange_congr
      intro r hr
      unfold stepCrosses
      by_cases htile : tileOf a r (x + 1) = tileOf a r x
      · have hne : (r : Int) ≠ (x + 1) % (a : Int) := by
          intro heq
          exact ((tileOf_succ_ne_iff a r ha hr x).mpr heq.symm) htile
        have hrne : r ≠ r0 := fun heq => hne (by rw [heq, hr0_eq])
        simp [htile, hrne]
      · have heq : (x + 1) % (a : Int) = (r : Int) :=
          (tileOf_succ_ne_iff a r ha hr x).mp htile
        have hreq : r = r0 := by omega
        simp [htile]; simp [hreq]
    rw [hcongr]
    exact sumRange_indicator_le_one a r0
  · rw [hback]
    have ha0 : (a : Int) ≠ 0 := by omega
    have hr0_lo := Int.emod_nonneg (x' + 1) ha0
    let r0 : Nat := ((x' + 1) % (a : Int)).toNat
    have hr0_eq : (r0 : Int) = (x' + 1) % (a : Int) := Int.toNat_of_nonneg hr0_lo
    have hcongr : sumRange a (fun r => stepCrosses a r (x' + 1) x') =
        sumRange a (fun r => if r = r0 then 1 else 0) := by
      apply sumRange_congr
      intro r hr
      unfold stepCrosses
      by_cases htile : tileOf a r x' = tileOf a r (x' + 1)
      · have hne : (r : Int) ≠ (x' + 1) % (a : Int) := by
          intro heq
          exact ((tileOf_succ_ne_iff a r ha hr x').mpr heq.symm) htile.symm
        have hrne : r ≠ r0 := fun heq => hne (by rw [heq, hr0_eq])
        simp [htile, hrne]
      · have heq : (x' + 1) % (a : Int) = (r : Int) :=
          (tileOf_succ_ne_iff a r ha hr x').mp (fun h => htile h.symm)
        have hreq : r = r0 := by omega
        simp [htile]; simp [hreq]
    rw [hcongr]
    exact sumRange_indicator_le_one a r0

/-- Initial cell `0` placement (Paper 15 Lemma 2.1): tile `0` for `r = 0`, tile `-1` for `1 ≤ r < a`. -/
theorem tileOf_zero_initial (a r : Nat) (ha : 1 ≤ a) (hr : r < a) :
    (r = 0 → tileOf a r 0 = 0) ∧ (1 ≤ r → tileOf a r 0 = -1) := by
  unfold tileOf
  constructor
  · intro hr0; subst hr0
    change (0 - (0 : Int)) / (a : Int) = 0
    simp [Int.zero_ediv]
  · intro hr1
    change (0 - (r : Int)) / (a : Int) = -1
    have ha0 : (a : Int) ≠ 0 := by omega
    have hapos : (0 : Int) < (a : Int) := by omega
    have h1 := Int.mul_ediv_add_emod (0 - (r : Int)) (a : Int)
    have hlo := Int.emod_nonneg (0 - (r : Int)) ha0
    have hhi := Int.emod_lt_of_pos (0 - (r : Int)) hapos
    let q := (0 - (r : Int)) / (a : Int)
    change q = -1
    have h1' : (a : Int) * q + (0 - (r : Int)) % (a : Int) = 0 - (r : Int) := h1
    by_cases hq_ge : 0 ≤ q
    · have := Int.mul_le_mul_of_nonneg_left hq_ge (by omega : (0 : Int) ≤ (a : Int))
      omega
    · by_cases hq_le : q ≤ -2
      · have := Int.mul_le_mul_of_nonneg_left hq_le (by omega : (0 : Int) ≤ (a : Int))
        omega
      · omega

/-- Flagship Theorem 1 (Paper 15 Lemma 2.1 & Proposition 2.4):
    Paterson Shifted-Tiling Pigeonhole Bound, Crossing-Budget & Initial-Tile
    Boundary Laws, and `d`-Dimensional Independent-Shift Face-Crossing Bound. -/
theorem paterson_shifted_tiling_pigeonhole :
    -- (1) 1D Paterson shifted-tiling pigeonhole: some shift `r < a` satisfies `a * C(r) ≤ T`
    (∀ (a T : Nat) (pos : Nat → Int), 1 ≤ a →
      (∀ t, t < T → -1 ≤ pos (t + 1) - pos t ∧ pos (t + 1) - pos t ≤ 1) →
      ∃ r, r < a ∧ a * wallCrossings a r pos T ≤ T) ∧
    -- (2) Exact crossing budget: `a * K ≤ T` implies `K ≤ T / a`, so `K + 1 ≤ E * b`
    (∀ (a T K E b : Nat), 1 ≤ a → a * K ≤ T → T / a + 1 ≤ E * b → K + 1 ≤ E * b) ∧
    -- (3) Exact initial cell `0` tile index under shift `r < a`
    (∀ (a r : Nat), 1 ≤ a → r < a →
      (r = 0 → tileOf a r 0 = 0) ∧ (1 ≤ r → tileOf a r 0 = -1)) ∧
    -- (4) `d`-dimensional shifted hypercube face-crossing bound: `a * ∑_i C_i(r_i) ≤ d * T`
    (∀ (d a T : Nat) (pos : Nat → Nat → Int), 1 ≤ a →
      (∀ i, i < d → ∀ t, t < T → -1 ≤ pos i (t + 1) - pos i t ∧ pos i (t + 1) - pos i t ≤ 1) →
      ∃ shifts : Nat → Nat,
        (∀ i, i < d → shifts i < a) ∧
        a * sumRange d (fun i => wallCrossings a (shifts i) (pos i) T) ≤ d * T) := by
  have h1d : ∀ (a T : Nat) (pos : Nat → Int), 1 ≤ a →
      (∀ t, t < T → -1 ≤ pos (t + 1) - pos t ∧ pos (t + 1) - pos t ≤ 1) →
      ∃ r, r < a ∧ a * wallCrossings a r pos T ≤ T := by
    intro a T pos ha hmove
    have hsum : sumRange a (fun r => wallCrossings a r pos T) ≤ T := by
      unfold wallCrossings
      rw [sumRange_swap]
      calc
        sumRange T (fun t => sumRange a (fun r => stepCrosses a r (pos t) (pos (t + 1))))
            ≤ sumRange T (fun _ => 1) :=
              sumRange_le (fun t ht => sumRange_stepCrosses_le_one a ha _ _ (hmove t ht))
        _ = T * 1 := sumRange_const T 1
        _ = T := Nat.mul_one T
    obtain ⟨r, hr, hle⟩ := exists_le_average a ha (fun r => wallCrossings a r pos T)
    exact ⟨r, hr, Nat.le_trans hle hsum⟩
  refine ⟨h1d, ?_, ?_, ?_⟩
  · intro a T K E b ha hmul hbud
    have hK : K ≤ T / a := by
      have := Nat.div_le_div_right (c := a) hmul
      rwa [Nat.mul_div_cancel_left K (by omega)] at this
    omega
  · exact fun a r ha hr => tileOf_zero_initial a r ha hr
  · intro d a T pos ha hmove
    have hex : ∀ i, i < d → ∃ r, r < a ∧ a * wallCrossings a r (pos i) T ≤ T :=
      fun i hi => h1d a T (pos i) ha (hmove i hi)
    -- Construct `shifts` inductively on `d`
    have hbuild : ∀ m, m ≤ d →
        ∃ shifts : Nat → Nat,
          (∀ i, i < m → shifts i < a) ∧
          a * sumRange m (fun i => wallCrossings a (shifts i) (pos i) T) ≤ m * T := by
      intro m hm
      induction m with
      | zero =>
        refine ⟨fun _ => 0, fun i hi => by omega, ?_⟩
        simp [sumRange]
      | succ k ih =>
        obtain ⟨sh, hsh_lt, hsh_le⟩ := ih (by omega)
        obtain ⟨rk, hrk_lt, hrk_le⟩ := hex k (by omega)
        refine ⟨fun i => if i = k then rk else sh i, ?_, ?_⟩
        · intro i hi
          by_cases heq : i = k
          · simp [heq, hrk_lt]
          · simp [heq, hsh_lt i (by omega)]
        · simp only [sumRange]
          have hcongr : sumRange k (fun i => wallCrossings a (if i = k then rk else sh i) (pos i) T) =
              sumRange k (fun i => wallCrossings a (sh i) (pos i) T) :=
            sumRange_congr (fun i hi => by simp [Nat.ne_of_lt hi])
          rw [hcongr]
          simp only [ite_true]
          rw [Nat.mul_add, Nat.succ_mul]
          exact Nat.add_le_add hsh_le hrk_le
    exact hbuild d (Nat.le_refl d)

end PatersonTiling

-- ============================================================================
-- Section 2: `d`-Dimensional Shifted-Tile Exponent & `k >= 2` Tape-Coupling
--            LP Duals (Paper 15 Theorem 2.3 & Proposition 2.4)
-- ============================================================================

section DimensionalAndMultiTapeDuals

theorem nat_pow_le_pow_left {x y : Nat} (h : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul ih h

/-- Flagship Theorem 2 (Paper 15 Theorem 2.3 & Proposition 2.4):
    Exact `d`-dimensional single-work-tape space balance `S^{3d + 2} ≥ T^{2d}`,
    exact packed/unpacked/Model-A log-exponent certificates, unique `d = 1`
    sub-`sqrt(T)` dimension theorem, and BOTH `k ≥ 2` tape-coupling LP duals
    (`Ω(sqrt(T log T))` & `Ω(T^{2/3} log^{1/3} T)`). -/
theorem ddim_single_tape_exponent_and_multitape_dual :
    -- (1a) Volume form: `S ≥ V`, `S ≥ b`, `S^{2d} * V^2 * b^d ≥ T^{2d}` ⟹ `S^{3d + 2} ≥ T^{2d}`
    (∀ (d S V b T : Nat),
      V ≤ S → b ≤ S → T ^ (2 * d) ≤ S ^ (2 * d) * V ^ 2 * b ^ d →
      T ^ (2 * d) ≤ S ^ (3 * d + 2)) ∧
    -- (1b) Hypercube side-length form: `S ≥ a^d`, `S ≥ b`, `S^2 * a^2 * b ≥ T^2` ⟹ `S^{3d + 2} ≥ T^{2d}`
    (∀ (d S a b T : Nat),
      a ^ d ≤ S → b ≤ S → T ^ 2 ≤ S ^ 2 * a ^ 2 * b →
      T ^ (2 * d) ≤ S ^ (3 * d + 2)) ∧
    -- (2a) Packed `d`-D exact log-exponent law: `T^{2d} * L^{3d} ≤ S^{3d + 2}`
    (∀ (d S a b T L : Nat),
      a ^ d ≤ S → b * L ≤ S → T ^ 2 * L ^ 2 ≤ S ^ 2 * a ^ 2 * b →
      T ^ (2 * d) * L ^ (3 * d) ≤ S ^ (3 * d + 2)) ∧
    -- (2b) Unpacked `d`-D exact log-exponent law: `T^{2d} * L^{4d + 2} ≤ S^{3d + 2}`
    (∀ (d S a b T L : Nat),
      a ^ d * L ≤ S → b * L ^ 2 ≤ S → T ^ 2 * L ^ 2 ≤ S ^ 2 * a ^ 2 * b →
      T ^ (2 * d) * L ^ (4 * d + 2) ≤ S ^ (3 * d + 2)) ∧
    -- (2c) Model A (`d = 1`, relative crossings): `T^2 * L ≤ S^5`
    (∀ (S a b T L : Nat),
      a ≤ S → b ≤ S → T ^ 2 * L ≤ S ^ 2 * a ^ 2 * b →
      T ^ 2 * L ≤ S ^ 5) ∧
    -- (3) Exact `d = 1` uniqueness of sub-`sqrt(T)` exponent `γ_d = 2d / (3d + 2)`
    (∀ d : Nat, 1 ≤ d →
      (2 * (2 * d) < 3 * d + 2 ↔ d = 1) ∧
      (2 * (2 * d) = 3 * d + 2 ↔ d = 2) ∧
      (3 * d + 2 < 2 * (2 * d) ↔ 3 ≤ d)) ∧
    -- (4a) `k ≥ 2` work-tape Option B LP dual (joint coupled component): `T * L ≤ S^2` (and `T ≤ S^2`)
    (∀ (S a u T L : Nat),
      u * a ≤ S → T * L ≤ S * a * u →
      T * L ≤ S ^ 2) ∧
    -- (4b) `k ≥ 2` work-tape Option A LP dual (snapshot-in-crossing): `T^2 * L ≤ S^3`
    (∀ (S a b u T L : Nat),
      1 ≤ u → b * a ≤ S → T * L ≤ S * a * u → T * u ≤ S * b →
      T ^ 2 * L ≤ S ^ 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Volume form
    intro d S V b T hV hb hmain
    have hV2 : V ^ 2 ≤ S ^ 2 := nat_pow_le_pow_left hV 2
    have hbd : b ^ d ≤ S ^ d := nat_pow_le_pow_left hb d
    calc
      T ^ (2 * d) ≤ S ^ (2 * d) * V ^ 2 * b ^ d := hmain
      _ ≤ S ^ (2 * d) * S ^ 2 * S ^ d :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hV2) hbd
      _ = S ^ (2 * d + 2 + d) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ = S ^ (3 * d + 2) := by congr 1; omega
  · -- (1b) Side-length form
    intro d S a b T ha hb hmain
    have hpow := nat_pow_le_pow_left hmain d
    have hV2 : (a ^ d) ^ 2 ≤ S ^ 2 := nat_pow_le_pow_left ha 2
    have hbd : b ^ d ≤ S ^ d := nat_pow_le_pow_left hb d
    have hlhs : (T ^ 2) ^ d = T ^ (2 * d) := (Nat.pow_mul T 2 d).symm
    have hrhs : (S ^ 2 * a ^ 2 * b) ^ d = S ^ (2 * d) * (a ^ d) ^ 2 * b ^ d := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
      have hcomm : a ^ (2 * d) = a ^ (d * 2) := by rw [Nat.mul_comm]
      rw [hcomm]
    rw [hlhs, hrhs] at hpow
    calc
      T ^ (2 * d) ≤ S ^ (2 * d) * (a ^ d) ^ 2 * b ^ d := hpow
      _ ≤ S ^ (2 * d) * S ^ 2 * S ^ d :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hV2) hbd
      _ = S ^ (2 * d + 2 + d) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ = S ^ (3 * d + 2) := by congr 1; omega
  · -- (2a) Packed `d`-D exact log-exponent law
    intro d S a b T L ha hb hmain
    have hpow := nat_pow_le_pow_left hmain d
    have hpow2 := Nat.mul_le_mul_right (L ^ d) hpow
    have hlhs : (T ^ 2 * L ^ 2) ^ d * L ^ d = T ^ (2 * d) * L ^ (3 * d) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add]
      have : 2 * d + d = 3 * d := by omega
      rw [this]
    have hrhs : (S ^ 2 * a ^ 2 * b) ^ d * L ^ d = S ^ (2 * d) * (a ^ d) ^ 2 * (b * L) ^ d := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
      have hcomm : a ^ (2 * d) = a ^ (d * 2) := by rw [Nat.mul_comm]
      rw [hcomm, Nat.mul_assoc, ← Nat.mul_pow]
    rw [hlhs, hrhs] at hpow2
    calc
      T ^ (2 * d) * L ^ (3 * d) ≤ S ^ (2 * d) * (a ^ d) ^ 2 * (b * L) ^ d := hpow2
      _ ≤ S ^ (2 * d) * S ^ 2 * S ^ d :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (nat_pow_le_pow_left ha 2)) (nat_pow_le_pow_left hb d)
      _ = S ^ (2 * d + 2 + d) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ = S ^ (3 * d + 2) := by congr 1; omega
  · -- (2b) Unpacked `d`-D exact log-exponent law
    intro d S a b T L ha hb hmain
    have hpow := nat_pow_le_pow_left hmain d
    have hpow2 := Nat.mul_le_mul_right (L ^ (2 * d + 2)) hpow
    have hlhs : (T ^ 2 * L ^ 2) ^ d * L ^ (2 * d + 2) = T ^ (2 * d) * L ^ (4 * d + 2) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add]
      have : 2 * d + (2 * d + 2) = 4 * d + 2 := by omega
      rw [this]
    have hrhs : (S ^ 2 * a ^ 2 * b) ^ d * L ^ (2 * d + 2) =
        S ^ (2 * d) * (a ^ d * L) ^ 2 * (b * L ^ 2) ^ d := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      have h1 : a ^ (2 * d) = a ^ (d * 2) := by rw [Nat.mul_comm]
      have h2 : L ^ (2 * d + 2) = L ^ 2 * L ^ (2 * d) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [h1, h2]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hlhs, hrhs] at hpow2
    calc
      T ^ (2 * d) * L ^ (4 * d + 2) ≤ S ^ (2 * d) * (a ^ d * L) ^ 2 * (b * L ^ 2) ^ d := hpow2
      _ ≤ S ^ (2 * d) * S ^ 2 * S ^ d :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (nat_pow_le_pow_left ha 2)) (nat_pow_le_pow_left hb d)
      _ = S ^ (2 * d + 2 + d) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ = S ^ (3 * d + 2) := by congr 1; omega
  · -- (2c) Model A (`d = 1`)
    intro S a b T L ha hb hmain
    calc
      T ^ 2 * L ≤ S ^ 2 * a ^ 2 * b := hmain
      _ ≤ S ^ 2 * S ^ 2 * S :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (nat_pow_le_pow_left ha 2)) hb
      _ = S ^ 5 := by
        have h1 : S ^ 2 * S ^ 2 * S = S ^ 2 * S ^ 2 * S ^ 1 := by simp
        rw [h1, ← Nat.pow_add, ← Nat.pow_add]
  · -- (3) Unique `d = 1` sub-`sqrt(T)` dimension theorem
    intro d hd
    exact ⟨by omega, by omega, by omega⟩
  · -- (4a) `k ≥ 2` Option B LP dual: `S ≥ u * a`, `S * a * u ≥ T * L` ⟹ `S^2 ≥ T * L`
    intro S a u T L hua hmain
    calc
      T * L ≤ S * a * u := hmain
      _ = S * (u * a) := by rw [Nat.mul_assoc, Nat.mul_comm a u]
      _ ≤ S * S := Nat.mul_le_mul_left S hua
      _ = S ^ 2 := (Nat.pow_two S).symm
  · -- (4b) `k ≥ 2` Option A LP dual: `S ≥ b * a`, `S * a * u ≥ T * L`, `S * b ≥ T * u` ⟹ `S^3 ≥ T^2 * L`
    intro S a b u T L hu hba h1 h2
    have hmul : (T * L) * (T * u) ≤ (S * a * u) * (S * b) := Nat.mul_le_mul h1 h2
    have hstep : T ^ 2 * L * u ≤ S ^ 3 * u := by
      calc
        T ^ 2 * L * u = (T * L) * (T * u) := by
          rw [Nat.pow_two]; simp only [Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ (S * a * u) * (S * b) := hmul
        _ = S * S * (b * a) * u := by
          simp only [Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ S * S * S * u :=
          Nat.mul_le_mul_right u (Nat.mul_le_mul_left (S * S) hba)
        _ = S ^ 3 * u := by
          have : S ^ 3 = S * S * S := by simp [Nat.pow_succ]
          rw [this]
    exact Nat.le_of_mul_le_mul_right hstep (by omega)

end DimensionalAndMultiTapeDuals

-- ============================================================================
-- Section 3: Packed Characteristic-2 Equality Indicator & 3-Element `S_3`
--            Linear Extraction (Paper 15 Lemma 2.2)
-- ============================================================================

section Char2Algebra

/-- Commutative unital ring of characteristic 2 (covering every `GF(2^k)` and `GF(2^k)[x]`). -/
class Char2CommRing (F : Type u) where
  zero : F
  one : F
  add : F → F → F
  mul : F → F → F
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_self : ∀ a : F, add a a = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one

variable {F : Type u} [Char2CommRing F]

theorem c2_add_zero (a : F) : Char2CommRing.add a Char2CommRing.zero = a := by
  rw [Char2CommRing.add_comm, Char2CommRing.zero_add]

theorem c2_mul_one (a : F) : Char2CommRing.mul a Char2CommRing.one = a := by
  rw [Char2CommRing.mul_comm, Char2CommRing.one_mul]

theorem c2_right_distrib (a b c : F) :
    Char2CommRing.mul (Char2CommRing.add a b) c =
    Char2CommRing.add (Char2CommRing.mul a c) (Char2CommRing.mul b c) := by
  rw [Char2CommRing.mul_comm, Char2CommRing.left_distrib,
      Char2CommRing.mul_comm c a, Char2CommRing.mul_comm c b]

theorem c2_mul_zero (a : F) : Char2CommRing.mul a Char2CommRing.zero = Char2CommRing.zero := by
  have h1 : Char2CommRing.mul a Char2CommRing.zero =
      Char2CommRing.add (Char2CommRing.mul a Char2CommRing.zero) (Char2CommRing.mul a Char2CommRing.zero) := by
    rw [← Char2CommRing.left_distrib, Char2CommRing.zero_add]
  rw [h1, Char2CommRing.add_self]

theorem c2_zero_mul (a : F) : Char2CommRing.mul Char2CommRing.zero a = Char2CommRing.zero := by
  rw [Char2CommRing.mul_comm, c2_mul_zero]

theorem c2_add_eq_zero_iff (a b : F) :
    Char2CommRing.add a b = Char2CommRing.zero ↔ a = b := by
  constructor
  · intro h
    calc
      a = Char2CommRing.add a Char2CommRing.zero := (c2_add_zero a).symm
      _ = Char2CommRing.add a (Char2CommRing.add b b) := by rw [Char2CommRing.add_self]
      _ = Char2CommRing.add (Char2CommRing.add a b) b := by rw [← Char2CommRing.add_assoc]
      _ = Char2CommRing.add Char2CommRing.zero b := by rw [h]
      _ = b := Char2CommRing.zero_add b
  · intro h; subst h; exact Char2CommRing.add_self a

/-- Power `x ^ k` in a characteristic-2 commutative ring. -/
def c2Pow (x : F) : Nat → F
  | 0 => Char2CommRing.one
  | k + 1 => Char2CommRing.mul (c2Pow x k) x

theorem c2Pow_zero_of_pos (k : Nat) (hk : 1 ≤ k) :
    c2Pow (Char2CommRing.zero : F) k = Char2CommRing.zero := by
  cases k with
  | zero => omega
  | succ k' => simp [c2Pow, c2_mul_zero]

/-- Packed characteristic-2 Lagrange equality indicator `L_y(z) := 1 + (z + y)^{q - 1}`. -/
def lagrangeInd (q : Nat) (y z : F) : F :=
  Char2CommRing.add Char2CommRing.one (c2Pow (Char2CommRing.add z y) (q - 1))

/-- Finite sum over `Fin m` in a characteristic-2 commutative ring. -/
def c2SumFin : (m : Nat) → (Fin m → F) → F
  | 0, _ => Char2CommRing.zero
  | m + 1, f =>
    Char2CommRing.add (c2SumFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨m, Nat.lt_succ_self m⟩)

theorem c2SumFin_zero (m : Nat) (f : Fin m → F) (h : ∀ i, f i = Char2CommRing.zero) :
    c2SumFin m f = Char2CommRing.zero := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [c2SumFin]
    rw [h ⟨k, Nat.lt_succ_self k⟩, c2_add_zero]
    exact ih _ (fun i => h _)

theorem c2SumFin_single (m : Nat) (j : Fin m) (f : Fin m → F)
    (h : ∀ i, i ≠ j → f i = Char2CommRing.zero) :
    c2SumFin m f = f j := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [c2SumFin]
    by_cases hjk : j.val = k
    · have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
      have hpref : c2SumFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = Char2CommRing.zero := by
        apply c2SumFin_zero
        intro i
        apply h
        intro heq
        have := congrArg Fin.val heq
        dsimp at this; omega
      rw [hpref, Char2CommRing.zero_add, ← hj_eq]
    · have hj_lt : j.val < k := by omega
      have hlast : f ⟨k, Nat.lt_succ_self k⟩ = Char2CommRing.zero := by
        apply h
        intro heq
        have := congrArg Fin.val heq
        dsimp at this; omega
      rw [hlast, c2_add_zero]
      exact ih ⟨j.val, hj_lt⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i hne => by
        apply h
        intro heq
        apply hne
        apply Fin.ext
        have := congrArg Fin.val heq
        exact this)

/-- Flagship Theorem 3 (Paper 15 Lemma 2.2):
    Over ANY characteristic-2 commutative ring `F`, exact Lagrange equality
    indicator `L_y(z) = 1 + (z + y)^{q-1}` characterization + `Fin m` packed
    interpolation, AND 3-element `S_3 = {1, a, a + 1}` linear extraction of
    BOTH `c_0` and `c_1` with pairwise distinctness & non-zeroness when `a ≠ 0, 1`. -/
theorem char2_packed_indicator_and_S3_linear_extraction (F : Type u) [Char2CommRing F] :
    -- (1) Exact packed char-2 equality indicator `L_y(z) = 1 + (z + y)^{q - 1}`
    (∀ (q : Nat) (y z : F), 2 ≤ q →
      (z ≠ y → c2Pow (Char2CommRing.add z y) (q - 1) = Char2CommRing.one) →
      lagrangeInd q y y = Char2CommRing.one ∧
      (z ≠ y → lagrangeInd q y z = Char2CommRing.zero) ∧
      (lagrangeInd q y z = Char2CommRing.one ↔ z = y) ∧
      (lagrangeInd q y z = Char2CommRing.zero ↔ z ≠ y)) ∧
    -- (2) Exact `Fin m` packed Lagrange interpolation over any `q`-order distinct table
    (∀ (m q : Nat) (v f : Fin m → F), 2 ≤ q →
      (∀ i j : Fin m, i ≠ j → v i ≠ v j ∧ c2Pow (Char2CommRing.add (v j) (v i)) (q - 1) = Char2CommRing.one) →
      ∀ j : Fin m,
        c2SumFin m (fun i => Char2CommRing.mul (f i) (lagrangeInd q (v i) (v j))) = f j) ∧
    -- (3) 3-element `S_3 = {1, a, a + 1}` weight sums and exact extraction of BOTH `c_0` and `c_1`
    (∀ (a c0 c1 : F),
      let lin : F → F := fun x => Char2CommRing.add c0 (Char2CommRing.mul c1 x)
      let a1 : F := Char2CommRing.add a Char2CommRing.one
      Char2CommRing.add (Char2CommRing.add Char2CommRing.one a) a1 = Char2CommRing.zero ∧
      Char2CommRing.add (Char2CommRing.add (Char2CommRing.one : F) Char2CommRing.one) Char2CommRing.one =
        Char2CommRing.one ∧
      Char2CommRing.add (Char2CommRing.add (lin Char2CommRing.one) (lin a)) (lin a1) = c0 ∧
      Char2CommRing.add (lin a) (lin a1) = c1 ∧
      (a ≠ Char2CommRing.zero → a ≠ Char2CommRing.one →
        (Char2CommRing.one : F) ≠ Char2CommRing.zero ∧
        a ≠ Char2CommRing.zero ∧
        a1 ≠ Char2CommRing.zero ∧
        Char2CommRing.one ≠ a ∧
        Char2CommRing.one ≠ a1 ∧
        a ≠ a1)) := by
  have hind : ∀ (q : Nat) (y z : F), 2 ≤ q →
      (z ≠ y → c2Pow (Char2CommRing.add z y) (q - 1) = Char2CommRing.one) →
      lagrangeInd q y y = Char2CommRing.one ∧
      (z ≠ y → lagrangeInd q y z = Char2CommRing.zero) ∧
      (lagrangeInd q y z = Char2CommRing.one ↔ z = y) ∧
      (lagrangeInd q y z = Char2CommRing.zero ↔ z ≠ y) := by
    intro q y z hq hferm
    have hdiag : lagrangeInd q y y = Char2CommRing.one := by
      unfold lagrangeInd
      rw [Char2CommRing.add_self, c2Pow_zero_of_pos (q - 1) (by omega), c2_add_zero]
    have hoff : z ≠ y → lagrangeInd q y z = Char2CommRing.zero := by
      intro hne
      unfold lagrangeInd
      rw [hferm hne, Char2CommRing.add_self]
    refine ⟨hdiag, hoff, ?_, ?_⟩
    · constructor
      · intro h1
        by_cases hzy : z = y
        · exact hzy
        · rw [hoff hzy] at h1
          exact absurd h1 Char2CommRing.zero_ne_one
      · intro hzy; subst hzy; exact hdiag
    · constructor
      · intro h0 hzy
        subst hzy
        rw [hdiag] at h0
        exact Char2CommRing.zero_ne_one h0.symm
      · exact hoff
  refine ⟨hind, ?_, ?_⟩
  · intro m q v f hq hdist j
    have hsingle := c2SumFin_single m j
      (fun i => Char2CommRing.mul (f i) (lagrangeInd q (v i) (v j)))
      (fun i hne => by
        obtain ⟨hvn, hferm⟩ := hdist i j hne
        have h0 := (hind q (v i) (v j) hq (fun _ => hferm)).2.1 (fun heq => hvn heq.symm)
        rw [h0, c2_mul_zero])
    rw [hsingle]
    have h1 := (hind q (v j) (v j) hq (fun h => absurd rfl h)).1
    rw [h1, c2_mul_one]
  · intro a c0 c1
    dsimp only
    have hsum_s3 : Char2CommRing.add (Char2CommRing.add Char2CommRing.one a)
        (Char2CommRing.add a Char2CommRing.one) = Char2CommRing.zero := by
      rw [Char2CommRing.add_comm Char2CommRing.one a, Char2CommRing.add_self]
    have hsum_one : Char2CommRing.add (Char2CommRing.add (Char2CommRing.one : F) Char2CommRing.one)
        Char2CommRing.one = Char2CommRing.one := by
      rw [Char2CommRing.add_self, Char2CommRing.zero_add]
    have hc1 : Char2CommRing.add
        (Char2CommRing.add c0 (Char2CommRing.mul c1 a))
        (Char2CommRing.add c0 (Char2CommRing.mul c1 (Char2CommRing.add a Char2CommRing.one))) = c1 := by
      rw [Char2CommRing.left_distrib, c2_mul_one]
      calc
        Char2CommRing.add (Char2CommRing.add c0 (Char2CommRing.mul c1 a))
            (Char2CommRing.add c0 (Char2CommRing.add (Char2CommRing.mul c1 a) c1))
          = Char2CommRing.add (Char2CommRing.add c0 c0)
              (Char2CommRing.add (Char2CommRing.mul c1 a) (Char2CommRing.add (Char2CommRing.mul c1 a) c1)) := by
            rw [Char2CommRing.add_assoc c0, ← Char2CommRing.add_assoc (Char2CommRing.mul c1 a) c0,
                Char2CommRing.add_comm (Char2CommRing.mul c1 a) c0,
                Char2CommRing.add_assoc c0 (Char2CommRing.mul c1 a),
                ← Char2CommRing.add_assoc c0 c0]
        _ = Char2CommRing.add Char2CommRing.zero
              (Char2CommRing.add (Char2CommRing.add (Char2CommRing.mul c1 a) (Char2CommRing.mul c1 a)) c1) := by
            rw [Char2CommRing.add_self, Char2CommRing.add_assoc]
        _ = c1 := by
            rw [Char2CommRing.add_self, Char2CommRing.zero_add, Char2CommRing.zero_add]
    have hc0 : Char2CommRing.add
        (Char2CommRing.add (Char2CommRing.add c0 (Char2CommRing.mul c1 Char2CommRing.one))
          (Char2CommRing.add c0 (Char2CommRing.mul c1 a)))
        (Char2CommRing.add c0 (Char2CommRing.mul c1 (Char2CommRing.add a Char2CommRing.one))) = c0 := by
      rw [Char2CommRing.add_assoc, hc1, c2_mul_one, Char2CommRing.add_assoc,
          Char2CommRing.add_self, c2_add_zero]
    refine ⟨hsum_s3, hsum_one, hc0, hc1, ?_⟩
    intro ha0 ha1
    refine ⟨Char2CommRing.zero_ne_one.symm, ha0, ?_, fun h => ha1 h.symm, ?_, ?_⟩
    · intro h
      exact ha1 ((c2_add_eq_zero_iff a Char2CommRing.one).mp h)
    · intro h
      have h0 : a = Char2CommRing.zero := by
        have := congrArg (fun x => Char2CommRing.add x Char2CommRing.one) h
        rw [Char2CommRing.add_self, Char2CommRing.add_assoc, Char2CommRing.add_self, c2_add_zero] at this
        exact this.symm
      exact ha0 h0
    · intro h
      have h0 : (Char2CommRing.zero : F) = Char2CommRing.one := by
        have := congrArg (fun x => Char2CommRing.add a x) h
        rw [Char2CommRing.add_self, ← Char2CommRing.add_assoc, Char2CommRing.add_self, Char2CommRing.zero_add] at this
        exact this
      exact Char2CommRing.zero_ne_one h0

end Char2Algebra

-- ============================================================================
-- Section 4: Overlapped Tree Schedule Batch-Overlap Bound (Paper 16 Thm. 6.3)
-- ============================================================================

section OverlappedTreeSchedule

/-- Finite binary tree whose leaves carry batch completion times `b : Nat`. -/
inductive BatchTree where
  | leaf (b : Nat) : BatchTree
  | node (left right : BatchTree) : BatchTree

/-- Number of leaves in a `BatchTree`. -/
def BatchTree.leaves : BatchTree → Nat
  | .leaf _ => 1
  | .node l r => l.leaves + r.leaves

/-- Complete binary tree of exact depth `d`. -/
def BatchTree.isComplete : Nat → BatchTree → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.isComplete d ∧ r.isComplete d
  | _, _ => False

theorem BatchTree.leaves_of_isComplete {d : Nat} {T : BatchTree} (h : T.isComplete d) :
    T.leaves = 2 ^ d := by
  induction d generalizing T with
  | zero =>
    cases T with
    | leaf _ => rfl
    | node _ _ => cases h
  | succ k ih =>
    cases T with
    | leaf _ => cases h
    | node l r =>
      obtain ⟨hl, hr⟩ := h
      simp only [BatchTree.leaves, ih hl, ih hr, Nat.pow_succ]
      omega

/-- Maximum batch time among all leaves of `T`. -/
def BatchTree.maxBatch : BatchTree → Nat
  | .leaf b => b
  | .node l r => max l.maxBatch r.maxBatch

/-- Membership of a batch time `b` at some leaf of `T`. -/
def BatchTree.hasBatch (x : Nat) : BatchTree → Prop
  | .leaf b => x = b
  | .node l r => l.hasBatch x ∨ r.hasBatch x

/-- Self-contained duplicate-free predicate on `List Nat`. -/
def ListNodup : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ ListNodup xs

theorem listNodup_filter (p : Nat → Bool) : ∀ xs : List Nat, ListNodup xs → ListNodup (xs.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hnot, hnd⟩ => by
    simp only [List.filter]
    cases hp : p x
    · exact listNodup_filter p xs hnd
    · refine ⟨?_, listNodup_filter p xs hnd⟩
      intro hmem
      exact hnot (List.mem_filter.mp hmem).1

theorem listNodup_append : ∀ xs ys : List Nat,
    ListNodup xs → ListNodup ys → (∀ x, x ∈ xs → x ∉ ys) → ListNodup (xs ++ ys)
  | [], ys, _, hndy, _ => hndy
  | x :: xs, ys, ⟨hnot, hndx⟩, hndy, hdisj => by
    refine ⟨?_, listNodup_append xs ys hndx hndy (fun z hz => hdisj z (List.mem_cons_of_mem x hz))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hnot h1
    · exact hdisj x (List.mem_cons_self ..) h2

/-- List-based intersection, difference, and duplicate-free union on `List Nat`. -/
def interList (xs ys : List Nat) : List Nat :=
  xs.filter (fun x => ys.contains x)

def diffList (xs ys : List Nat) : List Nat :=
  xs.filter (fun x => !ys.contains x)

def unionList (xs ys : List Nat) : List Nat :=
  diffList xs ys ++ ys

theorem filter_length_add_not (p : Nat → Bool) :
    ∀ xs : List Nat, (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := filter_length_add_not p xs
    simp only [List.filter]
    cases hp : p x <;> simp <;> omega

theorem filter_length_mono (p q : Nat → Bool) :
    ∀ xs : List Nat, (∀ x, x ∈ xs → p x = true → q x = true) →
      (xs.filter p).length ≤ (xs.filter q).length
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    have ih := filter_length_mono p q xs (fun z hz => h z (List.mem_cons_of_mem x hz))
    simp only [List.filter]
    cases hp : p x
    · cases hq : q x <;> simp <;> omega
    · have hqx : q x = true := h x (List.mem_cons_self ..) hp
      rw [hqx]; simp; omega

theorem filter_length_le (p : Nat → Bool) (xs : List Nat) :
    (xs.filter p).length ≤ xs.length := by
  have h := filter_length_add_not p xs
  omega

theorem unionList_interList_length (xs ys : List Nat) :
    (unionList xs ys).length + (interList xs ys).length = xs.length + ys.length := by
  unfold unionList diffList interList
  rw [List.length_append]
  have h := filter_length_add_not (fun x => ys.contains x) xs
  omega

theorem mem_unionList_iff (xs ys : List Nat) (x : Nat) :
    x ∈ unionList xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  unfold unionList diffList
  rw [List.mem_append, List.mem_filter]
  constructor
  · rintro (⟨h1, _⟩ | h2)
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (h1 | h2)
    · by_cases hy : x ∈ ys
      · exact Or.inr hy
      · left
        refine ⟨h1, ?_⟩
        have hc : ys.contains x = false := by
          cases hc' : ys.contains x
          · rfl
          · exact absurd (List.contains_iff_mem.mp hc') hy
        rw [hc]; rfl
    · exact Or.inr h2

theorem listNodup_unionList (xs ys : List Nat) (hx : ListNodup xs) (hy : ListNodup ys) :
    ListNodup (unionList xs ys) := by
  unfold unionList diffList
  apply listNodup_append _ ys (listNodup_filter _ xs hx) hy
  intro x hmem hy_mem
  have hfilt := (List.mem_filter.mp hmem).2
  have hc : ys.contains x = true := List.contains_iff_mem.mpr hy_mem
  rw [hc] at hfilt
  cases hfilt

/-- Deduplicated list `B(T)` of distinct batch times used by tree `T`. -/
def BatchTree.batches : BatchTree → List Nat
  | .leaf b => [b]
  | .node l r => unionList r.batches l.batches

theorem BatchTree.batches_nodup (T : BatchTree) : ListNodup T.batches := by
  induction T with
  | leaf b => exact ⟨by simp, trivial⟩
  | node l r ihl ihr => exact listNodup_unionList r.batches l.batches ihr ihl

theorem BatchTree.mem_batches_iff (T : BatchTree) (x : Nat) :
    x ∈ T.batches ↔ T.hasBatch x := by
  induction T with
  | leaf b => simp [BatchTree.batches, BatchTree.hasBatch]
  | node l r ihl ihr =>
    simp only [BatchTree.batches, BatchTree.hasBatch, mem_unionList_iff, ihl, ihr]
    exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem BatchTree.mem_batches_le_maxBatch (T : BatchTree) (x : Nat) :
    x ∈ T.batches → x ≤ T.maxBatch := by
  induction T with
  | leaf b =>
    intro h
    simp only [BatchTree.batches, List.mem_singleton] at h
    subst h; exact Nat.le_refl _
  | node l r ihl ihr =>
    intro h
    simp only [BatchTree.batches, mem_unionList_iff] at h
    simp only [BatchTree.maxBatch]
    rcases h with hr | hl
    · exact Nat.le_trans (ihr hr) (Nat.le_max_right _ _)
    · exact Nat.le_trans (ihl hl) (Nat.le_max_left _ _)

/-- Exact recursive overlapped-schedule weight:
    each leaf `u` at batch `b(u)` doubles its weight for every ancestor `v`
    whose right subtree contains `u` and whose left subtree finishes at `k_v ≥ b(u)`. -/
def BatchTree.costUnder (ks : List Nat) : BatchTree → Nat
  | .leaf b => 2 ^ (ks.filter (fun k => decide (b ≤ k))).length
  | .node l r => l.costUnder ks + r.costUnder (l.maxBatch :: ks)

/-- Sum of `costUnder ks` weights restricted to leaves `u` with `b(u) ≤ k`. -/
def BatchTree.costLeUnder (k : Nat) (ks : List Nat) : BatchTree → Nat
  | .leaf b => if b ≤ k then 2 ^ (ks.filter (fun m => decide (b ≤ m))).length else 0
  | .node l r => l.costLeUnder k ks + r.costLeUnder k (l.maxBatch :: ks)

/-- Total overlapped query cost `Q(T)` of tree schedule `T`. -/
def BatchTree.cost (T : BatchTree) : Nat := T.costUnder []

theorem BatchTree.costUnder_swap (k1 k2 : Nat) (ks : List Nat) (T : BatchTree) :
    T.costUnder (k1 :: k2 :: ks) = T.costUnder (k2 :: k1 :: ks) := by
  induction T generalizing ks with
  | leaf b =>
    simp only [BatchTree.costUnder, List.filter]
    cases decide (b ≤ k1) <;> cases decide (b ≤ k2) <;> simp
  | node l r ihl _ =>
    simp only [BatchTree.costUnder, ihl]
    -- Swap directly via filter-length invariance under `(k1 :: k2 :: ks)` vs `(k2 :: k1 :: ks)`
    have hperm : ∀ (T' : BatchTree) (a1 a2 : Nat) (ms ns : List Nat),
        (∀ x, (ms.filter (fun m => decide (x ≤ m))).length = (ns.filter (fun m => decide (x ≤ m))).length) →
        T'.costUnder (a1 :: ms) = T'.costUnder (a1 :: ns) := by
      intro T'
      induction T' with
      | leaf b' =>
        intro a1 _ ms ns hlen
        simp only [BatchTree.costUnder, List.filter]
        cases decide (b' ≤ a1) <;> simp [hlen b']
      | node l' r' ihl' ihr' =>
        intro a1 a2 ms ns hlen
        simp only [BatchTree.costUnder]
        rw [ihl' a1 a2 ms ns hlen]
        have hlen' : ∀ x, ((a1 :: ms).filter (fun m => decide (x ≤ m))).length =
            ((a1 :: ns).filter (fun m => decide (x ≤ m))).length := by
          intro x
          simp only [List.filter]
          cases decide (x ≤ a1) <;> simp [hlen x]
        rw [ihr' l'.maxBatch a1 (a1 :: ms) (a1 :: ns) hlen']
    have hlen12 : ∀ x, ((k1 :: k2 :: ks).filter (fun m => decide (x ≤ m))).length =
        ((k2 :: k1 :: ks).filter (fun m => decide (x ≤ m))).length := by
      intro x
      simp only [List.filter]
      cases decide (x ≤ k1) <;> cases decide (x ≤ k2) <;> simp
    rw [hperm r l.maxBatch k1 (k1 :: k2 :: ks) (k2 :: k1 :: ks) hlen12]

theorem BatchTree.costUnder_cons (k : Nat) (ks : List Nat) (T : BatchTree) :
    T.costUnder (k :: ks) = T.costUnder ks + T.costLeUnder k ks := by
  induction T generalizing ks with
  | leaf b =>
    simp only [BatchTree.costUnder, BatchTree.costLeUnder, List.filter]
    by_cases hbk : b ≤ k
    · simp only [hbk, decide_true, List.length_cons, Nat.pow_succ, ite_true]
      omega
    · simp only [hbk, decide_false, ite_false, Nat.add_zero]
  | node l r ihl ihr =>
    simp only [BatchTree.costUnder, BatchTree.costLeUnder]
    rw [ihl ks, BatchTree.costUnder_swap l.maxBatch k ks r, ihr (l.maxBatch :: ks)]
    omega

theorem BatchTree.batches_filter_le_costLeUnder (k : Nat) (ks : List Nat) (T : BatchTree) :
    (T.batches.filter (fun b => decide (b ≤ k))).length ≤ T.costLeUnder k ks := by
  induction T generalizing ks with
  | leaf b =>
    simp only [BatchTree.batches, BatchTree.costLeUnder, List.filter]
    by_cases hbk : b ≤ k
    · simp only [hbk, decide_true, ite_true, List.length_singleton]
      exact Nat.one_le_two_pow
    · simp only [hbk, decide_false, ite_false, List.length_nil, Nat.le_refl]
  | node l r ihl ihr =>
    simp only [BatchTree.batches, BatchTree.costLeUnder]
    unfold unionList diffList
    rw [List.filter_append, List.length_append]
    have hfilt_sub : ((r.batches.filter (fun x => !l.batches.contains x)).filter (fun b => decide (b ≤ k))).length ≤
        (r.batches.filter (fun b => decide (b ≤ k))).length := by
      have hcomm : ∀ (xs : List Nat) (p q : Nat → Bool),
          ((xs.filter p).filter q).length ≤ (xs.filter q).length := by
        intro xs p q
        induction xs with
        | nil => exact Nat.le_refl 0
        | cons x xs ih =>
          simp only [List.filter]
          cases hp : p x <;> cases hq : q x <;> simp only [List.filter, hq, List.length_cons] <;> omega
      exact hcomm r.batches _ _
    have hr := ihr (l.maxBatch :: ks)
    have hl := ihl ks
    omega

/-- Flagship Theorem 4 (Paper 16 Theorem 6.3(1)):
    For EVERY finite binary tree `T` and EVERY batch-time assignment `b`,
    the overlapped query cost `Q(T)` and distinct batch count `|B(T)|` satisfy
    `Q(T) + |B(T)| ≥ 2 * leaves(T)` (specializing to `2 * 2^d` on complete
    depth-`d` binary trees). -/
theorem overlapped_tree_schedule_batch_bound :
    -- (1) Universal tree schedule bound: `2 * leaves(T) ≤ Q(T) + |B(T)|`
    (∀ T : BatchTree, 2 * T.leaves ≤ T.cost + T.batches.length) ∧
    -- (2) `B(T)` is exact and duplicate-free
    (∀ T : BatchTree, ListNodup T.batches ∧ ∀ b, b ∈ T.batches ↔ T.hasBatch b) ∧
    -- (3) Complete depth-`d` binary tree specialization: `2 * 2^d ≤ Q(T) + |B(T)|`
    (∀ (d : Nat) (T : BatchTree), T.isComplete d → 2 * 2 ^ d ≤ T.cost + T.batches.length) := by
  have hmain : ∀ T : BatchTree, 2 * T.leaves ≤ T.cost + T.batches.length := by
    intro T
    induction T with
    | leaf b =>
      simp [BatchTree.leaves, BatchTree.cost, BatchTree.costUnder, BatchTree.batches]
    | node l r ihl ihr =>
      have hcost : (BatchTree.node l r).cost =
          l.cost + r.cost + r.costLeUnder l.maxBatch [] := by
        unfold BatchTree.cost
        simp only [BatchTree.costUnder]
        rw [BatchTree.costUnder_cons l.maxBatch [] r]
        omega
      have hlen : (BatchTree.node l r).batches.length + (interList r.batches l.batches).length =
          r.batches.length + l.batches.length :=
        unionList_interList_length r.batches l.batches
      have hinter : (interList r.batches l.batches).length ≤ r.costLeUnder l.maxBatch [] := by
        calc
          (interList r.batches l.batches).length
              ≤ (r.batches.filter (fun b => decide (b ≤ l.maxBatch))).length := by
                apply filter_length_mono
                intro b _ hmem
                have hb_in_l : b ∈ l.batches := List.contains_iff_mem.mp hmem
                exact decide_eq_true (BatchTree.mem_batches_le_maxBatch l b hb_in_l)
          _ ≤ r.costLeUnder l.maxBatch [] :=
                BatchTree.batches_filter_le_costLeUnder l.maxBatch [] r
      simp only [BatchTree.leaves]
      omega
  refine ⟨hmain, fun T => ⟨BatchTree.batches_nodup T, BatchTree.mem_batches_iff T⟩, ?_⟩
  intro d T hc
  rw [← BatchTree.leaves_of_isComplete hc]
  exact hmain T

end OverlappedTreeSchedule

-- ============================================================================
-- Section 5: 1-Input Topological AND-Splitting Partition Into Affine Subcells
--            of Codimension `<= g + r` (Paper 16 Theorem 4.1(1))
-- ============================================================================

section TopologicalAndSplitting

theorem bxor_comm (a b : Bool) : xor a b = xor b a := by cases a <;> cases b <;> rfl
theorem bxor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem bxor_false (a : Bool) : xor a false = a := by cases a <;> rfl
theorem false_bxor (a : Bool) : xor false a = a := by cases a <;> rfl
theorem and_bxor_left (a b c : Bool) : (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem and_bxor_right (a b c : Bool) : (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Finite XOR over `Fin m`. -/
def xorFin : (m : Nat) → (Fin m → Bool) → Bool
  | 0, _ => false
  | m + 1, f => xor (xorFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨m, Nat.lt_succ_self m⟩)

theorem xorFin_congr {m : Nat} {f g : Fin m → Bool} (h : ∀ i, f i = g i) :
    xorFin m f = xorFin m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [xorFin]
    rw [ih (fun i => h _), h _]

theorem xorFin_false (m : Nat) (f : Fin m → Bool) (h : ∀ i, f i = false) :
    xorFin m f = false := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [xorFin]
    rw [ih _ (fun i => h _), h _]
    rfl

theorem xorFin_xor (m : Nat) (f g : Fin m → Bool) :
    xorFin m (fun i => xor (f i) (g i)) = xor (xorFin m f) (xorFin m g) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [xorFin]
    rw [ih (fun i => f _) (fun i => g _)]
    cases xorFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) <;>
      cases xorFin k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) <;>
      cases f ⟨k, Nat.lt_succ_self k⟩ <;> cases g ⟨k, Nat.lt_succ_self k⟩ <;> rfl

theorem and_xorFin (b : Bool) (m : Nat) (f : Fin m → Bool) :
    (b && xorFin m f) = xorFin m (fun i => b && f i) := by
  induction m with
  | zero => cases b <;> rfl
  | succ k ih =>
    simp only [xorFin, and_bxor_left, ih]

theorem xorFin_and (m : Nat) (f : Fin m → Bool) (b : Bool) :
    (xorFin m f && b) = xorFin m (fun i => f i && b) := by
  induction m with
  | zero => cases b <;> rfl
  | succ k ih =>
    simp only [xorFin, and_bxor_right, ih]

theorem xorFin_swap (m n : Nat) (F : Fin m → Fin n → Bool) :
    xorFin m (fun i => xorFin n (fun j => F i j)) =
    xorFin n (fun j => xorFin m (fun i => F i j)) := by
  induction m with
  | zero =>
    simp only [xorFin]
    symm
    exact xorFin_false n _ (fun _ => rfl)
  | succ k ih =>
    simp only [xorFin]
    rw [ih, ← xorFin_xor]

theorem xorFin_single (m : Nat) (j : Fin m) (f : Fin m → Bool)
    (h : ∀ i, i ≠ j → f i = false) : xorFin m f = f j := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [xorFin]
    by_cases hjk : j.val = k
    · have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
      have hpref : xorFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = false := by
        apply xorFin_false
        intro i
        apply h
        intro heq
        have := congrArg Fin.val heq
        dsimp at this; omega
      rw [hpref, false_bxor, ← hj_eq]
    · have hj_lt : j.val < k := by omega
      have hlast : f ⟨k, Nat.lt_succ_self k⟩ = false := by
        apply h
        intro heq
        have := congrArg Fin.val heq
        dsimp at this; omega
      rw [hlast, bxor_false]
      exact ih ⟨j.val, hj_lt⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i hne => by
        apply h
        intro heq
        apply hne
        have hv : i.val = j.val := congrArg Fin.val heq
        exact Fin.ext hv)

/-- Affine linear form over `Bool^m`: `const ⊕ ⨁_i (coeff i && v i)`. -/
structure AffineForm (m : Nat) where
  coeff : Fin m → Bool
  const : Bool

def evalAffine {m : Nat} (f : AffineForm m) (v : Fin m → Bool) : Bool :=
  xor f.const (xorFin m (fun i => f.coeff i && v i))

def zeroForm (m : Nat) : AffineForm m := ⟨fun _ => false, false⟩

theorem evalAffine_zeroForm {m : Nat} (v : Fin m → Bool) :
    evalAffine (zeroForm m) v = false := by
  simp only [evalAffine, zeroForm]
  rw [xorFin_false m (fun i => false && v i) (fun _ => rfl)]
  rfl

def projForm (m : Nat) (j : Fin m) : AffineForm m :=
  ⟨fun i => decide (i = j), false⟩

theorem evalAffine_projForm {m : Nat} (j : Fin m) (v : Fin m → Bool) :
    evalAffine (projForm m j) v = v j := by
  unfold evalAffine projForm
  rw [false_bxor]
  have hs := xorFin_single m j (fun i => decide (i = j) && v i) (fun i hne => by
    have : decide (i = j) = false := decide_eq_false hne
    rw [this]; rfl)
  rw [hs]
  simp

/-- Exact affine composition `(u ∘ ws)(x) = u(ws_0(x), ..., ws_{m-1}(x))`. -/
def composeAffine {m n : Nat} (u : AffineForm m) (ws : Fin m → AffineForm n) : AffineForm n where
  coeff := fun j => xorFin m (fun i => u.coeff i && (ws i).coeff j)
  const := xor u.const (xorFin m (fun i => u.coeff i && (ws i).const))

theorem evalAffine_composeAffine {m n : Nat} (u : AffineForm m) (ws : Fin m → AffineForm n)
    (x : Fin n → Bool) :
    evalAffine (composeAffine u ws) x = evalAffine u (fun i => evalAffine (ws i) x) := by
  unfold evalAffine composeAffine
  simp only []
  rw [bxor_assoc]
  congr 1
  have h1 : xorFin n (fun j => xorFin m (fun i => u.coeff i && (ws i).coeff j) && x j) =
      xorFin m (fun i => u.coeff i && xorFin n (fun j => (ws i).coeff j && x j)) := by
    calc
      xorFin n (fun j => xorFin m (fun i => u.coeff i && (ws i).coeff j) && x j)
          = xorFin n (fun j => xorFin m (fun i => (u.coeff i && (ws i).coeff j) && x j)) :=
            xorFin_congr (fun j => xorFin_and m _ (x j))
      _ = xorFin m (fun i => xorFin n (fun j => (u.coeff i && (ws i).coeff j) && x j)) :=
            (xorFin_swap m n _).symm
      _ = xorFin m (fun i => xorFin n (fun j => u.coeff i && ((ws i).coeff j && x j))) :=
            xorFin_congr (fun i => xorFin_congr (fun j => Bool.and_assoc _ _ _))
      _ = xorFin m (fun i => u.coeff i && xorFin n (fun j => (ws i).coeff j && x j)) :=
            xorFin_congr (fun i => (and_xorFin (u.coeff i) n _).symm)
  rw [h1, ← xorFin_xor]
  exact xorFin_congr (fun i => (and_bxor_left (u.coeff i) _ _).symm)

/-- Wire-extension helpers for adding the `(k + 1)`-th wire to `Fin k → α`. -/
def extendWire {k : Nat} {α : Type u} (w : Fin k → α) (val : α) : Fin (k + 1) → α :=
  fun i => if h : i.val < k then w ⟨i.val, h⟩ else val

/-- Topological sequence of `g` binary AND gates with free affine wiring on `n` inputs. -/
inductive AndGates (n : Nat) : Nat → Type where
  | nil : AndGates n 0
  | cons {g : Nat} (prev : AndGates n g) (u v : AffineForm (n + g)) : AndGates n (g + 1)

/-- Evaluate all `n + g` wires of a `g`-AND circuit on input `x : Fin n → Bool`. -/
def evalWires {n g : Nat} : AndGates n g → (Fin n → Bool) → (Fin (n + g) → Bool)
  | .nil, x => x
  | .cons prev u v, x =>
    let w := evalWires prev x
    extendWire w (evalAffine u w && evalAffine v w)

/-- A `g`-AND Boolean circuit on `n` inputs with `r` affine outputs. -/
structure AndCircuit (n g r : Nat) where
  gates : AndGates n g
  outs : Fin r → AffineForm (n + g)

/-- Evaluate the `r`-bit output of `C : AndCircuit n g r` on `x : Fin n → Bool`. -/
def evalCircuit {n g r : Nat} (C : AndCircuit n g r) (x : Fin n → Bool) : Fin r → Bool :=
  fun j => evalAffine (C.outs j) (evalWires C.gates x)

/-- An affine linear equation `form(x) = rhs` over `Bool^n`. -/
structure AffineEq (n : Nat) where
  form : AffineForm n
  rhs : Bool

/-- Satisfaction of a finite system of affine linear equations (an affine subcell/coset). -/
def satisfies {n : Nat} (A : List (AffineEq n)) (x : Fin n → Bool) : Prop :=
  ∀ eq ∈ A, evalAffine eq.form x = eq.rhs

/-- Pairwise disjointness of a finite list of affine subcells. -/
def PairwiseDisjoint {n : Nat} : List (List (AffineEq n)) → Prop
  | [] => True
  | A :: rest => (∀ B ∈ rest, ∀ x, ¬ (satisfies A x ∧ satisfies B x)) ∧ PairwiseDisjoint rest

theorem pairwiseDisjoint_append {n : Nat} :
    ∀ (xs ys : List (List (AffineEq n))),
      PairwiseDisjoint xs → PairwiseDisjoint ys →
      (∀ A ∈ xs, ∀ B ∈ ys, ∀ x, ¬ (satisfies A x ∧ satisfies B x)) →
      PairwiseDisjoint (xs ++ ys)
  | [], _, _, hy, _ => hy
  | A :: xs, ys, ⟨hA, hxs⟩, hy, hcross => by
    refine ⟨?_, pairwiseDisjoint_append xs ys hxs hy
      (fun B hB C hC => hcross B (List.mem_cons_of_mem A hB) C hC)⟩
    intro B hB x
    rcases List.mem_append.mp hB with h1 | h2
    · exact hA B h1 x
    · exact hcross A (List.mem_cons_self ..) B h2 x

/-- One branch of the 1-input topological AND-splitting tree. -/
structure SplitBranch (n g : Nat) where
  eqs : List (AffineEq n)
  wireForms : Fin (n + g) → AffineForm n

/-- One 1-input AND-splitting step: branch ONLY on `u_x(x) ∈ {false, true}` (1 equation!). -/
def splitStep {n g : Nat} (u v : AffineForm (n + g)) (B : SplitBranch n g) :
    List (SplitBranch n (g + 1)) :=
  let ux := composeAffine u B.wireForms
  let vx := composeAffine v B.wireForms
  [ ⟨⟨ux, false⟩ :: B.eqs, extendWire B.wireForms (zeroForm n)⟩,
    ⟨⟨ux, true⟩  :: B.eqs, extendWire B.wireForms vx⟩ ]

/-- Depth-`g` 1-input topological AND-splitting tree (`2^g` branches, each of codim `g`). -/
def splitGates {n g : Nat} : AndGates n g → List (SplitBranch n g)
  | .nil => [⟨[], fun i => projForm n i⟩]
  | .cons prev u v => (splitGates prev).flatMap (splitStep u v)

/-- List of `r` affine output equations `outs j (x) = y j`. -/
def outEqsList {n : Nat} : (r : Nat) → (Fin r → AffineForm n) → (Fin r → Bool) → List (AffineEq n)
  | 0, _, _ => []
  | r + 1, outs, y =>
    ⟨outs ⟨r, Nat.lt_succ_self r⟩, y ⟨r, Nat.lt_succ_self r⟩⟩ ::
      outEqsList r (fun j => outs ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
                   (fun j => y ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)

theorem outEqsList_length {n : Nat} (r : Nat) (outs : Fin r → AffineForm n) (y : Fin r → Bool) :
    (outEqsList r outs y).length = r := by
  induction r with
  | zero => rfl
  | succ k ih =>
    simp only [outEqsList, List.length_cons, ih]

theorem satisfies_outEqsList_iff {n : Nat} (r : Nat) (outs : Fin r → AffineForm n)
    (y : Fin r → Bool) (x : Fin n → Bool) :
    satisfies (outEqsList r outs y) x ↔ ∀ j : Fin r, evalAffine (outs j) x = y j := by
  induction r with
  | zero =>
    constructor
    · intro _ j; exact Fin.elim0 j
    · intro _ eq hmem; cases hmem
  | succ k ih =>
    constructor
    · intro hsat j
      by_cases hjk : j.val = k
      · have hj : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
        rw [hj]
        exact hsat _ (List.mem_cons_self ..)
      · have hlt : j.val < k := by omega
        have htail : satisfies (outEqsList k (fun i => outs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            (fun i => y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) x :=
          fun eq hmem => hsat eq (List.mem_cons_of_mem _ hmem)
        exact (ih _ _).mp htail ⟨j.val, hlt⟩
    · intro hall eq hmem
      simp only [outEqsList, List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · exact hall ⟨k, Nat.lt_succ_self k⟩
      · exact ((ih _ _).mpr (fun j => hall ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) eq htail

/-- Explicit affine-subcell partition of output fiber `{x | evalCircuit C x = y}`. -/
def fiberCells {n g r : Nat} (C : AndCircuit n g r) (y : Fin r → Bool) :
    List (List (AffineEq n)) :=
  (splitGates C.gates).map (fun B =>
    outEqsList r (fun j => composeAffine (C.outs j) B.wireForms) y ++ B.eqs)

/-- Sum of a `Nat`-valued measure over a list of cells (for weighted/TV convexity). -/
def sumCells {α : Type u} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumCells f xs

theorem sumCells_le_mul {α : Type u} (s w : α → Nat) (num den : Nat) (xs : List α)
    (h : ∀ a ∈ xs, den * s a ≤ num * w a) :
    den * sumCells s xs ≤ num * sumCells w xs := by
  induction xs with
  | nil => simp [sumCells]
  | cons a rest ih =>
    simp only [sumCells, Nat.mul_add]
    exact Nat.add_le_add
      (h a (List.mem_cons_self ..))
      (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

theorem splitGates_props {n g : Nat} (C : AndGates n g) :
    (splitGates C).length = 2 ^ g ∧
    (∀ B ∈ splitGates C, B.eqs.length = g ∧
      ∀ x, satisfies B.eqs x → ∀ i : Fin (n + g), evalAffine (B.wireForms i) x = evalWires C x i) ∧
    (∀ x : Fin n → Bool, ∃ B ∈ splitGates C, satisfies B.eqs x) ∧
    PairwiseDisjoint ((splitGates C).map (fun B => B.eqs)) := by
  induction C with
  | nil =>
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro B hB
      simp only [splitGates, List.mem_singleton] at hB
      subst hB
      refine ⟨rfl, fun x _ i => evalAffine_projForm i x⟩
    · intro x
      exact ⟨⟨[], fun i => projForm n i⟩, List.mem_cons_self .., fun _ h => nomatch h⟩
    · exact ⟨(fun _ h => nomatch h), trivial⟩
  | @cons g prev u v ih =>
    obtain ⟨hlen, hvalid, hcover, hdisj⟩ := ih
    have hstep_len : ∀ xs : List (SplitBranch n g),
        (xs.flatMap (splitStep u v)).length = 2 * xs.length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons b rest ihr =>
        simp only [List.flatMap_cons, splitStep, List.length_append, List.length_cons, List.length_nil, ihr]
        omega
    have hlen' : (splitGates (.cons prev u v)).length = 2 ^ (g + 1) := by
      simp only [splitGates, hstep_len, hlen, Nat.pow_succ]
      omega
    have hvalid' : ∀ B ∈ splitGates (.cons prev u v), B.eqs.length = g + 1 ∧
        ∀ x, satisfies B.eqs x → ∀ i : Fin (n + g + 1),
          evalAffine (B.wireForms i) x = evalWires (.cons prev u v) x i := by
      intro B hB
      simp only [splitGates, List.mem_flatMap] at hB
      obtain ⟨B0, hB0_mem, hB_in⟩ := hB
      obtain ⟨hB0_len, hB0_wire⟩ := hvalid B0 hB0_mem
      simp only [splitStep, List.mem_cons, List.mem_nil_iff, or_false] at hB_in
      rcases hB_in with rfl | rfl
      · refine ⟨by simp [hB0_len], fun x hsat i => ?_⟩
        have hsat0 : satisfies B0.eqs x := fun eq heq => hsat eq (List.mem_cons_of_mem _ heq)
        have hu_false : evalAffine (composeAffine u B0.wireForms) x = false :=
          hsat _ (List.mem_cons_self ..)
        have hw0 : (fun j => evalAffine (B0.wireForms j) x) = evalWires prev x :=
          funext (hB0_wire x hsat0)
        simp only [evalWires, extendWire]
        split
        · exact hB0_wire x hsat0 _
        · rw [evalAffine_zeroForm]
          rw [evalAffine_composeAffine, hw0] at hu_false
          rw [hu_false]; rfl
      · refine ⟨by simp [hB0_len], fun x hsat i => ?_⟩
        have hsat0 : satisfies B0.eqs x := fun eq heq => hsat eq (List.mem_cons_of_mem _ heq)
        have hu_true : evalAffine (composeAffine u B0.wireForms) x = true :=
          hsat _ (List.mem_cons_self ..)
        have hw0 : (fun j => evalAffine (B0.wireForms j) x) = evalWires prev x :=
          funext (hB0_wire x hsat0)
        simp only [evalWires, extendWire]
        split
        · exact hB0_wire x hsat0 _
        · rw [evalAffine_composeAffine, hw0] at hu_true ⊢
          rw [hu_true]; rfl
    have hcover' : ∀ x : Fin n → Bool, ∃ B ∈ splitGates (.cons prev u v), satisfies B.eqs x := by
      intro x
      obtain ⟨B0, hB0_mem, hB0_sat⟩ := hcover x
      cases hux : evalAffine (composeAffine u B0.wireForms) x
      · refine ⟨⟨⟨composeAffine u B0.wireForms, false⟩ :: B0.eqs,
          extendWire B0.wireForms (zeroForm n)⟩, ?_, ?_⟩
        · simp only [splitGates, List.mem_flatMap]
          exact ⟨B0, hB0_mem, by simp [splitStep]⟩
        · intro eq heq
          simp only [List.mem_cons] at heq
          rcases heq with rfl | htail
          · exact hux
          · exact hB0_sat eq htail
      · refine ⟨⟨⟨composeAffine u B0.wireForms, true⟩ :: B0.eqs,
          extendWire B0.wireForms (composeAffine v B0.wireForms)⟩, ?_, ?_⟩
        · simp only [splitGates, List.mem_flatMap]
          exact ⟨B0, hB0_mem, by simp [splitStep]⟩
        · intro eq heq
          simp only [List.mem_cons] at heq
          rcases heq with rfl | htail
          · exact hux
          · exact hB0_sat eq htail
    have hdisj' : PairwiseDisjoint ((splitGates (.cons prev u v)).map (fun B => B.eqs)) := by
      have hlift : ∀ xs : List (SplitBranch n g),
          PairwiseDisjoint (xs.map (fun B => B.eqs)) →
          PairwiseDisjoint ((xs.flatMap (splitStep u v)).map (fun B => B.eqs)) := by
        intro xs
        induction xs with
        | nil => intro _; trivial
        | cons B0 rest ihr =>
          intro ⟨hB0_disj, hrest_disj⟩
          simp only [List.flatMap_cons, List.map_append]
          apply pairwiseDisjoint_append
          · simp only [splitStep, List.map_cons, List.map_nil]
            refine ⟨?_, ⟨(fun _ h => nomatch h), trivial⟩⟩
            intro C hC x ⟨hs0, hs1⟩
            simp only [List.mem_singleton] at hC
            subst hC
            have hf : evalAffine (composeAffine u B0.wireForms) x = false := hs0 _ (List.mem_cons_self ..)
            have ht : evalAffine (composeAffine u B0.wireForms) x = true := hs1 _ (List.mem_cons_self ..)
            rw [hf] at ht; cases ht
          · exact ihr hrest_disj
          · intro A hA C hC x ⟨hsA, hsC⟩
            simp only [splitStep, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hA
            have hsB0 : satisfies B0.eqs x := by
              rcases hA with rfl | rfl <;> exact fun eq heq => hsA eq (List.mem_cons_of_mem _ heq)
            simp only [List.mem_map, List.mem_flatMap] at hC
            obtain ⟨B1, ⟨B1_par, hB1_par_mem, hB1_step⟩, rfl⟩ := hC
            simp only [splitStep, List.mem_cons, List.mem_nil_iff, or_false] at hB1_step
            have hsB1 : satisfies B1_par.eqs x := by
              rcases hB1_step with rfl | rfl <;> exact fun eq heq => hsC eq (List.mem_cons_of_mem _ heq)
            exact hB0_disj B1_par.eqs (List.mem_map.mpr ⟨B1_par, hB1_par_mem, rfl⟩) x ⟨hsB0, hsB1⟩
      exact hlift (splitGates prev) hdisj
    exact ⟨hlen', hvalid', hcover', hdisj'⟩

theorem pairwiseDisjoint_filter {n : Nat} (p : List (AffineEq n) → Bool) :
    ∀ xs : List (List (AffineEq n)), PairwiseDisjoint xs → PairwiseDisjoint (xs.filter p)
  | [], _ => trivial
  | A :: rest, ⟨hA, hrest⟩ => by
    simp only [List.filter]
    cases hp : p A
    · exact pairwiseDisjoint_filter p rest hrest
    · refine ⟨?_, pairwiseDisjoint_filter p rest hrest⟩
      intro B hB
      exact hA B (List.mem_filter.mp hB).1

/-- Flagship Theorem 5 (Paper 16 Theorem 4.1(1)):
    1-Input Topological AND-Splitting partitions EVERY output fiber `{x : C(x) = y}`
    of ANY `(n, g, r)` Boolean circuit `C` into pairwise-disjoint nonempty affine
    subcells each defined by at most `g + r` affine linear equations (exact `2x`
    tightening over `2g + r`), preserving weighted-average / TV bounds. -/
theorem and_splitting_affine_fiber_partition :
    -- (1) Explicit constructive `2^g`-cell partition of `{x : C(x) = y}` with codim `= g + r`
    (∀ (n g r : Nat) (C : AndCircuit n g r) (y : Fin r → Bool),
      let cells := fiberCells C y
      cells.length = 2 ^ g ∧
      (∀ A ∈ cells, A.length = g + r) ∧
      PairwiseDisjoint cells ∧
      (∀ x : Fin n → Bool, evalCircuit C x = y ↔ ∃ A ∈ cells, satisfies A x)) ∧
    -- (2) Nonempty-cell decomposition of every nonempty fiber `{x : C(x) = y}` into codim `≤ g + r`
    (∀ (n g r : Nat) (C : AndCircuit n g r) (y : Fin r → Bool),
      ∃ cells : List (List (AffineEq n)),
        (∀ A ∈ cells, (∃ x, satisfies A x) ∧ A.length ≤ g + r) ∧
        PairwiseDisjoint cells ∧
        (∀ x : Fin n → Bool, evalCircuit C x = y ↔ ∃ A ∈ cells, satisfies A x) ∧
        ((∃ x, evalCircuit C x = y) → cells ≠ [])) ∧
    -- (3) Convexity / weighted-average conservation across any subcell partition
    (∀ (n : Nat) (cells : List (List (AffineEq n))) (s w : List (AffineEq n) → Nat) (num den : Nat),
      (∀ A ∈ cells, den * s A ≤ num * w A) →
      den * sumCells s cells ≤ num * sumCells w cells) := by
  have hpart : ∀ (n g r : Nat) (C : AndCircuit n g r) (y : Fin r → Bool),
      let cells := fiberCells C y
      cells.length = 2 ^ g ∧
      (∀ A ∈ cells, A.length = g + r) ∧
      PairwiseDisjoint cells ∧
      (∀ x : Fin n → Bool, evalCircuit C x = y ↔ ∃ A ∈ cells, satisfies A x) := by
    intro n g r C y
    obtain ⟨hlen, hvalid, hcover, hdisj⟩ := splitGates_props C.gates
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold fiberCells; rw [List.length_map, hlen]
    · intro A hA
      unfold fiberCells at hA
      obtain ⟨B, hB_mem, rfl⟩ := List.mem_map.mp hA
      rw [List.length_append, outEqsList_length, (hvalid B hB_mem).1]
      omega
    · have hmono : ∀ (xs : List (SplitBranch n g)),
          PairwiseDisjoint (xs.map (fun B => B.eqs)) →
          PairwiseDisjoint (xs.map (fun B =>
            outEqsList r (fun j => composeAffine (C.outs j) B.wireForms) y ++ B.eqs)) := by
        intro xs
        induction xs with
        | nil => intro _; trivial
        | cons B rest ihr =>
          intro ⟨hB, hrest⟩
          refine ⟨?_, ihr hrest⟩
          intro A hA x ⟨hs1, hs2⟩
          obtain ⟨B', hB'_mem, rfl⟩ := List.mem_map.mp hA
          have h1 : satisfies B.eqs x := fun eq heq => hs1 eq (List.mem_append_right _ heq)
          have h2 : satisfies B'.eqs x := fun eq heq => hs2 eq (List.mem_append_right _ heq)
          exact hB B'.eqs (List.mem_map.mpr ⟨B', hB'_mem, rfl⟩) x ⟨h1, h2⟩
      exact hmono (splitGates C.gates) hdisj
    · intro x
      constructor
      · intro hC
        obtain ⟨B, hB_mem, hB_sat⟩ := hcover x
        refine ⟨outEqsList r (fun j => composeAffine (C.outs j) B.wireForms) y ++ B.eqs,
          List.mem_map.mpr ⟨B, hB_mem, rfl⟩, ?_⟩
        intro eq heq
        rcases List.mem_append.mp heq with hout | hbase
        · have hout_all : satisfies (outEqsList r (fun j => composeAffine (C.outs j) B.wireForms) y) x := by
            apply (satisfies_outEqsList_iff r _ y x).mpr
            intro j
            rw [evalAffine_composeAffine]
            have hw : (fun i => evalAffine (B.wireForms i) x) = evalWires C.gates x :=
              funext ((hvalid B hB_mem).2 x hB_sat)
            rw [hw]
            exact congrFun hC j
          exact hout_all eq hout
        · exact hB_sat eq hbase
      · rintro ⟨A, hA_mem, hA_sat⟩
        unfold fiberCells at hA_mem
        obtain ⟨B, hB_mem, rfl⟩ := List.mem_map.mp hA_mem
        have hB_sat : satisfies B.eqs x := fun eq heq => hA_sat eq (List.mem_append_right _ heq)
        have hout_sat : satisfies (outEqsList r (fun j => composeAffine (C.outs j) B.wireForms) y) x :=
          fun eq heq => hA_sat eq (List.mem_append_left _ heq)
        have hout_j := (satisfies_outEqsList_iff r _ y x).mp hout_sat
        have hw : (fun i => evalAffine (B.wireForms i) x) = evalWires C.gates x :=
          funext ((hvalid B hB_mem).2 x hB_sat)
        funext j
        have hj := hout_j j
        rw [evalAffine_composeAffine, hw] at hj
        exact hj
  refine ⟨hpart, ?_, fun _ cells s w num den h => sumCells_le_mul s w num den cells h⟩
  intro n g r C y
  obtain ⟨_, hlen_eq, hdisj, hiff⟩ := hpart n g r C y
  classical
  let p : List (AffineEq n) → Bool := fun A => decide (∃ x, satisfies A x)
  refine ⟨(fiberCells C y).filter p, ?_, pairwiseDisjoint_filter p _ hdisj, ?_, ?_⟩
  · intro A hA
    obtain ⟨hmem, hne⟩ := List.mem_filter.mp hA
    exact ⟨of_decide_eq_true hne, Nat.le_of_eq (hlen_eq A hmem)⟩
  · intro x
    rw [hiff x]
    constructor
    · rintro ⟨A, hA_mem, hA_sat⟩
      refine ⟨A, List.mem_filter.mpr ⟨hA_mem, decide_eq_true ⟨x, hA_sat⟩⟩, hA_sat⟩
    · rintro ⟨A, hA_filt, hA_sat⟩
      exact ⟨A, (List.mem_filter.mp hA_filt).1, hA_sat⟩
  · rintro ⟨x, hx⟩ hnil
    obtain ⟨A, hA_mem, hA_sat⟩ := (hiff x).mp hx
    have hA_filt : A ∈ (fiberCells C y).filter p :=
      List.mem_filter.mpr ⟨hA_mem, decide_eq_true ⟨x, hA_sat⟩⟩
    rw [hnil] at hA_filt
    cases hA_filt

end TopologicalAndSplitting

-- ============================================================================
-- Section 6: Discrete Submartingale Step & Overlapping-Sibling Skip-Tree DP
--            Lower Bound (Paper 16 Theorem 5.1)
-- ============================================================================

section OverlappingSiblingSubmartingale

/-- 2-point Chebyshev inequality in pure `Nat`: `u^m v + u v^m ≤ u^(m+1) + v^(m+1)`. -/
theorem chebyshev_two (u v m : Nat) :
    u ^ m * v + u * v ^ m ≤ u ^ (m + 1) + v ^ (m + 1) := by
  by_cases huv : u ≤ v
  · have hpow : u ^ m ≤ v ^ m := nat_pow_le_pow_left huv m
    let d := v - u
    let e := v ^ m - u ^ m
    have hv : v = u + d := by omega
    have hp : v ^ m = u ^ m + e := by omega
    simp only [Nat.pow_succ]
    rw [hp, hv]
    simp only [Nat.mul_add, Nat.add_mul]
    have h1 : u ^ m * u = u * u ^ m := Nat.mul_comm _ _
    have h2 : e * u = u * e := Nat.mul_comm _ _
    omega
  · have hvu : v ≤ u := by omega
    have hpow : v ^ m ≤ u ^ m := nat_pow_le_pow_left hvu m
    let d := u - v
    let e := u ^ m - v ^ m
    have hu : u = v + d := by omega
    have hp : u ^ m = v ^ m + e := by omega
    simp only [Nat.pow_succ]
    rw [hp, hu]
    simp only [Nat.mul_add, Nat.add_mul]
    have h1 : v ^ m * v = v * v ^ m := Nat.mul_comm _ _
    have h2 : e * v = v * e := Nat.mul_comm _ _
    have h3 : d * v ^ m = v ^ m * d := Nat.mul_comm _ _
    omega

/-- Discrete power-step inequality: `(r + 1) * a^r * b ≤ r * a^(r+1) + b^(r+1)`. -/
theorem power_step (a b r : Nat) :
    (r + 1) * a ^ r * b ≤ r * a ^ (r + 1) + b ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hmul : (k + 1) * a ^ (k + 1) * b ≤ k * a ^ (k + 2) + b ^ (k + 1) * a := by
      have h1 := Nat.mul_le_mul_right a ih
      have hl : (k + 1) * a ^ k * b * a = (k + 1) * a ^ (k + 1) * b := by
        rw [Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hr : (k * a ^ (k + 1) + b ^ (k + 1)) * a = k * a ^ (k + 2) + b ^ (k + 1) * a := by
        rw [Nat.add_mul, Nat.pow_succ a (k + 1)]; simp only [Nat.mul_assoc]
      rw [hl, hr] at h1
      exact h1
    have hcheb : a ^ (k + 1) * b + a * b ^ (k + 1) ≤ a ^ (k + 2) + b ^ (k + 2) :=
      chebyshev_two a b (k + 1)
    have hcomm : b ^ (k + 1) * a = a * b ^ (k + 1) := Nat.mul_comm _ _
    rw [hcomm] at hmul
    have hlhs : (k + 2) * a ^ (k + 1) * b = (k + 1) * a ^ (k + 1) * b + a ^ (k + 1) * b := by
      rw [Nat.succ_mul, Nat.add_mul]
    have hrhs : (k + 1) * a ^ (k + 2) + b ^ (k + 2) = k * a ^ (k + 2) + (a ^ (k + 2) + b ^ (k + 2)) := by
      rw [Nat.succ_mul]; omega
    rw [hlhs, hrhs]
    omega

/-- Single-step unweighted AM-GM: `(r + 1)^(r + 1) * u^r * v ≤ (r * u + v)^(r + 1)`. -/
theorem amgm_step (u v r : Nat) :
    (r + 1) ^ (r + 1) * u ^ r * v ≤ (r * u + v) ^ (r + 1) := by
  have h := power_step ((r + 1) * u) (r * u + v) r
  have hl : (r + 1) * ((r + 1) * u) ^ r * (r * u + v) =
      r * ((r + 1) * u) ^ (r + 1) + (r + 1) ^ (r + 1) * u ^ r * v := by
    rw [Nat.mul_add, Nat.mul_pow, Nat.mul_pow, Nat.pow_succ (r + 1) r, Nat.pow_succ u r]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hl] at h
  omega

/-- Full integer weighted AM-GM: `(n + m)^(n + m) * U^n * V^m ≤ (n * U + m * V)^(n + m)`. -/
theorem weighted_amgm (n m U V : Nat) :
    (n + m) ^ (n + m) * U ^ n * V ^ m ≤ (n * U + m * V) ^ (n + m) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_mul, Nat.mul_pow]
    exact Nat.le_refl _
  | succ k ih =>
    let r := n + k
    by_cases hr0 : r = 0
    · have hn0 : n = 0 := by omega
      have hk0 : k = 0 := by omega
      subst hn0; subst hk0
      simp
    · have hrpos : 0 < r := by omega
      have h1 : r ^ (r + 1) * ((r + 1) ^ (r + 1) * U ^ n * V ^ (k + 1)) ≤
          (r + 1) ^ (r + 1) * (n * U + k * V) ^ r * (r * V) := by
        have hmul := Nat.mul_le_mul_right ((r + 1) ^ (r + 1) * (r * V)) ih
        have hl : r ^ r * U ^ n * V ^ k * ((r + 1) ^ (r + 1) * (r * V)) =
            r ^ (r + 1) * ((r + 1) ^ (r + 1) * U ^ n * V ^ (k + 1)) := by
          rw [Nat.pow_succ r r, Nat.pow_succ V k]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have hr : (n * U + k * V) ^ r * ((r + 1) ^ (r + 1) * (r * V)) =
            (r + 1) ^ (r + 1) * (n * U + k * V) ^ r * (r * V) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [hl, hr] at hmul
        exact hmul
      have h2 := amgm_step (n * U + k * V) (r * V) r
      have hsum : r * (n * U + k * V) + r * V = r * (n * U + (k + 1) * V) := by
        rw [← Nat.mul_add, Nat.add_assoc, ← Nat.succ_mul]
      rw [hsum, Nat.mul_pow] at h2
      have hcomb := Nat.le_trans h1 h2
      have hpos : 0 < r ^ (r + 1) := Nat.pow_pos hrpos
      have hfinal := Nat.le_of_mul_le_mul_left hcomb hpos
      have hr_eq : n + (k + 1) = r + 1 := by omega
      rw [hr_eq]
      exact hfinal

/-- Exact 2-term weighted Hölder inequality in pure `Nat` for ANY weights `k ≥ 1` and
    ANY rational exponent `m / n` (`m ≥ 1, n ≥ 1`). -/
theorem holder_two_weight (k m n a1 a2 b1 b2 M : Nat)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h1 : M ≤ a1 ^ n * b1 ^ m) (h2 : M ≤ a2 ^ n * b2 ^ m) :
    k ^ (n + m) * M ≤ ((k - 1) * a1 + a2) ^ n * ((k - 1) * b1 + b2) ^ m := by
  let X := (k - 1) * a1 + a2
  let Y := (k - 1) * b1 + b2
  change k ^ (n + m) * M ≤ X ^ n * Y ^ m
  by_cases hX0 : X = 0
  · have ha2 : a2 = 0 := by omega
    rw [ha2, Nat.zero_pow (by omega), Nat.zero_mul] at h2
    have hM0 : M = 0 := by omega
    rw [hM0, Nat.mul_zero]; exact Nat.zero_le _
  · by_cases hY0 : Y = 0
    · have hb2 : b2 = 0 := by omega
      rw [hb2, Nat.zero_pow (by omega), Nat.mul_zero] at h2
      have hM0 : M = 0 := by omega
      rw [hM0, Nat.mul_zero]; exact Nat.zero_le _
    · have hXpos : 0 < X := by omega
      have hYpos : 0 < Y := by omega
      have hnmpos : 0 < n + m := by omega
      let S1 := n * (a1 * Y) + m * (b1 * X)
      let S2 := n * (a2 * Y) + m * (b2 * X)
      have hlin : (k - 1) * S1 + S2 = (n + m) * X * Y := by
        dsimp only [S1, S2, X, Y]
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        omega
      have hS1 : (n + m) ^ (n + m) * M * (X ^ m * Y ^ n) ≤ S1 ^ (n + m) := by
        have hw := weighted_amgm n m (a1 * Y) (b1 * X)
        have hfac : (n + m) ^ (n + m) * (a1 * Y) ^ n * (b1 * X) ^ m =
            (n + m) ^ (n + m) * (a1 ^ n * b1 ^ m) * (X ^ m * Y ^ n) := by
          rw [Nat.mul_pow, Nat.mul_pow]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [hfac] at hw
        exact Nat.le_trans
          (Nat.mul_le_mul_right (X ^ m * Y ^ n) (Nat.mul_le_mul_left _ h1)) hw
      have hS2 : (n + m) ^ (n + m) * M * (X ^ m * Y ^ n) ≤ S2 ^ (n + m) := by
        have hw := weighted_amgm n m (a2 * Y) (b2 * X)
        have hfac : (n + m) ^ (n + m) * (a2 * Y) ^ n * (b2 * X) ^ m =
            (n + m) ^ (n + m) * (a2 ^ n * b2 ^ m) * (X ^ m * Y ^ n) := by
          rw [Nat.mul_pow, Nat.mul_pow]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [hfac] at hw
        exact Nat.le_trans
          (Nat.mul_le_mul_right (X ^ m * Y ^ n) (Nat.mul_le_mul_left _ h2)) hw
      let s := min S1 S2
      have hs_pow : (n + m) ^ (n + m) * M * (X ^ m * Y ^ n) ≤ s ^ (n + m) := by
        by_cases hcmp : S1 ≤ S2
        · have : s = S1 := Nat.min_eq_left hcmp
          rw [this]; exact hS1
        · have : s = S2 := Nat.min_eq_right (by omega)
          rw [this]; exact hS2
      have hks : k * s ≤ (n + m) * X * Y := by
        have hs1 : s ≤ S1 := Nat.min_le_left S1 S2
        have hs2 : s ≤ S2 := Nat.min_le_right S1 S2
        have hk_eq : k * s = (k - 1) * s + s := by
          cases k with
          | zero => omega
          | succ k' => simp [Nat.succ_mul]
        rw [hk_eq, ← hlin]
        exact Nat.add_le_add (Nat.mul_le_mul_left (k - 1) hs1) hs2
      have hbig : ((n + m) ^ (n + m) * (X ^ m * Y ^ n)) * (k ^ (n + m) * M) ≤
          ((n + m) ^ (n + m) * (X ^ m * Y ^ n)) * (X ^ n * Y ^ m) := by
        have hp1 := Nat.mul_le_mul_left (k ^ (n + m)) hs_pow
        have hp2 := nat_pow_le_pow_left hks (n + m)
        have hjoin := Nat.le_trans hp1 (by rwa [Nat.mul_pow] at hp2)
        have hl : k ^ (n + m) * ((n + m) ^ (n + m) * M * (X ^ m * Y ^ n)) =
            ((n + m) ^ (n + m) * (X ^ m * Y ^ n)) * (k ^ (n + m) * M) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have hr : ((n + m) * X * Y) ^ (n + m) =
            ((n + m) ^ (n + m) * (X ^ m * Y ^ n)) * (X ^ n * Y ^ m) := by
          rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_add X n m, Nat.pow_add Y n m]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [hl, hr] at hjoin
        exact hjoin
      have hfactor_pos : 0 < (n + m) ^ (n + m) * (X ^ m * Y ^ n) :=
        Nat.mul_pos (Nat.pow_pos hnmpos) (Nat.mul_pos (Nat.pow_pos hXpos) (Nat.pow_pos hYpos))
      exact Nat.le_of_mul_le_mul_left hbig hfactor_pos

/-- Exact rational-exponent (`γ = m / n`) submartingale step in pure `Nat`. -/
theorem submartingale_rational_step (k m n A B a1 a2 M : Nat)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h1 : M ≤ a1 ^ n * A ^ m) (h2 : M ≤ a2 ^ n * (A + k * B) ^ m) :
    k ^ n * M ≤ ((k - 1) * a1 + a2) ^ n * (A + B) ^ m := by
  have h := holder_two_weight k m n a1 a2 A (A + k * B) M hk hm hn h1 h2
  have hY : (k - 1) * A + (A + k * B) = k * (A + B) := by
    have hkA : (k - 1) * A + A = k * A := by
      cases k with
      | zero => omega
      | succ k' => simp [Nat.succ_mul]
    rw [← Nat.add_assoc, hkA, ← Nat.mul_add]
  rw [hY, Nat.mul_pow, Nat.pow_add] at h
  have hre : k ^ m * (k ^ n * M) ≤ k ^ m * (((k - 1) * a1 + a2) ^ n * (A + B) ^ m) := by
    have hl : k ^ n * k ^ m * M = k ^ m * (k ^ n * M) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    have hr : ((k - 1) * a1 + a2) ^ n * (k ^ m * (A + B) ^ m) =
        k ^ m * (((k - 1) * a1 + a2) ^ n * (A + B) ^ m) := by
      simp only [Nat.mul_assoc, Nat.mul_comm]
    rw [hl, hr] at h
    exact h
  exact Nat.le_of_mul_le_mul_left hre (Nat.pow_pos (by omega : 0 < k))

/-- Exact arbitrary-`(k, m, A, B)` integer-exponent polynomial submartingale inequality:
    `k * A^m * (A + k*B)^m ≤ (k - 1) * (A + B)^m * (A + k*B)^m + A^m * (A + B)^m`. -/
theorem submartingale_integer_poly (k m A B : Nat) (hk : 1 ≤ k) :
    k * A ^ m * (A + k * B) ^ m ≤
    (k - 1) * (A + B) ^ m * (A + k * B) ^ m + A ^ m * (A + B) ^ m := by
  cases m with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one]
    omega
  | succ m' =>
    have h := submartingale_rational_step k (m' + 1) 1 A B ((A + k * B) ^ (m' + 1)) (A ^ (m' + 1))
      (A ^ (m' + 1) * (A + k * B) ^ (m' + 1)) hk (by omega) (by omega)
      (by rw [Nat.pow_one, Nat.mul_comm]; exact Nat.le_refl _)
      (by rw [Nat.pow_one]; exact Nat.le_refl _)
    simp only [Nat.pow_one, Nat.add_mul] at h
    have hl : k * (A ^ (m' + 1) * (A + k * B) ^ (m' + 1)) =
        k * A ^ (m' + 1) * (A + k * B) ^ (m' + 1) := by rw [Nat.mul_assoc]
    have hr : (k - 1) * (A + k * B) ^ (m' + 1) * (A + B) ^ (m' + 1) +
        A ^ (m' + 1) * (A + B) ^ (m' + 1) =
        (k - 1) * (A + B) ^ (m' + 1) * (A + k * B) ^ (m' + 1) +
        A ^ (m' + 1) * (A + B) ^ (m' + 1) := by
      rw [Nat.mul_assoc (k - 1), Nat.mul_comm ((A + k * B) ^ (m' + 1)), ← Nat.mul_assoc (k - 1)]
    rw [hl, hr] at h
    exact h

/-- Exact nonnegative rational numbers `num / den` (`den > 0`), zero Mathlib. -/
structure QPos where
  num : Nat
  den : Nat
  den_pos : 0 < den

def QPos.le (x y : QPos) : Prop := x.num * y.den ≤ y.num * x.den

def QPos.min (x y : QPos) : QPos :=
  if x.num * y.den ≤ y.num * x.den then x else y

def QPos.pow (x : QPos) (e : Nat) : QPos :=
  ⟨x.num ^ e, x.den ^ e, Nat.pow_pos x.den_pos⟩

/-- Exact weighted average `((k - 1) / k) * x + (1 / k) * y` for `k ≥ 1`. -/
def QPos.weightedAvg (k : Nat) (hk : 1 ≤ k) (x y : QPos) : QPos :=
  ⟨(k - 1) * x.num * y.den + y.num * x.den,
   k * x.den * y.den,
   Nat.mul_pos (Nat.mul_pos (by omega) x.den_pos) y.den_pos⟩

/-- Exact potential denominator `∑_{j} k^{e_j}` for skip-exponent vector `e`. -/
def sumPow (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => k ^ x + sumPow k xs

theorem sumPow_append (k : Nat) (xs ys : List Nat) :
    sumPow k (xs ++ ys) = sumPow k xs + sumPow k ys := by
  induction xs with
  | nil => simp [sumPow]
  | cons x rest ih =>
    simp only [List.cons_append, sumPow, ih, Nat.add_assoc]

theorem sumPow_map_succ (k : Nat) (xs : List Nat) :
    sumPow k (xs.map (· + 1)) = k * sumPow k xs := by
  induction xs with
  | nil => simp [sumPow]
  | cons x rest ih =>
    simp only [List.map_cons, sumPow, ih, Nat.pow_succ, Nat.mul_add]
    rw [Nat.mul_comm (k ^ x) k]

theorem sumPow_replicate_zero (k R : Nat) :
    sumPow k (List.replicate R 0) = R := by
  induction R with
  | zero => rfl
  | succ r ih =>
    simp only [List.replicate_succ, sumPow, Nat.pow_zero, ih]
    omega

theorem pow_getLast_le_sumPow (k : Nat) :
    ∀ (e : List Nat) (he : e ≠ []), k ^ (e.getLast he) ≤ sumPow k e
  | [], he => absurd rfl he
  | [x], _ => by simp [sumPow]
  | x :: y :: rest, _ => by
    have ih := pow_getLast_le_sumPow k (y :: rest) (List.cons_ne_nil y rest)
    rw [List.getLast_cons (List.cons_ne_nil y rest)]
    exact Nat.le_trans ih (Nat.le_add_left (sumPow k (y :: rest)) (k ^ x))

theorem sumPow_pos_of_ne_nil (k : Nat) (hk : 1 ≤ k) (e : List Nat) (he : e ≠ []) :
    0 < sumPow k e := by
  have h1 : 0 < k ^ (e.getLast he) := Nat.pow_pos (by omega)
  have h2 := pow_getLast_le_sumPow k e he
  omega

/-- Exact integer-exponent potential `Ψ(e) = 1 / (∑ k^{e_j})^m` as `QPos`. -/
def psiRat (k m : Nat) (hk : 1 ≤ k) (e : List Nat) (he : e ≠ []) : QPos :=
  ⟨1, (sumPow k e) ^ m, Nat.pow_pos (sumPow_pos_of_ne_nil k hk e he)⟩

/-- Minimum of `f t` over all valid cutoffs `1 ≤ t ≤ len`. -/
def minOverCutoffs (f : (t : Nat) → 1 ≤ t → QPos) : (len : Nat) → 1 ≤ len → QPos
  | 0, h => absurd h (by omega)
  | 1, _ => f 1 (Nat.le_refl 1)
  | len + 2, _ => QPos.min (minOverCutoffs f (len + 1) (by omega)) (f (len + 2) (by omega))

theorem minOverCutoffs_prop (P : QPos → Prop) (f : (t : Nat) → 1 ≤ t → QPos)
    (len : Nat) (hlen : 1 ≤ len) (h : ∀ t (ht : 1 ≤ t), t ≤ len → P (f t ht)) :
    P (minOverCutoffs f len hlen) := by
  induction len with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact h 1 (Nat.le_refl 1) (Nat.le_refl 1)
    | succ k' =>
      simp only [minOverCutoffs, QPos.min]
      split
      · exact ih (by omega) (fun t ht htle => h t ht (by omega))
      · exact h (k' + 2) (by omega) (Nat.le_refl _)

theorem take_ne_nil_of_pos {e : List Nat} (he : e ≠ []) {t : Nat} (ht : 1 ≤ t) :
    e.take t ≠ [] := by
  cases e with
  | nil => exact absurd rfl he
  | cons x rest =>
    cases t with
    | zero => omega
    | succ t' => simp

theorem append_ne_nil_left {xs ys : List Nat} (h : xs ≠ []) : xs ++ ys ≠ [] := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x rest => simp

/-- Exact overlapping-sibling skip-tree DP `F(r, e)` (Paper 16 Theorem 5.1):
    `F(0, e) = q^{e_L}`, and `F(r + 1, e) = min_{1 ≤ t ≤ |e|} [(k-1)/k * F(r, e_{1:t}) + 1/k * F(r, e_{1:t} || (e_{t+1:L} + 1))]`. -/
def skipDP (k : Nat) (hk : 1 ≤ k) (q : QPos) : (r : Nat) → (e : List Nat) → e ≠ [] → QPos
  | 0, e, he => q.pow (e.getLast he)
  | r + 1, e, he =>
    have hlen : 1 ≤ e.length := by
      cases e with
      | nil => exact absurd rfl he
      | cons _ _ => simp
    minOverCutoffs
      (fun t ht =>
        let eL := e.take t
        let eR := e.drop t
        have heL : eL ≠ [] := take_ne_nil_of_pos he ht
        have heLR : eL ++ eR.map (· + 1) ≠ [] := append_ne_nil_left heL
        QPos.weightedAvg k hk (skipDP k hk q r eL heL) (skipDP k hk q r (eL ++ eR.map (· + 1)) heLR))
      e.length hlen

/-- Inductive submartingale invariance for arbitrary rational exponent `γ = m / n`:
    if `q^n * k^m ≥ 1`, then `(skipDP r e)^n * (sumPow k e)^m ≥ 1` for EVERY `r` and `e ≠ []`. -/
theorem skipDP_submartingale_invariant (k m n : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (q : QPos) (hq : q.den ^ n ≤ q.num ^ n * k ^ m) :
    ∀ (r : Nat) (e : List Nat) (he : e ≠ []),
      (skipDP k hk q r e he).den ^ n ≤ (skipDP k hk q r e he).num ^ n * (sumPow k e) ^ m := by
  intro r
  induction r with
  | zero =>
    intro e he
    simp only [skipDP, QPos.pow]
    have hlast : k ^ (e.getLast he) ≤ sumPow k e := pow_getLast_le_sumPow k e he
    have hpow := nat_pow_le_pow_left hq (e.getLast he)
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
    have h1 : q.den ^ (n * e.getLast he) = (q.den ^ e.getLast he) ^ n := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    have h2 : q.num ^ (n * e.getLast he) = (q.num ^ e.getLast he) ^ n := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    have h3 : k ^ (m * e.getLast he) = (k ^ e.getLast he) ^ m := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    rw [h1, h2, h3] at hpow
    exact Nat.le_trans hpow (Nat.mul_le_mul_left _ (nat_pow_le_pow_left hlast m))
  | succ r ih =>
    intro e he
    simp only [skipDP]
    apply minOverCutoffs_prop
      (fun x => x.den ^ n ≤ x.num ^ n * (sumPow k e) ^ m)
    intro t ht _
    let eL := e.take t
    let eR := e.drop t
    have heL : eL ≠ [] := take_ne_nil_of_pos he ht
    have heLR : eL ++ eR.map (· + 1) ≠ [] := append_ne_nil_left heL
    let x1 := skipDP k hk q r eL heL
    let x2 := skipDP k hk q r (eL ++ eR.map (· + 1)) heLR
    have hsum_e : sumPow k e = sumPow k eL + sumPow k eR := by
      conv => lhs; rw [← List.take_append_drop t e]
      exact sumPow_append k eL eR
    have hsum_LR : sumPow k (eL ++ eR.map (· + 1)) = sumPow k eL + k * sumPow k eR := by
      rw [sumPow_append, sumPow_map_succ]
    have hx1 : x1.den ^ n ≤ x1.num ^ n * (sumPow k eL) ^ m := ih eL heL
    have hx2 : x2.den ^ n ≤ x2.num ^ n * (sumPow k eL + k * sumPow k eR) ^ m := by
      rw [← hsum_LR]; exact ih _ heLR
    let D := x1.den * x2.den
    have ha1 : D ^ n ≤ (x1.num * x2.den) ^ n * (sumPow k eL) ^ m := by
      dsimp only [D]; rw [Nat.mul_pow, Nat.mul_pow]
      have hmul := Nat.mul_le_mul_right (x2.den ^ n) hx1
      have hr : x1.num ^ n * (sumPow k eL) ^ m * x2.den ^ n =
          x1.num ^ n * x2.den ^ n * (sumPow k eL) ^ m := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hr] at hmul; exact hmul
    have ha2 : D ^ n ≤ (x2.num * x1.den) ^ n * (sumPow k eL + k * sumPow k eR) ^ m := by
      dsimp only [D]; rw [Nat.mul_pow, Nat.mul_pow]
      have hmul := Nat.mul_le_mul_left (x1.den ^ n) hx2
      have hr : x1.den ^ n * (x2.num ^ n * (sumPow k eL + k * sumPow k eR) ^ m) =
          x2.num ^ n * x1.den ^ n * (sumPow k eL + k * sumPow k eR) ^ m := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      rw [hr] at hmul; exact hmul
    have hstep := submartingale_rational_step k m n (sumPow k eL) (sumPow k eR)
      (x1.num * x2.den) (x2.num * x1.den) (D ^ n) hk hm hn ha1 ha2
    simp only [QPos.weightedAvg]
    rw [hsum_e]
    have hden_eq : (k * x1.den * x2.den) ^ n = k ^ n * D ^ n := by
      dsimp only [D]; rw [Nat.mul_assoc, Nat.mul_pow]
    have hnum_eq : (k - 1) * x1.num * x2.den + x2.num * x1.den =
        (k - 1) * (x1.num * x2.den) + x2.num * x1.den := by rw [Nat.mul_assoc]
    rw [hden_eq, hnum_eq]
    exact hstep

/-- Flagship Theorem 6 (Paper 16 Theorem 5.1):
    Exact arbitrary-`(k, m, n, A, B)` discrete submartingale / Hölder step AND
    inductive DP submartingale lower bound for overlapping-sibling skip trees:
    for EVERY arity `k ≥ 2`, EVERY skip-survival `q = 1 - p` and rational
    exponent `γ = m / n` with `q^n * k^m ≥ 1`, EVERY band depth `r`, and
    EVERY round cap `R ≥ 1`, `F(r, 0^R)^n ≥ 1 / R^m` (and `Ψ(e) ≤ F(r, e)`). -/
theorem skip_tree_submartingale_and_dp_lower_bound :
    -- (1) Exact polynomial submartingale step for ALL `k ≥ 1`, `m : Nat`, `A, B : Nat`
    (∀ (k m A B : Nat), 1 ≤ k →
      k * A ^ m * (A + k * B) ^ m ≤
      (k - 1) * (A + B) ^ m * (A + k * B) ^ m + A ^ m * (A + B) ^ m) ∧
    -- (2) Special `A = 1, B = x` form: `k (1 + k x)^m ≤ (k - 1)(1 + x)^m(1 + k x)^m + (1 + x)^m`
    (∀ (k m x : Nat), 1 ≤ k →
      k * (1 + k * x) ^ m ≤ (k - 1) * (1 + x) ^ m * (1 + k * x) ^ m + (1 + x) ^ m) ∧
    -- (3) Exact arbitrary-rational-exponent (`γ = m / n`) DP invariance: `F(r, e)^n * (∑ k^{e_j})^m ≥ 1`
    (∀ (k m n : Nat) (hk : 1 ≤ k), 1 ≤ m → 1 ≤ n →
      ∀ (q : QPos), q.den ^ n ≤ q.num ^ n * k ^ m →
      ∀ (r : Nat) (e : List Nat) (he : e ≠ []),
        (skipDP k hk q r e he).den ^ n ≤ (skipDP k hk q r e he).num ^ n * (sumPow k e) ^ m) ∧
    -- (4) Root power-law barrier for ALL `k ≥ 2`, `γ = m / n`, `r`, `R ≥ 1`: `F(r, 0^R)^n ≥ 1 / R^m`
    (∀ (k m n : Nat) (hk : 1 ≤ k), 1 ≤ m → 1 ≤ n →
      ∀ (q : QPos), q.den ^ n ≤ q.num ^ n * k ^ m →
      ∀ (r R : Nat) (hR : 1 ≤ R),
        let e0 := List.replicate R 0
        have he0 : e0 ≠ [] := by
          cases R with
          | zero => omega
          | succ _ => simp [e0]
        (skipDP k hk q r e0 he0).den ^ n ≤ (skipDP k hk q r e0 he0).num ^ n * R ^ m) ∧
    -- (5) Explicit `QPos.le` form at integer exponent `m ≥ 1`: `Ψ(e) ≤ F(r, e)`
    (∀ (k m : Nat) (hk : 1 ≤ k), 1 ≤ m →
      ∀ (q : QPos), q.den ≤ q.num * k ^ m →
      ∀ (r : Nat) (e : List Nat) (he : e ≠ []),
        QPos.le (psiRat k m hk e he) (skipDP k hk q r e he)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun k m A B hk => submartingale_integer_poly k m A B hk
  · intro k m x hk
    have h := submartingale_integer_poly k m 1 x hk
    simp only [Nat.one_pow, Nat.mul_one, Nat.one_mul] at h
    exact h
  · exact fun k m n hk hm hn q hq => skipDP_submartingale_invariant k m n hk hm hn q hq
  · intro k m n hk hm hn q hq r R hR
    dsimp only
    have he0 : List.replicate R 0 ≠ [] := by
      cases R with
      | zero => omega
      | succ _ => simp
    have hinv := skipDP_submartingale_invariant k m n hk hm hn q hq r (List.replicate R 0) he0
    rwa [sumPow_replicate_zero] at hinv
  · intro k m hk hm q hq r e he
    have hq1 : q.den ^ 1 ≤ q.num ^ 1 * k ^ m := by simpa using hq
    have hinv := skipDP_submartingale_invariant k m 1 hk hm (Nat.le_refl 1) q hq1 r e he
    simp only [QPos.le, psiRat, Nat.one_mul, Nat.pow_one] at hinv ⊢
    exact hinv

end OverlappingSiblingSubmartingale

end NonObliviousOneTapeAndBayesianLaws

-- ============================================================================
-- Section 7: Kernel Axiom Audit (ALL 6 Flagship Theorems — Standard Axioms Only)
-- ============================================================================

#print axioms NonObliviousOneTapeAndBayesianLaws.paterson_shifted_tiling_pigeonhole
#print axioms NonObliviousOneTapeAndBayesianLaws.ddim_single_tape_exponent_and_multitape_dual
#print axioms NonObliviousOneTapeAndBayesianLaws.char2_packed_indicator_and_S3_linear_extraction
#print axioms NonObliviousOneTapeAndBayesianLaws.overlapped_tree_schedule_batch_bound
#print axioms NonObliviousOneTapeAndBayesianLaws.and_splitting_affine_fiber_partition
#print axioms NonObliviousOneTapeAndBayesianLaws.skip_tree_submartingale_and_dp_lower_bound
