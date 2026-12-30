/-
  GoldenRatioReentryLaws.lean
  ===========================
  Pure Lean 4.37.1 (zero Mathlib, zero `import`s, zero `sorry`, zero `admit`,
  zero `axiom`, zero `unsafe`, zero `partial`, zero `opaque`, zero `native_decide`,
  standard axioms only!) formal mechanization of Paper 11 Sections 3–4
  (Top-Level Re-Entry `S4⁺` Laws and Crossing-Depth Golden-Ratio Transfer):

    1. **`thm_s4plus_all_k_exact_ceiling`** (Paper 11 Theorem 3.9 -- Exact All-`k` Ceiling):
       Exact operational `S4⁺` stack-machine (`Line` = stack of blocks + `Reach`/`Det`
       kernel, rules `Split z`, `Elim g`, `ReEntry g` with arbitrary tax `θ ≥ 0`),
       multi-block potential `μ_s` satisfying (I0)–(I3) over all exact rationals `Q`,
       and structural induction over ALL finite rule lists proving NO `S4⁺` proof
       of any length can be accepted whenever `(c + τ) * (c - 1) ≥ 1 + (k - 1) * c`.
    2. **`thm_s4plus_metallic_mean_convergence`** (Paper 11 Theorem 3.8):
       Exact recurrence `a_n^{(j)}`, exact fixed point `a* = (c - 1) / (1 + (k - 1) * c)`,
       threshold equivalence `(c + τ) * a* < 1 ↔ (c + τ) * (c - 1) < 1 + (k - 1) * c`,
       geometric reciprocal convergence, exact constructive watch-block shrinking
       `buildShrink`, and full constructive `e = 0` `S4⁺` acceptance for all `k ≥ 1`.
    3. **`thm_s4plus_literal_sat_beats_supergolden`** (`SAT` literal `S4⁺` refutations):
       Kernel-checked GCD-normalized bisimulation certifying concrete literal `S4⁺`
       proofs for `k = 1, e = 0, τ = 0, θ = 1` at `c = 3/2` and `c = 8/5` (strictly
       beating Supergolden `ψ = 1.4656`, approaching Golden Ratio `φ = 1.618034`).
    4. **`thm_s4plus_literal_ph_beats_s4`** (`Σ₂SAT` & `Σ₃SAT` literal `S4⁺` refutations):
       Kernel-checked literal `S4⁺` proofs for `k = 2` at `c = 11/5` and `c = 23/10`
       (beating `S4`'s `2.00`, approaching Silver Ratio `1 + √2`) and `k = 3` at `c = 3`
       and `c = 13/4` (beating `S4`'s `1 + √3 = 2.7321`, approaching `μ₃ = 3.3028`).
    5. **`thm_s4plus_positive_e_sat_exact`** (Paper 11 Theorem 3.10):
       Exact necessary and sufficient characterization for `k = 1` over ALL exact
       rationals `c > 1, τ ≥ 0, e ≥ 0, θ ≥ 0`: accepted `S4⁺` proof exists iff
       `c * e < 1 ∧ ∃ h, min(c*(c + τ + h*e), c + τ + (θ*c + h)*e) < D_h(c)`
       (using the smallest minimizer `h_r` per round), plus certified
       witnesses at `e = 1/10, c = 7/5` and the `tax = 1` crossover at `e = 1/2, c = 9/8`.
    6. **`thm_depth_D_golden_ratio_transfer`** (Paper 11 Theorem 4.6, RAM vs. 1D):
       Repeated crossing-depth RAM-input (`tax = 0`) contraction under `c(c + e - 1) < 1`
       (Golden Ratio `φ` at `e = 0`), `Σ_k SAT` (`k ≥ 2`) boundary `c + e ≥ 2`, and
       inductive multi-round 1D sequential-input (`tax = 1`) barrier `m_r ≥ c + e - β_r > 1/c`
       for all `r` whenever `c * (c + e) ≥ 2`.
-/

namespace GoldenRatioReentryLaws

-- ============================================================================
-- Section 1: Pure Exact Rational Arithmetic `Q` (Zero Mathlib, Zero Floats)
-- ============================================================================

/-- Exact rational number represented as a pair `(num, den)` with `0 < den`. -/
structure Q where
  num  : Int
  den  : Nat
  hpos : 0 < den

namespace Q

def zero : Q := ⟨0, 1, Nat.zero_lt_one⟩
def one  : Q := ⟨1, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def ofInt (z : Int) : Q := ⟨z, 1, Nat.zero_lt_one⟩

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hpos b.hpos⟩

def sub (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hpos b.hpos⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hpos b.hpos⟩

def pow (a : Q) : Nat → Q
  | 0 => one
  | n + 1 => mul a (pow a n)

/-- Exact division by a strictly positive rational `b` (returns `0` if `b ≤ 0`). -/
def div (a b : Q) : Q :=
  if h : 0 < b.num then
    ⟨a.num * (b.den : Int), a.den * b.num.toNat, Nat.mul_pos a.hpos (by omega)⟩
  else
    zero

def eq (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance : DecidableRel Q.eq := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))
instance : DecidableRel Q.le := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))
instance : DecidableRel Q.lt := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

def max (a b : Q) : Q := if le a b then b else a
def min (a b : Q) : Q := if le a b then a else b

/-- Exact GCD normalization preserving rational value (`Q.eq (norm a) a`). -/
def norm (a : Q) : Q :=
  let g := Nat.gcd a.num.natAbs a.den
  if h : 0 < g then
    ⟨a.num / (g : Int), a.den / g, Nat.div_pos (Nat.le_of_dvd a.hpos (Nat.gcd_dvd_right _ _)) h⟩
  else a

private theorem natCast_mul (m n : Nat) : ((m * n : Nat) : Int) = (m : Int) * (n : Int) := rfl

theorem den_pos_int (a : Q) : (0 : Int) < (a.den : Int) := by have := a.hpos; omega
theorem den_nonneg_int (a : Q) : (0 : Int) ≤ (a.den : Int) := by have := a.hpos; omega
theorem zero_le_iff (a : Q) : le zero a ↔ 0 ≤ a.num := by unfold le zero; simp
theorem zero_lt_iff (a : Q) : lt zero a ↔ 0 < a.num := by unfold lt zero; simp
theorem zero_lt_one : lt zero one := by unfold lt zero one; decide
theorem zero_le_one : le zero one := by unfold le zero one; decide
theorem zero_le_ofNat (n : Nat) : le zero (ofNat n) := by unfold le zero ofNat; dsimp; omega
theorem zero_lt_ofNat {n : Nat} (h : 0 < n) : lt zero (ofNat n) := by unfold lt zero ofNat; dsimp; omega

theorem eq_refl (a : Q) : eq a a := rfl
theorem eq_symm {a b : Q} (h : eq a b) : eq b a := h.symm
theorem le_refl (a : Q) : le a a := Int.le_refl _
theorem le_of_eq {a b : Q} (h : eq a b) : le a b := by unfold le; rw [h]; exact Int.le_refl _
theorem le_of_lt {a b : Q} (h : lt a b) : le a b := Int.le_of_lt h
theorem le_antisymm_eq {a b : Q} (h1 : le a b) (h2 : le b a) : eq a b := Int.le_antisymm h1 h2
theorem not_lt_of_le {a b : Q} (h : le a b) : ¬ lt b a := by unfold le at h; unfold lt; omega
theorem not_le_of_lt {a b : Q} (h : lt a b) : ¬ le b a := by unfold lt at h; unfold le; omega
theorem lt_of_not_le {a b : Q} (h : ¬ le a b) : lt b a := by unfold le at h; unfold lt; omega
theorem le_of_not_lt {a b : Q} (h : ¬ lt a b) : le b a := by unfold lt at h; unfold le; omega
theorem le_total (a b : Q) : le a b ∨ le b a := by unfold le; omega
theorem lt_or_ge (a b : Q) : lt a b ∨ le b a := by unfold lt le; omega

theorem norm_eq (a : Q) : eq (norm a) a := by
  unfold norm eq; dsimp only; split
  · rename_i h; dsimp only
    let g := Nat.gcd a.num.natAbs a.den
    have hd1 : (g : Int) ∣ a.num := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : g ∣ a.den := Nat.gcd_dvd_right _ _
    have hmul1 : a.num / (g : Int) * (g : Int) = a.num := Int.ediv_mul_cancel hd1
    have hmul2 : ((a.den / g : Nat) : Int) * (g : Int) = (a.den : Int) :=
      congrArg Int.ofNat (Nat.div_mul_cancel hd2)
    have hg0 : (g : Int) ≠ 0 := by omega
    apply Int.eq_of_mul_eq_mul_right hg0
    calc a.num / (g : Int) * (a.den : Int) * (g : Int)
        = (a.num / (g : Int) * (g : Int)) * (a.den : Int) := by grind
      _ = a.num * (a.den : Int) := by rw [hmul1]
      _ = a.num * (((a.den / g : Nat) : Int) * (g : Int)) := by rw [hmul2]
      _ = a.num * ((a.den / g : Nat) : Int) * (g : Int) := by grind
  · rfl

theorem le_trans {a b c : Q} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at hab hbc ⊢
  have h1 := Int.mul_le_mul_of_nonneg_right hab (den_nonneg_int c)
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (den_nonneg_int a)
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have hm : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by grind
    have hl : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by grind
    have hr : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by grind
    omega
  exact Int.le_of_mul_le_mul_right h3 (den_pos_int b)

theorem lt_of_le_of_lt {a b c : Q} (hab : le a b) (hbc : lt b c) : lt a c := by
  unfold le at hab; unfold lt at hbc ⊢
  have h1 := Int.mul_le_mul_of_nonneg_right hab (den_nonneg_int c)
  have h2 := Int.mul_lt_mul_of_pos_right hbc (den_pos_int a)
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    have hm : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by grind
    have hl : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by grind
    have hr : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by grind
    omega
  exact Int.lt_of_mul_lt_mul_right h3 (den_nonneg_int b)

theorem lt_of_lt_of_le {a b c : Q} (hab : lt a b) (hbc : le b c) : lt a c := by
  unfold lt at hab ⊢; unfold le at hbc
  have h1 := Int.mul_lt_mul_of_pos_right hab (den_pos_int c)
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (den_nonneg_int a)
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    have hm : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by grind
    have hl : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by grind
    have hr : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by grind
    omega
  exact Int.lt_of_mul_lt_mul_right h3 (den_nonneg_int b)

theorem lt_trans {a b c : Q} (hab : lt a b) (hbc : lt b c) : lt a c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

theorem eq_trans {a b c : Q} (hab : eq a b) (hbc : eq b c) : eq a c :=
  le_antisymm_eq (le_trans (le_of_eq hab) (le_of_eq hbc))
                 (le_trans (le_of_eq hbc.symm) (le_of_eq hab.symm))

theorem le_of_eq_left {a b c : Q} (hab : eq a b) (hbc : le b c) : le a c := le_trans (le_of_eq hab) hbc
theorem le_of_eq_right {a b c : Q} (hab : le a b) (hbc : eq b c) : le a c := le_trans hab (le_of_eq hbc)
theorem lt_of_eq_left {a b c : Q} (hab : eq a b) (hbc : lt b c) : lt a c := lt_of_le_of_lt (le_of_eq hab) hbc
theorem lt_of_eq_right {a b c : Q} (hab : lt a b) (hbc : eq b c) : lt a c := lt_of_lt_of_le hab (le_of_eq hbc)

theorem add_eq_add {a b c d : Q} (hab : eq a b) (hcd : eq c d) : eq (add a c) (add b d) := by
  unfold eq at hab hcd ⊢; unfold add; simp only [natCast_mul]; grind
theorem sub_eq_sub {a b c d : Q} (hab : eq a b) (hcd : eq c d) : eq (sub a c) (sub b d) := by
  unfold eq at hab hcd ⊢; unfold sub; simp only [natCast_mul]; grind
theorem mul_eq_mul {a b c d : Q} (hab : eq a b) (hcd : eq c d) : eq (mul a c) (mul b d) := by
  unfold eq at hab hcd ⊢; unfold mul; simp only [natCast_mul]; grind

theorem add_comm_eq (a b : Q) : eq (add a b) (add b a) := by
  unfold eq add; simp only [natCast_mul]; grind
theorem add_assoc_eq (a b c : Q) : eq (add (add a b) c) (add a (add b c)) := by
  unfold eq add; simp only [natCast_mul]; grind
theorem mul_comm_eq (a b : Q) : eq (mul a b) (mul b a) := by
  unfold eq mul; simp only [natCast_mul]; grind
theorem mul_assoc_eq (a b c : Q) : eq (mul (mul a b) c) (mul a (mul b c)) := by
  unfold eq mul; simp only [natCast_mul]; grind
theorem left_distrib_eq (c a b : Q) : eq (mul c (add a b)) (add (mul c a) (mul c b)) := by
  unfold eq mul add; simp only [natCast_mul]; grind
theorem right_distrib_eq (a b c : Q) : eq (mul (add a b) c) (add (mul a c) (mul b c)) := by
  unfold eq mul add; simp only [natCast_mul]; grind
theorem one_mul_eq (a : Q) : eq (mul one a) a := by unfold eq mul one; simp
theorem mul_one_eq (a : Q) : eq (mul a one) a := by unfold eq mul one; simp
theorem zero_add_eq (a : Q) : eq (add zero a) a := by unfold eq add zero; simp
theorem add_zero_eq (a : Q) : eq (add a zero) a := by unfold eq add zero; simp
theorem sub_zero_eq (a : Q) : eq (sub a zero) a := by unfold eq sub zero; simp
theorem mul_zero_eq (a : Q) : eq (mul a zero) zero := by unfold eq mul zero; simp
theorem zero_mul_eq (a : Q) : eq (mul zero a) zero := by unfold eq mul zero; simp
theorem sub_add_cancel_eq (a b : Q) : eq (add (sub a b) b) a := by
  unfold eq add sub; simp only [natCast_mul]; grind
theorem add_sub_cancel_eq (a b : Q) : eq (sub (add a b) b) a := by
  unfold eq add sub; simp only [natCast_mul]; grind
theorem ofNat_add_eq (m n : Nat) : eq (ofNat (m + n)) (add (ofNat m) (ofNat n)) := by
  unfold eq ofNat add; simp
theorem ofNat_one_eq : eq (ofNat 1) one := rfl
theorem ofNat_zero_eq : eq (ofNat 0) zero := rfl

theorem add_le_add {a b c d : Q} (hab : le a b) (hcd : le c d) : le (add a c) (add b d) := by
  unfold le at hab hcd ⊢; unfold add; simp only [natCast_mul]
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg (den_nonneg_int c) (den_nonneg_int d))
  have h2 := Int.mul_le_mul_of_nonneg_right hcd (Int.mul_nonneg (den_nonneg_int a) (den_nonneg_int b))
  have hl : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) =
            (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) +
            (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) := by grind
  have hr : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) =
            (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) +
            (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := by grind
  omega

theorem add_lt_add_of_le_of_lt {a b c d : Q} (hab : le a b) (hcd : lt c d) : lt (add a c) (add b d) := by
  unfold le at hab; unfold lt at hcd ⊢; unfold add; simp only [natCast_mul]
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg (den_nonneg_int c) (den_nonneg_int d))
  have h2 := Int.mul_lt_mul_of_pos_right hcd (Int.mul_pos (den_pos_int a) (den_pos_int b))
  have hl : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) =
            (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) +
            (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) := by grind
  have hr : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) =
            (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) +
            (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := by grind
  omega

theorem add_lt_add_of_lt_of_le {a b c d : Q} (hab : lt a b) (hcd : le c d) : lt (add a c) (add b d) :=
  lt_of_eq_left (add_comm_eq a c)
    (lt_of_eq_right (add_lt_add_of_le_of_lt hcd hab) (add_comm_eq d b))

theorem sub_le_sub {a b c d : Q} (hab : le a b) (hdc : le d c) : le (sub a c) (sub b d) := by
  unfold le at hab hdc ⊢; unfold sub; simp only [natCast_mul]
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg (den_nonneg_int c) (den_nonneg_int d))
  have h2 := Int.mul_le_mul_of_nonneg_right hdc (Int.mul_nonneg (den_nonneg_int a) (den_nonneg_int b))
  have hl : (a.num * (c.den : Int) - c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) =
            (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) -
            (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) := by grind
  have hr : (b.num * (d.den : Int) - d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) =
            (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) -
            (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := by grind
  omega

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hc : le zero c) (hab : le a b) :
    le (mul c a) (mul c b) := by
  have hc0 : 0 ≤ c.num := (zero_le_iff c).mp hc
  unfold le at hab ⊢; unfold mul; simp only [natCast_mul]
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc0 (den_nonneg_int c))
  have hl : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
            (a.num * (b.den : Int)) * (c.num * (c.den : Int)) := by grind
  have hr : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
            (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by grind
  omega

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hc : le zero c) (hab : le a b) :
    le (mul a c) (mul b c) :=
  le_trans (le_of_eq (mul_comm_eq a c))
    (le_trans (mul_le_mul_of_nonneg_left hc hab) (le_of_eq (mul_comm_eq c b)))

theorem mul_lt_mul_of_pos_left {a b c : Q} (hc : lt zero c) (hab : lt a b) :
    lt (mul c a) (mul c b) := by
  have hc0 : 0 < c.num := (zero_lt_iff c).mp hc
  unfold lt at hab ⊢; unfold mul; simp only [natCast_mul]
  have h1 := Int.mul_lt_mul_of_pos_right hab (Int.mul_pos hc0 (den_pos_int c))
  have hl : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
            (a.num * (b.den : Int)) * (c.num * (c.den : Int)) := by grind
  have hr : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
            (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by grind
  omega

theorem mul_lt_mul_of_pos_right {a b c : Q} (hc : lt zero c) (hab : lt a b) :
    lt (mul a c) (mul b c) :=
  lt_of_eq_left (mul_comm_eq a c)
    (lt_of_eq_right (mul_lt_mul_of_pos_left hc hab) (mul_comm_eq c b))

theorem le_of_mul_le_mul_pos_right {a b c : Q} (hc : lt zero c) (h : le (mul a c) (mul b c)) :
    le a b := by
  have hc0 : 0 < c.num := (zero_lt_iff c).mp hc
  unfold le at h ⊢; unfold mul at h; simp only [natCast_mul] at h
  have h' : (a.num * (b.den : Int)) * (c.num * (c.den : Int)) ≤
            (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by
    have hl : a.num * c.num * ((b.den : Int) * (c.den : Int)) =
              (a.num * (b.den : Int)) * (c.num * (c.den : Int)) := by grind
    have hr : b.num * c.num * ((a.den : Int) * (c.den : Int)) =
              (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by grind
    omega
  exact Int.le_of_mul_le_mul_right h' (Int.mul_pos hc0 (den_pos_int c))

theorem add_nonneg {a b : Q} (ha : le zero a) (hb : le zero b) : le zero (add a b) :=
  le_of_eq_left (eq_symm (zero_add_eq zero)) (add_le_add ha hb)
theorem add_pos_of_pos_of_nonneg {a b : Q} (ha : lt zero a) (hb : le zero b) : lt zero (add a b) :=
  lt_of_eq_left (eq_symm (zero_add_eq zero)) (add_lt_add_of_lt_of_le ha hb)
theorem add_pos_of_nonneg_of_pos {a b : Q} (ha : le zero a) (hb : lt zero b) : lt zero (add a b) :=
  lt_of_eq_left (eq_symm (zero_add_eq zero)) (add_lt_add_of_le_of_lt ha hb)
theorem mul_nonneg {a b : Q} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := by
  rw [zero_le_iff] at ha hb ⊢; exact Int.mul_nonneg ha hb
theorem mul_pos {a b : Q} (ha : lt zero a) (hb : lt zero b) : lt zero (mul a b) := by
  rw [zero_lt_iff] at ha hb ⊢; exact Int.mul_pos ha hb
theorem sub_nonneg_of_le {a b : Q} (h : le b a) : le zero (sub a b) := by
  rw [zero_le_iff]; unfold le at h; unfold sub; dsimp; omega
theorem sub_pos_of_lt {a b : Q} (h : lt b a) : lt zero (sub a b) := by
  rw [zero_lt_iff]; unfold lt at h; unfold sub; dsimp; omega
theorem le_of_sub_nonneg {a b : Q} (h : le zero (sub b a)) : le a b := by
  rw [zero_le_iff] at h; unfold sub at h; unfold le; dsimp at h; omega
theorem lt_of_sub_pos {a b : Q} (h : lt zero (sub b a)) : lt a b := by
  rw [zero_lt_iff] at h; unfold sub at h; unfold lt; dsimp at h; omega

theorem pow_pos {a : Q} (ha : lt zero a) : ∀ n : Nat, lt zero (pow a n)
  | 0 => zero_lt_one
  | n + 1 => mul_pos ha (pow_pos ha n)

theorem pow_ge_one {a : Q} (ha : le one a) : ∀ n : Nat, le one (pow a n)
  | 0 => le_refl one
  | n + 1 =>
    le_of_eq_left (eq_symm (one_mul_eq one))
      (le_trans (mul_le_mul_of_nonneg_right zero_le_one ha)
        (mul_le_mul_of_nonneg_left (le_trans zero_le_one ha) (pow_ge_one ha n)))

theorem pow_mono_of_ge_one {a : Q} (ha : le one a) {m n : Nat} (hmn : m ≤ n) :
    le (pow a m) (pow a n) := by
  induction hmn with
  | refl => exact le_refl _
  | @step k _ ih =>
    have hpos : le zero (pow a k) := le_trans zero_le_one (pow_ge_one ha k)
    exact le_trans ih (le_of_eq_left (eq_symm (one_mul_eq (pow a k))) (mul_le_mul_of_nonneg_right hpos ha))

theorem le_max_left (a b : Q) : le a (max a b) := by
  unfold max; split
  · assumption
  · exact le_refl a
theorem le_max_right (a b : Q) : le b (max a b) := by
  unfold max; split
  · exact le_refl b
  · rename_i h; exact le_of_lt (lt_of_not_le h)
theorem max_le {a b c : Q} (ha : le a c) (hb : le b c) : le (max a b) c := by
  unfold max; split <;> assumption
theorem max_lt {a b c : Q} (ha : lt a c) (hb : lt b c) : lt (max a b) c := by
  unfold max; split <;> assumption
theorem max_le_max {a b c d : Q} (hac : le a c) (hbd : le b d) : le (max a b) (max c d) :=
  max_le (le_trans hac (le_max_left c d)) (le_trans hbd (le_max_right c d))
theorem max_eq_max {a b c d : Q} (hac : eq a c) (hbd : eq b d) : eq (max a b) (max c d) :=
  le_antisymm_eq (max_le_max (le_of_eq hac) (le_of_eq hbd))
                 (max_le_max (le_of_eq hac.symm) (le_of_eq hbd.symm))
theorem max_eq_left {a b : Q} (h : le b a) : eq (max a b) a :=
  le_antisymm_eq (max_le (le_refl a) h) (le_max_left a b)
theorem max_eq_right {a b : Q} (h : le a b) : eq (max a b) b :=
  le_antisymm_eq (max_le h (le_refl b)) (le_max_right a b)

theorem min_le_left (a b : Q) : le (min a b) a := by
  unfold min; split
  · exact le_refl a
  · rename_i h; exact le_of_lt (lt_of_not_le h)
theorem min_le_right (a b : Q) : le (min a b) b := by
  unfold min; split
  · assumption
  · exact le_refl b
theorem le_min {a b c : Q} (ha : le c a) (hb : le c b) : le c (min a b) := by
  unfold min; split <;> assumption
theorem min_lt_iff {a b c : Q} : lt (min a b) c ↔ lt a c ∨ lt b c := by
  unfold min; split
  · rename_i h; exact ⟨Or.inl, fun o => o.elim id (fun hb => lt_of_le_of_lt h hb)⟩
  · rename_i h; exact ⟨Or.inr, fun o => o.elim (fun ha => lt_trans (lt_of_not_le h) ha) id⟩
theorem min_le_min {a b c d : Q} (hac : le a c) (hbd : le b d) : le (min a b) (min c d) :=
  le_min (le_trans (min_le_left a b) hac) (le_trans (min_le_right a b) hbd)
theorem min_eq_min {a b c d : Q} (hac : eq a c) (hbd : eq b d) : eq (min a b) (min c d) :=
  le_antisymm_eq (min_le_min (le_of_eq hac) (le_of_eq hbd))
                 (min_le_min (le_of_eq hac.symm) (le_of_eq hbd.symm))

theorem div_pos {a b : Q} (ha : lt zero a) (hb : lt zero b) : lt zero (div a b) := by
  have hb0 : 0 < b.num := (zero_lt_iff b).mp hb
  have ha0 : 0 < a.num := (zero_lt_iff a).mp ha
  rw [zero_lt_iff]; unfold div; rw [dite_eq_left hb0]; dsimp
  exact Int.mul_pos ha0 (den_pos_int b)

theorem div_nonneg {a b : Q} (ha : le zero a) : le zero (div a b) := by
  have ha0 : 0 ≤ a.num := (zero_le_iff a).mp ha
  rw [zero_le_iff]; unfold div; split
  · dsimp; exact Int.mul_nonneg ha0 (den_nonneg_int b)
  · exact Int.le_refl 0

theorem div_mul_cancel {a b : Q} (hb : lt zero b) : eq (mul (div a b) b) a := by
  have hb0 : 0 < b.num := (zero_lt_iff b).mp hb
  unfold eq mul div; rw [dite_eq_left hb0]; dsimp only; simp only [natCast_mul]
  have htoNat : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hb0)
  rw [htoNat]; grind

theorem mul_div_cancel {a b : Q} (hb : lt zero b) : eq (mul b (div a b)) a :=
  eq_trans (mul_comm_eq b (div a b)) (div_mul_cancel hb)

theorem div_le_iff {a b c : Q} (hb : lt zero b) : le (div a b) c ↔ le a (mul c b) := by
  have hb0 : 0 < b.num := (zero_lt_iff b).mp hb
  have htoNat : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hb0)
  unfold le div mul; rw [dite_eq_left hb0]; dsimp only; simp only [natCast_mul]; rw [htoNat]
  constructor <;> (intro h; grind)

theorem le_div_iff {a b c : Q} (hb : lt zero b) : le c (div a b) ↔ le (mul c b) a := by
  have hb0 : 0 < b.num := (zero_lt_iff b).mp hb
  have htoNat : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hb0)
  unfold le div mul; rw [dite_eq_left hb0]; dsimp only; simp only [natCast_mul]; rw [htoNat]
  constructor <;> (intro h; grind)

theorem div_lt_iff {a b c : Q} (hb : lt zero b) : lt (div a b) c ↔ lt a (mul c b) := by
  have hb0 : 0 < b.num := (zero_lt_iff b).mp hb
  have htoNat : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hb0)
  unfold lt div mul; rw [dite_eq_left hb0]; dsimp only; simp only [natCast_mul]; rw [htoNat]
  constructor <;> (intro h; grind)

theorem lt_div_iff {a b c : Q} (hb : lt zero b) : lt c (div a b) ↔ lt (mul c b) a := by
  have hb0 : 0 < b.num := (zero_lt_iff b).mp hb
  have htoNat : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hb0)
  unfold lt div mul; rw [dite_eq_left hb0]; dsimp only; simp only [natCast_mul]; rw [htoNat]
  constructor <;> (intro h; grind)

theorem div_le_div_of_pos_right {a b c : Q} (hc : lt zero c) (hab : le a b) :
    le (div a c) (div b c) := by
  rw [div_le_iff hc]; exact le_of_eq_right hab (eq_symm (div_mul_cancel hc))

theorem div_le_div_of_pos_left {a b c : Q} (ha : le zero a) (hb : lt zero b) (hbc : le b c) :
    le (div a c) (div a b) := by
  have hc : lt zero c := lt_of_lt_of_le hb hbc
  rw [div_le_iff hc]
  have h1 : le (mul (div a b) b) (mul (div a b) c) :=
    mul_le_mul_of_nonneg_left (div_nonneg ha) hbc
  exact le_of_eq_left (eq_symm (div_mul_cancel hb)) h1

theorem div_eq_div {a b c d : Q} (hc : lt zero c) (hab : eq a b) (hcd : eq c d) :
    eq (div a c) (div b d) := by
  have hd : lt zero d := lt_of_eq_right hc hcd
  apply le_antisymm_eq
  · rw [div_le_iff hc]
    exact le_of_eq (eq_trans hab (eq_trans (eq_symm (div_mul_cancel hd))
      (mul_eq_mul (eq_refl (div b d)) (eq_symm hcd))))
  · rw [div_le_iff hd]
    exact le_of_eq (eq_trans (eq_symm hab) (eq_trans (eq_symm (div_mul_cancel hc))
      (mul_eq_mul (eq_refl (div a c)) hcd)))

theorem mul_div_assoc_eq {a b c : Q} (hc : lt zero c) : eq (mul a (div b c)) (div (mul a b) c) := by
  apply le_antisymm_eq
  · rw [le_div_iff hc]
    exact le_of_eq (eq_trans (mul_assoc_eq a (div b c) c) (mul_eq_mul (eq_refl a) (div_mul_cancel hc)))
  · rw [div_le_iff hc]
    exact le_of_eq (eq_symm (eq_trans (mul_assoc_eq a (div b c) c)
      (mul_eq_mul (eq_refl a) (div_mul_cancel hc))))

theorem exists_nat_mul_gt {δ B : Q} (hδ : lt zero δ) : ∃ n : Nat, lt B (mul (ofNat n) δ) := by
  have hδ0 : 0 < δ.num := (zero_lt_iff δ).mp hδ
  let m : Nat := B.num.natAbs * δ.den + 1
  refine ⟨m, ?_⟩
  unfold lt mul ofNat; dsimp only; simp only [natCast_mul]
  have hBden : (0 : Int) < (B.den : Int) := den_pos_int B
  have hδden : (0 : Int) < (δ.den : Int) := den_pos_int δ
  have h1 : B.num ≤ (B.num.natAbs : Int) := by omega
  have h2 : B.num * (δ.den : Int) < (m : Int) * (1 : Int) := by
    have hm : (m : Int) = (B.num.natAbs : Int) * (δ.den : Int) + 1 := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hδden)
    omega
  have h3 : (m : Int) ≤ (m : Int) * δ.num := by
    have hm0 : (0 : Int) ≤ (m : Int) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ δ.num by omega) hm0
    omega
  have h4 : (m : Int) * δ.num ≤ (m : Int) * δ.num * (B.den : Int) := by
    have hmn0 : (0 : Int) ≤ (m : Int) * δ.num := Int.mul_nonneg (by omega) (Int.le_of_lt hδ0)
    have hmul := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ (B.den : Int) by omega) hmn0
    omega
  have h5 : B.num * (((1 : Nat) : Int) * (δ.den : Int)) = B.num * (δ.den : Int) := by grind
  omega

theorem bernoulli_pow {c : Q} (hc : le one c) :
    ∀ n : Nat, le (add one (mul (ofNat n) (sub c one))) (pow c n)
  | 0 => le_of_eq (by unfold eq add mul ofNat pow; unfold one; simp)
  | n + 1 => by
    have hδ : le zero (sub c one) := sub_nonneg_of_le hc
    have ih := bernoulli_pow hc n
    have h1 := mul_le_mul_of_nonneg_left (le_trans zero_le_one hc) ih
    have h2 : le (add one (mul (ofNat (n + 1)) (sub c one)))
                 (mul c (add one (mul (ofNat n) (sub c one)))) := by
      have hsq : le zero (mul (ofNat n) (mul (sub c one) (sub c one))) :=
        mul_nonneg (zero_le_ofNat n) (mul_nonneg hδ hδ)
      have heq : eq (sub (mul c (add one (mul (ofNat n) (sub c one))))
                         (add one (mul (ofNat (n + 1)) (sub c one))))
                    (mul (ofNat n) (mul (sub c one) (sub c one))) := by
        unfold eq sub mul add ofNat one; simp only [natCast_mul]
        have hn : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
        rw [hn]; grind
      exact le_of_sub_nonneg (le_of_eq_right hsq (eq_symm heq))
    exact le_trans h2 h1

theorem exists_pow_gt {c B : Q} (hc : lt one c) : ∃ n : Nat, lt B (pow c n) := by
  have hδ : lt zero (sub c one) := sub_pos_of_lt hc
  rcases exists_nat_mul_gt (B := B) hδ with ⟨n, hn⟩
  refine ⟨n, lt_of_lt_of_le ?_ (bernoulli_pow (le_of_lt hc) n)⟩
  exact lt_trans hn (lt_of_eq_left (eq_symm (zero_add_eq _))
    (add_lt_add_of_lt_of_le zero_lt_one (le_refl _)))

end Q

-- ============================================================================
-- Section 2: Exact Operational `S4⁺` Stack Machine & GCD-Normalized Fast Path
-- ============================================================================

/-- Kernel of an `S4⁺` line: reachability `R[t; s]` or deterministic time `D[d]`. -/
inductive Kernel where
  | Reach (t s : Q)
  | Det (d : Q)

/-- Operational `S4⁺` proof line: stack of blocks `(a_i, b_i)` (head = top of stack,
    last = bottom Block 0) paired with a kernel. -/
structure Line where
  stk  : List (Q × Q)
  kern : Kernel

/-- Rules of the `S4⁺` system (`Split z`, `Elim g`, `ReEntry g`). -/
inductive S4Rule where
  | Split (z : Q)
  | Elim (g : Nat)
  | ReEntry (g : Nat)

/-- Canonical `S4⁺` start line `(e, e) (0, e) R[c + τ; e]` (head = top watch block). -/
def startLine (c τ e : Q) : Line :=
  { stk := [(Q.zero, e), (e, e)], kern := Kernel.Reach (Q.add c τ) e }

/-- Kernel exponent: `max(t, s)` for `R[t; s]` and `d` for `D[d]`. -/
def kernExp : Kernel → Q
  | Kernel.Reach t s => Q.max t s
  | Kernel.Det d => d

/-- Maximum of `acc` and all `(a, b)` exponents across a list of blocks. -/
def blockListMax (acc : Q) : List (Q × Q) → Q
  | [] => acc
  | (a, b) :: rest => blockListMax (Q.max (Q.max acc a) b) rest

/-- Overall exponent measure of a line: maximum of kernel exponent and all block exponents. -/
def lineMeasure (line : Line) : Q :=
  blockListMax (kernExp line.kern) line.stk

/-- Acceptance predicate of `S4⁺`: at most `k` blocks remain and all exponents are `< 1`. -/
def isAccepted (k : Nat) (line : Line) : Prop :=
  line.stk.length ≤ k ∧ Q.lt (lineMeasure line) Q.one

/-- Exact one-step operational transition of `S4⁺` with input-tax parameter `θ`. -/
def s4Step (c τ e θ : Q) (k : Nat) (line : Line) : S4Rule → Option Line
  | S4Rule.Split z =>
      match line.kern, line.stk with
      | Kernel.Reach t s, (a, b) :: rest =>
          if Q.lt Q.zero z ∧ Q.lt z t then
            let zs := Q.add z s
            some { stk := (Q.zero, Q.max b s) :: (Q.max a zs, Q.max b zs) :: rest,
                   kern := Kernel.Reach (Q.sub t z) s }
          else none
      | _, _ => none
  | S4Rule.Elim g =>
      if 1 ≤ g ∧ g ≤ k ∧ g + 1 ≤ line.stk.length then
        let popped := line.stk.take g
        let rem := line.stk.drop g
        match rem with
        | (_, below) :: _ =>
            let m := blockListMax (Q.max (kernExp line.kern) below) popped
            some { stk := rem, kern := Kernel.Det (Q.mul c m) }
        | [] => none
      else none
  | S4Rule.ReEntry g =>
      if 1 ≤ g ∧ g ≤ k ∧ g + 1 ≤ line.stk.length then
        let popped := line.stk.take g
        let rem := line.stk.drop g
        match rem with
        | (a0, below) :: rest =>
            let m := blockListMax (Q.max (kernExp line.kern) below) popped
            let s2 := Q.mul m e
            some { stk := (Q.zero, Q.max below s2) :: (Q.max a0 s2, Q.max below s2) :: rest,
                   kern := Kernel.Reach (Q.add (Q.mul (Q.add c τ) m) (Q.mul θ below)) s2 }
        | [] => none
      else none

/-- Execute a finite list of `S4⁺` rules sequentially. -/
def s4Exec (c τ e θ : Q) (k : Nat) (line : Line) : List S4Rule → Option Line
  | [] => some line
  | r :: rs =>
      match s4Step c τ e θ k line r with
      | none => none
      | some line' => s4Exec c τ e θ k line' rs

/-- True iff `rules` executes legally from `startLine c τ e` and ends at an accepted line. -/
def s4Accepted (c τ e θ : Q) (k : Nat) (rules : List S4Rule) : Prop :=
  ∃ finalLine, s4Exec c τ e θ k (startLine c τ e) rules = some finalLine ∧ isAccepted k finalLine

theorem blockListMax_ge_acc (acc : Q) (l : List (Q × Q)) : Q.le acc (blockListMax acc l) := by
  induction l generalizing acc with
  | nil => exact Q.le_refl acc
  | cons p rest ih =>
    exact Q.le_trans (Q.le_trans (Q.le_max_left acc p.1) (Q.le_max_left _ p.2)) (ih _)

theorem blockListMax_ge_mem {acc : Q} {l : List (Q × Q)} {p : Q × Q} (hp : p ∈ l) :
    Q.le p.1 (blockListMax acc l) ∧ Q.le p.2 (blockListMax acc l) := by
  induction l generalizing acc with
  | nil => cases hp
  | cons q rest ih =>
    cases hp with
    | head =>
      exact ⟨Q.le_trans (Q.le_trans (Q.le_max_right acc p.1) (Q.le_max_left _ p.2)) (blockListMax_ge_acc _ _),
             Q.le_trans (Q.le_max_right _ p.2) (blockListMax_ge_acc _ _)⟩
    | tail _ h => exact ih h

theorem blockListMax_le {acc B : Q} {l : List (Q × Q)} (hacc : Q.le acc B)
    (hl : ∀ p ∈ l, Q.le p.1 B ∧ Q.le p.2 B) : Q.le (blockListMax acc l) B := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons p rest ih =>
    have hp := hl p (by simp)
    exact ih (Q.max_le (Q.max_le hacc hp.1) hp.2) (fun q hq => hl q (List.mem_cons_of_mem p hq))

theorem blockListMax_mono {a1 a2 : Q} {l : List (Q × Q)} (h : Q.le a1 a2) :
    Q.le (blockListMax a1 l) (blockListMax a2 l) := by
  induction l generalizing a1 a2 with
  | nil => exact h
  | cons p rest ih =>
    exact ih (Q.max_le_max (Q.max_le_max h (Q.le_refl p.1)) (Q.le_refl p.2))

theorem blockListMax_append (acc : Q) (l1 l2 : List (Q × Q)) :
    blockListMax acc (l1 ++ l2) = blockListMax (blockListMax acc l1) l2 := by
  induction l1 generalizing acc with
  | nil => rfl
  | cons p rest ih => exact ih _

theorem s4Exec_append {c τ e θ : Q} {k : Nat} {l0 l1 l2 : Line} {r1 r2 : List S4Rule}
    (h1 : s4Exec c τ e θ k l0 r1 = some l1) (h2 : s4Exec c τ e θ k l1 r2 = some l2) :
    s4Exec c τ e θ k l0 (r1 ++ r2) = some l2 := by
  induction r1 generalizing l0 with
  | nil => simp [s4Exec] at h1; subst h1; exact h2
  | cons r rs ih =>
    simp only [List.cons_append, s4Exec] at h1 ⊢
    cases hs : s4Step c τ e θ k l0 r with
    | none => rw [hs] at h1; cases h1
    | some lm => rw [hs] at h1; exact ih h1

theorem s4Exec_append_inv {c τ e θ : Q} {k : Nat} {l0 l2 : Line} {r1 r2 : List S4Rule}
    (h : s4Exec c τ e θ k l0 (r1 ++ r2) = some l2) :
    ∃ l1, s4Exec c τ e θ k l0 r1 = some l1 ∧ s4Exec c τ e θ k l1 r2 = some l2 := by
  induction r1 generalizing l0 with
  | nil => exact ⟨l0, rfl, h⟩
  | cons r rs ih =>
    simp only [List.cons_append, s4Exec] at h ⊢
    cases hs : s4Step c τ e θ k l0 r with
    | none => rw [hs] at h; cases h
    | some lm => rw [hs] at h; exact ih h

/-- Non-negativity invariant for `S4⁺` lines. -/
def LineNonneg (line : Line) : Prop :=
  (∀ p ∈ line.stk, Q.le Q.zero p.1 ∧ Q.le Q.zero p.2) ∧
  (match line.kern with
   | Kernel.Reach t s => Q.le Q.zero t ∧ Q.le Q.zero s
   | Kernel.Det d => Q.le Q.zero d)

theorem kernExp_nonneg {line : Line} (h : LineNonneg line) : Q.le Q.zero (kernExp line.kern) := by
  cases hk : line.kern with
  | Reach t s =>
    have h2 := h.2; rw [hk] at h2
    exact Q.le_trans h2.1 (Q.le_max_left t s)
  | Det d =>
    have h2 := h.2; rw [hk] at h2; exact h2

theorem startLine_nonneg {c τ e : Q} (hc : Q.le Q.zero c) (hτ : Q.le Q.zero τ) (he : Q.le Q.zero e) :
    LineNonneg (startLine c τ e) := by
  refine ⟨?_, Q.add_nonneg hc hτ, he⟩
  intro p hp
  simp only [startLine, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨Q.le_refl Q.zero, he⟩
  · exact ⟨he, he⟩

theorem s4Step_nonneg {c τ e θ : Q} {k : Nat} {line line' : Line} {r : S4Rule}
    (hc : Q.le Q.zero c) (hτ : Q.le Q.zero τ) (he : Q.le Q.zero e) (hθ : Q.le Q.zero θ)
    (hnn : LineNonneg line) (hstep : s4Step c τ e θ k line r = some line') : LineNonneg line' := by
  cases r with
  | Split z =>
    simp only [s4Step] at hstep
    cases hk : line.kern with
    | Det _ => rw [hk] at hstep; cases hstep
    | Reach t s =>
      rw [hk] at hstep
      cases hs : line.stk with
      | nil => rw [hs] at hstep; cases hstep
      | cons hd tl =>
        rw [hs] at hstep; dsimp only at hstep
        split at hstep
        · rename_i hcond
          injection hstep with heq; subst heq
          have hk2 := hnn.2; rw [hk] at hk2
          have hhd := hnn.1 hd (by rw [hs]; simp)
          have hzs : Q.le Q.zero (Q.add z s) := Q.add_nonneg (Q.le_of_lt hcond.1) hk2.2
          refine ⟨?_, Q.sub_nonneg_of_le (Q.le_of_lt hcond.2), hk2.2⟩
          intro p hp
          cases hp with
          | head => exact ⟨Q.le_refl Q.zero, Q.le_trans hhd.2 (Q.le_max_left _ _)⟩
          | tail _ hp2 =>
            cases hp2 with
            | head => exact ⟨Q.le_trans hhd.1 (Q.le_max_left _ _), Q.le_trans hhd.2 (Q.le_max_left _ _)⟩
            | tail _ hp3 => exact hnn.1 p (by rw [hs]; exact List.mem_cons_of_mem hd hp3)
        · cases hstep
  | Elim g =>
    simp only [s4Step] at hstep
    split at hstep
    · cases hrem : line.stk.drop g with
      | nil => rw [hrem] at hstep; cases hstep
      | cons hd tl =>
        rw [hrem] at hstep; injection hstep with heq; subst heq
        have hm0 : Q.le Q.zero (blockListMax (Q.max (kernExp line.kern) hd.2) (line.stk.take g)) :=
          Q.le_trans (Q.le_trans (kernExp_nonneg hnn) (Q.le_max_left _ _)) (blockListMax_ge_acc _ _)
        refine ⟨?_, Q.mul_nonneg hc hm0⟩
        intro p hp
        exact hnn.1 p (List.mem_of_mem_drop (by rw [hrem]; exact hp))
    · cases hstep
  | ReEntry g =>
    simp only [s4Step] at hstep
    split at hstep
    · cases hrem : line.stk.drop g with
      | nil => rw [hrem] at hstep; cases hstep
      | cons hd tl =>
        rw [hrem] at hstep; injection hstep with heq; subst heq
        have hhd := hnn.1 hd (List.mem_of_mem_drop (by rw [hrem]; simp))
        have hm0 : Q.le Q.zero (blockListMax (Q.max (kernExp line.kern) hd.2) (line.stk.take g)) :=
          Q.le_trans (Q.le_trans (kernExp_nonneg hnn) (Q.le_max_left _ _)) (blockListMax_ge_acc _ _)
        have hs2 : Q.le Q.zero (Q.mul _ e) := Q.mul_nonneg hm0 he
        refine ⟨?_, Q.add_nonneg (Q.mul_nonneg (Q.add_nonneg hc hτ) hm0) (Q.mul_nonneg hθ hhd.2), hs2⟩
        intro p hp
        cases hp with
        | head => exact ⟨Q.le_refl Q.zero, Q.le_trans hhd.2 (Q.le_max_left _ _)⟩
        | tail _ hp2 =>
          cases hp2 with
          | head => exact ⟨Q.le_trans hhd.1 (Q.le_max_left _ _), Q.le_trans hhd.2 (Q.le_max_left _ _)⟩
          | tail _ hp3 =>
            exact hnn.1 p (List.mem_of_mem_drop (by rw [hrem]; exact List.mem_cons_of_mem hd hp3))
    · cases hstep

theorem s4Exec_nonneg {c τ e θ : Q} {k : Nat} {line line' : Line} {rules : List S4Rule}
    (hc : Q.le Q.zero c) (hτ : Q.le Q.zero τ) (he : Q.le Q.zero e) (hθ : Q.le Q.zero θ)
    (hnn : LineNonneg line) (hex : s4Exec c τ e θ k line rules = some line') : LineNonneg line' := by
  induction rules generalizing line with
  | nil => simp [s4Exec] at hex; subst hex; exact hnn
  | cons r rs ih =>
    simp only [s4Exec] at hex
    cases hs : s4Step c τ e θ k line r with
    | none => rw [hs] at hex; cases hex
    | some lm => rw [hs] at hex; exact ih (s4Step_nonneg hc hτ he hθ hnn hs) hex

/-- Pointwise rational equivalence on stacks, kernels, and lines for GCD-normalized fast execution. -/
inductive StackEq : List (Q × Q) → List (Q × Q) → Prop where
  | nil : StackEq [] []
  | cons {a1 b1 a2 b2 : Q} {r1 r2 : List (Q × Q)} :
      Q.eq a1 a2 → Q.eq b1 b2 → StackEq r1 r2 → StackEq ((a1, b1) :: r1) ((a2, b2) :: r2)

inductive KernelEq : Kernel → Kernel → Prop where
  | reach {t1 s1 t2 s2 : Q} : Q.eq t1 t2 → Q.eq s1 s2 → KernelEq (Kernel.Reach t1 s1) (Kernel.Reach t2 s2)
  | det {d1 d2 : Q} : Q.eq d1 d2 → KernelEq (Kernel.Det d1) (Kernel.Det d2)

structure LineEq (l1 l2 : Line) : Prop where
  stk  : StackEq l1.stk l2.stk
  kern : KernelEq l1.kern l2.kern

theorem stackEq_refl : ∀ s : List (Q × Q), StackEq s s
  | [] => StackEq.nil
  | _ :: rest => StackEq.cons (Q.eq_refl _) (Q.eq_refl _) (stackEq_refl rest)

theorem kernelEq_refl : ∀ k : Kernel, KernelEq k k
  | Kernel.Reach _ _ => KernelEq.reach (Q.eq_refl _) (Q.eq_refl _)
  | Kernel.Det _ => KernelEq.det (Q.eq_refl _)

theorem stackEq_length {s1 s2 : List (Q × Q)} (h : StackEq s1 s2) : s1.length = s2.length := by
  induction h with | nil => rfl | cons _ _ _ ih => simp [ih]

theorem stackEq_take {s1 s2 : List (Q × Q)} (h : StackEq s1 s2) : ∀ g, StackEq (s1.take g) (s2.take g) := by
  induction h with
  | nil => intro g; simp [StackEq.nil]
  | cons ha hb _ ih => intro g; cases g with | zero => exact StackEq.nil | succ g' => exact StackEq.cons ha hb (ih g')

theorem stackEq_drop {s1 s2 : List (Q × Q)} (h : StackEq s1 s2) : ∀ g, StackEq (s1.drop g) (s2.drop g) := by
  induction h with
  | nil => intro g; simp [StackEq.nil]
  | cons ha hb hr ih => intro g; cases g with | zero => exact StackEq.cons ha hb hr | succ g' => exact ih g'

theorem stackEq_blockListMax {a1 a2 : Q} {l1 l2 : List (Q × Q)} (ha : Q.eq a1 a2) (hl : StackEq l1 l2) :
    Q.eq (blockListMax a1 l1) (blockListMax a2 l2) := by
  induction hl generalizing a1 a2 with
  | nil => exact ha
  | cons ha' hb' _ ih => exact ih (Q.max_eq_max (Q.max_eq_max ha ha') hb')

theorem kernelEq_exp {k1 k2 : Kernel} (h : KernelEq k1 k2) : Q.eq (kernExp k1) (kernExp k2) := by
  cases h with
  | reach ht hs => exact Q.max_eq_max ht hs
  | det hd => exact hd

/-- GCD-normalized fast mirror of `s4Step` (identical rational semantics up to `Q.norm`). -/
def s4StepFast (c τ e θ : Q) (k : Nat) (line : Line) : S4Rule → Option Line
  | S4Rule.Split z =>
      match line.kern, line.stk with
      | Kernel.Reach t s, (a, b) :: rest =>
          if Q.lt Q.zero z ∧ Q.lt z t then
            let zs := Q.norm (Q.add z s)
            some { stk := (Q.zero, Q.norm (Q.max b s)) ::
                          (Q.norm (Q.max a zs), Q.norm (Q.max b zs)) :: rest,
                   kern := Kernel.Reach (Q.norm (Q.sub t z)) s }
          else none
      | _, _ => none
  | S4Rule.Elim g =>
      if 1 ≤ g ∧ g ≤ k ∧ g + 1 ≤ line.stk.length then
        let popped := line.stk.take g
        let rem := line.stk.drop g
        match rem with
        | (_, below) :: _ =>
            let m := blockListMax (Q.max (kernExp line.kern) below) popped
            some { stk := rem, kern := Kernel.Det (Q.norm (Q.mul c m)) }
        | [] => none
      else none
  | S4Rule.ReEntry g =>
      if 1 ≤ g ∧ g ≤ k ∧ g + 1 ≤ line.stk.length then
        let popped := line.stk.take g
        let rem := line.stk.drop g
        match rem with
        | (a0, below) :: rest =>
            let m := blockListMax (Q.max (kernExp line.kern) below) popped
            let s2 := Q.norm (Q.mul m e)
            some { stk := (Q.zero, Q.norm (Q.max below s2)) ::
                          (Q.norm (Q.max a0 s2), Q.norm (Q.max below s2)) :: rest,
                   kern := Kernel.Reach (Q.norm (Q.add (Q.mul (Q.add c τ) m) (Q.mul θ below))) s2 }
        | [] => none
      else none

def s4ExecFast (c τ e θ : Q) (k : Nat) (line : Line) : List S4Rule → Option Line
  | [] => some line
  | r :: rs =>
      match s4StepFast c τ e θ k line r with
      | none => none
      | some line' => s4ExecFast c τ e θ k line' rs

def s4AcceptedFast (c τ e θ : Q) (k : Nat) (rules : List S4Rule) : Bool :=
  match s4ExecFast c τ e θ k (startLine c τ e) rules with
  | some finalLine => decide (finalLine.stk.length ≤ k ∧ Q.lt (lineMeasure finalLine) Q.one)
  | none => false

theorem s4Step_eq_fast {c τ e θ : Q} {k : Nat} {l1 l2 : Line} {r : S4Rule}
    (hl : LineEq l1 l2) :
    match s4Step c τ e θ k l1 r, s4StepFast c τ e θ k l2 r with
    | some l1', some l2' => LineEq l1' l2'
    | none, none => True
    | _, _ => False := by
  rcases l1 with ⟨s1, k1⟩
  rcases l2 with ⟨s2, k2⟩
  rcases hl with ⟨hstk, hkern⟩
  dsimp only at hstk hkern
  cases r with
  | Split z =>
    simp only [s4Step, s4StepFast]
    cases hkern with
    | det _ => trivial
    | @reach t1 s1' t2 s2' ht hs =>
      cases hstk with
      | nil => trivial
      | cons ha hb hrest =>
        dsimp only
        have hiff : (Q.lt Q.zero z ∧ Q.lt z t1) ↔ (Q.lt Q.zero z ∧ Q.lt z t2) :=
          ⟨fun ⟨h1, h2⟩ => ⟨h1, Q.lt_of_eq_right h2 ht⟩,
           fun ⟨h1, h2⟩ => ⟨h1, Q.lt_of_eq_right h2 (Q.eq_symm ht)⟩⟩
        by_cases hc1 : Q.lt Q.zero z ∧ Q.lt z t1
        · have hc2 := hiff.mp hc1
          simp only [hc1, hc2, and_self, ite_true]
          have hzs : Q.eq (Q.add z s1') (Q.norm (Q.add z s2')) :=
            Q.eq_trans (Q.add_eq_add (Q.eq_refl z) hs) (Q.eq_symm (Q.norm_eq _))
          exact ⟨StackEq.cons (Q.eq_refl Q.zero)
                   (Q.eq_trans (Q.max_eq_max hb hs) (Q.eq_symm (Q.norm_eq _)))
                   (StackEq.cons (Q.eq_trans (Q.max_eq_max ha hzs) (Q.eq_symm (Q.norm_eq _)))
                     (Q.eq_trans (Q.max_eq_max hb hzs) (Q.eq_symm (Q.norm_eq _))) hrest),
                 KernelEq.reach (Q.eq_trans (Q.sub_eq_sub ht (Q.eq_refl z)) (Q.eq_symm (Q.norm_eq _))) hs⟩
        · have hc2 : ¬ (Q.lt Q.zero z ∧ Q.lt z t2) := fun h => hc1 (hiff.mpr h)
          simp only [hc1, hc2, ite_false]
  | Elim g =>
    simp only [s4Step, s4StepFast]
    have hlen := stackEq_length hstk
    by_cases hc1 : 1 ≤ g ∧ g ≤ k ∧ g + 1 ≤ s1.length
    · have hc2 : 1 ≤ g ∧ g ≤ k ∧ g + 1 ≤ s2.length := by omega
      simp only [hc1, hc2, and_self, ite_true]
      have hdrop := stackEq_drop hstk g
      cases h1 : s1.drop g <;> cases h2 : s2.drop g <;> rw [h1, h2] at hdrop
      · trivial
      · cases hdrop
      · cases hdrop
      · cases hdrop with
        | cons ha hb hrest =>
          have hm := stackEq_blockListMax (Q.max_eq_max (kernelEq_exp hkern) hb) (stackEq_take hstk g)
          exact ⟨StackEq.cons ha hb hrest,
                 KernelEq.det (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl c) hm) (Q.eq_symm (Q.norm_eq _)))⟩
    · have hc2 : ¬ (1 ≤ g ∧ g ≤ k ∧ g + 1 ≤ s2.length) := by omega
      simp only [hc1, hc2, ite_false]
  | ReEntry g =>
    simp only [s4Step, s4StepFast]
    have hlen := stackEq_length hstk
    by_cases hc1 : 1 ≤ g ∧ g ≤ k ∧ g + 1 ≤ s1.length
    · have hc2 : 1 ≤ g ∧ g ≤ k ∧ g + 1 ≤ s2.length := by omega
      simp only [hc1, hc2, and_self, ite_true]
      have hdrop := stackEq_drop hstk g
      cases h1 : s1.drop g <;> cases h2 : s2.drop g <;> rw [h1, h2] at hdrop
      · trivial
      · cases hdrop
      · cases hdrop
      · cases hdrop with
        | cons ha hb hrest =>
          have hm := stackEq_blockListMax (Q.max_eq_max (kernelEq_exp hkern) hb) (stackEq_take hstk g)
          have hs2 : Q.eq (Q.mul _ e) (Q.norm (Q.mul _ e)) :=
            Q.eq_trans (Q.mul_eq_mul hm (Q.eq_refl e)) (Q.eq_symm (Q.norm_eq _))
          have ht2 : Q.eq (Q.add (Q.mul (Q.add c τ) _) (Q.mul θ _))
                          (Q.norm (Q.add (Q.mul (Q.add c τ) _) (Q.mul θ _))) :=
            Q.eq_trans (Q.add_eq_add (Q.mul_eq_mul (Q.eq_refl _) hm) (Q.mul_eq_mul (Q.eq_refl θ) hb))
              (Q.eq_symm (Q.norm_eq _))
          exact ⟨StackEq.cons (Q.eq_refl Q.zero)
                   (Q.eq_trans (Q.max_eq_max hb hs2) (Q.eq_symm (Q.norm_eq _)))
                   (StackEq.cons (Q.eq_trans (Q.max_eq_max ha hs2) (Q.eq_symm (Q.norm_eq _)))
                     (Q.eq_trans (Q.max_eq_max hb hs2) (Q.eq_symm (Q.norm_eq _))) hrest),
                 KernelEq.reach ht2 hs2⟩
    · have hc2 : ¬ (1 ≤ g ∧ g ≤ k ∧ g + 1 ≤ s2.length) := by omega
      simp only [hc1, hc2, ite_false]

theorem s4Exec_eq_fast {c τ e θ : Q} {k : Nat} (rules : List S4Rule) :
    ∀ {l1 l2 : Line}, LineEq l1 l2 →
      match s4Exec c τ e θ k l1 rules, s4ExecFast c τ e θ k l2 rules with
      | some l1', some l2' => LineEq l1' l2'
      | none, none => True
      | _, _ => False := by
  induction rules with
  | nil => intro _ _ hl; exact hl
  | cons r rs ih =>
    intro l1 l2 hl
    simp only [s4Exec, s4ExecFast]
    have hstep := s4Step_eq_fast (c := c) (τ := τ) (e := e) (θ := θ) (k := k) (r := r) hl
    cases h1 : s4Step c τ e θ k l1 r <;> cases h2 : s4StepFast c τ e θ k l2 r <;>
      rw [h1, h2] at hstep
    · trivial
    · exact False.elim hstep
    · exact False.elim hstep
    · exact ih hstep

theorem s4Accepted_of_fast {c τ e θ : Q} {k : Nat} {rules : List S4Rule}
    (h : s4AcceptedFast c τ e θ k rules = true) : s4Accepted c τ e θ k rules := by
  unfold s4AcceptedFast at h
  have hbis := s4Exec_eq_fast (c := c) (τ := τ) (e := e) (θ := θ) (k := k) rules
    (l1 := startLine c τ e) (l2 := startLine c τ e) ⟨stackEq_refl _, kernelEq_refl _⟩
  cases hf : s4ExecFast c τ e θ k (startLine c τ e) rules with
  | none => rw [hf] at h; cases h
  | some lf =>
    rw [hf] at h hbis
    cases hs : s4Exec c τ e θ k (startLine c τ e) rules with
    | none => rw [hs] at hbis; exact False.elim hbis
    | some ls =>
      rw [hs] at hbis
      have ⟨hlen_f, hmeas_f⟩ := of_decide_eq_true h
      have hlen_eq := stackEq_length hbis.stk
      have hmeas_eq := stackEq_blockListMax (kernelEq_exp hbis.kern) hbis.stk
      exact ⟨ls, hs, by omega, Q.lt_of_eq_left hmeas_eq hmeas_f⟩

theorem stackEq_symm {s1 s2 : List (Q × Q)} (h : StackEq s1 s2) : StackEq s2 s1 := by
  induction h with
  | nil => exact StackEq.nil
  | cons ha hb _ ih => exact StackEq.cons (Q.eq_symm ha) (Q.eq_symm hb) ih

theorem stackEq_trans {s1 s2 s3 : List (Q × Q)} (h1 : StackEq s1 s2) (h2 : StackEq s2 s3) : StackEq s1 s3 := by
  induction h1 generalizing s3 with
  | nil => exact h2
  | cons ha hb _ ih =>
    cases h2 with
    | cons ha2 hb2 hrest2 => exact StackEq.cons (Q.eq_trans ha ha2) (Q.eq_trans hb hb2) (ih hrest2)

theorem kernelEq_symm {k1 k2 : Kernel} (h : KernelEq k1 k2) : KernelEq k2 k1 := by
  cases h with
  | reach ht hs => exact KernelEq.reach (Q.eq_symm ht) (Q.eq_symm hs)
  | det hd => exact KernelEq.det (Q.eq_symm hd)

theorem kernelEq_trans {k1 k2 k3 : Kernel} (h1 : KernelEq k1 k2) (h2 : KernelEq k2 k3) : KernelEq k1 k3 := by
  cases h1 with
  | reach ht1 hs1 =>
    cases h2 with
    | reach ht2 hs2 => exact KernelEq.reach (Q.eq_trans ht1 ht2) (Q.eq_trans hs1 hs2)
  | det hd1 =>
    cases h2 with
    | det hd2 => exact KernelEq.det (Q.eq_trans hd1 hd2)

theorem lineEq_symm {l1 l2 : Line} (h : LineEq l1 l2) : LineEq l2 l1 :=
  ⟨stackEq_symm h.stk, kernelEq_symm h.kern⟩

theorem lineEq_trans {l1 l2 l3 : Line} (h1 : LineEq l1 l2) (h2 : LineEq l2 l3) : LineEq l1 l3 :=
  ⟨stackEq_trans h1.stk h2.stk, kernelEq_trans h1.kern h2.kern⟩

theorem s4Exec_cong {c τ e θ : Q} {k : Nat} {l1 l2 l2' : Line} {rules : List S4Rule}
    (hl : LineEq l1 l2) (h2 : s4Exec c τ e θ k l2 rules = some l2') :
    ∃ l1', s4Exec c τ e θ k l1 rules = some l1' ∧ LineEq l1' l2' := by
  have hb1 := s4Exec_eq_fast (c := c) (τ := τ) (e := e) (θ := θ) (k := k) rules hl
  have hb2 := s4Exec_eq_fast (c := c) (τ := τ) (e := e) (θ := θ) (k := k) rules
    (l1 := l2) (l2 := l2) ⟨stackEq_refl _, kernelEq_refl _⟩
  rw [h2] at hb2
  cases hf : s4ExecFast c τ e θ k l2 rules with
  | none => rw [hf] at hb2; exact False.elim hb2
  | some lf =>
    rw [hf] at hb1 hb2
    cases h1 : s4Exec c τ e θ k l1 rules with
    | none => rw [h1] at hb1; exact False.elim hb1
    | some l1' =>
      rw [h1] at hb1
      exact ⟨l1', rfl, lineEq_trans hb1 (lineEq_symm hb2)⟩

theorem isAccepted_of_lineEq {k : Nat} {l1 l2 : Line} (hl : LineEq l1 l2) (h : isAccepted k l2) :
    isAccepted k l1 := by
  have hlen := stackEq_length hl.stk
  have hmeas := stackEq_blockListMax (kernelEq_exp hl.kern) hl.stk
  have hk2 := h.1
  exact ⟨by omega, Q.lt_of_eq_left hmeas h.2⟩

-- ============================================================================
-- Section 3: Flagship Theorem 1 -- Paper 11 Theorem 3.9 (All-k Exact Ceiling)
-- ============================================================================

/-- Multi-block potential `μ_s` of Paper 11 Theorem 3.9:
    `(c - 1) / (k + (s - 1)(c - 1))` when `c < k + 1`, and `1 / s` when `c ≥ k + 1`. -/
def muPot (c : Q) (k s : Nat) : Q :=
  if Q.lt c (Q.ofNat (k + 1)) then
    Q.div (Q.sub c Q.one) (Q.add (Q.ofNat k) (Q.mul (Q.ofNat (s - 1)) (Q.sub c Q.one)))
  else
    Q.div Q.one (Q.ofNat s)

private theorem muPot_den_pos {c : Q} {k s : Nat} (hk : 1 ≤ k) (hc1 : Q.lt Q.one c) :
    Q.lt Q.zero (Q.add (Q.ofNat k) (Q.mul (Q.ofNat (s - 1)) (Q.sub c Q.one))) :=
  Q.add_pos_of_pos_of_nonneg (Q.zero_lt_ofNat (by omega))
    (Q.mul_nonneg (Q.zero_le_ofNat _) (Q.le_of_lt (Q.sub_pos_of_lt hc1)))

/-- **(I0)** Positivity, upper bound `≤ 1`, and monotonicity in `s` for `muPot`. -/
theorem muPot_I0 {c : Q} {k : Nat} (hk : 1 ≤ k) (hc1 : Q.lt Q.one c) :
    (∀ s, 1 ≤ s → Q.lt Q.zero (muPot c k s) ∧ Q.le (muPot c k s) Q.one) ∧
    (∀ s1 s2, 1 ≤ s1 → s1 ≤ s2 → Q.le (muPot c k s2) (muPot c k s1)) := by
  have hcm1 : Q.lt Q.zero (Q.sub c Q.one) := Q.sub_pos_of_lt hc1
  constructor
  · intro s hs
    unfold muPot; split
    · rename_i hlt
      have hden := muPot_den_pos hk hc1 (s := s)
      refine ⟨Q.div_pos hcm1 hden, ?_⟩
      rw [Q.div_le_iff hden]
      have h1 : Q.le (Q.sub c Q.one) (Q.ofNat k) := by
        have hsub : Q.eq (Q.sub (Q.ofNat (k + 1)) Q.one) (Q.ofNat k) := by
          unfold Q.eq Q.sub Q.ofNat Q.one; simp
        exact Q.le_of_eq_right (Q.le_of_lt (by
          have := Q.sub_pos_of_lt hlt
          have hstep : Q.eq (Q.sub (Q.ofNat (k + 1)) c) (Q.sub (Q.sub (Q.ofNat (k + 1)) Q.one) (Q.sub c Q.one)) := by
            unfold Q.eq Q.sub Q.ofNat Q.one; simp; grind
          exact Q.lt_of_sub_pos (Q.lt_of_eq_right this hstep))) hsub
      have h2 : Q.le (Q.ofNat k) (Q.add (Q.ofNat k) (Q.mul (Q.ofNat (s - 1)) (Q.sub c Q.one))) :=
        Q.le_of_eq_left (Q.eq_symm (Q.add_zero_eq _))
          (Q.add_le_add (Q.le_refl _) (Q.mul_nonneg (Q.zero_le_ofNat _) (Q.le_of_lt hcm1)))
      exact Q.le_of_eq_right (Q.le_trans h1 h2) (Q.eq_symm (Q.one_mul_eq _))
    · have hspos : Q.lt Q.zero (Q.ofNat s) := Q.zero_lt_ofNat (by omega)
      refine ⟨Q.div_pos Q.zero_lt_one hspos, ?_⟩
      rw [Q.div_le_iff hspos]
      exact Q.le_of_eq_right (by unfold Q.le Q.one Q.ofNat; dsimp; omega) (Q.eq_symm (Q.one_mul_eq _))
  · intro s1 s2 hs1 hs12
    unfold muPot; split
    · apply Q.div_le_div_of_pos_left (Q.le_of_lt hcm1) (muPot_den_pos hk hc1)
      apply Q.add_le_add (Q.le_refl _)
      apply Q.mul_le_mul_of_nonneg_right (Q.le_of_lt hcm1)
      unfold Q.le Q.ofNat; dsimp; omega
    · apply Q.div_le_div_of_pos_left Q.zero_le_one (Q.zero_lt_ofNat (by omega))
      unfold Q.le Q.ofNat; dsimp; omega

/-- General rational identity: `(x / D) / (1 + x / D) = x / (D + x)` for `x > 0, D > 0`. -/
theorem div_one_add_div_eq {x D : Q} (hx : Q.lt Q.zero x) (hD : Q.lt Q.zero D) :
    Q.eq (Q.div (Q.div x D) (Q.add Q.one (Q.div x D))) (Q.div x (Q.add D x)) := by
  have hDx : Q.lt Q.zero (Q.add D x) := Q.add_pos_of_pos_of_nonneg hD (Q.le_of_lt hx)
  have h1p : Q.lt Q.zero (Q.add Q.one (Q.div x D)) :=
    Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.le_of_lt (Q.div_pos hx hD))
  have hsum : Q.eq (Q.add Q.one (Q.div x D)) (Q.div (Q.add D x) D) := by
    apply Q.le_antisymm_eq
    · rw [Q.le_div_iff hD]
      exact Q.le_of_eq (Q.eq_trans (Q.right_distrib_eq _ _ _)
        (Q.add_eq_add (Q.one_mul_eq D) (Q.div_mul_cancel hD)))
    · rw [Q.div_le_iff hD]
      exact Q.le_of_eq (Q.eq_symm (Q.eq_trans (Q.right_distrib_eq _ _ _)
        (Q.add_eq_add (Q.one_mul_eq D) (Q.div_mul_cancel hD))))
  have hmul : Q.eq (Q.mul (Q.div x (Q.add D x)) (Q.add Q.one (Q.div x D))) (Q.div x D) := by
    have h1 := Q.mul_eq_mul (Q.eq_refl (Q.div x (Q.add D x))) hsum
    have h2 : Q.eq (Q.mul (Q.div x (Q.add D x)) (Q.div (Q.add D x) D)) (Q.div x D) := by
      apply Q.le_antisymm_eq
      · rw [Q.le_div_iff hD]
        exact Q.le_of_eq (Q.eq_trans (Q.mul_assoc_eq _ _ _)
          (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.div_mul_cancel hD)) (Q.div_mul_cancel hDx)))
      · rw [Q.div_le_iff hD]
        exact Q.le_of_eq (Q.eq_symm (Q.eq_trans (Q.mul_assoc_eq _ _ _)
          (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.div_mul_cancel hD)) (Q.div_mul_cancel hDx))))
    exact Q.eq_trans h1 h2
  apply Q.le_antisymm_eq
  · rw [Q.div_le_iff h1p]; exact Q.le_of_eq (Q.eq_symm hmul)
  · rw [Q.le_div_iff h1p]; exact Q.le_of_eq hmul

/-- **(I1, Join)** Exact identity `μ_s / (1 + μ_s) = μ_{s+1}` for all `s ≥ 1`. -/
theorem muPot_I1 {c : Q} {k s : Nat} (hk : 1 ≤ k) (hc1 : Q.lt Q.one c) (hs : 1 ≤ s) :
    Q.eq (Q.div (muPot c k s) (Q.add Q.one (muPot c k s))) (muPot c k (s + 1)) := by
  have hcm1 : Q.lt Q.zero (Q.sub c Q.one) := Q.sub_pos_of_lt hc1
  unfold muPot; split
  · have hden1 := muPot_den_pos hk hc1 (s := s)
    have hsum : Q.eq (Q.add (Q.add (Q.ofNat k) (Q.mul (Q.ofNat (s - 1)) (Q.sub c Q.one))) (Q.sub c Q.one))
                     (Q.add (Q.ofNat k) (Q.mul (Q.ofNat (s + 1 - 1)) (Q.sub c Q.one))) := by
      have hs' : ((s + 1 - 1 : Nat) : Int) = ((s - 1 : Nat) : Int) + 1 := by omega
      unfold Q.eq Q.add Q.mul Q.sub Q.ofNat Q.one
      have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
      simp only [hcm]; rw [hs']; grind
    exact Q.eq_trans (div_one_add_div_eq hcm1 hden1)
      (Q.div_eq_div (Q.add_pos_of_pos_of_nonneg hden1 (Q.le_of_lt hcm1)) (Q.eq_refl _) hsum)
  · have hs1 : Q.lt Q.zero (Q.ofNat s) := Q.zero_lt_ofNat (by omega)
    have hsum : Q.eq (Q.add (Q.ofNat s) Q.one) (Q.ofNat (s + 1)) := by
      unfold Q.eq Q.add Q.ofNat Q.one; simp
    exact Q.eq_trans (div_one_add_div_eq Q.zero_lt_one hs1)
      (Q.div_eq_div (Q.add_pos_of_pos_of_nonneg hs1 Q.zero_le_one) (Q.eq_refl Q.one) hsum)

/-- **(I2, Chain)** `c * μ_k / (1 + μ_k) ≥ μ_1` for all `k ≥ 1, c > 1`. -/
theorem muPot_I2 {c : Q} {k : Nat} (hk : 1 ≤ k) (hc1 : Q.lt Q.one c) :
    Q.le (muPot c k 1) (Q.div (Q.mul c (muPot c k k)) (Q.add Q.one (muPot c k k))) := by
  have hc0 : Q.lt Q.zero c := Q.lt_trans Q.zero_lt_one hc1
  have hcm1 : Q.lt Q.zero (Q.sub c Q.one) := Q.sub_pos_of_lt hc1
  have hμk := (muPot_I0 hk hc1).1 k hk |>.1
  have h1p : Q.lt Q.zero (Q.add Q.one (muPot c k k)) :=
    Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.le_of_lt hμk)
  have hfrac : Q.eq (Q.div (Q.mul c (muPot c k k)) (Q.add Q.one (muPot c k k)))
                    (Q.mul c (Q.div (muPot c k k) (Q.add Q.one (muPot c k k)))) :=
    Q.eq_symm (Q.mul_div_assoc_eq h1p)
  refine Q.le_of_eq_right ?_ (Q.eq_symm hfrac)
  unfold muPot; split
  · rename_i hlt
    have hD := muPot_den_pos hk hc1 (s := k)
    have hred := div_one_add_div_eq hcm1 hD
    have hsum : Q.eq (Q.add (Q.add (Q.ofNat k) (Q.mul (Q.ofNat (k - 1)) (Q.sub c Q.one))) (Q.sub c Q.one))
                     (Q.mul (Q.ofNat k) c) := by
      have hk1 : ((k - 1 : Nat) : Int) + 1 = (k : Int) := by omega
      unfold Q.eq Q.add Q.mul Q.sub Q.ofNat Q.one
      have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
      simp only [hcm]; grind
    have hD1 : Q.eq (Q.add (Q.ofNat k) (Q.mul (Q.ofNat (1 - 1)) (Q.sub c Q.one))) (Q.ofNat k) := by
      unfold Q.eq Q.add Q.mul Q.sub Q.ofNat Q.one; simp
    have hkc : Q.lt Q.zero (Q.mul (Q.ofNat k) c) := Q.mul_pos (Q.zero_lt_ofNat (by omega)) hc0
    have h1 : Q.eq (Q.mul c (Q.div (Q.sub c Q.one) (Q.mul (Q.ofNat k) c))) (Q.div (Q.sub c Q.one) (Q.ofNat k)) := by
      apply Q.le_antisymm_eq
      · rw [Q.le_div_iff (Q.zero_lt_ofNat (by omega))]
        exact Q.le_of_eq (Q.eq_trans (Q.mul_comm_eq _ _) (Q.eq_trans (Q.eq_symm (Q.mul_assoc_eq _ _ _))
          (Q.eq_trans (Q.mul_comm_eq _ _) (Q.div_mul_cancel hkc))))
      · rw [Q.div_le_iff (Q.zero_lt_ofNat (by omega))]
        exact Q.le_of_eq (Q.eq_symm (Q.eq_trans (Q.mul_comm_eq _ _) (Q.eq_trans (Q.eq_symm (Q.mul_assoc_eq _ _ _))
          (Q.eq_trans (Q.mul_comm_eq _ _) (Q.div_mul_cancel hkc)))))
    have h2 := Q.eq_trans (Q.mul_eq_mul (Q.eq_refl c) (Q.eq_trans hred (Q.div_eq_div
      (Q.add_pos_of_pos_of_nonneg hD (Q.le_of_lt hcm1)) (Q.eq_refl _) hsum))) h1
    exact Q.le_of_eq (Q.eq_trans (Q.div_eq_div (muPot_den_pos hk hc1) (Q.eq_refl _) hD1) (Q.eq_symm h2))
  · rename_i hge
    have hcge : Q.le (Q.ofNat (k + 1)) c := Q.le_of_not_lt hge
    have hkpos : Q.lt Q.zero (Q.ofNat k) := Q.zero_lt_ofNat (by omega)
    have hred := div_one_add_div_eq Q.zero_lt_one hkpos
    have hsum : Q.eq (Q.add (Q.ofNat k) Q.one) (Q.ofNat (k + 1)) := by
      unfold Q.eq Q.add Q.ofNat Q.one; simp
    have hk1pos : Q.lt Q.zero (Q.ofNat (k + 1)) := Q.zero_lt_ofNat (by omega)
    have h1 : Q.eq (Q.div Q.one (Q.ofNat 1)) Q.one := by unfold Q.eq Q.div Q.one Q.ofNat; decide
    have h2 : Q.eq (Q.mul c (Q.div (Q.div Q.one (Q.ofNat k)) (Q.add Q.one (Q.div Q.one (Q.ofNat k)))))
                   (Q.div c (Q.ofNat (k + 1))) :=
      Q.eq_trans (Q.mul_eq_mul (Q.eq_refl c) (Q.eq_trans hred
        (Q.div_eq_div (Q.add_pos_of_pos_of_nonneg hkpos Q.zero_le_one) (Q.eq_refl Q.one) hsum)))
        (Q.eq_trans (Q.mul_div_assoc_eq hk1pos) (Q.div_eq_div hk1pos (Q.mul_one_eq c) (Q.eq_refl _)))
    refine Q.le_of_eq_left h1 (Q.le_of_eq_right ?_ (Q.eq_symm h2))
    rw [Q.le_div_iff hk1pos]; exact Q.le_of_eq_left (Q.one_mul_eq _) hcge

/-- **(I3, Re-entry)** `(c + τ) * μ_k ≥ 1` whenever `(c + τ) * (c - 1) ≥ 1 + (k - 1) * c`. -/
theorem muPot_I3 {c τ : Q} {k : Nat} (hk : 1 ≤ k) (hc1 : Q.lt Q.one c) (hτ : Q.le Q.zero τ)
    (hcurve : Q.le (Q.add Q.one (Q.mul (Q.ofNat (k - 1)) c)) (Q.mul (Q.add c τ) (Q.sub c Q.one))) :
    Q.le Q.one (Q.mul (Q.add c τ) (muPot c k k)) := by
  unfold muPot; split
  · rename_i hlt
    have hD := muPot_den_pos hk hc1 (s := k)
    have hDeq : Q.eq (Q.add (Q.ofNat k) (Q.mul (Q.ofNat (k - 1)) (Q.sub c Q.one)))
                     (Q.add Q.one (Q.mul (Q.ofNat (k - 1)) c)) := by
      have hk1 : (k : Int) = 1 + ((k - 1 : Nat) : Int) := by omega
      unfold Q.eq Q.add Q.mul Q.sub Q.ofNat Q.one
      have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
      simp only [hcm]; rw [hk1]; grind
    refine Q.le_of_eq_right ?_ (Q.eq_symm (Q.mul_div_assoc_eq hD))
    rw [Q.le_div_iff hD]
    exact Q.le_of_eq_left (Q.eq_trans (Q.one_mul_eq _) hDeq) hcurve
  · rename_i hge
    have hcge : Q.le (Q.ofNat (k + 1)) c := Q.le_of_not_lt hge
    have hkpos : Q.lt Q.zero (Q.ofNat k) := Q.zero_lt_ofNat (by omega)
    refine Q.le_of_eq_right ?_ (Q.eq_symm (Q.mul_div_assoc_eq hkpos))
    rw [Q.le_div_iff hkpos]
    have h1 : Q.le (Q.ofNat k) (Q.ofNat (k + 1)) := by unfold Q.le Q.ofNat; dsimp; omega
    have h2 : Q.le c (Q.add c τ) := Q.le_of_eq_left (Q.eq_symm (Q.add_zero_eq c)) (Q.add_le_add (Q.le_refl c) hτ)
    exact Q.le_of_eq_left (Q.one_mul_eq _) (Q.le_trans (Q.le_trans h1 hcge)
      (Q.le_of_eq_right h2 (Q.eq_symm (Q.mul_one_eq _))))

/-- Fundamental split minimax inequality: for any `μ > 0`, `z`, `t`,
    `(μ / (1 + μ)) * t ≤ max z (μ * (t - z))`. -/
theorem split_minimax {μ z t : Q} (hμ : Q.lt Q.zero μ) :
    Q.le (Q.mul (Q.div μ (Q.add Q.one μ)) t) (Q.max z (Q.mul μ (Q.sub t z))) := by
  let M := Q.max z (Q.mul μ (Q.sub t z))
  have h1p : Q.lt Q.zero (Q.add Q.one μ) := Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.le_of_lt hμ)
  have h1 : Q.le (Q.mul μ z) (Q.mul μ M) := Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hμ) (Q.le_max_left _ _)
  have h2 : Q.le (Q.mul μ (Q.sub t z)) M := Q.le_max_right _ _
  have hsum : Q.le (Q.add (Q.mul μ (Q.sub t z)) (Q.mul μ z)) (Q.add M (Q.mul μ M)) := Q.add_le_add h2 h1
  have hL : Q.eq (Q.add (Q.mul μ (Q.sub t z)) (Q.mul μ z)) (Q.mul μ t) := by
    have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
    unfold Q.eq Q.add Q.mul Q.sub; simp only [hcm]; grind
  have hR : Q.eq (Q.add M (Q.mul μ M)) (Q.mul M (Q.add Q.one μ)) := by
    have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
    unfold Q.eq Q.add Q.mul Q.one; simp only [hcm]; grind
  have h3 : Q.le (Q.mul μ t) (Q.mul M (Q.add Q.one μ)) :=
    Q.le_of_eq_left (Q.eq_symm hL) (Q.le_of_eq_right hsum hR)
  have h4 : Q.le (Q.div (Q.mul μ t) (Q.add Q.one μ)) M := (Q.div_le_iff h1p).mpr h3
  have h5 : Q.eq (Q.mul (Q.div μ (Q.add Q.one μ)) t) (Q.div (Q.mul μ t) (Q.add Q.one μ)) :=
    Q.eq_trans (Q.mul_comm_eq _ t)
      (Q.eq_trans (Q.mul_div_assoc_eq h1p) (Q.div_eq_div h1p (Q.mul_comm_eq t μ) (Q.eq_refl _)))
  exact Q.le_of_eq_left h5 h4

/-- Value `m` observed by `Elim g` or `ReEntry g` on `line`. -/
def popValue (line : Line) (g : Nat) : Q :=
  match line.stk.drop g with
  | (_, below) :: _ => blockListMax (Q.max (kernExp line.kern) below) (line.stk.take g)
  | [] => Q.zero

theorem drop_append_self {α : Type} : ∀ (l1 l2 : List α), (l1 ++ l2).drop l1.length = l2
  | [], _ => rfl
  | _ :: tl, l2 => drop_append_self tl l2

theorem take_append_self {α : Type} : ∀ (l1 l2 : List α), (l1 ++ l2).take l1.length = l1
  | [], _ => rfl
  | hd :: tl, l2 => congrArg (hd :: ·) (take_append_self tl l2)

theorem drop_append_cons {α : Type} (top : List α) (x : α) (rest : List α) :
    (top ++ x :: rest).drop (top.length + 1) = rest := by
  induction top with
  | nil => rfl
  | cons _ tl ih => exact ih

theorem mem_take_of_append_cons {α : Type} (top : List α) (x : α) (rest : List α) {g : Nat}
    (hg : top.length + 1 ≤ g) : x ∈ (top ++ x :: rest).take g := by
  induction top generalizing g with
  | nil =>
    cases g with
    | zero => omega
    | succ g' => simp
  | cons hd tl ih =>
    cases g with
    | zero => simp at hg
    | succ g' =>
      simp only [List.cons_append, List.take_succ_cons, List.mem_cons]
      exact Or.inr (ih (by simp at hg; omega))

theorem popValue_ge_kern {line : Line} {g : Nat} (hg : g + 1 ≤ line.stk.length) :
    Q.le (kernExp line.kern) (popValue line g) := by
  unfold popValue
  cases hdrop : line.stk.drop g with
  | nil =>
    have hlen : (line.stk.drop g).length = line.stk.length - g := List.length_drop
    rw [hdrop] at hlen; simp at hlen; omega
  | cons p rest =>
    exact Q.le_trans (Q.le_max_left _ p.2) (blockListMax_ge_acc _ _)

theorem popValue_ge_below {line : Line} {g : Nat} {a below : Q} {rest : List (Q × Q)}
    (hdrop : line.stk.drop g = (a, below) :: rest) :
    Q.le below (popValue line g) := by
  unfold popValue; rw [hdrop]
  exact Q.le_trans (Q.le_max_right _ below) (blockListMax_ge_acc _ _)

theorem popValue_ge_mem_take {line : Line} {g : Nat} {p : Q × Q}
    (hg : g + 1 ≤ line.stk.length) (hp : p ∈ line.stk.take g) :
    Q.le p.1 (popValue line g) ∧ Q.le p.2 (popValue line g) := by
  unfold popValue
  cases hdrop : line.stk.drop g with
  | nil =>
    have hlen : (line.stk.drop g).length = line.stk.length - g := List.length_drop
    rw [hdrop] at hlen; simp at hlen; omega
  | cons q rest => exact blockListMax_ge_mem hp

/-- Outcome of tracking block `P = (a, y)` (on top of `rest`) through `rules`,
    yielding either survival until `finalLine` or a first pop step `r` (`Elim g` or `ReEntry g`)
    with strictly shorter remaining tail `post` (`post.length < rules.length`). -/
def PopOrStayBound (c τ e θ : Q) (k : Nat) (y : Q) (rest : List (Q × Q))
    (B : Nat → Q) (finalLine : Line) (rules : List S4Rule) : Prop :=
  (∃ top a' y', finalLine.stk = top ++ (a', y') :: rest ∧ Q.le y y' ∧
     (top.length + 1 ≤ k → Q.le (Q.max y (B (top.length + 1))) (lineMeasure finalLine)))
  ∨
  (∃ post midLine nextLine top a' y' g r,
     post.length < rules.length ∧
     (r = S4Rule.Elim g ∨ r = S4Rule.ReEntry g) ∧
     LineNonneg midLine ∧
     s4Step c τ e θ k midLine r = some nextLine ∧
     s4Exec c τ e θ k nextLine post = some finalLine ∧
     midLine.stk = top ++ (a', y') :: rest ∧ Q.le y y' ∧
     1 ≤ g ∧ g ≤ k ∧ top.length + 1 ≤ g ∧ g + 1 ≤ midLine.stk.length ∧
     Q.le (Q.max y (B (top.length + 1))) (popValue midLine g))

/-- Inner child-re-entry loop lemma for Paper 11 Theorem 3.9:
    given the strong IH for all rule lists of length `< n`, if block `Q` sits immediately
    on top of `P = (aP, yP)` (`rest` below `P`) with `max(y, z) ≤ yP` and `t - z ≤ tQ`,
    then `P` satisfies `PopOrStayBound` with bound `r ↦ μ_r * t` across `rs` (`rs.length < n`). -/
private theorem child_loop_bound {c τ e θ : Q} {k : Nat}
    (hk : 1 ≤ k) (hc1 : Q.lt Q.one c) (hτ : Q.le Q.zero τ) (he : Q.le Q.zero e) (hθ : Q.le Q.zero θ)
    (hcurve : Q.le (Q.add Q.one (Q.mul (Q.ofNat (k - 1)) c)) (Q.mul (Q.add c τ) (Q.sub c Q.one)))
    {n : Nat}
    (hIH : ∀ (rs : List S4Rule), rs.length < n →
      ∀ (a b t s : Q) (rest : List (Q × Q)) (finalLine : Line),
        LineNonneg { stk := (a, b) :: rest, kern := Kernel.Reach t s } →
        s4Exec c τ e θ k { stk := (a, b) :: rest, kern := Kernel.Reach t s } rs = some finalLine →
        PopOrStayBound c τ e θ k b rest (fun r => Q.mul (muPot c k r) t) finalLine rs)
    {y z t : Q} {rest : List (Q × Q)} {finalLine : Line}
    (ht0 : Q.le Q.zero t) (htz0 : Q.le Q.zero (Q.sub t z)) :
    ∀ (m : Nat) (rs : List S4Rule), rs.length = m → rs.length < n →
      ∀ (aQ yQ aP yP tQ sQ : Q),
        LineNonneg { stk := (aQ, yQ) :: (aP, yP) :: rest, kern := Kernel.Reach tQ sQ } →
        Q.le (Q.max y z) yP → Q.le (Q.sub t z) tQ →
        s4Exec c τ e θ k { stk := (aQ, yQ) :: (aP, yP) :: rest, kern := Kernel.Reach tQ sQ } rs = some finalLine →
        PopOrStayBound c τ e θ k y rest (fun r => Q.mul (muPot c k r) t) finalLine rs := by
  have hc0 : Q.le Q.zero c := Q.le_of_lt (Q.lt_trans Q.zero_lt_one hc1)
  have hI0 := muPot_I0 hk hc1
  have hI2 := muPot_I2 hk hc1
  have hI3 := muPot_I3 hk hc1 hτ hcurve
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro rs hrs hlt aQ yQ aP yP tQ sQ hnn hyP htQ hex
    have hQ := hIH rs hlt aQ yQ tQ sQ ((aP, yP) :: rest) finalLine hnn hex
    have hy_yP : Q.le y yP := Q.le_trans (Q.le_max_left y z) hyP
    have hz_yP : Q.le z yP := Q.le_trans (Q.le_max_right y z) hyP
    rcases hQ with ⟨topQ, aQ', yQ', hstkF, _, hstayQ⟩ |
                   ⟨post1, mid1, next1, topQ, aQ', yQ', g1, r1, hpost1_lt, hr1_or, hnn1,
                    hstep1, hex1, hstk1, _, hg1_1, hg1_k, htopQ_le, hlen1, hpopQ⟩
    · -- Branch 1: Q stays throughout `rs` -> P also stays with `r_cnt = topQ.length + 2`
      left
      refine ⟨topQ ++ [(aQ', yQ')], aP, yP, ?_, hy_yP, ?_⟩
      · simp [hstkF]
      · intro hlenP
        have hlenQ : topQ.length + 1 ≤ k := by simp at hlenP; omega
        have hμQ := Q.le_trans (Q.le_max_right yQ _) (hstayQ hlenQ)
        have hμpos := (hI0.1 (topQ.length + 1) (by omega)).1
        have htz : Q.le (Q.mul (muPot c k (topQ.length + 1)) (Q.sub t z)) (lineMeasure finalLine) :=
          Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hμpos) htQ) hμQ
        have hyP_meas : Q.le yP (lineMeasure finalLine) :=
          (blockListMax_ge_mem (p := (aP, yP)) (l := finalLine.stk) (by rw [hstkF]; simp)).2
        have hsplit := split_minimax hμpos (z := z) (t := t)
        have hI1 := muPot_I1 hk hc1 (s := topQ.length + 1) (by omega)
        have hμP : Q.le (Q.mul (muPot c k ((topQ ++ [(aQ', yQ')]).length + 1)) t) (lineMeasure finalLine) := by
          have heqLen : (topQ ++ [(aQ', yQ')]).length + 1 = (topQ.length + 1) + 1 := by simp
          rw [heqLen]
          exact Q.le_trans (Q.le_of_eq_left (Q.mul_eq_mul (Q.eq_symm hI1) (Q.eq_refl t)) hsplit)
            (Q.max_le (Q.le_trans hz_yP hyP_meas) htz)
        exact Q.max_le (Q.le_trans hy_yP hyP_meas) hμP
    · -- Branch 2: Q is first popped at `r1` with `g1` blocks (`topQ.length + 1 ≤ g1 ≤ k`)
      have hμQ : Q.le (Q.mul (muPot c k (topQ.length + 1)) tQ) (popValue mid1 g1) :=
        Q.le_trans (Q.le_max_right yQ _) hpopQ
      have hμQpos := (hI0.1 (topQ.length + 1) (by omega)).1
      have htz1 : Q.le (Q.mul (muPot c k (topQ.length + 1)) (Q.sub t z)) (popValue mid1 g1) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hμQpos) htQ) hμQ
      by_cases hpopP : topQ.length + 2 ≤ g1
      · -- Subcase 2a: `r1` also pops `P`!
        right
        refine ⟨post1, mid1, next1, topQ ++ [(aQ', yQ')], aP, yP, g1, r1, hpost1_lt, hr1_or,
                hnn1, hstep1, hex1, by simp [hstk1], hy_yP, hg1_1, hg1_k, by simp; omega, hlen1, ?_⟩
        have hmemP : (aP, yP) ∈ mid1.stk.take g1 := by
          have hst : mid1.stk = (topQ ++ [(aQ', yQ')]) ++ (aP, yP) :: rest := by simp [hstk1]
          rw [hst]
          exact mem_take_of_append_cons (topQ ++ [(aQ', yQ')]) (aP, yP) rest (by simp; omega)
        have hyP_pop : Q.le yP (popValue mid1 g1) := (popValue_ge_mem_take hlen1 hmemP).2
        have hsplit := split_minimax hμQpos (z := z) (t := t)
        have hI1 := muPot_I1 hk hc1 (s := topQ.length + 1) (by omega)
        have hμP : Q.le (Q.mul (muPot c k ((topQ ++ [(aQ', yQ')]).length + 1)) t) (popValue mid1 g1) := by
          have heqLen : (topQ ++ [(aQ', yQ')]).length + 1 = (topQ.length + 1) + 1 := by simp
          rw [heqLen]
          exact Q.le_trans (Q.le_of_eq_left (Q.mul_eq_mul (Q.eq_symm hI1) (Q.eq_refl t)) hsplit)
            (Q.max_le (Q.le_trans hz_yP hyP_pop) htz1)
        exact Q.max_le (Q.le_trans hy_yP hyP_pop) hμP
      · -- Subcase 2b: `g1 = topQ.length + 1`, so `r1` pops ONLY `Q` and above, leaving `(aP, yP) :: rest`!
        have hg1_eq : g1 = topQ.length + 1 := by omega
        have hdrop1 : mid1.stk.drop g1 = (aP, yP) :: rest := by
          rw [hstk1, hg1_eq]; exact drop_append_cons topQ (aQ', yQ') ((aP, yP) :: rest)
        have hyP_m1 : Q.le yP (popValue mid1 g1) := popValue_ge_below hdrop1
        have hm1_k : Q.le (Q.mul (muPot c k k) (Q.sub t z)) (popValue mid1 g1) :=
          Q.le_trans (Q.mul_le_mul_of_nonneg_right htz0 (hI0.2 (topQ.length + 1) k (by omega) (by omega))) htz1
        have hμkpos := (hI0.1 k hk).1
        have hm1_t : Q.le (Q.mul (Q.div (muPot c k k) (Q.add Q.one (muPot c k k))) t) (popValue mid1 g1) :=
          Q.le_trans (split_minimax hμkpos) (Q.max_le (Q.le_trans hz_yP hyP_m1) hm1_k)
        have hnn_next1 : LineNonneg next1 := s4Step_nonneg hc0 hτ he hθ hnn1 hstep1
        rcases hr1_or with rfl | rfl
        · -- `r1 = Elim g1`: `next1 = { stk := (aP, yP) :: rest, kern := Det (c * m1) }`
          have hcond : 1 ≤ g1 ∧ g1 ≤ k ∧ g1 + 1 ≤ mid1.stk.length := ⟨hg1_1, hg1_k, hlen1⟩
          simp only [s4Step, hcond, and_self, ite_true, hdrop1] at hstep1
          injection hstep1 with hnext1_eq
          have hm1_eq : blockListMax (Q.max (kernExp mid1.kern) yP) (mid1.stk.take g1) = popValue mid1 g1 := by
            unfold popValue; rw [hdrop1]
          have hcm1_ge : Q.le (Q.mul (muPot c k 1) t) (Q.mul c (popValue mid1 g1)) := by
            have h1p : Q.lt Q.zero (Q.add Q.one (muPot c k k)) :=
              Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.le_of_lt hμkpos)
            have h1 := Q.mul_le_mul_of_nonneg_left hc0 hm1_t
            have hassoc : Q.eq (Q.mul c (Q.mul (Q.div (muPot c k k) (Q.add Q.one (muPot c k k))) t))
                               (Q.mul (Q.div (Q.mul c (muPot c k k)) (Q.add Q.one (muPot c k k))) t) :=
              Q.eq_trans (Q.eq_symm (Q.mul_assoc_eq _ _ _))
                (Q.mul_eq_mul (Q.mul_div_assoc_eq h1p) (Q.eq_refl t))
            exact Q.le_trans (Q.mul_le_mul_of_nonneg_right ht0 hI2) (Q.le_of_eq_left (Q.eq_symm hassoc) h1)
          cases post1 with
          | nil =>
            simp [s4Exec] at hex1; subst hex1; rw [← hnext1_eq, hm1_eq]
            left
            refine ⟨[], aP, yP, rfl, hy_yP, ?_⟩
            intro _
            have hkern_m : Q.le (Q.mul c (popValue mid1 g1))
                (lineMeasure { stk := (aP, yP) :: rest, kern := Kernel.Det (Q.mul c (popValue mid1 g1)) }) :=
              blockListMax_ge_acc _ _
            have hyP_m : Q.le yP
                (lineMeasure { stk := (aP, yP) :: rest, kern := Kernel.Det (Q.mul c (popValue mid1 g1)) }) :=
              (blockListMax_ge_mem (p := (aP, yP)) (l := (aP, yP) :: rest) (by simp)).2
            exact Q.max_le (Q.le_trans hy_yP hyP_m) (Q.le_trans hcm1_ge hkern_m)
          | cons r2 post2 =>
            simp only [s4Exec] at hex1
            cases hs2 : s4Step c τ e θ k next1 r2 with
            | none => rw [hs2] at hex1; cases hex1
            | some next2 =>
              rw [hs2] at hex1
              cases r2 with
              | Split z2 => rw [← hnext1_eq] at hs2; simp [s4Step] at hs2
              | Elim g2 =>
                have hg2 : 1 ≤ g2 ∧ g2 ≤ k ∧ g2 + 1 ≤ next1.stk.length := by
                  simp only [s4Step] at hs2; split at hs2
                  · assumption
                  · cases hs2
                right
                refine ⟨post2, next1, next2, [], aP, yP, g2, S4Rule.Elim g2, by simp at hpost1_lt; omega,
                        Or.inl rfl, hnn_next1, hs2, hex1, by rw [← hnext1_eq]; rfl, hy_yP,
                        hg2.1, hg2.2.1, by simp; omega, hg2.2.2, ?_⟩
                have hkern2 : Q.le (Q.mul c (popValue mid1 g1)) (popValue next1 g2) := by
                  have h := popValue_ge_kern hg2.2.2
                  rw [← hnext1_eq, hm1_eq] at h ⊢; exact h
                have hyP2 : Q.le yP (popValue next1 g2) :=
                  (popValue_ge_mem_take (p := (aP, yP)) hg2.2.2 (by rw [← hnext1_eq]; exact mem_take_of_append_cons [] (aP, yP) rest (by simp; omega))).2
                exact Q.max_le (Q.le_trans hy_yP hyP2) (Q.le_trans hcm1_ge hkern2)
              | ReEntry g2 =>
                have hg2 : 1 ≤ g2 ∧ g2 ≤ k ∧ g2 + 1 ≤ next1.stk.length := by
                  simp only [s4Step] at hs2; split at hs2
                  · assumption
                  · cases hs2
                right
                refine ⟨post2, next1, next2, [], aP, yP, g2, S4Rule.ReEntry g2, by simp at hpost1_lt; omega,
                        Or.inr rfl, hnn_next1, hs2, hex1, by rw [← hnext1_eq]; rfl, hy_yP,
                        hg2.1, hg2.2.1, by simp; omega, hg2.2.2, ?_⟩
                have hkern2 : Q.le (Q.mul c (popValue mid1 g1)) (popValue next1 g2) := by
                  have h := popValue_ge_kern hg2.2.2
                  rw [← hnext1_eq, hm1_eq] at h ⊢; exact h
                have hyP2 : Q.le yP (popValue next1 g2) :=
                  (popValue_ge_mem_take (p := (aP, yP)) hg2.2.2 (by rw [← hnext1_eq]; exact mem_take_of_append_cons [] (aP, yP) rest (by simp; omega))).2
                exact Q.max_le (Q.le_trans hy_yP hyP2) (Q.le_trans hcm1_ge hkern2)
        · -- `r1 = ReEntry g1`: recurse via `ih` on `post1` (`post1.length < m`)!
          have hcond : 1 ≤ g1 ∧ g1 ≤ k ∧ g1 + 1 ≤ mid1.stk.length := ⟨hg1_1, hg1_k, hlen1⟩
          simp only [s4Step, hcond, and_self, ite_true, hdrop1] at hstep1
          injection hstep1 with hnext1_eq
          have hm1_eq : blockListMax (Q.max (kernExp mid1.kern) yP) (mid1.stk.take g1) = popValue mid1 g1 := by
            unfold popValue; rw [hdrop1]
          have ht2_ge : Q.le (Q.sub t z)
              (Q.add (Q.mul (Q.add c τ) (blockListMax (Q.max (kernExp mid1.kern) yP) (mid1.stk.take g1))) (Q.mul θ yP)) := by
            rw [hm1_eq]
            have h1 := Q.mul_le_mul_of_nonneg_left (Q.add_nonneg hc0 hτ) hm1_k
            have h2 := Q.mul_le_mul_of_nonneg_right htz0 hI3
            have h3 : Q.le (Q.sub t z) (Q.mul (Q.add c τ) (popValue mid1 g1)) :=
              Q.le_trans (Q.le_of_eq_left (Q.eq_symm (Q.one_mul_eq _)) h2)
                (Q.le_of_eq_left (Q.mul_assoc_eq _ _ _) h1)
            have hyP0 : Q.le Q.zero yP := (hnn.1 (aP, yP) (by simp)).2
            exact Q.le_trans h3 (Q.le_of_eq_left (Q.eq_symm (Q.add_zero_eq _))
              (Q.add_le_add (Q.le_refl _) (Q.mul_nonneg hθ hyP0)))
          rw [← hnext1_eq] at hnn_next1 hex1
          have hrec := ih post1.length (by omega) post1 rfl (by omega) _ _ _ _ _ _ hnn_next1
            (Q.le_trans hyP (Q.le_max_left _ _)) ht2_ge hex1
          rcases hrec with hstay | ⟨post2, mid2, next2, top2, a2, y2, g2, r2, hpost2_lt, hr2_or,
                                     hnn2, hstep2, hex2, hstk2, hy2, hg2_1, hg2_k, htop2, hlen2, hpop2⟩
          · exact Or.inl hstay
          · exact Or.inr ⟨post2, mid2, next2, top2, a2, y2, g2, r2, by omega, hr2_or,
                          hnn2, hstep2, hex2, hstk2, hy2, hg2_1, hg2_k, htop2, hlen2, hpop2⟩

/-- Main structural induction of Paper 11 Theorem 3.9 over ALL finite `rules : List S4Rule`. -/
theorem block_pop_or_stay_bound {c τ e θ : Q} {k : Nat}
    (hk : 1 ≤ k) (hc1 : Q.lt Q.one c) (hτ : Q.le Q.zero τ) (he : Q.le Q.zero e) (hθ : Q.le Q.zero θ)
    (hcurve : Q.le (Q.add Q.one (Q.mul (Q.ofNat (k - 1)) c)) (Q.mul (Q.add c τ) (Q.sub c Q.one))) :
    ∀ (n : Nat) (rules : List S4Rule), rules.length = n →
      ∀ (a b t s : Q) (rest : List (Q × Q)) (finalLine : Line),
        LineNonneg { stk := (a, b) :: rest, kern := Kernel.Reach t s } →
        s4Exec c τ e θ k { stk := (a, b) :: rest, kern := Kernel.Reach t s } rules = some finalLine →
        PopOrStayBound c τ e θ k b rest (fun r => Q.mul (muPot c k r) t) finalLine rules := by
  have hc0 : Q.le Q.zero c := Q.le_of_lt (Q.lt_trans Q.zero_lt_one hc1)
  have hI0 := muPot_I0 hk hc1
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro rules hlen a b t s rest finalLine hnn hex
    have ht0 : Q.le Q.zero t := hnn.2.1
    have hs0 : Q.le Q.zero s := hnn.2.2
    have hμ1le : Q.le (Q.mul (muPot c k 1) t) t :=
      Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_right ht0 (hI0.1 1 (Nat.le_refl 1)).2) (Q.one_mul_eq t)
    cases rules with
    | nil =>
      simp [s4Exec] at hex; subst hex
      left; refine ⟨[], a, b, rfl, Q.le_refl b, fun _ => ?_⟩
      exact Q.max_le (blockListMax_ge_mem (p := (a, b)) (l := (a, b) :: rest) (by simp)).2
        (Q.le_trans hμ1le (Q.le_trans (Q.le_max_left t s) (blockListMax_ge_acc _ _)))
    | cons r rs =>
      simp only [s4Exec] at hex
      cases hstep : s4Step c τ e θ k { stk := (a, b) :: rest, kern := Kernel.Reach t s } r with
      | none => rw [hstep] at hex; cases hex
      | some line1 =>
        rw [hstep] at hex
        have hnn1 := s4Step_nonneg hc0 hτ he hθ hnn hstep
        cases r with
        | Split z =>
          simp only [s4Step] at hstep
          split at hstep
          · rename_i hcond
            injection hstep with hl1
            rw [← hl1] at hnn1 hex
            have hbz : Q.le (Q.max b z) (Q.max b (Q.add z s)) :=
              Q.max_le_max (Q.le_refl b) (Q.le_of_eq_left (Q.eq_symm (Q.add_zero_eq z))
                (Q.add_le_add (Q.le_refl z) hs0))
            have htz0 : Q.le Q.zero (Q.sub t z) := Q.sub_nonneg_of_le (Q.le_of_lt hcond.2)
            have hch := child_loop_bound hk hc1 hτ he hθ hcurve
              (fun rs' hrs' => ih rs'.length hrs' rs' rfl) ht0 htz0
              rs.length rs rfl (by simp at hlen; omega) _ _ _ _ _ _ hnn1 hbz (Q.le_refl _) hex
            rcases hch with hstay | ⟨post, mid, next, top, a', y', g, rp, hplt, hrp,
                                     hnnm, hsm, hexm, hstkm, hy', hg1, hgk, htop, hlenm, hpop⟩
            · exact Or.inl hstay
            · exact Or.inr ⟨post, mid, next, top, a', y', g, rp, by simp; omega, hrp,
                            hnnm, hsm, hexm, hstkm, hy', hg1, hgk, htop, hlenm, hpop⟩
          · cases hstep
        | Elim g =>
          have hg : 1 ≤ g ∧ g ≤ k ∧ g + 1 ≤ ((a, b) :: rest).length := by
            simp only [s4Step] at hstep; split at hstep
            · assumption
            · cases hstep
          right
          refine ⟨rs, _, line1, [], a, b, g, S4Rule.Elim g, by simp, Or.inl rfl, hnn, hstep, hex,
                  rfl, Q.le_refl b, hg.1, hg.2.1, by simp; omega, hg.2.2, ?_⟩
          have hb_pop : Q.le b (popValue { stk := (a, b) :: rest, kern := Kernel.Reach t s } g) :=
            (popValue_ge_mem_take (p := (a, b)) hg.2.2 (mem_take_of_append_cons [] (a, b) rest (by simp; omega))).2
          have ht_pop : Q.le t (popValue { stk := (a, b) :: rest, kern := Kernel.Reach t s } g) :=
            Q.le_trans (Q.le_max_left t s) (popValue_ge_kern hg.2.2)
          exact Q.max_le hb_pop (Q.le_trans hμ1le ht_pop)
        | ReEntry g =>
          have hg : 1 ≤ g ∧ g ≤ k ∧ g + 1 ≤ ((a, b) :: rest).length := by
            simp only [s4Step] at hstep; split at hstep
            · assumption
            · cases hstep
          right
          refine ⟨rs, _, line1, [], a, b, g, S4Rule.ReEntry g, by simp, Or.inr rfl, hnn, hstep, hex,
                  rfl, Q.le_refl b, hg.1, hg.2.1, by simp; omega, hg.2.2, ?_⟩
          have hb_pop : Q.le b (popValue { stk := (a, b) :: rest, kern := Kernel.Reach t s } g) :=
            (popValue_ge_mem_take (p := (a, b)) hg.2.2 (mem_take_of_append_cons [] (a, b) rest (by simp; omega))).2
          have ht_pop : Q.le t (popValue { stk := (a, b) :: rest, kern := Kernel.Reach t s } g) :=
            Q.le_trans (Q.le_max_left t s) (popValue_ge_kern hg.2.2)
          exact Q.max_le hb_pop (Q.le_trans hμ1le ht_pop)

/-- Top-level watch-block induction for Paper 11 Theorem 3.9. -/
private theorem top_level_loop_bound {c τ e θ : Q} {k : Nat}
    (hk : 1 ≤ k) (hc1 : Q.lt Q.one c) (hτ : Q.le Q.zero τ) (he : Q.le Q.zero e) (hθ : Q.le Q.zero θ)
    (hcurve : Q.le (Q.add Q.one (Q.mul (Q.ofNat (k - 1)) c)) (Q.mul (Q.add c τ) (Q.sub c Q.one))) :
    ∀ (n : Nat) (rules : List S4Rule), rules.length = n →
      ∀ (aW yW a0 y0 tW sW : Q) (finalLine : Line),
        LineNonneg { stk := [(aW, yW), (a0, y0)], kern := Kernel.Reach tW sW } →
        Q.le (Q.add c τ) tW →
        s4Exec c τ e θ k { stk := [(aW, yW), (a0, y0)], kern := Kernel.Reach tW sW } rules = some finalLine →
        finalLine.stk.length ≤ k → Q.le Q.one (lineMeasure finalLine) := by
  have hc0 : Q.le Q.zero c := Q.le_of_lt (Q.lt_trans Q.zero_lt_one hc1)
  have hct0 : Q.le Q.zero (Q.add c τ) := Q.add_nonneg hc0 hτ
  have hI0 := muPot_I0 hk hc1
  have hI3 := muPot_I3 hk hc1 hτ hcurve
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro rules hlen aW yW a0 y0 tW sW finalLine hnn htW hex hfin_k
    have hbd := block_pop_or_stay_bound hk hc1 hτ he hθ hcurve rules.length rules rfl
      aW yW tW sW [(a0, y0)] finalLine hnn hex
    rcases hbd with ⟨top, a', y', hstkF, _, hstay⟩ |
                    ⟨post, mid, next, top, a', y', g, rp, hplt, hrp, hnnm, hsm, hexm,
                     hstkm, _, hg1, hgk, htop, hlenm, hpop⟩
    · -- Watch block never popped: `finalLine.stk.length = top.length + 2 ≤ k`, so `top.length + 1 ≤ k`!
      have htop_k : top.length + 1 ≤ k := by rw [hstkF] at hfin_k; simp at hfin_k; omega
      have hμ_ge : Q.le (muPot c k k) (muPot c k (top.length + 1)) := hI0.2 _ k (by omega) htop_k
      have h1 : Q.le Q.one (Q.mul (muPot c k (top.length + 1)) tW) :=
        Q.le_trans (Q.le_of_eq_right hI3 (Q.mul_comm_eq _ _))
          (Q.le_trans (Q.mul_le_mul_of_nonneg_right hct0 hμ_ge)
            (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt (hI0.1 _ (by omega)).1) htW))
      exact Q.le_trans h1 (Q.le_trans (Q.le_max_right _ _) (hstay htop_k))
    · -- Watch block popped at `rp`: since `mid.stk = top ++ [(a', y'), (a0, y0)]` and `g + 1 ≤ mid.stk.length`,
      -- we MUST have `g = top.length + 1`!
      have hg_eq : g = top.length + 1 := by rw [hstkm] at hlenm; simp at hlenm; omega
      have hdrop : mid.stk.drop g = [(a0, y0)] := by
        rw [hstkm, hg_eq]; exact drop_append_cons top (a', y') [(a0, y0)]
      have hm_ge1 : Q.le Q.one (popValue mid g) := by
        have hμ_ge : Q.le (muPot c k k) (muPot c k (top.length + 1)) := hI0.2 _ k (by omega) (by omega)
        have h1 : Q.le Q.one (Q.mul (muPot c k (top.length + 1)) tW) :=
          Q.le_trans (Q.le_of_eq_right hI3 (Q.mul_comm_eq _ _))
            (Q.le_trans (Q.mul_le_mul_of_nonneg_right hct0 hμ_ge)
              (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt (hI0.1 _ (by omega)).1) htW))
        exact Q.le_trans h1 (Q.le_trans (Q.le_max_right _ _) hpop)
      have hnn_next := s4Step_nonneg hc0 hτ he hθ hnnm hsm
      have hcond : 1 ≤ g ∧ g ≤ k ∧ g + 1 ≤ mid.stk.length := ⟨hg1, hgk, hlenm⟩
      rcases hrp with rfl | rfl
      · simp only [s4Step, hcond, and_self, ite_true, hdrop] at hsm
        injection hsm with hnext_eq
        have hm_eq : blockListMax (Q.max (kernExp mid.kern) y0) (mid.stk.take g) = popValue mid g := by
          unfold popValue; rw [hdrop]
        cases post with
        | nil =>
          simp [s4Exec] at hexm; subst hexm; rw [← hnext_eq]
          have hcm : Q.le Q.one (Q.mul c (popValue mid g)) :=
            Q.le_trans (Q.le_of_lt hc1) (Q.le_of_eq_left (Q.eq_symm (Q.mul_one_eq c))
              (Q.mul_le_mul_of_nonneg_left hc0 hm_ge1))
          exact Q.le_trans hcm (by rw [← hm_eq]; exact blockListMax_ge_acc _ _)
        | cons r2 post2 =>
          simp only [s4Exec] at hexm; rw [← hnext_eq] at hexm
          cases hs2 : s4Step c τ e θ k { stk := [(a0, y0)], kern := Kernel.Det _ } r2 with
          | none => rw [hs2] at hexm; cases hexm
          | some _ =>
            cases r2 with
            | Split _ => simp [s4Step] at hs2
            | Elim g2 =>
              simp only [s4Step] at hs2; split at hs2
              · rename_i hc2; simp at hc2; omega
              · cases hs2
            | ReEntry g2 =>
              simp only [s4Step] at hs2; split at hs2
              · rename_i hc2; simp at hc2; omega
              · cases hs2
      · simp only [s4Step, hcond, and_self, ite_true, hdrop] at hsm
        injection hsm with hnext_eq
        have hm_eq : blockListMax (Q.max (kernExp mid.kern) y0) (mid.stk.take g) = popValue mid g := by
          unfold popValue; rw [hdrop]
        have hy0_nn : Q.le Q.zero y0 := (hnn.1 (a0, y0) (by simp)).2
        have ht2_ge : Q.le (Q.add c τ)
            (Q.add (Q.mul (Q.add c τ) (blockListMax (Q.max (kernExp mid.kern) y0) (mid.stk.take g))) (Q.mul θ y0)) := by
          rw [hm_eq]
          have h1 : Q.le (Q.add c τ) (Q.mul (Q.add c τ) (popValue mid g)) :=
            Q.le_of_eq_left (Q.eq_symm (Q.mul_one_eq _)) (Q.mul_le_mul_of_nonneg_left hct0 hm_ge1)
          exact Q.le_trans h1 (Q.le_of_eq_left (Q.eq_symm (Q.add_zero_eq _))
            (Q.add_le_add (Q.le_refl _) (Q.mul_nonneg hθ hy0_nn)))
        rw [← hnext_eq] at hnn_next hexm
        exact ih post.length (by omega) post rfl _ _ _ _ _ _ finalLine hnn_next ht2_ge hexm hfin_k

/-- **Flagship Theorem 1 (`thm_s4plus_all_k_exact_ceiling` -- Paper 11 Theorem 3.9):**
    For ALL `k ≥ 1`, ALL exact rationals `c ≥ 1, τ ≥ 0, e ≥ 0, θ ≥ 0` satisfying
    `(c + τ) * (c - 1) ≥ 1 + (k - 1) * c`:
      (1) `c > 1` holds automatically and the multi-block potential `muPot c k` satisfies all
          four structural laws **(I0)**–**(I3)** over `Q`;
      (2) For EVERY finite rule list `rules : List S4Rule` of ANY length (allowing arbitrary
          interior `ReEntry g` and joint `Elim g` across group boundaries!), if `s4Exec` reaches
          `finalLine` from `(e, e) (0, e) R[c + τ; e]`, then `finalLine` is NOT accepted
          (specifically `finalLine.stk.length ≤ k → 1 ≤ lineMeasure finalLine`)! -/
theorem thm_s4plus_all_k_exact_ceiling
    {k : Nat} {c τ e θ : Q}
    (hk : 1 ≤ k) (hc : Q.le Q.one c) (hτ : Q.le Q.zero τ) (he : Q.le Q.zero e) (hθ : Q.le Q.zero θ)
    (hcurve : Q.le (Q.add Q.one (Q.mul (Q.ofNat (k - 1)) c)) (Q.mul (Q.add c τ) (Q.sub c Q.one))) :
    Q.lt Q.one c ∧
    (∀ s, 1 ≤ s → Q.lt Q.zero (muPot c k s) ∧ Q.le (muPot c k s) Q.one) ∧
    (∀ s, 1 ≤ s → Q.eq (Q.div (muPot c k s) (Q.add Q.one (muPot c k s))) (muPot c k (s + 1))) ∧
    Q.le (muPot c k 1) (Q.div (Q.mul c (muPot c k k)) (Q.add Q.one (muPot c k k))) ∧
    Q.le Q.one (Q.mul (Q.add c τ) (muPot c k k)) ∧
    (∀ (rules : List S4Rule) (finalLine : Line),
      s4Exec c τ e θ k (startLine c τ e) rules = some finalLine →
      ¬ isAccepted k finalLine) := by
  have hc0 : Q.le Q.zero c := Q.le_trans Q.zero_le_one hc
  have hc1 : Q.lt Q.one c := by
    have hpos : Q.lt Q.zero (Q.add Q.one (Q.mul (Q.ofNat (k - 1)) c)) :=
      Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.mul_nonneg (Q.zero_le_ofNat _) hc0)
    have hprod : Q.lt Q.zero (Q.mul (Q.add c τ) (Q.sub c Q.one)) := Q.lt_of_lt_of_le hpos hcurve
    have hct : Q.lt Q.zero (Q.add c τ) := Q.add_pos_of_pos_of_nonneg (Q.lt_of_lt_of_le Q.zero_lt_one hc) hτ
    have hcm1 : Q.lt Q.zero (Q.sub c Q.one) := by
      cases Q.lt_or_ge Q.zero (Q.sub c Q.one) with
      | inl h => exact h
      | inr hle =>
        have hbad : Q.le (Q.mul (Q.add c τ) (Q.sub c Q.one)) Q.zero :=
          Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hct) hle) (Q.mul_zero_eq _)
        exact False.elim (Q.not_lt_of_le hbad hprod)
    exact Q.lt_of_sub_pos hcm1
  refine ⟨hc1, (muPot_I0 hk hc1).1, fun s hs => muPot_I1 hk hc1 hs,
          muPot_I2 hk hc1, muPot_I3 hk hc1 hτ hcurve, ?_⟩
  intro rules finalLine hex ⟨hlen, hlt⟩
  have hge := top_level_loop_bound hk hc1 hτ he hθ hcurve rules.length rules rfl
    Q.zero e e e (Q.add c τ) e finalLine (startLine_nonneg hc0 hτ he) (Q.le_refl _) hex hlen
  exact Q.not_lt_of_le hge hlt

-- ============================================================================
-- Section 4: Flagship Theorem 2 -- Paper 11 Theorem 3.8 Metallic-Mean Convergence
-- ============================================================================

/-- Exact `S4⁺` shrinking recurrence `a_n^{(j)}` of Paper 11 Theorem 3.8. -/
def aCoeff (c : Q) (k : Nat) : Nat → Nat → Q
  | 0, _ => Q.one
  | n + 1, j =>
      if j = k then
        let p := aCoeff c k n 1
        Q.min Q.one (Q.div (Q.mul c p) (Q.add Q.one p))
      else if 1 ≤ j ∧ j < k then
        let p := aCoeff c k n (j + 1)
        Q.min Q.one (Q.div p (Q.add Q.one p))
      else Q.one

/-- Closed-form fixed point `a* = (c - 1) / (1 + (k - 1) * c)` of Paper 11 Theorem 3.8. -/
def aStar (c : Q) (k : Nat) : Q :=
  Q.div (Q.sub c Q.one) (Q.add Q.one (Q.mul (Q.ofNat (k - 1)) c))

/-- Level-`j` fixed point `a*^{(j)} = (c - 1) / (j + (k - j) * c)` (`1 ≤ j ≤ k`). -/
def aStarJ (c : Q) (k j : Nat) : Q :=
  Q.div (Q.sub c Q.one) (Q.add (Q.ofNat j) (Q.mul (Q.ofNat (k - j)) c))

theorem frac_mono {x y : Q} (hx : Q.lt Q.zero x) (hxy : Q.le x y) :
    Q.le (Q.div x (Q.add Q.one x)) (Q.div y (Q.add Q.one y)) := by
  have hy : Q.lt Q.zero y := Q.lt_of_lt_of_le hx hxy
  have h1x : Q.lt Q.zero (Q.add Q.one x) := Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.le_of_lt hx)
  have h1y : Q.lt Q.zero (Q.add Q.one y) := Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.le_of_lt hy)
  rw [Q.div_le_iff h1x]
  have hrw : Q.eq (Q.mul (Q.div y (Q.add Q.one y)) (Q.add Q.one x))
                  (Q.div (Q.mul y (Q.add Q.one x)) (Q.add Q.one y)) :=
    Q.eq_trans (Q.mul_comm_eq _ _) (Q.eq_trans (Q.mul_div_assoc_eq h1y)
      (Q.div_eq_div h1y (Q.mul_comm_eq _ y) (Q.eq_refl _)))
  refine Q.le_of_eq_right ?_ (Q.eq_symm hrw)
  rw [Q.le_div_iff h1y]
  have hL : Q.eq (Q.mul x (Q.add Q.one y)) (Q.add x (Q.mul x y)) :=
    Q.eq_trans (Q.left_distrib_eq x Q.one y) (Q.add_eq_add (Q.mul_one_eq x) (Q.eq_refl _))
  have hR : Q.eq (Q.mul y (Q.add Q.one x)) (Q.add y (Q.mul x y)) :=
    Q.eq_trans (Q.left_distrib_eq y Q.one x) (Q.add_eq_add (Q.mul_one_eq y) (Q.mul_comm_eq y x))
  exact Q.le_of_eq_left hL (Q.le_of_eq_right (Q.add_le_add hxy (Q.le_refl _)) (Q.eq_symm hR))

theorem aCoeff_pos_le_one {c : Q} (k : Nat) (hc : Q.lt Q.zero c) :
    ∀ n j, Q.lt Q.zero (aCoeff c k n j) ∧ Q.le (aCoeff c k n j) Q.one
  | 0, _ => ⟨Q.zero_lt_one, Q.le_refl Q.one⟩
  | n + 1, j => by
    unfold aCoeff
    split
    · have hp := (aCoeff_pos_le_one k hc n 1).1
      have h1p := Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.le_of_lt hp)
      have hpos := Q.div_pos (Q.mul_pos hc hp) h1p
      refine ⟨?_, Q.min_le_left _ _⟩
      dsimp only; unfold Q.min; split
      · exact Q.zero_lt_one
      · exact hpos
    · split
      · have hp := (aCoeff_pos_le_one k hc n (j + 1)).1
        have h1p := Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.le_of_lt hp)
        have hpos := Q.div_pos hp h1p
        refine ⟨?_, Q.min_le_left _ _⟩
        dsimp only; unfold Q.min; split
        · exact Q.zero_lt_one
        · exact hpos
      · exact ⟨Q.zero_lt_one, Q.le_refl Q.one⟩

theorem aCoeff_antitone {c : Q} (k : Nat) (hc : Q.lt Q.zero c) :
    ∀ n j, Q.le (aCoeff c k (n + 1) j) (aCoeff c k n j)
  | 0, j => (aCoeff_pos_le_one k hc 1 j).2
  | n + 1, j => by
    unfold aCoeff
    split
    · apply Q.min_le_min (Q.le_refl Q.one)
      have hp1 := (aCoeff_pos_le_one k hc (n + 1) 1).1
      have hp0 := (aCoeff_pos_le_one k hc n 1).1
      have h1p1 := Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.le_of_lt hp1)
      have h1p0 := Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.le_of_lt hp0)
      exact Q.le_of_eq_left (Q.eq_symm (Q.mul_div_assoc_eq h1p1))
        (Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc)
          (frac_mono hp1 (aCoeff_antitone k hc n 1))) (Q.mul_div_assoc_eq h1p0))
    · split
      · apply Q.min_le_min (Q.le_refl Q.one)
        exact frac_mono (aCoeff_pos_le_one k hc (n + 1) (j + 1)).1 (aCoeff_antitone k hc n (j + 1))
      · exact Q.le_refl Q.one

/-- Exact fixed-point identity of `aStarJ` (and `aStar = aStarJ c k 1`) for `1 < c < k + 1`. -/
theorem aStarJ_fixed {c : Q} {k j : Nat} (hk : 1 ≤ k) (hc1 : Q.lt Q.one c)
    (hck : Q.lt c (Q.ofNat (k + 1))) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    Q.eq (aStarJ c k 1) (aStar c k) ∧
    (j = k → Q.eq (Q.min Q.one (Q.div (Q.mul c (aStarJ c k 1)) (Q.add Q.one (aStarJ c k 1)))) (aStarJ c k k)) ∧
    (j < k → Q.eq (Q.min Q.one (Q.div (aStarJ c k (j + 1)) (Q.add Q.one (aStarJ c k (j + 1))))) (aStarJ c k j)) := by
  have hc0 : Q.lt Q.zero c := Q.lt_trans Q.zero_lt_one hc1
  have hcm1 : Q.lt Q.zero (Q.sub c Q.one) := Q.sub_pos_of_lt hc1
  have hden_pos : ∀ i, 1 ≤ i → i ≤ k → Q.lt Q.zero (Q.add (Q.ofNat i) (Q.mul (Q.ofNat (k - i)) c)) :=
    fun i hi _ => Q.add_pos_of_pos_of_nonneg (Q.zero_lt_ofNat (by omega))
      (Q.mul_nonneg (Q.zero_le_ofNat _) (Q.le_of_lt hc0))
  have hlt1 : ∀ i, 1 ≤ i → i ≤ k → Q.le (aStarJ c k i) Q.one := by
    intro i hi hik
    unfold aStarJ
    rw [Q.div_le_iff (hden_pos i hi hik)]
    have h1 : Q.le (Q.sub c Q.one) (Q.ofNat k) := by
      have hs : Q.eq (Q.sub (Q.ofNat (k + 1)) Q.one) (Q.ofNat k) := by unfold Q.eq Q.sub Q.ofNat Q.one; simp
      have h2 := Q.sub_pos_of_lt hck
      have h3 : Q.eq (Q.sub (Q.ofNat (k + 1)) c) (Q.sub (Q.ofNat k) (Q.sub c Q.one)) := by
        have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
        have hk1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
        unfold Q.eq Q.sub Q.ofNat Q.one; simp only [hcm]; rw [hk1]; grind
      exact Q.le_of_lt (Q.lt_of_sub_pos (Q.lt_of_eq_right h2 h3))
    have h2 : Q.le (Q.ofNat k) (Q.add (Q.ofNat i) (Q.mul (Q.ofNat (k - i)) c)) := by
      have hki : Q.eq (Q.ofNat k) (Q.add (Q.ofNat i) (Q.ofNat (k - i))) := by
        unfold Q.eq Q.add Q.ofNat; simp; omega
      exact Q.le_of_eq_left hki (Q.add_le_add (Q.le_refl _)
        (Q.le_of_eq_left (Q.eq_symm (Q.mul_one_eq _))
          (Q.mul_le_mul_of_nonneg_left (Q.zero_le_ofNat _) (Q.le_of_lt hc1))))
    exact Q.le_of_eq_right (Q.le_trans h1 h2) (Q.eq_symm (Q.one_mul_eq _))
  refine ⟨Q.eq_refl _, ?_, ?_⟩
  · intro _
    have hD1 := hden_pos 1 (Nat.le_refl 1) hk
    have hred := div_one_add_div_eq hcm1 hD1
    have hsum : Q.eq (Q.add (Q.add (Q.ofNat 1) (Q.mul (Q.ofNat (k - 1)) c)) (Q.sub c Q.one))
                     (Q.mul (Q.ofNat k) c) := by
      have hk1 : ((k - 1 : Nat) : Int) + 1 = (k : Int) := by omega
      have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
      unfold Q.eq Q.add Q.mul Q.sub Q.ofNat Q.one; simp only [hcm]; grind
    have hDk : Q.eq (Q.add (Q.ofNat k) (Q.mul (Q.ofNat (k - k)) c)) (Q.ofNat k) := by
      have hkk : k - k = 0 := Nat.sub_self k
      rw [hkk]; unfold Q.eq Q.add Q.mul Q.ofNat; simp
    have hkc : Q.lt Q.zero (Q.mul (Q.ofNat k) c) := Q.mul_pos (Q.zero_lt_ofNat (by omega)) hc0
    have h1p : Q.lt Q.zero (Q.add Q.one (aStarJ c k 1)) :=
      Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.le_of_lt (Q.div_pos hcm1 hD1))
    have hval : Q.eq (Q.div (Q.mul c (aStarJ c k 1)) (Q.add Q.one (aStarJ c k 1))) (aStarJ c k k) := by
      have ha : Q.eq (Q.div (Q.mul c (aStarJ c k 1)) (Q.add Q.one (aStarJ c k 1)))
                     (Q.mul c (Q.div (Q.sub c Q.one) (Q.mul (Q.ofNat k) c))) :=
        Q.eq_trans (Q.eq_symm (Q.mul_div_assoc_eq h1p))
          (Q.mul_eq_mul (Q.eq_refl c) (Q.eq_trans hred
            (Q.div_eq_div (Q.add_pos_of_pos_of_nonneg hD1 (Q.le_of_lt hcm1)) (Q.eq_refl _) hsum)))
      have hb : Q.eq (Q.mul c (Q.div (Q.sub c Q.one) (Q.mul (Q.ofNat k) c)))
                     (Q.div (Q.sub c Q.one) (Q.ofNat k)) := by
        apply Q.le_antisymm_eq
        · rw [Q.le_div_iff (Q.zero_lt_ofNat (by omega))]
          exact Q.le_of_eq (Q.eq_trans (Q.mul_comm_eq _ _) (Q.eq_trans (Q.eq_symm (Q.mul_assoc_eq _ _ _))
            (Q.eq_trans (Q.mul_comm_eq _ _) (Q.div_mul_cancel hkc))))
        · rw [Q.div_le_iff (Q.zero_lt_ofNat (by omega))]
          exact Q.le_of_eq (Q.eq_symm (Q.eq_trans (Q.mul_comm_eq _ _) (Q.eq_trans (Q.eq_symm (Q.mul_assoc_eq _ _ _))
            (Q.eq_trans (Q.mul_comm_eq _ _) (Q.div_mul_cancel hkc)))))
      exact Q.eq_trans (Q.eq_trans ha hb) (Q.div_eq_div (Q.zero_lt_ofNat (by omega)) (Q.eq_refl _) (Q.eq_symm hDk))
    exact Q.eq_trans (Q.min_eq_min (Q.eq_refl Q.one) hval)
      (Q.le_antisymm_eq (Q.min_le_right _ _) (Q.le_min (hlt1 k hk (Nat.le_refl k)) (Q.le_refl _)))
  · intro hjlt
    have hDj1 := hden_pos (j + 1) (by omega) (by omega)
    have hred := div_one_add_div_eq hcm1 hDj1
    have hsum : Q.eq (Q.add (Q.add (Q.ofNat (j + 1)) (Q.mul (Q.ofNat (k - (j + 1))) c)) (Q.sub c Q.one))
                     (Q.add (Q.ofNat j) (Q.mul (Q.ofNat (k - j)) c)) := by
      have hkj : ((k - (j + 1) : Nat) : Int) + 1 = ((k - j : Nat) : Int) := by omega
      have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
      unfold Q.eq Q.add Q.mul Q.sub Q.ofNat Q.one; simp only [hcm]
      have hj' : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
      rw [hj']; grind
    have hval : Q.eq (Q.div (aStarJ c k (j + 1)) (Q.add Q.one (aStarJ c k (j + 1)))) (aStarJ c k j) :=
      Q.eq_trans hred (Q.div_eq_div (Q.add_pos_of_pos_of_nonneg hDj1 (Q.le_of_lt hcm1)) (Q.eq_refl _) hsum)
    exact Q.eq_trans (Q.min_eq_min (Q.eq_refl Q.one) hval)
      (Q.le_antisymm_eq (Q.min_le_right _ _) (Q.le_min (hlt1 j hj1 hjk) (Q.le_refl _)))

/-- Exact threshold equivalence `(c + τ) * a* < 1 ↔ (c + τ) * (c - 1) < 1 + (k - 1) * c`. -/
theorem aStar_threshold_iff {c τ : Q} {k : Nat} (hc : Q.le Q.zero c) :
    Q.lt (Q.mul (Q.add c τ) (aStar c k)) Q.one ↔
    Q.lt (Q.mul (Q.add c τ) (Q.sub c Q.one)) (Q.add Q.one (Q.mul (Q.ofNat (k - 1)) c)) := by
  have hden : Q.lt Q.zero (Q.add Q.one (Q.mul (Q.ofNat (k - 1)) c)) :=
    Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.mul_nonneg (Q.zero_le_ofNat _) hc)
  have heq : Q.eq (Q.mul (Q.add c τ) (aStar c k))
                  (Q.div (Q.mul (Q.add c τ) (Q.sub c Q.one)) (Q.add Q.one (Q.mul (Q.ofNat (k - 1)) c))) :=
    Q.mul_div_assoc_eq hden
  constructor
  · intro h
    have h1 := (Q.div_lt_iff hden).mp (Q.lt_of_eq_left (Q.eq_symm heq) h)
    exact Q.lt_of_eq_right h1 (Q.one_mul_eq _)
  · intro h
    have h1 := (Q.div_lt_iff hden).mpr (Q.lt_of_eq_right h (Q.eq_symm (Q.one_mul_eq _)))
    exact Q.lt_of_eq_left heq h1

/-- Helper chain bound: `aCoeff c k (n + 1 + d) (k - d) ≤ c * x / (1 + (1 + d * c) * x)`
    where `x = aCoeff c k n 1`. -/
private theorem aCoeff_chain_upper {c : Q} {k : Nat} (hc : Q.lt Q.zero c) (n : Nat) :
    ∀ d, d < k →
      let x := aCoeff c k n 1
      Q.le (aCoeff c k (n + 1 + d) (k - d))
           (Q.div (Q.mul c x) (Q.add Q.one (Q.mul (Q.add Q.one (Q.mul (Q.ofNat d) c)) x))) := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.add_zero, Nat.sub_zero]
    have hstep0 : aCoeff c k (n + 1) k = Q.min Q.one (Q.div (Q.mul c (aCoeff c k n 1)) (Q.add Q.one (aCoeff c k n 1))) := by
      simp [aCoeff]
    rw [hstep0]
    have hden : Q.eq (Q.add Q.one (aCoeff c k n 1))
                     (Q.add Q.one (Q.mul (Q.add Q.one (Q.mul (Q.ofNat 0) c)) (aCoeff c k n 1))) := by
      have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
      unfold Q.eq Q.add Q.mul Q.ofNat Q.one; simp only [hcm]; grind
    have h1x : Q.lt Q.zero (Q.add Q.one (aCoeff c k n 1)) :=
      Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.le_of_lt (aCoeff_pos_le_one k hc n 1).1)
    exact Q.le_of_eq_right (Q.min_le_right _ _) (Q.div_eq_div h1x (Q.eq_refl _) hden)
  | succ d ih =>
    intro hdlt
    have hih := ih (by omega)
    have hne : k - (d + 1) ≠ k := by omega
    have hrange : 1 ≤ k - (d + 1) ∧ k - (d + 1) < k := by omega
    have hidx : k - (d + 1) + 1 = k - d := by omega
    have hnidx : n + 1 + (d + 1) = (n + 1 + d) + 1 := by omega
    rw [hnidx]
    have hstep_d : aCoeff c k ((n + 1 + d) + 1) (k - (d + 1)) =
        Q.min Q.one (Q.div (aCoeff c k (n + 1 + d) (k - d)) (Q.add Q.one (aCoeff c k (n + 1 + d) (k - d)))) := by
      simp [aCoeff, hne, hrange, hidx]
    rw [hstep_d]
    have hypos := (aCoeff_pos_le_one k hc (n + 1 + d) (k - d)).1
    have hxpos := (aCoeff_pos_le_one k hc n 1).1
    have hcx : Q.lt Q.zero (Q.mul c (aCoeff c k n 1)) := Q.mul_pos hc hxpos
    have hD : Q.lt Q.zero (Q.add Q.one (Q.mul (Q.add Q.one (Q.mul (Q.ofNat d) c)) (aCoeff c k n 1))) :=
      Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.mul_nonneg
        (Q.add_nonneg Q.zero_le_one (Q.mul_nonneg (Q.zero_le_ofNat d) (Q.le_of_lt hc))) (Q.le_of_lt hxpos))
    have hmono := frac_mono hypos hih
    have hred := div_one_add_div_eq hcx hD
    have hsum : Q.eq (Q.add (Q.add Q.one (Q.mul (Q.add Q.one (Q.mul (Q.ofNat d) c)) (aCoeff c k n 1)))
                            (Q.mul c (aCoeff c k n 1)))
                     (Q.add Q.one (Q.mul (Q.add Q.one (Q.mul (Q.ofNat (d + 1)) c)) (aCoeff c k n 1))) := by
      have hd1 : ((d + 1 : Nat) : Int) = (d : Int) + 1 := by omega
      have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
      unfold Q.eq Q.add Q.mul Q.ofNat Q.one; simp only [hcm]; rw [hd1]; grind
    exact Q.le_trans (Q.min_le_right _ _)
      (Q.le_of_eq_right hmono (Q.eq_trans hred
        (Q.div_eq_div (Q.add_pos_of_pos_of_nonneg hD (Q.le_of_lt hcx)) (Q.eq_refl _) hsum)))

/-- Reciprocal `k`-step contraction: `∃ n, (c + τ) * aCoeff c k n 1 < 1` whenever
    `(c + τ) * (c - 1) < 1 + (k - 1) * c` (`k ≥ 1, c ≥ 1, τ ≥ 0`). -/
theorem aCoeff_converges_below_inv {c τ : Q} {k : Nat}
    (hk : 1 ≤ k) (hc : Q.le Q.one c)
    (hstrict : Q.lt (Q.mul (Q.add c τ) (Q.sub c Q.one)) (Q.add Q.one (Q.mul (Q.ofNat (k - 1)) c))) :
    ∃ n : Nat, Q.lt (Q.mul (Q.add c τ) (aCoeff c k n 1)) Q.one := by
  have hc0 : Q.lt Q.zero c := Q.lt_of_lt_of_le Q.zero_lt_one hc
  let A := Q.add Q.one (Q.mul (Q.ofNat (k - 1)) c)
  have hstep : ∀ n : Nat,
      Q.le (Q.div (Q.add (Q.div Q.one (aCoeff c k n 1)) A) c)
           (Q.div Q.one (aCoeff c k (n + k) 1)) := by
    intro n
    have hch := aCoeff_chain_upper (k := k) hc0 n (k - 1) (by omega)
    have hnk : n + 1 + (k - 1) = n + k := by omega
    have hk1 : k - (k - 1) = 1 := by omega
    rw [hnk, hk1] at hch
    have hx := (aCoeff_pos_le_one k hc0 n 1).1
    have hx2 := (aCoeff_pos_le_one k hc0 (n + k) 1).1
    have hcx : Q.lt Q.zero (Q.mul c (aCoeff c k n 1)) := Q.mul_pos hc0 hx
    have hD : Q.lt Q.zero (Q.add Q.one (Q.mul A (aCoeff c k n 1))) :=
      Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.mul_nonneg
        (Q.add_nonneg Q.zero_le_one (Q.mul_nonneg (Q.zero_le_ofNat _) (Q.le_of_lt hc0))) (Q.le_of_lt hx))
    have hinv : Q.le (Q.div (Q.add Q.one (Q.mul A (aCoeff c k n 1))) (Q.mul c (aCoeff c k n 1)))
                     (Q.div Q.one (aCoeff c k (n + k) 1)) := by
      have h2 : Q.le (Q.mul (aCoeff c k (n + k) 1) (Q.add Q.one (Q.mul A (aCoeff c k n 1))))
                     (Q.mul c (aCoeff c k n 1)) :=
        (Q.le_div_iff hD).mp hch
      rw [Q.div_le_iff hcx]
      have h3 : Q.eq (Q.mul (Q.div Q.one (aCoeff c k (n + k) 1)) (Q.mul c (aCoeff c k n 1)))
                     (Q.div (Q.mul c (aCoeff c k n 1)) (aCoeff c k (n + k) 1)) :=
        Q.eq_trans (Q.mul_comm_eq _ _) (Q.eq_trans (Q.mul_div_assoc_eq hx2)
          (Q.div_eq_div hx2 (Q.mul_one_eq _) (Q.eq_refl _)))
      refine Q.le_of_eq_right ?_ (Q.eq_symm h3)
      rw [Q.le_div_iff hx2]
      exact Q.le_of_eq_left (Q.mul_comm_eq _ _) h2
    have hsplit : Q.eq (Q.div (Q.add (Q.div Q.one (aCoeff c k n 1)) A) c)
                       (Q.div (Q.add Q.one (Q.mul A (aCoeff c k n 1))) (Q.mul c (aCoeff c k n 1))) := by
      have hmid : Q.eq (Q.add (Q.div Q.one (aCoeff c k n 1)) A)
                       (Q.div (Q.add Q.one (Q.mul A (aCoeff c k n 1))) (aCoeff c k n 1)) := by
        have h1 : Q.eq (Q.mul (Q.add (Q.div Q.one (aCoeff c k n 1)) A) (aCoeff c k n 1))
                       (Q.add Q.one (Q.mul A (aCoeff c k n 1))) :=
          Q.eq_trans (Q.right_distrib_eq _ _ _) (Q.add_eq_add (Q.div_mul_cancel hx) (Q.eq_refl _))
        apply Q.le_antisymm_eq
        · rw [Q.le_div_iff hx]; exact Q.le_of_eq h1
        · rw [Q.div_le_iff hx]; exact Q.le_of_eq (Q.eq_symm h1)
      have hdiv2 : Q.eq (Q.div (Q.div (Q.add Q.one (Q.mul A (aCoeff c k n 1))) (aCoeff c k n 1)) c)
                        (Q.div (Q.add Q.one (Q.mul A (aCoeff c k n 1))) (Q.mul c (aCoeff c k n 1))) := by
        apply Q.le_antisymm_eq
        · rw [Q.le_div_iff hcx]
          have h1 : Q.eq (Q.mul (Q.div (Q.div (Q.add Q.one (Q.mul A (aCoeff c k n 1))) (aCoeff c k n 1)) c) (Q.mul c (aCoeff c k n 1)))
                         (Q.add Q.one (Q.mul A (aCoeff c k n 1))) :=
            Q.eq_trans (Q.eq_symm (Q.mul_assoc_eq _ c _))
              (Q.eq_trans (Q.mul_eq_mul (Q.div_mul_cancel hc0) (Q.eq_refl _)) (Q.div_mul_cancel hx))
          exact Q.le_of_eq h1
        · rw [Q.le_div_iff hc0, Q.le_div_iff hx]
          have h1 : Q.eq (Q.mul (Q.mul (Q.div (Q.add Q.one (Q.mul A (aCoeff c k n 1))) (Q.mul c (aCoeff c k n 1))) c) (aCoeff c k n 1))
                         (Q.add Q.one (Q.mul A (aCoeff c k n 1))) :=
            Q.eq_trans (Q.mul_assoc_eq _ c _) (Q.div_mul_cancel hcx)
          exact Q.le_of_eq h1
      exact Q.eq_trans (Q.div_eq_div hc0 hmid (Q.eq_refl c)) hdiv2
    exact Q.le_of_eq_left hsplit hinv
  -- Split `c = 1` vs `c > 1`
  cases Q.lt_or_ge Q.one c with
  | inr hle1 =>
    have hc_eq : Q.eq c Q.one := Q.le_antisymm_eq hle1 hc
    have hA_ge1 : Q.le Q.one A :=
      Q.le_of_eq_left (Q.eq_symm (Q.add_zero_eq Q.one))
        (Q.add_le_add (Q.le_refl Q.one) (Q.mul_nonneg (Q.zero_le_ofNat _) (Q.le_of_lt hc0)))
    have hlin : ∀ m : Nat, Q.le (Q.add Q.one (Q.ofNat m)) (Q.div Q.one (aCoeff c k (m * k) 1)) := by
      intro m; induction m with
      | zero =>
        simp [aCoeff]; exact Q.le_of_eq (by unfold Q.eq Q.add Q.ofNat Q.one Q.div; decide)
      | succ m ih =>
        have hmk : (m + 1) * k = m * k + k := by simp [Nat.succ_mul]
        rw [hmk]
        have hst := hstep (m * k)
        have hdiv1 : Q.eq (Q.div (Q.add (Q.div Q.one (aCoeff c k (m * k) 1)) A) c)
                          (Q.add (Q.div Q.one (aCoeff c k (m * k) 1)) A) :=
          Q.eq_trans (Q.div_eq_div hc0 (Q.eq_refl _) hc_eq)
            (Q.le_antisymm_eq ((Q.div_le_iff Q.zero_lt_one).mpr (Q.le_of_eq (Q.eq_symm (Q.mul_one_eq _))))
                              ((Q.le_div_iff Q.zero_lt_one).mpr (Q.le_of_eq (Q.mul_one_eq _))))
        have h1 : Q.le (Q.add Q.one (Q.ofNat (m + 1))) (Q.add (Q.add Q.one (Q.ofNat m)) Q.one) :=
          Q.le_of_eq (by unfold Q.eq Q.add Q.ofNat Q.one; simp; omega)
        exact Q.le_trans h1 (Q.le_trans (Q.add_le_add ih hA_ge1) (Q.le_of_eq_left (Q.eq_symm hdiv1) hst))
    rcases Q.exists_nat_mul_gt (δ := Q.one) (B := Q.add c τ) Q.zero_lt_one with ⟨m, hm⟩
    refine ⟨m * k, ?_⟩
    have hx := (aCoeff_pos_le_one k hc0 (m * k) 1).1
    have hgt : Q.lt (Q.add c τ) (Q.div Q.one (aCoeff c k (m * k) 1)) :=
      Q.lt_of_lt_of_le (Q.lt_of_lt_of_le (Q.lt_of_eq_right hm (Q.mul_one_eq _))
        (Q.le_of_eq_left (Q.eq_symm (Q.zero_add_eq _)) (Q.add_le_add Q.zero_le_one (Q.le_refl _))))
        (hlin m)
    exact (Q.lt_div_iff hx).mp hgt
  | inl hc1 =>
    have hcm1 : Q.lt Q.zero (Q.sub c Q.one) := Q.sub_pos_of_lt hc1
    let Rstar := Q.div A (Q.sub c Q.one)
    have hRstep : ∀ m : Nat,
        Q.le (Q.sub Rstar (Q.div Q.one (aCoeff c k (m * k) 1)))
             (Q.div (Q.sub Rstar Q.one) (Q.pow c m)) := by
      intro m; induction m with
      | zero =>
        simp [aCoeff, Q.pow]
        have h1 : Q.eq (Q.div Q.one Q.one) Q.one := by unfold Q.eq Q.div Q.one; decide
        have h2 : Q.eq (Q.div (Q.sub Rstar Q.one) Q.one) (Q.sub Rstar Q.one) :=
          Q.le_antisymm_eq ((Q.div_le_iff Q.zero_lt_one).mpr (Q.le_of_eq (Q.eq_symm (Q.mul_one_eq _))))
                           ((Q.le_div_iff Q.zero_lt_one).mpr (Q.le_of_eq (Q.mul_one_eq _)))
        exact Q.le_of_eq (Q.eq_trans (Q.sub_eq_sub (Q.eq_refl _) h1) (Q.eq_symm h2))
      | succ m ih =>
        have hmk : (m + 1) * k = m * k + k := by simp [Nat.succ_mul]
        rw [hmk]
        have hst := hstep (m * k)
        have hAlg : Q.eq (Q.sub Rstar (Q.div (Q.add (Q.div Q.one (aCoeff c k (m * k) 1)) A) c))
                         (Q.div (Q.sub Rstar (Q.div Q.one (aCoeff c k (m * k) 1))) c) := by
          have hRc : Q.eq (Q.sub (Q.mul Rstar c) A) Rstar := by
            have h1 : Q.eq (Q.mul Rstar (Q.sub c Q.one)) A := Q.div_mul_cancel hcm1
            have h2 : Q.eq (Q.sub (Q.mul Rstar c) Rstar) (Q.mul Rstar (Q.sub c Q.one)) := by
              have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
              unfold Q.eq Q.sub Q.mul Q.one; simp only [hcm]; grind
            have h3 : Q.eq (Q.sub (Q.mul Rstar c) Rstar) A := Q.eq_trans h2 h1
            have h4 : Q.eq (Q.mul Rstar c) (Q.add A Rstar) :=
              Q.eq_trans (Q.eq_symm (Q.sub_add_cancel_eq (Q.mul Rstar c) Rstar)) (Q.add_eq_add h3 (Q.eq_refl Rstar))
            exact Q.eq_trans (Q.sub_eq_sub h4 (Q.eq_refl A))
              (Q.eq_trans (Q.sub_eq_sub (Q.add_comm_eq A Rstar) (Q.eq_refl A)) (Q.add_sub_cancel_eq Rstar A))
          apply Q.le_antisymm_eq
          · rw [Q.le_div_iff hc0]
            have hmul : Q.eq (Q.mul (Q.sub Rstar (Q.div (Q.add (Q.div Q.one (aCoeff c k (m * k) 1)) A) c)) c)
                             (Q.sub (Q.mul Rstar c) (Q.add (Q.div Q.one (aCoeff c k (m * k) 1)) A)) := by
              have hdist : ∀ x y : Q, Q.eq (Q.mul (Q.sub x y) c) (Q.sub (Q.mul x c) (Q.mul y c)) := fun x y => by
                have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
                unfold Q.eq Q.mul Q.sub; simp only [hcm]; grind
              exact Q.eq_trans (hdist _ _) (Q.sub_eq_sub (Q.eq_refl _) (Q.div_mul_cancel hc0))
            have hre : Q.eq (Q.sub (Q.mul Rstar c) (Q.add (Q.div Q.one (aCoeff c k (m * k) 1)) A))
                            (Q.sub (Q.sub (Q.mul Rstar c) A) (Q.div Q.one (aCoeff c k (m * k) 1))) := by
              have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
              unfold Q.eq Q.sub Q.add; simp only [hcm]; grind
            exact Q.le_of_eq (Q.eq_trans hmul (Q.eq_trans hre (Q.sub_eq_sub hRc (Q.eq_refl _))))
          · rw [Q.div_le_iff hc0]
            have hmul : Q.eq (Q.mul (Q.sub Rstar (Q.div (Q.add (Q.div Q.one (aCoeff c k (m * k) 1)) A) c)) c)
                             (Q.sub (Q.mul Rstar c) (Q.add (Q.div Q.one (aCoeff c k (m * k) 1)) A)) := by
              have hdist : ∀ x y : Q, Q.eq (Q.mul (Q.sub x y) c) (Q.sub (Q.mul x c) (Q.mul y c)) := fun x y => by
                have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
                unfold Q.eq Q.mul Q.sub; simp only [hcm]; grind
              exact Q.eq_trans (hdist _ _) (Q.sub_eq_sub (Q.eq_refl _) (Q.div_mul_cancel hc0))
            have hre : Q.eq (Q.sub (Q.mul Rstar c) (Q.add (Q.div Q.one (aCoeff c k (m * k) 1)) A))
                            (Q.sub (Q.sub (Q.mul Rstar c) A) (Q.div Q.one (aCoeff c k (m * k) 1))) := by
              have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
              unfold Q.eq Q.sub Q.add; simp only [hcm]; grind
            exact Q.le_of_eq (Q.eq_symm (Q.eq_trans hmul (Q.eq_trans hre (Q.sub_eq_sub hRc (Q.eq_refl _)))))
        have h1 : Q.le (Q.sub Rstar (Q.div Q.one (aCoeff c k (m * k + k) 1)))
                       (Q.div (Q.sub Rstar (Q.div Q.one (aCoeff c k (m * k) 1))) c) :=
          Q.le_of_eq_right (Q.sub_le_sub (Q.le_refl Rstar) hst) hAlg
        have h2 := Q.div_le_div_of_pos_right hc0 ih
        have hdivdiv : Q.eq (Q.div (Q.div (Q.sub Rstar Q.one) (Q.pow c m)) c)
                            (Q.div (Q.sub Rstar Q.one) (Q.pow c (m + 1))) := by
          have hpm := Q.pow_pos hc0 m
          have hpm1 := Q.pow_pos hc0 (m + 1)
          apply Q.le_antisymm_eq
          · rw [Q.le_div_iff hpm1]
            have hmul : Q.eq (Q.mul (Q.div (Q.div (Q.sub Rstar Q.one) (Q.pow c m)) c) (Q.mul c (Q.pow c m)))
                             (Q.sub Rstar Q.one) :=
              Q.eq_trans (Q.eq_symm (Q.mul_assoc_eq _ c _))
                (Q.eq_trans (Q.mul_eq_mul (Q.div_mul_cancel hc0) (Q.eq_refl _)) (Q.div_mul_cancel hpm))
            exact Q.le_of_eq hmul
          · rw [Q.le_div_iff hc0, Q.le_div_iff hpm]
            have hmul : Q.eq (Q.mul (Q.mul (Q.div (Q.sub Rstar Q.one) (Q.pow c (m + 1))) c) (Q.pow c m))
                             (Q.sub Rstar Q.one) :=
              Q.eq_trans (Q.mul_assoc_eq _ c _) (Q.div_mul_cancel hpm1)
            exact Q.le_of_eq hmul
        exact Q.le_trans h1 (Q.le_of_eq_right h2 hdivdiv)
    have hct_lt : Q.lt (Q.add c τ) Rstar := (Q.lt_div_iff hcm1).mpr hstrict
    have hgap : Q.lt Q.zero (Q.sub Rstar (Q.add c τ)) := Q.sub_pos_of_lt hct_lt
    rcases Q.exists_pow_gt (B := Q.div (Q.sub Rstar Q.one) (Q.sub Rstar (Q.add c τ))) hc1 with ⟨m, hm⟩
    refine ⟨m * k, ?_⟩
    have hpm := Q.pow_pos hc0 m
    have hbound : Q.lt (Q.div (Q.sub Rstar Q.one) (Q.pow c m)) (Q.sub Rstar (Q.add c τ)) := by
      rw [Q.div_lt_iff hpm]
      have h1 := (Q.div_lt_iff hgap).mp hm
      exact Q.lt_of_eq_right h1 (Q.mul_comm_eq (Q.pow c m) _)
    have hsub_lt : Q.lt (Q.sub Rstar (Q.div Q.one (aCoeff c k (m * k) 1))) (Q.sub Rstar (Q.add c τ)) :=
      Q.lt_of_le_of_lt (hRstep m) hbound
    have hgt : Q.lt (Q.add c τ) (Q.div Q.one (aCoeff c k (m * k) 1)) := by
      have hpos := Q.sub_pos_of_lt hsub_lt
      have heq : Q.eq (Q.sub (Q.sub Rstar (Q.add c τ)) (Q.sub Rstar (Q.div Q.one (aCoeff c k (m * k) 1))))
                      (Q.sub (Q.div Q.one (aCoeff c k (m * k) 1)) (Q.add c τ)) := by
        have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
        unfold Q.eq Q.sub; simp only [hcm]; grind
      exact Q.lt_of_sub_pos (Q.lt_of_eq_right hpos heq)
    exact (Q.lt_div_iff (aCoeff_pos_le_one k hc0 (m * k) 1).1).mp hgt

/-- Constructive watch-block processing schedule of Paper 11 Theorem 3.8:
    returns `(rules, g)` where `g` blocks remain above `rest` with all exponents `≤ aCoeff c k n j * t`. -/
def buildShrink (c : Q) (k : Nat) : Nat → Nat → Q → List S4Rule × Nat
  | 0, _, _ => ([], 1)
  | n + 1, j, t =>
      if Q.le Q.one (aCoeff c k (n + 1) j) then ([], 1)
      else if j = k then
        let p := aCoeff c k n 1
        let z := Q.div (Q.mul t p) (Q.add Q.one p)
        let (sub, g) := buildShrink c k n 1 (Q.sub t z)
        (S4Rule.Split z :: sub ++ [S4Rule.Elim g], 1)
      else
        let p := aCoeff c k n (j + 1)
        let z := Q.div (Q.mul t p) (Q.add Q.one p)
        let (sub, g) := buildShrink c k n (j + 1) (Q.sub t z)
        (S4Rule.Split z :: sub, g + 1)

theorem buildShrink_sound {c τ θ : Q} {k : Nat}
    (hk : 1 ≤ k) (hc : Q.le Q.one c) :
    ∀ (n j : Nat) (t : Q) (rest : List (Q × Q)),
      1 ≤ j → j ≤ k → Q.lt Q.zero t →
      let (rs, g) := buildShrink c k n j t
      1 ≤ g ∧ j + g - 1 ≤ k ∧
      ∃ top kern',
        s4Exec c τ Q.zero θ k { stk := (Q.zero, Q.zero) :: rest, kern := Kernel.Reach t Q.zero } rs =
          some { stk := top ++ rest, kern := kern' } ∧
        top.length = g ∧
        Q.le (blockListMax (kernExp kern') top) (Q.mul (aCoeff c k n j) t) := by
  have hc0 : Q.lt Q.zero c := Q.lt_of_lt_of_le Q.zero_lt_one hc
  intro n
  induction n with
  | zero =>
    intro j t rest hj1 hjk ht0
    refine ⟨Nat.le_refl 1, by omega, [(Q.zero, Q.zero)], Kernel.Reach t Q.zero, rfl, rfl, ?_⟩
    have hmax : Q.le (Q.max t Q.zero) t := Q.max_le (Q.le_refl t) (Q.le_of_lt ht0)
    have h1 : Q.le (blockListMax (Q.max t Q.zero) [(Q.zero, Q.zero)]) t :=
      blockListMax_le hmax (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp; exact ⟨Q.le_of_lt ht0, Q.le_of_lt ht0⟩)
    exact Q.le_of_eq_right h1 (Q.eq_symm (Q.one_mul_eq t))
  | succ n ih =>
    intro j t rest hj1 hjk ht0
    dsimp only [buildShrink]
    by_cases hge1 : Q.le Q.one (aCoeff c k (n + 1) j)
    · simp only [hge1, ite_true]
      refine ⟨Nat.le_refl 1, by omega, [(Q.zero, Q.zero)], Kernel.Reach t Q.zero, rfl, rfl, ?_⟩
      have hmax : Q.le (Q.max t Q.zero) t := Q.max_le (Q.le_refl t) (Q.le_of_lt ht0)
      have h1 : Q.le (blockListMax (Q.max t Q.zero) [(Q.zero, Q.zero)]) t :=
        blockListMax_le hmax (fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp; exact ⟨Q.le_of_lt ht0, Q.le_of_lt ht0⟩)
      exact Q.le_trans h1 (Q.le_of_eq_left (Q.eq_symm (Q.one_mul_eq t))
        (Q.mul_le_mul_of_nonneg_right (Q.le_of_lt ht0) hge1))
    · simp only [hge1, ite_false]
      have hlt1 : Q.lt (aCoeff c k (n + 1) j) Q.one := Q.lt_of_not_le hge1
      by_cases hjk_eq : j = k
      · simp only [hjk_eq, ite_true]
        subst j
        let p := aCoeff c k n 1
        have hp := (aCoeff_pos_le_one k hc0 n 1).1
        have h1p := Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.le_of_lt hp)
        let z := Q.div (Q.mul t p) (Q.add Q.one p)
        have hz0 : Q.lt Q.zero z := Q.div_pos (Q.mul_pos ht0 hp) h1p
        have hzt : Q.lt z t := by
          rw [Q.div_lt_iff h1p]
          have h1 : Q.lt (Q.mul t p) (Q.add t (Q.mul t p)) :=
            Q.lt_of_eq_left (Q.eq_symm (Q.zero_add_eq _)) (Q.add_lt_add_of_lt_of_le ht0 (Q.le_refl _))
          exact Q.lt_of_eq_right h1 (Q.eq_symm (Q.eq_trans (Q.left_distrib_eq t Q.one p)
            (Q.add_eq_add (Q.mul_one_eq t) (Q.eq_refl _))))
        have htz_pos : Q.lt Q.zero (Q.sub t z) := Q.sub_pos_of_lt hzt
        have hpz : Q.eq (Q.mul p (Q.sub t z)) z := by
          have h1 : Q.eq (Q.add (Q.mul p (Q.sub t z)) (Q.mul p z)) (Q.mul p t) := by
            have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
            unfold Q.eq Q.add Q.mul Q.sub; simp only [hcm]; grind
          have h2 : Q.eq (Q.mul z (Q.add Q.one p)) (Q.mul t p) := Q.div_mul_cancel h1p
          have h3 : Q.eq (Q.add z (Q.mul p z)) (Q.mul p t) :=
            Q.eq_trans (Q.eq_trans (Q.add_eq_add (Q.eq_symm (Q.mul_one_eq z)) (Q.mul_comm_eq p z))
              (Q.eq_symm (Q.left_distrib_eq z Q.one p))) (Q.eq_trans h2 (Q.mul_comm_eq t p))
          have h4 := Q.eq_trans h1 (Q.eq_symm h3)
          have h5 := Q.sub_eq_sub h4 (Q.eq_refl (Q.mul p z))
          exact Q.eq_trans (Q.eq_symm (Q.add_sub_cancel_eq _ _)) (Q.eq_trans h5 (Q.add_sub_cancel_eq _ _))
        have hih := ih 1 (Q.sub t z) ((Q.max Q.zero (Q.add z Q.zero), Q.max Q.zero (Q.add z Q.zero)) :: rest)
          (Nat.le_refl 1) hk htz_pos
        dsimp only at hih ⊢
        rcases hpair : buildShrink c k n 1 (Q.sub t z) with ⟨sub, g⟩
        rw [hpair] at hih
        dsimp only at hih ⊢
        rcases hih with ⟨hg1, hgk, top', kern', hex', hlen', hmeas'⟩
        have hsplit_step : s4Step c τ Q.zero θ k
            (Line.mk ((Q.zero, Q.zero) :: rest) (Kernel.Reach t Q.zero)) (S4Rule.Split z) =
            some (Line.mk ((Q.zero, Q.max Q.zero Q.zero) ::
              (Q.max Q.zero (Q.add z Q.zero), Q.max Q.zero (Q.add z Q.zero)) :: rest)
              (Kernel.Reach (Q.sub t z) Q.zero)) := by
          simp only [s4Step, hz0, hzt, and_self, ite_true]
        have h0max : Q.max Q.zero Q.zero = Q.zero := by unfold Q.max; simp [Q.le_refl]
        rw [h0max] at hsplit_step
        have hzs_eq : Q.eq (Q.max Q.zero (Q.add z Q.zero)) z :=
          Q.eq_trans (Q.max_eq_right (Q.le_of_eq_right (Q.le_of_lt hz0) (Q.eq_symm (Q.add_zero_eq z))))
            (Q.add_zero_eq z)
        have hdrop : (top' ++ (Q.max Q.zero (Q.add z Q.zero), Q.max Q.zero (Q.add z Q.zero)) :: rest).drop g =
            (Q.max Q.zero (Q.add z Q.zero), Q.max Q.zero (Q.add z Q.zero)) :: rest := by
          rw [← hlen']; exact drop_append_self top' _
        have htake : (top' ++ (Q.max Q.zero (Q.add z Q.zero), Q.max Q.zero (Q.add z Q.zero)) :: rest).take g = top' := by
          rw [← hlen']; exact take_append_self top' _
        have hlen_ge : g + 1 ≤ (top' ++ (Q.max Q.zero (Q.add z Q.zero), Q.max Q.zero (Q.add z Q.zero)) :: rest).length := by
          simp [hlen']
        let m_val := blockListMax (Q.max (kernExp kern') (Q.max Q.zero (Q.add z Q.zero))) top'
        have hm_le : Q.le m_val z := by
          have hker_le : Q.le (kernExp kern') z :=
            Q.le_trans (blockListMax_ge_acc _ _) (Q.le_of_eq_right hmeas' hpz)
          apply blockListMax_le (Q.max_le hker_le (Q.le_of_eq hzs_eq))
          intro q hq
          have hq1 := blockListMax_ge_mem (acc := kernExp kern') hq
          exact ⟨Q.le_trans hq1.1 (Q.le_of_eq_right hmeas' hpz),
                 Q.le_trans hq1.2 (Q.le_of_eq_right hmeas' hpz)⟩
        have ha_eq : Q.eq (aCoeff c k (n + 1) k) (Q.div (Q.mul c p) (Q.add Q.one p)) := by
          unfold aCoeff at hlt1 ⊢; simp only [ite_true] at hlt1 ⊢
          unfold Q.min at hlt1 ⊢
          split at hlt1
          · exact False.elim (Q.not_lt_of_le (Q.le_refl Q.one) hlt1)
          · rename_i hnot; simp only [hnot, ite_false]; exact Q.eq_refl _
        have hcz_eq : Q.eq (Q.mul c z) (Q.mul (aCoeff c k (n + 1) k) t) := by
          have h1 : Q.eq (Q.mul c z) (Q.div (Q.mul c (Q.mul t p)) (Q.add Q.one p)) := Q.mul_div_assoc_eq h1p
          have h2 : Q.eq (Q.mul (Q.div (Q.mul c p) (Q.add Q.one p)) t) (Q.div (Q.mul (Q.mul c p) t) (Q.add Q.one p)) :=
            Q.eq_trans (Q.mul_comm_eq _ t) (Q.eq_trans (Q.mul_div_assoc_eq h1p)
              (Q.div_eq_div h1p (Q.mul_comm_eq t _) (Q.eq_refl _)))
          have h3 : Q.eq (Q.mul c (Q.mul t p)) (Q.mul (Q.mul c p) t) := by
            have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
            unfold Q.eq Q.mul; simp only [hcm]; grind
          exact Q.eq_trans h1 (Q.eq_trans (Q.div_eq_div h1p h3 (Q.eq_refl _))
            (Q.eq_trans (Q.eq_symm h2) (Q.mul_eq_mul (Q.eq_symm ha_eq) (Q.eq_refl t))))
        have helim : s4Step c τ Q.zero θ k
            (Line.mk (top' ++ (Q.max Q.zero (Q.add z Q.zero), Q.max Q.zero (Q.add z Q.zero)) :: rest) kern')
            (S4Rule.Elim g) =
            some (Line.mk ((Q.max Q.zero (Q.add z Q.zero), Q.max Q.zero (Q.add z Q.zero)) :: rest)
              (Kernel.Det (Q.mul c m_val))) := by
          have hcond : 1 ≤ g ∧ g ≤ k ∧ g + 1 ≤ (top' ++ (Q.max Q.zero (Q.add z Q.zero), Q.max Q.zero (Q.add z Q.zero)) :: rest).length :=
            ⟨hg1, by omega, hlen_ge⟩
          simp only [s4Step, hcond, and_self, ite_true, hdrop, htake]; rfl
        refine ⟨Nat.le_refl 1, by omega, [(Q.max Q.zero (Q.add z Q.zero), Q.max Q.zero (Q.add z Q.zero))],
                Kernel.Det (Q.mul c m_val), ?_, rfl, ?_⟩
        · change s4Exec c τ Q.zero θ k (Line.mk ((Q.zero, Q.zero) :: rest) (Kernel.Reach t Q.zero))
            (S4Rule.Split z :: sub ++ [S4Rule.Elim g]) = _
          simp only [List.cons_append, s4Exec]; rw [hsplit_step]
          exact s4Exec_append hex' (by simp [s4Exec, helim])
        · have hcm_le : Q.le (Q.mul c m_val) (Q.mul (aCoeff c k (n + 1) k) t) :=
            Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) hm_le) hcz_eq
          have hz_le_cz : Q.le z (Q.mul (aCoeff c k (n + 1) k) t) :=
            Q.le_of_eq_right (Q.le_of_eq_left (Q.eq_symm (Q.one_mul_eq z))
              (Q.mul_le_mul_of_nonneg_right (Q.le_of_lt hz0) hc)) hcz_eq
          apply blockListMax_le hcm_le
          intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          subst hq
          exact ⟨Q.le_of_eq_left hzs_eq hz_le_cz, Q.le_of_eq_left hzs_eq hz_le_cz⟩
      · simp only [hjk_eq, ite_false]
        have hjlt : j < k := by omega
        let p := aCoeff c k n (j + 1)
        have hp := (aCoeff_pos_le_one k hc0 n (j + 1)).1
        have h1p := Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.le_of_lt hp)
        let z := Q.div (Q.mul t p) (Q.add Q.one p)
        have hz0 : Q.lt Q.zero z := Q.div_pos (Q.mul_pos ht0 hp) h1p
        have hzt : Q.lt z t := by
          rw [Q.div_lt_iff h1p]
          have h1 : Q.lt (Q.mul t p) (Q.add t (Q.mul t p)) :=
            Q.lt_of_eq_left (Q.eq_symm (Q.zero_add_eq _)) (Q.add_lt_add_of_lt_of_le ht0 (Q.le_refl _))
          exact Q.lt_of_eq_right h1 (Q.eq_symm (Q.eq_trans (Q.left_distrib_eq t Q.one p)
            (Q.add_eq_add (Q.mul_one_eq t) (Q.eq_refl _))))
        have htz_pos : Q.lt Q.zero (Q.sub t z) := Q.sub_pos_of_lt hzt
        have hpz : Q.eq (Q.mul p (Q.sub t z)) z := by
          have h1 : Q.eq (Q.add (Q.mul p (Q.sub t z)) (Q.mul p z)) (Q.mul p t) := by
            have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
            unfold Q.eq Q.add Q.mul Q.sub; simp only [hcm]; grind
          have h2 : Q.eq (Q.mul z (Q.add Q.one p)) (Q.mul t p) := Q.div_mul_cancel h1p
          have h3 : Q.eq (Q.add z (Q.mul p z)) (Q.mul p t) :=
            Q.eq_trans (Q.eq_trans (Q.add_eq_add (Q.eq_symm (Q.mul_one_eq z)) (Q.mul_comm_eq p z))
              (Q.eq_symm (Q.left_distrib_eq z Q.one p))) (Q.eq_trans h2 (Q.mul_comm_eq t p))
          have h4 := Q.eq_trans h1 (Q.eq_symm h3)
          have h5 := Q.sub_eq_sub h4 (Q.eq_refl (Q.mul p z))
          exact Q.eq_trans (Q.eq_symm (Q.add_sub_cancel_eq _ _)) (Q.eq_trans h5 (Q.add_sub_cancel_eq _ _))
        have hih := ih (j + 1) (Q.sub t z) ((Q.max Q.zero (Q.add z Q.zero), Q.max Q.zero (Q.add z Q.zero)) :: rest)
          (by omega) (by omega) htz_pos
        dsimp only at hih ⊢
        rcases hpair : buildShrink c k n (j + 1) (Q.sub t z) with ⟨sub, g⟩
        rw [hpair] at hih
        dsimp only at hih ⊢
        rcases hih with ⟨hg1, hgk, top', kern', hex', hlen', hmeas'⟩
        have hsplit_step : s4Step c τ Q.zero θ k
            (Line.mk ((Q.zero, Q.zero) :: rest) (Kernel.Reach t Q.zero)) (S4Rule.Split z) =
            some (Line.mk ((Q.zero, Q.max Q.zero Q.zero) ::
              (Q.max Q.zero (Q.add z Q.zero), Q.max Q.zero (Q.add z Q.zero)) :: rest)
              (Kernel.Reach (Q.sub t z) Q.zero)) := by
          simp only [s4Step, hz0, hzt, and_self, ite_true]
        have h0max : Q.max Q.zero Q.zero = Q.zero := by unfold Q.max; simp [Q.le_refl]
        rw [h0max] at hsplit_step
        have hzs_eq : Q.eq (Q.max Q.zero (Q.add z Q.zero)) z :=
          Q.eq_trans (Q.max_eq_right (Q.le_of_eq_right (Q.le_of_lt hz0) (Q.eq_symm (Q.add_zero_eq z))))
            (Q.add_zero_eq z)
        have ha_eq : Q.eq (aCoeff c k (n + 1) j) (Q.div p (Q.add Q.one p)) := by
          unfold aCoeff at hlt1 ⊢; simp only [hjk_eq, hj1, hjlt, and_self, ite_false, ite_true] at hlt1 ⊢
          unfold Q.min at hlt1 ⊢
          split at hlt1
          · exact False.elim (Q.not_lt_of_le (Q.le_refl Q.one) hlt1)
          · rename_i hnot; simp only [hnot, ite_false]; exact Q.eq_refl _
        have hz_eq : Q.eq z (Q.mul (aCoeff c k (n + 1) j) t) :=
          Q.eq_trans (Q.eq_symm (Q.mul_div_assoc_eq h1p))
            (Q.eq_trans (Q.mul_comm_eq t _) (Q.mul_eq_mul (Q.eq_symm ha_eq) (Q.eq_refl t)))
        refine ⟨by omega, by omega, top' ++ [(Q.max Q.zero (Q.add z Q.zero), Q.max Q.zero (Q.add z Q.zero))],
                kern', ?_, by simp [hlen'], ?_⟩
        · change s4Exec c τ Q.zero θ k (Line.mk ((Q.zero, Q.zero) :: rest) (Kernel.Reach t Q.zero)) (S4Rule.Split z :: sub) = _
          simp only [s4Exec]; rw [hsplit_step, List.append_assoc]; exact hex'
        · rw [blockListMax_append]
          apply blockListMax_le (Q.le_of_eq_right hmeas' (Q.eq_trans hpz hz_eq))
          intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          subst hq
          exact ⟨Q.le_of_eq (Q.eq_trans hzs_eq hz_eq), Q.le_of_eq (Q.eq_trans hzs_eq hz_eq)⟩

/-- Full constructive `e = 0` `S4⁺` acceptance for ALL `k ≥ 1, c ≥ 1, τ ≥ 0, θ ≥ 0`
    whenever `(c + τ) * (c - 1) < 1 + (k - 1) * c`. -/
theorem s4plus_e0_constructive_accept {c τ θ : Q} {k : Nat}
    (hk : 1 ≤ k) (hc : Q.le Q.one c) (hτ : Q.le Q.zero τ) (hθ : Q.le Q.zero θ)
    (hstrict : Q.lt (Q.mul (Q.add c τ) (Q.sub c Q.one)) (Q.add Q.one (Q.mul (Q.ofNat (k - 1)) c))) :
    ∃ rules : List S4Rule, s4Accepted c τ Q.zero θ k rules := by
  have hc0 : Q.lt Q.zero c := Q.lt_of_lt_of_le Q.zero_lt_one hc
  have hct0 : Q.lt Q.zero (Q.add c τ) := Q.add_pos_of_pos_of_nonneg hc0 hτ
  rcases aCoeff_converges_below_inv hk hc hstrict with ⟨n, hn⟩
  let ρ := Q.mul (Q.add c τ) (aCoeff c k n 1)
  have hρpos : Q.lt Q.zero ρ := Q.mul_pos hct0 (aCoeff_pos_le_one k hc0 n 1).1
  have hρlt1 : Q.lt ρ Q.one := hn
  have hinv_gt1 : Q.lt Q.one (Q.div Q.one ρ) :=
    (Q.lt_div_iff hρpos).mpr (Q.lt_of_eq_left (Q.one_mul_eq ρ) hρlt1)
  -- Helper: from `[(0, 0), (0, 0)]`, `Reach t 0` with `c * t < (1/ρ)^R`, accepted proof exists!
  have hloop : ∀ (R : Nat) (t : Q), Q.le Q.zero t → Q.lt (Q.mul c t) (Q.pow (Q.div Q.one ρ) R) →
      ∃ rules finalLine,
        s4Exec c τ Q.zero θ k { stk := [(Q.zero, Q.zero), (Q.zero, Q.zero)], kern := Kernel.Reach t Q.zero } rules =
          some finalLine ∧ isAccepted k finalLine := by
    intro R
    induction R with
    | zero =>
      intro t ht0 hct_lt
      have hct1 : Q.lt (Q.mul c t) Q.one := hct_lt
      by_cases hk1 : k = 1
      · subst hk1
        refine ⟨[S4Rule.Elim 1], { stk := [(Q.zero, Q.zero)], kern := Kernel.Det (Q.mul c (blockListMax (Q.max (Q.max t Q.zero) Q.zero) [(Q.zero, Q.zero)])) }, ?_, Nat.le_refl 1, ?_⟩
        · simp [s4Exec, s4Step, kernExp]
        · have hm_le : Q.le (blockListMax (Q.max (Q.max t Q.zero) Q.zero) [(Q.zero, Q.zero)]) t :=
            blockListMax_le (Q.max_le (Q.max_le (Q.le_refl t) ht0) ht0)
              (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact ⟨ht0, ht0⟩)
          have hcm_lt : Q.lt (Q.mul c (blockListMax (Q.max (Q.max t Q.zero) Q.zero) [(Q.zero, Q.zero)])) Q.one :=
            Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) hm_le) hct1
          have hmeas : Q.le (lineMeasure { stk := [(Q.zero, Q.zero)], kern := Kernel.Det (Q.mul c (blockListMax (Q.max (Q.max t Q.zero) Q.zero) [(Q.zero, Q.zero)])) })
                            (Q.mul c (blockListMax (Q.max (Q.max t Q.zero) Q.zero) [(Q.zero, Q.zero)])) :=
            blockListMax_le (Q.le_refl _) (fun p hp => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
              have h0 : Q.le Q.zero (Q.mul c (blockListMax (Q.max (Q.max t Q.zero) Q.zero) [(Q.zero, Q.zero)])) :=
                Q.mul_nonneg (Q.le_of_lt hc0) (Q.le_trans (Q.le_trans (Q.le_trans ht0 (Q.le_max_left t Q.zero)) (Q.le_max_left _ Q.zero)) (blockListMax_ge_acc _ _))
              exact ⟨h0, h0⟩)
          exact Q.lt_of_le_of_lt hmeas hcm_lt
      · have hk2 : 2 ≤ k := by omega
        refine ⟨[], { stk := [(Q.zero, Q.zero), (Q.zero, Q.zero)], kern := Kernel.Reach t Q.zero }, rfl, hk2, ?_⟩
        have ht1 : Q.lt t Q.one :=
          Q.lt_of_le_of_lt (Q.le_of_eq_left (Q.eq_symm (Q.one_mul_eq t)) (Q.mul_le_mul_of_nonneg_right ht0 hc)) hct1
        have hmeas : Q.le (lineMeasure { stk := [(Q.zero, Q.zero), (Q.zero, Q.zero)], kern := Kernel.Reach t Q.zero }) t :=
          blockListMax_le (Q.max_le (Q.le_refl t) ht0)
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> exact ⟨ht0, ht0⟩)
        exact Q.lt_of_le_of_lt hmeas ht1
    | succ R ih =>
      intro t ht0 hct_lt
      cases Q.lt_or_ge (Q.mul c t) Q.one with
      | inl hct1 =>
        exact ih t ht0 (Q.lt_of_lt_of_le hct1 (Q.pow_ge_one (Q.le_of_lt hinv_gt1) R))
      | inr hct_ge1 =>
        have ht_pos : Q.lt Q.zero t := by
          cases Q.lt_or_ge Q.zero t with
          | inl h => exact h
          | inr hle =>
            have h0 : Q.le (Q.mul c t) Q.zero :=
              Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) hle) (Q.mul_zero_eq c)
            exact False.elim (Q.not_lt_of_le (Q.le_trans hct_ge1 h0) Q.zero_lt_one)
        have hsh := buildShrink_sound (τ := τ) (θ := θ) hk hc n 1 t [(Q.zero, Q.zero)] (Nat.le_refl 1) hk ht_pos
        dsimp only at hsh
        rcases hpair : buildShrink c k n 1 t with ⟨rs, g⟩
        rw [hpair] at hsh; dsimp only at hsh
        rcases hsh with ⟨hg1, hgk, top, kern', hex_rs, hlen_top, hmeas_top⟩
        have hdrop : (top ++ [(Q.zero, Q.zero)]).drop g = [(Q.zero, Q.zero)] := by
          rw [← hlen_top]; exact drop_append_self top _
        have htake : (top ++ [(Q.zero, Q.zero)]).take g = top := by
          rw [← hlen_top]; exact take_append_self top _
        have hlen_ge : g + 1 ≤ (top ++ [(Q.zero, Q.zero)]).length := by simp [hlen_top]
        let m_val := blockListMax (Q.max (kernExp kern') Q.zero) top
        have hnn0 : LineNonneg { stk := [(Q.zero, Q.zero), (Q.zero, Q.zero)], kern := Kernel.Reach t Q.zero } :=
          ⟨fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> exact ⟨Q.le_refl _, Q.le_refl _⟩,
           ht0, Q.le_refl Q.zero⟩
        have hker_nn : Q.le Q.zero (kernExp kern') :=
          kernExp_nonneg (s4Exec_nonneg (Q.le_of_lt hc0) hτ (Q.le_refl Q.zero) hθ hnn0 hex_rs)
        have hm_eq : Q.le m_val (Q.mul (aCoeff c k n 1) t) :=
          Q.le_trans (blockListMax_mono (Q.max_le (Q.le_refl _) hker_nn)) hmeas_top
        have hre : s4Step c τ Q.zero θ k { stk := top ++ [(Q.zero, Q.zero)], kern := kern' } (S4Rule.ReEntry g) =
            some { stk := [(Q.zero, Q.max Q.zero (Q.mul m_val Q.zero)), (Q.max Q.zero (Q.mul m_val Q.zero), Q.max Q.zero (Q.mul m_val Q.zero))],
                   kern := Kernel.Reach (Q.add (Q.mul (Q.add c τ) m_val) (Q.mul θ Q.zero)) (Q.mul m_val Q.zero) } := by
          have hcond : 1 ≤ g ∧ g ≤ k ∧ g + 1 ≤ (top ++ [(Q.zero, Q.zero)]).length := ⟨hg1, by omega, hlen_ge⟩
          simp only [s4Step, hcond, and_self, ite_true, hdrop, htake]; rfl
        let t' := Q.add (Q.mul (Q.add c τ) m_val) (Q.mul θ Q.zero)
        have ht'_eq : Q.eq t' (Q.mul (Q.add c τ) m_val) :=
          Q.eq_trans (Q.add_eq_add (Q.eq_refl _) (Q.mul_zero_eq θ)) (Q.add_zero_eq _)
        have ht'_le : Q.le t' (Q.mul ρ t) :=
          Q.le_of_eq_left ht'_eq
            (Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hct0) hm_eq) (Q.eq_symm (Q.mul_assoc_eq _ _ _)))
        have ht'_nn : Q.le Q.zero t' :=
          Q.le_of_eq_right (Q.mul_nonneg (Q.le_of_lt hct0) (Q.le_trans (Q.le_trans hker_nn (Q.le_max_left _ _)) (blockListMax_ge_acc _ _))) (Q.eq_symm ht'_eq)
        have hct'_lt : Q.lt (Q.mul c t') (Q.pow (Q.div Q.one ρ) R) := by
          have h1 : Q.le (Q.mul c t') (Q.mul ρ (Q.mul c t)) :=
            Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) ht'_le)
              (Q.eq_trans (Q.eq_symm (Q.mul_assoc_eq c ρ t))
                (Q.eq_trans (Q.mul_eq_mul (Q.mul_comm_eq c ρ) (Q.eq_refl t)) (Q.mul_assoc_eq ρ c t)))
          have h2 : Q.lt (Q.mul ρ (Q.mul c t)) (Q.mul ρ (Q.pow (Q.div Q.one ρ) (R + 1))) :=
            Q.mul_lt_mul_of_pos_left hρpos hct_lt
          have h3 : Q.eq (Q.mul ρ (Q.pow (Q.div Q.one ρ) (R + 1))) (Q.pow (Q.div Q.one ρ) R) :=
            Q.eq_trans (Q.eq_symm (Q.mul_assoc_eq ρ (Q.div Q.one ρ) _))
              (Q.eq_trans (Q.mul_eq_mul (Q.mul_div_cancel hρpos) (Q.eq_refl _)) (Q.one_mul_eq _))
          exact Q.lt_of_le_of_lt h1 (Q.lt_of_eq_right h2 h3)
        -- Use `s4Exec_eq_fast` / exact `LineEq` to normalize `(0, max 0 (m*0))` back to `(0, 0)`!
        have hih := ih t' ht'_nn hct'_lt
        rcases hih with ⟨rs2, fl2, hex2, hacc2⟩
        -- Transfer `hex2` across `LineEq` from `[(0, 0), (0, 0)], Reach t' 0` to the post-ReEntry line!
        have hzero_eq : Q.eq (Q.max Q.zero (Q.mul m_val Q.zero)) Q.zero :=
          Q.eq_trans (Q.max_eq_max (Q.eq_refl Q.zero) (Q.mul_zero_eq m_val))
            (Q.le_antisymm_eq (Q.max_le (Q.le_refl Q.zero) (Q.le_refl Q.zero)) (Q.le_max_left _ _))
        have hleq : LineEq
            { stk := [(Q.zero, Q.max Q.zero (Q.mul m_val Q.zero)), (Q.max Q.zero (Q.mul m_val Q.zero), Q.max Q.zero (Q.mul m_val Q.zero))],
              kern := Kernel.Reach t' (Q.mul m_val Q.zero) }
            { stk := [(Q.zero, Q.zero), (Q.zero, Q.zero)], kern := Kernel.Reach t' Q.zero } :=
          ⟨StackEq.cons (Q.eq_refl Q.zero) hzero_eq (StackEq.cons hzero_eq hzero_eq StackEq.nil),
           KernelEq.reach (Q.eq_refl t') (Q.mul_zero_eq m_val)⟩
        rcases s4Exec_cong hleq hex2 with ⟨fl1, hex1, hfl_eq⟩
        refine ⟨rs ++ S4Rule.ReEntry g :: rs2, fl1, ?_, isAccepted_of_lineEq hfl_eq hacc2⟩
        exact s4Exec_append hex_rs (by simp only [s4Exec, hre]; exact hex1)
  rcases Q.exists_pow_gt (B := Q.mul c (Q.add c τ)) hinv_gt1 with ⟨R, hR⟩
  rcases hloop R (Q.add c τ) (Q.le_of_lt hct0) hR with ⟨rules, fl, hex, hacc⟩
  exact ⟨rules, fl, hex, hacc⟩

/-- **Flagship Theorem 2 (`thm_s4plus_metallic_mean_convergence` -- Paper 11 Theorem 3.8):**
    For ALL `k ≥ 1`, `c ≥ 1`, `τ ≥ 0`, `θ ≥ 0`:
      (1) The recurrence `aCoeff c k n j` is positive, `≤ 1`, and antitone in `n`;
      (2) For `1 < c < k + 1`, `aStarJ c k j` (with `aStar c k = aStarJ c k 1 = (c - 1)/(1 + (k - 1)c)`)
          is an exact fixed point of the recurrence;
      (3) `(c + τ) * aStar c k < 1 ↔ (c + τ) * (c - 1) < 1 + (k - 1) * c`;
      (4) Constructive block-processing: `buildShrink c k n 1 t` shrinks any `(0, 0)` watch block
          with `R[t; 0]` to `g ≤ k` blocks with every exponent `≤ aCoeff c k n 1 * t`;
      (5) Full `e = 0` threshold iff (combining Theorems 3.8 and 3.9):
          `(∃ rules, s4Accepted c τ Q.zero θ k rules) ↔ (c + τ) * (c - 1) < 1 + (k - 1) * c`! -/
theorem thm_s4plus_metallic_mean_convergence
    {k : Nat} {c τ θ : Q}
    (hk : 1 ≤ k) (hc : Q.le Q.one c) (hτ : Q.le Q.zero τ) (hθ : Q.le Q.zero θ) :
    (∀ n j, Q.lt Q.zero (aCoeff c k n j) ∧ Q.le (aCoeff c k n j) Q.one ∧
            Q.le (aCoeff c k (n + 1) j) (aCoeff c k n j)) ∧
    (Q.lt Q.one c → Q.lt c (Q.ofNat (k + 1)) → ∀ j, 1 ≤ j → j ≤ k →
      (j = k → Q.eq (Q.min Q.one (Q.div (Q.mul c (aStarJ c k 1)) (Q.add Q.one (aStarJ c k 1)))) (aStarJ c k k)) ∧
      (j < k → Q.eq (Q.min Q.one (Q.div (aStarJ c k (j + 1)) (Q.add Q.one (aStarJ c k (j + 1))))) (aStarJ c k j))) ∧
    (Q.lt (Q.mul (Q.add c τ) (aStar c k)) Q.one ↔
      Q.lt (Q.mul (Q.add c τ) (Q.sub c Q.one)) (Q.add Q.one (Q.mul (Q.ofNat (k - 1)) c))) ∧
    (∀ (n : Nat) (t : Q) (rest : List (Q × Q)), Q.lt Q.zero t →
      let (rs, g) := buildShrink c k n 1 t
      1 ≤ g ∧ g ≤ k ∧
      ∃ top kern',
        s4Exec c τ Q.zero θ k { stk := (Q.zero, Q.zero) :: rest, kern := Kernel.Reach t Q.zero } rs =
          some { stk := top ++ rest, kern := kern' } ∧
        top.length = g ∧
        Q.le (blockListMax (kernExp kern') top) (Q.mul (aCoeff c k n 1) t)) ∧
    ((∃ rules : List S4Rule, s4Accepted c τ Q.zero θ k rules) ↔
      Q.lt (Q.mul (Q.add c τ) (Q.sub c Q.one)) (Q.add Q.one (Q.mul (Q.ofNat (k - 1)) c))) := by
  have hc0 : Q.lt Q.zero c := Q.lt_of_lt_of_le Q.zero_lt_one hc
  refine ⟨fun n j => ⟨(aCoeff_pos_le_one k hc0 n j).1, (aCoeff_pos_le_one k hc0 n j).2, aCoeff_antitone k hc0 n j⟩,
          fun hc1 hck j hj1 hjk =>
            let ⟨_, h1, h2⟩ := aStarJ_fixed hk hc1 hck hj1 hjk; ⟨h1, h2⟩,
          aStar_threshold_iff (Q.le_of_lt hc0),
          fun n t rest ht => by
            have h := buildShrink_sound (τ := τ) (θ := θ) hk hc n 1 t rest (Nat.le_refl 1) hk ht
            dsimp only at h ⊢
            rcases h with ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩,
          ?_⟩
  constructor
  · rintro ⟨rules, fl, hex, hacc⟩
    cases Q.lt_or_ge (Q.mul (Q.add c τ) (Q.sub c Q.one)) (Q.add Q.one (Q.mul (Q.ofNat (k - 1)) c)) with
    | inl h => exact h
    | inr hge =>
      have hno := (thm_s4plus_all_k_exact_ceiling hk hc hτ (Q.le_refl Q.zero) hθ hge).2.2.2.2.2 rules fl hex
      exact False.elim (hno hacc)
  · exact s4plus_e0_constructive_accept hk hc hτ hθ

-- ============================================================================
-- Section 5: Flagship Theorems 3 & 4 -- Certified Literal `S4⁺` Refutations
-- ============================================================================

/-- Multiply every rational exponent in a block list, kernel, line, or rule list by `α`. -/
def scaleStk (α : Q) (stk : List (Q × Q)) : List (Q × Q) :=
  stk.map (fun p => (Q.mul α p.1, Q.mul α p.2))

def scaleKern (α : Q) : Kernel → Kernel
  | Kernel.Reach t s => Kernel.Reach (Q.mul α t) (Q.mul α s)
  | Kernel.Det d => Kernel.Det (Q.mul α d)

def scaleLine (α : Q) (line : Line) : Line :=
  { stk := scaleStk α line.stk, kern := scaleKern α line.kern }

def scaleRule (α : Q) : S4Rule → S4Rule
  | S4Rule.Split z => S4Rule.Split (Q.mul α z)
  | S4Rule.Elim g => S4Rule.Elim g
  | S4Rule.ReEntry g => S4Rule.ReEntry g

def scaleRules (α : Q) (rules : List S4Rule) : List S4Rule :=
  rules.map (scaleRule α)

theorem mul_max_of_nonneg_eq {α : Q} (hα : Q.le Q.zero α) (a b : Q) :
    Q.eq (Q.mul α (Q.max a b)) (Q.max (Q.mul α a) (Q.mul α b)) := by
  cases Q.le_total a b with
  | inl hab =>
    exact Q.eq_trans (Q.mul_eq_mul (Q.eq_refl α) (Q.max_eq_right hab))
      (Q.eq_symm (Q.max_eq_right (Q.mul_le_mul_of_nonneg_left hα hab)))
  | inr hba =>
    exact Q.eq_trans (Q.mul_eq_mul (Q.eq_refl α) (Q.max_eq_left hba))
      (Q.eq_symm (Q.max_eq_left (Q.mul_le_mul_of_nonneg_left hα hba)))

theorem blockListMax_scale {α : Q} (hα : Q.le Q.zero α) :
    ∀ (acc : Q) (l : List (Q × Q)),
      Q.eq (blockListMax (Q.mul α acc) (scaleStk α l)) (Q.mul α (blockListMax acc l))
  | _, [] => Q.eq_refl _
  | acc, (a, b) :: rest => by
    simp only [scaleStk, List.map_cons, blockListMax]
    have h1 : Q.eq (Q.max (Q.max (Q.mul α acc) (Q.mul α a)) (Q.mul α b))
                   (Q.mul α (Q.max (Q.max acc a) b)) :=
      Q.eq_trans (Q.max_eq_max (Q.eq_symm (mul_max_of_nonneg_eq hα acc a)) (Q.eq_refl _))
        (Q.eq_symm (mul_max_of_nonneg_eq hα (Q.max acc a) b))
    exact Q.eq_trans (stackEq_blockListMax h1 (stackEq_refl _)) (blockListMax_scale hα _ rest)

theorem kernExp_scale {α : Q} (hα : Q.le Q.zero α) :
    ∀ k : Kernel, Q.eq (kernExp (scaleKern α k)) (Q.mul α (kernExp k))
  | Kernel.Reach t s => Q.eq_symm (mul_max_of_nonneg_eq hα t s)
  | Kernel.Det _ => Q.eq_refl _

theorem map_take_eq {α β : Type} (f : α → β) : ∀ (g : Nat) (l : List α), (l.map f).take g = (l.take g).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | g + 1, hd :: tl => congrArg (f hd :: ·) (map_take_eq f g tl)

theorem map_drop_eq {α β : Type} (f : α → β) : ∀ (g : Nat) (l : List α), (l.map f).drop g = (l.drop g).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | g + 1, _ :: tl => map_drop_eq f g tl

theorem s4Step_scale {c τ e θ α : Q} {k : Nat} {line line' : Line} {r : S4Rule}
    (hα : Q.lt Q.zero α) (hstep : s4Step c τ e θ k line r = some line') :
    ∃ line'', s4Step c τ e θ k (scaleLine α line) (scaleRule α r) = some line'' ∧
              LineEq line'' (scaleLine α line') := by
  have hα0 : Q.le Q.zero α := Q.le_of_lt hα
  cases r with
  | Split z =>
    simp only [s4Step, scaleLine, scaleRule] at hstep ⊢
    cases hk : line.kern with
    | Det _ => rw [hk] at hstep; cases hstep
    | Reach t s =>
      rw [hk] at hstep; simp only [scaleKern]
      cases hst : line.stk with
      | nil => rw [hst] at hstep; cases hstep
      | cons p rest =>
        rw [hst] at hstep; simp only [scaleStk, List.map_cons] at hstep ⊢
        split at hstep
        · rename_i hcond
          injection hstep with hle; subst hle
          have hc1 : Q.lt Q.zero (Q.mul α z) := Q.mul_pos hα hcond.1
          have hc2 : Q.lt (Q.mul α z) (Q.mul α t) := Q.mul_lt_mul_of_pos_left hα hcond.2
          simp only [hc1, hc2, and_self, ite_true]
          refine ⟨_, rfl, ?_, ?_⟩
          · have hzs : Q.eq (Q.add (Q.mul α z) (Q.mul α s)) (Q.mul α (Q.add z s)) :=
              Q.eq_symm (Q.left_distrib_eq α z s)
            exact StackEq.cons (Q.eq_symm (Q.mul_zero_eq α))
              (Q.eq_symm (mul_max_of_nonneg_eq hα0 p.2 s))
              (StackEq.cons
                (Q.eq_trans (Q.max_eq_max (Q.eq_refl _) hzs) (Q.eq_symm (mul_max_of_nonneg_eq hα0 p.1 _)))
                (Q.eq_trans (Q.max_eq_max (Q.eq_refl _) hzs) (Q.eq_symm (mul_max_of_nonneg_eq hα0 p.2 _)))
                (stackEq_refl _))
          · have hsub : Q.eq (Q.sub (Q.mul α t) (Q.mul α z)) (Q.mul α (Q.sub t z)) := by
              have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
              unfold Q.eq Q.sub Q.mul; simp only [hcm]; grind
            exact KernelEq.reach hsub (Q.eq_refl _)
        · cases hstep
  | Elim g =>
    simp only [s4Step, scaleLine, scaleRule, scaleStk, List.length_map] at hstep ⊢
    split at hstep
    · rename_i hcond
      simp only [hcond, and_self, ite_true]
      rw [map_drop_eq, map_take_eq]
      cases hdrop : line.stk.drop g with
      | nil => rw [hdrop] at hstep; cases hstep
      | cons p rest =>
        rw [hdrop] at hstep; simp only [List.map_cons]
        injection hstep with hle; subst hle
        refine ⟨_, rfl, stackEq_refl _, ?_⟩
        have h1 : Q.eq (Q.max (kernExp (scaleKern α line.kern)) (Q.mul α p.2))
                       (Q.mul α (Q.max (kernExp line.kern) p.2)) :=
          Q.eq_trans (Q.max_eq_max (kernExp_scale hα0 line.kern) (Q.eq_refl _))
            (Q.eq_symm (mul_max_of_nonneg_eq hα0 _ p.2))
        have hm : Q.eq (blockListMax (Q.max (kernExp (scaleKern α line.kern)) (Q.mul α p.2)) (scaleStk α (line.stk.take g)))
                       (Q.mul α (blockListMax (Q.max (kernExp line.kern) p.2) (line.stk.take g))) :=
          Q.eq_trans (stackEq_blockListMax h1 (stackEq_refl _)) (blockListMax_scale hα0 _ _)
        let m0 := blockListMax (Q.max (kernExp line.kern) p.2) (line.stk.take g)
        have hcm : Q.eq (Q.mul c (Q.mul α m0)) (Q.mul α (Q.mul c m0)) :=
          Q.eq_trans (Q.eq_symm (Q.mul_assoc_eq c α m0))
            (Q.eq_trans (Q.mul_eq_mul (Q.mul_comm_eq c α) (Q.eq_refl m0)) (Q.mul_assoc_eq α c m0))
        exact KernelEq.det (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl c) hm) hcm)
    · cases hstep
  | ReEntry g =>
    simp only [s4Step, scaleLine, scaleRule, scaleStk, List.length_map] at hstep ⊢
    split at hstep
    · rename_i hcond
      simp only [hcond, and_self, ite_true]
      rw [map_drop_eq, map_take_eq]
      cases hdrop : line.stk.drop g with
      | nil => rw [hdrop] at hstep; cases hstep
      | cons p rest =>
        rw [hdrop] at hstep; simp only [List.map_cons]
        injection hstep with hle; subst hle
        refine ⟨_, rfl, ?_, ?_⟩
        · have h1 : Q.eq (Q.max (kernExp (scaleKern α line.kern)) (Q.mul α p.2))
                         (Q.mul α (Q.max (kernExp line.kern) p.2)) :=
            Q.eq_trans (Q.max_eq_max (kernExp_scale hα0 line.kern) (Q.eq_refl _))
              (Q.eq_symm (mul_max_of_nonneg_eq hα0 _ p.2))
          have hm : Q.eq (blockListMax (Q.max (kernExp (scaleKern α line.kern)) (Q.mul α p.2)) (scaleStk α (line.stk.take g)))
                         (Q.mul α (blockListMax (Q.max (kernExp line.kern) p.2) (line.stk.take g))) :=
            Q.eq_trans (stackEq_blockListMax h1 (stackEq_refl _)) (blockListMax_scale hα0 _ _)
          have hs2 : Q.eq (Q.mul (blockListMax (Q.max (kernExp (scaleKern α line.kern)) (Q.mul α p.2)) (scaleStk α (line.stk.take g))) e)
                          (Q.mul α (Q.mul (blockListMax (Q.max (kernExp line.kern) p.2) (line.stk.take g)) e)) :=
            Q.eq_trans (Q.mul_eq_mul hm (Q.eq_refl e)) (Q.mul_assoc_eq α _ e)
          exact StackEq.cons (Q.eq_symm (Q.mul_zero_eq α))
            (Q.eq_trans (Q.max_eq_max (Q.eq_refl _) hs2) (Q.eq_symm (mul_max_of_nonneg_eq hα0 p.2 _)))
            (StackEq.cons
              (Q.eq_trans (Q.max_eq_max (Q.eq_refl _) hs2) (Q.eq_symm (mul_max_of_nonneg_eq hα0 p.1 _)))
              (Q.eq_trans (Q.max_eq_max (Q.eq_refl _) hs2) (Q.eq_symm (mul_max_of_nonneg_eq hα0 p.2 _)))
              (stackEq_refl _))
        · have h1 : Q.eq (Q.max (kernExp (scaleKern α line.kern)) (Q.mul α p.2))
                         (Q.mul α (Q.max (kernExp line.kern) p.2)) :=
            Q.eq_trans (Q.max_eq_max (kernExp_scale hα0 line.kern) (Q.eq_refl _))
              (Q.eq_symm (mul_max_of_nonneg_eq hα0 _ p.2))
          have hm : Q.eq (blockListMax (Q.max (kernExp (scaleKern α line.kern)) (Q.mul α p.2)) (scaleStk α (line.stk.take g)))
                         (Q.mul α (blockListMax (Q.max (kernExp line.kern) p.2) (line.stk.take g))) :=
            Q.eq_trans (stackEq_blockListMax h1 (stackEq_refl _)) (blockListMax_scale hα0 _ _)
          have hs2 : Q.eq (Q.mul (blockListMax (Q.max (kernExp (scaleKern α line.kern)) (Q.mul α p.2)) (scaleStk α (line.stk.take g))) e)
                          (Q.mul α (Q.mul (blockListMax (Q.max (kernExp line.kern) p.2) (line.stk.take g)) e)) :=
            Q.eq_trans (Q.mul_eq_mul hm (Q.eq_refl e)) (Q.mul_assoc_eq α _ e)
          have ht2 : Q.eq (Q.add (Q.mul (Q.add c τ) (blockListMax (Q.max (kernExp (scaleKern α line.kern)) (Q.mul α p.2)) (scaleStk α (line.stk.take g))))
                                 (Q.mul θ (Q.mul α p.2)))
                          (Q.mul α (Q.add (Q.mul (Q.add c τ) (blockListMax (Q.max (kernExp line.kern) p.2) (line.stk.take g)))
                                          (Q.mul θ p.2))) := by
            have ha := Q.eq_trans (Q.mul_eq_mul (Q.eq_refl (Q.add c τ)) hm)
              (Q.eq_trans (Q.eq_symm (Q.mul_assoc_eq (Q.add c τ) α _))
                (Q.eq_trans (Q.mul_eq_mul (Q.mul_comm_eq (Q.add c τ) α) (Q.eq_refl _)) (Q.mul_assoc_eq α (Q.add c τ) _)))
            have hb : Q.eq (Q.mul θ (Q.mul α p.2)) (Q.mul α (Q.mul θ p.2)) :=
              Q.eq_trans (Q.eq_symm (Q.mul_assoc_eq θ α p.2))
                (Q.eq_trans (Q.mul_eq_mul (Q.mul_comm_eq θ α) (Q.eq_refl p.2)) (Q.mul_assoc_eq α θ p.2))
            exact Q.eq_trans (Q.add_eq_add ha hb) (Q.eq_symm (Q.left_distrib_eq α _ _))
          exact KernelEq.reach ht2 hs2
    · cases hstep

theorem s4Exec_scale {c τ e θ α : Q} {k : Nat} (hα : Q.lt Q.zero α) :
    ∀ (rules : List S4Rule) {line line' : Line},
      s4Exec c τ e θ k line rules = some line' →
      ∃ line'', s4Exec c τ e θ k (scaleLine α line) (scaleRules α rules) = some line'' ∧
                LineEq line'' (scaleLine α line')
  | [], _, _, h => by simp [s4Exec] at h; subst h; exact ⟨_, rfl, ⟨stackEq_refl _, kernelEq_refl _⟩⟩
  | r :: rs, line, line', h => by
    simp only [s4Exec] at h
    cases hs : s4Step c τ e θ k line r with
    | none => rw [hs] at h; cases h
    | some lm =>
      rw [hs] at h
      rcases s4Step_scale hα hs with ⟨lm_s, hs_s, hleq_m⟩
      rcases s4Exec_scale hα rs h with ⟨lf_s, hex_s, hleq_f⟩
      rcases s4Exec_cong hleq_m hex_s with ⟨lf2, hex2, hleq2⟩
      exact ⟨lf2, by simp only [scaleRules, List.map_cons, s4Exec, hs_s]; exact hex2,
             lineEq_trans hleq2 hleq_f⟩

/-- Unit watch-block start line `[(0, 0), (0, 0)], Reach 1 0` for 1-round contraction certificates. -/
def unitLine : Line :=
  Line.mk [(Q.zero, Q.zero), (Q.zero, Q.zero)] (Kernel.Reach Q.one Q.zero)

/-- Boolean rational equality check on two `S4⁺` lines (`LineEq`). -/
def stkEqBool : List (Q × Q) → List (Q × Q) → Bool
  | [], [] => true
  | (a1, b1) :: r1, (a2, b2) :: r2 => decide (Q.eq a1 a2 ∧ Q.eq b1 b2) && stkEqBool r1 r2
  | _, _ => false

def lineEqBool (l1 l2 : Line) : Bool :=
  stkEqBool l1.stk l2.stk &&
  match l1.kern, l2.kern with
  | Kernel.Reach t1 s1, Kernel.Reach t2 s2 => decide (Q.eq t1 t2 ∧ Q.eq s1 s2)
  | Kernel.Det d1, Kernel.Det d2 => decide (Q.eq d1 d2)
  | _, _ => false

theorem stkEq_of_bool : ∀ {s1 s2 : List (Q × Q)}, stkEqBool s1 s2 = true → StackEq s1 s2
  | [], [], _ => StackEq.nil
  | (a1, b1) :: r1, (a2, b2) :: r2, h => by
    unfold stkEqBool at h
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have ⟨ha, hb⟩ := of_decide_eq_true h1
    exact StackEq.cons ha hb (stkEq_of_bool h2)
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem lineEq_of_bool {l1 l2 : Line} (h : lineEqBool l1 l2 = true) : LineEq l1 l2 := by
  unfold lineEqBool at h
  have ⟨hs, hk⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨stkEq_of_bool hs, ?_⟩
  cases h1 : l1.kern <;> cases h2 : l2.kern <;> rw [h1, h2] at hk
  · have ⟨ht, hs'⟩ := of_decide_eq_true hk; exact KernelEq.reach ht hs'
  · cases hk
  · cases hk
  · exact KernelEq.det (of_decide_eq_true hk)

/-- Flatten the rule list of a chunked checkpoint trace. -/
def traceRules : List (List S4Rule × Line) → List S4Rule
  | [] => []
  | (rs, _) :: rest => rs ++ traceRules rest

/-- Final checkpoint line of a chunked trace. -/
def traceLast (cur : Line) : List (List S4Rule × Line) → Line
  | [] => cur
  | (_, nxt) :: rest => traceLast nxt rest

/-- Kernel-fast chunked checkpoint verifier: verifies every chunk directly on `s4Exec`
    with `O(1)` expression depth per chunk (zero thunk blowup!). -/
def checkChunkTrace (c τ e θ : Q) (k : Nat) : Line → List (List S4Rule × Line) → Bool
  | _, [] => true
  | cur, (rs, nxt) :: rest =>
      (match s4Exec c τ e θ k cur rs with
       | some lf => lineEqBool lf nxt
       | none => false) &&
      checkChunkTrace c τ e θ k nxt rest

theorem checkChunkTrace_sound {c τ e θ : Q} {k : Nat} :
    ∀ (tr : List (List S4Rule × Line)) (cur : Line),
      checkChunkTrace c τ e θ k cur tr = true →
      ∃ lf, s4Exec c τ e θ k cur (traceRules tr) = some lf ∧ LineEq lf (traceLast cur tr)
  | [], cur, _ => ⟨cur, rfl, ⟨stackEq_refl _, kernelEq_refl _⟩⟩
  | (rs, nxt) :: rest, cur, h => by
    unfold checkChunkTrace at h
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    cases hex1 : s4Exec c τ e θ k cur rs with
    | none => rw [hex1] at h1; cases h1
    | some lf1 =>
      rw [hex1] at h1
      have hleq1 := lineEq_of_bool h1
      rcases checkChunkTrace_sound rest nxt h2 with ⟨lf2, hex2, hleq2⟩
      rcases s4Exec_cong hleq1 hex2 with ⟨lf', hex', hleq'⟩
      exact ⟨lf', s4Exec_append hex1 hex', lineEq_trans hleq' hleq2⟩

theorem s4Accepted_of_chunkTrace {c τ e θ : Q} {k : Nat} {tr : List (List S4Rule × Line)}
    (htr : checkChunkTrace c τ e θ k (startLine c τ e) tr = true)
    (hacc : decide ((traceLast (startLine c τ e) tr).stk.length ≤ k ∧
                    Q.lt (lineMeasure (traceLast (startLine c τ e) tr)) Q.one) = true) :
    s4Accepted c τ e θ k (traceRules tr) := by
  rcases checkChunkTrace_sound tr (startLine c τ e) htr with ⟨lf, hex, hleq⟩
  have ⟨hl, hm⟩ := of_decide_eq_true hacc
  exact ⟨lf, hex, isAccepted_of_lineEq hleq ⟨hl, hm⟩⟩

private theorem pow_mul_inv_eq {ρ : Q} (hρ0 : Q.lt Q.zero ρ) :
    ∀ R : Nat, Q.eq (Q.mul (Q.pow ρ R) (Q.pow (Q.div Q.one ρ) R)) Q.one
  | 0 => Q.mul_one_eq Q.one
  | r + 1 => by
    simp only [Q.pow]
    have h1 : Q.eq (Q.mul (Q.mul ρ (Q.pow ρ r)) (Q.mul (Q.div Q.one ρ) (Q.pow (Q.div Q.one ρ) r)))
                   (Q.mul (Q.mul ρ (Q.div Q.one ρ)) (Q.mul (Q.pow ρ r) (Q.pow (Q.div Q.one ρ) r))) := by
      have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
      unfold Q.eq Q.mul; simp only [hcm]; grind
    exact Q.eq_trans h1 (Q.eq_trans (Q.mul_eq_mul (Q.mul_div_cancel hρ0) (pow_mul_inv_eq hρ0 r)) (Q.mul_one_eq Q.one))

/-- Concrete multi-round scaled literal `S4⁺` rule list generated from a 1-round witness `w`. -/
def iterScaledFrom (t ρ : Q) (w : List S4Rule) : Nat → List S4Rule
  | 0 => []
  | r + 1 => scaleRules t w ++ iterScaledFrom (Q.mul t ρ) ρ w r

theorem s4Accepted_of_oneRoundTrace {c ρ : Q} {k : Nat} {tr : List (List S4Rule × Line)}
    (hk : 1 ≤ k) (hc : Q.le Q.one c) (hρ0 : Q.lt Q.zero ρ) (hρ1 : Q.lt ρ Q.one)
    (hchk : checkChunkTrace c Q.zero Q.zero Q.one k unitLine tr = true)
    (hend : lineEqBool (traceLast unitLine tr)
              (Line.mk [(Q.zero, Q.zero), (Q.zero, Q.zero)] (Kernel.Reach ρ Q.zero)) = true) :
    ∃ R : Nat,
      s4Accepted c Q.zero Q.zero Q.one k
        (iterScaledFrom c ρ (traceRules tr) R ++ (if k = 1 then [S4Rule.Elim 1] else [])) := by
  have hc0 : Q.lt Q.zero c := Q.lt_of_lt_of_le Q.zero_lt_one hc
  let w := traceRules tr
  rcases checkChunkTrace_sound tr unitLine hchk with ⟨ls, hs, hls_last⟩
  have hunit_eq : LineEq ls (Line.mk [(Q.zero, Q.zero), (Q.zero, Q.zero)] (Kernel.Reach ρ Q.zero)) :=
    lineEq_trans hls_last (lineEq_of_bool hend)
  have hiter : ∀ (R : Nat) (t : Q), Q.lt Q.zero t →
      ∃ lf', s4Exec c Q.zero Q.zero Q.one k
          (Line.mk [(Q.zero, Q.zero), (Q.zero, Q.zero)] (Kernel.Reach t Q.zero))
          (iterScaledFrom t ρ w R) = some lf' ∧
        LineEq lf' (Line.mk [(Q.zero, Q.zero), (Q.zero, Q.zero)] (Kernel.Reach (Q.mul t (Q.pow ρ R)) Q.zero)) := by
    intro R
    induction R with
    | zero =>
      intro t _
      exact ⟨_, rfl, ⟨stackEq_refl _, KernelEq.reach (Q.eq_symm (Q.mul_one_eq t)) (Q.eq_refl Q.zero)⟩⟩
    | succ R ih =>
      intro t ht0
      rcases s4Exec_scale ht0 w hs with ⟨l1, hex1, hleq1⟩
      have hl_unit : LineEq (Line.mk [(Q.zero, Q.zero), (Q.zero, Q.zero)] (Kernel.Reach t Q.zero))
                            (scaleLine t unitLine) :=
        ⟨StackEq.cons (Q.eq_symm (Q.mul_zero_eq t)) (Q.eq_symm (Q.mul_zero_eq t))
           (StackEq.cons (Q.eq_symm (Q.mul_zero_eq t)) (Q.eq_symm (Q.mul_zero_eq t)) StackEq.nil),
         KernelEq.reach (Q.eq_symm (Q.mul_one_eq t)) (Q.eq_symm (Q.mul_zero_eq t))⟩
      rcases s4Exec_cong hl_unit hex1 with ⟨l1', hex1', hleq1'⟩
      have hl1'_eq : LineEq l1' (Line.mk [(Q.zero, Q.zero), (Q.zero, Q.zero)] (Kernel.Reach (Q.mul t ρ) Q.zero)) := by
        have hscale_res : LineEq (scaleLine t ls)
            (Line.mk [(Q.zero, Q.zero), (Q.zero, Q.zero)] (Kernel.Reach (Q.mul t ρ) Q.zero)) := by
          rcases ls with ⟨stks, kerns⟩
          rcases hunit_eq with ⟨hss, hks⟩
          dsimp only at hss hks
          cases hss with
          | cons hsa1 hsb1 hsr1 =>
            cases hsr1 with
            | cons hsa0 hsb0 hsr0 =>
              cases hsr0 with
              | nil =>
                cases hks with
                | reach hst hss' =>
                  exact ⟨StackEq.cons (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl t) hsa1) (Q.mul_zero_eq t))
                           (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl t) hsb1) (Q.mul_zero_eq t))
                           (StackEq.cons (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl t) hsa0) (Q.mul_zero_eq t))
                             (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl t) hsb0) (Q.mul_zero_eq t)) StackEq.nil),
                         KernelEq.reach (Q.mul_eq_mul (Q.eq_refl t) hst)
                           (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl t) hss') (Q.mul_zero_eq t))⟩
        exact lineEq_trans hleq1' (lineEq_trans hleq1 hscale_res)
      rcases ih (Q.mul t ρ) (Q.mul_pos ht0 hρ0) with ⟨l2, hex2, hleq2⟩
      rcases s4Exec_cong hl1'_eq hex2 with ⟨l2', hex2', hleq2'⟩
      refine ⟨l2', ?_, lineEq_trans hleq2' (lineEq_trans hleq2 ⟨stackEq_refl _, KernelEq.reach ?_ (Q.eq_refl Q.zero)⟩)⟩
      · simp only [iterScaledFrom]; exact s4Exec_append hex1' hex2'
      · exact Q.mul_assoc_eq t ρ (Q.pow ρ R)
  have hinv_gt1 : Q.lt Q.one (Q.div Q.one ρ) :=
    (Q.lt_div_iff hρ0).mpr (Q.lt_of_eq_left (Q.one_mul_eq ρ) hρ1)
  rcases Q.exists_pow_gt (B := Q.mul c c) hinv_gt1 with ⟨R, hR⟩
  refine ⟨R, ?_⟩
  have hstart_eq : LineEq (startLine c Q.zero Q.zero)
      (Line.mk [(Q.zero, Q.zero), (Q.zero, Q.zero)] (Kernel.Reach c Q.zero)) :=
    ⟨stackEq_refl _, KernelEq.reach (Q.add_zero_eq c) (Q.eq_refl Q.zero)⟩
  rcases hiter R c hc0 with ⟨lmid, hex_mid, hleq_mid⟩
  rcases s4Exec_cong hstart_eq hex_mid with ⟨lmid', hex_mid', hleq_mid'⟩
  have hmid_eq := lineEq_trans hleq_mid' hleq_mid
  have hccρ : Q.lt (Q.mul c (Q.mul c (Q.pow ρ R))) Q.one := by
    have hpos : Q.lt Q.zero (Q.pow ρ R) := Q.pow_pos hρ0 R
    have h1 := Q.mul_lt_mul_of_pos_left hpos hR
    have h2 : Q.eq (Q.mul (Q.pow ρ R) (Q.mul c c)) (Q.mul c (Q.mul c (Q.pow ρ R))) := by
      have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
      unfold Q.eq Q.mul; simp only [hcm]; grind
    exact Q.lt_of_eq_left (Q.eq_symm h2) (Q.lt_of_eq_right h1 (pow_mul_inv_eq hρ0 R))
  have hcρ_pos : Q.lt Q.zero (Q.mul c (Q.pow ρ R)) := Q.mul_pos hc0 (Q.pow_pos hρ0 R)
  by_cases hk1 : k = 1
  · subst hk1
    simp only [ite_true]
    let m_fin := blockListMax (Q.max (Q.max (Q.mul c (Q.pow ρ R)) Q.zero) Q.zero) [(Q.zero, Q.zero)]
    have helim : s4Exec c Q.zero Q.zero Q.one 1
        (Line.mk [(Q.zero, Q.zero), (Q.zero, Q.zero)] (Kernel.Reach (Q.mul c (Q.pow ρ R)) Q.zero))
        [S4Rule.Elim 1] = some (Line.mk [(Q.zero, Q.zero)] (Kernel.Det (Q.mul c m_fin))) := by
      simp [s4Exec, s4Step, kernExp, m_fin]
    rcases s4Exec_cong hmid_eq helim with ⟨lf', hex_fin, hleq_fin⟩
    refine ⟨lf', s4Exec_append hex_mid' hex_fin, isAccepted_of_lineEq hleq_fin ⟨Nat.le_refl 1, ?_⟩⟩
    have hm_le : Q.le m_fin (Q.mul c (Q.pow ρ R)) :=
      blockListMax_le (Q.max_le (Q.max_le (Q.le_refl _) (Q.le_of_lt hcρ_pos)) (Q.le_of_lt hcρ_pos))
        (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact ⟨Q.le_of_lt hcρ_pos, Q.le_of_lt hcρ_pos⟩)
    have hcm_lt : Q.lt (Q.mul c m_fin) Q.one :=
      Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) hm_le) hccρ
    have hcm_nn : Q.le Q.zero (Q.mul c m_fin) :=
      Q.mul_nonneg (Q.le_of_lt hc0) (Q.le_trans (Q.le_trans (Q.le_trans (Q.le_of_lt hcρ_pos) (Q.le_max_left _ _)) (Q.le_max_left _ _)) (blockListMax_ge_acc _ _))
    exact Q.lt_of_le_of_lt (blockListMax_le (Q.le_refl _) (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact ⟨hcm_nn, hcm_nn⟩)) hcm_lt
  · simp only [hk1, ite_false, List.append_nil]
    refine ⟨lmid', hex_mid', isAccepted_of_lineEq hmid_eq ⟨by simp; omega, ?_⟩⟩
    have hcρ_lt1 : Q.lt (Q.mul c (Q.pow ρ R)) Q.one :=
      Q.lt_of_le_of_lt (Q.le_of_eq_left (Q.eq_symm (Q.one_mul_eq _))
        (Q.mul_le_mul_of_nonneg_right (Q.le_of_lt hcρ_pos) hc)) hccρ
    exact Q.lt_of_le_of_lt (blockListMax_le (Q.max_le (Q.le_refl _) (Q.le_of_lt hcρ_pos))
      (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> exact ⟨Q.le_of_lt hcρ_pos, Q.le_of_lt hcρ_pos⟩)) hcρ_lt1

private def q (n : Int) (d : Nat) (hd : 0 < d := by decide) : Q := ⟨n, d, hd⟩
private def mkS (n : Int) (d : Nat) (hd : 0 < d := by decide) : S4Rule := S4Rule.Split ⟨n, d, hd⟩

/-- Chunked 1-round `SAT` (`k = 1`) witness trace at `c = 3/2` (`ρ = 81/100 < 1`). -/
def tr_sat_3_2 : List (List S4Rule × Line) := [
  ([mkS 9 25, mkS 6 25, mkS 4 25, mkS 1 10, mkS 7 100],
    Line.mk [(Q.zero, Q.zero), (q 7 100, q 7 100), (q 1 10, q 1 10), (q 4 25, q 4 25), (q 6 25, q 6 25), (q 9 25, q 9 25), (Q.zero, Q.zero)] (Kernel.Reach (q 7 100) Q.zero)),
  ([S4Rule.Elim 1], Line.mk [(q 7 100, q 7 100), (q 1 10, q 1 10), (q 4 25, q 4 25), (q 6 25, q 6 25), (q 9 25, q 9 25), (Q.zero, Q.zero)] (Kernel.Det (q 21 200))),
  ([S4Rule.Elim 1], Line.mk [(q 1 10, q 1 10), (q 4 25, q 4 25), (q 6 25, q 6 25), (q 9 25, q 9 25), (Q.zero, Q.zero)] (Kernel.Det (q 63 400))),
  ([S4Rule.Elim 1], Line.mk [(q 4 25, q 4 25), (q 6 25, q 6 25), (q 9 25, q 9 25), (Q.zero, Q.zero)] (Kernel.Det (q 6 25))),
  ([S4Rule.Elim 1], Line.mk [(q 6 25, q 6 25), (q 9 25, q 9 25), (Q.zero, Q.zero)] (Kernel.Det (q 9 25))),
  ([S4Rule.Elim 1], Line.mk [(q 9 25, q 9 25), (Q.zero, Q.zero)] (Kernel.Det (q 27 50))),
  ([S4Rule.ReEntry 1], Line.mk [(Q.zero, Q.zero), (Q.zero, Q.zero)] (Kernel.Reach (q 81 100) Q.zero))
]

/-- Chunked 1-round `SAT` (`k = 1`) witness trace at `c = 8/5` (`ρ = 48234496/48828125 < 1`). -/
def tr_sat_8_5 : List (List S4Rule × Line) := [
  ([mkS 381 1000, mkS 119 500, mkS 149 1000, mkS 93 1000, mkS 29 500],
    Line.mk [(Q.zero, Q.zero), (q 29 500, q 29 500), (q 93 1000, q 93 1000), (q 149 1000, q 149 1000), (q 119 500, q 119 500), (q 381 1000, q 381 1000), (Q.zero, Q.zero)] (Kernel.Reach (q 81 1000) Q.zero)),
  ([mkS 9 250, mkS 11 500, S4Rule.Elim 1],
    Line.mk [(q 11 500, q 11 500), (q 9 250, q 9 250), (q 29 500, q 29 500), (q 93 1000, q 93 1000), (q 149 1000, q 149 1000), (q 119 500, q 119 500), (q 381 1000, q 381 1000), (Q.zero, Q.zero)] (Kernel.Det (q 23 625))),
  ([S4Rule.Elim 1], Line.mk [(q 9 250, q 9 250), (q 29 500, q 29 500), (q 93 1000, q 93 1000), (q 149 1000, q 149 1000), (q 119 500, q 119 500), (q 381 1000, q 381 1000), (Q.zero, Q.zero)] (Kernel.Det (q 184 3125))),
  ([S4Rule.Elim 1], Line.mk [(q 29 500, q 29 500), (q 93 1000, q 93 1000), (q 149 1000, q 149 1000), (q 119 500, q 119 500), (q 381 1000, q 381 1000), (Q.zero, Q.zero)] (Kernel.Det (q 1472 15625))),
  ([S4Rule.Elim 1], Line.mk [(q 93 1000, q 93 1000), (q 149 1000, q 149 1000), (q 119 500, q 119 500), (q 381 1000, q 381 1000), (Q.zero, Q.zero)] (Kernel.Det (q 11776 78125))),
  ([S4Rule.Elim 1], Line.mk [(q 149 1000, q 149 1000), (q 119 500, q 119 500), (q 381 1000, q 381 1000), (Q.zero, Q.zero)] (Kernel.Det (q 94208 390625))),
  ([S4Rule.Elim 1], Line.mk [(q 119 500, q 119 500), (q 381 1000, q 381 1000), (Q.zero, Q.zero)] (Kernel.Det (q 753664 1953125))),
  ([S4Rule.Elim 1], Line.mk [(q 381 1000, q 381 1000), (Q.zero, Q.zero)] (Kernel.Det (q 6029312 9765625))),
  ([S4Rule.ReEntry 1], Line.mk [(Q.zero, Q.zero), (Q.zero, Q.zero)] (Kernel.Reach (q 48234496 48828125) Q.zero))
]

/-- Chunked 1-round `Σ₂SAT` (`k = 2`) witness traces at `c = 11/5`, `23/10`, and `12/5 = 2.40`. -/
def tr_s2_11_5 : List (List S4Rule × Line) := [
  ([mkS 2 5, mkS 9 50, mkS 9 50, mkS 2 25, mkS 2 25],
    Line.mk [(Q.zero, Q.zero), (q 2 25, q 2 25), (q 2 25, q 2 25), (q 9 50, q 9 50), (q 9 50, q 9 50), (q 2 5, q 2 5), (Q.zero, Q.zero)] (Kernel.Reach (q 2 25) Q.zero)),
  ([S4Rule.Elim 2], Line.mk [(q 2 25, q 2 25), (q 9 50, q 9 50), (q 9 50, q 9 50), (q 2 5, q 2 5), (Q.zero, Q.zero)] (Kernel.Det (q 22 125))),
  ([S4Rule.Elim 2], Line.mk [(q 9 50, q 9 50), (q 2 5, q 2 5), (Q.zero, Q.zero)] (Kernel.Det (q 99 250))),
  ([S4Rule.ReEntry 2], Line.mk [(Q.zero, Q.zero), (Q.zero, Q.zero)] (Kernel.Reach (q 22 25) Q.zero))
]

def tr_s2_23_10 : List (List S4Rule × Line) := [
  ([mkS 41 100, mkS 179 1000, mkS 89 500, mkS 39 500, mkS 39 500],
    Line.mk [(Q.zero, Q.zero), (q 39 500, q 39 500), (q 39 500, q 39 500), (q 89 500, q 89 500), (q 179 1000, q 179 1000), (q 41 100, q 41 100), (Q.zero, Q.zero)] (Kernel.Reach (q 77 1000) Q.zero)),
  ([S4Rule.Elim 2], Line.mk [(q 39 500, q 39 500), (q 89 500, q 89 500), (q 179 1000, q 179 1000), (q 41 100, q 41 100), (Q.zero, Q.zero)] (Kernel.Det (q 897 5000))),
  ([S4Rule.Elim 2], Line.mk [(q 179 1000, q 179 1000), (q 41 100, q 41 100), (Q.zero, Q.zero)] (Kernel.Det (q 20631 50000))),
  ([S4Rule.ReEntry 2], Line.mk [(Q.zero, Q.zero), (Q.zero, Q.zero)] (Kernel.Reach (q 474513 500000) Q.zero))
]

def tr_s2_12_5 : List (List S4Rule × Line) := [
  ([mkS 4127 10000, mkS 1719 10000, mkS 43 250, mkS 179 2500, mkS 717 10000],
    Line.mk [(Q.zero, Q.zero), (q 717 10000, q 717 10000), (q 179 2500, q 179 2500), (q 43 250, q 43 250), (q 1719 10000, q 1719 10000), (q 4127 10000, q 4127 10000), (Q.zero, Q.zero)] (Kernel.Reach (q 1001 10000) Q.zero)),
  ([mkS 149 5000, mkS 299 10000, mkS 31 2500, mkS 31 2500, mkS 13 2500],
    Line.mk [(Q.zero, Q.zero), (q 13 2500, q 13 2500), (q 31 2500, q 31 2500), (q 31 2500, q 31 2500), (q 299 10000, q 299 10000), (q 149 5000, q 149 5000), (q 717 10000, q 717 10000), (q 179 2500, q 179 2500), (q 43 250, q 43 250), (q 1719 10000, q 1719 10000), (q 4127 10000, q 4127 10000), (Q.zero, Q.zero)] (Kernel.Reach (q 13 1250) Q.zero)),
  ([mkS 13 2500, S4Rule.Elim 2],
    Line.mk [(q 13 2500, q 13 2500), (q 31 2500, q 31 2500), (q 31 2500, q 31 2500), (q 299 10000, q 299 10000), (q 149 5000, q 149 5000), (q 717 10000, q 717 10000), (q 179 2500, q 179 2500), (q 43 250, q 43 250), (q 1719 10000, q 1719 10000), (q 4127 10000, q 4127 10000), (Q.zero, Q.zero)] (Kernel.Det (q 39 3125))),
  ([S4Rule.Elim 2], Line.mk [(q 31 2500, q 31 2500), (q 299 10000, q 299 10000), (q 149 5000, q 149 5000), (q 717 10000, q 717 10000), (q 179 2500, q 179 2500), (q 43 250, q 43 250), (q 1719 10000, q 1719 10000), (q 4127 10000, q 4127 10000), (Q.zero, Q.zero)] (Kernel.Det (q 468 15625))),
  ([S4Rule.Elim 2], Line.mk [(q 149 5000, q 149 5000), (q 717 10000, q 717 10000), (q 179 2500, q 179 2500), (q 43 250, q 43 250), (q 1719 10000, q 1719 10000), (q 4127 10000, q 4127 10000), (Q.zero, Q.zero)] (Kernel.Det (q 5616 78125))),
  ([S4Rule.Elim 2], Line.mk [(q 179 2500, q 179 2500), (q 43 250, q 43 250), (q 1719 10000, q 1719 10000), (q 4127 10000, q 4127 10000), (Q.zero, Q.zero)] (Kernel.Det (q 67392 390625))),
  ([S4Rule.Elim 2], Line.mk [(q 1719 10000, q 1719 10000), (q 4127 10000, q 4127 10000), (Q.zero, Q.zero)] (Kernel.Det (q 808704 1953125))),
  ([S4Rule.ReEntry 2], Line.mk [(Q.zero, Q.zero), (Q.zero, Q.zero)] (Kernel.Reach (q 9704448 9765625) Q.zero))
]

/-- Chunked 1-round `Σ₃SAT` (`k = 3`) witness traces at `c = 3` and `c = 13/4 = 3.25`. -/
def tr_s3_3 : List (List S4Rule × Line) := [
  ([mkS 3 10, mkS 3 10, mkS 1 10, mkS 1 10, mkS 1 10],
    Line.mk [(Q.zero, Q.zero), (q 1 10, q 1 10), (q 1 10, q 1 10), (q 1 10, q 1 10), (q 3 10, q 3 10), (q 3 10, q 3 10), (Q.zero, Q.zero)] (Kernel.Reach (q 1 10) Q.zero)),
  ([S4Rule.Elim 3], Line.mk [(q 1 10, q 1 10), (q 3 10, q 3 10), (q 3 10, q 3 10), (Q.zero, Q.zero)] (Kernel.Det (q 3 10))),
  ([S4Rule.ReEntry 3], Line.mk [(Q.zero, Q.zero), (Q.zero, Q.zero)] (Kernel.Reach (q 9 10) Q.zero))
]

def tr_s3_13_4 : List (List S4Rule × Line) := [
  ([mkS 303 1000, mkS 303 1000, mkS 93 1000, mkS 93 1000, mkS 93 1000],
    Line.mk [(Q.zero, Q.zero), (q 93 1000, q 93 1000), (q 93 1000, q 93 1000), (q 93 1000, q 93 1000), (q 303 1000, q 303 1000), (q 303 1000, q 303 1000), (Q.zero, Q.zero)] (Kernel.Reach (q 23 200) Q.zero)),
  ([mkS 29 1000, mkS 29 1000, mkS 7 250, S4Rule.Elim 3],
    Line.mk [(q 29 1000, q 29 1000), (q 93 1000, q 93 1000), (q 93 1000, q 93 1000), (q 93 1000, q 93 1000), (q 303 1000, q 303 1000), (q 303 1000, q 303 1000), (Q.zero, Q.zero)] (Kernel.Det (q 377 4000))),
  ([S4Rule.Elim 3], Line.mk [(q 93 1000, q 93 1000), (q 303 1000, q 303 1000), (q 303 1000, q 303 1000), (Q.zero, Q.zero)] (Kernel.Det (q 4901 16000))),
  ([S4Rule.ReEntry 3], Line.mk [(Q.zero, Q.zero), (Q.zero, Q.zero)] (Kernel.Reach (q 63713 64000) Q.zero))
]

/-- **Flagship Theorem 3 (`thm_s4plus_literal_sat_beats_supergolden` -- `SAT` Literal `S4⁺`):**
    Kernel-certified literal `S4⁺` refutations on the exact operational stack machine for
    `k = 1, e = 0, τ = 0, θ = 1` at BOTH `c = 3/2` (`1.50 > ψ = 1.4656`) AND `c = 8/5`
    (`1.60 > ψ = 1.4656`, approaching Golden Ratio `φ = 1.618034`):
    every split condition `0 < z < t`, elimination `1 ≤ g ≤ 1`, re-entry `X(1)`, and
    final acceptance `< 1` is kernel-verified via chunked exact trace verification +
    operational scaling homogeneity, and both strictly beat Supergolden `c³ - c² = 1`! -/
theorem thm_s4plus_literal_sat_beats_supergolden :
    (∃ R, s4Accepted (q 3 2) Q.zero Q.zero Q.one 1
      (iterScaledFrom (q 3 2) (q 81 100) (traceRules tr_sat_3_2) R ++ [S4Rule.Elim 1])) ∧
    (∃ R, s4Accepted (q 8 5) Q.zero Q.zero Q.one 1
      (iterScaledFrom (q 8 5) (q 48234496 48828125) (traceRules tr_sat_8_5) R ++ [S4Rule.Elim 1])) ∧
    Q.lt Q.one (Q.sub (Q.pow (q 3 2) 3) (Q.pow (q 3 2) 2)) ∧
    Q.lt Q.one (Q.sub (Q.pow (q 8 5) 3) (Q.pow (q 8 5) 2)) ∧
    Q.lt (Q.mul (q 8 5) (Q.sub (q 8 5) Q.one)) Q.one :=
  ⟨s4Accepted_of_oneRoundTrace (c := q 3 2) (ρ := q 81 100) (k := 1) (tr := tr_sat_3_2)
     (Nat.le_refl 1) (by decide) (by decide) (by decide) (by decide) (by decide),
   s4Accepted_of_oneRoundTrace (c := q 8 5) (ρ := q 48234496 48828125) (k := 1) (tr := tr_sat_8_5)
     (Nat.le_refl 1) (by decide) (by decide) (by decide) (by decide) (by decide),
   by decide, by decide, by decide⟩

/-- **Flagship Theorem 4 (`thm_s4plus_literal_ph_beats_s4` -- `Σ₂SAT` & `Σ₃SAT` Literal `S4⁺`):**
    Kernel-certified literal `S4⁺` refutations on the exact operational stack machine for
    `e = 0, τ = 0, θ = 1`:
      - `k = 2` (`Σ₂SAT`): `c = 11/5` (`2.20`), `c = 23/10` (`2.30`), AND `c = 12/5` (`2.40`),
        strictly beating Paper 11's `S4` ceiling `c = 2` and approaching Silver Ratio `1 + √2`;
      - `k = 3` (`Σ₃SAT`): `c = 3` AND `c = 13/4` (`3.25`), strictly beating Paper 11's `S4`
        ceiling `1 + √3 = 2.7321` (`c² - 2c - 2 > 0`) and approaching `μ₃ = 3.3028`! -/
theorem thm_s4plus_literal_ph_beats_s4 :
    (∃ R, s4Accepted (q 11 5) Q.zero Q.zero Q.one 2
      (iterScaledFrom (q 11 5) (q 22 25) (traceRules tr_s2_11_5) R)) ∧
    (∃ R, s4Accepted (q 23 10) Q.zero Q.zero Q.one 2
      (iterScaledFrom (q 23 10) (q 474513 500000) (traceRules tr_s2_23_10) R)) ∧
    (∃ R, s4Accepted (q 12 5) Q.zero Q.zero Q.one 2
      (iterScaledFrom (q 12 5) (q 9704448 9765625) (traceRules tr_s2_12_5) R)) ∧
    (∃ R, s4Accepted (q 3 1) Q.zero Q.zero Q.one 3
      (iterScaledFrom (q 3 1) (q 9 10) (traceRules tr_s3_3) R)) ∧
    (∃ R, s4Accepted (q 13 4) Q.zero Q.zero Q.one 3
      (iterScaledFrom (q 13 4) (q 63713 64000) (traceRules tr_s3_13_4) R)) ∧
    Q.lt (Q.ofNat 2) (q 11 5) ∧
    Q.lt (Q.ofNat 2) (Q.sub (Q.pow (q 3 1) 2) (Q.mul (Q.ofNat 2) (q 3 1))) :=
  ⟨by rcases s4Accepted_of_oneRoundTrace (c := q 11 5) (ρ := q 22 25) (k := 2) (tr := tr_s2_11_5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with ⟨R, hR⟩
      simp only [show (2 : Nat) ≠ 1 by decide, ite_false, List.append_nil] at hR; exact ⟨R, hR⟩,
   by rcases s4Accepted_of_oneRoundTrace (c := q 23 10) (ρ := q 474513 500000) (k := 2) (tr := tr_s2_23_10)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with ⟨R, hR⟩
      simp only [show (2 : Nat) ≠ 1 by decide, ite_false, List.append_nil] at hR; exact ⟨R, hR⟩,
   by rcases s4Accepted_of_oneRoundTrace (c := q 12 5) (ρ := q 9704448 9765625) (k := 2) (tr := tr_s2_12_5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with ⟨R, hR⟩
      simp only [show (2 : Nat) ≠ 1 by decide, ite_false, List.append_nil] at hR; exact ⟨R, hR⟩,
   by rcases s4Accepted_of_oneRoundTrace (c := q 3 1) (ρ := q 9 10) (k := 3) (tr := tr_s3_3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with ⟨R, hR⟩
      simp only [show (3 : Nat) ≠ 1 by decide, ite_false, List.append_nil] at hR; exact ⟨R, hR⟩,
   by rcases s4Accepted_of_oneRoundTrace (c := q 13 4) (ρ := q 63713 64000) (k := 3) (tr := tr_s3_13_4)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with ⟨R, hR⟩
      simp only [show (3 : Nat) ≠ 1 by decide, ite_false, List.append_nil] at hR; exact ⟨R, hR⟩,
   by decide, by decide⟩

-- ============================================================================
-- Section 6: Flagship Theorem 5 -- Paper 11 Theorem 3.10 Exact Positive-e SAT Iff
-- ============================================================================

/-- Exact rational denominator `D_h(c) = c^{-h} + ∑_{i=1}^h c^{-i}` defined via its
    exact recurrence `D_0(c) = 1`, `D_{h+1}(c) = (1 + D_h(c)) / c`. -/
def Dh (c : Q) : Nat → Q
  | 0 => Q.one
  | h + 1 => Q.div (Q.add Q.one (Dh c h)) c

/-- Explicit geometric sum `∑_{i=1}^h c^{-i}` and closed-form `D_h(c) = c^{-h} + ∑_{i=1}^h c^{-i}`. -/
def geomSumInv (c : Q) : Nat → Q
  | 0 => Q.zero
  | h + 1 => Q.add (geomSumInv c h) (Q.div Q.one (Q.pow c (h + 1)))

def DhSum (c : Q) (h : Nat) : Q :=
  Q.add (Q.div Q.one (Q.pow c h)) (geomSumInv c h)

theorem Dh_pos {c : Q} (hc : Q.lt Q.zero c) : ∀ h : Nat, Q.lt Q.zero (Dh c h)
  | 0 => Q.zero_lt_one
  | h + 1 => Q.div_pos (Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.le_of_lt (Dh_pos hc h))) hc

private theorem div_pow_succ_eq {c a : Q} (hc : Q.lt Q.zero c) (n : Nat) :
    Q.eq (Q.div (Q.div a (Q.pow c n)) c) (Q.div a (Q.pow c (n + 1))) := by
  have hpn := Q.pow_pos hc n
  have hpn1 := Q.pow_pos hc (n + 1)
  apply Q.le_antisymm_eq
  · rw [Q.le_div_iff hpn1]
    exact Q.le_of_eq (Q.eq_trans (Q.eq_symm (Q.mul_assoc_eq _ c _))
      (Q.eq_trans (Q.mul_eq_mul (Q.div_mul_cancel hc) (Q.eq_refl _)) (Q.div_mul_cancel hpn)))
  · rw [Q.le_div_iff hc, Q.le_div_iff hpn]
    exact Q.le_of_eq (Q.eq_trans (Q.mul_assoc_eq _ c _) (Q.div_mul_cancel hpn1))

private theorem div_add_eq {a b c : Q} (hc : Q.lt Q.zero c) :
    Q.eq (Q.div (Q.add a b) c) (Q.add (Q.div a c) (Q.div b c)) := by
  apply Q.le_antisymm_eq
  · rw [Q.div_le_iff hc]
    exact Q.le_of_eq (Q.eq_symm (Q.eq_trans (Q.right_distrib_eq _ _ c)
      (Q.add_eq_add (Q.div_mul_cancel hc) (Q.div_mul_cancel hc))))
  · rw [Q.le_div_iff hc]
    exact Q.le_of_eq (Q.eq_trans (Q.right_distrib_eq _ _ c)
      (Q.add_eq_add (Q.div_mul_cancel hc) (Q.div_mul_cancel hc)))

private theorem geomSumInv_shift {c : Q} (hc : Q.lt Q.zero c) :
    ∀ h : Nat, Q.eq (Q.div (Q.add Q.one (geomSumInv c h)) c) (geomSumInv c (h + 1))
  | 0 => by
    simp only [geomSumInv, Q.pow]
    exact Q.eq_trans (Q.div_eq_div hc (Q.add_zero_eq Q.one) (Q.eq_refl c))
      (Q.eq_symm (Q.eq_trans (Q.zero_add_eq _) (Q.div_eq_div (Q.mul_pos hc Q.zero_lt_one) (Q.eq_refl Q.one) (Q.mul_one_eq c))))
  | h + 1 => by
    have ih := geomSumInv_shift hc h
    simp only [geomSumInv]
    have h1 : Q.eq (Q.add Q.one (Q.add (geomSumInv c h) (Q.div Q.one (Q.pow c (h + 1)))))
                   (Q.add (Q.add Q.one (geomSumInv c h)) (Q.div Q.one (Q.pow c (h + 1)))) :=
      Q.eq_symm (Q.add_assoc_eq _ _ _)
    exact Q.eq_trans (Q.div_eq_div hc h1 (Q.eq_refl c))
      (Q.eq_trans (div_add_eq hc) (Q.add_eq_add ih (div_pow_succ_eq hc (h + 1))))

/-- Exact equivalence between recursive `Dh c h` and explicit sum `c^{-h} + ∑_{i=1}^h c^{-i}`. -/
theorem Dh_eq_DhSum {c : Q} (hc : Q.lt Q.zero c) : ∀ h : Nat, Q.eq (Dh c h) (DhSum c h)
  | 0 => by
    unfold Dh DhSum geomSumInv Q.pow
    exact Q.eq_symm (Q.eq_trans (Q.add_zero_eq _) (by unfold Q.eq Q.div Q.one; decide))
  | h + 1 => by
    unfold Dh DhSum
    have ih := Dh_eq_DhSum hc h
    unfold DhSum at ih
    have h1 : Q.eq (Q.add Q.one (Dh c h))
                   (Q.add (Q.div Q.one (Q.pow c h)) (Q.add Q.one (geomSumInv c h))) :=
      Q.eq_trans (Q.add_eq_add (Q.eq_refl Q.one) ih)
        (Q.eq_trans (Q.eq_symm (Q.add_assoc_eq _ _ _))
          (Q.eq_trans (Q.add_eq_add (Q.add_comm_eq _ _) (Q.eq_refl _)) (Q.add_assoc_eq _ _ _)))
    exact Q.eq_trans (Q.div_eq_div hc h1 (Q.eq_refl c))
      (Q.eq_trans (div_add_eq hc) (Q.add_eq_add (div_pow_succ_eq hc h) (geomSumInv_shift hc h)))

private theorem div_sub_eq {a b c : Q} (hc : Q.lt Q.zero c) :
    Q.eq (Q.div (Q.sub a b) c) (Q.sub (Q.div a c) (Q.div b c)) := by
  have hdist : ∀ x y z : Q, Q.eq (Q.mul (Q.sub x y) z) (Q.sub (Q.mul x z) (Q.mul y z)) := fun x y z => by
    have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
    unfold Q.eq Q.mul Q.sub; simp only [hcm]; grind
  apply Q.le_antisymm_eq
  · rw [Q.div_le_iff hc]
    exact Q.le_of_eq (Q.eq_symm (Q.eq_trans (hdist _ _ c)
      (Q.sub_eq_sub (Q.div_mul_cancel hc) (Q.div_mul_cancel hc))))
  · rw [Q.le_div_iff hc]
    exact Q.le_of_eq (Q.eq_trans (hdist _ _ c)
      (Q.sub_eq_sub (Q.div_mul_cancel hc) (Q.div_mul_cancel hc)))

/-- Exact first difference `D_{h+1}(c) - D_h(c) = (2 - c) / c^{h+1}`. -/
theorem Dh_diff_eq {c : Q} (hc : Q.lt Q.zero c) :
    ∀ h : Nat, Q.eq (Q.sub (Dh c (h + 1)) (Dh c h)) (Q.div (Q.sub (Q.ofNat 2) c) (Q.pow c (h + 1)))
  | 0 => by
    unfold Dh Q.pow
    have hc1 : Q.eq (Q.mul c Q.one) c := Q.mul_one_eq c
    have h2 : Q.eq (Q.add Q.one Q.one) (Q.ofNat 2) := by unfold Q.eq Q.add Q.one Q.ofNat; decide
    have h1 : Q.eq Q.one (Q.div c c) := by
      apply Q.le_antisymm_eq
      · rw [Q.le_div_iff hc]; exact Q.le_of_eq (Q.one_mul_eq c)
      · rw [Q.div_le_iff hc]; exact Q.le_of_eq (Q.eq_symm (Q.one_mul_eq c))
    exact Q.eq_trans (Q.sub_eq_sub (Q.div_eq_div hc h2 (Q.eq_refl c)) h1)
      (Q.eq_trans (Q.eq_symm (div_sub_eq hc)) (Q.div_eq_div hc (Q.eq_refl _) (Q.eq_symm hc1)))
  | h + 1 => by
    have ih := Dh_diff_eq hc h
    have hsub1 : ∀ x y : Q, Q.eq (Q.sub (Q.add Q.one x) (Q.add Q.one y)) (Q.sub x y) := fun x y => by
      have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
      unfold Q.eq Q.sub Q.add Q.one; simp only [hcm]; grind
    have hstep : Q.eq (Q.sub (Dh c (h + 2)) (Dh c (h + 1)))
                      (Q.div (Q.sub (Dh c (h + 1)) (Dh c h)) c) :=
      Q.eq_trans (Q.eq_symm (div_sub_eq hc)) (Q.div_eq_div hc (hsub1 _ _) (Q.eq_refl c))
    exact Q.eq_trans hstep (Q.eq_trans (Q.div_eq_div hc ih (Q.eq_refl c)) (div_pow_succ_eq hc (h + 1)))

/-- Upper bound `D_h(c) < 1 / (c - 1)` for all `1 < c < 2` and all `h : Nat`. -/
theorem Dh_lt_inv_cm1 {c : Q} (hc1 : Q.lt Q.one c) (hc2 : Q.lt c (Q.ofNat 2)) :
    ∀ h : Nat, Q.lt (Dh c h) (Q.div Q.one (Q.sub c Q.one))
  | 0 => by
    unfold Dh
    have hcm1 : Q.lt Q.zero (Q.sub c Q.one) := Q.sub_pos_of_lt hc1
    rw [Q.lt_div_iff hcm1]
    have hlt1 : Q.lt (Q.sub c Q.one) Q.one := by
      have h := Q.sub_pos_of_lt hc2
      have heq : Q.eq (Q.sub (Q.ofNat 2) c) (Q.sub Q.one (Q.sub c Q.one)) := by
        have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
        unfold Q.eq Q.sub Q.ofNat Q.one; simp only [hcm]; grind
      exact Q.lt_of_sub_pos (Q.lt_of_eq_right h heq)
    exact Q.lt_of_eq_left (Q.one_mul_eq _) hlt1
  | h + 1 => by
    unfold Dh
    have hc0 : Q.lt Q.zero c := Q.lt_trans Q.zero_lt_one hc1
    have hcm1 : Q.lt Q.zero (Q.sub c Q.one) := Q.sub_pos_of_lt hc1
    rw [Q.div_lt_iff hc0]
    have ih := Dh_lt_inv_cm1 hc1 hc2 h
    have h1 := Q.add_lt_add_of_le_of_lt (Q.le_refl Q.one) ih
    have heq : Q.eq (Q.add Q.one (Q.div Q.one (Q.sub c Q.one))) (Q.mul (Q.div Q.one (Q.sub c Q.one)) c) := by
      have hL : Q.eq (Q.mul (Q.add Q.one (Q.div Q.one (Q.sub c Q.one))) (Q.sub c Q.one)) c := by
        have ha := Q.eq_trans (Q.right_distrib_eq Q.one (Q.div Q.one (Q.sub c Q.one)) (Q.sub c Q.one))
          (Q.add_eq_add (Q.one_mul_eq (Q.sub c Q.one)) (Q.div_mul_cancel (a := Q.one) hcm1))
        exact Q.eq_trans ha (Q.sub_add_cancel_eq c Q.one)
      have hR : Q.eq (Q.mul (Q.mul (Q.div Q.one (Q.sub c Q.one)) c) (Q.sub c Q.one)) c :=
        Q.eq_trans (Q.mul_eq_mul (Q.mul_comm_eq _ c) (Q.eq_refl _))
          (Q.eq_trans (Q.mul_assoc_eq c _ _)
            (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl c) (Q.div_mul_cancel (a := Q.one) hcm1)) (Q.mul_one_eq c)))
      apply Q.le_antisymm_eq
      · exact Q.le_of_mul_le_mul_pos_right hcm1 (Q.le_of_eq (Q.eq_trans hL (Q.eq_symm hR)))
      · exact Q.le_of_mul_le_mul_pos_right hcm1 (Q.le_of_eq (Q.eq_trans hR (Q.eq_symm hL)))
    exact Q.lt_of_eq_right h1 heq

/-- Stack invariant: every block `(a, b)` on the stack has `b ≥ e`. -/
def StackBGe (e : Q) (line : Line) : Prop :=
  ∀ p ∈ line.stk, Q.le e p.2

theorem s4Step_stackBGe {c τ e θ : Q} {k : Nat} {line line' : Line} {r : S4Rule}
    (hb : StackBGe e line) (hstep : s4Step c τ e θ k line r = some line') : StackBGe e line' := by
  cases r with
  | Split z =>
    simp only [s4Step] at hstep
    cases hk : line.kern with
    | Det _ => rw [hk] at hstep; cases hstep
    | Reach t s =>
      rw [hk] at hstep
      cases hs : line.stk with
      | nil => rw [hs] at hstep; cases hstep
      | cons hd tl =>
        rw [hs] at hstep; dsimp only at hstep
        split at hstep
        · injection hstep with heq; subst heq
          have hhd := hb hd (by rw [hs]; simp)
          intro p hp
          cases hp with
          | head => exact Q.le_trans hhd (Q.le_max_left _ _)
          | tail _ hp2 =>
            cases hp2 with
            | head => exact Q.le_trans hhd (Q.le_max_left _ _)
            | tail _ hp3 => exact hb p (by rw [hs]; exact List.mem_cons_of_mem hd hp3)
        · cases hstep
  | Elim g =>
    simp only [s4Step] at hstep
    split at hstep
    · cases hrem : line.stk.drop g with
      | nil => rw [hrem] at hstep; cases hstep
      | cons hd tl =>
        rw [hrem] at hstep; injection hstep with heq; subst heq
        intro p hp; exact hb p (List.mem_of_mem_drop (by rw [hrem]; exact hp))
    · cases hstep
  | ReEntry g =>
    simp only [s4Step] at hstep
    split at hstep
    · cases hrem : line.stk.drop g with
      | nil => rw [hrem] at hstep; cases hstep
      | cons hd tl =>
        rw [hrem] at hstep; injection hstep with heq; subst heq
        have hhd := hb hd (List.mem_of_mem_drop (by rw [hrem]; simp))
        intro p hp
        cases hp with
        | head => exact Q.le_trans hhd (Q.le_max_left _ _)
        | tail _ hp2 =>
          cases hp2 with
          | head => exact Q.le_trans hhd (Q.le_max_left _ _)
          | tail _ hp3 => exact hb p (List.mem_of_mem_drop (by rw [hrem]; exact List.mem_cons_of_mem hd hp3))
    · cases hstep

/-- Necessity of `c * e < 1` for `k = 1`: dropping stack length from `≥ 2` to `≤ 1`
    must end with `Elim 1` seeing `below ≥ e`, leaving `Det (c * m)` with `c * e ≤ c * m`. -/
theorem ce_le_measure_of_k1 {c τ e θ : Q} (hc0 : Q.le Q.zero c) :
    ∀ (rules : List S4Rule) (line finalLine : Line),
      2 ≤ line.stk.length → StackBGe e line →
      s4Exec c τ e θ 1 line rules = some finalLine →
      finalLine.stk.length ≤ 1 →
      Q.le (Q.mul c e) (lineMeasure finalLine)
  | [], line, finalLine, hlen2, _, hex, hfin1 => by
      simp [s4Exec] at hex; subst hex; omega
  | r :: rs, line, finalLine, hlen2, hb, hex, hfin1 => by
      simp only [s4Exec] at hex
      cases hstep : s4Step c τ e θ 1 line r with
      | none => rw [hstep] at hex; cases hex
      | some line1 =>
        rw [hstep] at hex
        have hb1 := s4Step_stackBGe hb hstep
        by_cases hlen1 : 2 ≤ line1.stk.length
        · exact ce_le_measure_of_k1 hc0 rs line1 finalLine hlen1 hb1 hex hfin1
        · cases r with
          | Split z =>
            simp only [s4Step] at hstep
            cases hk : line.kern <;> rw [hk] at hstep
            · cases hs : line.stk <;> rw [hs] at hstep
              · cases hstep
              · dsimp only at hstep; split at hstep
                · injection hstep with hl1; rw [← hl1] at hlen1; simp at hlen1
                · cases hstep
            · cases hstep
          | ReEntry g =>
            simp only [s4Step] at hstep; split at hstep
            · cases hrem : line.stk.drop g <;> rw [hrem] at hstep
              · cases hstep
              · injection hstep with hl1; rw [← hl1] at hlen1; simp at hlen1
            · cases hstep
          | Elim g =>
            simp only [s4Step] at hstep; split at hstep
            · rename_i hcond
              cases hrem : line.stk.drop g with
              | nil => rw [hrem] at hstep; cases hstep
              | cons hd tl =>
                rw [hrem] at hstep; injection hstep with hl1
                have hhd_ge : Q.le e hd.2 := hb hd (List.mem_of_mem_drop (by rw [hrem]; simp))
                have htl_nil : tl = [] := by
                  rw [← hl1] at hlen1; simp at hlen1; cases tl with | nil => rfl | cons _ _ => simp at hlen1
                subst htl_nil
                cases rs with
                | nil =>
                  simp [s4Exec] at hex; subst hex; rw [← hl1]
                  have hm_ge : Q.le e (blockListMax (Q.max (kernExp line.kern) hd.2) (line.stk.take g)) :=
                    Q.le_trans hhd_ge (Q.le_trans (Q.le_max_right _ _) (blockListMax_ge_acc _ _))
                  exact Q.le_trans (Q.mul_le_mul_of_nonneg_left hc0 hm_ge) (blockListMax_ge_acc _ _)
                | cons r2 rs2 =>
                  simp only [s4Exec] at hex; rw [← hl1] at hex
                  cases hs2 : s4Step c τ e θ 1 { stk := [hd], kern := Kernel.Det _ } r2 with
                  | none => rw [hs2] at hex; cases hex
                  | some _ =>
                    cases r2 with
                    | Split _ => simp [s4Step] at hs2
                    | Elim g2 =>
                      simp only [s4Step] at hs2; split at hs2
                      · rename_i hc2; simp at hc2; omega
                      · cases hs2
                    | ReEntry g2 =>
                      simp only [s4Step] at hs2; split at hs2
                      · rename_i hc2; simp at hc2; omega
                      · cases hs2
            · cases hstep

/-- Key inductive predicate for Paper 11 Theorem 3.10 necessity at `k = 1`:
    either `∃ h, t + h * s ≤ m * D_h(c)` or `1 ≤ c * m`. -/
def GoodPop (c t s m : Q) : Prop :=
  (∃ h : Nat, Q.le (Q.add t (Q.mul (Q.ofNat h) s)) (Q.mul m (Dh c h))) ∨ Q.le Q.one (Q.mul c m)

/-- Under (H2), a `ReEntry 1` child cannot shrink below `min(m1, 1/c)`. -/
theorem reentry_step_monotone {c τ e θ m1 t2 s2 m2 : Q}
    (hc1 : Q.lt Q.one c) (hτ : Q.le Q.zero τ) (he : Q.le Q.zero e) (hθ : Q.le Q.zero θ)
    (hm1_0 : Q.le Q.zero m1)
    (hH2 : ∀ h : Nat, Q.le (Dh c h) (Q.add (Q.add c τ) (Q.mul (Q.add (Q.mul θ c) (Q.ofNat h)) e)))
    (ht2 : Q.le (Q.add (Q.mul (Q.add c τ) m1) (Q.mul θ e)) t2)
    (hs2 : Q.le (Q.mul m1 e) s2)
    (hgood : GoodPop c t2 s2 m2) :
    Q.le m1 m2 ∨ Q.le Q.one (Q.mul c m2) := by
  have hc0 : Q.lt Q.zero c := Q.lt_trans Q.zero_lt_one hc1
  have hct0 : Q.le Q.zero (Q.add c τ) := Q.add_nonneg (Q.le_of_lt hc0) hτ
  rcases hgood with ⟨h, hh⟩ | hge1
  · have hDh_pos := Dh_pos hc0 h
    cases Q.lt_or_ge (Q.mul c m1) Q.one with
    | inr hcm1_ge1 =>
      right
      have h1 : Q.le (Q.add (Q.add c τ) (Q.mul (Q.add (Q.mul θ c) (Q.ofNat h)) e))
                     (Q.mul c (Q.add t2 (Q.mul (Q.ofNat h) s2))) := by
        have ha : Q.le (Q.add c τ) (Q.mul c (Q.mul (Q.add c τ) m1)) := by
          have heq : Q.eq (Q.mul c (Q.mul (Q.add c τ) m1)) (Q.mul (Q.add c τ) (Q.mul c m1)) := by
            have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
            unfold Q.eq Q.mul; simp only [hcm]; grind
          exact Q.le_of_eq_right (Q.le_of_eq_left (Q.eq_symm (Q.mul_one_eq _))
            (Q.mul_le_mul_of_nonneg_left hct0 hcm1_ge1)) (Q.eq_symm heq)
        have hb : Q.le (Q.mul (Q.ofNat h) e) (Q.mul c (Q.mul (Q.ofNat h) (Q.mul m1 e))) := by
          have heq : Q.eq (Q.mul c (Q.mul (Q.ofNat h) (Q.mul m1 e)))
                          (Q.mul (Q.mul (Q.ofNat h) e) (Q.mul c m1)) := by
            have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
            unfold Q.eq Q.mul; simp only [hcm]; grind
          exact Q.le_of_eq_right (Q.le_of_eq_left (Q.eq_symm (Q.mul_one_eq _))
            (Q.mul_le_mul_of_nonneg_left (Q.mul_nonneg (Q.zero_le_ofNat h) he) hcm1_ge1)) (Q.eq_symm heq)
        have hsum := Q.add_le_add (Q.add_le_add ha (Q.le_refl (Q.mul c (Q.mul θ e)))) hb
        have hL : Q.eq (Q.add (Q.add (Q.add c τ) (Q.mul c (Q.mul θ e))) (Q.mul (Q.ofNat h) e))
                       (Q.add (Q.add c τ) (Q.mul (Q.add (Q.mul θ c) (Q.ofNat h)) e)) := by
          have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
          unfold Q.eq Q.add Q.mul; simp only [hcm]; grind
        have hR : Q.eq (Q.add (Q.add (Q.mul c (Q.mul (Q.add c τ) m1)) (Q.mul c (Q.mul θ e)))
                              (Q.mul c (Q.mul (Q.ofNat h) (Q.mul m1 e))))
                       (Q.mul c (Q.add (Q.add (Q.mul (Q.add c τ) m1) (Q.mul θ e))
                                       (Q.mul (Q.ofNat h) (Q.mul m1 e)))) := by
          have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
          unfold Q.eq Q.add Q.mul; simp only [hcm]; grind
        exact Q.le_trans (Q.le_of_eq_left (Q.eq_symm hL) (Q.le_of_eq_right hsum hR))
          (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0)
            (Q.add_le_add ht2 (Q.mul_le_mul_of_nonneg_left (Q.zero_le_ofNat h) hs2)))
      have h2 := Q.le_trans (hH2 h) (Q.le_trans h1 (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) hh))
      have h3 : Q.le (Q.mul Q.one (Dh c h)) (Q.mul (Q.mul c m2) (Dh c h)) :=
        Q.le_of_eq_left (Q.one_mul_eq _)
          (Q.le_of_eq_right h2 (Q.eq_symm (Q.mul_assoc_eq c m2 (Dh c h))))
      exact Q.le_of_mul_le_mul_pos_right hDh_pos h3
    | inl hcm1_lt1 =>
      left
      have hθe : Q.le (Q.mul m1 (Q.mul (Q.mul θ c) e)) (Q.mul θ e) := by
        have heq : Q.eq (Q.mul m1 (Q.mul (Q.mul θ c) e)) (Q.mul (Q.mul θ e) (Q.mul c m1)) := by
          have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
          unfold Q.eq Q.mul; simp only [hcm]; grind
        exact Q.le_of_eq_left heq
          (Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_left (Q.mul_nonneg hθ he) (Q.le_of_lt hcm1_lt1))
            (Q.mul_one_eq _))
      have h1 : Q.le (Q.mul m1 (Q.add (Q.add c τ) (Q.mul (Q.add (Q.mul θ c) (Q.ofNat h)) e)))
                     (Q.add t2 (Q.mul (Q.ofNat h) s2)) := by
        have hL : Q.eq (Q.mul m1 (Q.add (Q.add c τ) (Q.mul (Q.add (Q.mul θ c) (Q.ofNat h)) e)))
                       (Q.add (Q.add (Q.mul (Q.add c τ) m1) (Q.mul m1 (Q.mul (Q.mul θ c) e)))
                              (Q.mul (Q.ofNat h) (Q.mul m1 e))) := by
          have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
          unfold Q.eq Q.add Q.mul; simp only [hcm]; grind
        exact Q.le_of_eq_left hL
          (Q.add_le_add (Q.le_trans (Q.add_le_add (Q.le_refl _) hθe) ht2)
            (Q.mul_le_mul_of_nonneg_left (Q.zero_le_ofNat h) hs2))
      have h2 := Q.le_trans (Q.mul_le_mul_of_nonneg_left hm1_0 (hH2 h)) (Q.le_trans h1 hh)
      exact Q.le_of_mul_le_mul_pos_right hDh_pos h2
  · exact Or.inr hge1

/-- Outcome of tracking top block `P` at `k = 1`: either `P` is never popped (`finalLine.stk.length ≥ rest.length + 1`)
    or `P` is first popped by `Elim 1` or `ReEntry 1` seeing `m` satisfying `GoodPop c t s m`. -/
def PopOrStayK1 (c τ e θ : Q) (rest : List (Q × Q)) (t s : Q) (finalLine : Line) (rules : List S4Rule) : Prop :=
  (rest.length + 1 ≤ finalLine.stk.length)
  ∨
  (∃ post midLine nextLine a' y' r,
     post.length < rules.length ∧
     (r = S4Rule.Elim 1 ∨ r = S4Rule.ReEntry 1) ∧
     LineNonneg midLine ∧ StackBGe e midLine ∧
     s4Step c τ e θ 1 midLine r = some nextLine ∧
     s4Exec c τ e θ 1 nextLine post = some finalLine ∧
     midLine.stk = (a', y') :: rest ∧
     GoodPop c t s (popValue midLine 1))

private theorem posE_child_loop {c τ e θ : Q}
    (hc1 : Q.lt Q.one c) (hτ : Q.le Q.zero τ) (he : Q.le Q.zero e) (hθ : Q.le Q.zero θ)
    (hH2 : ∀ h : Nat, Q.le (Dh c h) (Q.add (Q.add c τ) (Q.mul (Q.add (Q.mul θ c) (Q.ofNat h)) e)))
    {n : Nat}
    (hIH : ∀ (rs : List S4Rule), rs.length < n →
      ∀ (a b t s : Q) (rest : List (Q × Q)) (finalLine : Line),
        LineNonneg { stk := (a, b) :: rest, kern := Kernel.Reach t s } →
        StackBGe e { stk := (a, b) :: rest, kern := Kernel.Reach t s } →
        s4Exec c τ e θ 1 { stk := (a, b) :: rest, kern := Kernel.Reach t s } rs = some finalLine →
        PopOrStayK1 c τ e θ rest t s finalLine rs)
    {z t s : Q} {rest : List (Q × Q)} {finalLine : Line} :
    ∀ (m : Nat) (rs : List S4Rule), rs.length = m → rs.length < n →
      ∀ (aQ yQ aP yP tQ sQ : Q),
        LineNonneg { stk := (aQ, yQ) :: (aP, yP) :: rest, kern := Kernel.Reach tQ sQ } →
        StackBGe e { stk := (aQ, yQ) :: (aP, yP) :: rest, kern := Kernel.Reach tQ sQ } →
        Q.le (Q.add z s) yP →
        (∀ m1, GoodPop c tQ sQ m1 → Q.le yP m1 → GoodPop c (Q.sub t z) s m1) →
        s4Exec c τ e θ 1 { stk := (aQ, yQ) :: (aP, yP) :: rest, kern := Kernel.Reach tQ sQ } rs = some finalLine →
        PopOrStayK1 c τ e θ rest t s finalLine rs := by
  have hc0 : Q.lt Q.zero c := Q.lt_trans Q.zero_lt_one hc1
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro rs hrs hlt aQ yQ aP yP tQ sQ hnn hb hyP htrans hex
    have hQ := hIH rs hlt aQ yQ tQ sQ ((aP, yP) :: rest) finalLine hnn hb hex
    rcases hQ with hstayQ | ⟨post1, mid1, next1, aQ', yQ', r1, hpost1_lt, hr1_or, hnn1, hb1, hstep1, hex1, hstk1, hgoodQ⟩
    · left; simp at hstayQ; omega
    · have hdrop1 : mid1.stk.drop 1 = (aP, yP) :: rest := by rw [hstk1]; rfl
      have hyP_m1 : Q.le yP (popValue mid1 1) := popValue_ge_below hdrop1
      have hzs_m1 : Q.le (Q.add z s) (popValue mid1 1) := Q.le_trans hyP hyP_m1
      have hgood1 : GoodPop c (Q.sub t z) s (popValue mid1 1) := htrans _ hgoodQ hyP_m1
      have hm1_0 : Q.le Q.zero (popValue mid1 1) :=
        Q.le_trans (kernExp_nonneg hnn1) (popValue_ge_kern (by rw [hstk1]; simp))
      have hnn_next1 := s4Step_nonneg (Q.le_of_lt hc0) hτ he hθ hnn1 hstep1
      have hb_next1 := s4Step_stackBGe hb1 hstep1
      have hcond : 1 ≤ 1 ∧ 1 ≤ 1 ∧ 1 + 1 ≤ mid1.stk.length := ⟨Nat.le_refl 1, Nat.le_refl 1, by rw [hstk1]; simp⟩
      have hm1_eq : blockListMax (Q.max (kernExp mid1.kern) yP) (mid1.stk.take 1) = popValue mid1 1 := by
        unfold popValue; rw [hdrop1]
      rcases hr1_or with rfl | rfl
      · simp only [s4Step, hcond, and_self, ite_true, hdrop1] at hstep1
        injection hstep1 with hnext1_eq
        cases post1 with
        | nil => simp [s4Exec] at hex1; subst hex1; rw [← hnext1_eq]; left; simp
        | cons r2 post2 =>
          simp only [s4Exec] at hex1
          cases hs2 : s4Step c τ e θ 1 next1 r2 with
          | none => rw [hs2] at hex1; cases hex1
          | some next2 =>
            rw [hs2] at hex1
            cases r2 with
            | Split _ => rw [← hnext1_eq] at hs2; simp [s4Step] at hs2
            | Elim g2 =>
              have hg2 : g2 = 1 := by
                simp only [s4Step] at hs2; split at hs2
                · rename_i hc2; omega
                · cases hs2
              subst hg2
              have hlen2 : 1 + 1 ≤ next1.stk.length := by
                simp only [s4Step] at hs2; split at hs2
                · rename_i hc2; exact hc2.2.2
                · cases hs2
              right
              refine ⟨post2, next1, next2, aP, yP, S4Rule.Elim 1, by simp at hpost1_lt; omega, Or.inl rfl,
                      hnn_next1, hb_next1, hs2, hex1, by rw [← hnext1_eq], ?_⟩
              have hm2_ge : Q.le (Q.mul c (popValue mid1 1)) (popValue next1 1) := by
                have h := popValue_ge_kern hlen2
                rw [← hnext1_eq, hm1_eq] at h ⊢; exact h
              rcases hgood1 with ⟨h, hh⟩ | hcm1_ge1
              · left; refine ⟨h + 1, ?_⟩
                have hDh : Q.eq (Q.mul (popValue next1 1) (Dh c (h + 1)))
                                (Q.div (Q.mul (popValue next1 1) (Q.add Q.one (Dh c h))) c) :=
                  Q.mul_div_assoc_eq hc0
                refine Q.le_of_eq_right ?_ (Q.eq_symm hDh)
                rw [Q.le_div_iff hc0]
                have hsum : Q.le (Q.mul (Q.add t (Q.mul (Q.ofNat (h + 1)) s)) c)
                                 (Q.mul (Q.mul c (popValue mid1 1)) (Q.add Q.one (Dh c h))) := by
                  have h1 : Q.le (Q.add (Q.add z s) (Q.add (Q.sub t z) (Q.mul (Q.ofNat h) s)))
                                 (Q.add (popValue mid1 1) (Q.mul (popValue mid1 1) (Dh c h))) :=
                    Q.add_le_add hzs_m1 hh
                  have hL : Q.eq (Q.add (Q.add z s) (Q.add (Q.sub t z) (Q.mul (Q.ofNat h) s)))
                                 (Q.add t (Q.mul (Q.ofNat (h + 1)) s)) := by
                    have hh1 : ((h + 1 : Nat) : Int) = (h : Int) + 1 := by omega
                    have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
                    unfold Q.eq Q.add Q.sub Q.mul Q.ofNat; simp only [hcm]; rw [hh1]; grind
                  have hR : Q.eq (Q.add (popValue mid1 1) (Q.mul (popValue mid1 1) (Dh c h)))
                                 (Q.mul (popValue mid1 1) (Q.add Q.one (Dh c h))) :=
                    Q.eq_symm (Q.eq_trans (Q.left_distrib_eq _ Q.one _) (Q.add_eq_add (Q.mul_one_eq _) (Q.eq_refl _)))
                  have h2 := Q.mul_le_mul_of_nonneg_right (Q.le_of_lt hc0)
                    (Q.le_of_eq_left (Q.eq_symm hL) (Q.le_of_eq_right h1 hR))
                  have hR2 : Q.eq (Q.mul (Q.mul (popValue mid1 1) (Q.add Q.one (Dh c h))) c)
                                  (Q.mul (Q.mul c (popValue mid1 1)) (Q.add Q.one (Dh c h))) := by
                    have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
                    unfold Q.eq Q.mul; simp only [hcm]; grind
                  exact Q.le_of_eq_right h2 hR2
                exact Q.le_trans hsum (Q.mul_le_mul_of_nonneg_right
                  (Q.le_of_lt (Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.le_of_lt (Dh_pos hc0 h)))) hm2_ge)
              · right
                have h1 : Q.le Q.one (popValue next1 1) := Q.le_trans hcm1_ge1 hm2_ge
                exact Q.le_trans (Q.le_of_lt hc1)
                  (Q.le_of_eq_left (Q.eq_symm (Q.mul_one_eq c)) (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) h1))
            | ReEntry g2 =>
              have hg2 : g2 = 1 := by
                simp only [s4Step] at hs2; split at hs2
                · rename_i hc2; omega
                · cases hs2
              subst hg2
              have hlen2 : 1 + 1 ≤ next1.stk.length := by
                simp only [s4Step] at hs2; split at hs2
                · rename_i hc2; exact hc2.2.2
                · cases hs2
              right
              refine ⟨post2, next1, next2, aP, yP, S4Rule.ReEntry 1, by simp at hpost1_lt; omega, Or.inr rfl,
                      hnn_next1, hb_next1, hs2, hex1, by rw [← hnext1_eq], ?_⟩
              have hm2_ge : Q.le (Q.mul c (popValue mid1 1)) (popValue next1 1) := by
                have h := popValue_ge_kern hlen2
                rw [← hnext1_eq, hm1_eq] at h ⊢; exact h
              rcases hgood1 with ⟨h, hh⟩ | hcm1_ge1
              · left; refine ⟨h + 1, ?_⟩
                have hDh : Q.eq (Q.mul (popValue next1 1) (Dh c (h + 1)))
                                (Q.div (Q.mul (popValue next1 1) (Q.add Q.one (Dh c h))) c) :=
                  Q.mul_div_assoc_eq hc0
                refine Q.le_of_eq_right ?_ (Q.eq_symm hDh)
                rw [Q.le_div_iff hc0]
                have hsum : Q.le (Q.mul (Q.add t (Q.mul (Q.ofNat (h + 1)) s)) c)
                                 (Q.mul (Q.mul c (popValue mid1 1)) (Q.add Q.one (Dh c h))) := by
                  have h1 : Q.le (Q.add (Q.add z s) (Q.add (Q.sub t z) (Q.mul (Q.ofNat h) s)))
                                 (Q.add (popValue mid1 1) (Q.mul (popValue mid1 1) (Dh c h))) :=
                    Q.add_le_add hzs_m1 hh
                  have hL : Q.eq (Q.add (Q.add z s) (Q.add (Q.sub t z) (Q.mul (Q.ofNat h) s)))
                                 (Q.add t (Q.mul (Q.ofNat (h + 1)) s)) := by
                    have hh1 : ((h + 1 : Nat) : Int) = (h : Int) + 1 := by omega
                    have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
                    unfold Q.eq Q.add Q.sub Q.mul Q.ofNat; simp only [hcm]; rw [hh1]; grind
                  have hR : Q.eq (Q.add (popValue mid1 1) (Q.mul (popValue mid1 1) (Dh c h)))
                                 (Q.mul (popValue mid1 1) (Q.add Q.one (Dh c h))) :=
                    Q.eq_symm (Q.eq_trans (Q.left_distrib_eq _ Q.one _) (Q.add_eq_add (Q.mul_one_eq _) (Q.eq_refl _)))
                  have h2 := Q.mul_le_mul_of_nonneg_right (Q.le_of_lt hc0)
                    (Q.le_of_eq_left (Q.eq_symm hL) (Q.le_of_eq_right h1 hR))
                  have hR2 : Q.eq (Q.mul (Q.mul (popValue mid1 1) (Q.add Q.one (Dh c h))) c)
                                  (Q.mul (Q.mul c (popValue mid1 1)) (Q.add Q.one (Dh c h))) := by
                    have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
                    unfold Q.eq Q.mul; simp only [hcm]; grind
                  exact Q.le_of_eq_right h2 hR2
                exact Q.le_trans hsum (Q.mul_le_mul_of_nonneg_right
                  (Q.le_of_lt (Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.le_of_lt (Dh_pos hc0 h)))) hm2_ge)
              · right
                have h1 : Q.le Q.one (popValue next1 1) := Q.le_trans hcm1_ge1 hm2_ge
                exact Q.le_trans (Q.le_of_lt hc1)
                  (Q.le_of_eq_left (Q.eq_symm (Q.mul_one_eq c)) (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) h1))
      · -- `r1 = ReEntry 1`: recurse on `post1` via `reentry_step_monotone`!
        simp only [s4Step, hcond, and_self, ite_true, hdrop1] at hstep1
        injection hstep1 with hnext1_eq
        rw [← hnext1_eq] at hnn_next1 hb_next1 hex1
        have he_yP : Q.le e yP := hb (aP, yP) (by simp)
        have ht2_ge : Q.le (Q.add (Q.mul (Q.add c τ) (popValue mid1 1)) (Q.mul θ e))
            (Q.add (Q.mul (Q.add c τ) (blockListMax (Q.max (kernExp mid1.kern) yP) (mid1.stk.take 1))) (Q.mul θ yP)) := by
          rw [hm1_eq]; exact Q.add_le_add (Q.le_refl _) (Q.mul_le_mul_of_nonneg_left hθ he_yP)
        have hs2_ge : Q.le (Q.mul (popValue mid1 1) e)
            (Q.mul (blockListMax (Q.max (kernExp mid1.kern) yP) (mid1.stk.take 1)) e) := by
          rw [hm1_eq]; exact Q.le_refl _
        have htrans2 : ∀ m2, GoodPop c
            (Q.add (Q.mul (Q.add c τ) (blockListMax (Q.max (kernExp mid1.kern) yP) (mid1.stk.take 1))) (Q.mul θ yP))
            (Q.mul (blockListMax (Q.max (kernExp mid1.kern) yP) (mid1.stk.take 1)) e) m2 →
            Q.le (Q.max yP (Q.mul (blockListMax (Q.max (kernExp mid1.kern) yP) (mid1.stk.take 1)) e)) m2 →
            GoodPop c (Q.sub t z) s m2 := by
          intro m2 hg2 _
          rcases reentry_step_monotone hc1 hτ he hθ hm1_0 hH2 ht2_ge hs2_ge hg2 with hm12 | hcm2
          · rcases hgood1 with ⟨h, hh⟩ | hcm1
            · exact Or.inl ⟨h, Q.le_trans hh (Q.mul_le_mul_of_nonneg_right (Q.le_of_lt (Dh_pos hc0 h)) hm12)⟩
            · exact Or.inr (Q.le_trans hcm1 (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) hm12))
          · exact Or.inr hcm2
        have hrec := ih post1.length (by omega) post1 rfl (by omega) _ _ _ _ _ _ hnn_next1 hb_next1
          (Q.le_trans hyP (Q.le_max_left _ _)) htrans2 hex1
        rcases hrec with hstay | ⟨post2, mid2, next2, a2, y2, r2, hplt2, hr2, hnn2, hb2, hs2, hex2, hstk2, hgood2⟩
        · exact Or.inl hstay
        · exact Or.inr ⟨post2, mid2, next2, a2, y2, r2, by omega, hr2, hnn2, hb2, hs2, hex2, hstk2, hgood2⟩

private theorem posE_pop_bound {c τ e θ : Q}
    (hc1 : Q.lt Q.one c) (hτ : Q.le Q.zero τ) (he : Q.le Q.zero e) (hθ : Q.le Q.zero θ)
    (hH2 : ∀ h : Nat, Q.le (Dh c h) (Q.add (Q.add c τ) (Q.mul (Q.add (Q.mul θ c) (Q.ofNat h)) e))) :
    ∀ (n : Nat) (rules : List S4Rule), rules.length = n →
      ∀ (a b t s : Q) (rest : List (Q × Q)) (finalLine : Line),
        LineNonneg { stk := (a, b) :: rest, kern := Kernel.Reach t s } →
        StackBGe e { stk := (a, b) :: rest, kern := Kernel.Reach t s } →
        s4Exec c τ e θ 1 { stk := (a, b) :: rest, kern := Kernel.Reach t s } rules = some finalLine →
        PopOrStayK1 c τ e θ rest t s finalLine rules := by
  have hc0 : Q.lt Q.zero c := Q.lt_trans Q.zero_lt_one hc1
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro rules hlen a b t s rest finalLine hnn hb hex
    cases rules with
    | nil => simp [s4Exec] at hex; subst hex; left; simp
    | cons r rs =>
      simp only [s4Exec] at hex
      cases hstep : s4Step c τ e θ 1 { stk := (a, b) :: rest, kern := Kernel.Reach t s } r with
      | none => rw [hstep] at hex; cases hex
      | some line1 =>
        rw [hstep] at hex
        have hnn1 := s4Step_nonneg (Q.le_of_lt hc0) hτ he hθ hnn hstep
        have hb1 := s4Step_stackBGe hb hstep
        cases r with
        | Split z =>
          simp only [s4Step] at hstep
          split at hstep
          · injection hstep with hl1; rw [← hl1] at hnn1 hb1 hex
            have hch := posE_child_loop hc1 hτ he hθ hH2
              (fun rs' hrs' => ih rs'.length hrs' rs' rfl)
              rs.length rs rfl (by simp at hlen; omega) _ _ _ _ _ _ hnn1 hb1
              (Q.le_max_right b (Q.add z s)) (fun _ hg _ => hg) hex
            rcases hch with hstay | ⟨post, mid, next, a', y', rp, hplt, hrp, hnnm, hbm, hsm, hexm, hstkm, hgood⟩
            · exact Or.inl hstay
            · exact Or.inr ⟨post, mid, next, a', y', rp, by simp; omega, hrp, hnnm, hbm, hsm, hexm, hstkm, hgood⟩
          · cases hstep
        | Elim g =>
          have hg : g = 1 ∧ 1 + 1 ≤ ((a, b) :: rest).length := by
            simp only [s4Step] at hstep; split at hstep
            · rename_i hc2; exact ⟨by omega, by omega⟩
            · cases hstep
          rcases hg with ⟨rfl, hlen2⟩
          right
          refine ⟨rs, _, line1, a, b, S4Rule.Elim 1, by simp, Or.inl rfl, hnn, hb, hstep, hex, rfl, Or.inl ⟨0, ?_⟩⟩
          have ht_pop : Q.le t (popValue { stk := (a, b) :: rest, kern := Kernel.Reach t s } 1) :=
            Q.le_trans (Q.le_max_left t s) (popValue_ge_kern hlen2)
          have hL : Q.eq (Q.add t (Q.mul (Q.ofNat 0) s)) t :=
            Q.eq_trans (Q.add_eq_add (Q.eq_refl t) (Q.zero_mul_eq s)) (Q.add_zero_eq t)
          exact Q.le_of_eq_left hL (Q.le_of_eq_right ht_pop (Q.eq_symm (Q.mul_one_eq _)))
        | ReEntry g =>
          have hg : g = 1 ∧ 1 + 1 ≤ ((a, b) :: rest).length := by
            simp only [s4Step] at hstep; split at hstep
            · rename_i hc2; exact ⟨by omega, by omega⟩
            · cases hstep
          rcases hg with ⟨rfl, hlen2⟩
          right
          refine ⟨rs, _, line1, a, b, S4Rule.ReEntry 1, by simp, Or.inr rfl, hnn, hb, hstep, hex, rfl, Or.inl ⟨0, ?_⟩⟩
          have ht_pop : Q.le t (popValue { stk := (a, b) :: rest, kern := Kernel.Reach t s } 1) :=
            Q.le_trans (Q.le_max_left t s) (popValue_ge_kern hlen2)
          have hL : Q.eq (Q.add t (Q.mul (Q.ofNat 0) s)) t :=
            Q.eq_trans (Q.add_eq_add (Q.eq_refl t) (Q.zero_mul_eq s)) (Q.add_zero_eq t)
          exact Q.le_of_eq_left hL (Q.le_of_eq_right ht_pop (Q.eq_symm (Q.mul_one_eq _)))

/-- Necessity direction of Paper 11 Theorem 3.10 (over ALL exact rationals `c > 1, τ ≥ 0, e ≥ 0, θ ≥ 0`
    and ALL finite `S4⁺` derivations, including arbitrary mixed split depths across rounds!). -/
theorem s4plus_posE_necessary {c τ e θ : Q}
    (hc1 : Q.lt Q.one c) (hτ : Q.le Q.zero τ) (he : Q.le Q.zero e) (hθ : Q.le Q.zero θ)
    {rules : List S4Rule} (hacc : s4Accepted c τ e θ 1 rules) :
    Q.lt (Q.mul c e) Q.one ∧
    ∃ h : Nat, Q.lt (Q.min (Q.mul c (Q.add (Q.add c τ) (Q.mul (Q.ofNat h) e)))
                           (Q.add (Q.add c τ) (Q.mul (Q.add (Q.mul θ c) (Q.ofNat h)) e))) (Dh c h) := by
  have hc0 : Q.lt Q.zero c := Q.lt_trans Q.zero_lt_one hc1
  rcases hacc with ⟨finalLine, hex, hlen_fin, hmeas_fin⟩
  have hb0 : StackBGe e (startLine c τ e) := fun p hp => by
    simp only [startLine, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact Q.le_refl e
  have hce_lt1 : Q.lt (Q.mul c e) Q.one :=
    Q.lt_of_le_of_lt (ce_le_measure_of_k1 (Q.le_of_lt hc0) rules (startLine c τ e) finalLine
      (by simp [startLine]) hb0 hex hlen_fin) hmeas_fin
  refine ⟨hce_lt1, Classical.byContradiction fun hno => ?_⟩
  have hH1 : ∀ h : Nat, Q.le (Dh c h) (Q.mul c (Q.add (Q.add c τ) (Q.mul (Q.ofNat h) e))) := fun h => by
    have hn : ¬ Q.lt (Q.min _ _) (Dh c h) := fun hlt => hno ⟨h, hlt⟩
    exact Q.le_trans (Q.le_of_not_lt hn) (Q.min_le_left _ _)
  have hH2 : ∀ h : Nat, Q.le (Dh c h) (Q.add (Q.add c τ) (Q.mul (Q.add (Q.mul θ c) (Q.ofNat h)) e)) := fun h => by
    have hn : ¬ Q.lt (Q.min _ _) (Dh c h) := fun hlt => hno ⟨h, hlt⟩
    exact Q.le_trans (Q.le_of_not_lt hn) (Q.min_le_right _ _)
  -- Top-level induction: whenever watch block `W` guarantees `1 ≤ c * m` on pop, `1 ≤ lineMeasure finalLine`!
  have htop : ∀ (n : Nat) (rs : List S4Rule), rs.length = n →
      ∀ (aW yW a0 y0 tW sW : Q),
        LineNonneg { stk := [(aW, yW), (a0, y0)], kern := Kernel.Reach tW sW } →
        StackBGe e { stk := [(aW, yW), (a0, y0)], kern := Kernel.Reach tW sW } →
        (∀ m, GoodPop c tW sW m → Q.le Q.one (Q.mul c m)) →
        s4Exec c τ e θ 1 { stk := [(aW, yW), (a0, y0)], kern := Kernel.Reach tW sW } rs = some finalLine →
        Q.le Q.one (lineMeasure finalLine) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro rs hlen aW yW a0 y0 tW sW hnn hb hforce hex'
      have hpop := posE_pop_bound hc1 hτ he hθ hH2 rs.length rs rfl aW yW tW sW [(a0, y0)] finalLine hnn hb hex'
      rcases hpop with hstay | ⟨post, mid, next, a', y', rp, hplt, hrp, hnnm, hbm, hsm, hexm, hstkm, hgood⟩
      · simp at hstay; omega
      · have hcm_ge1 : Q.le Q.one (Q.mul c (popValue mid 1)) := hforce _ hgood
        have hm_0 : Q.le Q.zero (popValue mid 1) :=
          Q.le_trans (kernExp_nonneg hnnm) (popValue_ge_kern (by rw [hstkm]; simp))
        have hdrop : mid.stk.drop 1 = [(a0, y0)] := by rw [hstkm]; rfl
        have hcond : 1 ≤ 1 ∧ 1 ≤ 1 ∧ 1 + 1 ≤ mid.stk.length := ⟨Nat.le_refl 1, Nat.le_refl 1, by rw [hstkm]; simp⟩
        have hm_eq : blockListMax (Q.max (kernExp mid.kern) y0) (mid.stk.take 1) = popValue mid 1 := by
          unfold popValue; rw [hdrop]
        have hnn_next := s4Step_nonneg (Q.le_of_lt hc0) hτ he hθ hnnm hsm
        have hb_next := s4Step_stackBGe hbm hsm
        rcases hrp with rfl | rfl
        · simp only [s4Step, hcond, and_self, ite_true, hdrop] at hsm
          injection hsm with hnext_eq
          cases post with
          | nil =>
            simp [s4Exec] at hexm; subst hexm; rw [← hnext_eq, hm_eq]
            exact Q.le_trans hcm_ge1 (blockListMax_ge_acc _ _)
          | cons r2 post2 =>
            simp only [s4Exec] at hexm; rw [← hnext_eq] at hexm
            cases hs2 : s4Step c τ e θ 1 { stk := [(a0, y0)], kern := Kernel.Det _ } r2 with
            | none => rw [hs2] at hexm; cases hexm
            | some _ =>
              cases r2 with
              | Split _ => simp [s4Step] at hs2
              | Elim g2 =>
                simp only [s4Step] at hs2; split at hs2
                · rename_i hc2; simp at hc2; omega
                · cases hs2
              | ReEntry g2 =>
                simp only [s4Step] at hs2; split at hs2
                · rename_i hc2; simp at hc2; omega
                · cases hs2
        · simp only [s4Step, hcond, and_self, ite_true, hdrop] at hsm
          injection hsm with hnext_eq
          rw [← hnext_eq] at hnn_next hb_next hexm
          have he_y0 : Q.le e y0 := hb (a0, y0) (by simp)
          have ht2 : Q.le (Q.add (Q.mul (Q.add c τ) (popValue mid 1)) (Q.mul θ e))
              (Q.add (Q.mul (Q.add c τ) (blockListMax (Q.max (kernExp mid.kern) y0) (mid.stk.take 1))) (Q.mul θ y0)) := by
            rw [hm_eq]; exact Q.add_le_add (Q.le_refl _) (Q.mul_le_mul_of_nonneg_left hθ he_y0)
          have hs2 : Q.le (Q.mul (popValue mid 1) e)
              (Q.mul (blockListMax (Q.max (kernExp mid.kern) y0) (mid.stk.take 1)) e) := by
            rw [hm_eq]; exact Q.le_refl _
          have hforce2 : ∀ m2, GoodPop c
              (Q.add (Q.mul (Q.add c τ) (blockListMax (Q.max (kernExp mid.kern) y0) (mid.stk.take 1))) (Q.mul θ y0))
              (Q.mul (blockListMax (Q.max (kernExp mid.kern) y0) (mid.stk.take 1)) e) m2 →
              Q.le Q.one (Q.mul c m2) := by
            intro m2 hg2
            rcases reentry_step_monotone hc1 hτ he hθ hm_0 hH2 ht2 hs2 hg2 with hm12 | hcm2
            · exact Q.le_trans hcm_ge1 (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) hm12)
            · exact hcm2
          exact ih post.length (by omega) post rfl _ _ _ _ _ _ hnn_next hb_next hforce2 hexm
  have hforce0 : ∀ m, GoodPop c (Q.add c τ) e m → Q.le Q.one (Q.mul c m) := by
    intro m hg
    rcases hg with ⟨h, hh⟩ | hcm
    · have hDh := Dh_pos hc0 h
      have h1 := Q.le_trans (hH1 h) (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) hh)
      have h2 : Q.le (Q.mul Q.one (Dh c h)) (Q.mul (Q.mul c m) (Dh c h)) :=
        Q.le_of_eq_left (Q.one_mul_eq _)
          (Q.le_of_eq_right h1 (Q.eq_symm (Q.mul_assoc_eq c m (Dh c h))))
      exact Q.le_of_mul_le_mul_pos_right hDh h2
    · exact hcm
  exact Q.not_lt_of_le (htop rules.length rules rfl Q.zero e e e (Q.add c τ) e
    (startLine_nonneg (Q.le_of_lt hc0) hτ he) hb0 hforce0 hex) hmeas_fin

/-- Objective function `(t + j * s) / D_j(c)` for choosing optimal split depth `h_r` per round. -/
def phiPos (c t s : Q) (j : Nat) : Q :=
  Q.div (Q.add t (Q.mul (Q.ofNat j) s)) (Dh c j)

/-- Smallest minimizer `h_r ∈ {0, ..., H}` of `phiPos c t s j` (constructive sufficiency). -/
def bestH (c t s : Q) : Nat → Nat
  | 0 => 0
  | H + 1 =>
      let prev := bestH c t s H
      if Q.lt (phiPos c t s (H + 1)) (phiPos c t s prev) then H + 1 else prev

theorem bestH_spec (c t s : Q) :
    ∀ H : Nat,
      bestH c t s H ≤ H ∧
      (∀ j ≤ H, Q.le (phiPos c t s (bestH c t s H)) (phiPos c t s j)) ∧
      (∀ j < bestH c t s H, Q.lt (phiPos c t s (bestH c t s H)) (phiPos c t s j))
  | 0 => ⟨Nat.le_refl 0, fun j hj => by have hj0 : j = 0 := Nat.le_zero.mp hj; rw [hj0]; exact Q.le_refl _,
          fun j hj => by unfold bestH at hj; omega⟩
  | H + 1 => by
    have ⟨hble, hmin, hstrict⟩ := bestH_spec c t s H
    unfold bestH; dsimp only
    split
    · rename_i hlt
      refine ⟨Nat.le_refl _, ?_, ?_⟩
      · intro j hj
        by_cases hjH : j ≤ H
        · exact Q.le_of_lt (Q.lt_of_lt_of_le hlt (hmin j hjH))
        · have : j = H + 1 := by omega
          subst this; exact Q.le_refl _
      · intro j hj
        exact Q.lt_of_lt_of_le hlt (hmin j (by omega))
    · rename_i hnot
      have hge := Q.le_of_not_lt hnot
      refine ⟨by omega, ?_, hstrict⟩
      intro j hj
      by_cases hjH : j ≤ H
      · exact hmin j hjH
      · have : j = H + 1 := by omega
        subst this; exact hge

/-- For `c > 1`, `D_h(c) ≥ (h + 1) / c^h` (so `t = m * D_h(c) - h * s ≥ m / c^h > s`). -/
theorem Dh_ge_succ_div_pow {c : Q} (hc1 : Q.lt Q.one c) :
    ∀ h : Nat, Q.le (Q.div (Q.ofNat (h + 1)) (Q.pow c h)) (Dh c h)
  | 0 => Q.le_of_eq (by unfold Q.eq Q.div Q.ofNat Q.pow Dh; unfold Q.one; simp)
  | h + 1 => by
    have hc0 : Q.lt Q.zero c := Q.lt_trans Q.zero_lt_one hc1
    have hph := Q.pow_pos hc0 h
    have ih := Dh_ge_succ_div_pow hc1 h
    have h1ge : Q.le (Q.div Q.one (Q.pow c h)) Q.one := by
      rw [Q.div_le_iff hph]
      exact Q.le_of_eq_right (Q.pow_ge_one (Q.le_of_lt hc1) h) (Q.eq_symm (Q.one_mul_eq _))
    have hsum : Q.le (Q.div (Q.ofNat (h + 2)) (Q.pow c h)) (Q.add Q.one (Dh c h)) := by
      have h2 : Q.eq (Q.div (Q.ofNat (h + 2)) (Q.pow c h))
                     (Q.add (Q.div Q.one (Q.pow c h)) (Q.div (Q.ofNat (h + 1)) (Q.pow c h))) := by
        have hn : Q.eq (Q.ofNat (h + 2)) (Q.add Q.one (Q.ofNat (h + 1))) := by
          unfold Q.eq Q.ofNat Q.add Q.one; simp; omega
        exact Q.eq_trans (Q.div_eq_div hph hn (Q.eq_refl _)) (div_add_eq hph)
      exact Q.le_of_eq_left h2 (Q.add_le_add h1ge ih)
    unfold Dh
    exact Q.le_of_eq_left (Q.eq_symm (div_pow_succ_eq hc0 h)) (Q.div_le_div_of_pos_right hc0 hsum)

/-- Legality Lemma + `c(2 - c) = 1 - (c - 1)² < 1`:
    At the smallest minimizer `h = bestH c t s H ≥ 1`, whenever `c > 1, t > 0, 0 ≤ s, 0 ≤ e ≤ c * s`,
    BOTH `s < m / c^h` (guaranteeing every split `z_i > 0`) AND `e < m / c^h` hold! -/
theorem bestH_legal_splits {c t s e : Q} {H : Nat}
    (hc1 : Q.lt Q.one c) (ht0 : Q.lt Q.zero t) (hs0 : Q.le Q.zero s)
    (he_cs : Q.le e (Q.mul c s))
    (hh_pos : 1 ≤ bestH c t s H) :
    let h := bestH c t s H
    let m := phiPos c t s h
    Q.lt s (Q.div m (Q.pow c h)) ∧ Q.lt e (Q.div m (Q.pow c h)) := by
  have hc0 : Q.lt Q.zero c := Q.lt_trans Q.zero_lt_one hc1
  let h := bestH c t s H
  let m := phiPos c t s h
  have hlt_prev : Q.lt m (phiPos c t s (h - 1)) :=
    (bestH_spec c t s H).2.2 (h - 1) (by omega)
  have hD_prev := Dh_pos hc0 (h - 1)
  have hD_h := Dh_pos hc0 h
  have hph := Q.pow_pos hc0 h
  have hm_pos : Q.lt Q.zero m :=
    Q.div_pos (Q.add_pos_of_pos_of_nonneg ht0 (Q.mul_nonneg (Q.zero_le_ofNat h) hs0)) hD_h
  have hlt1 : Q.lt (Q.mul m (Dh c (h - 1))) (Q.add t (Q.mul (Q.ofNat (h - 1)) s)) :=
    (Q.lt_div_iff hD_prev).mp hlt_prev
  have hmh : Q.eq (Q.mul m (Dh c h)) (Q.add t (Q.mul (Q.ofNat h) s)) := Q.div_mul_cancel hD_h
  have hs_lt_diff : Q.lt s (Q.mul m (Q.sub (Dh c h) (Dh c (h - 1)))) := by
    have hpos := Q.sub_pos_of_lt hlt1
    have heq : Q.eq (Q.sub (Q.add t (Q.mul (Q.ofNat (h - 1)) s)) (Q.mul m (Dh c (h - 1))))
                    (Q.sub (Q.mul m (Q.sub (Dh c h) (Dh c (h - 1)))) s) := by
      have h1 : Q.eq (Q.add (Q.add t (Q.mul (Q.ofNat (h - 1)) s)) s) (Q.mul m (Dh c h)) := by
        have hstep : Q.eq (Q.add (Q.add t (Q.mul (Q.ofNat (h - 1)) s)) s) (Q.add t (Q.mul (Q.ofNat h) s)) := by
          have hh' : ((h - 1 : Nat) : Int) + 1 = (h : Int) := by omega
          have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
          unfold Q.eq Q.add Q.mul Q.ofNat; simp only [hcm]; grind
        exact Q.eq_trans hstep (Q.eq_symm hmh)
      have h2 : Q.eq (Q.add t (Q.mul (Q.ofNat (h - 1)) s)) (Q.sub (Q.mul m (Dh c h)) s) :=
        Q.eq_trans (Q.eq_symm (Q.add_sub_cancel_eq _ s)) (Q.sub_eq_sub h1 (Q.eq_refl s))
      have h3 : Q.eq (Q.sub (Q.sub (Q.mul m (Dh c h)) s) (Q.mul m (Dh c (h - 1))))
                     (Q.sub (Q.mul m (Q.sub (Dh c h) (Dh c (h - 1)))) s) := by
        have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
        unfold Q.eq Q.sub Q.mul; simp only [hcm]; grind
      exact Q.eq_trans (Q.sub_eq_sub h2 (Q.eq_refl _)) h3
    exact Q.lt_of_sub_pos (Q.lt_of_eq_right hpos heq)
  have hdiff : Q.eq (Q.sub (Dh c h) (Dh c (h - 1))) (Q.div (Q.sub (Q.ofNat 2) c) (Q.pow c h)) := by
    have hh1 : (h - 1) + 1 = h := by omega
    have hd := Dh_diff_eq hc0 (h - 1)
    rw [hh1] at hd; exact hd
  have hs_lt_2mc : Q.lt s (Q.div (Q.mul m (Q.sub (Q.ofNat 2) c)) (Q.pow c h)) :=
    Q.lt_of_eq_right hs_lt_diff (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl m) hdiff) (Q.mul_div_assoc_eq hph))
  have h2mc_lt1 : Q.lt (Q.sub (Q.ofNat 2) c) Q.one := by
    have hpos := Q.sub_pos_of_lt hc1
    have heq : Q.eq (Q.sub c Q.one) (Q.sub Q.one (Q.sub (Q.ofNat 2) c)) := by
      have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
      unfold Q.eq Q.sub Q.ofNat Q.one; simp only [hcm]; grind
    exact Q.lt_of_sub_pos (Q.lt_of_eq_right hpos heq)
  have hs_lt_mch : Q.lt s (Q.div m (Q.pow c h)) := by
    have h1 : Q.lt (Q.mul m (Q.sub (Q.ofNat 2) c)) m :=
      Q.lt_of_eq_right (Q.mul_lt_mul_of_pos_left hm_pos h2mc_lt1) (Q.mul_one_eq m)
    exact Q.lt_trans hs_lt_2mc ((Q.div_lt_iff hph).mpr
      (Q.lt_of_eq_right h1 (Q.eq_symm (Q.div_mul_cancel hph))))
  have hc2mc_le1 : Q.le (Q.mul c (Q.sub (Q.ofNat 2) c)) Q.one := by
    have hsq : Q.le Q.zero (Q.mul (Q.sub c Q.one) (Q.sub c Q.one)) :=
      Q.mul_nonneg (Q.le_of_lt (Q.sub_pos_of_lt hc1)) (Q.le_of_lt (Q.sub_pos_of_lt hc1))
    have heq : Q.eq (Q.mul (Q.sub c Q.one) (Q.sub c Q.one)) (Q.sub Q.one (Q.mul c (Q.sub (Q.ofNat 2) c))) := by
      have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
      unfold Q.eq Q.mul Q.sub Q.ofNat Q.one; simp only [hcm]; grind
    exact Q.le_of_sub_nonneg (Q.le_of_eq_right hsq heq)
  have he_lt_mch : Q.lt e (Q.div m (Q.pow c h)) := by
    have h1 := Q.mul_lt_mul_of_pos_left hc0 hs_lt_2mc
    have h2 : Q.eq (Q.mul c (Q.div (Q.mul m (Q.sub (Q.ofNat 2) c)) (Q.pow c h)))
                   (Q.div (Q.mul m (Q.mul c (Q.sub (Q.ofNat 2) c))) (Q.pow c h)) := by
      have hmul : Q.eq (Q.mul c (Q.mul m (Q.sub (Q.ofNat 2) c))) (Q.mul m (Q.mul c (Q.sub (Q.ofNat 2) c))) := by
        have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
        unfold Q.eq Q.mul; simp only [hcm]; grind
      exact Q.eq_trans (Q.mul_div_assoc_eq hph) (Q.div_eq_div hph hmul (Q.eq_refl _))
    have h3 : Q.le (Q.div (Q.mul m (Q.mul c (Q.sub (Q.ofNat 2) c))) (Q.pow c h)) (Q.div m (Q.pow c h)) :=
      Q.div_le_div_of_pos_right hph
        (Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hm_pos) hc2mc_le1) (Q.mul_one_eq m))
    exact Q.lt_of_le_of_lt he_cs (Q.lt_of_lt_of_le (Q.lt_of_eq_right h1 h2) h3)
  exact ⟨hs_lt_mch, he_lt_mch⟩

/-- Constructive `h`-split + `h`-elimination chain for positive-`e` `k = 1` watch-block processing. -/
def buildPosEChain (c s : Q) : Nat → Q → List S4Rule
  | 0, _ => []
  | h + 1, m =>
      let z := Q.sub (Q.div m c) s
      S4Rule.Split z :: buildPosEChain c s h (Q.div m c) ++ [S4Rule.Elim 1]

/-- Exact simulation of `buildPosEChain c s h m`: reduces `(0, e) :: rest, Reach t s`
    to a line whose top block + kernel have exact pop value `m = phiPos c t s h`. -/
theorem posEChain_sound {c τ e θ : Q} (hc1 : Q.lt Q.one c) :
    ∀ (h : Nat) (t s m : Q) (rest : List (Q × Q)),
      Q.le Q.zero s → Q.le s e → Q.eq (Q.mul m (Dh c h)) (Q.add t (Q.mul (Q.ofNat h) s)) →
      Q.lt s (Q.div m (Q.pow c h)) → Q.le e (Q.div m (Q.pow c h)) →
      ∃ lf, s4Exec c τ e θ 1 (Line.mk ((Q.zero, e) :: rest) (Kernel.Reach t s)) (buildPosEChain c s h m) = some lf ∧
        (if h = 0 then
           LineEq lf (Line.mk ((Q.zero, e) :: rest) (Kernel.Reach m s))
         else
           LineEq lf (Line.mk ((Q.div m c, Q.div m c) :: rest) (Kernel.Det m))) := by
  have hc0 : Q.lt Q.zero c := Q.lt_trans Q.zero_lt_one hc1
  intro h
  induction h with
  | zero =>
    intro t s m rest _ _ hmh _ _
    simp only [buildPosEChain, ite_true]
    have htm : Q.eq t m := by
      unfold Dh at hmh
      have h1 : Q.eq (Q.add t (Q.mul (Q.ofNat 0) s)) t :=
        Q.eq_trans (Q.add_eq_add (Q.eq_refl t) (Q.zero_mul_eq s)) (Q.add_zero_eq t)
      exact Q.eq_symm (Q.eq_trans (Q.eq_symm (Q.mul_one_eq m)) (Q.eq_trans hmh h1))
    exact ⟨_, rfl, ⟨stackEq_refl _, KernelEq.reach htm (Q.eq_refl s)⟩⟩
  | succ h ih =>
    intro t s m rest hs0 hse hmh hs_lt he_le
    have hph := Q.pow_pos hc0 h
    have hph1 := Q.pow_pos hc0 (h + 1)
    have hpow_ge1 : Q.le Q.one (Q.pow c h) := Q.pow_ge_one (Q.le_of_lt hc1) h
    have hm_pos : Q.lt Q.zero m := by
      have h1 : Q.lt Q.zero (Q.div m (Q.pow c (h + 1))) := Q.lt_of_le_of_lt hs0 hs_lt
      exact Q.lt_of_eq_left (Q.eq_symm (Q.zero_mul_eq _)) ((Q.lt_div_iff hph1).mp h1)
    let m' := Q.div m c
    let z := Q.sub m' s
    have hm'_pow : Q.eq (Q.div m' (Q.pow c h)) (Q.div m (Q.pow c (h + 1))) := by
      have h1 : Q.eq (Q.div (Q.div m c) (Q.pow c h)) (Q.div m (Q.mul c (Q.pow c h))) := by
        have hch : Q.lt Q.zero (Q.mul c (Q.pow c h)) := Q.mul_pos hc0 hph
        apply Q.le_antisymm_eq
        · rw [Q.le_div_iff hch]
          exact Q.le_of_eq (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.mul_comm_eq c _))
            (Q.eq_trans (Q.eq_symm (Q.mul_assoc_eq _ _ c))
              (Q.eq_trans (Q.mul_eq_mul (Q.div_mul_cancel hph) (Q.eq_refl c)) (Q.div_mul_cancel hc0))))
        · rw [Q.le_div_iff hph, Q.le_div_iff hc0]
          exact Q.le_of_eq (Q.eq_trans (Q.mul_assoc_eq _ _ c)
            (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.mul_comm_eq _ c)) (Q.div_mul_cancel hch)))
      exact h1
    have hdiv_le : Q.le (Q.div m (Q.pow c (h + 1))) m' := by
      have h1 : Q.le (Q.div m' (Q.pow c h)) (Q.div m' Q.one) :=
        Q.div_le_div_of_pos_left (Q.le_of_lt (Q.div_pos hm_pos hc0)) Q.zero_lt_one hpow_ge1
      have hdiv1 : Q.eq (Q.div m' Q.one) m' :=
        Q.le_antisymm_eq ((Q.div_le_iff Q.zero_lt_one).mpr (Q.le_of_eq (Q.eq_symm (Q.mul_one_eq m'))))
                         ((Q.le_div_iff Q.zero_lt_one).mpr (Q.le_of_eq (Q.mul_one_eq m')))
      exact Q.le_of_eq_left (Q.eq_symm hm'_pow) (Q.le_of_eq_right h1 hdiv1)
    have hz_pos : Q.lt Q.zero z := Q.sub_pos_of_lt (Q.lt_of_lt_of_le hs_lt hdiv_le)
    have hm'Dh : Q.eq (Q.mul m' (Dh c h)) (Q.add (Q.sub t z) (Q.mul (Q.ofNat h) s)) := by
      have h1 : Q.eq (Q.mul m (Dh c (h + 1))) (Q.add m' (Q.mul m' (Dh c h))) := by
        change Q.eq (Q.mul m (Q.div (Q.add Q.one (Dh c h)) c)) (Q.add m' (Q.mul m' (Dh c h)))
        have ha : Q.eq (Q.mul m (Q.div (Q.add Q.one (Dh c h)) c)) (Q.mul m' (Q.add Q.one (Dh c h))) := by
          have hl := Q.mul_div_assoc_eq (a := m) (b := Q.add Q.one (Dh c h)) hc0
          have hr : Q.eq (Q.mul m' (Q.add Q.one (Dh c h))) (Q.div (Q.mul m (Q.add Q.one (Dh c h))) c) :=
            Q.eq_trans (Q.mul_comm_eq m' _) (Q.eq_trans (Q.mul_div_assoc_eq hc0)
              (Q.div_eq_div hc0 (Q.mul_comm_eq _ m) (Q.eq_refl c)))
          exact Q.eq_trans hl (Q.eq_symm hr)
        exact Q.eq_trans ha (Q.eq_trans (Q.left_distrib_eq m' Q.one _) (Q.add_eq_add (Q.mul_one_eq m') (Q.eq_refl _)))
      have h2 : Q.eq (Q.add t (Q.mul (Q.ofNat (h + 1)) s)) (Q.add m' (Q.add (Q.sub t z) (Q.mul (Q.ofNat h) s))) := by
        have hzs : Q.eq (Q.add z s) m' := Q.sub_add_cancel_eq m' s
        have hh1 : ((h + 1 : Nat) : Int) = (h : Int) + 1 := by omega
        have hstep : Q.eq (Q.add t (Q.mul (Q.ofNat (h + 1)) s))
                          (Q.add (Q.add z s) (Q.add (Q.sub t z) (Q.mul (Q.ofNat h) s))) := by
          have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
          unfold Q.eq Q.add Q.sub Q.mul Q.ofNat; simp only [hcm]; rw [hh1]; grind
        exact Q.eq_trans hstep (Q.add_eq_add hzs (Q.eq_refl _))
      have h3 : Q.eq (Q.add m' (Q.mul m' (Dh c h))) (Q.add m' (Q.add (Q.sub t z) (Q.mul (Q.ofNat h) s))) :=
        Q.eq_trans (Q.eq_symm h1) (Q.eq_trans hmh h2)
      have hcancel : ∀ a b d : Q, Q.eq (Q.add a b) (Q.add a d) → Q.eq b d := fun a b d heq => by
        have hsub := Q.sub_eq_sub heq (Q.eq_refl a)
        have hca : ∀ x : Q, Q.eq (Q.sub (Q.add a x) a) x := fun x =>
          Q.eq_trans (Q.sub_eq_sub (Q.add_comm_eq a x) (Q.eq_refl a)) (Q.add_sub_cancel_eq x a)
        exact Q.eq_trans (Q.eq_symm (hca b)) (Q.eq_trans hsub (hca d))
      exact hcancel m' _ _ h3
    have htz_pos : Q.lt Q.zero (Q.sub t z) := by
      have hDge := Dh_ge_succ_div_pow hc1 h
      have h1 : Q.le (Q.mul m' (Q.div (Q.ofNat (h + 1)) (Q.pow c h))) (Q.mul m' (Dh c h)) :=
        Q.mul_le_mul_of_nonneg_left (Q.le_of_lt (Q.div_pos hm_pos hc0)) hDge
      have h2 : Q.eq (Q.mul m' (Q.div (Q.ofNat (h + 1)) (Q.pow c h)))
                     (Q.add (Q.div m' (Q.pow c h)) (Q.mul (Q.ofNat h) (Q.div m' (Q.pow c h)))) := by
        have hn : Q.eq (Q.ofNat (h + 1)) (Q.add Q.one (Q.ofNat h)) := by unfold Q.eq Q.ofNat Q.add Q.one; simp; omega
        have ha : Q.eq (Q.div (Q.ofNat (h + 1)) (Q.pow c h))
                       (Q.add (Q.div Q.one (Q.pow c h)) (Q.div (Q.ofNat h) (Q.pow c h))) :=
          Q.eq_trans (Q.div_eq_div hph hn (Q.eq_refl _)) (div_add_eq hph)
        have hb : Q.eq (Q.mul m' (Q.div Q.one (Q.pow c h))) (Q.div m' (Q.pow c h)) :=
          Q.eq_trans (Q.mul_div_assoc_eq hph) (Q.div_eq_div hph (Q.mul_one_eq m') (Q.eq_refl _))
        have hc' : Q.eq (Q.mul m' (Q.div (Q.ofNat h) (Q.pow c h))) (Q.mul (Q.ofNat h) (Q.div m' (Q.pow c h))) :=
          Q.eq_trans (Q.mul_div_assoc_eq hph) (Q.eq_trans (Q.div_eq_div hph (Q.mul_comm_eq m' _) (Q.eq_refl _))
            (Q.eq_symm (Q.mul_div_assoc_eq hph)))
        exact Q.eq_trans (Q.mul_eq_mul (Q.eq_refl m') ha)
          (Q.eq_trans (Q.left_distrib_eq m' _ _) (Q.add_eq_add hb hc'))
      have hs_lt' : Q.lt s (Q.div m' (Q.pow c h)) := Q.lt_of_eq_right hs_lt (Q.eq_symm hm'_pow)
      have h3 : Q.lt (Q.add s (Q.mul (Q.ofNat h) s))
                     (Q.add (Q.div m' (Q.pow c h)) (Q.mul (Q.ofNat h) (Q.div m' (Q.pow c h)))) :=
        Q.add_lt_add_of_lt_of_le hs_lt' (Q.mul_le_mul_of_nonneg_left (Q.zero_le_ofNat h) (Q.le_of_lt hs_lt'))
      have h4 : Q.lt (Q.add s (Q.mul (Q.ofNat h) s)) (Q.add (Q.sub t z) (Q.mul (Q.ofNat h) s)) :=
        Q.lt_of_lt_of_le h3 (Q.le_of_eq_left (Q.eq_symm h2) (Q.le_of_eq_right h1 hm'Dh))
      have hpos := Q.sub_pos_of_lt h4
      have hsub_s : Q.eq (Q.sub (Q.add (Q.sub t z) (Q.mul (Q.ofNat h) s)) (Q.add s (Q.mul (Q.ofNat h) s)))
                         (Q.sub (Q.sub t z) s) := by
        have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
        unfold Q.eq Q.sub Q.add; simp only [hcm]; grind
      exact Q.lt_of_le_of_lt hs0 (Q.lt_of_sub_pos (Q.lt_of_eq_right hpos hsub_s))
    have hzt : Q.lt z t := Q.lt_of_sub_pos htz_pos
    have hsplit : s4Step c τ e θ 1 (Line.mk ((Q.zero, e) :: rest) (Kernel.Reach t s)) (S4Rule.Split z) =
        some (Line.mk ((Q.zero, Q.max e s) :: (Q.max Q.zero (Q.add z s), Q.max e (Q.add z s)) :: rest)
          (Kernel.Reach (Q.sub t z) s)) := by
      simp only [s4Step, hz_pos, hzt, and_self, ite_true]
    have hzs_eq : Q.eq (Q.add z s) m' := Q.sub_add_cancel_eq m' s
    have hm'_nn : Q.le Q.zero m' := Q.le_of_lt (Q.div_pos hm_pos hc0)
    have hLine1 : LineEq
        (Line.mk ((Q.zero, Q.max e s) :: (Q.max Q.zero (Q.add z s), Q.max e (Q.add z s)) :: rest)
          (Kernel.Reach (Q.sub t z) s))
        (Line.mk ((Q.zero, e) :: (m', m') :: rest) (Kernel.Reach (Q.sub t z) s)) :=
      ⟨StackEq.cons (Q.eq_refl Q.zero) (Q.max_eq_left hse)
         (StackEq.cons
           (Q.eq_trans (Q.max_eq_max (Q.eq_refl Q.zero) hzs_eq) (Q.max_eq_right hm'_nn))
           (Q.eq_trans (Q.max_eq_max (Q.eq_refl e) hzs_eq) (Q.max_eq_right (Q.le_trans he_le hdiv_le)))
           (stackEq_refl rest)),
       kernelEq_refl _⟩
    rcases ih (Q.sub t z) s m' ((m', m') :: rest) hs0 hse hm'Dh
      (Q.lt_of_eq_right hs_lt (Q.eq_symm hm'_pow))
      (Q.le_of_eq_right he_le (Q.eq_symm hm'_pow)) with ⟨lf_ih, hex_ih, hleq_ih⟩
    rcases s4Exec_cong hLine1 hex_ih with ⟨lf_sub, hex_sub, hleq_sub⟩
    have helim_res : ∃ lf_e, s4Exec c τ e θ 1 lf_sub [S4Rule.Elim 1] = some lf_e ∧
        LineEq lf_e (Line.mk ((m', m') :: rest) (Kernel.Det m)) := by
      by_cases hh0 : h = 0
      · simp only [hh0, ite_true] at hleq_ih
        have hsub_eq := lineEq_trans hleq_sub hleq_ih
        have hs1 : s4Exec c τ e θ 1 (Line.mk ((Q.zero, e) :: (m', m') :: rest) (Kernel.Reach m' s)) [S4Rule.Elim 1] =
            some (Line.mk ((m', m') :: rest) (Kernel.Det (Q.mul c (blockListMax (Q.max (Q.max m' s) m') [(Q.zero, e)])))) := by
          simp [s4Exec, s4Step, kernExp]
        have hm_seen : Q.eq (blockListMax (Q.max (Q.max m' s) m') [(Q.zero, e)]) m' := by
          apply Q.le_antisymm_eq
          · apply blockListMax_le (Q.max_le (Q.max_le (Q.le_refl m') (Q.le_trans hse (Q.le_trans he_le hdiv_le))) (Q.le_refl m'))
            intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
            exact ⟨hm'_nn, Q.le_trans he_le hdiv_le⟩
          · exact Q.le_trans (Q.le_max_right _ m') (blockListMax_ge_acc _ _)
        rcases s4Exec_cong hsub_eq hs1 with ⟨lf_e, hex_e, hleq_e⟩
        exact ⟨lf_e, hex_e, lineEq_trans hleq_e ⟨stackEq_refl _, KernelEq.det (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl c) hm_seen) (Q.mul_div_cancel hc0))⟩⟩
      · simp only [hh0, ite_false] at hleq_ih
        have hsub_eq := lineEq_trans hleq_sub hleq_ih
        have hm'c_le : Q.le (Q.div m' c) m' := by
          rw [Q.div_le_iff hc0]
          exact Q.le_of_eq_left (Q.eq_symm (Q.mul_one_eq m')) (Q.mul_le_mul_of_nonneg_left hm'_nn (Q.le_of_lt hc1))
        have hs1 : s4Exec c τ e θ 1 (Line.mk ((Q.div m' c, Q.div m' c) :: (m', m') :: rest) (Kernel.Det m')) [S4Rule.Elim 1] =
            some (Line.mk ((m', m') :: rest) (Kernel.Det (Q.mul c (blockListMax (Q.max m' m') [(Q.div m' c, Q.div m' c)])))) := by
          simp [s4Exec, s4Step, kernExp]
        have hm_seen : Q.eq (blockListMax (Q.max m' m') [(Q.div m' c, Q.div m' c)]) m' := by
          apply Q.le_antisymm_eq
          · apply blockListMax_le (Q.max_le (Q.le_refl m') (Q.le_refl m'))
            intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
            exact ⟨hm'c_le, hm'c_le⟩
          · exact Q.le_trans (Q.le_max_right _ m') (blockListMax_ge_acc _ _)
        rcases s4Exec_cong hsub_eq hs1 with ⟨lf_e, hex_e, hleq_e⟩
        exact ⟨lf_e, hex_e, lineEq_trans hleq_e ⟨stackEq_refl _, KernelEq.det (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl c) hm_seen) (Q.mul_div_cancel hc0))⟩⟩
    rcases helim_res with ⟨lf_e, hex_e, hleq_e⟩
    refine ⟨lf_e, ?_, by simp only [Nat.succ_ne_zero, ite_false]; exact hleq_e⟩
    change s4Exec c τ e θ 1 (Line.mk ((Q.zero, e) :: rest) (Kernel.Reach t s))
      (S4Rule.Split z :: buildPosEChain c s h m' ++ [S4Rule.Elim 1]) = some lf_e
    simp only [List.cons_append, s4Exec]; rw [hsplit]
    exact s4Exec_append hex_sub hex_e

/-- Helper: finishing `[(0, e), (e, e)], Reach t s` via `bestH` + `Elim 1` (if `c * m < 1`) or `ReEntry 1` (if `m ≤ 1`). -/
private theorem posE_oneRound_step {c τ e θ t s : Q} {H : Nat}
    (hc1 : Q.lt Q.one c) (he0 : Q.le Q.zero e) (hce : Q.lt (Q.mul c e) Q.one)
    (ht0 : Q.lt Q.zero t) (hs0 : Q.le Q.zero s) (hse : Q.le s e) (he_cs : Q.le e (Q.mul c s))
    (he_le_t : Q.le e t) :
    let h := bestH c t s H
    let m := phiPos c t s h
    (Q.lt (Q.mul c m) Q.one →
      ∃ rs fl, s4Exec c τ e θ 1 (Line.mk [(Q.zero, e), (e, e)] (Kernel.Reach t s)) rs = some fl ∧ isAccepted 1 fl) ∧
    (Q.le m Q.one →
      ∃ rs fl, s4Exec c τ e θ 1 (Line.mk [(Q.zero, e), (e, e)] (Kernel.Reach t s)) rs = some fl ∧
        LineEq fl (Line.mk [(Q.zero, e), (e, e)] (Kernel.Reach (Q.add (Q.mul (Q.add c τ) m) (Q.mul θ e)) (Q.mul m e)))) := by
  have hc0 : Q.lt Q.zero c := Q.lt_trans Q.zero_lt_one hc1
  let h := bestH c t s H
  let m := phiPos c t s h
  have hDh := Dh_pos hc0 h
  have hmh : Q.eq (Q.mul m (Dh c h)) (Q.add t (Q.mul (Q.ofNat h) s)) := Q.div_mul_cancel hDh
  have he_lt1 : Q.lt e Q.one :=
    Q.lt_of_le_of_lt (Q.le_of_eq_left (Q.eq_symm (Q.one_mul_eq e)) (Q.mul_le_mul_of_nonneg_right he0 (Q.le_of_lt hc1))) hce
  have hchain : ∃ lf, s4Exec c τ e θ 1 (Line.mk [(Q.zero, e), (e, e)] (Kernel.Reach t s)) (buildPosEChain c s h m) = some lf ∧
      (if h = 0 then LineEq lf (Line.mk [(Q.zero, e), (e, e)] (Kernel.Reach m s))
       else LineEq lf (Line.mk [(Q.div m c, Q.div m c), (e, e)] (Kernel.Det m))) := by
    by_cases hh0 : h = 0
    · rw [hh0]; simp only [buildPosEChain, ite_true]
      have htm : Q.eq t m := by
        have h1 : Q.eq (Q.add t (Q.mul (Q.ofNat 0) s)) t :=
          Q.eq_trans (Q.add_eq_add (Q.eq_refl t) (Q.zero_mul_eq s)) (Q.add_zero_eq t)
        have h2 : Q.eq m t := by
          have := hmh; rw [hh0] at this; unfold Dh at this
          exact Q.eq_trans (Q.eq_symm (Q.mul_one_eq m)) (Q.eq_trans this h1)
        exact Q.eq_symm h2
      exact ⟨_, rfl, ⟨stackEq_refl _, KernelEq.reach htm (Q.eq_refl s)⟩⟩
    · have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr hh0
      have ⟨hs_lt, he_lt⟩ := bestH_legal_splits hc1 ht0 hs0 he_cs hh1
      exact posEChain_sound hc1 h t s m [(e, e)] hs0 hse hmh hs_lt (Q.le_of_lt he_lt)
  rcases hchain with ⟨lf_ch, hex_ch, hleq_ch⟩
  have hm_pos : Q.lt Q.zero m :=
    Q.div_pos (Q.add_pos_of_pos_of_nonneg ht0 (Q.mul_nonneg (Q.zero_le_ofNat h) hs0)) hDh
  have he_le_m : Q.le e m := by
    by_cases hh0 : h = 0
    · have h1 : Q.eq m t := by
        have := hmh; rw [hh0] at this; unfold Dh at this
        have h0 : Q.eq (Q.add t (Q.mul (Q.ofNat 0) s)) t :=
          Q.eq_trans (Q.add_eq_add (Q.eq_refl t) (Q.zero_mul_eq s)) (Q.add_zero_eq t)
        exact Q.eq_trans (Q.eq_symm (Q.mul_one_eq m)) (Q.eq_trans this h0)
      exact Q.le_of_eq_right he_le_t (Q.eq_symm h1)
    · have ⟨_, he_lt⟩ := bestH_legal_splits hc1 ht0 hs0 he_cs (Nat.one_le_iff_ne_zero.mpr hh0)
      have hdiv_le : Q.le (Q.div m (Q.pow c h)) m := by
        rw [Q.div_le_iff (Q.pow_pos hc0 h)]
        exact Q.le_of_eq_left (Q.eq_symm (Q.mul_one_eq m))
          (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hm_pos) (Q.pow_ge_one (Q.le_of_lt hc1) h))
      exact Q.le_trans (Q.le_of_lt he_lt) hdiv_le
  have hmc_le : Q.le (Q.div m c) m := by
    rw [Q.div_le_iff hc0]
    exact Q.le_of_eq_left (Q.eq_symm (Q.mul_one_eq m))
      (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hm_pos) (Q.le_of_lt hc1))
  have hm_top_elim : ∃ lf_e, s4Exec c τ e θ 1 lf_ch [S4Rule.Elim 1] = some lf_e ∧
      LineEq lf_e (Line.mk [(e, e)] (Kernel.Det (Q.mul c m))) := by
    by_cases hh0 : h = 0
    · simp only [hh0, ite_true] at hleq_ch
      have hs1 : s4Exec c τ e θ 1 (Line.mk [(Q.zero, e), (e, e)] (Kernel.Reach m s)) [S4Rule.Elim 1] =
          some (Line.mk [(e, e)] (Kernel.Det (Q.mul c (blockListMax (Q.max (Q.max m s) e) [(Q.zero, e)])))) := by
        simp [s4Exec, s4Step, kernExp]
      have hbm : Q.eq (blockListMax (Q.max (Q.max m s) e) [(Q.zero, e)]) m := by
        apply Q.le_antisymm_eq
        · apply blockListMax_le (Q.max_le (Q.max_le (Q.le_refl m) (Q.le_trans hse he_le_m)) he_le_m)
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
          exact ⟨Q.le_of_lt hm_pos, he_le_m⟩
        · exact Q.le_trans (Q.le_trans (Q.le_max_left m s) (Q.le_max_left _ e)) (blockListMax_ge_acc _ _)
      rcases s4Exec_cong hleq_ch hs1 with ⟨lf_e, hex_e, hleq_e⟩
      exact ⟨lf_e, hex_e, lineEq_trans hleq_e ⟨stackEq_refl _, KernelEq.det (Q.mul_eq_mul (Q.eq_refl c) hbm)⟩⟩
    · simp only [hh0, ite_false] at hleq_ch
      have hs1 : s4Exec c τ e θ 1 (Line.mk [(Q.div m c, Q.div m c), (e, e)] (Kernel.Det m)) [S4Rule.Elim 1] =
          some (Line.mk [(e, e)] (Kernel.Det (Q.mul c (blockListMax (Q.max m e) [(Q.div m c, Q.div m c)])))) := by
        simp [s4Exec, s4Step, kernExp]
      have hbm : Q.eq (blockListMax (Q.max m e) [(Q.div m c, Q.div m c)]) m := by
        apply Q.le_antisymm_eq
        · apply blockListMax_le (Q.max_le (Q.le_refl m) he_le_m)
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
          exact ⟨hmc_le, hmc_le⟩
        · exact Q.le_trans (Q.le_max_left m e) (blockListMax_ge_acc _ _)
      rcases s4Exec_cong hleq_ch hs1 with ⟨lf_e, hex_e, hleq_e⟩
      exact ⟨lf_e, hex_e, lineEq_trans hleq_e ⟨stackEq_refl _, KernelEq.det (Q.mul_eq_mul (Q.eq_refl c) hbm)⟩⟩
  have hm_top_re : Q.le m Q.one → ∃ lf_r, s4Exec c τ e θ 1 lf_ch [S4Rule.ReEntry 1] = some lf_r ∧
      LineEq lf_r (Line.mk [(Q.zero, e), (e, e)] (Kernel.Reach (Q.add (Q.mul (Q.add c τ) m) (Q.mul θ e)) (Q.mul m e))) := by
    intro hm_le1
    have hme_le_e : Q.le (Q.mul m e) e :=
      Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_right he0 hm_le1) (Q.one_mul_eq e)
    by_cases hh0 : h = 0
    · simp only [hh0, ite_true] at hleq_ch
      let mv := blockListMax (Q.max (Q.max m s) e) [(Q.zero, e)]
      have hs1 : s4Exec c τ e θ 1 (Line.mk [(Q.zero, e), (e, e)] (Kernel.Reach m s)) [S4Rule.ReEntry 1] =
          some (Line.mk [(Q.zero, Q.max e (Q.mul mv e)), (Q.max e (Q.mul mv e), Q.max e (Q.mul mv e))]
            (Kernel.Reach (Q.add (Q.mul (Q.add c τ) mv) (Q.mul θ e)) (Q.mul mv e))) := by
        simp [s4Exec, s4Step, kernExp, mv]
      have hbm : Q.eq mv m := by
        apply Q.le_antisymm_eq
        · apply blockListMax_le (Q.max_le (Q.max_le (Q.le_refl m) (Q.le_trans hse he_le_m)) he_le_m)
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
          exact ⟨Q.le_of_lt hm_pos, he_le_m⟩
        · exact Q.le_trans (Q.le_trans (Q.le_max_left m s) (Q.le_max_left _ e)) (blockListMax_ge_acc _ _)
      have hmaxe : Q.eq (Q.max e (Q.mul mv e)) e :=
        Q.eq_trans (Q.max_eq_max (Q.eq_refl e) (Q.mul_eq_mul hbm (Q.eq_refl e))) (Q.max_eq_left hme_le_e)
      rcases s4Exec_cong hleq_ch hs1 with ⟨lf_r, hex_r, hleq_r⟩
      exact ⟨lf_r, hex_r, lineEq_trans hleq_r
        ⟨StackEq.cons (Q.eq_refl Q.zero) hmaxe (StackEq.cons hmaxe hmaxe StackEq.nil),
         KernelEq.reach (Q.add_eq_add (Q.mul_eq_mul (Q.eq_refl _) hbm) (Q.eq_refl _)) (Q.mul_eq_mul hbm (Q.eq_refl e))⟩⟩
    · simp only [hh0, ite_false] at hleq_ch
      let mv := blockListMax (Q.max m e) [(Q.div m c, Q.div m c)]
      have hs1 : s4Exec c τ e θ 1 (Line.mk [(Q.div m c, Q.div m c), (e, e)] (Kernel.Det m)) [S4Rule.ReEntry 1] =
          some (Line.mk [(Q.zero, Q.max e (Q.mul mv e)), (Q.max e (Q.mul mv e), Q.max e (Q.mul mv e))]
            (Kernel.Reach (Q.add (Q.mul (Q.add c τ) mv) (Q.mul θ e)) (Q.mul mv e))) := by
        simp [s4Exec, s4Step, kernExp, mv]
      have hbm : Q.eq mv m := by
        apply Q.le_antisymm_eq
        · apply blockListMax_le (Q.max_le (Q.le_refl m) he_le_m)
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
          exact ⟨hmc_le, hmc_le⟩
        · exact Q.le_trans (Q.le_max_left m e) (blockListMax_ge_acc _ _)
      have hmaxe : Q.eq (Q.max e (Q.mul mv e)) e :=
        Q.eq_trans (Q.max_eq_max (Q.eq_refl e) (Q.mul_eq_mul hbm (Q.eq_refl e))) (Q.max_eq_left hme_le_e)
      rcases s4Exec_cong hleq_ch hs1 with ⟨lf_r, hex_r, hleq_r⟩
      exact ⟨lf_r, hex_r, lineEq_trans hleq_r
        ⟨StackEq.cons (Q.eq_refl Q.zero) hmaxe (StackEq.cons hmaxe hmaxe StackEq.nil),
         KernelEq.reach (Q.add_eq_add (Q.mul_eq_mul (Q.eq_refl _) hbm) (Q.eq_refl _)) (Q.mul_eq_mul hbm (Q.eq_refl e))⟩⟩
  constructor
  · intro hcm_lt1
    rcases hm_top_elim with ⟨lf_e, hex_e, hleq_e⟩
    refine ⟨buildPosEChain c s h m ++ [S4Rule.Elim 1], lf_e, s4Exec_append hex_ch hex_e,
            isAccepted_of_lineEq hleq_e ⟨Nat.le_refl 1, ?_⟩⟩
    have hmeas : Q.le (lineMeasure (Line.mk [(e, e)] (Kernel.Det (Q.mul c m)))) (Q.max (Q.mul c m) e) :=
      blockListMax_le (Q.le_max_left _ _) (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
        exact ⟨Q.le_max_right _ _, Q.le_max_right _ _⟩)
    exact Q.lt_of_le_of_lt hmeas (Q.max_lt hcm_lt1 he_lt1)
  · intro hm_le1
    rcases hm_top_re hm_le1 with ⟨lf_r, hex_r, hleq_r⟩
    exact ⟨buildPosEChain c s h m ++ [S4Rule.ReEntry 1], lf_r, s4Exec_append hex_ch hex_r, hleq_r⟩

/-- Sufficiency direction of Paper 11 Theorem 3.10 (using the smallest minimizer `bestH` per round). -/
theorem s4plus_posE_sufficient {c τ e θ : Q}
    (hc1 : Q.lt Q.one c) (hτ : Q.le Q.zero τ) (he0 : Q.le Q.zero e) (hθ : Q.le Q.zero θ)
    (hce : Q.lt (Q.mul c e) Q.one)
    (hexH : ∃ H : Nat, Q.lt (Q.min (Q.mul c (Q.add (Q.add c τ) (Q.mul (Q.ofNat H) e)))
                                   (Q.add (Q.add c τ) (Q.mul (Q.add (Q.mul θ c) (Q.ofNat H)) e))) (Dh c H)) :
    ∃ rules : List S4Rule, s4Accepted c τ e θ 1 rules := by
  have hc0 : Q.lt Q.zero c := Q.lt_trans Q.zero_lt_one hc1
  have hct0 : Q.lt Q.zero (Q.add c τ) := Q.add_pos_of_pos_of_nonneg hc0 hτ
  have he_lt1 : Q.lt e Q.one :=
    Q.lt_of_le_of_lt (Q.le_of_eq_left (Q.eq_symm (Q.one_mul_eq e))
      (Q.mul_le_mul_of_nonneg_right he0 (Q.le_of_lt hc1))) hce
  have he_le_ce : Q.le e (Q.mul c e) :=
    Q.le_of_eq_left (Q.eq_symm (Q.one_mul_eq e)) (Q.mul_le_mul_of_nonneg_right he0 (Q.le_of_lt hc1))
  have he_le_ct : Q.le e (Q.add c τ) :=
    Q.le_trans (Q.le_of_lt he_lt1) (Q.le_trans (Q.le_of_lt hc1)
      (Q.le_of_eq_left (Q.eq_symm (Q.add_zero_eq c)) (Q.add_le_add (Q.le_refl c) hτ)))
  rcases hexH with ⟨H, hH⟩
  have hDH := Dh_pos hc0 H
  rcases Q.min_lt_iff.mp hH with hCaseA | hCaseB
  · -- Case A: 0 re-entries (`S4`) suffice!
    have hstep := posE_oneRound_step (c := c) (τ := τ) (e := e) (θ := θ) (t := Q.add c τ) (s := e) (H := H)
      hc1 he0 hce hct0 he0 (Q.le_refl e) he_le_ce he_le_ct
    have hm_le : Q.le (phiPos c (Q.add c τ) e (bestH c (Q.add c τ) e H)) (phiPos c (Q.add c τ) e H) :=
      (bestH_spec c (Q.add c τ) e H).2.1 H (Nat.le_refl H)
    have hcm_lt1 : Q.lt (Q.mul c (phiPos c (Q.add c τ) e (bestH c (Q.add c τ) e H))) Q.one := by
      have h1 : Q.lt (Q.mul c (phiPos c (Q.add c τ) e H)) Q.one := by
        unfold phiPos
        refine Q.lt_of_eq_left (Q.mul_div_assoc_eq hDH) ((Q.div_lt_iff hDH).mpr ?_)
        exact Q.lt_of_eq_right hCaseA (Q.eq_symm (Q.one_mul_eq _))
      exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) hm_le) h1
    rcases hstep.1 hcm_lt1 with ⟨rs, fl, hex, hacc⟩
    exact ⟨rs, fl, hex, hacc⟩
  · -- Case B: multi-round `ReEntry 1` shrinks `m_r` by a uniform constant `δ > 0` per round!
    let step0 := posE_oneRound_step (c := c) (τ := τ) (e := e) (θ := θ) (t := Q.add c τ) (s := e) (H := H)
      hc1 he0 hce hct0 he0 (Q.le_refl e) he_le_ce he_le_ct
    let m0 := phiPos c (Q.add c τ) e (bestH c (Q.add c τ) e H)
    have hm0_lt1 : Q.lt m0 Q.one := by
      have hm0_leH := (bestH_spec c (Q.add c τ) e H).2.1 H (Nat.le_refl H)
      have hnum_le : Q.le (Q.add (Q.add c τ) (Q.mul (Q.ofNat H) e))
                          (Q.add (Q.add c τ) (Q.mul (Q.add (Q.mul θ c) (Q.ofNat H)) e)) :=
        Q.add_le_add (Q.le_refl _) (Q.mul_le_mul_of_nonneg_right he0
          (Q.le_of_eq_left (Q.eq_symm (Q.zero_add_eq _))
            (Q.add_le_add (Q.mul_nonneg hθ (Q.le_of_lt hc0)) (Q.le_refl _))))
      have hH_lt1 : Q.lt (phiPos c (Q.add c τ) e H) Q.one :=
        (Q.div_lt_iff hDH).mpr (Q.lt_of_le_of_lt hnum_le (Q.lt_of_eq_right hCaseB (Q.eq_symm (Q.one_mul_eq _))))
      exact Q.lt_of_le_of_lt hm0_leH hH_lt1
    cases Q.lt_or_ge (Q.mul c m0) Q.one with
    | inl hcm0 => rcases step0.1 hcm0 with ⟨rs, fl, hex, hacc⟩; exact ⟨rs, fl, hex, hacc⟩
    | inr hcm0_ge1 =>
      rcases step0.2 (Q.le_of_lt hm0_lt1) with ⟨rs0, fl0, hex0, hleq0⟩
      -- Affine contraction rate `δ = (D_H(c) - (c + τ + (θ*c + H)*e)) / (c * D_H(c)) > 0`
      let δ := Q.div (Q.sub (Dh c H) (Q.add (Q.add c τ) (Q.mul (Q.add (Q.mul θ c) (Q.ofNat H)) e))) (Q.mul c (Dh c H))
      have hδ_pos : Q.lt Q.zero δ := Q.div_pos (Q.sub_pos_of_lt hCaseB) (Q.mul_pos hc0 hDH)
      have hdrop_round : ∀ m : Q, Q.le Q.one (Q.mul c m) →
          let t := Q.add (Q.mul (Q.add c τ) m) (Q.mul θ e)
          let s := Q.mul m e
          Q.le (phiPos c t s H) (Q.sub m δ) := by
        intro m hcm_ge1
        let t := Q.add (Q.mul (Q.add c τ) m) (Q.mul θ e)
        let s := Q.mul m e
        have hm_pos : Q.lt Q.zero m := by
          cases Q.lt_or_ge Q.zero m with
          | inl h => exact h
          | inr hle =>
            have h0 : Q.le (Q.mul c m) Q.zero :=
              Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) hle) (Q.mul_zero_eq c)
            exact False.elim (Q.not_lt_of_le (Q.le_trans hcm_ge1 h0) Q.zero_lt_one)
        -- Key: `m * D_H - (t + H*s) ≥ (D_H - (c + τ + (θ*c + H)*e)) / c = δ * D_H`!
        have hdiff_ge : Q.le (Q.mul δ (Dh c H)) (Q.sub (Q.mul m (Dh c H)) (Q.add t (Q.mul (Q.ofNat H) s))) := by
          have hL : Q.eq (Q.mul δ (Dh c H))
                         (Q.div (Q.sub (Dh c H) (Q.add (Q.add c τ) (Q.mul (Q.add (Q.mul θ c) (Q.ofNat H)) e))) c) := by
            apply Q.le_antisymm_eq
            · rw [Q.le_div_iff hc0]
              have ha : Q.eq (Q.mul (Q.mul δ (Dh c H)) c) (Q.mul δ (Q.mul c (Dh c H))) := by
                have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
                unfold Q.eq Q.mul; simp only [hcm]; grind
              exact Q.le_of_eq (Q.eq_trans ha (Q.div_mul_cancel (Q.mul_pos hc0 hDH)))
            · rw [Q.div_le_iff hc0]
              have ha : Q.eq (Q.mul (Q.mul δ (Dh c H)) c) (Q.mul δ (Q.mul c (Dh c H))) := by
                have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
                unfold Q.eq Q.mul; simp only [hcm]; grind
              exact Q.le_of_eq (Q.eq_symm (Q.eq_trans ha (Q.div_mul_cancel (Q.mul_pos hc0 hDH))))
          refine Q.le_of_eq_left hL ((Q.div_le_iff hc0).mpr ?_)
          have hcoef : Q.le Q.zero (Q.sub (Dh c H) (Q.add (Q.add c τ) (Q.mul (Q.ofNat H) e))) := by
            have hle : Q.le (Q.add (Q.add c τ) (Q.mul (Q.ofNat H) e))
                            (Q.add (Q.add c τ) (Q.mul (Q.add (Q.mul θ c) (Q.ofNat H)) e)) :=
              Q.add_le_add (Q.le_refl _) (Q.mul_le_mul_of_nonneg_right he0
                (Q.le_of_eq_left (Q.eq_symm (Q.zero_add_eq _))
                  (Q.add_le_add (Q.mul_nonneg hθ (Q.le_of_lt hc0)) (Q.le_refl _))))
            exact Q.sub_nonneg_of_le (Q.le_of_lt (Q.lt_of_le_of_lt hle hCaseB))
          have h1 : Q.le (Q.sub (Dh c H) (Q.add (Q.add c τ) (Q.mul (Q.ofNat H) e)))
                         (Q.mul (Q.mul c m) (Q.sub (Dh c H) (Q.add (Q.add c τ) (Q.mul (Q.ofNat H) e)))) :=
            Q.le_of_eq_left (Q.eq_symm (Q.one_mul_eq _)) (Q.mul_le_mul_of_nonneg_right hcoef hcm_ge1)
          have h2 : Q.le (Q.sub (Q.sub (Dh c H) (Q.add (Q.add c τ) (Q.mul (Q.ofNat H) e))) (Q.mul (Q.mul θ c) e))
                         (Q.sub (Q.mul (Q.mul c m) (Q.sub (Dh c H) (Q.add (Q.add c τ) (Q.mul (Q.ofNat H) e)))) (Q.mul (Q.mul θ c) e)) :=
            Q.sub_le_sub h1 (Q.le_refl _)
          have hEqL : Q.eq (Q.sub (Dh c H) (Q.add (Q.add c τ) (Q.mul (Q.add (Q.mul θ c) (Q.ofNat H)) e)))
                           (Q.sub (Q.sub (Dh c H) (Q.add (Q.add c τ) (Q.mul (Q.ofNat H) e))) (Q.mul (Q.mul θ c) e)) := by
            have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
            unfold Q.eq Q.sub Q.add Q.mul; simp only [hcm]; grind
          have hEqR : Q.eq (Q.sub (Q.mul (Q.mul c m) (Q.sub (Dh c H) (Q.add (Q.add c τ) (Q.mul (Q.ofNat H) e)))) (Q.mul (Q.mul θ c) e))
                           (Q.mul (Q.sub (Q.mul m (Dh c H)) (Q.add t (Q.mul (Q.ofNat H) s))) c) := by
            dsimp only [t, s]
            have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
            unfold Q.eq Q.sub Q.add Q.mul; simp only [hcm]; grind
          exact Q.le_of_eq_left hEqL (Q.le_of_eq_right h2 hEqR)
        unfold phiPos; rw [Q.div_le_iff hDH]
        have hpos := Q.sub_nonneg_of_le hdiff_ge
        have hre : Q.eq (Q.sub (Q.sub (Q.mul m (Dh c H)) (Q.add t (Q.mul (Q.ofNat H) s))) (Q.mul δ (Dh c H)))
                        (Q.sub (Q.mul (Q.sub m δ) (Dh c H)) (Q.add t (Q.mul (Q.ofNat H) s))) := by
          have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
          unfold Q.eq Q.sub Q.mul; simp only [hcm]; grind
        exact Q.le_of_sub_nonneg (Q.le_of_eq_right hpos hre)
      -- Round induction on `R` starting from `m < 1` with `m < R * δ` (so `c * m < 1` triggers within `R` rounds!)
      have hloop : ∀ (R : Nat) (m : Q), Q.le Q.one (Q.mul c m) → Q.le m Q.one → Q.lt m (Q.mul (Q.ofNat R) δ) →
          ∃ rs fl, s4Exec c τ e θ 1
            (Line.mk [(Q.zero, e), (e, e)] (Kernel.Reach (Q.add (Q.mul (Q.add c τ) m) (Q.mul θ e)) (Q.mul m e))) rs = some fl ∧
            isAccepted 1 fl := by
        intro R
        induction R with
        | zero =>
          intro m hcm_ge1 _ hm_lt0
          have hm_pos : Q.lt Q.zero m := by
            cases Q.lt_or_ge Q.zero m with
            | inl h => exact h
            | inr hle =>
              have h0 : Q.le (Q.mul c m) Q.zero :=
                Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) hle) (Q.mul_zero_eq c)
              exact False.elim (Q.not_lt_of_le (Q.le_trans hcm_ge1 h0) Q.zero_lt_one)
          have hbad : Q.lt m Q.zero := Q.lt_of_eq_right hm_lt0 (Q.zero_mul_eq δ)
          exact False.elim (Q.not_lt_of_le (Q.le_of_lt hm_pos) hbad)
        | succ R ih =>
          intro m hcm_ge1 hm_le1 hm_ltR
          let t := Q.add (Q.mul (Q.add c τ) m) (Q.mul θ e)
          let s := Q.mul m e
          have hm_pos : Q.lt Q.zero m := by
            cases Q.lt_or_ge Q.zero m with
            | inl h => exact h
            | inr hle =>
              have h0 : Q.le (Q.mul c m) Q.zero :=
                Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) hle) (Q.mul_zero_eq c)
              exact False.elim (Q.not_lt_of_le (Q.le_trans hcm_ge1 h0) Q.zero_lt_one)
          have ht_ge1 : Q.le Q.one t := by
            have h1 : Q.le Q.one (Q.mul (Q.add c τ) m) :=
              Q.le_trans hcm_ge1 (Q.mul_le_mul_of_nonneg_right (Q.le_of_lt hm_pos)
                (Q.le_of_eq_left (Q.eq_symm (Q.add_zero_eq c)) (Q.add_le_add (Q.le_refl c) hτ)))
            exact Q.le_trans h1 (Q.le_of_eq_left (Q.eq_symm (Q.add_zero_eq _))
              (Q.add_le_add (Q.le_refl _) (Q.mul_nonneg hθ he0)))
          have he_cs : Q.le e (Q.mul c s) :=
            Q.le_of_eq_left (Q.eq_symm (Q.one_mul_eq e))
              (Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_right he0 hcm_ge1) (Q.mul_assoc_eq c m e))
          have hstep := posE_oneRound_step (c := c) (τ := τ) (e := e) (θ := θ) (t := t) (s := s) (H := H)
            hc1 he0 hce (Q.lt_of_lt_of_le Q.zero_lt_one ht_ge1) (Q.mul_nonneg (Q.le_of_lt hm_pos) he0)
            (Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_right he0 hm_le1) (Q.one_mul_eq e))
            he_cs (Q.le_trans (Q.le_of_lt he_lt1) ht_ge1)
          let m' := phiPos c t s (bestH c t s H)
          have hm'_le : Q.le m' (Q.sub m δ) :=
            Q.le_trans ((bestH_spec c t s H).2.1 H (Nat.le_refl H)) (hdrop_round m hcm_ge1)
          have hm'_le1 : Q.le m' Q.one :=
            Q.le_trans hm'_le (Q.le_trans (Q.le_of_sub_nonneg (Q.le_of_eq_right (Q.le_of_lt hδ_pos)
              (by have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
                  unfold Q.eq Q.sub; simp only [hcm]; grind))) hm_le1)
          cases Q.lt_or_ge (Q.mul c m') Q.one with
          | inl hcm'_lt1 => exact hstep.1 hcm'_lt1
          | inr hcm'_ge1 =>
            rcases hstep.2 hm'_le1 with ⟨rs1, fl1, hex1, hleq1⟩
            have hm'_ltR : Q.lt m' (Q.mul (Q.ofNat R) δ) := by
              have h1 : Q.lt (Q.sub m δ) (Q.mul (Q.ofNat R) δ) := by
                have hpos := Q.sub_pos_of_lt hm_ltR
                have heq : Q.eq (Q.sub (Q.mul (Q.ofNat (R + 1)) δ) m) (Q.sub (Q.mul (Q.ofNat R) δ) (Q.sub m δ)) := by
                  have hR1 : ((R + 1 : Nat) : Int) = (R : Int) + 1 := by omega
                  have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
                  unfold Q.eq Q.sub Q.mul Q.ofNat; simp only [hcm]; rw [hR1]; grind
                exact Q.lt_of_sub_pos (Q.lt_of_eq_right hpos heq)
              exact Q.lt_of_le_of_lt hm'_le h1
            rcases ih m' hcm'_ge1 hm'_le1 hm'_ltR with ⟨rs2, fl2, hex2, hacc2⟩
            rcases s4Exec_cong hleq1 hex2 with ⟨fl2', hex2', hleq2'⟩
            exact ⟨rs1 ++ rs2, fl2', s4Exec_append hex1 hex2', isAccepted_of_lineEq hleq2' hacc2⟩
      rcases Q.exists_nat_mul_gt (B := m0) hδ_pos with ⟨R, hR⟩
      rcases hloop R m0 hcm0_ge1 (Q.le_of_lt hm0_lt1) hR with ⟨rs1, fl1, hex1, hacc1⟩
      rcases s4Exec_cong hleq0 hex1 with ⟨fl1', hex1', hleq1'⟩
      exact ⟨rs0 ++ rs1, fl1', s4Exec_append hex0 hex1', isAccepted_of_lineEq hleq1' hacc1⟩

/-- Certified positive-`e` `S4⁺` (`tax = 1`) witness trace at `e = 1/10, c = 7/5 = 1.40, τ = 0`
    (3 re-entries, strictly beating Paper 11's `S4` ceiling `1.3432`). -/
def tr_posE_7_5 : List (List S4Rule × Line) := [
  ([mkS 51 100, mkS 17 50, mkS 21 100, mkS 3 25], Line.mk [(Q.zero, q 1 10), (q 11 50, q 11 50), (q 31 100, q 31 100), (q 11 25, q 11 25), (q 61 100, q 61 100), (q 1 10, q 1 10)] (Kernel.Reach (q 11 50) (q 1 10))),
  ([S4Rule.Elim 1], Line.mk [(q 11 50, q 11 50), (q 31 100, q 31 100), (q 11 25, q 11 25), (q 61 100, q 61 100), (q 1 10, q 1 10)] (Kernel.Det (q 77 250))),
  ([S4Rule.Elim 1], Line.mk [(q 31 100, q 31 100), (q 11 25, q 11 25), (q 61 100, q 61 100), (q 1 10, q 1 10)] (Kernel.Det (q 217 500))),
  ([S4Rule.Elim 1], Line.mk [(q 11 25, q 11 25), (q 61 100, q 61 100), (q 1 10, q 1 10)] (Kernel.Det (q 77 125))),
  ([S4Rule.Elim 1], Line.mk [(q 61 100, q 61 100), (q 1 10, q 1 10)] (Kernel.Det (q 539 625))),
  ([S4Rule.ReEntry 1], Line.mk [(Q.zero, q 1 10), (q 1 10, q 1 10)] (Kernel.Reach (q 8171 6250) (q 539 6250))),
  ([mkS 47 100, mkS 31 100, mkS 1 5, mkS 3 25], Line.mk [(Q.zero, q 1 10), (q 1289 6250, q 1289 6250), (q 1789 6250, q 1789 6250), (q 4953 12500, q 4953 12500), (q 6953 12500, q 6953 12500), (q 1 10, q 1 10)] (Kernel.Reach (q 648 3125) (q 539 6250))),
  ([S4Rule.Elim 1], Line.mk [(q 1289 6250, q 1289 6250), (q 1789 6250, q 1789 6250), (q 4953 12500, q 4953 12500), (q 6953 12500, q 6953 12500), (q 1 10, q 1 10)] (Kernel.Det (q 4536 15625))),
  ([S4Rule.Elim 1], Line.mk [(q 1789 6250, q 1789 6250), (q 4953 12500, q 4953 12500), (q 6953 12500, q 6953 12500), (q 1 10, q 1 10)] (Kernel.Det (q 31752 78125))),
  ([S4Rule.Elim 1], Line.mk [(q 4953 12500, q 4953 12500), (q 6953 12500, q 6953 12500), (q 1 10, q 1 10)] (Kernel.Det (q 222264 390625))),
  ([S4Rule.Elim 1], Line.mk [(q 6953 12500, q 6953 12500), (q 1 10, q 1 10)] (Kernel.Det (q 1555848 1953125))),
  ([S4Rule.ReEntry 1], Line.mk [(Q.zero, q 1 10), (q 1 10, q 1 10)] (Kernel.Reach (q 23734997 19531250) (q 777924 9765625))),
  ([mkS 11 25, mkS 29 100, mkS 19 100, mkS 11 100], Line.mk [(Q.zero, q 1 10), (q 7408571 39062500, q 7408571 39062500), (q 10533571 39062500, q 10533571 39062500), (q 14439821 39062500, q 14439821 39062500), (q 5074799 9765625, q 5074799 9765625), (q 1 10, q 1 10)] (Kernel.Reach (q 7235619 39062500) (q 777924 9765625))),
  ([S4Rule.Elim 1], Line.mk [(q 7408571 39062500, q 7408571 39062500), (q 10533571 39062500, q 10533571 39062500), (q 14439821 39062500, q 14439821 39062500), (q 5074799 9765625, q 5074799 9765625), (q 1 10, q 1 10)] (Kernel.Det (q 51859997 195312500))),
  ([S4Rule.Elim 1], Line.mk [(q 10533571 39062500, q 10533571 39062500), (q 14439821 39062500, q 14439821 39062500), (q 5074799 9765625, q 5074799 9765625), (q 1 10, q 1 10)] (Kernel.Det (q 73734997 195312500))),
  ([S4Rule.Elim 1], Line.mk [(q 14439821 39062500, q 14439821 39062500), (q 5074799 9765625, q 5074799 9765625), (q 1 10, q 1 10)] (Kernel.Det (q 516144979 976562500))),
  ([S4Rule.Elim 1], Line.mk [(q 5074799 9765625, q 5074799 9765625), (q 1 10, q 1 10)] (Kernel.Det (q 3613014853 4882812500))),
  ([S4Rule.ReEntry 1], Line.mk [(Q.zero, q 1 10), (q 1 10, q 1 10)] (Kernel.Reach (q 27732510221 24414062500) (q 3613014853 48828125000))),
  ([mkS 41 100, mkS 27 100, mkS 17 100, mkS 1 10], Line.mk [(Q.zero, q 1 10), (q 8495827353 48828125000, q 8495827353 48828125000), (q 11913796103 48828125000, q 11913796103 48828125000), (q 16796608603 48828125000, q 16796608603 48828125000), (q 23632546103 48828125000, q 23632546103 48828125000), (q 1 10, q 1 10)] (Kernel.Reach (q 2269575423 12207031250) (q 3613014853 48828125000))),
  ([S4Rule.Elim 1], Line.mk [(q 8495827353 48828125000, q 8495827353 48828125000), (q 11913796103 48828125000, q 11913796103 48828125000), (q 16796608603 48828125000, q 16796608603 48828125000), (q 23632546103 48828125000, q 23632546103 48828125000), (q 1 10, q 1 10)] (Kernel.Det (q 15887027961 61035156250))),
  ([S4Rule.Elim 1], Line.mk [(q 11913796103 48828125000, q 11913796103 48828125000), (q 16796608603 48828125000, q 16796608603 48828125000), (q 23632546103 48828125000, q 23632546103 48828125000), (q 1 10, q 1 10)] (Kernel.Det (q 111209195727 305175781250))),
  ([S4Rule.Elim 1], Line.mk [(q 16796608603 48828125000, q 16796608603 48828125000), (q 23632546103 48828125000, q 23632546103 48828125000), (q 1 10, q 1 10)] (Kernel.Det (q 778464370089 1525878906250))),
  ([S4Rule.Elim 1], Line.mk [(q 23632546103 48828125000, q 23632546103 48828125000), (q 1 10, q 1 10)] (Kernel.Det (q 5449250590623 7629394531250))),
  ([S4Rule.Elim 1], Line.mk [(q 1 10, q 1 10)] (Kernel.Det (q 38144754134361 38146972656250)))
]

/-- Certified `tax = 1` crossover witness at `e = 1/2, c = 9/8 = 1.125, τ = 0`:
    0-re-entry `S4` succeeds in 5 rules (`meas = 99873/102400 < 1`) while `≥ 1`-re-entry `X(1)`
    cannot contract for ANY `h : Nat`! -/
def tr_cross_9_8 : List (List S4Rule × Line) := [
  ([mkS 13 50, mkS 9 50], Line.mk [(Q.zero, q 1 2), (q 17 25, q 17 25), (q 19 25, q 19 25), (q 1 2, q 1 2)] (Kernel.Reach (q 137 200) (q 1 2))),
  ([S4Rule.Elim 1], Line.mk [(q 17 25, q 17 25), (q 19 25, q 19 25), (q 1 2, q 1 2)] (Kernel.Det (q 1233 1600))),
  ([S4Rule.Elim 1], Line.mk [(q 19 25, q 19 25), (q 1 2, q 1 2)] (Kernel.Det (q 11097 12800))),
  ([S4Rule.Elim 1], Line.mk [(q 1 2, q 1 2)] (Kernel.Det (q 99873 102400)))
]

theorem s4_fails_7_5_e1_10 :
    ∀ h : Nat, Q.le (Dh (q 7 5) h) (Q.mul (q 7 5) (Q.add (q 7 5) (Q.mul (Q.ofNat h) (q 1 10)))) := by
  intro h
  match h with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | h' + 4 =>
    have hlt := Dh_lt_inv_cm1 (c := q 7 5) (by decide) (by decide) (h' + 4)
    have hge : Q.le (Q.div Q.one (Q.sub (q 7 5) Q.one))
                    (Q.mul (q 7 5) (Q.add (q 7 5) (Q.mul (Q.ofNat (h' + 4)) (q 1 10)))) := by
      have h4 : Q.le (Q.div Q.one (Q.sub (q 7 5) Q.one))
                     (Q.mul (q 7 5) (Q.add (q 7 5) (Q.mul (Q.ofNat 4) (q 1 10)))) := by decide
      refine Q.le_trans h4 (Q.mul_le_mul_of_nonneg_left (by decide)
        (Q.add_le_add (Q.le_refl _) (Q.mul_le_mul_of_nonneg_right (by decide) ?_)))
      unfold Q.le Q.ofNat; dsimp; omega
    exact Q.le_trans (Q.le_of_lt hlt) hge

theorem reentry_fails_9_8_e1_2 :
    ∀ h : Nat, Q.le (Dh (q 9 8) h) (Q.add (q 9 8) (Q.mul (Q.add (q 9 8) (Q.ofNat h)) (q 1 2))) := by
  intro h
  match h with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide
  | 5 => decide | 6 => decide | 7 => decide | 8 => decide | 9 => decide
  | 10 => decide | 11 => decide | 12 => decide
  | h' + 13 =>
    have hlt := Dh_lt_inv_cm1 (c := q 9 8) (by decide) (by decide) (h' + 13)
    have hge : Q.le (Q.div Q.one (Q.sub (q 9 8) Q.one))
                    (Q.add (q 9 8) (Q.mul (Q.add (q 9 8) (Q.ofNat (h' + 13))) (q 1 2))) := by
      have h13 : Q.le (Q.div Q.one (Q.sub (q 9 8) Q.one))
                      (Q.add (q 9 8) (Q.mul (Q.add (q 9 8) (Q.ofNat 13)) (q 1 2))) := by decide
      refine Q.le_trans h13 (Q.add_le_add (Q.le_refl _)
        (Q.mul_le_mul_of_nonneg_right (by decide) (Q.add_le_add (Q.le_refl _) ?_)))
      unfold Q.le Q.ofNat; dsimp; omega
    exact Q.le_trans (Q.le_of_lt hlt) hge

/-- **Flagship Theorem 5 (`thm_s4plus_positive_e_sat_exact` -- Paper 11 Theorem 3.10):**
    Exact necessary and sufficient characterization of `S4⁺` for `SAT` (`k = 1`) over ALL exact
    rationals `c > 1, τ ≥ 0, e ≥ 0, θ ≥ 0`:
      (1) `Dh c h = c^{-h} + ∑_{i=1}^h c^{-i}` for all `h : Nat`;
      (2) `(∃ rules, s4Accepted c τ e θ 1 rules) ↔ c * e < 1 ∧ ∃ h, min(c*(c + τ + h*e), c + τ + (θ*c + h)*e) < D_h(c)`;
      (3) Certified positive-`e` `S4⁺` (`tax = 1`) witness at `e = 1/10, c = 7/5 = 1.40`
          strictly beating `S4` (with universal proof that 0-re-entry `S4` fails for ALL `h`);
      (4) Certified `tax = 1` crossover at `e = 1/2, c = 9/8 = 1.125`: 0-re-entry `S4` accepts
          in 5 rules while `≥ 1`-re-entry `X(1)` cannot contract for ANY `h`! -/
theorem thm_s4plus_positive_e_sat_exact :
    (∀ (c : Q) (h : Nat), Q.lt Q.zero c → Q.eq (Dh c h) (DhSum c h)) ∧
    (∀ (c τ e θ : Q), Q.lt Q.one c → Q.le Q.zero τ → Q.le Q.zero e → Q.le Q.zero θ →
      ((∃ rules : List S4Rule, s4Accepted c τ e θ 1 rules) ↔
       (Q.lt (Q.mul c e) Q.one ∧
        ∃ h : Nat, Q.lt (Q.min (Q.mul c (Q.add (Q.add c τ) (Q.mul (Q.ofNat h) e)))
                               (Q.add (Q.add c τ) (Q.mul (Q.add (Q.mul θ c) (Q.ofNat h)) e))) (Dh c h)))) ∧
    (s4Accepted (q 7 5) Q.zero (q 1 10) Q.one 1 (traceRules tr_posE_7_5) ∧
     ∀ h : Nat, Q.le (Dh (q 7 5) h) (Q.mul (q 7 5) (Q.add (q 7 5) (Q.mul (Q.ofNat h) (q 1 10))))) ∧
    (s4Accepted (q 9 8) Q.zero (q 1 2) Q.one 1 (traceRules tr_cross_9_8) ∧
     ∀ h : Nat, Q.le (Dh (q 9 8) h) (Q.add (q 9 8) (Q.mul (Q.add (q 9 8) (Q.ofNat h)) (q 1 2)))) :=
  ⟨fun _ h hc => Dh_eq_DhSum hc h,
   fun _ _ _ _ hc1 hτ he hθ =>
     ⟨fun ⟨_, hacc⟩ => s4plus_posE_necessary hc1 hτ he hθ hacc,
      fun ⟨hce, hexH⟩ => s4plus_posE_sufficient hc1 hτ he hθ hce hexH⟩,
   ⟨s4Accepted_of_chunkTrace (by decide) (by decide), s4_fails_7_5_e1_10⟩,
   ⟨s4Accepted_of_chunkTrace (by decide) (by decide), reentry_fails_9_8_e1_2⟩⟩

-- ============================================================================
-- Section 7: Flagship Theorem 6 -- Paper 11 Theorem 4.6 Golden-Ratio Transfer
-- ============================================================================

/-- Repeated crossing-depth re-entry recurrence under Random-Access Read-Only Input (`tax = 0`):
    `m_0 = max(z, c + e - z)`, `m_{r+1} = max(z, (c + e) * m_r - z)`. -/
def ramReentryIter (c e z : Q) : Nat → Q
  | 0 => Q.max z (Q.sub (Q.add c e) z)
  | r + 1 => Q.max z (Q.sub (Q.mul (Q.add c e) (ramReentryIter c e z r)) z)

/-- Cumulative witness-input exponent `β_r = max_{i ≤ r} w_i` for a literal 1D schedule `w`. -/
def seqWitnessBeta (w : Nat → Q) : Nat → Q
  | 0 => w 0
  | r + 1 => Q.max (seqWitnessBeta w r) (w (r + 1))

/-- Repeated crossing-depth re-entry recurrence under Literal 1D Sequential Input (`tax = 1`):
    `m_0 = max(w_0, c + e - w_0)`, `m_{r+1} = max(β_{r+1}, (c + e) * m_r + β_r - w_{r+1})`. -/
def seq1DReentryIter (c e : Q) (w : Nat → Q) : Nat → Q
  | 0 => Q.max (w 0) (Q.sub (Q.add c e) (w 0))
  | r + 1 => Q.max (seqWitnessBeta w (r + 1))
               (Q.sub (Q.add (Q.mul (Q.add c e) (seq1DReentryIter c e w r)) (seqWitnessBeta w r)) (w (r + 1)))

/-- RAM-input (`tax = 0`) Golden-Ratio Transfer for Crossing-Depth Plain `SAT`:
    whenever `c ≥ 1, 0 ≤ e < 1` and `c * (c + e - 1) < 1`, choosing `z = ((c + e - 1) + 1/c) / 2`
    yields strictly positive splits `z_r = z - e * m_r > 0` at every round and contracts
    `ramReentryIter c e z R = z < 1 / c` in finitely many rounds! -/
theorem ram_sat_reentry_contracts {c e : Q}
    (hc : Q.le Q.one c) (he0 : Q.le Q.zero e)
    (hgr : Q.lt (Q.mul c (Q.sub (Q.add c e) Q.one)) Q.one) :
    let z := Q.div (Q.add (Q.sub (Q.add c e) Q.one) (Q.div Q.one c)) (Q.ofNat 2)
    Q.lt (Q.sub (Q.add c e) Q.one) z ∧ Q.lt (Q.mul c z) Q.one ∧
    (∀ r : Nat, Q.le z (ramReentryIter c e z r) ∧ Q.lt (ramReentryIter c e z r) Q.one ∧
                Q.lt Q.zero (Q.sub z (Q.mul e (ramReentryIter c e z r)))) ∧
    (∃ R : Nat, Q.eq (ramReentryIter c e z R) z ∧ Q.lt (Q.mul c (ramReentryIter c e z R)) Q.one) := by
  have hc0 : Q.lt Q.zero c := Q.lt_of_lt_of_le Q.zero_lt_one hc
  have h2pos : Q.lt Q.zero (Q.ofNat 2) := Q.zero_lt_ofNat (by decide)
  let u := Q.sub (Q.add c e) Q.one
  let invc := Q.div Q.one c
  let z := Q.div (Q.add u invc) (Q.ofNat 2)
  have hu_nn : Q.le Q.zero u :=
    Q.sub_nonneg_of_le (Q.le_trans hc (Q.le_of_eq_left (Q.eq_symm (Q.add_zero_eq c)) (Q.add_le_add (Q.le_refl c) he0)))
  have hu_lt_invc : Q.lt u invc := (Q.lt_div_iff hc0).mpr (Q.lt_of_eq_left (Q.mul_comm_eq u c) hgr)
  have hu_lt_z : Q.lt u z := by
    rw [Q.lt_div_iff h2pos]
    have h2u : Q.eq (Q.mul u (Q.ofNat 2)) (Q.add u u) := by
      have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
      unfold Q.eq Q.mul Q.add Q.ofNat; simp only [hcm]; grind
    exact Q.lt_of_eq_left h2u (Q.add_lt_add_of_le_of_lt (Q.le_refl u) hu_lt_invc)
  have hz_lt_invc : Q.lt z invc := by
    rw [Q.div_lt_iff h2pos]
    have h2i : Q.eq (Q.mul invc (Q.ofNat 2)) (Q.add invc invc) := by
      have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
      unfold Q.eq Q.mul Q.add Q.ofNat; simp only [hcm]; grind
    exact Q.lt_of_eq_right (Q.add_lt_add_of_lt_of_le hu_lt_invc (Q.le_refl invc)) (Q.eq_symm h2i)
  have hcz_lt1 : Q.lt (Q.mul c z) Q.one :=
    Q.lt_of_eq_left (Q.mul_comm_eq c z) ((Q.lt_div_iff hc0).mp hz_lt_invc)
  have hz_lt1 : Q.lt z Q.one :=
    Q.lt_of_le_of_lt (Q.le_of_eq_left (Q.eq_symm (Q.one_mul_eq z))
      (Q.mul_le_mul_of_nonneg_right (Q.le_trans hu_nn (Q.le_of_lt hu_lt_z)) hc)) hcz_lt1
  let δ := Q.sub z u
  have hδ_pos : Q.lt Q.zero δ := Q.sub_pos_of_lt hu_lt_z
  have hinv_le1 : ∀ r : Nat, Q.le z (ramReentryIter c e z r) ∧ Q.lt (ramReentryIter c e z r) Q.one := by
    intro r; induction r with
    | zero =>
      unfold ramReentryIter
      have hsub_lt1 : Q.lt (Q.sub (Q.add c e) z) Q.one := by
        have hpos := Q.sub_pos_of_lt hu_lt_z
        have heq : Q.eq (Q.sub z u) (Q.sub Q.one (Q.sub (Q.add c e) z)) := by
          dsimp only [u]; generalize Q.add c e = ce
          have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
          unfold Q.eq Q.sub Q.one; simp only [hcm]; grind
        exact Q.lt_of_sub_pos (Q.lt_of_eq_right hpos heq)
      exact ⟨Q.le_max_left _ _, Q.max_lt hz_lt1 hsub_lt1⟩
    | succ r ih =>
      unfold ramReentryIter
      have hstep_le : Q.le (Q.sub (Q.mul (Q.add c e) (ramReentryIter c e z r)) z) (Q.sub (ramReentryIter c e z r) δ) := by
        have h1 : Q.le (Q.mul u (ramReentryIter c e z r)) u :=
          Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_left hu_nn (Q.le_of_lt ih.2)) (Q.mul_one_eq u)
        have hpos := Q.sub_nonneg_of_le h1
        have heq : Q.eq (Q.sub u (Q.mul u (ramReentryIter c e z r)))
                        (Q.sub (Q.sub (ramReentryIter c e z r) δ) (Q.sub (Q.mul (Q.add c e) (ramReentryIter c e z r)) z)) := by
          dsimp only [δ, u]; generalize Q.add c e = ce; generalize ramReentryIter c e z r = m
          have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
          unfold Q.eq Q.sub Q.mul Q.one; simp only [hcm]; grind
        exact Q.le_of_sub_nonneg (Q.le_of_eq_right hpos heq)
      have hlt_m : Q.lt (Q.sub (ramReentryIter c e z r) δ) (ramReentryIter c e z r) := by
        have heq : Q.eq δ (Q.sub (ramReentryIter c e z r) (Q.sub (ramReentryIter c e z r) δ)) := by
          have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
          unfold Q.eq Q.sub; simp only [hcm]; grind
        exact Q.lt_of_sub_pos (Q.lt_of_eq_right hδ_pos heq)
      exact ⟨Q.le_max_left _ _, Q.max_lt hz_lt1 (Q.lt_of_le_of_lt hstep_le (Q.lt_trans hlt_m ih.2))⟩
  have hbound : ∀ r : Nat, Q.le (ramReentryIter c e z r) (Q.max z (Q.sub (ramReentryIter c e z 0) (Q.mul (Q.ofNat r) δ))) := by
    intro r; induction r with
    | zero =>
      have h0 : Q.eq (Q.sub (ramReentryIter c e z 0) (Q.mul (Q.ofNat 0) δ)) (ramReentryIter c e z 0) :=
        Q.eq_trans (Q.sub_eq_sub (Q.eq_refl _) (Q.zero_mul_eq δ)) (Q.sub_zero_eq _)
      exact Q.le_trans (Q.le_of_eq (Q.eq_symm h0)) (Q.le_max_right _ _)
    | succ r ih =>
      unfold ramReentryIter
      have hih_lt := (hinv_le1 r).2
      have hstep_le : Q.le (Q.sub (Q.mul (Q.add c e) (ramReentryIter c e z r)) z) (Q.sub (ramReentryIter c e z r) δ) := by
        have h1 : Q.le (Q.mul u (ramReentryIter c e z r)) u :=
          Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_left hu_nn (Q.le_of_lt hih_lt)) (Q.mul_one_eq u)
        have heq : Q.eq (Q.sub u (Q.mul u (ramReentryIter c e z r)))
                        (Q.sub (Q.sub (ramReentryIter c e z r) δ) (Q.sub (Q.mul (Q.add c e) (ramReentryIter c e z r)) z)) := by
          dsimp only [δ, u]; generalize Q.add c e = ce; generalize ramReentryIter c e z r = m
          have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
          unfold Q.eq Q.sub Q.mul Q.one; simp only [hcm]; grind
        exact Q.le_of_sub_nonneg (Q.le_of_eq_right (Q.sub_nonneg_of_le h1) heq)
      apply Q.max_le (Q.le_max_left _ _)
      have hsub_ih : Q.le (Q.sub (ramReentryIter c e z r) δ)
                          (Q.sub (Q.max z (Q.sub (ramReentryIter c e z 0) (Q.mul (Q.ofNat r) δ))) δ) :=
        Q.sub_le_sub ih (Q.le_refl δ)
      cases Q.le_total z (Q.sub (ramReentryIter c e z 0) (Q.mul (Q.ofNat r) δ)) with
      | inl hle =>
        have hmx : Q.eq (Q.max z (Q.sub (ramReentryIter c e z 0) (Q.mul (Q.ofNat r) δ)))
                        (Q.sub (ramReentryIter c e z 0) (Q.mul (Q.ofNat r) δ)) := Q.max_eq_right hle
        have hre : Q.eq (Q.sub (Q.sub (ramReentryIter c e z 0) (Q.mul (Q.ofNat r) δ)) δ)
                        (Q.sub (ramReentryIter c e z 0) (Q.mul (Q.ofNat (r + 1)) δ)) := by
          have hr1 : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
          have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
          unfold Q.eq Q.sub Q.mul Q.ofNat; simp only [hcm]; rw [hr1]; grind
        exact Q.le_trans hstep_le (Q.le_trans hsub_ih
          (Q.le_of_eq_left (Q.eq_trans (Q.sub_eq_sub hmx (Q.eq_refl δ)) hre) (Q.le_max_right _ _)))
      | inr hge =>
        have hmx : Q.eq (Q.max z (Q.sub (ramReentryIter c e z 0) (Q.mul (Q.ofNat r) δ))) z := Q.max_eq_left hge
        have hzδ : Q.le (Q.sub z δ) z := Q.le_of_sub_nonneg (Q.le_of_eq_right (Q.le_of_lt hδ_pos)
          (by have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
              unfold Q.eq Q.sub; simp only [hcm]; grind))
        exact Q.le_trans hstep_le (Q.le_trans hsub_ih
          (Q.le_trans (Q.le_of_eq_left (Q.sub_eq_sub hmx (Q.eq_refl δ)) hzδ) (Q.le_max_left _ _)))
  refine ⟨hu_lt_z, hcz_lt1, fun r => ?_, ?_⟩
  · have ⟨h1, h2⟩ := hinv_le1 r
    have he_le_u : Q.le e u := by
      have hpos := Q.sub_nonneg_of_le hc
      have heq : Q.eq (Q.sub c Q.one) (Q.sub u e) := by
        dsimp only [u]
        have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
        unfold Q.eq Q.sub Q.add Q.one; simp only [hcm]; grind
      exact Q.le_of_sub_nonneg (Q.le_of_eq_right hpos heq)
    have hem_lt_z : Q.lt (Q.mul e (ramReentryIter c e z r)) z :=
      Q.lt_of_le_of_lt (Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_left he0 (Q.le_of_lt h2)) (Q.mul_one_eq e))
        (Q.lt_of_le_of_lt he_le_u hu_lt_z)
    exact ⟨h1, h2, Q.sub_pos_of_lt hem_lt_z⟩
  · rcases Q.exists_nat_mul_gt (B := Q.sub (ramReentryIter c e z 0) z) hδ_pos with ⟨R, hR⟩
    have hsub_le_z : Q.le (Q.sub (ramReentryIter c e z 0) (Q.mul (Q.ofNat R) δ)) z := by
      have hpos := Q.sub_pos_of_lt hR
      have heq : Q.eq (Q.sub (Q.mul (Q.ofNat R) δ) (Q.sub (ramReentryIter c e z 0) z))
                      (Q.sub z (Q.sub (ramReentryIter c e z 0) (Q.mul (Q.ofNat R) δ))) := by
        have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
        unfold Q.eq Q.sub; simp only [hcm]; grind
      exact Q.le_of_lt (Q.lt_of_sub_pos (Q.lt_of_eq_right hpos heq))
    have hle_z : Q.le (ramReentryIter c e z R) z :=
      Q.le_trans (hbound R) (Q.max_le (Q.le_refl z) hsub_le_z)
    have heq_z : Q.eq (ramReentryIter c e z R) z := Q.le_antisymm_eq hle_z (hinv_le1 R).1
    exact ⟨R, heq_z, Q.lt_of_eq_left (Q.mul_eq_mul (Q.eq_refl c) heq_z) hcz_lt1⟩

/-- Crossing-depth `Σ_k SAT` (`k ≥ 2`) exact boundary: when `2 ≤ c + e` and `z < 1`,
    `ramReentryIter c e z r > 1` for EVERY round `r : Nat` (even at `tax = 0`)! -/
theorem ram_sigma_k_reentry_barrier {c e z : Q}
    (hce2 : Q.le (Q.ofNat 2) (Q.add c e)) (hz1 : Q.lt z Q.one) :
    ∀ r : Nat, Q.lt Q.one (ramReentryIter c e z r)
  | 0 => by
    unfold ramReentryIter
    have h1 : Q.lt Q.one (Q.sub (Q.add c e) z) := by
      have hpos := Q.sub_pos_of_lt hz1
      have h2 : Q.le (Q.sub Q.one z) (Q.sub (Q.sub (Q.add c e) z) Q.one) := by
        have hdiff := Q.sub_nonneg_of_le hce2
        have heq : Q.eq (Q.sub (Q.add c e) (Q.ofNat 2))
                        (Q.sub (Q.sub (Q.sub (Q.add c e) z) Q.one) (Q.sub Q.one z)) := by
          have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
          unfold Q.eq Q.sub Q.add Q.ofNat Q.one; simp only [hcm]; grind
        exact Q.le_of_sub_nonneg (Q.le_of_eq_right hdiff heq)
      exact Q.lt_of_sub_pos (Q.lt_of_lt_of_le hpos h2)
    exact Q.lt_of_lt_of_le h1 (Q.le_max_right _ _)
  | r + 1 => by
    unfold ramReentryIter
    have ih := ram_sigma_k_reentry_barrier hce2 hz1 r
    have h2m : Q.lt (Q.ofNat 2) (Q.mul (Q.add c e) (ramReentryIter c e z r)) :=
      Q.lt_of_le_of_lt (Q.le_of_eq_right hce2 (Q.eq_symm (Q.mul_one_eq _)))
        (Q.mul_lt_mul_of_pos_left (Q.lt_of_lt_of_le (Q.zero_lt_ofNat (by decide)) hce2) ih)
    have h1 : Q.lt Q.one (Q.sub (Q.mul (Q.add c e) (ramReentryIter c e z r)) z) := by
      have h1' : Q.lt (Q.add Q.one z) (Q.ofNat 2) := by
        have h2eq : Q.eq (Q.add Q.one Q.one) (Q.ofNat 2) := by unfold Q.eq Q.add Q.one Q.ofNat; decide
        exact Q.lt_of_eq_right (Q.add_lt_add_of_le_of_lt (Q.le_refl Q.one) hz1) h2eq
      have h2' := Q.lt_trans h1' h2m
      have hpos := Q.sub_pos_of_lt h2'
      have heq : Q.eq (Q.sub (Q.mul (Q.add c e) (ramReentryIter c e z r)) (Q.add Q.one z))
                      (Q.sub (Q.sub (Q.mul (Q.add c e) (ramReentryIter c e z r)) z) Q.one) := by
        have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
        unfold Q.eq Q.sub Q.add Q.one; simp only [hcm]; grind
      exact Q.lt_of_sub_pos (Q.lt_of_eq_right hpos heq)
    exact Q.lt_of_lt_of_le h1 (Q.le_max_right _ _)

/-- Literal 1D Sequential-Input (`tax = 1`) Multi-Round Barrier (Paper 11 Theorem 4.6):
    whenever `c ≥ 1, e ≥ 0, c * (c + e) ≥ 2`, for ANY schedule `w : Nat → Q`:
      (a) if `β_r < 1 / c` (all `w_i < 1 / c` for `i ≤ r`), then `m_r ≥ c + e - β_r > 1 / c`;
      (b) unconditionally for ALL `r : Nat` and ALL `w`, `1 ≤ c * max(β_r, m_r)`! -/
theorem ram_1d_tax1_barrier {c e : Q} (w : Nat → Q)
    (hc : Q.le Q.one c) (he0 : Q.le Q.zero e)
    (hbar : Q.le (Q.ofNat 2) (Q.mul c (Q.add c e))) :
    (∀ r : Nat, Q.lt (seqWitnessBeta w r) (Q.div Q.one c) →
      Q.le (Q.sub (Q.add c e) (seqWitnessBeta w r)) (seq1DReentryIter c e w r) ∧
      Q.lt (Q.div Q.one c) (seq1DReentryIter c e w r)) ∧
    (∀ r : Nat, Q.le Q.one (Q.mul c (Q.max (seqWitnessBeta w r) (seq1DReentryIter c e w r)))) := by
  have hc0 : Q.lt Q.zero c := Q.lt_of_lt_of_le Q.zero_lt_one hc
  let u := Q.add c e
  have hu_ge1 : Q.le Q.one u :=
    Q.le_trans hc (Q.le_of_eq_left (Q.eq_symm (Q.add_zero_eq c)) (Q.add_le_add (Q.le_refl c) he0))
  have hmain : ∀ r : Nat, Q.lt (seqWitnessBeta w r) (Q.div Q.one c) →
      Q.le (Q.sub u (seqWitnessBeta w r)) (seq1DReentryIter c e w r) ∧ Q.lt (Q.div Q.one c) (seq1DReentryIter c e w r) := by
    intro r
    have hge_invc : ∀ β : Q, Q.lt β (Q.div Q.one c) → Q.lt (Q.div Q.one c) (Q.sub u β) := by
      intro β hβ
      have hcβ : Q.lt (Q.mul c β) Q.one :=
        Q.lt_of_eq_left (Q.mul_comm_eq c β) ((Q.lt_div_iff hc0).mp hβ)
      rw [Q.div_lt_iff hc0]
      have hpos := Q.sub_pos_of_lt (Q.lt_of_lt_of_le hcβ (Q.le_of_eq (Q.eq_refl Q.one)))
      have hdiff : Q.le (Q.sub Q.one (Q.mul c β)) (Q.sub (Q.mul (Q.sub u β) c) Q.one) := by
        have hbar' := Q.sub_nonneg_of_le hbar
        have heq : Q.eq (Q.sub (Q.mul c u) (Q.ofNat 2))
                        (Q.sub (Q.sub (Q.mul (Q.sub u β) c) Q.one) (Q.sub Q.one (Q.mul c β))) := by
          have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
          unfold Q.eq Q.sub Q.mul Q.ofNat Q.one; simp only [hcm]; grind
        exact Q.le_of_sub_nonneg (Q.le_of_eq_right hbar' heq)
      exact Q.lt_of_sub_pos (Q.lt_of_lt_of_le hpos hdiff)
    induction r with
    | zero =>
      intro hβ0
      have h1 : Q.le (Q.sub u (seqWitnessBeta w 0)) (seq1DReentryIter c e w 0) := Q.le_max_right _ _
      exact ⟨h1, Q.lt_of_lt_of_le (hge_invc _ hβ0) h1⟩
    | succ r ih =>
      intro hβ1
      have hβ0_le : Q.le (seqWitnessBeta w r) (seqWitnessBeta w (r + 1)) := Q.le_max_left _ _
      have hw1_le : Q.le (w (r + 1)) (seqWitnessBeta w (r + 1)) := Q.le_max_right _ _
      have hβ0_lt : Q.lt (seqWitnessBeta w r) (Q.div Q.one c) := Q.lt_of_le_of_lt hβ0_le hβ1
      have ⟨hm0_ge, _⟩ := ih hβ0_lt
      -- Key factorization: `u * (u - β_r) + β_r - u = (u - 1) * (u - β_r) ≥ 0`!
      have hstep_ge_u : Q.le u (Q.add (Q.mul u (seq1DReentryIter c e w r)) (seqWitnessBeta w r)) := by
        have h1 : Q.le (Q.add (Q.mul u (Q.sub u (seqWitnessBeta w r))) (seqWitnessBeta w r))
                       (Q.add (Q.mul u (seq1DReentryIter c e w r)) (seqWitnessBeta w r)) :=
          Q.add_le_add (Q.mul_le_mul_of_nonneg_left (Q.le_trans Q.zero_le_one hu_ge1) hm0_ge) (Q.le_refl _)
        have hu_sub_β : Q.le Q.zero (Q.sub u (seqWitnessBeta w r)) :=
          Q.le_of_lt (Q.lt_trans (Q.div_pos Q.zero_lt_one hc0) (hge_invc _ hβ0_lt))
        have hprod : Q.le Q.zero (Q.mul (Q.sub u Q.one) (Q.sub u (seqWitnessBeta w r))) :=
          Q.mul_nonneg (Q.sub_nonneg_of_le hu_ge1) hu_sub_β
        have hfact : Q.eq (Q.mul (Q.sub u Q.one) (Q.sub u (seqWitnessBeta w r)))
                          (Q.sub (Q.add (Q.mul u (Q.sub u (seqWitnessBeta w r))) (seqWitnessBeta w r)) u) := by
          have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
          unfold Q.eq Q.mul Q.sub Q.add Q.one; simp only [hcm]; grind
        exact Q.le_trans (Q.le_of_sub_nonneg (Q.le_of_eq_right hprod hfact)) h1
      have h1 : Q.le (Q.sub u (seqWitnessBeta w (r + 1))) (seq1DReentryIter c e w (r + 1)) :=
        Q.le_trans (Q.sub_le_sub hstep_ge_u hw1_le) (Q.le_max_right _ _)
      exact ⟨h1, Q.lt_of_lt_of_le (hge_invc _ hβ1) h1⟩
  refine ⟨hmain, fun r => ?_⟩
  cases Q.lt_or_ge (seqWitnessBeta w r) (Q.div Q.one c) with
  | inl hlt =>
    have hm_gt := (hmain r hlt).2
    have hcm_gt1 : Q.lt Q.one (Q.mul c (seq1DReentryIter c e w r)) :=
      Q.lt_of_eq_right ((Q.div_lt_iff hc0).mp hm_gt) (Q.mul_comm_eq _ c)
    exact Q.le_of_lt (Q.lt_of_lt_of_le hcm_gt1
      (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) (Q.le_max_right _ _)))
  | inr hge =>
    have hcβ_ge1 : Q.le Q.one (Q.mul c (seqWitnessBeta w r)) :=
      Q.le_of_eq_right ((Q.div_le_iff hc0).mp hge) (Q.mul_comm_eq _ c)
    exact Q.le_trans hcβ_ge1 (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) (Q.le_max_left _ _))

/-- **Flagship Theorem 6 (`thm_depth_D_golden_ratio_transfer` -- Paper 11 Theorem 4.6):**
    Complete formalization of the sharp `2 × 2` RAM-input (`tax = 0`) vs. Literal 1D (`tax = 1`)
    Golden-Ratio Transfer boundary for unlimited-contact `p`-stack crossing-depth-`D` machines:
      (1) **RAM-input (`tax = 0`) Plain `SAT`:** whenever `c ≥ 1, e ≥ 0` and `c * (c + e - 1) < 1`
          (reaching Golden Ratio `φ = 1.618034` at `e = 0` for all `p ≥ 2, D ≥ 1`!), repeated
          crossing-depth re-entry keeps every split `z_r > 0` and contracts `m_R < 1 / c`;
      (2) **RAM-input `Σ_k SAT` (`k ≥ 2`) boundary:** whenever `c + e ≥ 2` and `z < 1`,
          `ramReentryIter c e z r > 1` for EVERY round `r : Nat`;
      (3) **Literal 1D (`tax = 1`) multi-round barrier:** whenever `c ≥ 1, e ≥ 0` and `c * (c + e) ≥ 2`,
          for ANY schedule `w` with `β_r < 1 / c`, `m_r ≥ c + e - β_r > 1 / c` holds inductively for
          ALL `r : Nat`, forcing `1 ≤ c * max(β_r, m_r)` unconditionally;
      (4) **Concrete strict separation witness (`e = 0, c = 8/5 = 1.60`):** `c * (c - 1) = 24/25 < 1`
          (RAM-input contracts to `< 1/c`) while `c² = 64/25 > 2` (1D `tax = 1` barrier blocks ALL `r`)! -/
theorem thm_depth_D_golden_ratio_transfer :
    (∀ c e : Q, Q.le Q.one c → Q.le Q.zero e → Q.lt (Q.mul c (Q.sub (Q.add c e) Q.one)) Q.one →
      let z := Q.div (Q.add (Q.sub (Q.add c e) Q.one) (Q.div Q.one c)) (Q.ofNat 2)
      (∀ r : Nat, Q.le z (ramReentryIter c e z r) ∧ Q.lt (ramReentryIter c e z r) Q.one ∧
                  Q.lt Q.zero (Q.sub z (Q.mul e (ramReentryIter c e z r)))) ∧
      (∃ R : Nat, Q.eq (ramReentryIter c e z R) z ∧ Q.lt (Q.mul c (ramReentryIter c e z R)) Q.one)) ∧
    (∀ c e z : Q, Q.le (Q.ofNat 2) (Q.add c e) → Q.lt z Q.one →
      ∀ r : Nat, Q.lt Q.one (ramReentryIter c e z r)) ∧
    (∀ (c e : Q) (w : Nat → Q), Q.le Q.one c → Q.le Q.zero e → Q.le (Q.ofNat 2) (Q.mul c (Q.add c e)) →
      (∀ r : Nat, Q.lt (seqWitnessBeta w r) (Q.div Q.one c) →
        Q.le (Q.sub (Q.add c e) (seqWitnessBeta w r)) (seq1DReentryIter c e w r) ∧
        Q.lt (Q.div Q.one c) (seq1DReentryIter c e w r)) ∧
      (∀ r : Nat, Q.le Q.one (Q.mul c (Q.max (seqWitnessBeta w r) (seq1DReentryIter c e w r))))) ∧
    (Q.lt (Q.mul (q 8 5) (Q.sub (Q.add (q 8 5) Q.zero) Q.one)) Q.one ∧
     Q.le (Q.ofNat 2) (Q.mul (q 8 5) (Q.add (q 8 5) Q.zero))) :=
  ⟨fun _ _ hc he hgr => let ⟨_, _, h1, h2⟩ := ram_sat_reentry_contracts hc he hgr; ⟨h1, h2⟩,
   fun _ _ _ hce2 hz1 => ram_sigma_k_reentry_barrier hce2 hz1,
   fun _ _ w hc he hbar => ram_1d_tax1_barrier w hc he hbar,
   ⟨by decide, by decide⟩⟩

end GoldenRatioReentryLaws

-- ============================================================================
-- Section 8: Kernel Axiom Audit (ALL 6 Flagship Theorems -- Standard Axioms Only)
-- ============================================================================

#print axioms GoldenRatioReentryLaws.thm_s4plus_all_k_exact_ceiling
#print axioms GoldenRatioReentryLaws.thm_s4plus_metallic_mean_convergence
#print axioms GoldenRatioReentryLaws.thm_s4plus_literal_sat_beats_supergolden
#print axioms GoldenRatioReentryLaws.thm_s4plus_literal_ph_beats_s4
#print axioms GoldenRatioReentryLaws.thm_s4plus_positive_e_sat_exact
#print axioms GoldenRatioReentryLaws.thm_depth_D_golden_ratio_transfer
