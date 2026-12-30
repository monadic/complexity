/-
  SeparatorAlternationLaws.lean
  =============================
  Pure Lean 4.37.1 (zero Mathlib, zero `import`s, zero `sorry`, zero `admit`,
  zero `axiom`, zero `unsafe`, zero `partial`, zero `opaque`, zero `native_decide`,
  standard axioms only!) formal mechanization of Paper 9 (Exact Algebraic
  Time Lower Bounds for `SAT` and `Σ_k SAT` on Non-Oblivious `d`-D Single-Work-Tape
  TMs and `γ`-Separator Models):

    1. **`thm_tree_stack_equivalence_and_T_mono`** (Paper 9 Section 3):
       Exact literal stack machine `literalRun`, strict split-shrinkage equivalence
       (`0 < σ < d ↔ 0 < σ ∧ γσ < w`), stack invariant `0 ≤ a_i ≤ b_i`, exact
       3-node proof-tree (`pop`, `chain`, `join`) flattening equivalence, and
       monotonicity of the Bellman operator `T` over exact rationals.
    2. **`thm_alpha_scaling_law`** (Paper 9 Section 3 Scaling Law):
       Exact recurrence `α_{k+1} = 1 + (1 - γ) α_k`, strict monotonicity
       `α_k < α_{k+1} < 1 / γ`, and closed-form `k`-rule floor witness for `k ≥ 2`.
    3. **`ceiling_one_over_gamma`** (Paper 9 Section 3 Universal Ceiling Barrier):
       Exact invariant `Ψ(d, y) = max(d, y / γ)` preserved by all rules -- no
       stack-machine proof of ANY length can refute `c = 1 / γ` for any `k ≥ 1`.
    4. **`thm_deg6_and_deg10_algebraic_laws`** (Paper 9 Section 3 Polynomial Laws):
       Exact rational identities for the degree-6 (`d ≥ 2`) and degree-10 (`d = 1`)
       algebraic laws, plus exact coefficient identity
       `[64, -160, 96, 80, -140, 78, -68, 82, -64, 28, -9]` at `k = 1`.
    5. **`thm_refute_four_thirds`** (Paper 9 Section 3 Rational Refutations):
       Exact 63-rule literal stack-machine refutation of `c = 4/3` at `γ = 1/2, k = 1`
       with strict split-shrinkage on every `'S'` step.
    6. **`thm_refute_47_39`** (Paper 9 Section 3 Rational Refutations):
       Exact 31-rule literal stack-machine refutation of `c = 47/39` at `γ = 2/3, k = 1`
       with strict split-shrinkage on every `'S'` step.
    7. **`thm_refute_39_34_ceiling`** (Paper 9 Section 3 Exact Continuous Ceiling):
       Exact 4-piece piecewise-linear monotone invariant over ALL exact rationals
       `(d, y) ≥ (0, 0)` and ALL `0 < σ ≤ d` proving `Ψ ≤ (39/34) max(d, y)`,
       `Ψ ≤ T(Ψ)`, `Ψ(1, 0) > 1`, and NO stack-machine proof of ANY length can
       refute `c = 39/34` at `γ = 3/4, k = 1`.
    8. **`thm_sigma2_d1_beats_16814`** (Paper 9 Section 3, `Σ₂SAT` at `d = 1`):
       Exact 38-rule literal stack-machine refutation of `c = 8407/5000` (`1.6814`)
       at `γ = 1/2, k = 2` (`Σ₂SAT` on 1-tape TMs) with strict split-shrinkage.
-/

namespace SeparatorAlternationLaws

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
def mkPos (n : Int) (d : Nat) (h : 0 < d := by decide) : Q := ⟨n, d, h⟩

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hpos b.hpos⟩

def sub (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hpos b.hpos⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hpos b.hpos⟩

def sq (a : Q) : Q := mul a a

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

theorem den_pos_int (a : Q) : (0 : Int) < (a.den : Int) := by
  have := a.hpos; omega

theorem den_nonneg_int (a : Q) : (0 : Int) ≤ (a.den : Int) := by
  have := a.hpos; omega

theorem zero_le_iff (a : Q) : le zero a ↔ 0 ≤ a.num := by
  unfold le zero; simp

theorem zero_lt_iff (a : Q) : lt zero a ↔ 0 < a.num := by
  unfold lt zero; simp

theorem eq_refl (a : Q) : eq a a := rfl
theorem eq_symm {a b : Q} (h : eq a b) : eq b a := h.symm
theorem le_refl (a : Q) : le a a := Int.le_refl _
theorem le_of_eq {a b : Q} (h : eq a b) : le a b := by unfold le; rw [h]; exact Int.le_refl _
theorem le_of_lt {a b : Q} (h : lt a b) : le a b := Int.le_of_lt h
theorem le_antisymm_eq {a b : Q} (h1 : le a b) (h2 : le b a) : eq a b := Int.le_antisymm h1 h2
theorem not_lt_of_le {a b : Q} (h : le a b) : ¬ lt b a := by unfold le at h; unfold lt; omega
theorem lt_of_not_le {a b : Q} (h : ¬ le a b) : lt b a := by unfold le at h; unfold lt; omega
theorem le_total (a b : Q) : le a b ∨ le b a := by unfold le; omega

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
    have h12 : a.num * (b.den : Int) * (c.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) := by
      have hm : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by grind
      omega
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

theorem le_of_eq_left {a b c : Q} (hab : eq a b) (hbc : le b c) : le a c :=
  le_trans (le_of_eq hab) hbc

theorem le_of_eq_right {a b c : Q} (hab : le a b) (hbc : eq b c) : le a c :=
  le_trans hab (le_of_eq hbc)

theorem lt_of_eq_left {a b c : Q} (hab : eq a b) (hbc : lt b c) : lt a c :=
  lt_of_le_of_lt (le_of_eq hab) hbc

theorem lt_of_eq_right {a b c : Q} (hab : lt a b) (hbc : eq b c) : lt a c :=
  lt_of_lt_of_le hab (le_of_eq hbc)

theorem add_eq_add {a b c d : Q} (hab : eq a b) (hcd : eq c d) : eq (add a c) (add b d) := by
  unfold eq at hab hcd ⊢; unfold add; simp only [natCast_mul]; grind

theorem sub_eq_sub {a b c d : Q} (hab : eq a b) (hcd : eq c d) : eq (sub a c) (sub b d) := by
  unfold eq at hab hcd ⊢; unfold sub; simp only [natCast_mul]; grind

theorem mul_eq_mul {a b c d : Q} (hab : eq a b) (hcd : eq c d) : eq (mul a c) (mul b d) := by
  unfold eq at hab hcd ⊢; unfold mul; simp only [natCast_mul]; grind

theorem pow_eq_pow {a b : Q} (hab : eq a b) : ∀ n : Nat, eq (pow a n) (pow b n)
  | 0 => eq_refl one
  | n + 1 => mul_eq_mul hab (pow_eq_pow hab n)

theorem add_comm_eq (a b : Q) : eq (add a b) (add b a) := by
  unfold eq add; simp only [natCast_mul]; grind

theorem mul_comm_eq (a b : Q) : eq (mul a b) (mul b a) := by
  unfold eq mul; simp only [natCast_mul]; grind

theorem mul_assoc_eq (a b c : Q) : eq (mul (mul a b) c) (mul a (mul b c)) := by
  unfold eq mul; simp only [natCast_mul]; grind

theorem left_distrib_eq (c a b : Q) : eq (mul c (add a b)) (add (mul c a) (mul c b)) := by
  unfold eq mul add; simp only [natCast_mul]; grind

theorem one_mul_eq (a : Q) : eq (mul one a) a := by unfold eq mul one; simp
theorem mul_one_eq (a : Q) : eq (mul a one) a := by unfold eq mul one; simp
theorem zero_add_eq (a : Q) : eq (add zero a) a := by unfold eq add zero; simp
theorem add_zero_eq (a : Q) : eq (add a zero) a := by unfold eq add zero; simp
theorem mul_zero_eq (a : Q) : eq (mul a zero) zero := by unfold eq mul zero; simp
theorem zero_mul_eq (a : Q) : eq (mul zero a) zero := by unfold eq mul zero; simp
theorem sub_add_cancel_eq (a b : Q) : eq (add (sub a b) b) a := by
  unfold eq add sub; simp only [natCast_mul]; grind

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

theorem add_nonneg {a b : Q} (ha : le zero a) (hb : le zero b) : le zero (add a b) :=
  le_of_eq_left (eq_symm (zero_add_eq zero)) (add_le_add ha hb)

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
  | 0 => by unfold pow lt zero one; decide
  | n + 1 => mul_pos ha (pow_pos ha n)

theorem pow_lt_one {a : Q} (ha0 : lt zero a) (ha1 : lt a one) : ∀ n : Nat, lt (pow a (n + 1)) one
  | 0 => lt_of_eq_left (mul_one_eq a) ha1
  | n + 1 =>
    lt_trans (mul_lt_mul_of_pos_left ha0 (pow_lt_one ha0 ha1 n))
      (lt_of_eq_left (mul_one_eq a) ha1)

theorem le_max_left (a b : Q) : le a (max a b) := by
  unfold max; split
  · assumption
  · exact le_refl a

theorem le_max_right (a b : Q) : le b (max a b) := by
  unfold max; split
  · exact le_refl b
  · rename_i h; exact le_of_lt (lt_of_not_le h)

theorem max_le {a b c : Q} (ha : le a c) (hb : le b c) : le (max a b) c := by
  unfold max; split
  · exact hb
  · exact ha

theorem max_le_max {a b c d : Q} (hac : le a c) (hbd : le b d) : le (max a b) (max c d) :=
  max_le (le_trans hac (le_max_left c d)) (le_trans hbd (le_max_right c d))

theorem max_eq_max {a b c d : Q} (hac : eq a c) (hbd : eq b d) : eq (max a b) (max c d) :=
  le_antisymm_eq (max_le_max (le_of_eq hac) (le_of_eq hbd))
                 (max_le_max (le_of_eq hac.symm) (le_of_eq hbd.symm))

theorem max_comm_eq (a b : Q) : eq (max a b) (max b a) :=
  le_antisymm_eq (max_le (le_max_right b a) (le_max_left b a))
                 (max_le (le_max_right a b) (le_max_left a b))

theorem max_assoc_eq (a b c : Q) : eq (max (max a b) c) (max a (max b c)) :=
  le_antisymm_eq
    (max_le (max_le (le_max_left a (max b c))
                    (le_trans (le_max_left b c) (le_max_right a (max b c))))
            (le_trans (le_max_right b c) (le_max_right a (max b c))))
    (max_le (le_trans (le_max_left a b) (le_max_left (max a b) c))
            (max_le (le_trans (le_max_right a b) (le_max_left (max a b) c))
                    (le_max_right (max a b) c)))

theorem mul_max_of_nonneg_eq {c : Q} (hc : le zero c) (a b : Q) :
    eq (mul c (max a b)) (max (mul c a) (mul c b)) := by
  cases le_total a b with
  | inl hab =>
    have h1 : eq (max a b) b := le_antisymm_eq (max_le hab (le_refl b)) (le_max_right a b)
    have h2 : eq (max (mul c a) (mul c b)) (mul c b) :=
      le_antisymm_eq (max_le (mul_le_mul_of_nonneg_left hc hab) (le_refl _)) (le_max_right _ _)
    exact eq_trans (mul_eq_mul (eq_refl c) h1) (eq_symm h2)
  | inr hba =>
    have h1 : eq (max a b) a := le_antisymm_eq (max_le (le_refl a) hba) (le_max_left a b)
    have h2 : eq (max (mul c a) (mul c b)) (mul c a) :=
      le_antisymm_eq (max_le (le_refl _) (mul_le_mul_of_nonneg_left hc hba)) (le_max_left _ _)
    exact eq_trans (mul_eq_mul (eq_refl c) h1) (eq_symm h2)

theorem min_le_left (a b : Q) : le (min a b) a := by
  unfold min; split
  · exact le_refl a
  · rename_i h; exact le_of_lt (lt_of_not_le h)

theorem min_le_right (a b : Q) : le (min a b) b := by
  unfold min; split
  · assumption
  · exact le_refl b

theorem le_min {a b c : Q} (ha : le c a) (hb : le c b) : le c (min a b) := by
  unfold min; split
  · exact ha
  · exact hb

theorem min_le_min {a b c d : Q} (hac : le a c) (hbd : le b d) : le (min a b) (min c d) :=
  le_min (le_trans (min_le_left a b) hac) (le_trans (min_le_right a b) hbd)

theorem min_eq_min {a b c d : Q} (hac : eq a c) (hbd : eq b d) : eq (min a b) (min c d) :=
  le_antisymm_eq (min_le_min (le_of_eq hac) (le_of_eq hbd))
                 (min_le_min (le_of_eq hac.symm) (le_of_eq hbd.symm))

theorem mul_min_of_nonneg_eq {c : Q} (hc : le zero c) (a b : Q) :
    eq (mul c (min a b)) (min (mul c a) (mul c b)) := by
  cases le_total a b with
  | inl hab =>
    have h1 : eq (min a b) a := le_antisymm_eq (min_le_left a b) (le_min (le_refl a) hab)
    have h2 : eq (min (mul c a) (mul c b)) (mul c a) :=
      le_antisymm_eq (min_le_left _ _) (le_min (le_refl _) (mul_le_mul_of_nonneg_left hc hab))
    exact eq_trans (mul_eq_mul (eq_refl c) h1) (eq_symm h2)
  | inr hba =>
    have h1 : eq (min a b) b := le_antisymm_eq (min_le_right a b) (le_min hba (le_refl b))
    have h2 : eq (min (mul c a) (mul c b)) (mul c b) :=
      le_antisymm_eq (min_le_right _ _) (le_min (mul_le_mul_of_nonneg_left hc hba) (le_refl _))
    exact eq_trans (mul_eq_mul (eq_refl c) h1) (eq_symm h2)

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
  unfold eq mul div; rw [dite_eq_left hb0]; dsimp only
  simp only [natCast_mul]
  have htoNat : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hb0)
  rw [htoNat]; grind

theorem mul_div_cancel {a b : Q} (hb : lt zero b) : eq (mul b (div a b)) a :=
  eq_trans (mul_comm_eq b (div a b)) (div_mul_cancel hb)

theorem div_le_iff {a b c : Q} (hb : lt zero b) : le (div a b) c ↔ le a (mul c b) := by
  have hb0 : 0 < b.num := (zero_lt_iff b).mp hb
  have htoNat : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hb0)
  unfold le div mul; rw [dite_eq_left hb0]; dsimp only; simp only [natCast_mul]; rw [htoNat]
  constructor
  · intro h
    have h' : a.num * ((c.den : Int) * (b.den : Int)) ≤ c.num * b.num * (a.den : Int) := by grind
    exact h'
  · intro h
    have h' : a.num * (b.den : Int) * (c.den : Int) ≤ c.num * ((a.den : Int) * b.num) := by grind
    exact h'

theorem le_div_iff {a b c : Q} (hb : lt zero b) : le c (div a b) ↔ le (mul c b) a := by
  have hb0 : 0 < b.num := (zero_lt_iff b).mp hb
  have htoNat : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hb0)
  unfold le div mul; rw [dite_eq_left hb0]; dsimp only; simp only [natCast_mul]; rw [htoNat]
  constructor
  · intro h; grind
  · intro h; grind

theorem div_lt_iff {a b c : Q} (hb : lt zero b) : lt (div a b) c ↔ lt a (mul c b) := by
  have hb0 : 0 < b.num := (zero_lt_iff b).mp hb
  have htoNat : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hb0)
  unfold lt div mul; rw [dite_eq_left hb0]; dsimp only; simp only [natCast_mul]; rw [htoNat]
  constructor
  · intro h; grind
  · intro h; grind

theorem lt_div_iff {a b c : Q} (hb : lt zero b) : lt c (div a b) ↔ lt (mul c b) a := by
  have hb0 : 0 < b.num := (zero_lt_iff b).mp hb
  have htoNat : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hb0)
  unfold lt div mul; rw [dite_eq_left hb0]; dsimp only; simp only [natCast_mul]; rw [htoNat]
  constructor
  · intro h; grind
  · intro h; grind

theorem div_le_div_of_pos_right {a b c : Q} (hc : lt zero c) (hab : le a b) :
    le (div a c) (div b c) := by
  rw [div_le_iff hc]
  exact le_of_eq_right hab (eq_symm (div_mul_cancel hc))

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

end Q

-- ============================================================================
-- Section 2: Literal Alternation-Trading Stack Machine (Paper 9 Section 3)
-- ============================================================================

/-- Literal stack-machine rule: Speedup `S σ` or Slowdown/Pop `P j`. -/
inductive Rule where
  | S (sigma : Q)
  | P (j : Nat)

/-- Top `b`-exponent of a stack (head = top of stack), defaulting to `u0` when empty. -/
def topB (stk : List (Q × Q)) (u0 : Q) : Q :=
  match stk with
  | [] => u0
  | (_, b) :: _ => b

/-- Maximum of `acc` and all `a, b` exponents in a popped prefix of stack blocks. -/
def popMax (acc : Q) : List (Q × Q) → Q
  | [] => acc
  | (a, b) :: rest => popMax (Q.max (Q.max acc a) b) rest

/-- Exact one-step transition of the alternation-trading stack machine (Paper 9 Section 3). -/
def literalStep (γ c : Q) (k : Nat) (u0 : Q) (stk : List (Q × Q)) (d : Q) :
    Rule → Option (List (Q × Q) × Q)
  | Rule.S σ =>
      if Q.lt Q.zero σ ∧ Q.le σ d then
        let u := topB stk u0
        let w := Q.sub d (Q.mul (Q.sub Q.one γ) σ)
        let stk' := match stk with
          | [] => [(w, Q.max u0 w)]
          | (a, b) :: rest => (Q.max a w, Q.max b w) :: rest
        some ((Q.zero, Q.max u (Q.mul γ σ)) :: stk', σ)
      else none
  | Rule.P j =>
      if 1 ≤ j ∧ j ≤ k ∧ j ≤ stk.length then
        let popped := stk.take j
        let rem := stk.drop j
        let below := topB rem u0
        let m := popMax (Q.max d below) popped
        some (rem, Q.mul c m)
      else none

/-- Execute a list of rules starting from stack `stk` and time exponent `d`. -/
def literalExec (γ c : Q) (k : Nat) (u0 : Q) (stk : List (Q × Q)) (d : Q) :
    List Rule → Option (List (Q × Q) × Q)
  | [] => some (stk, d)
  | r :: rs =>
      match literalStep γ c k u0 stk d r with
      | none => none
      | some (stk', d') => literalExec γ c k u0 stk' d' rs

/-- Full stack-machine run from `([], d0)` ending at an empty stack `([], d_final)`. -/
def literalRun (γ c : Q) (k : Nat) (d0 u0 : Q) (rules : List Rule) : Option Q :=
  match literalExec γ c k u0 [] d0 rules with
  | some ([], d') => some d'
  | _ => none

/-- Strict split-shrinkage equivalence: `γ σ < w ↔ σ < d` for `w = d - (1 - γ) σ`. -/
theorem strict_shrinkage_iff_gamma_lt_w (γ d σ : Q) :
    Q.lt (Q.mul γ σ) (Q.sub d (Q.mul (Q.sub Q.one γ) σ)) ↔ Q.lt σ d := by
  have heq : Q.eq (Q.add (Q.mul γ σ) (Q.mul (Q.sub Q.one γ) σ)) σ := by
    unfold Q.eq Q.add Q.mul Q.sub Q.one
    dsimp only
    have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
    simp only [hcm]; grind
  constructor
  · intro h
    have h1 := Q.sub_pos_of_lt h
    have h2 : Q.eq (Q.sub (Q.sub d (Q.mul (Q.sub Q.one γ) σ)) (Q.mul γ σ)) (Q.sub d σ) := by
      unfold Q.eq Q.sub Q.mul Q.one
      dsimp only
      have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
      simp only [hcm]; grind
    exact Q.lt_of_sub_pos (Q.lt_of_eq_right h1 h2)
  · intro h
    have h1 := Q.sub_pos_of_lt h
    have h2 : Q.eq (Q.sub d σ) (Q.sub (Q.sub d (Q.mul (Q.sub Q.one γ) σ)) (Q.mul γ σ)) := by
      unfold Q.eq Q.sub Q.mul Q.one
      dsimp only
      have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
      simp only [hcm]; grind
    exact Q.lt_of_sub_pos (Q.lt_of_eq_right h1 h2)

/-- Strict split-shrinkage trace predicate: every `'S'` step along `literalExec` satisfies
    `0 < σ < d` (equivalently `0 < σ ∧ γσ < w`). -/
def AllStrictShrinkAux (γ c : Q) (k : Nat) (u0 : Q) (stk : List (Q × Q)) (d : Q) :
    List Rule → Prop
  | [] => True
  | Rule.S σ :: rs =>
      Q.lt Q.zero σ ∧ Q.lt σ d ∧
      match literalStep γ c k u0 stk d (Rule.S σ) with
      | some (stk', d') => AllStrictShrinkAux γ c k u0 stk' d' rs
      | none => False
  | Rule.P j :: rs =>
      match literalStep γ c k u0 stk d (Rule.P j) with
      | some (stk', d') => AllStrictShrinkAux γ c k u0 stk' d' rs
      | none => False

def AllStrictShrink (γ c : Q) (k : Nat) (d0 u0 : Q) (rules : List Rule) : Prop :=
  AllStrictShrinkAux γ c k u0 [] d0 rules

/-- Stack invariant: every block `(a, b)` on the stack satisfies `0 ≤ a ≤ b`. -/
def StackValid (stk : List (Q × Q)) : Prop :=
  ∀ p ∈ stk, Q.le Q.zero p.1 ∧ Q.le p.1 p.2

theorem popMax_ge_acc (acc : Q) (l : List (Q × Q)) : Q.le acc (popMax acc l) := by
  induction l generalizing acc with
  | nil => exact Q.le_refl acc
  | cons p rest ih =>
    exact Q.le_trans (Q.le_trans (Q.le_max_left acc p.1) (Q.le_max_left _ p.2)) (ih _)

theorem stackValid_step {γ c u0 d : Q} {k : Nat} {stk stk' : List (Q × Q)} {d' : Q} {r : Rule}
    (hγ0 : Q.le Q.zero γ) (hγ1 : Q.le γ Q.one) (hc0 : Q.le Q.zero c)
    (hu0 : Q.le Q.zero u0) (hd0 : Q.le Q.zero d) (hs : StackValid stk)
    (hstep : literalStep γ c k u0 stk d r = some (stk', d')) :
    StackValid stk' ∧ Q.le Q.zero d' := by
  cases r with
  | S σ =>
    simp only [literalStep] at hstep
    split at hstep
    · rename_i hcond
      injection hstep with hpair
      injection hpair with hstk' hd'
      subst hstk'; subst hd'
      have hσ0 : Q.le Q.zero σ := Q.le_of_lt hcond.1
      have h1mγ : Q.le Q.zero (Q.sub Q.one γ) := Q.sub_nonneg_of_le hγ1
      have hw0 : Q.le Q.zero (Q.sub d (Q.mul (Q.sub Q.one γ) σ)) := by
        have h1 : Q.le (Q.mul (Q.sub Q.one γ) σ) (Q.mul Q.one d) :=
          Q.le_trans (Q.mul_le_mul_of_nonneg_left h1mγ hcond.2)
            (Q.mul_le_mul_of_nonneg_right hd0 (Q.sub_le_sub (Q.le_refl Q.one) hγ0 |> fun h =>
              Q.le_of_eq_right h (by unfold Q.eq Q.sub Q.one Q.zero; simp)))
        exact Q.sub_nonneg_of_le (Q.le_of_eq_right h1 (Q.one_mul_eq d))
      have htop0 : Q.le Q.zero (topB stk u0) := by
        cases stk with
        | nil => exact hu0
        | cons p rest =>
          have hp := hs p (by simp)
          exact Q.le_trans hp.1 hp.2
      refine ⟨?_, hσ0⟩
      intro q hq
      cases hq with
      | head =>
        exact ⟨Q.le_refl Q.zero, Q.le_trans htop0 (Q.le_max_left _ _)⟩
      | tail _ hq2 =>
        cases stk with
        | nil =>
          cases hq2 with
          | head => exact ⟨hw0, Q.le_max_right u0 _⟩
          | tail _ hbot => cases hbot
        | cons p rest =>
          cases hq2 with
          | head =>
            have hp := hs p (by simp)
            exact ⟨Q.le_trans hp.1 (Q.le_max_left _ _), Q.max_le_max hp.2 (Q.le_refl _)⟩
          | tail _ hq3 => exact hs q (List.mem_cons_of_mem p hq3)
    · cases hstep
  | P j =>
    simp only [literalStep] at hstep
    split at hstep
    · injection hstep with hpair
      have hstk' : stk' = stk.drop j := congrArg Prod.fst hpair.symm
      have hd' : d' = Q.mul c (popMax (Q.max d (topB (stk.drop j) u0)) (stk.take j)) :=
        congrArg Prod.snd hpair.symm
      refine ⟨?_, ?_⟩
      · rw [hstk']; intro q hq; exact hs q (List.mem_of_mem_drop hq)
      · rw [hd']
        exact Q.mul_nonneg hc0 (Q.le_trans (Q.le_trans hd0 (Q.le_max_left _ _)) (popMax_ge_acc _ _))
    · cases hstep

/-- Pointwise `Q.eq` equivalence of two stacks. -/
inductive StackEq : List (Q × Q) → List (Q × Q) → Prop where
  | nil : StackEq [] []
  | cons {a1 b1 a2 b2 : Q} {r1 r2 : List (Q × Q)} :
      Q.eq a1 a2 → Q.eq b1 b2 → StackEq r1 r2 → StackEq ((a1, b1) :: r1) ((a2, b2) :: r2)

theorem stackEq_refl : ∀ s : List (Q × Q), StackEq s s
  | [] => StackEq.nil
  | _ :: rest => StackEq.cons (Q.eq_refl _) (Q.eq_refl _) (stackEq_refl rest)

theorem stackEq_length {s1 s2 : List (Q × Q)} (h : StackEq s1 s2) : s1.length = s2.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

theorem stackEq_topB {s1 s2 : List (Q × Q)} {u1 u2 : Q} (hs : StackEq s1 s2) (hu : Q.eq u1 u2) :
    Q.eq (topB s1 u1) (topB s2 u2) := by
  cases hs with
  | nil => exact hu
  | cons _ hb _ => exact hb

theorem stackEq_take {s1 s2 : List (Q × Q)} (h : StackEq s1 s2) : ∀ j : Nat, StackEq (s1.take j) (s2.take j) := by
  induction h with
  | nil => intro j; simp [StackEq.nil]
  | cons ha hb _ ih =>
    intro j; cases j with
    | zero => exact StackEq.nil
    | succ j' => exact StackEq.cons ha hb (ih j')

theorem stackEq_drop {s1 s2 : List (Q × Q)} (h : StackEq s1 s2) : ∀ j : Nat, StackEq (s1.drop j) (s2.drop j) := by
  induction h with
  | nil => intro j; simp [StackEq.nil]
  | cons ha hb hr ih =>
    intro j; cases j with
    | zero => exact StackEq.cons ha hb hr
    | succ j' => exact ih j'

theorem stackEq_popMax {acc1 acc2 : Q} {l1 l2 : List (Q × Q)} (hacc : Q.eq acc1 acc2)
    (hl : StackEq l1 l2) : Q.eq (popMax acc1 l1) (popMax acc2 l2) := by
  induction hl generalizing acc1 acc2 with
  | nil => exact hacc
  | cons ha hb _ ih => exact ih (Q.max_eq_max (Q.max_eq_max hacc ha) hb)

/-- GCD-normalized mirror of `literalStep` (identical rational arithmetic up to `Q.norm`). -/
def literalStepFast (γ c : Q) (k : Nat) (u0 : Q) (stk : List (Q × Q)) (d : Q) :
    Rule → Option (List (Q × Q) × Q)
  | Rule.S σ =>
      if Q.lt Q.zero σ ∧ Q.le σ d then
        let u := topB stk u0
        let w := Q.norm (Q.sub d (Q.mul (Q.sub Q.one γ) σ))
        let stk' := match stk with
          | [] => [(w, Q.norm (Q.max u0 w))]
          | (a, b) :: rest => (Q.norm (Q.max a w), Q.norm (Q.max b w)) :: rest
        some ((Q.zero, Q.norm (Q.max u (Q.mul γ σ))) :: stk', Q.norm σ)
      else none
  | Rule.P j =>
      if 1 ≤ j ∧ j ≤ k ∧ j ≤ stk.length then
        let popped := stk.take j
        let rem := stk.drop j
        let below := topB rem u0
        let m := popMax (Q.max d below) popped
        some (rem, Q.norm (Q.mul c m))
      else none

def literalExecFast (γ c : Q) (k : Nat) (u0 : Q) (stk : List (Q × Q)) (d : Q) :
    List Rule → Option (List (Q × Q) × Q)
  | [] => some (stk, d)
  | r :: rs =>
      match literalStepFast γ c k u0 stk d r with
      | none => none
      | some (stk', d') => literalExecFast γ c k u0 stk' d' rs

def literalRunFast (γ c : Q) (k : Nat) (d0 u0 : Q) (rules : List Rule) : Option Q :=
  match literalExecFast γ c k u0 [] d0 rules with
  | some ([], d') => some d'
  | _ => none

def allStrictShrinkFastAux (γ c : Q) (k : Nat) (u0 : Q) (stk : List (Q × Q)) (d : Q) :
    List Rule → Bool
  | [] => true
  | Rule.S σ :: rs =>
      decide (Q.lt Q.zero σ ∧ Q.lt σ d) &&
      match literalStepFast γ c k u0 stk d (Rule.S σ) with
      | some (stk', d') => allStrictShrinkFastAux γ c k u0 stk' d' rs
      | none => false
  | Rule.P j :: rs =>
      match literalStepFast γ c k u0 stk d (Rule.P j) with
      | some (stk', d') => allStrictShrinkFastAux γ c k u0 stk' d' rs
      | none => false

def allStrictShrinkFast (γ c : Q) (k : Nat) (d0 u0 : Q) (rules : List Rule) : Bool :=
  allStrictShrinkFastAux γ c k u0 [] d0 rules

theorem literalStep_eq_fast {γ c u0 d1 d2 : Q} {k : Nat} {s1 s2 : List (Q × Q)} {r : Rule}
    (hs : StackEq s1 s2) (hd : Q.eq d1 d2) :
    match literalStep γ c k u0 s1 d1 r, literalStepFast γ c k u0 s2 d2 r with
    | some (s1', d1'), some (s2', d2') => StackEq s1' s2' ∧ Q.eq d1' d2'
    | none, none => True
    | _, _ => False := by
  cases r with
  | S σ =>
    simp only [literalStep, literalStepFast]
    have hiff : (Q.lt Q.zero σ ∧ Q.le σ d1) ↔ (Q.lt Q.zero σ ∧ Q.le σ d2) :=
      ⟨fun ⟨h1, h2⟩ => ⟨h1, Q.le_of_eq_right h2 hd⟩,
       fun ⟨h1, h2⟩ => ⟨h1, Q.le_of_eq_right h2 hd.symm⟩⟩
    by_cases hcond : Q.lt Q.zero σ ∧ Q.le σ d1
    · have hcond2 : Q.lt Q.zero σ ∧ Q.le σ d2 := hiff.mp hcond
      simp only [hcond, hcond2, and_self, ite_true]
      have hw : Q.eq (Q.sub d1 (Q.mul (Q.sub Q.one γ) σ))
                     (Q.norm (Q.sub d2 (Q.mul (Q.sub Q.one γ) σ))) :=
        Q.eq_trans (Q.sub_eq_sub hd (Q.eq_refl _)) (Q.eq_symm (Q.norm_eq _))
      have hu : Q.eq (topB s1 u0) (topB s2 u0) := stackEq_topB hs (Q.eq_refl u0)
      have hy2 : Q.eq (Q.max (topB s1 u0) (Q.mul γ σ))
                      (Q.norm (Q.max (topB s2 u0) (Q.mul γ σ))) :=
        Q.eq_trans (Q.max_eq_max hu (Q.eq_refl _)) (Q.eq_symm (Q.norm_eq _))
      refine ⟨?_, Q.eq_symm (Q.norm_eq σ)⟩
      cases hs with
      | nil =>
        exact StackEq.cons (Q.eq_refl Q.zero) hy2
          (StackEq.cons hw (Q.eq_trans (Q.max_eq_max (Q.eq_refl u0) hw) (Q.eq_symm (Q.norm_eq _)))
            StackEq.nil)
      | cons ha hb hr =>
        exact StackEq.cons (Q.eq_refl Q.zero) hy2
          (StackEq.cons
            (Q.eq_trans (Q.max_eq_max ha hw) (Q.eq_symm (Q.norm_eq _)))
            (Q.eq_trans (Q.max_eq_max hb hw) (Q.eq_symm (Q.norm_eq _))) hr)
    · have hcond2 : ¬ (Q.lt Q.zero σ ∧ Q.le σ d2) := fun h => hcond (hiff.mpr h)
      simp only [hcond, hcond2, ite_false]
  | P j =>
    simp only [literalStep, literalStepFast]
    have hlen := stackEq_length hs
    by_cases hcond : 1 ≤ j ∧ j ≤ k ∧ j ≤ s1.length
    · have hcond2 : 1 ≤ j ∧ j ≤ k ∧ j ≤ s2.length := by omega
      simp only [hcond, hcond2]
      refine ⟨stackEq_drop hs j, ?_⟩
      have hm := stackEq_popMax
        (Q.max_eq_max hd (stackEq_topB (stackEq_drop hs j) (Q.eq_refl u0)))
        (stackEq_take hs j)
      exact Q.eq_trans (Q.mul_eq_mul (Q.eq_refl c) hm) (Q.eq_symm (Q.norm_eq _))
    · have hcond2 : ¬ (1 ≤ j ∧ j ≤ k ∧ j ≤ s2.length) := by omega
      simp only [hcond, hcond2, ite_false]

theorem literalExec_eq_fast {γ c u0 : Q} {k : Nat} (rules : List Rule) :
    ∀ {s1 s2 : List (Q × Q)} {d1 d2 : Q}, StackEq s1 s2 → Q.eq d1 d2 →
      match literalExec γ c k u0 s1 d1 rules, literalExecFast γ c k u0 s2 d2 rules with
      | some (s1', d1'), some (s2', d2') => StackEq s1' s2' ∧ Q.eq d1' d2'
      | none, none => True
      | _, _ => False := by
  induction rules with
  | nil => intro s1 s2 d1 d2 hs hd; exact ⟨hs, hd⟩
  | cons r rs ih =>
    intro s1 s2 d1 d2 hs hd
    unfold literalExec literalExecFast
    have hst := literalStep_eq_fast (γ := γ) (c := c) (k := k) (u0 := u0) (r := r) hs hd
    cases h1 : literalStep γ c k u0 s1 d1 r <;> cases h2 : literalStepFast γ c k u0 s2 d2 r <;>
      rw [h1, h2] at hst
    · trivial
    · exact False.elim hst
    · exact False.elim hst
    · exact ih hst.1 hst.2

theorem allStrictShrink_of_fast {γ c u0 : Q} {k : Nat} (rules : List Rule) :
    ∀ {s1 s2 : List (Q × Q)} {d1 d2 : Q}, StackEq s1 s2 → Q.eq d1 d2 →
      allStrictShrinkFastAux γ c k u0 s2 d2 rules = true →
      AllStrictShrinkAux γ c k u0 s1 d1 rules := by
  induction rules with
  | nil => intro _ _ _ _ _ _ _; trivial
  | cons r rs ih =>
    intro s1 s2 d1 d2 hs hd hfast
    have hst := literalStep_eq_fast (γ := γ) (c := c) (k := k) (u0 := u0) (r := r) hs hd
    cases r with
    | S σ =>
      unfold allStrictShrinkFastAux at hfast
      unfold AllStrictShrinkAux
      have hcond : Q.lt Q.zero σ ∧ Q.lt σ d2 := by
        cases hc : decide (Q.lt Q.zero σ ∧ Q.lt σ d2) with
        | false => rw [hc] at hfast; simp at hfast
        | true => exact of_decide_eq_true hc
      have hcond' : decide (Q.lt Q.zero σ ∧ Q.lt σ d2) = true := decide_eq_true hcond
      rw [hcond', Bool.true_and] at hfast
      refine ⟨hcond.1, Q.lt_of_eq_right hcond.2 hd.symm, ?_⟩
      cases h1 : literalStep γ c k u0 s1 d1 (Rule.S σ) <;>
        cases h2 : literalStepFast γ c k u0 s2 d2 (Rule.S σ) <;>
        rw [h1, h2] at hst
      · rw [h2] at hfast; cases hfast
      · exact False.elim hst
      · exact False.elim hst
      · rw [h2] at hfast; exact ih hst.1 hst.2 hfast
    | P j =>
      unfold allStrictShrinkFastAux at hfast
      unfold AllStrictShrinkAux
      cases h1 : literalStep γ c k u0 s1 d1 (Rule.P j) <;>
        cases h2 : literalStepFast γ c k u0 s2 d2 (Rule.P j) <;>
        rw [h1, h2] at hst
      · rw [h2] at hfast; cases hfast
      · exact False.elim hst
      · exact False.elim hst
      · rw [h2] at hfast; exact ih hst.1 hst.2 hfast

/-- Soundness bridge: any witness certified by `literalRunFast` + `allStrictShrinkFast`
    yields a genuine refutation in the unreduced textbook `literalRun` with `AllStrictShrink`. -/
theorem literalRunFast_sound {γ c d0 u0 d_fast : Q} {k : Nat} {rules : List Rule}
    (hrun : literalRunFast γ c k d0 u0 rules = some d_fast)
    (hlt : Q.lt d_fast Q.one)
    (hstr : allStrictShrinkFast γ c k d0 u0 rules = true) :
    (∃ d_final, literalRun γ c k d0 u0 rules = some d_final ∧ Q.lt d_final Q.one) ∧
    AllStrictShrink γ c k d0 u0 rules := by
  have hex := literalExec_eq_fast (γ := γ) (c := c) (k := k) (u0 := u0) rules
    StackEq.nil (Q.eq_refl d0)
  unfold literalRunFast at hrun
  unfold literalRun
  cases h1 : literalExec γ c k u0 [] d0 rules <;>
    cases h2 : literalExecFast γ c k u0 [] d0 rules <;>
    rw [h1, h2] at hex
  · rw [h2] at hrun; cases hrun
  · exact False.elim hex
  · exact False.elim hex
  · rename_i p1 p2
    rw [h2] at hrun
    cases p2 with
    | mk stk2 d2 =>
      cases stk2 with
      | nil =>
        injection hrun with hd2
        cases p1 with
        | mk stk1 d1 =>
          have hstk1 : StackEq stk1 [] := hex.1
          cases hstk1 with
          | nil =>
            refine ⟨⟨d1, rfl, Q.lt_of_eq_left hex.2 (hd2 ▸ hlt)⟩, ?_⟩
            exact allStrictShrink_of_fast rules StackEq.nil (Q.eq_refl d0) hstr
      | cons _ _ => cases hrun

/-- `Q.eq` congruence of `literalStep` (needed for chaining flattened proof trees). -/
theorem literalStep_eq {γ c u0 d1 d2 : Q} {k : Nat} {s1 s2 : List (Q × Q)} {r : Rule}
    (hs : StackEq s1 s2) (hd : Q.eq d1 d2) :
    match literalStep γ c k u0 s1 d1 r, literalStep γ c k u0 s2 d2 r with
    | some (s1', d1'), some (s2', d2') => StackEq s1' s2' ∧ Q.eq d1' d2'
    | none, none => True
    | _, _ => False := by
  cases r with
  | S σ =>
    simp only [literalStep]
    have hiff : (Q.lt Q.zero σ ∧ Q.le σ d1) ↔ (Q.lt Q.zero σ ∧ Q.le σ d2) :=
      ⟨fun ⟨h1, h2⟩ => ⟨h1, Q.le_of_eq_right h2 hd⟩,
       fun ⟨h1, h2⟩ => ⟨h1, Q.le_of_eq_right h2 hd.symm⟩⟩
    by_cases hcond : Q.lt Q.zero σ ∧ Q.le σ d1
    · have hcond2 : Q.lt Q.zero σ ∧ Q.le σ d2 := hiff.mp hcond
      simp only [hcond, hcond2, and_self, ite_true]
      have hw : Q.eq (Q.sub d1 (Q.mul (Q.sub Q.one γ) σ)) (Q.sub d2 (Q.mul (Q.sub Q.one γ) σ)) :=
        Q.sub_eq_sub hd (Q.eq_refl _)
      have hy2 : Q.eq (Q.max (topB s1 u0) (Q.mul γ σ)) (Q.max (topB s2 u0) (Q.mul γ σ)) :=
        Q.max_eq_max (stackEq_topB hs (Q.eq_refl u0)) (Q.eq_refl _)
      refine ⟨?_, Q.eq_refl σ⟩
      cases hs with
      | nil => exact StackEq.cons (Q.eq_refl _) hy2 (StackEq.cons hw (Q.max_eq_max (Q.eq_refl _) hw) StackEq.nil)
      | cons ha hb hr =>
        exact StackEq.cons (Q.eq_refl _) hy2 (StackEq.cons (Q.max_eq_max ha hw) (Q.max_eq_max hb hw) hr)
    · have hcond2 : ¬ (Q.lt Q.zero σ ∧ Q.le σ d2) := fun h => hcond (hiff.mpr h)
      simp only [hcond, hcond2, ite_false]
  | P j =>
    simp only [literalStep]
    have hlen := stackEq_length hs
    by_cases hcond : 1 ≤ j ∧ j ≤ k ∧ j ≤ s1.length
    · have hcond2 : 1 ≤ j ∧ j ≤ k ∧ j ≤ s2.length := by omega
      simp only [hcond, hcond2]
      refine ⟨stackEq_drop hs j, Q.mul_eq_mul (Q.eq_refl c) ?_⟩
      exact stackEq_popMax (Q.max_eq_max hd (stackEq_topB (stackEq_drop hs j) (Q.eq_refl u0)))
        (stackEq_take hs j)
    · have hcond2 : ¬ (1 ≤ j ∧ j ≤ k ∧ j ≤ s2.length) := by omega
      simp only [hcond, hcond2, ite_false]

theorem literalExec_eq {γ c u0 : Q} {k : Nat} (rules : List Rule) :
    ∀ {s1 s2 : List (Q × Q)} {d1 d2 : Q}, StackEq s1 s2 → Q.eq d1 d2 →
      match literalExec γ c k u0 s1 d1 rules, literalExec γ c k u0 s2 d2 rules with
      | some (s1', d1'), some (s2', d2') => StackEq s1' s2' ∧ Q.eq d1' d2'
      | none, none => True
      | _, _ => False := by
  induction rules with
  | nil => intro _ _ _ _ hs hd; exact ⟨hs, hd⟩
  | cons r rs ih =>
    intro s1 s2 d1 d2 hs hd
    unfold literalExec
    have hst := literalStep_eq (γ := γ) (c := c) (k := k) (u0 := u0) (r := r) hs hd
    cases h1 : literalStep γ c k u0 s1 d1 r <;> cases h2 : literalStep γ c k u0 s2 d2 r <;>
      rw [h1, h2] at hst
    · trivial
    · exact False.elim hst
    · exact False.elim hst
    · exact ih hst.1 hst.2

theorem literalExec_append {γ c u0 : Q} {k : Nat} (r1 r2 : List Rule) :
    ∀ {stk : List (Q × Q)} {d : Q},
      literalExec γ c k u0 stk d (r1 ++ r2) =
        match literalExec γ c k u0 stk d r1 with
        | none => none
        | some (stk', d') => literalExec γ c k u0 stk' d' r2 := by
  induction r1 with
  | nil => intro _ _; rfl
  | cons r rs ih =>
    intro stk d
    simp only [List.cons_append, literalExec]
    cases literalStep γ c k u0 stk d r with
    | none => rfl
    | some p => exact ih

/-- Maximum of `topB (rest.drop n) u0` and all `b`-exponents in `rest.take n`. -/
def restBMax (rest : List (Q × Q)) (n : Nat) (u0 : Q) : Q :=
  match n, rest with
  | 0, _ => topB rest u0
  | _ + 1, [] => u0
  | n' + 1, (_, b) :: tl => Q.max b (restBMax tl n' u0)

theorem popMax_acc_eq (acc1 acc2 : Q) (l : List (Q × Q)) :
    Q.eq (popMax (Q.max acc1 acc2) l) (Q.max acc1 (popMax acc2 l)) := by
  induction l generalizing acc1 acc2 with
  | nil => exact Q.eq_refl _
  | cons p rest ih =>
    unfold popMax
    have h1 : Q.eq (Q.max (Q.max (Q.max acc1 acc2) p.1) p.2)
                   (Q.max acc1 (Q.max (Q.max acc2 p.1) p.2)) :=
      Q.eq_trans (Q.max_eq_max (Q.max_assoc_eq acc1 acc2 p.1) (Q.eq_refl p.2))
                 (Q.max_assoc_eq acc1 (Q.max acc2 p.1) p.2)
    exact Q.eq_trans (stackEq_popMax h1 (stackEq_refl rest)) (ih acc1 _)

theorem popMax_valid_take_eq {u0 : Q} :
    ∀ (rest : List (Q × Q)) (n : Nat),
      StackValid rest →
      Q.eq (popMax (topB (rest.drop n) u0) (rest.take n)) (restBMax rest n u0)
  | [], 0, _ => Q.eq_refl u0
  | [], _ + 1, _ => Q.eq_refl u0
  | (_, _) :: _, 0, _ => Q.eq_refl _
  | (a, b) :: tl, n + 1, hval => by
    have hab : Q.le a b := (hval (a, b) (by simp)).2
    have htl : StackValid tl := fun q hq => hval q (List.mem_cons_of_mem _ hq)
    have ih := @popMax_valid_take_eq u0 tl n htl
    simp only [List.drop_succ_cons, List.take_succ_cons, popMax, restBMax]
    have hstep : Q.eq (Q.max (Q.max (topB (tl.drop n) u0) a) b) (Q.max b (topB (tl.drop n) u0)) := by
      apply Q.le_antisymm_eq
      · exact Q.max_le (Q.max_le (Q.le_max_right _ _) (Q.le_trans hab (Q.le_max_left _ _)))
                       (Q.le_max_left _ _)
      · exact Q.max_le (Q.le_max_right _ _)
                       (Q.le_trans (Q.le_max_left _ _) (Q.le_max_left _ _))
    exact Q.eq_trans (stackEq_popMax hstep (stackEq_refl _))
      (Q.eq_trans (popMax_acc_eq b (topB (tl.drop n) u0) (tl.take n))
                  (Q.max_eq_max (Q.eq_refl b) ih))

theorem popMax_valid_cons_eq {a b d u0 : Q} {rest : List (Q × Q)} {j : Nat}
    (hj : 1 ≤ j) (hval : StackValid ((a, b) :: rest)) :
    Q.eq (popMax (Q.max d (topB (((a, b) :: rest).drop j) u0)) (((a, b) :: rest).take j))
         (Q.max (Q.max d b) (restBMax rest (j - 1) u0)) := by
  cases j with
  | zero => omega
  | succ m =>
    have hab : Q.le a b := (hval (a, b) (by simp)).2
    have hrest : StackValid rest := fun q hq => hval q (List.mem_cons_of_mem _ hq)
    simp only [Nat.add_sub_cancel, List.drop_succ_cons, List.take_succ_cons, popMax]
    have hstep : Q.eq (Q.max (Q.max (Q.max d (topB (rest.drop m) u0)) a) b)
                      (Q.max (Q.max d b) (topB (rest.drop m) u0)) := by
      apply Q.le_antisymm_eq
      · exact Q.max_le
          (Q.max_le (Q.max_le (Q.le_trans (Q.le_max_left _ _) (Q.le_max_left _ _)) (Q.le_max_right _ _))
                    (Q.le_trans hab (Q.le_trans (Q.le_max_right _ _) (Q.le_max_left _ _))))
          (Q.le_trans (Q.le_max_right _ _) (Q.le_max_left _ _))
      · exact Q.max_le
          (Q.max_le (Q.le_trans (Q.le_max_left _ _) (Q.le_trans (Q.le_max_left _ _) (Q.le_max_left _ _)))
                    (Q.le_max_right _ _))
          (Q.le_trans (Q.le_max_right _ _) (Q.le_trans (Q.le_max_left _ _) (Q.le_max_left _ _)))
    exact Q.eq_trans (stackEq_popMax hstep (stackEq_refl _))
      (Q.eq_trans (popMax_acc_eq (Q.max d b) (topB (rest.drop m) u0) (rest.take m))
                  (Q.max_eq_max (Q.eq_refl _) (popMax_valid_take_eq rest m hrest)))

/-- 3-node proof-tree grammar (`pop`, `chain`, `join`, Paper 9 Section 3). -/
inductive ProofTree where
  | pop
  | chain (s : Q) (t1 t2 : ProofTree)
  | join  (s : Q) (t : ProofTree)

/-- Structural validity of a type-`j` proof tree (`1 ≤ j ≤ k`, `0 < s ≤ 1`, `join` needs `j < k`). -/
def ProofTree.Valid (k : Nat) : Nat → ProofTree → Prop
  | j, ProofTree.pop => 1 ≤ j ∧ j ≤ k
  | j, ProofTree.chain s t1 t2 =>
      1 ≤ j ∧ j ≤ k ∧ Q.lt Q.zero s ∧ Q.le s Q.one ∧
      ProofTree.Valid k 1 t1 ∧ ProofTree.Valid k j t2
  | j, ProofTree.join s t =>
      1 ≤ j ∧ j < k ∧ Q.lt Q.zero s ∧ Q.le s Q.one ∧
      ProofTree.Valid k (j + 1) t

/-- Exact rational tree evaluation `V_j(t; d, y)` (Paper 9 Section 3). -/
def evalTree (γ c : Q) : Nat → ProofTree → Q → Q → Q
  | _, ProofTree.pop, d, y => Q.mul c (Q.max d y)
  | j, ProofTree.chain s t1 t2, d, y =>
      let σ := Q.mul s d
      let w := Q.sub d (Q.mul (Q.sub Q.one γ) σ)
      let yh := Q.max y w
      let y2 := Q.max y (Q.mul γ σ)
      let d1 := Q.max (evalTree γ c 1 t1 σ y2) (Q.mul c yh)
      evalTree γ c j t2 d1 yh
  | j, ProofTree.join s t, d, y =>
      let σ := Q.mul s d
      let w := Q.sub d (Q.mul (Q.sub Q.one γ) σ)
      let yh := Q.max y w
      let y2 := Q.max y (Q.mul γ σ)
      Q.max (evalTree γ c (j + 1) t σ y2) (Q.mul c yh)

/-- Flatten a type-`j` proof tree into literal stack-machine rules (Paper 9 Section 3). -/
def flattenTree (γ c : Q) : Nat → ProofTree → Q → Q → List Rule
  | j, ProofTree.pop, _, _ => [Rule.P j]
  | j, ProofTree.chain s t1 t2, d, y =>
      let σ := Q.mul s d
      let w := Q.sub d (Q.mul (Q.sub Q.one γ) σ)
      let yh := Q.max y w
      let y2 := Q.max y (Q.mul γ σ)
      let d1 := Q.max (evalTree γ c 1 t1 σ y2) (Q.mul c yh)
      Rule.S σ :: (flattenTree γ c 1 t1 σ y2 ++ flattenTree γ c j t2 d1 yh)
  | j, ProofTree.join s t, d, y =>
      let σ := Q.mul s d
      let y2 := Q.max y (Q.mul γ σ)
      Rule.S σ :: flattenTree γ c (j + 1) t σ y2

theorem evalTree_nonneg {γ c : Q} (hc0 : Q.le Q.zero c) :
    ∀ {k j : Nat} {t : ProofTree} {d y : Q},
      ProofTree.Valid k j t → Q.le Q.zero d → Q.le Q.zero y → Q.le Q.zero (evalTree γ c j t d y) := by
  intro k j t
  induction t generalizing j with
  | pop =>
    intro d y _ hd _
    exact Q.mul_nonneg hc0 (Q.le_trans hd (Q.le_max_left d y))
  | chain s t1 t2 ih1 ih2 =>
    intro d y hv hd hy
    rcases hv with ⟨_, _, hs0, hs1, hv1, hv2⟩
    unfold evalTree
    have hσ0 : Q.le Q.zero (Q.mul s d) := Q.mul_nonneg (Q.le_of_lt hs0) hd
    have hyh0 : Q.le Q.zero (Q.max y (Q.sub d (Q.mul (Q.sub Q.one γ) (Q.mul s d)))) :=
      Q.le_trans hy (Q.le_max_left _ _)
    have hy20 : Q.le Q.zero (Q.max y (Q.mul γ (Q.mul s d))) :=
      Q.le_trans hy (Q.le_max_left _ _)
    have hd1 : Q.le Q.zero (Q.max (evalTree γ c 1 t1 (Q.mul s d) (Q.max y (Q.mul γ (Q.mul s d))))
        (Q.mul c (Q.max y (Q.sub d (Q.mul (Q.sub Q.one γ) (Q.mul s d)))))) :=
      Q.le_trans (ih1 hv1 hσ0 hy20) (Q.le_max_left _ _)
    exact ih2 hv2 hd1 hyh0
  | join s t ih =>
    intro d y hv hd hy
    rcases hv with ⟨_, _, hs0, _, hvt⟩
    unfold evalTree
    have hσ0 : Q.le Q.zero (Q.mul s d) := Q.mul_nonneg (Q.le_of_lt hs0) hd
    have hy20 : Q.le Q.zero (Q.max y (Q.mul γ (Q.mul s d))) :=
      Q.le_trans hy (Q.le_max_left _ _)
    exact Q.le_trans (ih hvt hσ0 hy20) (Q.le_max_left _ _)

theorem evalTree_pos {γ c : Q} (hc0 : Q.lt Q.zero c) :
    ∀ {k j : Nat} {t : ProofTree} {d y : Q},
      ProofTree.Valid k j t → Q.lt Q.zero d → Q.le Q.zero y → Q.lt Q.zero (evalTree γ c j t d y) := by
  intro k j t
  induction t generalizing j with
  | pop =>
    intro d y _ hd _
    exact Q.mul_pos hc0 (Q.lt_of_lt_of_le hd (Q.le_max_left d y))
  | chain s t1 t2 ih1 ih2 =>
    intro d y hv hd hy
    rcases hv with ⟨_, _, hs0, _, hv1, hv2⟩
    unfold evalTree
    have hσ0 : Q.lt Q.zero (Q.mul s d) := Q.mul_pos hs0 hd
    have hyh0 : Q.le Q.zero (Q.max y (Q.sub d (Q.mul (Q.sub Q.one γ) (Q.mul s d)))) :=
      Q.le_trans hy (Q.le_max_left _ _)
    have hy20 : Q.le Q.zero (Q.max y (Q.mul γ (Q.mul s d))) :=
      Q.le_trans hy (Q.le_max_left _ _)
    have hd1 : Q.lt Q.zero (Q.max (evalTree γ c 1 t1 (Q.mul s d) (Q.max y (Q.mul γ (Q.mul s d))))
        (Q.mul c (Q.max y (Q.sub d (Q.mul (Q.sub Q.one γ) (Q.mul s d)))))) :=
      Q.lt_of_lt_of_le (ih1 hv1 hσ0 hy20) (Q.le_max_left _ _)
    exact ih2 hv2 hd1 hyh0
  | join s t ih =>
    intro d y hv hd hy
    rcases hv with ⟨_, _, hs0, _, hvt⟩
    unfold evalTree
    have hσ0 : Q.lt Q.zero (Q.mul s d) := Q.mul_pos hs0 hd
    have hy20 : Q.le Q.zero (Q.max y (Q.mul γ (Q.mul s d))) :=
      Q.le_trans hy (Q.le_max_left _ _)
    exact Q.lt_of_lt_of_le (ih hvt hσ0 hy20) (Q.le_max_left _ _)

theorem evalTree_mono {γ c : Q} (hγ0 : Q.le Q.zero γ) (hγ1 : Q.le γ Q.one) (hc0 : Q.le Q.zero c) :
    ∀ {k j : Nat} {t : ProofTree} {d1 d2 y1 y2 : Q},
      ProofTree.Valid k j t → Q.le d1 d2 → Q.le y1 y2 →
      Q.le (evalTree γ c j t d1 y1) (evalTree γ c j t d2 y2) := by
  intro k j t
  induction t generalizing j with
  | pop =>
    intro d1 d2 y1 y2 _ hd hy
    exact Q.mul_le_mul_of_nonneg_left hc0 (Q.max_le_max hd hy)
  | chain s t1 t2 ih1 ih2 =>
    intro d1 d2 y1 y2 hv hd hy
    rcases hv with ⟨_, _, hs0, hs1, hv1, hv2⟩
    unfold evalTree
    have hσ : Q.le (Q.mul s d1) (Q.mul s d2) := Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hs0) hd
    have hw_coeff : Q.le Q.zero (Q.sub Q.one (Q.mul (Q.sub Q.one γ) s)) := by
      have h1 : Q.le (Q.mul (Q.sub Q.one γ) s) (Q.mul Q.one Q.one) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.sub_nonneg_of_le hγ1) hs1)
          (Q.mul_le_mul_of_nonneg_right (by unfold Q.le Q.zero Q.one; simp)
            (Q.le_of_eq_right (Q.sub_le_sub (Q.le_refl Q.one) hγ0)
              (by unfold Q.eq Q.sub Q.one Q.zero; simp)))
      exact Q.sub_nonneg_of_le (Q.le_of_eq_right h1 (Q.one_mul_eq Q.one))
    have hw_eq : ∀ d : Q, Q.eq (Q.sub d (Q.mul (Q.sub Q.one γ) (Q.mul s d)))
                               (Q.mul (Q.sub Q.one (Q.mul (Q.sub Q.one γ) s)) d) := by
      intro d; unfold Q.eq Q.sub Q.mul Q.one; dsimp only
      have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
      simp only [hcm]; grind
    have hw : Q.le (Q.sub d1 (Q.mul (Q.sub Q.one γ) (Q.mul s d1)))
                   (Q.sub d2 (Q.mul (Q.sub Q.one γ) (Q.mul s d2))) :=
      Q.le_of_eq_left (hw_eq d1) (Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_left hw_coeff hd) (Q.eq_symm (hw_eq d2)))
    have hyh := Q.max_le_max hy hw
    have hy2 := Q.max_le_max hy (Q.mul_le_mul_of_nonneg_left hγ0 hσ)
    have hd1 := Q.max_le_max (ih1 hv1 hσ hy2) (Q.mul_le_mul_of_nonneg_left hc0 hyh)
    exact ih2 hv2 hd1 hyh
  | join s t ih =>
    intro d1 d2 y1 y2 hv hd hy
    rcases hv with ⟨_, _, hs0, hs1, hvt⟩
    unfold evalTree
    have hσ : Q.le (Q.mul s d1) (Q.mul s d2) := Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hs0) hd
    have hw_coeff : Q.le Q.zero (Q.sub Q.one (Q.mul (Q.sub Q.one γ) s)) := by
      have h1 : Q.le (Q.mul (Q.sub Q.one γ) s) (Q.mul Q.one Q.one) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.sub_nonneg_of_le hγ1) hs1)
          (Q.mul_le_mul_of_nonneg_right (by unfold Q.le Q.zero Q.one; simp)
            (Q.le_of_eq_right (Q.sub_le_sub (Q.le_refl Q.one) hγ0)
              (by unfold Q.eq Q.sub Q.one Q.zero; simp)))
      exact Q.sub_nonneg_of_le (Q.le_of_eq_right h1 (Q.one_mul_eq Q.one))
    have hw_eq : ∀ d : Q, Q.eq (Q.sub d (Q.mul (Q.sub Q.one γ) (Q.mul s d)))
                               (Q.mul (Q.sub Q.one (Q.mul (Q.sub Q.one γ) s)) d) := by
      intro d; unfold Q.eq Q.sub Q.mul Q.one; dsimp only
      have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
      simp only [hcm]; grind
    have hw := Q.le_of_eq_left (hw_eq d1)
      (Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_left hw_coeff hd) (Q.eq_symm (hw_eq d2)))
    have hyh := Q.max_le_max hy hw
    have hy2 := Q.max_le_max hy (Q.mul_le_mul_of_nonneg_left hγ0 hσ)
    exact Q.max_le_max (ih hvt hσ hy2) (Q.mul_le_mul_of_nonneg_left hc0 hyh)

/-- Core stack equivalence: flattening ANY valid type-`j` proof tree `t`
    and executing it on any stack `Q.eq`-equivalent to `((a, y) :: rest, d)` produces
    `(stk_out, d_out)` with `StackEq stk_out (rest.drop (j - 1))` and
    `d_out = max(V_j(t; d, y), c * restBMax rest (j - 1) u0)`. -/
theorem literalExec_flattenTree {γ c u0 : Q} {k : Nat}
    (hγ0 : Q.le Q.zero γ) (hγ1 : Q.le γ Q.one) (hc0 : Q.lt Q.zero c) (hu0 : Q.le Q.zero u0) :
    ∀ {j : Nat} {t : ProofTree} {a y d d_run : Q} {stk rest : List (Q × Q)},
      ProofTree.Valid k j t →
      StackValid ((a, y) :: rest) →
      StackEq stk ((a, y) :: rest) →
      Q.eq d_run d →
      j ≤ 1 + rest.length →
      Q.lt Q.zero d →
      ∃ stk_out d_out,
        literalExec γ c k u0 stk d_run (flattenTree γ c j t d y) = some (stk_out, d_out) ∧
        StackEq stk_out (rest.drop (j - 1)) ∧
        Q.eq d_out (Q.max (evalTree γ c j t d y) (Q.mul c (restBMax rest (j - 1) u0))) := by
  intro j t
  induction t generalizing j with
  | pop =>
    intro a y d d_run stk rest hv hstk hseq hd_eq hlen _
    rcases hv with ⟨hj1, hjk⟩
    have hdrop : ((a, y) :: rest).drop j = rest.drop (j - 1) := by
      cases j with | zero => omega | succ m => simp
    have hcond_r : 1 ≤ j ∧ j ≤ k ∧ j ≤ ((a, y) :: rest).length := by simp; omega
    have hstep_r : literalStep γ c k u0 ((a, y) :: rest) d (Rule.P j) =
        some (rest.drop (j - 1),
              Q.mul c (popMax (Q.max d (topB (rest.drop (j - 1)) u0)) (((a, y) :: rest).take j))) := by
      simp only [literalStep, hcond_r, and_self, ite_true, hdrop]
    have hcong := literalStep_eq (γ := γ) (c := c) (k := k) (u0 := u0) (r := Rule.P j) hseq hd_eq
    rw [hstep_r] at hcong
    cases hst : literalStep γ c k u0 stk d_run (Rule.P j) with
    | none => rw [hst] at hcong; exact False.elim hcong
    | some p =>
      rw [hst] at hcong
      simp only [flattenTree, literalExec, hst]
      have hpm := popMax_valid_cons_eq (d := d) (u0 := u0) hj1 hstk
      rw [hdrop] at hpm
      refine ⟨p.1, p.2, rfl, hcong.1, ?_⟩
      exact Q.eq_trans hcong.2 (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl c) hpm)
        (Q.mul_max_of_nonneg_eq (Q.le_of_lt hc0) (Q.max d y) (restBMax rest (j - 1) u0)))
  | chain s t1 t2 ih1 ih2 =>
    intro a y d d_run stk rest hv hstk hseq hd_eq hlen hd
    rcases hv with ⟨hj1, hjk, hs0, hs1, hv1, hv2⟩
    let σ := Q.mul s d
    let w := Q.sub d (Q.mul (Q.sub Q.one γ) σ)
    let yh := Q.max y w
    let y2 := Q.max y (Q.mul γ σ)
    let d1 := Q.max (evalTree γ c 1 t1 σ y2) (Q.mul c yh)
    have hσ_pos : Q.lt Q.zero σ := Q.mul_pos hs0 hd
    have hσ_le : Q.le σ d :=
      Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_right (Q.le_of_lt hd) hs1) (Q.one_mul_eq d)
    have hstep_r : literalStep γ c k u0 ((a, y) :: rest) d (Rule.S σ) =
        some ((Q.zero, y2) :: (Q.max a w, yh) :: rest, σ) := by
      simp only [literalStep, hσ_pos, hσ_le, and_self, ite_true, topB]; rfl
    have hcong := literalStep_eq (γ := γ) (c := c) (k := k) (u0 := u0) (r := Rule.S σ) hseq hd_eq
    rw [hstep_r] at hcong
    cases hst : literalStep γ c k u0 stk d_run (Rule.S σ) with
    | none => rw [hst] at hcong; exact False.elim hcong
    | some p1 =>
      rw [hst] at hcong
      have ⟨hstk1, _⟩ := stackValid_step hγ0 hγ1 (Q.le_of_lt hc0) hu0 (Q.le_of_lt hd) hstk hstep_r
      have hstk2 : StackValid ((Q.max a w, yh) :: rest) := fun q hq => hstk1 q (List.mem_cons_of_mem _ hq)
      have ⟨stk1, d1', hex1, hseq1, heq1⟩ := ih1 hv1 hstk1 hcong.1 hcong.2 (by simp) hσ_pos
      simp only [Nat.sub_self, List.drop_zero, restBMax, topB] at hseq1 heq1
      have hy0 : Q.le Q.zero y := Q.le_trans (hstk (a, y) (by simp)).1 (hstk (a, y) (by simp)).2
      have hd1_pos : Q.lt Q.zero d1 :=
        Q.lt_of_lt_of_le (evalTree_pos hc0 hv1 hσ_pos (Q.le_trans hy0 (Q.le_max_left _ _)))
          (Q.le_max_left _ _)
      have ⟨stk2, d2', hex2, hseq2, heq2⟩ := ih2 hv2 hstk2 hseq1 heq1 hlen hd1_pos
      refine ⟨stk2, d2', ?_, hseq2, heq2⟩
      simp only [flattenTree, literalExec]
      change (match literalStep γ c k u0 stk d_run (Rule.S σ) with
        | none => none
        | some (stk', d') => literalExec γ c k u0 stk' d'
            (flattenTree γ c 1 t1 σ y2 ++ flattenTree γ c j t2 d1 yh)) = some (stk2, d2')
      rw [hst]; dsimp only; rw [literalExec_append, hex1]; dsimp only; exact hex2
  | join s t ih =>
    intro a y d d_run stk rest hv hstk hseq hd_eq hlen hd
    rcases hv with ⟨hj1, hjk, hs0, hs1, hvt⟩
    let σ := Q.mul s d
    let w := Q.sub d (Q.mul (Q.sub Q.one γ) σ)
    let yh := Q.max y w
    let y2 := Q.max y (Q.mul γ σ)
    have hσ_pos : Q.lt Q.zero σ := Q.mul_pos hs0 hd
    have hσ_le : Q.le σ d :=
      Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_right (Q.le_of_lt hd) hs1) (Q.one_mul_eq d)
    have hstep_r : literalStep γ c k u0 ((a, y) :: rest) d (Rule.S σ) =
        some ((Q.zero, y2) :: (Q.max a w, yh) :: rest, σ) := by
      simp only [literalStep, hσ_pos, hσ_le, and_self, ite_true, topB]; rfl
    have hcong := literalStep_eq (γ := γ) (c := c) (k := k) (u0 := u0) (r := Rule.S σ) hseq hd_eq
    rw [hstep_r] at hcong
    cases hst : literalStep γ c k u0 stk d_run (Rule.S σ) with
    | none => rw [hst] at hcong; exact False.elim hcong
    | some p1 =>
      rw [hst] at hcong
      have ⟨hstk1, _⟩ := stackValid_step hγ0 hγ1 (Q.le_of_lt hc0) hu0 (Q.le_of_lt hd) hstk hstep_r
      have hlen' : j + 1 ≤ 1 + ((Q.max a w, yh) :: rest).length := by simp; omega
      have ⟨stk2, d2', hex2, hseq2, heq2⟩ := ih hvt hstk1 hcong.1 hcong.2 hlen' hσ_pos
      have hdrop' : ((Q.max a w, yh) :: rest).drop (j + 1 - 1) = rest.drop (j - 1) := by
        cases j with | zero => omega | succ m => simp
      have hrbm : restBMax ((Q.max a w, yh) :: rest) (j + 1 - 1) u0 =
                  Q.max yh (restBMax rest (j - 1) u0) := by
        cases j with | zero => omega | succ m => rfl
      rw [hdrop'] at hseq2
      rw [hrbm] at heq2
      refine ⟨stk2, d2', ?_, hseq2, ?_⟩
      · simp only [flattenTree, literalExec]
        change (match literalStep γ c k u0 stk d_run (Rule.S σ) with
          | none => none
          | some (stk', d') => literalExec γ c k u0 stk' d' (flattenTree γ c (j + 1) t σ y2)) = some (stk2, d2')
        rw [hst]; dsimp only; exact hex2
      · have hdist := Q.mul_max_of_nonneg_eq (Q.le_of_lt hc0) yh (restBMax rest (j - 1) u0)
        have hassoc := Q.max_assoc_eq (evalTree γ c (j + 1) t σ y2) (Q.mul c yh)
          (Q.mul c (restBMax rest (j - 1) u0))
        exact Q.eq_trans heq2 (Q.eq_trans (Q.max_eq_max (Q.eq_refl _) hdist) (Q.eq_symm hassoc))

/-- Root equivalence (Paper 9 Section 3): for ANY valid non-pop proof tree `t` (`chain` or `join`)
    at `j = 1` and `d > 0`, running the literal stack machine from `([], d)` with `u0 = 0`
    on `flattenTree γ c 1 t d 0` terminates with empty stack and exact value `evalTree γ c 1 t d 0`. -/
theorem literalRun_flattenTree_root {γ c d : Q} {k : Nat} {t : ProofTree}
    (hγ0 : Q.le Q.zero γ) (hγ1 : Q.le γ Q.one) (hc0 : Q.lt Q.zero c)
    (hd : Q.lt Q.zero d) (hv : ProofTree.Valid k 1 t) (hne : t ≠ ProofTree.pop) :
    ∃ d_out,
      literalRun γ c k d Q.zero (flattenTree γ c 1 t d Q.zero) = some d_out ∧
      Q.eq d_out (evalTree γ c 1 t d Q.zero) := by
  cases t with
  | pop => exact False.elim (hne rfl)
  | chain s t1 t2 =>
    rcases hv with ⟨_, h1k, hs0, hs1, hv1, hv2⟩
    let σ := Q.mul s d
    let w := Q.sub d (Q.mul (Q.sub Q.one γ) σ)
    let yh := Q.max Q.zero w
    let y2 := Q.max Q.zero (Q.mul γ σ)
    let d1 := Q.max (evalTree γ c 1 t1 σ y2) (Q.mul c yh)
    have hσ_pos : Q.lt Q.zero σ := Q.mul_pos hs0 hd
    have hσ_le : Q.le σ d :=
      Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_right (Q.le_of_lt hd) hs1) (Q.one_mul_eq d)
    have hstep0 : literalStep γ c k Q.zero [] d (Rule.S σ) =
        some ((Q.zero, y2) :: [(w, yh)], σ) := by
      simp only [literalStep, hσ_pos, hσ_le, and_self, ite_true, topB]; rfl
    have hstk0 : StackValid [] := fun _ h => by cases h
    have ⟨hstk1, _⟩ := stackValid_step hγ0 hγ1 (Q.le_of_lt hc0) (Q.le_refl Q.zero) (Q.le_of_lt hd) hstk0 hstep0
    have hstk2 : StackValid [(w, yh)] := fun q hq => hstk1 q (List.mem_cons_of_mem _ hq)
    have ⟨stk1, d1', hex1, hseq1, heq1⟩ :=
      literalExec_flattenTree hγ0 hγ1 hc0 (Q.le_refl Q.zero) hv1 hstk1 (stackEq_refl _) (Q.eq_refl σ) (by simp) hσ_pos
    simp only [Nat.sub_self, List.drop_zero, restBMax, topB] at hseq1 heq1
    have hd1_pos : Q.lt Q.zero d1 :=
      Q.lt_of_lt_of_le (evalTree_pos hc0 hv1 hσ_pos (Q.le_max_left _ _)) (Q.le_max_left _ _)
    have ⟨stk2, d2', hex2, hseq2, heq2⟩ :=
      literalExec_flattenTree hγ0 hγ1 hc0 (Q.le_refl Q.zero) hv2 hstk2 hseq1 heq1 (by simp) hd1_pos
    simp only [Nat.sub_self, List.drop_zero, restBMax, topB] at hseq2 heq2
    cases hseq2 with
    | nil =>
      refine ⟨d2', ?_, ?_⟩
      · unfold literalRun
        change (match literalExec γ c k Q.zero [] d
            (Rule.S σ :: (flattenTree γ c 1 t1 σ y2 ++ flattenTree γ c 1 t2 d1 yh)) with
          | some ([], d') => some d' | _ => none) = some d2'
        unfold literalExec; rw [hstep0]; dsimp only; rw [literalExec_append, hex1]; dsimp only; rw [hex2]
      · have hpos2 : Q.le Q.zero (evalTree γ c 1 t2 d1 yh) :=
          evalTree_nonneg (Q.le_of_lt hc0) hv2 (Q.le_of_lt hd1_pos) (Q.le_max_left _ _)
        have hcz : Q.eq (Q.mul c Q.zero) Q.zero := Q.mul_zero_eq c
        have hmax0 : Q.eq (Q.max (evalTree γ c 1 t2 d1 yh) (Q.mul c Q.zero)) (evalTree γ c 1 t2 d1 yh) :=
          Q.le_antisymm_eq (Q.max_le (Q.le_refl _) (Q.le_of_eq_left hcz hpos2)) (Q.le_max_left _ _)
        exact Q.eq_trans heq2 hmax0
  | join s t' =>
    rcases hv with ⟨_, h1k, hs0, hs1, hvt⟩
    let σ := Q.mul s d
    let w := Q.sub d (Q.mul (Q.sub Q.one γ) σ)
    let yh := Q.max Q.zero w
    let y2 := Q.max Q.zero (Q.mul γ σ)
    have hσ_pos : Q.lt Q.zero σ := Q.mul_pos hs0 hd
    have hσ_le : Q.le σ d :=
      Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_right (Q.le_of_lt hd) hs1) (Q.one_mul_eq d)
    have hstep0 : literalStep γ c k Q.zero [] d (Rule.S σ) =
        some ((Q.zero, y2) :: [(w, yh)], σ) := by
      simp only [literalStep, hσ_pos, hσ_le, and_self, ite_true, topB]; rfl
    have hstk0 : StackValid [] := fun _ h => by cases h
    have ⟨hstk1, _⟩ := stackValid_step hγ0 hγ1 (Q.le_of_lt hc0) (Q.le_refl Q.zero) (Q.le_of_lt hd) hstk0 hstep0
    have ⟨stk2, d2', hex2, hseq2, heq2⟩ :=
      literalExec_flattenTree hγ0 hγ1 hc0 (Q.le_refl Q.zero) hvt hstk1 (stackEq_refl _) (Q.eq_refl σ) (by simp) hσ_pos
    simp only [Nat.add_sub_cancel, List.drop_succ_cons, List.drop_zero, restBMax, topB] at hseq2 heq2
    cases hseq2 with
    | nil =>
      refine ⟨d2', ?_, ?_⟩
      · unfold literalRun
        change (match literalExec γ c k Q.zero [] d (Rule.S σ :: flattenTree γ c 2 t' σ y2) with
          | some ([], d') => some d' | _ => none) = some d2'
        unfold literalExec; rw [hstep0]; dsimp only; rw [hex2]
      · have hyh0 : Q.le Q.zero yh := Q.le_max_left _ _
        have hmax_yh : Q.eq (Q.max yh Q.zero) yh :=
          Q.le_antisymm_eq (Q.max_le (Q.le_refl _) hyh0) (Q.le_max_left _ _)
        exact Q.eq_trans heq2 (Q.max_eq_max (Q.eq_refl _) (Q.mul_eq_mul (Q.eq_refl c) hmax_yh))

/-- Exact Bellman step operator `T(Ψ)_j(d, y)` at region exponent `σ` (1-indexed `1 ≤ j ≤ k`). -/
def T_step (γ c : Q) (k : Nat) (Ψ : Nat → Q → Q → Q) (j : Nat) (d y σ : Q) : Q :=
  let w := Q.sub d (Q.mul (Q.sub Q.one γ) σ)
  let yh := Q.max y w
  let y2 := Q.max y (Q.mul γ σ)
  let d1 := Q.max (Ψ 1 σ y2) (Q.mul c yh)
  let ch := Ψ j d1 yh
  if j < k then
    Q.min ch (Q.max (Ψ (j + 1) σ y2) (Q.mul c yh))
  else
    ch

/-- Monotonicity predicate on `(d, y) ≥ (0, 0)` for a family `Ψ : Nat → Q → Q → Q`. -/
def FamilyMono (k : Nat) (Ψ : Nat → Q → Q → Q) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k →
    ∀ d1 d2 y1 y2, Q.le Q.zero d1 → Q.le Q.zero y1 → Q.le d1 d2 → Q.le y1 y2 →
      Q.le (Ψ j d1 y1) (Ψ j d2 y2)

/-- Nonnegativity of `Ψ` on `(d, y) ≥ (0, 0)`. -/
def FamilyNonneg (k : Nat) (Ψ : Nat → Q → Q → Q) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → ∀ d y, Q.le Q.zero d → Q.le Q.zero y → Q.le Q.zero (Ψ j d y)

/-- Monotonicity of the Bellman operator `T` over all exact rationals (Paper 9 Section 3). -/
theorem T_step_mono {γ c : Q} {k : Nat} {Ψ1 Ψ2 : Nat → Q → Q → Q}
    (hnn1 : FamilyNonneg k Ψ1) (hmono2 : FamilyMono k Ψ2)
    (hle : ∀ j, 1 ≤ j → j ≤ k → ∀ d y, Q.le Q.zero d → Q.le Q.zero y → Q.le (Ψ1 j d y) (Ψ2 j d y))
    {j : Nat} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    {d y σ : Q} (hy0 : Q.le Q.zero y) (hσ0 : Q.lt Q.zero σ) :
    Q.le (T_step γ c k Ψ1 j d y σ) (T_step γ c k Ψ2 j d y σ) := by
  unfold T_step
  have hσnn : Q.le Q.zero σ := Q.le_of_lt hσ0
  have hyh0 : Q.le Q.zero (Q.max y (Q.sub d (Q.mul (Q.sub Q.one γ) σ))) := Q.le_trans hy0 (Q.le_max_left _ _)
  have hy20 : Q.le Q.zero (Q.max y (Q.mul γ σ)) := Q.le_trans hy0 (Q.le_max_left _ _)
  have h1k : 1 ≤ k := by omega
  have hΨ1_nn : Q.le Q.zero (Ψ1 1 σ (Q.max y (Q.mul γ σ))) := hnn1 1 (Nat.le_refl 1) h1k σ _ hσnn hy20
  have hd1_nn : Q.le Q.zero (Q.max (Ψ1 1 σ (Q.max y (Q.mul γ σ)))
      (Q.mul c (Q.max y (Q.sub d (Q.mul (Q.sub Q.one γ) σ))))) :=
    Q.le_trans hΨ1_nn (Q.le_max_left _ _)
  have hd1_le : Q.le (Q.max (Ψ1 1 σ (Q.max y (Q.mul γ σ)))
        (Q.mul c (Q.max y (Q.sub d (Q.mul (Q.sub Q.one γ) σ)))))
      (Q.max (Ψ2 1 σ (Q.max y (Q.mul γ σ)))
        (Q.mul c (Q.max y (Q.sub d (Q.mul (Q.sub Q.one γ) σ))))) :=
    Q.max_le_max (hle 1 (Nat.le_refl 1) h1k σ _ hσnn hy20) (Q.le_refl _)
  have hch : Q.le (Ψ1 j (Q.max (Ψ1 1 σ (Q.max y (Q.mul γ σ)))
        (Q.mul c (Q.max y (Q.sub d (Q.mul (Q.sub Q.one γ) σ)))))
        (Q.max y (Q.sub d (Q.mul (Q.sub Q.one γ) σ))))
      (Ψ2 j (Q.max (Ψ2 1 σ (Q.max y (Q.mul γ σ)))
        (Q.mul c (Q.max y (Q.sub d (Q.mul (Q.sub Q.one γ) σ)))))
        (Q.max y (Q.sub d (Q.mul (Q.sub Q.one γ) σ)))) :=
    Q.le_trans (hle j hj1 hjk _ _ hd1_nn hyh0)
      (hmono2 j hj1 hjk _ _ _ _ hd1_nn hyh0 hd1_le (Q.le_refl _))
  split
  · rename_i hlt
    exact Q.min_le_min hch (Q.max_le_max (hle (j + 1) (by omega) (by omega) σ _ hσnn hy20) (Q.le_refl _))
  · exact hch

/-- **Flagship Theorem 1 (Paper 9 Section 3):**
    Bundles:
      (1) Exact strict split-shrinkage equivalence (`γσ < w ↔ σ < d`),
      (2) Stack invariant preservation (`0 ≤ a_i ≤ b_i`),
      (3) Exact 3-node proof-tree to literal stack-machine equivalence at the root,
      (4) Monotonicity of the Bellman operator `T` over exact rationals. -/
theorem thm_tree_stack_equivalence_and_T_mono :
    (∀ γ d σ : Q, Q.lt (Q.mul γ σ) (Q.sub d (Q.mul (Q.sub Q.one γ) σ)) ↔ Q.lt σ d) ∧
    (∀ γ c u0 d : Q, ∀ k : Nat, ∀ stk stk' : List (Q × Q), ∀ d' : Q, ∀ r : Rule,
      Q.le Q.zero γ → Q.le γ Q.one → Q.le Q.zero c → Q.le Q.zero u0 → Q.le Q.zero d →
      StackValid stk → literalStep γ c k u0 stk d r = some (stk', d') →
      StackValid stk' ∧ Q.le Q.zero d') ∧
    (∀ γ c d : Q, ∀ k : Nat, ∀ t : ProofTree,
      Q.le Q.zero γ → Q.le γ Q.one → Q.lt Q.zero c → Q.lt Q.zero d →
      ProofTree.Valid k 1 t → t ≠ ProofTree.pop →
      ∃ d_out, literalRun γ c k d Q.zero (flattenTree γ c 1 t d Q.zero) = some d_out ∧
        Q.eq d_out (evalTree γ c 1 t d Q.zero)) ∧
    (∀ γ c : Q, ∀ k : Nat, ∀ Ψ1 Ψ2 : Nat → Q → Q → Q,
      FamilyNonneg k Ψ1 → FamilyMono k Ψ2 →
      (∀ j, 1 ≤ j → j ≤ k → ∀ d y, Q.le Q.zero d → Q.le Q.zero y → Q.le (Ψ1 j d y) (Ψ2 j d y)) →
      ∀ j, 1 ≤ j → j ≤ k → ∀ d y σ, Q.le Q.zero y → Q.lt Q.zero σ →
        Q.le (T_step γ c k Ψ1 j d y σ) (T_step γ c k Ψ2 j d y σ)) :=
  ⟨strict_shrinkage_iff_gamma_lt_w,
   fun _ _ _ _ _ _ _ _ _ hγ0 hγ1 hc0 hu0 hd0 hs hst => stackValid_step hγ0 hγ1 hc0 hu0 hd0 hs hst,
   fun _ _ _ _ _ hγ0 hγ1 hc0 hd hv hne => literalRun_flattenTree_root hγ0 hγ1 hc0 hd hv hne,
   fun _ _ _ _ _ hnn1 hmono2 hle _ hj1 hjk _ _ _ hy0 hσ0 =>
     T_step_mono hnn1 hmono2 hle hj1 hjk hy0 hσ0⟩

-- ============================================================================
-- Section 2B: Direct Stack-Machine Monotone-Invariant Soundness (`liftK`)
-- ============================================================================

/-- Minimum of `f 1, f 2, ..., f m` for `m ≥ 1`. -/
def minRange (f : Nat → Q) : Nat → Q
  | 0 => f 1
  | 1 => f 1
  | m + 1 => Q.min (minRange f m) (f (m + 1))

theorem minRange_le (f : Nat → Q) :
    ∀ {m r : Nat}, 1 ≤ r → r ≤ m → Q.le (minRange f m) (f r)
  | 0, _, hr1, hrm => by omega
  | 1, r, hr1, hrm => by
    have hr : r = 1 := by omega
    subst hr; exact Q.le_refl _
  | m + 2, r, hr1, hrm => by
    unfold minRange
    by_cases hlast : r = m + 2
    · subst hlast; exact Q.min_le_right _ _
    · exact Q.le_trans (Q.min_le_left _ _) (minRange_le f hr1 (by omega))

theorem le_minRange (f : Nat → Q) {x : Q} :
    ∀ {m : Nat}, 1 ≤ m → (∀ r, 1 ≤ r → r ≤ m → Q.le x (f r)) → Q.le x (minRange f m)
  | 0, hm, _ => by omega
  | 1, _, h => h 1 (Nat.le_refl 1) (Nat.le_refl 1)
  | m + 2, _, h =>
    Q.le_min (le_minRange f (by omega) (fun r hr1 hrm => h r hr1 (by omega)))
             (h (m + 2) (by omega) (Nat.le_refl _))

theorem minRange_mono {f g : Nat → Q} {m : Nat} (hm : 1 ≤ m)
    (h : ∀ r, 1 ≤ r → r ≤ m → Q.le (f r) (g r)) : Q.le (minRange f m) (minRange g m) :=
  le_minRange g hm (fun r hr1 hrm => Q.le_trans (minRange_le f hr1 hrm) (h r hr1 hrm))

/-- Stack-continuation potential lifting a pre-fixed point family `Ψ` directly onto
    arbitrary stack-machine states `(stk, d)` for any `k ≥ 1`. -/
def liftK (c : Q) (k : Nat) (Ψ : Nat → Q → Q → Q) (u0 : Q) : List (Q × Q) → Q → Q
  | [], d => d
  | (_, b) :: rest, d =>
      let m := min k (1 + rest.length)
      minRange (fun j =>
        liftK c k Ψ u0 (rest.drop (j - 1))
          (Q.max (Ψ j d b) (Q.mul c (restBMax rest (j - 1) u0)))) m
termination_by stk _ => stk.length
decreasing_by
  simp only [List.length_cons, List.length_drop]; omega

theorem liftK_nil (c : Q) (k : Nat) (Ψ : Nat → Q → Q → Q) (u0 d : Q) :
    liftK c k Ψ u0 [] d = d := by
  unfold liftK; rfl

theorem liftK_cons (c : Q) (k : Nat) (Ψ : Nat → Q → Q → Q) (u0 a b d : Q) (rest : List (Q × Q)) :
    liftK c k Ψ u0 ((a, b) :: rest) d =
      minRange (fun j =>
        liftK c k Ψ u0 (rest.drop (j - 1))
          (Q.max (Ψ j d b) (Q.mul c (restBMax rest (j - 1) u0)))) (min k (1 + rest.length)) := by
  conv => lhs; unfold liftK

theorem liftK_mono_d {c u0 : Q} {k : Nat} {Ψ : Nat → Q → Q → Q}
    (hk : 1 ≤ k) (hnn : FamilyNonneg k Ψ) (hmono : FamilyMono k Ψ) :
    ∀ (n : Nat) (stk : List (Q × Q)), stk.length ≤ n → StackValid stk →
      ∀ {d1 d2 : Q}, Q.le Q.zero d1 → Q.le d1 d2 →
        Q.le (liftK c k Ψ u0 stk d1) (liftK c k Ψ u0 stk d2)
  | _, [], _, _, _, _, _, hd12 => by rw [liftK_nil, liftK_nil]; exact hd12
  | 0, _ :: _, hlen, _, _, _, _, _ => by simp at hlen
  | n + 1, (a, b) :: rest, hlen, hstk, d1, d2, hd1, hd12 => by
    rw [liftK_cons, liftK_cons]
    have hm : 1 ≤ min k (1 + rest.length) := by omega
    have hb0 : Q.le Q.zero b := Q.le_trans (hstk (a, b) (by simp)).1 (hstk (a, b) (by simp)).2
    apply minRange_mono hm
    intro j hj1 hjm
    have hjk : j ≤ k := by omega
    have hlen' : (rest.drop (j - 1)).length ≤ n := by
      simp only [List.length_cons] at hlen; simp only [List.length_drop]; omega
    have hstk' : StackValid (rest.drop (j - 1)) := fun q hq =>
      hstk q (List.mem_cons_of_mem _ (List.mem_of_mem_drop hq))
    have hΨnn : Q.le Q.zero (Ψ j d1 b) := hnn j hj1 hjk d1 b hd1 hb0
    have hΨle : Q.le (Ψ j d1 b) (Ψ j d2 b) := hmono j hj1 hjk d1 d2 b b hd1 hb0 hd12 (Q.le_refl b)
    exact liftK_mono_d hk hnn hmono n (rest.drop (j - 1)) hlen' hstk'
      (Q.le_trans hΨnn (Q.le_max_left _ _)) (Q.max_le_max hΨle (Q.le_refl _))

/-- Monotone-invariant pre-fixed point conditions on `Ψ : Nat → Q → Q → Q` over ALL exact rationals. -/
structure PreFixedPoint (γ c : Q) (k : Nat) (Ψ : Nat → Q → Q → Q) : Prop where
  hk      : 1 ≤ k
  nonneg  : FamilyNonneg k Ψ
  mono    : FamilyMono k Ψ
  le_cmax : ∀ j, 1 ≤ j → j ≤ k → ∀ d y, Q.le Q.zero d → Q.le Q.zero y →
              Q.le (Ψ j d y) (Q.mul c (Q.max d y))
  le_T    : ∀ j, 1 ≤ j → j ≤ k → ∀ d y σ, Q.le Q.zero d → Q.le Q.zero y →
              Q.lt Q.zero σ → Q.le σ d → Q.le (Ψ j d y) (T_step γ c k Ψ j d y σ)
  ge_id   : ∀ d, Q.le Q.zero d → Q.le d (Ψ 1 d Q.zero)

theorem liftK_step_ge {γ c d d' : Q} {k : Nat} {Ψ : Nat → Q → Q → Q}
    {stk stk' : List (Q × Q)} {r : Rule}
    (hc0 : Q.le Q.zero c)
    (hp : PreFixedPoint γ c k Ψ) (hs : StackValid stk) (hd0 : Q.le Q.zero d)
    (hstep : literalStep γ c k Q.zero stk d r = some (stk', d')) :
    (match stk with
     | [] => Q.le (Ψ 1 d Q.zero) (liftK c k Ψ Q.zero stk' d')
     | _ :: _ => Q.le (liftK c k Ψ Q.zero stk d) (liftK c k Ψ Q.zero stk' d')) := by
  have hmono_k : ∀ s, StackValid s → ∀ d1 d2, Q.le Q.zero d1 → Q.le d1 d2 →
      Q.le (liftK c k Ψ Q.zero s d1) (liftK c k Ψ Q.zero s d2) :=
    fun s hvs d1 d2 hd1 hd12 => liftK_mono_d hp.hk hp.nonneg hp.mono s.length s (Nat.le_refl _) hvs hd1 hd12
  cases r with
  | P rj =>
    simp only [literalStep] at hstep
    split at hstep
    · rename_i hcond
      injection hstep with hpair; injection hpair with hstk' hd'; subst hstk'; subst hd'
      cases stk with
      | nil => simp at hcond; omega
      | cons p rest =>
        cases p with
        | mk a b =>
          dsimp only
          have hdrop : ((a, b) :: rest).drop rj = rest.drop (rj - 1) := by
            cases rj with | zero => omega | succ m => simp
          have hpm := popMax_valid_cons_eq (d := d) (u0 := Q.zero) hcond.1 hs
          rw [hdrop] at hpm ⊢
          have hb0 : Q.le Q.zero b := Q.le_trans (hs (a, b) (by simp)).1 (hs (a, b) (by simp)).2
          have hrem_val : StackValid (rest.drop (rj - 1)) := fun q hq =>
            hs q (List.mem_cons_of_mem _ (List.mem_of_mem_drop hq))
          have hle_rhs : Q.le (Q.max (Ψ rj d b) (Q.mul c (restBMax rest (rj - 1) Q.zero)))
              (Q.mul c (popMax (Q.max d (topB (rest.drop (rj - 1)) Q.zero)) (((a, b) :: rest).take rj))) := by
            have h1 := Q.max_le_max (hp.le_cmax rj hcond.1 hcond.2.1 d b hd0 hb0)
              (Q.le_refl (Q.mul c (restBMax rest (rj - 1) Q.zero)))
            have h2 := Q.eq_trans (Q.eq_symm (Q.mul_max_of_nonneg_eq hc0 (Q.max d b) (restBMax rest (rj - 1) Q.zero)))
              (Q.mul_eq_mul (Q.eq_refl c) (Q.eq_symm hpm))
            exact Q.le_of_eq_right h1 h2
          rw [liftK_cons]
          have hr_le_m : rj ≤ min k (1 + rest.length) := by simp at hcond; omega
          have hΨnn : Q.le Q.zero (Ψ rj d b) := hp.nonneg rj hcond.1 hcond.2.1 d b hd0 hb0
          exact Q.le_trans (minRange_le _ hcond.1 hr_le_m)
            (hmono_k _ hrem_val _ _ (Q.le_trans hΨnn (Q.le_max_left _ _)) hle_rhs)
    · cases hstep
  | S σ =>
    simp only [literalStep] at hstep
    split at hstep
    · rename_i hcond
      injection hstep with hpair; injection hpair with hstk' hd'; subst hstk'; subst hd'
      let w := Q.sub d (Q.mul (Q.sub Q.one γ) σ)
      cases stk with
      | nil =>
        dsimp only [topB]
        let yh := Q.max Q.zero w
        let y2 := Q.max Q.zero (Q.mul γ σ)
        have hT := hp.le_T 1 (Nat.le_refl 1) hp.hk d Q.zero σ hd0 (Q.le_refl Q.zero) hcond.1 hcond.2
        unfold T_step at hT
        have hm2 : 1 ≤ min k (1 + [(w, yh)].length) := by simp; have := hp.hk; omega
        rw [liftK_cons]
        apply le_minRange _ hm2
        intro r hr1 hrm
        have hrm' : r = 1 ∨ (r = 2 ∧ 1 < k) := by simp at hrm; omega
        rcases hrm' with rfl | ⟨rfl, h1k⟩
        · simp only [Nat.sub_self, List.drop_zero, restBMax, topB]
          rw [liftK_cons]
          have hm1 : min k (1 + ([] : List (Q × Q)).length) = 1 := by simp; have := hp.hk; omega
          rw [hm1]; simp only [minRange, Nat.sub_self, List.drop_zero, restBMax, topB, liftK_nil]
          have hch : Q.le (Ψ 1 d Q.zero) (Ψ 1 (Q.max (Ψ 1 σ y2) (Q.mul c yh)) yh) := by
            by_cases h1k' : 1 < k
            · simp only [h1k', ite_true] at hT; exact Q.le_trans hT (Q.min_le_left _ _)
            · simp only [h1k', ite_false] at hT; exact hT
          exact Q.le_trans hch (Q.le_max_left _ _)
        · simp only [List.drop_succ_cons, List.drop_zero, restBMax, topB, liftK_nil]
          simp only [h1k, ite_true] at hT
          have hjn : Q.le (Ψ 1 d Q.zero) (Q.max (Ψ 2 σ y2) (Q.mul c yh)) :=
            Q.le_trans hT (Q.min_le_right _ _)
          have hmax_yh : Q.le yh (Q.max yh Q.zero) := Q.le_max_left _ _
          exact Q.le_trans hjn (Q.max_le_max (Q.le_refl _) (Q.mul_le_mul_of_nonneg_left hc0 hmax_yh))
      | cons p rest =>
        cases p with
        | mk a b =>
          dsimp only [topB]
          let yh := Q.max b w
          let y2 := Q.max b (Q.mul γ σ)
          have hb0 : Q.le Q.zero b := Q.le_trans (hs (a, b) (by simp)).1 (hs (a, b) (by simp)).2
          have hrest_val : StackValid rest := fun q hq => hs q (List.mem_cons_of_mem _ hq)
          have hm_new : 1 ≤ min k (1 + ((Q.max a w, yh) :: rest).length) := by
            have := hp.hk; omega
          conv => rhs; rw [liftK_cons]
          apply le_minRange _ hm_new
          intro r hr1 hrm
          cases r with
          | zero => omega
          | succ r' =>
            cases r' with
            | zero =>
              simp only [Nat.sub_self, List.drop_zero, restBMax, topB]
              rw [liftK_cons, liftK_cons]
              have hm_old : 1 ≤ min k (1 + rest.length) := by have := hp.hk; omega
              apply minRange_mono hm_old
              intro j hj1 hjm
              have hjk : j ≤ k := by omega
              have hT := hp.le_T j hj1 hjk d b σ hd0 hb0 hcond.1 hcond.2
              unfold T_step at hT
              have hch : Q.le (Ψ j d b) (Ψ j (Q.max (Ψ 1 σ y2) (Q.mul c yh)) yh) := by
                by_cases hjk' : j < k
                · simp only [hjk', ite_true] at hT; exact Q.le_trans hT (Q.min_le_left _ _)
                · simp only [hjk', ite_false] at hT; exact hT
              have hrem_val : StackValid (rest.drop (j - 1)) := fun q hq =>
                hrest_val q (List.mem_of_mem_drop hq)
              have hΨnn : Q.le Q.zero (Ψ j d b) := hp.nonneg j hj1 hjk d b hd0 hb0
              exact hmono_k _ hrem_val _ _ (Q.le_trans hΨnn (Q.le_max_left _ _))
                (Q.max_le_max hch (Q.le_refl _))
            | succ m =>
              let j := m + 1
              have hj1 : 1 ≤ j := by omega
              have hjk_lt : j < k := by simp only [List.length_cons] at hrm; omega
              have hjm : j ≤ min k (1 + rest.length) := by simp only [List.length_cons] at hrm; omega
              simp only [Nat.add_sub_cancel, List.drop_succ_cons, restBMax]
              have hT := hp.le_T j hj1 (by omega) d b σ hd0 hb0 hcond.1 hcond.2
              unfold T_step at hT; simp only [hjk_lt, ite_true] at hT
              have hjn : Q.le (Ψ j d b) (Q.max (Ψ (j + 1) σ y2) (Q.mul c yh)) :=
                Q.le_trans hT (Q.min_le_right _ _)
              have hrem_val : StackValid (rest.drop m) := fun q hq =>
                hrest_val q (List.mem_of_mem_drop hq)
              have hΨnn : Q.le Q.zero (Ψ j d b) := hp.nonneg j hj1 (by omega) d b hd0 hb0
              have hdist : Q.eq (Q.max (Ψ (j + 1) σ y2) (Q.mul c (Q.max yh (restBMax rest m Q.zero))))
                  (Q.max (Q.max (Ψ (j + 1) σ y2) (Q.mul c yh)) (Q.mul c (restBMax rest m Q.zero))) :=
                Q.eq_trans (Q.max_eq_max (Q.eq_refl _) (Q.mul_max_of_nonneg_eq hc0 yh _))
                  (Q.eq_symm (Q.max_assoc_eq _ _ _))
              conv => lhs; rw [liftK_cons]
              have hmin := minRange_le (fun jj => liftK c k Ψ Q.zero (rest.drop (jj - 1))
                (Q.max (Ψ jj d b) (Q.mul c (restBMax rest (jj - 1) Q.zero)))) hj1 hjm
              change Q.le _ (liftK c k Ψ Q.zero (rest.drop m)
                (Q.max (Ψ j d b) (Q.mul c (restBMax rest m Q.zero)))) at hmin
              exact Q.le_trans hmin
                (hmono_k _ hrem_val _ _ (Q.le_trans hΨnn (Q.le_max_left _ _))
                  (Q.le_of_eq_right (Q.max_le_max hjn (Q.le_refl _)) (Q.eq_symm hdist)))
    · cases hstep

theorem liftK_exec_ge {γ c : Q} {k : Nat} {Ψ : Nat → Q → Q → Q}
    (hγ0 : Q.le Q.zero γ) (hγ1 : Q.le γ Q.one) (hc0 : Q.le Q.zero c)
    (hp : PreFixedPoint γ c k Ψ) (rules : List Rule) :
    ∀ {stk stk_f : List (Q × Q)} {d d_f : Q},
      StackValid stk → Q.le Q.zero d →
      literalExec γ c k Q.zero stk d rules = some (stk_f, d_f) →
      Q.le (liftK c k Ψ Q.zero stk d) (liftK c k Ψ Q.zero stk_f d_f) := by
  induction rules with
  | nil =>
    intro stk stk_f d d_f _ _ hex
    injection hex with hpair; injection hpair with h1 h2; subst h1; subst h2
    exact Q.le_refl _
  | cons r rs ih =>
    intro stk stk_f d d_f hs hd0 hex
    unfold literalExec at hex
    cases hst : literalStep γ c k Q.zero stk d r with
    | none => rw [hst] at hex; cases hex
    | some p =>
      rw [hst] at hex
      have ⟨hs', hd'⟩ := stackValid_step hγ0 hγ1 hc0 (Q.le_refl Q.zero) hd0 hs hst
      have h1 := liftK_step_ge hc0 hp hs hd0 hst
      have hstep_le : Q.le (liftK c k Ψ Q.zero stk d) (liftK c k Ψ Q.zero p.1 p.2) := by
        cases stk with
        | nil => rw [liftK_nil]; exact Q.le_trans (hp.ge_id d hd0) h1
        | cons _ _ => exact h1
      exact Q.le_trans hstep_le (ih hs' hd' hex)

/-- **Direct Stack-Machine Monotone-Invariant Soundness Theorem (Paper 9 Section 3):**
    For ANY pre-fixed point `Ψ` satisfying `PreFixedPoint γ c k Ψ` and ANY stack-machine
    proof `rules : List Rule` of ARBITRARY length starting from `([], d0)` (`0 ≤ d0`) and
    terminating at `([], d_final)`:
      (1) `d0 ≤ d_final` (so NO proof of any length can achieve `d_final < d0`),
      (2) if `rules ≠ []`, then even `Ψ 1 d0 0 ≤ d_final`! -/
theorem lemma_stack_machine_sound {γ c d0 d_final : Q} {k : Nat}
    {Ψ : Nat → Q → Q → Q} {rules : List Rule}
    (hγ0 : Q.le Q.zero γ) (hγ1 : Q.le γ Q.one) (hc0 : Q.le Q.zero c)
    (hp : PreFixedPoint γ c k Ψ) (hd0 : Q.le Q.zero d0)
    (hrun : literalRun γ c k d0 Q.zero rules = some d_final) :
    Q.le d0 d_final ∧ (rules ≠ [] → Q.le (Ψ 1 d0 Q.zero) d_final) := by
  unfold literalRun at hrun
  cases hex : literalExec γ c k Q.zero [] d0 rules with
  | none => rw [hex] at hrun; cases hrun
  | some p =>
    rw [hex] at hrun
    cases p with
    | mk stk_f d_f =>
      cases stk_f with
      | cons _ _ => cases hrun
      | nil =>
        injection hrun with hdf; subst hdf
        have hnil : StackValid [] := fun _ h => by cases h
        constructor
        · have h := liftK_exec_ge hγ0 hγ1 hc0 hp rules hnil hd0 hex
          rw [liftK_nil, liftK_nil] at h; exact h
        · intro hne
          cases rules with
          | nil => exact False.elim (hne rfl)
          | cons r rs =>
            unfold literalExec at hex
            cases hst : literalStep γ c k Q.zero [] d0 r with
            | none => rw [hst] at hex; cases hex
            | some p1 =>
              rw [hst] at hex
              have ⟨hs1, hd1⟩ := stackValid_step hγ0 hγ1 hc0 (Q.le_refl Q.zero) hd0 hnil hst
              have h1 := liftK_step_ge hc0 hp hnil hd0 hst
              have h2 := liftK_exec_ge hγ0 hγ1 hc0 hp rs hs1 hd1 hex
              rw [liftK_nil] at h2
              exact Q.le_trans h1 h2

-- ============================================================================
-- Section 3: Exact Closed-Form Scaling Law & Ceiling Barrier (Paper 9 Section 3)
-- ============================================================================

/-- Exact closed-form scaling factor `α_k(γ) = (1 - (1 - γ)^k) / γ`. -/
def alpha (γ : Q) (k : Nat) : Q :=
  Q.div (Q.sub Q.one (Q.pow (Q.sub Q.one γ) k)) γ

theorem alpha_one {γ : Q} (hγ0 : Q.lt Q.zero γ) : Q.eq (alpha γ 1) Q.one := by
  unfold alpha Q.pow
  have h1 : Q.eq (Q.sub Q.one (Q.mul (Q.sub Q.one γ) Q.one)) γ := by
    unfold Q.eq Q.sub Q.mul Q.one; dsimp only
    have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
    simp only [hcm]; grind
  have h2 := Q.div_eq_div hγ0 h1 (Q.eq_refl γ)
  have h3 : Q.eq (Q.div γ γ) Q.one := by
    apply Q.le_antisymm_eq
    · rw [Q.div_le_iff hγ0]; exact Q.le_of_eq (Q.eq_symm (Q.one_mul_eq γ))
    · rw [Q.le_div_iff hγ0]; exact Q.le_of_eq (Q.one_mul_eq γ)
  exact Q.eq_trans h2 h3

theorem alpha_succ {γ : Q} (hγ0 : Q.lt Q.zero γ) (k : Nat) :
    Q.eq (alpha γ (k + 1)) (Q.add Q.one (Q.mul (Q.sub Q.one γ) (alpha γ k))) := by
  let pk := Q.pow (Q.sub Q.one γ) k
  have hmul : Q.eq (Q.mul (Q.add Q.one (Q.mul (Q.sub Q.one γ) (Q.div (Q.sub Q.one pk) γ))) γ)
      (Q.add γ (Q.mul (Q.sub Q.one γ) (Q.sub Q.one pk))) := by
    let term := Q.mul (Q.sub Q.one γ) (Q.div (Q.sub Q.one pk) γ)
    have h1 : Q.eq (Q.mul (Q.add Q.one term) γ) (Q.add (Q.mul Q.one γ) (Q.mul term γ)) :=
      Q.eq_trans (Q.mul_comm_eq (Q.add Q.one term) γ)
        (Q.eq_trans (Q.left_distrib_eq γ Q.one term)
          (Q.add_eq_add (Q.mul_comm_eq γ Q.one) (Q.mul_comm_eq γ term)))
    have h2 : Q.eq (Q.mul term γ) (Q.mul (Q.sub Q.one γ) (Q.sub Q.one pk)) :=
      Q.eq_trans (Q.mul_assoc_eq (Q.sub Q.one γ) (Q.div (Q.sub Q.one pk) γ) γ)
        (Q.mul_eq_mul (Q.eq_refl _) (Q.div_mul_cancel hγ0))
    exact Q.eq_trans h1 (Q.add_eq_add (Q.one_mul_eq γ) h2)
  have h3 : Q.eq (Q.sub Q.one (Q.mul (Q.sub Q.one γ) pk))
      (Q.add γ (Q.mul (Q.sub Q.one γ) (Q.sub Q.one pk))) := by
    unfold Q.eq Q.sub Q.add Q.mul Q.one; dsimp only
    have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
    simp only [hcm]; grind
  change Q.eq (Q.div (Q.sub Q.one (Q.mul (Q.sub Q.one γ) pk)) γ)
    (Q.add Q.one (Q.mul (Q.sub Q.one γ) (Q.div (Q.sub Q.one pk) γ)))
  apply Q.le_antisymm_eq
  · rw [Q.div_le_iff hγ0]; exact Q.le_of_eq (Q.eq_trans h3 (Q.eq_symm hmul))
  · rw [Q.le_div_iff hγ0]; exact Q.le_of_eq (Q.eq_trans hmul (Q.eq_symm h3))

theorem alpha_strict_mono {γ : Q} (hγ0 : Q.lt Q.zero γ) (hγ1 : Q.lt γ Q.one) (k : Nat) :
    Q.lt (alpha γ k) (alpha γ (k + 1)) := by
  have hd0 : Q.lt Q.zero (Q.sub Q.one γ) := Q.sub_pos_of_lt hγ1
  have hpow_pos : Q.lt Q.zero (Q.pow (Q.sub Q.one γ) k) := Q.pow_pos hd0 k
  have hdiff : Q.lt (Q.pow (Q.sub Q.one γ) (k + 1)) (Q.pow (Q.sub Q.one γ) k) := by
    change Q.lt (Q.mul (Q.sub Q.one γ) (Q.pow (Q.sub Q.one γ) k)) (Q.pow (Q.sub Q.one γ) k)
    have h1mγ : Q.lt (Q.sub Q.one γ) Q.one := by
      apply Q.lt_of_sub_pos
      have heq : Q.eq (Q.sub Q.one (Q.sub Q.one γ)) γ := by
        unfold Q.eq Q.sub Q.one; dsimp only
        have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
        simp only [hcm]; grind
      exact Q.lt_of_eq_right hγ0 (Q.eq_symm heq)
    exact Q.lt_of_eq_right (Q.mul_lt_mul_of_pos_right hpow_pos h1mγ) (Q.one_mul_eq _)
  unfold alpha
  rw [Q.div_lt_iff hγ0]
  have hmul := Q.div_mul_cancel (a := Q.sub Q.one (Q.pow (Q.sub Q.one γ) (k + 1))) hγ0
  apply Q.lt_of_eq_right _ (Q.eq_symm hmul)
  apply Q.lt_of_sub_pos
  have heq : Q.eq (Q.sub (Q.sub Q.one (Q.pow (Q.sub Q.one γ) (k + 1)))
                         (Q.sub Q.one (Q.pow (Q.sub Q.one γ) k)))
                  (Q.sub (Q.pow (Q.sub Q.one γ) k) (Q.pow (Q.sub Q.one γ) (k + 1))) := by
    unfold Q.eq Q.sub Q.one; dsimp only
    have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
    simp only [hcm]; grind
  exact Q.lt_of_eq_right (Q.sub_pos_of_lt hdiff) (Q.eq_symm heq)

theorem alpha_lt_inv_gamma {γ : Q} (hγ0 : Q.lt Q.zero γ) (hγ1 : Q.lt γ Q.one) (k : Nat) :
    Q.lt (alpha γ k) (Q.div Q.one γ) := by
  have hd0 : Q.lt Q.zero (Q.sub Q.one γ) := Q.sub_pos_of_lt hγ1
  have hpow_pos : Q.lt Q.zero (Q.pow (Q.sub Q.one γ) k) := Q.pow_pos hd0 k
  unfold alpha
  rw [Q.div_lt_iff hγ0]
  apply Q.lt_of_eq_right _ (Q.eq_symm (Q.div_mul_cancel hγ0))
  apply Q.lt_of_sub_pos
  have heq : Q.eq (Q.sub Q.one (Q.sub Q.one (Q.pow (Q.sub Q.one γ) k))) (Q.pow (Q.sub Q.one γ) k) := by
    unfold Q.eq Q.sub Q.one; dsimp only
    have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
    simp only [hcm]; grind
  exact Q.lt_of_eq_right hpow_pos (Q.eq_symm heq)

theorem alpha_pos {γ : Q} (hγ0 : Q.lt Q.zero γ) (hγ1 : Q.lt γ Q.one) :
    ∀ {k : Nat}, 1 ≤ k → Q.lt Q.zero (alpha γ k)
  | 0, hk => by omega
  | 1, _ => Q.lt_of_eq_right (by unfold Q.lt Q.zero Q.one; decide) (Q.eq_symm (alpha_one hγ0))
  | k + 2, _ => Q.lt_trans (alpha_pos hγ0 hγ1 (by omega)) (alpha_strict_mono hγ0 hγ1 (k + 1))

/-- Explicit `m`-speedup prefix: `σ_i = x * α_{m-i}(γ)` for `i = 0 .. m-1`
    starting at `d = x * α_{m+1}(γ)` down to `d = x * α_1(γ) = x`. -/
def b7Speedups (γ x : Q) : Nat → List Rule
  | 0 => []
  | m + 1 => Rule.S (Q.mul x (alpha γ (m + 1))) :: b7Speedups γ x m

def b7Rules (γ : Q) (k : Nat) : List Rule :=
  b7Speedups γ (Q.div Q.one (alpha γ k)) (k - 1) ++ [Rule.P k]

theorem b7Speedups_exec {γ c x : Q} {k : Nat}
    (hγ0 : Q.lt Q.zero γ) (hγ1 : Q.lt γ Q.one) (hx0 : Q.lt Q.zero x) :
    ∀ (m : Nat) (stk : List (Q × Q)) (d : Q),
      Q.eq d (Q.mul x (alpha γ (m + 1))) →
      (∀ p ∈ stk, Q.le p.1 x ∧ Q.le p.2 x) →
      ∃ stk' d',
        literalExec γ c k Q.zero stk d (b7Speedups γ x m) = some (stk', d') ∧
        Q.eq d' x ∧
        AllStrictShrinkAux γ c k Q.zero stk d (b7Speedups γ x m) ∧
        stk'.length = (if stk.isEmpty then (if m = 0 then 0 else m + 1) else stk.length + m) ∧
        (∀ p ∈ stk', Q.le p.1 x ∧ Q.le p.2 x) := by
  intro m
  induction m with
  | zero =>
    intro stk d hd hstk
    refine ⟨stk, d, rfl, Q.eq_trans hd (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl x) (alpha_one hγ0)) (Q.mul_one_eq x)),
      trivial, ?_, hstk⟩
    cases stk <;> simp
  | succ m' ih =>
    intro stk d hd hstk
    let σ := Q.mul x (alpha γ (m' + 1))
    have hσ_pos : Q.lt Q.zero σ := Q.mul_pos hx0 (alpha_pos hγ0 hγ1 (by omega))
    have hσ_lt : Q.lt σ d :=
      Q.lt_of_eq_right (Q.mul_lt_mul_of_pos_left hx0 (alpha_strict_mono hγ0 hγ1 (m' + 1))) (Q.eq_symm hd)
    have hσ_le : Q.le σ d := Q.le_of_lt hσ_lt
    have hw_eq : Q.eq (Q.sub d (Q.mul (Q.sub Q.one γ) σ)) x := by
      have h1 := Q.eq_trans hd (Q.mul_eq_mul (Q.eq_refl x) (alpha_succ hγ0 (m' + 1)))
      have h2 := Q.eq_trans h1 (Q.left_distrib_eq x Q.one (Q.mul (Q.sub Q.one γ) (alpha γ (m' + 1))))
      have h3 : Q.eq (Q.mul x (Q.mul (Q.sub Q.one γ) (alpha γ (m' + 1))))
                     (Q.mul (Q.sub Q.one γ) σ) := by
        dsimp only [σ]; unfold Q.eq Q.mul
        have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
        simp only [hcm]; grind
      have hd_eq : Q.eq d (Q.add x (Q.mul (Q.sub Q.one γ) σ)) :=
        Q.eq_trans h2 (Q.add_eq_add (Q.mul_one_eq x) h3)
      have hsub := Q.sub_eq_sub hd_eq (Q.eq_refl (Q.mul (Q.sub Q.one γ) σ))
      have hcan : Q.eq (Q.sub (Q.add x (Q.mul (Q.sub Q.one γ) σ)) (Q.mul (Q.sub Q.one γ) σ)) x := by
        unfold Q.eq Q.sub Q.add; dsimp only
        have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
        simp only [hcm]; grind
      exact Q.eq_trans hsub hcan
    have hγσ_le : Q.le (Q.mul γ σ) x := by
      have h1 := Q.mul_lt_mul_of_pos_left hγ0 (alpha_lt_inv_gamma hγ0 hγ1 (m' + 1))
      have h2 := Q.lt_of_eq_right h1 (Q.mul_div_cancel hγ0)
      have h3 := Q.mul_lt_mul_of_pos_left hx0 h2
      have h4 : Q.eq (Q.mul γ σ) (Q.mul x (Q.mul γ (alpha γ (m' + 1)))) := by
        dsimp only [σ]; unfold Q.eq Q.mul
        have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
        simp only [hcm]; grind
      exact Q.le_of_lt (Q.lt_of_eq_left h4 (Q.lt_of_eq_right h3 (Q.mul_one_eq x)))
    let w := Q.sub d (Q.mul (Q.sub Q.one γ) σ)
    let stk_tail := match stk with
      | [] => [(w, Q.max Q.zero w)]
      | (a, b) :: rest => (Q.max a w, Q.max b w) :: rest
    let stk1 := (Q.zero, Q.max (topB stk Q.zero) (Q.mul γ σ)) :: stk_tail
    have hstep : literalStep γ c k Q.zero stk d (Rule.S σ) = some (stk1, σ) := by
      simp only [literalStep, hσ_pos, hσ_le, and_self, ite_true]; rfl
    have htop_le : Q.le (topB stk Q.zero) x := by
      cases stk with
      | nil => exact Q.le_of_lt hx0
      | cons p rest => exact (hstk p (by simp)).2
    have hstk1_le : ∀ p ∈ stk1, Q.le p.1 x ∧ Q.le p.2 x := by
      intro p hp
      change p ∈ (Q.zero, Q.max (topB stk Q.zero) (Q.mul γ σ)) :: stk_tail at hp
      cases hp with
      | head => exact ⟨Q.le_of_lt hx0, Q.max_le htop_le hγσ_le⟩
      | tail _ hp2 =>
        cases stk with
        | nil =>
          change p ∈ [(w, Q.max Q.zero w)] at hp2
          cases hp2 with
          | head => exact ⟨Q.le_of_eq hw_eq, Q.max_le (Q.le_of_lt hx0) (Q.le_of_eq hw_eq)⟩
          | tail _ hbot => cases hbot
        | cons q rest =>
          change p ∈ (Q.max q.1 w, Q.max q.2 w) :: rest at hp2
          cases hp2 with
          | head =>
            have hq := hstk q (by simp)
            exact ⟨Q.max_le hq.1 (Q.le_of_eq hw_eq), Q.max_le hq.2 (Q.le_of_eq hw_eq)⟩
          | tail _ hp3 => exact hstk p (List.mem_cons_of_mem q hp3)
    have ⟨stk', d', hex', hd', hstr', hlen', hbd'⟩ := ih stk1 σ (Q.eq_refl σ) hstk1_le
    refine ⟨stk', d', ?_, hd', ?_, ?_, hbd'⟩
    · simp only [b7Speedups, literalExec]; rw [hstep]; exact hex'
    · simp only [b7Speedups, AllStrictShrinkAux]; refine ⟨hσ_pos, hσ_lt, ?_⟩; rw [hstep]; exact hstr'
    · have hstk1_ne : stk1.isEmpty = false := rfl
      rw [hstk1_ne] at hlen'
      cases stk <;> simp [stk1, stk_tail] at hlen' ⊢ <;> omega

/-- Explicit `k`-rule floor witness for all `γ ∈ (0, 1)`, `k ≥ 2`, `0 < c < α_k(γ)`. -/
theorem b7_floor_witness {γ c : Q} {k : Nat}
    (hγ0 : Q.lt Q.zero γ) (hγ1 : Q.lt γ Q.one) (hk : 2 ≤ k)
    (hc0 : Q.lt Q.zero c) (hc : Q.lt c (alpha γ k)) :
    ∃ d_final,
      literalRun γ c k Q.one Q.zero (b7Rules γ k) = some d_final ∧
      Q.lt d_final Q.one ∧
      AllStrictShrink γ c k Q.one Q.zero (b7Rules γ k) := by
  have hak : Q.lt Q.zero (alpha γ k) := alpha_pos hγ0 hγ1 (by omega)
  let x := Q.div Q.one (alpha γ k)
  have hx0 : Q.lt Q.zero x := Q.div_pos (by unfold Q.lt Q.zero Q.one; decide) hak
  have h1eq : Q.eq Q.one (Q.mul x (alpha γ ((k - 1) + 1))) := by
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1]; exact Q.eq_symm (Q.div_mul_cancel hak)
  have ⟨stk', d', hex', hd', hstr', hlen', hbd'⟩ :=
    b7Speedups_exec (c := c) (k := k) hγ0 hγ1 hx0 (k - 1) [] Q.one h1eq (fun _ h => by cases h)
  have hstk_len : stk'.length = k := by
    have hk0 : k - 1 ≠ 0 := by omega
    simp only [List.isEmpty_nil, ite_true, hk0, ite_false] at hlen'; omega
  have hpop_cond : 1 ≤ k ∧ k ≤ k ∧ k ≤ stk'.length := by omega
  have hpop_drop : stk'.drop k = [] := by rw [List.drop_eq_nil_iff]; omega
  have hpop_step : literalStep γ c k Q.zero stk' d' (Rule.P k) =
      some ([], Q.mul c (popMax (Q.max d' Q.zero) (stk'.take k))) := by
    simp only [literalStep, hpop_cond, and_self, ite_true, hpop_drop, topB]
  have hpopMax_le : ∀ (acc : Q) (l : List (Q × Q)),
      Q.le acc x → (∀ p ∈ l, Q.le p.1 x ∧ Q.le p.2 x) → Q.le (popMax acc l) x := by
    intro acc l; induction l generalizing acc with
    | nil => intro h _; exact h
    | cons p tl ih =>
      intro hacc hl
      have hp := hl p (by simp)
      exact ih _ (Q.max_le (Q.max_le hacc hp.1) hp.2) (fun q hq => hl q (List.mem_cons_of_mem _ hq))
  have hm_le : Q.le (popMax (Q.max d' Q.zero) (stk'.take k)) x :=
    hpopMax_le _ _ (Q.max_le (Q.le_of_eq hd') (Q.le_of_lt hx0))
      (fun p hp => hbd' p (List.mem_of_mem_take hp))
  have hcx_lt : Q.lt (Q.mul c x) Q.one := by
    have hmul := Q.mul_lt_mul_of_pos_right hx0 hc
    exact Q.lt_of_eq_right hmul (Q.mul_comm_eq (alpha γ k) x |> fun h =>
      Q.eq_trans h (Q.div_mul_cancel hak))
  have hdf_lt : Q.lt (Q.mul c (popMax (Q.max d' Q.zero) (stk'.take k))) Q.one :=
    Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) hm_le) hcx_lt
  have hall_app : ∀ (r1 r2 : List Rule) (stk : List (Q × Q)) (d : Q) (stk1 : List (Q × Q)) (d1 : Q),
      literalExec γ c k Q.zero stk d r1 = some (stk1, d1) →
      AllStrictShrinkAux γ c k Q.zero stk d r1 →
      AllStrictShrinkAux γ c k Q.zero stk1 d1 r2 →
      AllStrictShrinkAux γ c k Q.zero stk d (r1 ++ r2) := by
    intro r1; induction r1 with
    | nil =>
      intro r2 stk d stk1 d1 hex _ h2
      injection hex with hp; injection hp with h1 h1'; subst h1; subst h1'; exact h2
    | cons r rs ih =>
      intro r2 stk d stk1 d1 hex h1 h2
      unfold literalExec at hex
      cases hst : literalStep γ c k Q.zero stk d r with
      | none => rw [hst] at hex; cases hex
      | some p =>
        rw [hst] at hex
        cases r with
        | S σ =>
          simp only [List.cons_append, AllStrictShrinkAux] at h1 ⊢
          rw [hst] at h1 ⊢; exact ⟨h1.1, h1.2.1, ih r2 p.1 p.2 stk1 d1 hex h1.2.2 h2⟩
        | P j =>
          simp only [List.cons_append, AllStrictShrinkAux] at h1 ⊢
          rw [hst] at h1 ⊢; exact ih r2 p.1 p.2 stk1 d1 hex h1 h2
  refine ⟨Q.mul c (popMax (Q.max d' Q.zero) (stk'.take k)), ?_, hdf_lt, ?_⟩
  · unfold literalRun b7Rules
    rw [literalExec_append, hex']; dsimp only; unfold literalExec; rw [hpop_step]; rfl
  · unfold AllStrictShrink b7Rules
    apply hall_app _ _ [] Q.one stk' d' hex' hstr'
    simp only [AllStrictShrinkAux]; rw [hpop_step]; trivial

/-- **Flagship Theorem 2 (Paper 9 Section 3 Scaling Law):**
    For ALL `γ ∈ (0, 1)` and ALL `k : Nat`:
      (1) `α_1(γ) = 1`,
      (2) exact recurrence `α_{k+1}(γ) = 1 + (1 - γ) α_k(γ)`,
      (3) strict monotonicity `α_k(γ) < α_{k+1}(γ)`,
      (4) strict ceiling bound `α_k(γ) < 1 / γ`,
      (5) Explicit `k`-rule floor witness for all `k ≥ 2` and `0 < c < α_k(γ)`. -/
theorem thm_alpha_scaling_law :
    (∀ γ : Q, Q.lt Q.zero γ → Q.eq (alpha γ 1) Q.one) ∧
    (∀ γ : Q, Q.lt Q.zero γ → ∀ k : Nat,
      Q.eq (alpha γ (k + 1)) (Q.add Q.one (Q.mul (Q.sub Q.one γ) (alpha γ k)))) ∧
    (∀ γ : Q, Q.lt Q.zero γ → Q.lt γ Q.one → ∀ k : Nat,
      Q.lt (alpha γ k) (alpha γ (k + 1)) ∧ Q.lt (alpha γ k) (Q.div Q.one γ)) ∧
    (∀ γ c : Q, ∀ k : Nat,
      Q.lt Q.zero γ → Q.lt γ Q.one → 2 ≤ k → Q.lt Q.zero c → Q.lt c (alpha γ k) →
      ∃ d_final, literalRun γ c k Q.one Q.zero (b7Rules γ k) = some d_final ∧
        Q.lt d_final Q.one ∧ AllStrictShrink γ c k Q.one Q.zero (b7Rules γ k)) :=
  ⟨fun _ h => alpha_one h,
   fun _ h k => alpha_succ h k,
   fun _ h0 h1 k => ⟨alpha_strict_mono h0 h1 k, alpha_lt_inv_gamma h0 h1 k⟩,
   fun _ _ _ h0 h1 hk hc0 hc => b7_floor_witness h0 h1 hk hc0 hc⟩

/-- Exact ceiling invariant `Ψ(d, y) = max(d, y / γ)` for the universal ceiling (`c = 1 / γ`). -/
def psiCeil (γ : Q) (_ : Nat) (d y : Q) : Q :=
  Q.max d (Q.div y γ)

theorem psiCeil_prefixed {γ : Q} {k : Nat}
    (hγ0 : Q.lt Q.zero γ) (hγ1 : Q.lt γ Q.one) (hk : 1 ≤ k) :
    PreFixedPoint γ (Q.div Q.one γ) k (psiCeil γ) := by
  have hc_pos : Q.lt Q.zero (Q.div Q.one γ) := Q.div_pos (by unfold Q.lt Q.zero Q.one; decide) hγ0
  have h1mγ : Q.le Q.zero (Q.sub Q.one γ) := Q.le_of_lt (Q.sub_pos_of_lt hγ1)
  have hmul_inv : ∀ x : Q, Q.eq (Q.mul (Q.div Q.one γ) x) (Q.div x γ) := by
    intro x
    apply Q.le_antisymm_eq
    · rw [Q.le_div_iff hγ0]
      have h := Q.eq_trans (Q.mul_assoc_eq (Q.div Q.one γ) x γ)
        (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.mul_comm_eq x γ))
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc_eq (Q.div Q.one γ) γ x))
            (Q.eq_trans (Q.mul_eq_mul (Q.div_mul_cancel hγ0) (Q.eq_refl x)) (Q.one_mul_eq x))))
      exact Q.le_of_eq h
    · rw [Q.div_le_iff hγ0]
      have h := Q.eq_trans (Q.mul_assoc_eq (Q.div Q.one γ) x γ)
        (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.mul_comm_eq x γ))
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc_eq (Q.div Q.one γ) γ x))
            (Q.eq_trans (Q.mul_eq_mul (Q.div_mul_cancel hγ0) (Q.eq_refl x)) (Q.one_mul_eq x))))
      exact Q.le_of_eq (Q.eq_symm h)
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ d _ hd _; exact Q.le_trans hd (Q.le_max_left _ _)
  · intro _ _ _ d1 d2 y1 y2 _ _ hd hy
    exact Q.max_le_max hd (Q.div_le_div_of_pos_right hγ0 hy)
  · intro _ _ _ d y hd _
    unfold psiCeil
    have hd_le_div : Q.le d (Q.div d γ) := by
      rw [Q.le_div_iff hγ0]
      exact Q.le_of_eq_right (Q.mul_le_mul_of_nonneg_left hd (Q.le_of_lt hγ1)) (Q.mul_one_eq d)
    have hmax_le : Q.le (Q.max d (Q.div y γ)) (Q.max (Q.div d γ) (Q.div y γ)) :=
      Q.max_le_max hd_le_div (Q.le_refl _)
    have hdist : Q.eq (Q.mul (Q.div Q.one γ) (Q.max d y)) (Q.max (Q.div d γ) (Q.div y γ)) :=
      Q.eq_trans (Q.mul_max_of_nonneg_eq (Q.le_of_lt hc_pos) d y)
        (Q.max_eq_max (hmul_inv d) (hmul_inv y))
    exact Q.le_of_eq_right hmax_le (Q.eq_symm hdist)
  · intro j _ _ d y σ _ _ _ hσd
    unfold psiCeil T_step
    let w := Q.sub d (Q.mul (Q.sub Q.one γ) σ)
    let yh := Q.max y w
    have hw_ge_γd : Q.le (Q.mul γ d) w := by
      have h1 : Q.le (Q.mul (Q.sub Q.one γ) σ) (Q.mul (Q.sub Q.one γ) d) :=
        Q.mul_le_mul_of_nonneg_left h1mγ hσd
      have h2 : Q.le (Q.sub d (Q.mul (Q.sub Q.one γ) d)) w := Q.sub_le_sub (Q.le_refl d) h1
      have heq : Q.eq (Q.mul γ d) (Q.sub d (Q.mul (Q.sub Q.one γ) d)) := by
        unfold Q.eq Q.sub Q.mul Q.one; dsimp only
        have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
        simp only [hcm]; grind
      exact Q.le_of_eq_left heq h2
    have hcyh_ge : Q.le (Q.max d (Q.div y γ)) (Q.mul (Q.div Q.one γ) yh) := by
      apply Q.le_of_eq_right _ (Q.eq_symm (hmul_inv yh))
      apply Q.max_le
      · rw [Q.le_div_iff hγ0]
        exact Q.le_trans (Q.le_of_eq_left (Q.mul_comm_eq d γ) hw_ge_γd) (Q.le_max_right y w)
      · exact Q.div_le_div_of_pos_right hγ0 (Q.le_max_left y w)
    have hch : Q.le (Q.max d (Q.div y γ))
        (Q.max (Q.max (Q.max σ (Q.div (Q.max y (Q.mul γ σ)) γ)) (Q.mul (Q.div Q.one γ) yh)) (Q.div yh γ)) :=
      Q.le_trans hcyh_ge (Q.le_trans (Q.le_max_right _ _) (Q.le_max_left _ _))
    split
    · exact Q.le_min hch (Q.le_trans hcyh_ge (Q.le_max_right _ _))
    · exact hch
  · intro d _; exact Q.le_max_left d (Q.div Q.zero γ)

/-- **Flagship Theorem 3 (Paper 9 Section 3 Universal Ceiling Barrier `ceiling_one_over_gamma`):**
    For ALL `γ ∈ (0, 1)` and ALL `k ≥ 1`:
      (1) `Ψ(d, y) = max(d, y / γ)` satisfies `Ψ ≤ (1 / γ) * max(d, y)` and `Ψ ≤ T(Ψ)` everywhere,
      (2) NO stack-machine proof `rules : List Rule` of ANY length can refute `c = 1 / γ`:
          if `literalRun γ (1 / γ) k 1 0 rules = some d_final`, then `1 ≤ d_final` (`¬ d_final < 1`). -/
theorem ceiling_one_over_gamma (γ : Q) (k : Nat)
    (hγ0 : Q.lt Q.zero γ) (hγ1 : Q.lt γ Q.one) (hk : 1 ≤ k) :
    PreFixedPoint γ (Q.div Q.one γ) k (psiCeil γ) ∧
    ∀ (rules : List Rule) (d_final : Q),
      literalRun γ (Q.div Q.one γ) k Q.one Q.zero rules = some d_final →
      Q.le Q.one d_final ∧ ¬ Q.lt d_final Q.one := by
  have hp := psiCeil_prefixed hγ0 hγ1 hk
  have hc0 : Q.le Q.zero (Q.div Q.one γ) :=
    Q.le_of_lt (Q.div_pos (by unfold Q.lt Q.zero Q.one; decide) hγ0)
  refine ⟨hp, fun rules d_final hrun => ?_⟩
  have hle := (lemma_stack_machine_sound (Q.le_of_lt hγ0) (Q.le_of_lt hγ1) hc0 hp
    (by unfold Q.le Q.zero Q.one; decide) hrun).1
  exact ⟨hle, Q.not_lt_of_le hle⟩

-- ============================================================================
-- Section 4: Exact Degree-6 (`d ≥ 2`) & Degree-10 (`d = 1`) Algebraic Laws (Paper 9)
-- ============================================================================

/-- Exact Degree-6 (`d ≥ 2`) algebraic polynomial:
    `γ c² (c² - α) (c - (1 - γ) α)² - (1 - γ) α³`. -/
def polyDeg6 (γ α c : Q) : Q :=
  Q.sub
    (Q.mul γ (Q.mul (Q.sq c) (Q.mul (Q.sub (Q.sq c) α) (Q.sq (Q.sub c (Q.mul (Q.sub Q.one γ) α))))))
    (Q.mul (Q.sub Q.one γ) (Q.pow α 3))

/-- Exact 4-piece symbolic capacity `v_0` on the `d ≥ 2` branch (Paper 9). -/
def v0Deg6 (γ α c : Q) : Q :=
  let δ := Q.sub Q.one γ
  let v2 := Q.div Q.one (Q.sub c (Q.mul δ α))
  let z2 := Q.div Q.one c
  let z1 := Q.mul (Q.div v2 c) (Q.mul α z2)
  Q.add z2 (Q.div (Q.mul δ (Q.mul (Q.div v2 c) (Q.mul α z1))) γ)

/-- Exact Degree-10 (`d = 1`, `γ = 1/2`, `u = 2c - α`) algebraic polynomial:
    `2 c³ (c² - α) u⁵ - α³ (4 c u³ + (u² + 2 α)²)`. -/
def polyDeg10 (α c : Q) : Q :=
  let u := Q.sub (Q.mul (Q.ofNat 2) c) α
  Q.sub
    (Q.mul (Q.ofNat 2) (Q.mul (Q.pow c 3) (Q.mul (Q.sub (Q.sq c) α) (Q.pow u 5))))
    (Q.mul (Q.pow α 3)
      (Q.add (Q.mul (Q.ofNat 4) (Q.mul c (Q.pow u 3)))
             (Q.sq (Q.add (Q.sq u) (Q.mul (Q.ofNat 2) α)))))

/-- Exact 7-piece symbolic capacity `v_0` at `d = 1` (`γ = 1/2`, Paper 9). -/
def v0Deg10 (α c : Q) : Q :=
  let half : Q := ⟨1, 2, by decide⟩
  let v5 := Q.div Q.one (Q.sub c (Q.mul half α))
  let z5 := Q.div Q.one c
  let v4 := Q.add z5 (Q.mul half (Q.mul (Q.div v5 c) (Q.mul α v5)))
  let z4 := Q.mul (Q.div v5 c) (Q.mul α z5)
  let v3 := Q.add z4 (Q.mul half (Q.mul (Q.div v4 c) (Q.mul α v4)))
  Q.add z5 (Q.mul half (Q.mul (Q.div v5 c) (Q.mul α v3)))

/-- Exact Horner evaluation of a polynomial given by descending integer coefficients. -/
def evalPoly (coeffs : List Int) (c : Q) : Q :=
  coeffs.foldl (fun acc a => Q.add (Q.mul acc c) (Q.ofInt a)) Q.zero

/-- Helper: exact algebraic clearing for `Q.eq (Q.mul (Q.div a b) m) ...` using a cleared equality. -/
theorem q_clear_div {a b x y : Q} (hb : Q.lt Q.zero b) (h : Q.eq x (Q.mul b y)) :
    Q.eq (Q.mul (Q.div a b) x) (Q.mul a y) := by
  have h1 := Q.mul_eq_mul (Q.eq_refl (Q.div a b)) h
  have h2 := Q.eq_symm (Q.mul_assoc_eq (Q.div a b) b y)
  have h3 := Q.mul_eq_mul (Q.div_mul_cancel (a := a) hb) (Q.eq_refl y)
  exact Q.eq_trans h1 (Q.eq_trans h2 h3)

/-- Exact Degree-6 (`d ≥ 2`) symbolic capacity-polynomial equivalence (Paper 9). -/
theorem deg6_capacity_poly_equiv {γ α c : Q}
    (hγ : Q.lt Q.zero γ) (hc : Q.lt Q.zero c)
    (hD : Q.lt Q.zero (Q.sub c (Q.mul (Q.sub Q.one γ) α))) :
    Q.eq
      (Q.mul (Q.sub c (Q.mul α (v0Deg6 γ α c)))
             (Q.mul γ (Q.mul (Q.pow c 3) (Q.sq (Q.sub c (Q.mul (Q.sub Q.one γ) α))))))
      (polyDeg6 γ α c) := by
  let δ := Q.sub Q.one γ
  let D := Q.sub c (Q.mul δ α)
  let v2 := Q.div Q.one D
  let z2 := Q.div Q.one c
  let z1 := Q.mul (Q.div v2 c) (Q.mul α z2)
  have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
  have hv2 : Q.eq (Q.mul v2 D) Q.one := Q.div_mul_cancel hD
  have hz2 : Q.eq (Q.mul z2 c) Q.one := Q.div_mul_cancel hc
  have hv2c : Q.eq (Q.mul (Q.div v2 c) (Q.mul c D)) Q.one :=
    Q.eq_trans (q_clear_div hc (Q.eq_refl (Q.mul c D))) hv2
  have hz1 : Q.eq (Q.mul z1 (Q.mul (Q.sq c) D)) α := by
    have h1 : Q.eq (Q.mul z1 (Q.mul (Q.sq c) D))
        (Q.mul (Q.mul (Q.div v2 c) (Q.mul c D)) (Q.mul α (Q.mul z2 c))) := by
      dsimp only [z1]; simp only [Q.eq, Q.mul, Q.sq, hcm]; grind
    have h2 : Q.eq (Q.mul Q.one (Q.mul α Q.one)) α :=
      Q.eq_trans (Q.one_mul_eq _) (Q.mul_one_eq α)
    exact Q.eq_trans h1 (Q.eq_trans (Q.mul_eq_mul hv2c (Q.mul_eq_mul (Q.eq_refl α) hz2)) h2)
  let M := Q.mul γ (Q.mul (Q.pow c 3) (Q.sq D))
  have hv0M : Q.eq (Q.mul (v0Deg6 γ α c) M)
      (Q.add (Q.mul γ (Q.mul (Q.sq c) (Q.sq D))) (Q.mul δ (Q.sq α))) := by
    have hsplit : Q.eq (Q.mul (v0Deg6 γ α c) M)
        (Q.add (Q.mul z2 M) (Q.mul (Q.div (Q.mul δ (Q.mul (Q.div v2 c) (Q.mul α z1))) γ) M)) := by
      change Q.eq (Q.mul (Q.add z2 (Q.div (Q.mul δ (Q.mul (Q.div v2 c) (Q.mul α z1))) γ)) M) _
      exact Q.eq_trans (Q.mul_comm_eq _ M)
        (Q.eq_trans (Q.left_distrib_eq M _ _)
          (Q.add_eq_add (Q.mul_comm_eq M _) (Q.mul_comm_eq M _)))
    have hterm1 : Q.eq (Q.mul z2 M) (Q.mul γ (Q.mul (Q.sq c) (Q.sq D))) := by
      have ha : Q.eq (Q.mul z2 M) (Q.mul (Q.mul z2 c) (Q.mul γ (Q.mul (Q.sq c) (Q.sq D)))) := by
        dsimp only [M]; simp only [Q.eq, Q.mul, Q.sq, Q.pow, Q.one, hcm]; grind
      exact Q.eq_trans ha (Q.eq_trans (Q.mul_eq_mul hz2 (Q.eq_refl _)) (Q.one_mul_eq _))
    have hterm2 : Q.eq (Q.mul (Q.div (Q.mul δ (Q.mul (Q.div v2 c) (Q.mul α z1))) γ) M) (Q.mul δ (Q.sq α)) := by
      have hclr := q_clear_div (a := Q.mul δ (Q.mul (Q.div v2 c) (Q.mul α z1))) hγ
        (Q.eq_refl (Q.mul γ (Q.mul (Q.pow c 3) (Q.sq D))))
      have hre : Q.eq (Q.mul (Q.mul δ (Q.mul (Q.div v2 c) (Q.mul α z1))) (Q.mul (Q.pow c 3) (Q.sq D)))
          (Q.mul δ (Q.mul (Q.mul (Q.div v2 c) (Q.mul c D)) (Q.mul α (Q.mul z1 (Q.mul (Q.sq c) D))))) := by
        simp only [Q.eq, Q.mul, Q.sq, Q.pow, Q.one, hcm]; grind
      have hval := Q.mul_eq_mul (Q.eq_refl δ)
        (Q.eq_trans (Q.mul_eq_mul hv2c (Q.mul_eq_mul (Q.eq_refl α) hz1)) (Q.one_mul_eq (Q.sq α)))
      exact Q.eq_trans hclr (Q.eq_trans hre hval)
    exact Q.eq_trans hsplit (Q.add_eq_add hterm1 hterm2)
  have hfinal : Q.eq (Q.mul (Q.sub c (Q.mul α (v0Deg6 γ α c))) M)
      (Q.sub (Q.mul c M) (Q.mul α (Q.mul (v0Deg6 γ α c) M))) := by
    simp only [Q.eq, Q.sub, Q.mul, hcm]; grind
  have hpoly : Q.eq (Q.sub (Q.mul c M) (Q.mul α (Q.add (Q.mul γ (Q.mul (Q.sq c) (Q.sq D))) (Q.mul δ (Q.sq α)))))
      (polyDeg6 γ α c) := by
    unfold polyDeg6; dsimp only [M, D, δ]
    simp only [Q.eq, Q.sub, Q.add, Q.mul, Q.sq, Q.pow, Q.one, hcm]; grind
  exact Q.eq_trans hfinal (Q.eq_trans (Q.sub_eq_sub (Q.eq_refl _) (Q.mul_eq_mul (Q.eq_refl α) hv0M)) hpoly)

/-- Exact Degree-10 (`d = 1`, `γ = 1/2`) symbolic capacity-polynomial equivalence (Paper 9). -/
theorem deg10_capacity_poly_equiv {α c : Q}
    (hc : Q.lt Q.zero c)
    (hu : Q.lt Q.zero (Q.sub (Q.mul (Q.ofNat 2) c) α)) :
    Q.eq
      (Q.mul (Q.sub c (Q.mul α (v0Deg10 α c)))
             (Q.mul (Q.ofNat 2) (Q.mul (Q.pow c 4) (Q.pow (Q.sub (Q.mul (Q.ofNat 2) c) α) 5))))
      (polyDeg10 α c) := by
  let half : Q := ⟨1, 2, by decide⟩
  let u := Q.sub (Q.mul (Q.ofNat 2) c) α
  let D := Q.sub c (Q.mul half α)
  let v5 := Q.div Q.one D
  let z5 := Q.div Q.one c
  let v4 := Q.add z5 (Q.mul half (Q.mul (Q.div v5 c) (Q.mul α v5)))
  let z4 := Q.mul (Q.div v5 c) (Q.mul α z5)
  let v3 := Q.add z4 (Q.mul half (Q.mul (Q.div v4 c) (Q.mul α v4)))
  have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
  have h2D : Q.eq u (Q.mul D (Q.ofNat 2)) := by
    dsimp only [u, D, half]; simp only [Q.eq, Q.sub, Q.mul, Q.ofNat, hcm]; grind
  have hD : Q.lt Q.zero D := by
    have h1 := Q.lt_of_eq_right hu h2D
    unfold Q.lt Q.zero Q.mul Q.ofNat at h1
    unfold Q.lt Q.zero; dsimp only at h1 ⊢; omega
  have hv5u : Q.eq (Q.mul v5 u) (Q.ofNat 2) :=
    Q.eq_trans (q_clear_div hD h2D) (Q.one_mul_eq (Q.ofNat 2))
  have hz5c : Q.eq (Q.mul z5 c) Q.one := Q.div_mul_cancel hc
  have hv5c : Q.eq (Q.mul (Q.div v5 c) (Q.mul c u)) (Q.ofNat 2) :=
    Q.eq_trans (q_clear_div hc (Q.eq_refl (Q.mul c u))) hv5u
  have hv4_clr : Q.eq (Q.mul v4 (Q.mul c (Q.sq u))) (Q.add (Q.sq u) (Q.mul (Q.ofNat 2) α)) := by
    have hsplit : Q.eq (Q.mul v4 (Q.mul c (Q.sq u)))
        (Q.add (Q.mul (Q.mul z5 c) (Q.sq u))
               (Q.mul half (Q.mul α (Q.mul (Q.mul (Q.div v5 c) (Q.mul c u)) (Q.mul v5 u))))) := by
      dsimp only [v4]; simp only [Q.eq, Q.add, Q.mul, Q.sq, hcm]; grind
    have hsub1 := Q.mul_eq_mul hz5c (Q.eq_refl (Q.sq u))
    have hsub2 := Q.mul_eq_mul (Q.eq_refl half)
      (Q.mul_eq_mul (Q.eq_refl α) (Q.mul_eq_mul hv5c hv5u))
    have hsimp : Q.eq (Q.add (Q.mul Q.one (Q.sq u)) (Q.mul half (Q.mul α (Q.mul (Q.ofNat 2) (Q.ofNat 2)))))
        (Q.add (Q.sq u) (Q.mul (Q.ofNat 2) α)) := by
      dsimp only [half]; simp only [Q.eq, Q.add, Q.mul, Q.one, Q.ofNat, hcm]; grind
    exact Q.eq_trans hsplit (Q.eq_trans (Q.add_eq_add hsub1 hsub2) hsimp)
  have hz4_clr : Q.eq (Q.mul z4 (Q.mul (Q.sq c) u)) (Q.mul (Q.ofNat 2) α) := by
    have hre : Q.eq (Q.mul z4 (Q.mul (Q.sq c) u))
        (Q.mul (Q.mul (Q.div v5 c) (Q.mul c u)) (Q.mul α (Q.mul z5 c))) := by
      dsimp only [z4]; simp only [Q.eq, Q.mul, Q.sq, hcm]; grind
    have hsimp : Q.eq (Q.mul (Q.ofNat 2) (Q.mul α Q.one)) (Q.mul (Q.ofNat 2) α) :=
      Q.mul_eq_mul (Q.eq_refl _) (Q.mul_one_eq α)
    exact Q.eq_trans hre (Q.eq_trans (Q.mul_eq_mul hv5c (Q.mul_eq_mul (Q.eq_refl α) hz5c)) hsimp)
  have hv4c : Q.eq (Q.mul (Q.div v4 c) (Q.mul (Q.sq c) (Q.sq u))) (Q.add (Q.sq u) (Q.mul (Q.ofNat 2) α)) := by
    have h1 : Q.eq (Q.mul (Q.sq c) (Q.sq u)) (Q.mul c (Q.mul c (Q.sq u))) := by
      simp only [Q.eq, Q.mul, Q.sq, hcm]; grind
    exact Q.eq_trans (q_clear_div hc h1) hv4_clr
  let S := Q.add (Q.mul (Q.ofNat 4) (Q.mul c (Q.pow u 3)))
                 (Q.sq (Q.add (Q.sq u) (Q.mul (Q.ofNat 2) α)))
  have hv3_clr : Q.eq (Q.mul v3 (Q.mul (Q.ofNat 2) (Q.mul (Q.pow c 3) (Q.pow u 4)))) (Q.mul α S) := by
    have hsplit : Q.eq (Q.mul v3 (Q.mul (Q.ofNat 2) (Q.mul (Q.pow c 3) (Q.pow u 4))))
        (Q.add (Q.mul (Q.mul (Q.ofNat 2) (Q.mul c (Q.pow u 3))) (Q.mul z4 (Q.mul (Q.sq c) u)))
               (Q.mul (Q.mul (Q.ofNat 2) half)
                 (Q.mul α (Q.mul (Q.mul (Q.div v4 c) (Q.mul (Q.sq c) (Q.sq u))) (Q.mul v4 (Q.mul c (Q.sq u))))))) := by
      dsimp only [v3]; simp only [Q.eq, Q.add, Q.mul, Q.sq, Q.pow, Q.one, hcm]; grind
    have hsub1 := Q.mul_eq_mul (Q.eq_refl (Q.mul (Q.ofNat 2) (Q.mul c (Q.pow u 3)))) hz4_clr
    have hsub2 := Q.mul_eq_mul (Q.eq_refl (Q.mul (Q.ofNat 2) half))
      (Q.mul_eq_mul (Q.eq_refl α) (Q.mul_eq_mul hv4c hv4_clr))
    have hsimp : Q.eq
        (Q.add (Q.mul (Q.mul (Q.ofNat 2) (Q.mul c (Q.pow u 3))) (Q.mul (Q.ofNat 2) α))
               (Q.mul (Q.mul (Q.ofNat 2) half)
                 (Q.mul α (Q.mul (Q.add (Q.sq u) (Q.mul (Q.ofNat 2) α))
                                 (Q.add (Q.sq u) (Q.mul (Q.ofNat 2) α))))))
        (Q.mul α S) := by
      dsimp only [S, half]; simp only [Q.eq, Q.add, Q.mul, Q.sq, Q.ofNat, hcm]; grind
    exact Q.eq_trans hsplit (Q.eq_trans (Q.add_eq_add hsub1 hsub2) hsimp)
  let M := Q.mul (Q.ofNat 2) (Q.mul (Q.pow c 4) (Q.pow u 5))
  have hv0_clr : Q.eq (Q.mul (v0Deg10 α c) M)
      (Q.add (Q.mul (Q.ofNat 2) (Q.mul (Q.pow c 3) (Q.pow u 5))) (Q.mul (Q.sq α) S)) := by
    have hsplit : Q.eq (Q.mul (v0Deg10 α c) M)
        (Q.add (Q.mul (Q.mul z5 c) (Q.mul (Q.ofNat 2) (Q.mul (Q.pow c 3) (Q.pow u 5))))
               (Q.mul half (Q.mul α (Q.mul (Q.mul (Q.div v5 c) (Q.mul c u))
                 (Q.mul v3 (Q.mul (Q.ofNat 2) (Q.mul (Q.pow c 3) (Q.pow u 4)))))))) := by
      change Q.eq (Q.mul (Q.add z5 (Q.mul half (Q.mul (Q.div v5 c) (Q.mul α v3)))) M) _
      dsimp only [M]; simp only [Q.eq, Q.add, Q.mul, Q.pow, Q.one, hcm]; grind
    have hsub1 := Q.mul_eq_mul hz5c (Q.eq_refl (Q.mul (Q.ofNat 2) (Q.mul (Q.pow c 3) (Q.pow u 5))))
    have hsub2 := Q.mul_eq_mul (Q.eq_refl half) (Q.mul_eq_mul (Q.eq_refl α) (Q.mul_eq_mul hv5c hv3_clr))
    have hsimp : Q.eq
        (Q.add (Q.mul Q.one (Q.mul (Q.ofNat 2) (Q.mul (Q.pow c 3) (Q.pow u 5))))
               (Q.mul half (Q.mul α (Q.mul (Q.ofNat 2) (Q.mul α S)))))
        (Q.add (Q.mul (Q.ofNat 2) (Q.mul (Q.pow c 3) (Q.pow u 5))) (Q.mul (Q.sq α) S)) := by
      dsimp only [half]; simp only [Q.eq, Q.add, Q.mul, Q.sq, Q.one, Q.ofNat, hcm]; grind
    exact Q.eq_trans hsplit (Q.eq_trans (Q.add_eq_add hsub1 hsub2) hsimp)
  have hfinal : Q.eq (Q.mul (Q.sub c (Q.mul α (v0Deg10 α c))) M)
      (Q.sub (Q.mul c M) (Q.mul α (Q.mul (v0Deg10 α c) M))) := by
    simp only [Q.eq, Q.sub, Q.mul, hcm]; grind
  have hpoly : Q.eq
      (Q.sub (Q.mul c M)
             (Q.mul α (Q.add (Q.mul (Q.ofNat 2) (Q.mul (Q.pow c 3) (Q.pow u 5))) (Q.mul (Q.sq α) S))))
      (polyDeg10 α c) := by
    unfold polyDeg10; dsimp only [M, S, u]
    simp only [Q.eq, Q.sub, Q.add, Q.mul, Q.sq, Q.pow, Q.one, hcm]; grind
  exact Q.eq_trans hfinal (Q.eq_trans (Q.sub_eq_sub (Q.eq_refl _) (Q.mul_eq_mul (Q.eq_refl α) hv0_clr)) hpoly)

private theorem poly10_int_id (n d : Int) :
    let u := 2 * n - d
    2 * n * n * n * (n * n - d * d) * (u * u * u * u * u) -
      d * d * d * d * d * d * (4 * n * (u * u * u) + (u * u + 2 * d * d) * (u * u + 2 * d * d)) =
    64 * n^10 - 160 * n^9 * d + 96 * n^8 * d^2 + 80 * n^7 * d^3 - 140 * n^6 * d^4 +
      78 * n^5 * d^5 - 68 * n^4 * d^6 + 82 * n^3 * d^7 - 64 * n^2 * d^8 + 28 * n * d^9 - 9 * d^10 := by
  dsimp only
  have hu2 : (2 * n - d) * (2 * n - d) = 4 * n^2 - 4 * n * d + d^2 := by grind
  have hu3 : (2 * n - d) * (2 * n - d) * (2 * n - d) = 8 * n^3 - 12 * n^2 * d + 6 * n * d^2 - d^3 := by grind
  have hu5 : (2 * n - d) * (2 * n - d) * (2 * n - d) * (2 * n - d) * (2 * n - d) =
      32 * n^5 - 80 * n^4 * d + 80 * n^3 * d^2 - 40 * n^2 * d^3 + 10 * n * d^4 - d^5 := by
    have h1 : (2 * n - d) * (2 * n - d) * (2 * n - d) * (2 * n - d) * (2 * n - d) =
        ((2 * n - d) * (2 * n - d) * (2 * n - d)) * ((2 * n - d) * (2 * n - d)) := by grind
    rw [h1, hu3, hu2]; grind
  have hsq : ((2 * n - d) * (2 * n - d) + 2 * d * d) * ((2 * n - d) * (2 * n - d) + 2 * d * d) =
      16 * n^4 - 32 * n^3 * d + 40 * n^2 * d^2 - 24 * n * d^3 + 9 * d^4 := by
    rw [hu2]; grind
  have hterm1 : 2 * n * n * n * (n * n - d * d) * ((2 * n - d) * (2 * n - d) * (2 * n - d) * (2 * n - d) * (2 * n - d)) =
      64 * n^10 - 160 * n^9 * d + 96 * n^8 * d^2 + 80 * n^7 * d^3 - 140 * n^6 * d^4 +
      78 * n^5 * d^5 - 20 * n^4 * d^6 + 2 * n^3 * d^7 := by
    rw [hu5]; grind
  have hterm2 : 4 * n * ((2 * n - d) * (2 * n - d) * (2 * n - d)) +
      ((2 * n - d) * (2 * n - d) + 2 * d * d) * ((2 * n - d) * (2 * n - d) + 2 * d * d) =
      48 * n^4 - 80 * n^3 * d + 64 * n^2 * d^2 - 28 * n * d^3 + 9 * d^4 := by
    rw [hu3, hsq]; grind
  rw [hterm1, hterm2]; grind

/-- Exact Degree-10 coefficient identity at `k = 1` (`α_1 = 1`):
    `2 c³ (c² - 1) (2c - 1)⁵ - (4c(2c - 1)³ + ((2c - 1)² + 2)²)`
    `= 64c¹⁰ - 160c⁹ + 96c⁸ + 80c⁷ - 140c⁶ + 78c⁵ - 68c⁴ + 82c³ - 64c² + 28c - 9`. -/
theorem deg10_k1_coeff_identity (c : Q) :
    Q.eq (polyDeg10 Q.one c)
         (evalPoly [64, -160, 96, 80, -140, 78, -68, 82, -64, 28, -9] c) := by
  cases c with
  | mk n d hd =>
    let D : Int := (d : Int)
    let u : Int := 2 * n - D
    have hcm : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
    have hd10 : 0 < d ^ 10 := Nat.pow_pos hd
    let P1 : Int := 2 * n * n * n * (n * n - D * D) * (u * u * u * u * u) -
      D * D * D * D * D * D * (4 * n * (u * u * u) + (u * u + 2 * D * D) * (u * u + 2 * D * D))
    let P2 : Int := 64 * n^10 - 160 * n^9 * D + 96 * n^8 * D^2 + 80 * n^7 * D^3 -
      140 * n^6 * D^4 + 78 * n^5 * D^5 - 68 * n^4 * D^6 + 82 * n^3 * D^7 -
      64 * n^2 * D^8 + 28 * n * D^9 - 9 * D^10
    have hpow_cast : ((d ^ 10 : Nat) : Int) = D ^ 10 := by
      simp only [D, Nat.pow_succ, Nat.pow_zero, hcm]; grind
    have h1 : Q.eq (polyDeg10 Q.one ⟨n, d, hd⟩) ⟨P1, d ^ 10, hd10⟩ := by
      have hu_eq : Q.eq (Q.sub (Q.mul (Q.ofNat 2) ⟨n, d, hd⟩) Q.one) ⟨u, d, hd⟩ := by
        simp only [Q.eq, Q.sub, Q.mul, Q.ofNat, Q.one, hcm, u, D]; grind
      have hc2_eq : Q.eq (Q.sub (Q.sq ⟨n, d, hd⟩) Q.one) ⟨n * n - D * D, d * d, Nat.mul_pos hd hd⟩ := by
        simp only [Q.eq, Q.sub, Q.sq, Q.mul, Q.one, hcm, D]; grind
      have hu2_eq : Q.eq (Q.sq (Q.sub (Q.mul (Q.ofNat 2) ⟨n, d, hd⟩) Q.one))
          ⟨u * u, d * d, Nat.mul_pos hd hd⟩ := by
        have h := Q.mul_eq_mul hu_eq hu_eq
        exact h
      have hu3_eq : Q.eq (Q.pow (Q.sub (Q.mul (Q.ofNat 2) ⟨n, d, hd⟩) Q.one) 3)
          ⟨u * u * u, d * d * d, Nat.mul_pos (Nat.mul_pos hd hd) hd⟩ := by
        have h := Q.pow_eq_pow hu_eq 3
        refine Q.eq_trans h ?_
        simp only [Q.eq, Q.pow, Q.mul, Q.one, hcm]; grind
      have hu5_eq : Q.eq (Q.pow (Q.sub (Q.mul (Q.ofNat 2) ⟨n, d, hd⟩) Q.one) 5)
          ⟨u * u * u * u * u, d * d * d * d * d,
           Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd hd) hd) hd) hd⟩ := by
        have h := Q.pow_eq_pow hu_eq 5
        refine Q.eq_trans h ?_
        simp only [Q.eq, Q.pow, Q.mul, Q.one, hcm]; grind
      have hc3_eq : Q.eq (Q.pow ⟨n, d, hd⟩ 3) ⟨n * n * n, d * d * d, Nat.mul_pos (Nat.mul_pos hd hd) hd⟩ := by
        simp only [Q.eq, Q.pow, Q.mul, Q.one, hcm]; grind
      have hterm1 : Q.eq
          (Q.mul (Q.ofNat 2) (Q.mul (Q.pow ⟨n, d, hd⟩ 3)
            (Q.mul (Q.sub (Q.sq ⟨n, d, hd⟩) Q.one) (Q.pow (Q.sub (Q.mul (Q.ofNat 2) ⟨n, d, hd⟩) Q.one) 5))))
          ⟨2 * n * n * n * (n * n - D * D) * (u * u * u * u * u), d ^ 10, hd10⟩ := by
        have hm := Q.mul_eq_mul (Q.eq_refl (Q.ofNat 2))
          (Q.mul_eq_mul hc3_eq (Q.mul_eq_mul hc2_eq hu5_eq))
        refine Q.eq_trans hm ?_
        simp only [Q.eq, Q.mul, Q.ofNat, hcm, hpow_cast]; dsimp only [D]; grind
      have hterm2a : Q.eq
          (Q.mul (Q.ofNat 4) (Q.mul ⟨n, d, hd⟩ (Q.pow (Q.sub (Q.mul (Q.ofNat 2) ⟨n, d, hd⟩) Q.one) 3)))
          ⟨4 * n * (u * u * u), d * d * d * d, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd hd) hd) hd⟩ := by
        have hm := Q.mul_eq_mul (Q.eq_refl (Q.ofNat 4)) (Q.mul_eq_mul (Q.eq_refl ⟨n, d, hd⟩) hu3_eq)
        refine Q.eq_trans hm ?_
        simp only [Q.eq, Q.mul, Q.ofNat, hcm]; grind
      have hterm2b : Q.eq
          (Q.sq (Q.add (Q.sq (Q.sub (Q.mul (Q.ofNat 2) ⟨n, d, hd⟩) Q.one)) (Q.mul (Q.ofNat 2) Q.one)))
          ⟨(u * u + 2 * D * D) * (u * u + 2 * D * D),
           d * d * d * d, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd hd) hd) hd⟩ := by
        have hsum : Q.eq (Q.add (Q.sq (Q.sub (Q.mul (Q.ofNat 2) ⟨n, d, hd⟩) Q.one)) (Q.mul (Q.ofNat 2) Q.one))
            ⟨u * u + 2 * D * D, d * d, Nat.mul_pos hd hd⟩ := by
          refine Q.eq_trans (Q.add_eq_add hu2_eq (Q.eq_refl _)) ?_
          simp only [Q.eq, Q.add, Q.mul, Q.ofNat, Q.one, hcm, D]; grind
        refine Q.eq_trans (Q.mul_eq_mul hsum hsum) ?_
        simp only [Q.eq, Q.mul, hcm]; grind
      have hterm2 : Q.eq
          (Q.mul (Q.pow Q.one 3)
            (Q.add (Q.mul (Q.ofNat 4) (Q.mul ⟨n, d, hd⟩ (Q.pow (Q.sub (Q.mul (Q.ofNat 2) ⟨n, d, hd⟩) Q.one) 3)))
                   (Q.sq (Q.add (Q.sq (Q.sub (Q.mul (Q.ofNat 2) ⟨n, d, hd⟩) Q.one)) (Q.mul (Q.ofNat 2) Q.one)))))
          ⟨D * D * D * D * D * D * (4 * n * (u * u * u) + (u * u + 2 * D * D) * (u * u + 2 * D * D)),
           d ^ 10, hd10⟩ := by
        have hm := Q.mul_eq_mul (Q.eq_refl (Q.pow Q.one 3)) (Q.add_eq_add hterm2a hterm2b)
        refine Q.eq_trans hm ?_
        simp only [Q.eq, Q.add, Q.mul, Q.pow, Q.one, hcm, hpow_cast]; dsimp only [D]; grind
      unfold polyDeg10
      refine Q.eq_trans (Q.sub_eq_sub hterm1 hterm2) ?_
      simp only [Q.eq, Q.sub, hcm, hpow_cast, P1]; grind
    have h2 : Q.eq (evalPoly [64, -160, 96, 80, -140, 78, -68, 82, -64, 28, -9] ⟨n, d, hd⟩)
        ⟨P2, d ^ 10, hd10⟩ := by
      have hstep : ∀ (acc a : Int) (k : Nat) (hk : 0 < d ^ k),
          Q.eq (Q.add (Q.mul ⟨acc, d ^ k, hk⟩ ⟨n, d, hd⟩) (Q.ofInt a))
               ⟨acc * n + a * D ^ (k + 1), d ^ (k + 1), Nat.pow_pos hd⟩ := by
        intro acc a k hk
        have hcast : ∀ m : Nat, ((d ^ m : Nat) : Int) = D ^ m := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => simp only [Nat.pow_succ, hcm, Int.pow_succ, ihm, D]
        simp only [Q.eq, Q.add, Q.mul, Q.ofInt, hcm, hcast, Int.pow_succ]; grind
      unfold evalPoly; dsimp only [List.foldl]
      have s0 : Q.eq (Q.add (Q.mul Q.zero ⟨n, d, hd⟩) (Q.ofInt 64)) ⟨64, d ^ 0, Nat.pow_pos hd⟩ := by
        simp only [Q.eq, Q.add, Q.mul, Q.zero, Q.ofInt, Nat.pow_zero, hcm]; grind
      have s1 := Q.eq_trans (Q.add_eq_add (Q.mul_eq_mul s0 (Q.eq_refl _)) (Q.eq_refl _)) (hstep 64 (-160) 0 _)
      have s2 := Q.eq_trans (Q.add_eq_add (Q.mul_eq_mul s1 (Q.eq_refl _)) (Q.eq_refl _)) (hstep _ 96 1 _)
      have s3 := Q.eq_trans (Q.add_eq_add (Q.mul_eq_mul s2 (Q.eq_refl _)) (Q.eq_refl _)) (hstep _ 80 2 _)
      have s4 := Q.eq_trans (Q.add_eq_add (Q.mul_eq_mul s3 (Q.eq_refl _)) (Q.eq_refl _)) (hstep _ (-140) 3 _)
      have s5 := Q.eq_trans (Q.add_eq_add (Q.mul_eq_mul s4 (Q.eq_refl _)) (Q.eq_refl _)) (hstep _ 78 4 _)
      have s6 := Q.eq_trans (Q.add_eq_add (Q.mul_eq_mul s5 (Q.eq_refl _)) (Q.eq_refl _)) (hstep _ (-68) 5 _)
      have s7 := Q.eq_trans (Q.add_eq_add (Q.mul_eq_mul s6 (Q.eq_refl _)) (Q.eq_refl _)) (hstep _ 82 6 _)
      have s8 := Q.eq_trans (Q.add_eq_add (Q.mul_eq_mul s7 (Q.eq_refl _)) (Q.eq_refl _)) (hstep _ (-64) 7 _)
      have s9 := Q.eq_trans (Q.add_eq_add (Q.mul_eq_mul s8 (Q.eq_refl _)) (Q.eq_refl _)) (hstep _ 28 8 _)
      have s10 := Q.eq_trans (Q.add_eq_add (Q.mul_eq_mul s9 (Q.eq_refl _)) (Q.eq_refl _)) (hstep _ (-9) 9 _)
      refine Q.eq_trans s10 ?_
      unfold Q.eq; dsimp only [P2]; congr 1; grind
    have h12 : Q.eq ⟨P1, d ^ 10, hd10⟩ ⟨P2, d ^ 10, hd10⟩ := by
      unfold Q.eq; dsimp only [P1, P2, u]; rw [poly10_int_id n D]
    exact Q.eq_trans h1 (Q.eq_trans h12 (Q.eq_symm h2))

/-- **Flagship Theorem 4 (Paper 9 Exact Algebraic Polynomial Laws):**
    Bundles:
      (1) Degree-6 (`d ≥ 2`) exact rational capacity-polynomial equivalence,
      (2) Degree-10 (`d = 1`, `γ = 1/2`) exact rational capacity-polynomial equivalence,
      (3) Exact Degree-10 `k = 1` coefficient identity `[64, -160, 96, 80, -140, 78, -68, 82, -64, 28, -9]`,
      (4) Exact rational sign checks at all four Paper 9 benchmarks (`4/3 < c*`, `47/39 < c*`, `39/34 > c*`, `1.6814 < c*`). -/
theorem thm_deg6_and_deg10_algebraic_laws :
    (∀ γ α c : Q, Q.lt Q.zero γ → Q.lt Q.zero c → Q.lt Q.zero (Q.sub c (Q.mul (Q.sub Q.one γ) α)) →
      Q.eq (Q.mul (Q.sub c (Q.mul α (v0Deg6 γ α c)))
                  (Q.mul γ (Q.mul (Q.pow c 3) (Q.sq (Q.sub c (Q.mul (Q.sub Q.one γ) α))))))
           (polyDeg6 γ α c)) ∧
    (∀ α c : Q, Q.lt Q.zero c → Q.lt Q.zero (Q.sub (Q.mul (Q.ofNat 2) c) α) →
      Q.eq (Q.mul (Q.sub c (Q.mul α (v0Deg10 α c)))
                  (Q.mul (Q.ofNat 2) (Q.mul (Q.pow c 4) (Q.pow (Q.sub (Q.mul (Q.ofNat 2) c) α) 5))))
           (polyDeg10 α c)) ∧
    (∀ c : Q, Q.eq (polyDeg10 Q.one c)
                   (evalPoly [64, -160, 96, 80, -140, 78, -68, 82, -64, 28, -9] c)) ∧
    (Q.lt (polyDeg10 Q.one ⟨4, 3, by decide⟩) Q.zero ∧
     Q.lt (polyDeg6 ⟨2, 3, by decide⟩ Q.one ⟨47, 39, by decide⟩) Q.zero ∧
     Q.lt Q.zero (polyDeg6 ⟨3, 4, by decide⟩ Q.one ⟨39, 34, by decide⟩) ∧
     Q.lt (polyDeg10 ⟨3, 2, by decide⟩ ⟨8407, 5000, by decide⟩) Q.zero) :=
  ⟨fun _ _ _ hγ hc hD => deg6_capacity_poly_equiv hγ hc hD,
   fun _ _ hc hu => deg10_capacity_poly_equiv hc hu,
   deg10_k1_coeff_identity,
   ⟨by decide, by decide, by decide, by decide⟩⟩

-- ============================================================================
-- Section 5: Formal Refutation of `4/3` at `γ = 1/2, k = 1` (`witness63`)
-- ============================================================================

/-- Boolean fast-path checker certifying `< 1` and strict split-shrinkage via `literalRunFast`. -/
def refutesFast (γ c : Q) (k : Nat) (rules : List Rule) : Bool :=
  match literalRunFast γ c k Q.one Q.zero rules with
  | some d_fast => decide (Q.lt d_fast Q.one) && allStrictShrinkFast γ c k Q.one Q.zero rules
  | none => false

theorem refutesFast_sound {γ c : Q} {k : Nat} {rules : List Rule}
    (h : refutesFast γ c k rules = true) :
    (∃ d_final, literalRun γ c k Q.one Q.zero rules = some d_final ∧ Q.lt d_final Q.one) ∧
    AllStrictShrink γ c k Q.one Q.zero rules := by
  unfold refutesFast at h
  cases hr : literalRunFast γ c k Q.one Q.zero rules with
  | none => rw [hr] at h; cases h
  | some d_fast =>
    rw [hr] at h
    have ⟨hltb, hstrb⟩ := Bool.and_eq_true_iff.mp h
    exact literalRunFast_sound hr (of_decide_eq_true hltb) hstrb

/-- Exact 63-rule witness (Paper 9) refuting `c = 4/3` at `γ = 1/2, k = 1`. -/
def witness63 : List Rule :=
  let D : Nat := 4402146206185578807938456843
  have hD : 0 < D := by decide
  let s (n : Int) : Rule := Rule.S ⟨n, D, hD⟩
  [ s 3852532255229636516280416790, s 3699792400536719359862404140,
    s 3093047140474212362766313560, s 2315000831286099818988949680, Rule.P 1,
    s 2302242100433941277426855040, Rule.P 1, s 2268218818161518499927936000, Rule.P 1,
    s 2177490065435057759930818560, Rule.P 1, s 1935546724831162453271838720, Rule.P 1, Rule.P 1,
    s 2575406249911573476896931840, Rule.P 1, s 2561212339164969581433323520, Rule.P 1,
    s 2523361910507359193530368000, Rule.P 1, s 2422427434087064825789153280, Rule.P 1,
    s 2153268830299613178479247360, Rule.P 1, Rule.P 1,
    s 3200257396911386116289986560, s 2395242683900218559881543680, Rule.P 1,
    s 2382041713811362486985687040, Rule.P 1, s 2346839126907746292596736000, Rule.P 1,
    s 2252965561831436440892866560, Rule.P 1, s 2002636054961276836349214720, Rule.P 1, Rule.P 1,
    s 2664674195708412455383203840, Rule.P 1, s 2649988299957416918274539520, Rule.P 1,
    s 2610825911288095485984768000, Rule.P 1, s 2506392874836571666545377280, Rule.P 1,
    s 2227904777632508148040335360, Rule.P 1, Rule.P 1,
    s 2969679052218507871213584384, Rule.P 1, s 2967383982107833223639728128, Rule.P 1,
    s 2961263795146034163442778112, Rule.P 1, s 2944943296581236669584244736, Rule.P 1,
    s 2901421967075110019294822400, Rule.P 1, s 2785365088392105618523029504, Rule.P 1,
    s 2475880078570760549798248448, Rule.P 1, Rule.P 1 ]

/-- **Flagship Theorem 5 (`thm_refute_four_thirds` -- Paper 9):**
    Formal refutation of `c = 4/3` at `γ = 1/2, k = 1` inside the exact literal stack machine
    via the 63-rule witness (`literalRun < 1`, strict split-shrinkage on every `'S'`). -/
theorem thm_refute_four_thirds :
    witness63.length = 63 ∧
    (∃ d_final, literalRun ⟨1, 2, by decide⟩ ⟨4, 3, by decide⟩ 1 Q.one Q.zero witness63 = some d_final ∧
      Q.lt d_final Q.one) ∧
    AllStrictShrink ⟨1, 2, by decide⟩ ⟨4, 3, by decide⟩ 1 Q.one Q.zero witness63 :=
  ⟨rfl, refutesFast_sound (by decide)⟩

-- ============================================================================
-- Section 6: Formal Refutation of `47/39` at `γ = 2/3, k = 1` (`witness31`)
-- ============================================================================

/-- Exact 31-rule witness (Paper 9) refuting `c = 47/39` at `γ = 2/3, k = 1`. -/
def witness31 : List Rule :=
  let D1 : Nat := 3590914648828538309
  let D2 : Nat := 184422939753182135868740102472898
  let D3 : Nat := 92211469876591067934370051236449
  have hD1 : 0 < D1 := by decide
  have hD2 : 0 < D2 := by decide
  have hD3 : 0 < D3 := by decide
  let s1 (n : Int) : Rule := Rule.S ⟨n, D1, hD1⟩
  let s2 (n : Int) : Rule := Rule.S ⟨n, D2, hD2⟩
  let s3 (n : Int) : Rule := Rule.S ⟨n, D3, hD3⟩
  [ s1 3356266301233578018, s2 157488878109780016918028466846147,
    s3 65212798092710598051726391327512, Rule.P 1,
    s2 129497655757219315877235134792439, Rule.P 1,
    s3 63071397104552412914301050106162, Rule.P 1,
    s2 114013679381306284883544205961139, Rule.P 1, Rule.P 1,
    s1 2691191463250420416, Rule.P 1, s1 2672044413654177276, Rule.P 1,
    s1 2602820465113913616, Rule.P 1, s1 2352549266545268076, Rule.P 1, Rule.P 1,
    s1 2833584149222316503, Rule.P 1, s1 2828018894244030448, Rule.P 1,
    s1 2807898357014842403, Rule.P 1, s1 2735154876263162548, Rule.P 1,
    s1 2472159215084012303, Rule.P 1, Rule.P 1 ]

/-- **Flagship Theorem 6 (`thm_refute_47_39` -- Paper 9):**
    Formal refutation of `c = 47/39` at `γ = 2/3, k = 1` inside the exact literal stack machine
    via the 31-rule witness (`literalRun < 1`, strict split-shrinkage on every `'S'`). -/
theorem thm_refute_47_39 :
    witness31.length = 31 ∧
    (∃ d_final, literalRun ⟨2, 3, by decide⟩ ⟨47, 39, by decide⟩ 1 Q.one Q.zero witness31 = some d_final ∧
      Q.lt d_final Q.one) ∧
    AllStrictShrink ⟨2, 3, by decide⟩ ⟨47, 39, by decide⟩ 1 Q.one Q.zero witness31 :=
  ⟨rfl, refutesFast_sound (by decide)⟩

-- ============================================================================
-- Section 7: Exact Continuous-Domain Ceiling Refuting `39/34` (`γ = 3/4, k = 1`)
-- ============================================================================

/-- Finite piecewise-linear homogeneous invariant `Ψ(d, y) = min_{(z, v) ∈ pcs} c * max(d/v, y/z)`. -/
def evalPieces (c : Q) : List (Q × Q) → Q → Q → Q
  | [], d, y => Q.mul c (Q.max d y)
  | [(z, v)], d, y => Q.mul c (Q.max (Q.div d v) (Q.div y z))
  | (z, v) :: rest, d, y => Q.min (Q.mul c (Q.max (Q.div d v) (Q.div y z))) (evalPieces c rest d y)

theorem evalPieces_le_mem {c d y : Q} :
    ∀ {pcs : List (Q × Q)} {p : Q × Q}, p ∈ pcs →
      Q.le (evalPieces c pcs d y) (Q.mul c (Q.max (Q.div d p.2) (Q.div y p.1)))
  | [], _, hp => by cases hp
  | [q], p, hp => by
    cases hp with
    | head => exact Q.le_refl _
    | tail _ hbot => cases hbot
  | q :: r :: rest, p, hp => by
    unfold evalPieces
    cases hp with
    | head => exact Q.min_le_left _ _
    | tail _ hp' => exact Q.le_trans (Q.min_le_right _ _) (evalPieces_le_mem hp')

theorem evalPieces_attained {c d y : Q} :
    ∀ {pcs : List (Q × Q)}, pcs ≠ [] →
      ∃ p ∈ pcs, Q.eq (evalPieces c pcs d y) (Q.mul c (Q.max (Q.div d p.2) (Q.div y p.1)))
  | [], hne => False.elim (hne rfl)
  | [q], _ => ⟨q, by simp, Q.eq_refl _⟩
  | q :: r :: rest, _ => by
    unfold evalPieces
    have ⟨p, hp, heq⟩ := evalPieces_attained (c := c) (d := d) (y := y) (pcs := r :: rest) (by simp)
    cases Q.le_total (Q.mul c (Q.max (Q.div d q.2) (Q.div y q.1))) (evalPieces c (r :: rest) d y) with
    | inl hle =>
      refine ⟨q, by simp, ?_⟩
      exact Q.le_antisymm_eq (Q.min_le_left _ _) (Q.le_min (Q.le_refl _) hle)
    | inr hge =>
      refine ⟨p, List.mem_cons_of_mem q hp, ?_⟩
      exact Q.eq_trans (Q.le_antisymm_eq (Q.min_le_right _ _) (Q.le_min hge (Q.le_refl _))) heq

theorem le_evalPieces {c d y x : Q} :
    ∀ {pcs : List (Q × Q)}, pcs ≠ [] →
      (∀ p ∈ pcs, Q.le x (Q.mul c (Q.max (Q.div d p.2) (Q.div y p.1)))) →
      Q.le x (evalPieces c pcs d y)
  | [], hne, _ => False.elim (hne rfl)
  | [q], _, h => h q (by simp)
  | q :: r :: rest, _, h => by
    unfold evalPieces
    exact Q.le_min (h q (by simp))
      (le_evalPieces (by simp) (fun p hp => h p (List.mem_cons_of_mem q hp)))

theorem lt_evalPieces {c d y x : Q} :
    ∀ {pcs : List (Q × Q)}, pcs ≠ [] →
      (∀ p ∈ pcs, Q.lt x (Q.mul c (Q.max (Q.div d p.2) (Q.div y p.1)))) →
      Q.lt x (evalPieces c pcs d y)
  | [], hne, _ => False.elim (hne rfl)
  | [q], _, h => h q (by simp)
  | q :: r :: rest, _, h => by
    have ⟨p, hp, heq⟩ := evalPieces_attained (c := c) (d := d) (y := y) (pcs := q :: r :: rest) (by simp)
    exact Q.lt_of_eq_right (h p hp) (Q.eq_symm heq)

/-- Computable pair-domination condition guaranteeing `Ψ ≤ T(Ψ)` over ALL exact rationals `(d, y, σ)`. -/
def pairDomOk (γ c : Q) (pcs : List (Q × Q)) (pj pi : Q × Q) : Bool :=
  let δ := Q.sub Q.one γ
  let Tb := Q.div pj.2 c
  let wj := Q.min pj.1 Tb
  let sji := Q.min (Q.mul Tb pi.2) (Q.div (Q.mul Tb pi.1) γ)
  let vnew := Q.add wj (Q.mul δ sji)
  let znew := Q.min wj (Q.mul Tb pi.1)
  pcs.any (fun pm => decide (Q.le vnew pm.2 ∧ Q.le znew pm.1))

def checkAllPairDom (γ c : Q) (pcs : List (Q × Q)) : Bool :=
  pcs.all (fun pj => pcs.all (fun pi => pairDomOk γ c pcs pj pi))

theorem pairDom_of_check {γ c : Q} {pcs : List (Q × Q)}
    (h : checkAllPairDom γ c pcs = true) :
    ∀ pj ∈ pcs, ∀ pi ∈ pcs,
      let δ := Q.sub Q.one γ
      let Tb := Q.div pj.2 c
      let wj := Q.min pj.1 Tb
      let sji := Q.min (Q.mul Tb pi.2) (Q.div (Q.mul Tb pi.1) γ)
      let vnew := Q.add wj (Q.mul δ sji)
      let znew := Q.min wj (Q.mul Tb pi.1)
      ∃ pm ∈ pcs, Q.le vnew pm.2 ∧ Q.le znew pm.1 := by
  intro pj hpj pi hpi
  have h1 : pcs.all (fun pi => pairDomOk γ c pcs pj pi) = true := (List.all_eq_true.mp h) pj hpj
  have h2 : pairDomOk γ c pcs pj pi = true := (List.all_eq_true.mp h1) pi hpi
  unfold pairDomOk at h2
  rcases List.any_eq_true.mp h2 with ⟨pm, hpm, hdec⟩
  exact ⟨pm, hpm, of_decide_eq_true hdec⟩

/-- **General Continuous-Domain Pair-Domination Theorem (Zero-Epsilon):**
    If every pair `(pj, pi) ∈ pcs × pcs` has its exact generated `(znew, vnew)` dominated
    by some `pm ∈ pcs`, `(1, 1) ∈ pcs`, and every `(z, v) ∈ pcs` has `0 < z, 0 < v ≤ c`,
    then `Ψ(d, y) = evalPieces c pcs d y` satisfies `PreFixedPoint γ c 1 (fun _ => Ψ)` over
    ALL exact rationals `d ≥ 0, y ≥ 0` and ALL `0 < σ ≤ d`! -/
theorem piecewise_prefixed_of_pair_dom {γ c : Q} {pcs : List (Q × Q)}
    (hγ0 : Q.lt Q.zero γ) (hγ1 : Q.lt γ Q.one) (hc0 : Q.lt Q.zero c)
    (hne : pcs ≠ []) (hone : (Q.one, Q.one) ∈ pcs)
    (hpos : ∀ p ∈ pcs, Q.lt Q.zero p.1 ∧ Q.lt Q.zero p.2 ∧ Q.le p.2 c)
    (hdom : checkAllPairDom γ c pcs = true) :
    PreFixedPoint γ c 1 (fun _ => evalPieces c pcs) := by
  have hpd := pairDom_of_check hdom
  have hδ0 : Q.le Q.zero (Q.sub Q.one γ) := Q.le_of_lt (Q.sub_pos_of_lt hγ1)
  have hcm : ∀ m n : Nat, ((m * n : Nat) : Int) = (m : Int) * (n : Int) := fun _ _ => rfl
  refine ⟨Nat.le_refl 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ d y hd _
    apply le_evalPieces hne
    intro p _
    exact Q.mul_nonneg (Q.le_of_lt hc0) (Q.le_trans (Q.div_nonneg hd) (Q.le_max_left _ _))
  · intro _ _ _ d1 d2 y1 y2 _ _ hd hy
    apply le_evalPieces hne
    intro p hp
    have ⟨hzp, hvp, _⟩ := hpos p hp
    exact Q.le_trans (evalPieces_le_mem hp)
      (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0)
        (Q.max_le_max (Q.div_le_div_of_pos_right hvp hd) (Q.div_le_div_of_pos_right hzp hy)))
  · intro _ _ _ d y _ _
    have hle := evalPieces_le_mem (c := c) (d := d) (y := y) hone
    have hd1 : Q.eq (Q.div d Q.one) d := by
      apply Q.le_antisymm_eq
      · rw [Q.div_le_iff (by unfold Q.lt Q.zero Q.one; decide)]; exact Q.le_of_eq (Q.eq_symm (Q.mul_one_eq d))
      · rw [Q.le_div_iff (by unfold Q.lt Q.zero Q.one; decide)]; exact Q.le_of_eq (Q.mul_one_eq d)
    have hy1 : Q.eq (Q.div y Q.one) y := by
      apply Q.le_antisymm_eq
      · rw [Q.div_le_iff (by unfold Q.lt Q.zero Q.one; decide)]; exact Q.le_of_eq (Q.eq_symm (Q.mul_one_eq y))
      · rw [Q.le_div_iff (by unfold Q.lt Q.zero Q.one; decide)]; exact Q.le_of_eq (Q.mul_one_eq y)
    exact Q.le_of_eq_right hle (Q.mul_eq_mul (Q.eq_refl c) (Q.max_eq_max hd1 hy1))
  · intro j hj1 hjk d y σ _ hy0 _ _
    unfold T_step
    have hj_not_lt : ¬ (j < 1) := by omega
    simp only [hj_not_lt, ite_false]
    let δ := Q.sub Q.one γ
    let w := Q.sub d (Q.mul δ σ)
    let yh := Q.max y w
    let y2 := Q.max y (Q.mul γ σ)
    let d1 := Q.max (evalPieces c pcs σ y2) (Q.mul c yh)
    apply le_evalPieces hne
    intro pj hpj
    have ⟨hzj, hvj, _⟩ := hpos pj hpj
    have ⟨pi, hpi, hpi_eq⟩ := evalPieces_attained (c := c) (d := σ) (y := y2) hne
    have ⟨hzi, hvi, _⟩ := hpos pi hpi
    have ⟨pm, hpm, hv_dom, hz_dom⟩ := hpd pj hpj pi hpi
    have ⟨hzm, hvm, _⟩ := hpos pm hpm
    let R := Q.max (Q.div d1 pj.2) (Q.div yh pj.1)
    let Tb := Q.div pj.2 c
    let wj := Q.min pj.1 Tb
    let sji := Q.min (Q.mul Tb pi.2) (Q.div (Q.mul Tb pi.1) γ)
    let vnew := Q.add wj (Q.mul δ sji)
    let znew := Q.min wj (Q.mul Tb pi.1)
    have hR0 : Q.le Q.zero R :=
      Q.le_trans (Q.div_nonneg (Q.le_trans hy0 (Q.le_max_left y w))) (Q.le_max_right _ _)
    have hyh_zj : Q.le yh (Q.mul R pj.1) := (Q.div_le_iff hzj).mp (Q.le_max_right _ _)
    have hcyh_le : Q.le (Q.mul c yh) (Q.mul R pj.2) :=
      (Q.div_le_iff hvj).mp (Q.le_trans (Q.div_le_div_of_pos_right hvj (Q.le_max_right _ _)) (Q.le_max_left _ _))
    have hyh_Tb : Q.le yh (Q.mul R Tb) := by
      have h1 : Q.le (Q.mul yh c) (Q.mul (Q.mul R Tb) c) := by
        have hL : Q.eq (Q.mul yh c) (Q.mul c yh) := Q.mul_comm_eq yh c
        have hR : Q.eq (Q.mul (Q.mul R Tb) c) (Q.mul R pj.2) :=
          Q.eq_trans (Q.mul_assoc_eq R Tb c) (Q.mul_eq_mul (Q.eq_refl R) (Q.div_mul_cancel hc0))
        exact Q.le_of_eq_left hL (Q.le_of_eq_right hcyh_le (Q.eq_symm hR))
      have h2 := Q.div_le_div_of_pos_right hc0 h1
      have hcan : ∀ x : Q, Q.eq (Q.div (Q.mul x c) c) x := fun x => by
        apply Q.le_antisymm_eq
        · rw [Q.div_le_iff hc0]; exact Q.le_refl _
        · rw [Q.le_div_iff hc0]; exact Q.le_refl _
      exact Q.le_of_eq_left (Q.eq_symm (hcan yh)) (Q.le_of_eq_right h2 (hcan (Q.mul R Tb)))
    have hyh_wj : Q.le yh (Q.mul R wj) :=
      Q.le_of_eq_right (Q.le_min hyh_zj hyh_Tb) (Q.eq_symm (Q.mul_min_of_nonneg_eq hR0 pj.1 Tb))
    have hd1_pi : Q.le (Q.mul c (Q.max (Q.div σ pi.2) (Q.div y2 pi.1))) (Q.mul R pj.2) :=
      (Q.div_le_iff hvj).mp (Q.le_trans (Q.div_le_div_of_pos_right hvj
        (Q.le_of_eq_left (Q.eq_symm hpi_eq) (Q.le_max_left _ _))) (Q.le_max_left _ _))
    have hσ_vi : Q.le σ (Q.mul R (Q.mul Tb pi.2)) := by
      have h1 : Q.le (Q.mul c (Q.div σ pi.2)) (Q.mul R pj.2) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) (Q.le_max_left _ _)) hd1_pi
      have h2 : Q.le (Q.mul c σ) (Q.mul (Q.mul R pj.2) pi.2) := by
        have hm := Q.mul_le_mul_of_nonneg_right (Q.le_of_lt hvi) h1
        have hL : Q.eq (Q.mul (Q.mul c (Q.div σ pi.2)) pi.2) (Q.mul c σ) :=
          Q.eq_trans (Q.mul_assoc_eq c (Q.div σ pi.2) pi.2) (Q.mul_eq_mul (Q.eq_refl c) (Q.div_mul_cancel hvi))
        exact Q.le_of_eq_left (Q.eq_symm hL) hm
      have h3 : Q.le (Q.mul σ c) (Q.mul (Q.mul R (Q.mul Tb pi.2)) c) := by
        have hR : Q.eq (Q.mul (Q.mul R (Q.mul Tb pi.2)) c) (Q.mul (Q.mul R pj.2) pi.2) := by
          have ha : Q.eq (Q.mul (Q.mul R (Q.mul Tb pi.2)) c) (Q.mul (Q.mul R (Q.mul Tb c)) pi.2) := by
            simp only [Q.eq, Q.mul, hcm]; grind
          exact Q.eq_trans ha (Q.mul_eq_mul (Q.mul_eq_mul (Q.eq_refl R) (Q.div_mul_cancel hc0)) (Q.eq_refl pi.2))
        exact Q.le_of_eq_left (Q.mul_comm_eq σ c) (Q.le_of_eq_right h2 (Q.eq_symm hR))
      have h4 := Q.div_le_div_of_pos_right hc0 h3
      have hcan : ∀ x : Q, Q.eq (Q.div (Q.mul x c) c) x := fun x => by
        apply Q.le_antisymm_eq
        · rw [Q.div_le_iff hc0]; exact Q.le_refl _
        · rw [Q.le_div_iff hc0]; exact Q.le_refl _
      exact Q.le_of_eq_left (Q.eq_symm (hcan σ)) (Q.le_of_eq_right h4 (hcan _))
    have hy2_zi : Q.le y2 (Q.mul R (Q.mul Tb pi.1)) := by
      have h1 : Q.le (Q.mul c (Q.div y2 pi.1)) (Q.mul R pj.2) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) (Q.le_max_right _ _)) hd1_pi
      have h2 : Q.le (Q.mul c y2) (Q.mul (Q.mul R pj.2) pi.1) := by
        have hm := Q.mul_le_mul_of_nonneg_right (Q.le_of_lt hzi) h1
        have hL : Q.eq (Q.mul (Q.mul c (Q.div y2 pi.1)) pi.1) (Q.mul c y2) :=
          Q.eq_trans (Q.mul_assoc_eq c (Q.div y2 pi.1) pi.1) (Q.mul_eq_mul (Q.eq_refl c) (Q.div_mul_cancel hzi))
        exact Q.le_of_eq_left (Q.eq_symm hL) hm
      have h3 : Q.le (Q.mul y2 c) (Q.mul (Q.mul R (Q.mul Tb pi.1)) c) := by
        have hR : Q.eq (Q.mul (Q.mul R (Q.mul Tb pi.1)) c) (Q.mul (Q.mul R pj.2) pi.1) := by
          have ha : Q.eq (Q.mul (Q.mul R (Q.mul Tb pi.1)) c) (Q.mul (Q.mul R (Q.mul Tb c)) pi.1) := by
            simp only [Q.eq, Q.mul, hcm]; grind
          exact Q.eq_trans ha (Q.mul_eq_mul (Q.mul_eq_mul (Q.eq_refl R) (Q.div_mul_cancel hc0)) (Q.eq_refl pi.1))
        exact Q.le_of_eq_left (Q.mul_comm_eq y2 c) (Q.le_of_eq_right h2 (Q.eq_symm hR))
      have h4 := Q.div_le_div_of_pos_right hc0 h3
      have hcan : ∀ x : Q, Q.eq (Q.div (Q.mul x c) c) x := fun x => by
        apply Q.le_antisymm_eq
        · rw [Q.div_le_iff hc0]; exact Q.le_refl _
        · rw [Q.le_div_iff hc0]; exact Q.le_refl _
      exact Q.le_of_eq_left (Q.eq_symm (hcan y2)) (Q.le_of_eq_right h4 (hcan _))
    have hσ_zi : Q.le σ (Q.mul R (Q.div (Q.mul Tb pi.1) γ)) := by
      have h1 : Q.le (Q.mul σ γ) (Q.mul R (Q.mul Tb pi.1)) :=
        Q.le_of_eq_left (Q.mul_comm_eq σ γ) (Q.le_trans (Q.le_max_right y (Q.mul γ σ)) hy2_zi)
      have h3 : Q.le σ (Q.div (Q.mul R (Q.mul Tb pi.1)) γ) :=
        Q.le_of_eq_left (by
          apply Q.le_antisymm_eq
          · rw [Q.le_div_iff hγ0]; exact Q.le_refl _
          · rw [Q.div_le_iff hγ0]; exact Q.le_refl _) (Q.div_le_div_of_pos_right hγ0 h1)
      exact Q.le_of_eq_right h3 (Q.eq_symm (Q.mul_div_assoc_eq hγ0))
    have hσ_sji : Q.le σ (Q.mul R sji) :=
      Q.le_of_eq_right (Q.le_min hσ_vi hσ_zi) (Q.eq_symm (Q.mul_min_of_nonneg_eq hR0 _ _))
    have hd_vm : Q.le d (Q.mul R pm.2) := by
      have hw_le : Q.le w (Q.mul R wj) := Q.le_trans (Q.le_max_right y w) hyh_wj
      have hδσ_le : Q.le (Q.mul δ σ) (Q.mul δ (Q.mul R sji)) := Q.mul_le_mul_of_nonneg_left hδ0 hσ_sji
      have hsum : Q.le d (Q.add (Q.mul R wj) (Q.mul δ (Q.mul R sji))) :=
        Q.le_of_eq_left (Q.eq_symm (Q.sub_add_cancel_eq d (Q.mul δ σ))) (Q.add_le_add hw_le hδσ_le)
      have hfact : Q.eq (Q.add (Q.mul R wj) (Q.mul δ (Q.mul R sji))) (Q.mul R vnew) := by
        dsimp only [vnew]; simp only [Q.eq, Q.add, Q.mul, hcm]; grind
      exact Q.le_trans (Q.le_of_eq_right hsum hfact) (Q.mul_le_mul_of_nonneg_left hR0 hv_dom)
    have hy_zm : Q.le y (Q.mul R pm.1) := by
      have hy_wj : Q.le y (Q.mul R wj) := Q.le_trans (Q.le_max_left y w) hyh_wj
      have hy_zi : Q.le y (Q.mul R (Q.mul Tb pi.1)) := Q.le_trans (Q.le_max_left y _) hy2_zi
      have hy_zn : Q.le y (Q.mul R znew) :=
        Q.le_of_eq_right (Q.le_min hy_wj hy_zi) (Q.eq_symm (Q.mul_min_of_nonneg_eq hR0 _ _))
      exact Q.le_trans hy_zn (Q.mul_le_mul_of_nonneg_left hR0 hz_dom)
    exact Q.le_trans (evalPieces_le_mem hpm)
      (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0)
        (Q.max_le ((Q.div_le_iff hvm).mpr hd_vm) ((Q.div_le_iff hzm).mpr hy_zm)))
  · intro d hd
    apply le_evalPieces hne
    intro p hp
    have ⟨_, hvp, hvle⟩ := hpos p hp
    have h1 : Q.le d (Q.mul c (Q.div d p.2)) := by
      have hm : Q.le (Q.mul d p.2) (Q.mul d c) := Q.mul_le_mul_of_nonneg_left hd hvle
      have h2 : Q.le d (Q.div (Q.mul c d) p.2) :=
        (Q.le_div_iff hvp).mpr (Q.le_of_eq_right hm (Q.mul_comm_eq d c))
      exact Q.le_of_eq_right h2 (Q.eq_symm (Q.mul_div_assoc_eq hvp))
    exact Q.le_trans h1 (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) (Q.le_max_left _ _))

/-- Exact 4-piece piecewise-linear monotone invariant for `γ = 3/4, k = 1, c = 39/34` (Paper 9). -/
def pcs39_34 : List (Q × Q) :=
  [ (⟨181741696, 220725999, by decide⟩, ⟨759025078, 662177997, by decide⟩),
    (⟨78608, 92781, by decide⟩,         ⟨165818, 145119, by decide⟩),
    (⟨34, 39, by decide⟩,               ⟨68, 61, by decide⟩),
    (Q.one,                              Q.one) ]

def psi39_34 (d y : Q) : Q :=
  evalPieces ⟨39, 34, by decide⟩ pcs39_34 d y

theorem pcs39_34_pairDom :
    checkAllPairDom ⟨3, 4, by decide⟩ ⟨39, 34, by decide⟩ pcs39_34 = true := by
  decide

theorem pcs39_34_pos_lt_c :
    ∀ p ∈ pcs39_34, Q.lt Q.zero p.1 ∧ Q.lt Q.zero p.2 ∧ Q.lt p.2 ⟨39, 34, by decide⟩ := by
  intro p hp
  simp only [pcs39_34, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩

/-- **Flagship Theorem 7 (`thm_refute_39_34_ceiling` -- Paper 9 Exact Continuous Ceiling):**
    For `γ = 3/4, k = 1, c = 39/34`, over ALL exact rationals `(d, y) ≥ (0, 0)` and ALL `0 < σ ≤ d`:
      (1) `ψ39_34 d y ≤ (39/34) * max d y`,
      (2) `ψ39_34 d y ≤ T_step (3/4) (39/34) 1 (fun _ => ψ39_34) 1 d y σ`,
      (3) `1 < ψ39_34 1 0` (`25824941883 / 25806852652 > 1`),
      (4) NO stack-machine proof `rules : List Rule` of ARBITRARY length can refute `c = 39/34`:
          if `literalRun (3/4) (39/34) 1 1 0 rules = some d_final`, then `1 ≤ d_final`
          (and for any non-empty proof `rules ≠ []`, strictly `1 < d_final`)! -/
theorem thm_refute_39_34_ceiling :
    (∀ d y : Q, Q.le Q.zero d → Q.le Q.zero y → Q.le (psi39_34 d y) (Q.mul ⟨39, 34, by decide⟩ (Q.max d y))) ∧
    (∀ d y σ : Q, Q.le Q.zero d → Q.le Q.zero y → Q.lt Q.zero σ → Q.le σ d →
      Q.le (psi39_34 d y) (T_step ⟨3, 4, by decide⟩ ⟨39, 34, by decide⟩ 1 (fun _ => psi39_34) 1 d y σ)) ∧
    Q.lt Q.one (psi39_34 Q.one Q.zero) ∧
    (∀ (rules : List Rule) (d_final : Q),
      literalRun ⟨3, 4, by decide⟩ ⟨39, 34, by decide⟩ 1 Q.one Q.zero rules = some d_final →
      Q.le Q.one d_final ∧ (rules ≠ [] → Q.lt Q.one d_final)) := by
  have hγ0 : Q.lt Q.zero ⟨3, 4, by decide⟩ := by decide
  have hγ1 : Q.lt ⟨3, 4, by decide⟩ Q.one := by decide
  have hc0 : Q.lt Q.zero ⟨39, 34, by decide⟩ := by decide
  have hp : PreFixedPoint ⟨3, 4, by decide⟩ ⟨39, 34, by decide⟩ 1 (fun _ => psi39_34) :=
    piecewise_prefixed_of_pair_dom hγ0 hγ1 hc0 (by decide) (by simp [pcs39_34])
      (fun p h => let ⟨h1, h2, h3⟩ := pcs39_34_pos_lt_c p h; ⟨h1, h2, Q.le_of_lt h3⟩)
      pcs39_34_pairDom
  have hpsi10 : Q.lt Q.one (psi39_34 Q.one Q.zero) := by
    unfold psi39_34
    apply lt_evalPieces (by decide)
    intro p hmem
    have ⟨_, hvp, hvlt⟩ := pcs39_34_pos_lt_c p hmem
    have h1 : Q.lt Q.one (Q.mul ⟨39, 34, by decide⟩ (Q.div Q.one p.2)) := by
      have h2 : Q.lt Q.one (Q.div ⟨39, 34, by decide⟩ p.2) :=
        (Q.lt_div_iff hvp).mpr (Q.lt_of_eq_left (Q.one_mul_eq p.2) hvlt)
      have h3 : Q.eq (Q.div ⟨39, 34, by decide⟩ p.2) (Q.mul ⟨39, 34, by decide⟩ (Q.div Q.one p.2)) :=
        Q.eq_trans (Q.div_eq_div hvp (Q.eq_symm (Q.mul_one_eq _)) (Q.eq_refl p.2))
          (Q.eq_symm (Q.mul_div_assoc_eq hvp))
      exact Q.lt_of_eq_right h2 h3
    exact Q.lt_of_lt_of_le h1 (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hc0) (Q.le_max_left _ _))
  refine ⟨fun d y hd hy => hp.le_cmax 1 (Nat.le_refl 1) (Nat.le_refl 1) d y hd hy,
          fun d y σ hd hy hσ0 hσd => hp.le_T 1 (Nat.le_refl 1) (Nat.le_refl 1) d y σ hd hy hσ0 hσd,
          hpsi10, fun rules d_final hrun => ?_⟩
  have ⟨hge1, hgePsi⟩ := lemma_stack_machine_sound (Q.le_of_lt hγ0) (Q.le_of_lt hγ1)
    (Q.le_of_lt hc0) hp (by unfold Q.le Q.zero Q.one; decide) hrun
  exact ⟨hge1, fun hne => Q.lt_of_lt_of_le hpsi10 (hgePsi hne)⟩

-- ============================================================================
-- Section 8: Formal `Σ₂SAT` Upgrade Witness (`d = 1`, `γ = 1/2, k = 2, c = 1.6814`)
-- ============================================================================

/-- Exact 38-rule witness (Paper 9) refuting `c = 8407/5000` (`1.6814`) at `γ = 1/2, k = 2`. -/
def witness38 : List Rule :=
  let D1 : Nat := 692785328375581804065010996155196849
  let D2 : Nat := 4849497298629072628455076973086377943
  let D3 : Nat := 1385570656751163608130021992310393698
  let D4 : Nat := 5195889962816863530487582471163976367500
  have hD1 : 0 < D1 := by decide
  have hD2 : 0 < D2 := by decide
  have hD3 : 0 < D3 := by decide
  have hD4 : 0 < D4 := by decide
  let s1 (n : Int) : Rule := Rule.S ⟨n, D1, hD1⟩
  let s2 (n : Int) : Rule := Rule.S ⟨n, D2, hD2⟩
  let s3 (n : Int) : Rule := Rule.S ⟨n, D3, hD3⟩
  let s4 (n : Int) : Rule := Rule.S ⟨n, D4, hD4⟩
  [ s1 650719880753423511718173498787500000,
    s1 599496332531763847393125000000000000,
    s2 3715253171101769227734375000000000000,
    s2 2476835447401179485156250000000000000, Rule.P 2,
    s2 3651406758177761736914062500000000000,
    s2 2434271172118507824609375000000000000, Rule.P 2,
    s2 3508271613257193476827031250000000000,
    s2 2338847742171462317884687500000000000, Rule.P 2,
    s1 374527485113056832503934625000000000, Rule.P 2,
    s1 557517597963104340301009359375000000,
    s1 371678398642069560200672906250000000, Rule.P 2,
    s1 547936689978468340999600851562500000,
    s1 365291126652312227333067234375000000, Rule.P 2,
    s1 526457571731312382032416498181250000,
    s1 350971714487541588021610998787500000, Rule.P 2,
    s1 393415893826234950733024488907535000, Rule.P 2,
    s1 588128191761122795913166257775365000,
    s1 392085461174081863942110838516910000, Rule.P 2,
    s1 583654212838462395652681834241771250,
    s1 389102808558974930435121222827847500, Rule.P 2,
    s1 573624148624380799655377154602591875,
    s1 382416099082920533103584769735061250, Rule.P 2,
    s3 1102276163996610144617772740284340547,
    s1 367425387998870048205924246761446849, Rule.P 2,
    s4 3088945236906500495267205142523483659543, Rule.P 2 ]

/-- **Flagship Theorem 8 (`thm_sigma2_d1_beats_16814` -- Paper 9):**
    Formal refutation of `c = 8407/5000` (`1.6814`) at `γ = 1/2, k = 2` (`Σ₂SAT` on
    non-oblivious 1-tape TMs) via the 38-rule witness (`literalRun < 1`,
    strict split-shrinkage on every `'S'` step). -/
theorem thm_sigma2_d1_beats_16814 :
    witness38.length = 38 ∧
    (∃ d_final, literalRun ⟨1, 2, by decide⟩ ⟨8407, 5000, by decide⟩ 2 Q.one Q.zero witness38 = some d_final ∧
      Q.lt d_final Q.one) ∧
    AllStrictShrink ⟨1, 2, by decide⟩ ⟨8407, 5000, by decide⟩ 2 Q.one Q.zero witness38 :=
  ⟨rfl, refutesFast_sound (by decide)⟩

end SeparatorAlternationLaws

#print axioms SeparatorAlternationLaws.thm_tree_stack_equivalence_and_T_mono
#print axioms SeparatorAlternationLaws.literalRun_flattenTree_root
#print axioms SeparatorAlternationLaws.lemma_stack_machine_sound
#print axioms SeparatorAlternationLaws.thm_alpha_scaling_law
#print axioms SeparatorAlternationLaws.ceiling_one_over_gamma
#print axioms SeparatorAlternationLaws.thm_deg6_and_deg10_algebraic_laws
#print axioms SeparatorAlternationLaws.thm_refute_four_thirds
#print axioms SeparatorAlternationLaws.thm_refute_47_39
#print axioms SeparatorAlternationLaws.thm_refute_39_34_ceiling
#print axioms SeparatorAlternationLaws.thm_sigma2_d1_beats_16814
