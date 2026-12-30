/-
  AlgebraicAlternationAndFrobeniusLaws.lean
  =========================================
  Pure Lean 4.37.1 (zero Mathlib, zero `import`s, zero `sorry`, zero `admit`,
  zero `axiom`, zero `unsafe`, zero `partial`, zero `opaque`, zero `native_decide`,
  standard Lean axioms only!) formal mechanization of the core algebraic,
  modular-arithmetic, combinatorial, and polynomial-certificate results
  of Paper 17 (Sections 2–5):

  SCOPE STATEMENT:
    This module mechanizes the exact parametric algebraic, bit-submask,
    recurrence, and rational polynomial-certificate theorems underlying
    Paper 17 (Theorem 2.3, Theorem 3.3, Theorem 3.4, Lemma 4.1, Theorem 4.2,
    Theorem 5.3, Corollary 5.4, Theorem 5.5, and Theorem 5.6). It does NOT
    claim to mechanize Turing-machine simulation
    semantics, finite-field catalytic evaluators, or analytic real-number roots.

  SIX PARAMETRIC FLAGSHIP THEOREMS:
    1. `frobenius_cyclic_value_and_rotation_law` (Paper 17 Thm. 5.3 & Cor. 5.4):
       For ANY `k ≥ 1` (`n = 2^k - 1`), exact modular reduction `red k`, cyclic
       rotation `rot k s x = red k (2^(k-s) * x)`, exact scaling identity
       `2^s * rot k s x = x + (2^k - 1) * (x % 2^s)`, list prefix identity
       `2^r * V_rot k r E = V_rot k 0 E + (2^k - 1) * P_pref k r E`, 2-adic
       rotation lower bound `x ≤ 2^s * rot k s x`, AND full iff characterization:
       `Val_min(E) ≤ 2^k - 2` iff NO nonempty bit-submask of `E` sums to
       `0 (mod 2^k - 1)` (proved via binary interval coverage `[0, P_k]`).
    2. `lucas_fibonacci_rhalf_recombination_law` (Paper 17 Theorem 5.5):
       Exact Lucas-Fibonacci identity `lucas n = fib (n - 1) + fib (n + 1)`
       (`n ≥ 1`), plain `all_A` weight `∑_{q=0}^m fib(m + 1 - q) = fib(m + 3) - 1`,
       exact `R_half` single-halving recombination degree reduction from
       `fib (r + 3) - 1` down to `lucas (r + 1) + 1` across all branches
       (plus pure dirty-history interference), strict improvement `lucas (r + 1) + 1 <
       fib (r + 3) - 1` for EVERY `r ≥ 5`, and concrete winners `k = 5, 7, 12`.
    3. `nonwrapping_frobenius_composed_round_barrier` (Paper 17 Theorem 5.6):
       Exact Fibonacci exponential lower bounds `2^(2*k) ≤ fib (3*k + 2)` and
       `3 * 2^(9*q) ≤ fib (13*q + 4)`, relay-flat `all_A` recurrence lower bound,
       and unconditional non-wrapping Frobenius barrier: for EVERY `k ≥ 2`,
       exactness of any non-wrapping composed-round exponent list with total
       weight `≥ fib (R + 2) - 1` forces `fib (R + 2) - 1 ≤ 2^(k-1) * (2^k - 2)`,
       `fib (R + 2) < 2^(2*k - 1)`, `R < 3 * k`, and `9 * R ≤ 26 * k + 87`.
    4. `s4plus_k3_shortened_and_subcase2c_closure` (Paper 17 Theorem 3.3):
       Over exact rationals `Q`: `(G3)` recurrence identity,
       shortened `h ≥ 2` identity `(c+1)(G(c+2) - 3u) - 6(cG - 1) = 3c + u(c^2 - 9c + 5)`
       and strict positivity for ALL `c > 1, 0 < u ≤ c^{-2}`, plus the corrected
       `h = 1` Sub-case 2c certificate `(4c+5)^2 φ(c, e_1) = -t(135 + 803t + 616t^2 + 48t^3) < 0`
       forcing `M_1 < 1/c` for ALL `c > 1, 0 < e ≤ e_1`, plus Sub-cases 2a/2b.
    5. `s4plus_all_k5_onset_and_miracle_identities` (Paper 17 Lem. 4.1 & Thm. 4.2):
       Exact sharp onset polynomial `Phi k j = k^2*j - k*j^2 + 2*k*j - j^2 - 2*k^2`
       (`Phi 4 2 = -4 < 0`, `Phi 4 3 = -5 < 0`, `∀ k ≥ 5, Phi k 3 = (k-5)(k+2)+1 ≥ 1`),
       universal miracle identity `c^2 * (T_0 - T_1) = eps^2` and `T_0 - T_1 = 1/10201`
       at `c = 101/100`, AND ALL 9 strictly positive polynomial certificates in
       `d = k - 5 ≥ 0` yielding `0 < tau`, `1/c < nu_norm < 1`, `e*c < rho_min < 1`,
       `e*c < mu_1`, and `e*c < 1 < e*c^2` for EVERY integer `k ≥ 5`.
    6. `s4plus_tau0_theta0_and_b1plus_cubic_law` (Paper 17 Thm. 3.4 & Thm. 2.3):
       (a) For EVERY `k ≥ 2` and rational `c > 1, e > 0`, depth-0 `(H3)` at
       `tau = theta = 0` forces `1 ≤ e*c ∨ (k - 1) ≤ c`;
       (b) For the `B.1+` universal cubic `P(c) = c^3 - δβ c^2 - (1+δ)β c + δβ^2`,
       exact `2 cos(π/7)` minimal polynomial `c^3 - c^2 - 2c + 1` and cyclotomic
       identity at `k = 1, δ = 1, β = 1`, exact endpoint signs `P(0) = δβ^2 > 0`,
       `P(β_k) = -δ^k β_k^2 < 0`, `P(1 + δβ_k) = δ^k > 0`, universal strict
       monotonicity & root uniqueness on `[β, ∞)` for ALL `δ > 0, β ≥ 1`, and
       Section 2 standing assumptions `0 < c - δβ < 1 ∧ β < c(c - δβ)`.
-/

namespace AlgebraicAlternationAndFrobeniusLaws

-- ============================================================================
-- Section 0: Core `sumRange` and Exact Rational `Q` Arithmetic (Zero Imports)
-- ============================================================================

section CoreHelpers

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

theorem sumRange_mul_left (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Nat.mul_add]

theorem sumRange_mul_right (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Nat.add_mul]

theorem sumRange_split (a b : Nat) (f : Nat → Nat) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRange]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1]
    simp only [sumRange, ih]
    omega

theorem sumRange_pos_of_mem {n j : Nat} {f : Nat → Nat} (hj : j < n) (hf : 0 < f j) :
    0 < sumRange n f := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumRange]
    by_cases hjk : j = k
    · subst hjk; omega
    · have hlt : j < k := by omega
      have := ih hlt
      omega

theorem exists_pos_of_sumRange_pos {n : Nat} {f : Nat → Nat} (h : 0 < sumRange n f) :
    ∃ j, j < n ∧ 0 < f j := by
  induction n with
  | zero => simp [sumRange] at h
  | succ k ih =>
    simp only [sumRange] at h
    by_cases hfk : 0 < f k
    · exact ⟨k, Nat.lt_succ_self k, hfk⟩
    · have hlt : 0 < sumRange k f := by omega
      obtain ⟨j, hj, hfj⟩ := ih hlt
      exact ⟨j, Nat.lt_succ_of_lt hj, hfj⟩

end CoreHelpers

section ExactRationals

/-- Exact signed rational `num / den` with strictly positive denominator `den > 0`. -/
structure Q where
  num  : Int
  den  : Nat
  hpos : 0 < den

namespace Q

def zero : Q := ⟨0, 1, Nat.zero_lt_one⟩
def one  : Q := ⟨1, 1, Nat.zero_lt_one⟩
def ofInt (z : Int) : Q := ⟨z, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩

def mkPos (z : Int) (d : Nat) (hd : 0 < d) : Q := ⟨z, d, hd⟩

def neg (a : Q) : Q := ⟨-a.num, a.den, a.hpos⟩

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hpos b.hpos⟩

def sub (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hpos b.hpos⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hpos b.hpos⟩

def pow (a : Q) : Nat → Q
  | 0 => one
  | n + 1 => mul a (pow a n)

/-- Exact rational division by a strictly positive numerator rational `b` (`b.num > 0`). -/
def divPos (a b : Q) (hb : 0 < b.num) : Q :=
  ⟨a.num * (b.den : Int), a.den * b.num.toNat,
    Nat.mul_pos a.hpos (by omega)⟩

def eqv (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def le  (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt  (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

theorem den_pos_int (a : Q) : (0 : Int) < (a.den : Int) := by
  have := a.hpos; omega

theorem eqv_refl (a : Q) : eqv a a := rfl

theorem eqv_symm {a b : Q} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : Q} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at hab hbc ⊢
  have hbd : (0 : Int) < (b.den : Int) := den_pos_int b
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by grind
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by grind
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.eq_of_mul_eq_mul_right (by omega) h1

theorem lt_iff_pos_sub {a b : Q} : lt a b ↔ lt zero (sub b a) := by
  simp only [lt, zero, sub]
  grind

theorem le_iff_nonneg_sub {a b : Q} : le a b ↔ le zero (sub b a) := by
  simp only [le, zero, sub]
  grind

theorem lt_of_eqv_left {a a' b : Q} (he : eqv a a') (hlt : lt a b) : lt a' b := by
  unfold eqv at he; unfold lt at hlt ⊢
  have ha : (0 : Int) < (a.den : Int) := den_pos_int a
  have ha' : (0 : Int) < (a'.den : Int) := den_pos_int a'
  have h1 : a.num * (b.den : Int) * (a'.den : Int) < b.num * (a.den : Int) * (a'.den : Int) :=
    Int.mul_lt_mul_of_pos_right hlt ha'
  have h2 : a'.num * (b.den : Int) * (a.den : Int) < b.num * (a'.den : Int) * (a.den : Int) := by
    grind
  exact Int.lt_of_mul_lt_mul_right h2 (by omega)

theorem lt_of_eqv_right {a b b' : Q} (he : eqv b b') (hlt : lt a b) : lt a b' := by
  unfold eqv at he; unfold lt at hlt ⊢
  have hb : (0 : Int) < (b.den : Int) := den_pos_int b
  have hb' : (0 : Int) < (b'.den : Int) := den_pos_int b'
  have h1 : a.num * (b.den : Int) * (b'.den : Int) < b.num * (a.den : Int) * (b'.den : Int) :=
    Int.mul_lt_mul_of_pos_right hlt hb'
  have h2 : a.num * (b'.den : Int) * (b.den : Int) < b'.num * (a.den : Int) * (b.den : Int) := by
    grind
  exact Int.lt_of_mul_lt_mul_right h2 (by omega)

theorem num_pos_of_lt_zero {a : Q} (h : lt zero a) : 0 < a.num := by
  simp only [lt, zero] at h; omega

theorem num_nonneg_of_le_zero {a : Q} (h : le zero a) : 0 ≤ a.num := by
  simp only [le, zero] at h; omega

theorem lt_zero_of_num_pos {a : Q} (h : 0 < a.num) : lt zero a := by
  simp only [lt, zero]; omega

theorem mul_pos {a b : Q} (ha : lt zero a) (hb : lt zero b) : lt zero (mul a b) := by
  apply lt_zero_of_num_pos
  exact Int.mul_pos (num_pos_of_lt_zero ha) (num_pos_of_lt_zero hb)

theorem mul_nonneg {a b : Q} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := by
  simp only [le, zero, mul] at ha hb ⊢
  have := Int.mul_nonneg (show 0 ≤ a.num by omega) (show 0 ≤ b.num by omega)
  omega

theorem add_pos_of_nonneg_of_pos {a b : Q} (ha : le zero a) (hb : lt zero b) :
    lt zero (add a b) := by
  apply lt_zero_of_num_pos
  simp only [add]
  have h1 : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg (num_nonneg_of_le_zero ha) (by have := den_pos_int b; omega)
  have h2 : 0 < b.num * (a.den : Int) := Int.mul_pos (num_pos_of_lt_zero hb) (den_pos_int a)
  omega

theorem add_pos {a b : Q} (ha : lt zero a) (hb : lt zero b) : lt zero (add a b) :=
  add_pos_of_nonneg_of_pos (by simp only [le, lt, zero] at ha ⊢; omega) hb

theorem pos_of_mul_pos_right {a b : Q} (ha : lt zero a) (hab : lt zero (mul a b)) : lt zero b := by
  have han : 0 < a.num := num_pos_of_lt_zero ha
  have habn : 0 < a.num * b.num := num_pos_of_lt_zero hab
  apply lt_zero_of_num_pos
  by_cases h : 0 < b.num
  · exact h
  · have hle : b.num ≤ 0 := by omega
    have : a.num * b.num ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
    omega

theorem ofNat_pos {n : Nat} (hn : 0 < n) : lt zero (ofNat n) := by
  simp only [lt, zero, ofNat]; omega

theorem lt_zero_of_lt_one {c : Q} (hc : lt one c) : lt zero c := by
  simp only [lt, one, zero] at hc ⊢
  have := den_pos_int c; omega

theorem eqv_add {a a' b b' : Q} (ha : eqv a a') (hb : eqv b b') :
    eqv (add a b) (add a' b') := by
  simp only [eqv, add, Int.natCast_mul] at ha hb ⊢
  calc (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) +
        (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by grind
    _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) +
        (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [ha, hb]
    _ = (a'.num * (b'.den : Int) + b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by grind

theorem eqv_sub {a a' b b' : Q} (ha : eqv a a') (hb : eqv b b') :
    eqv (sub a b) (sub a' b') := by
  simp only [eqv, sub, Int.natCast_mul] at ha hb ⊢
  calc (a.num * (b.den : Int) - b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) -
        (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by grind
    _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) -
        (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [ha, hb]
    _ = (a'.num * (b'.den : Int) - b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by grind

theorem eqv_mul {a a' b b' : Q} (ha : eqv a a') (hb : eqv b b') :
    eqv (mul a b) (mul a' b') := by
  simp only [eqv, mul, Int.natCast_mul] at ha hb ⊢
  calc a.num * b.num * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * (b.num * (b'.den : Int)) := by grind
    _ = (a'.num * (a.den : Int)) * (b'.num * (b.den : Int)) := by rw [ha, hb]
    _ = a'.num * b'.num * ((a.den : Int) * (b.den : Int)) := by grind

theorem eqv_cancel_mul_right {a b c : Q} (hc : 0 < c.num) (h : eqv (mul a c) (mul b c)) :
    eqv a b := by
  simp only [eqv, mul, Int.natCast_mul] at h ⊢
  have hcd : (0 : Int) < (c.den : Int) := den_pos_int c
  have h1 : (a.num * (b.den : Int)) * (c.num * (c.den : Int)) =
      (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by grind
  have hpos_cc : c.num * (c.den : Int) ≠ 0 := by
    have := Int.mul_pos hc hcd; omega
  exact Int.eq_of_mul_eq_mul_right hpos_cc h1

theorem divPos_mul_cancel {a b : Q} (hb : 0 < b.num) : eqv (mul (divPos a b hb) b) a := by
  simp only [eqv, mul, divPos, Int.natCast_mul]
  have htn : (b.num.toNat : Int) = b.num := by omega
  rw [htn]
  grind

end Q

end ExactRationals

-- ============================================================================
-- Section 1: Paper 17 Thm. 5.3 & Cor. 5.4 -- Cyclic-Value Modular Reduction & 2-Adic Rotation
-- ============================================================================

section FrobeniusCyclicLaw

/-- Modulus `n = 2^k - 1` for the multiplicative group of `F_{2^k}`. -/
def modN (k : Nat) : Nat := 2 ^ k - 1

/-- Exact modular reduction into `{0, 1, ..., 2^k - 1}` preserving nonzero multiples of `2^k - 1` as `2^k - 1`. -/
def red (k x : Nat) : Nat :=
  if x = 0 then 0 else if x % modN k = 0 then modN k else x % modN k

/-- Cyclic Frobenius rotation multiplying by `2^{-s} ≡ 2^{k - s} (mod 2^k - 1)`. -/
def rot (k s x : Nat) : Nat := red k (2 ^ (k - s) * x)

/-- Rotated degree sum `V_r(E) = ∑_{e ∈ E} red_k(2^{k - r} * e)`. -/
def V_rot (k r : Nat) (E : List Nat) : Nat := (E.map (rot k r)).sum

/-- Low-`r`-bit prefix sum `P_r(E) = ∑_{e ∈ E} (red_k(e) % 2^r)`. -/
def P_pref (k r : Nat) (E : List Nat) : Nat := (E.map (fun e => red k e % 2 ^ r)).sum

theorem modN_pos {k : Nat} (hk : 1 ≤ k) : 0 < modN k := by
  have hpow : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  simp only [modN] at *; omega

theorem modN_add_one {k : Nat} (hk : 1 ≤ k) : modN k + 1 = 2 ^ k := by
  have hpow : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  simp only [modN] at *; omega

theorem red_zero (k : Nat) : red k 0 = 0 := rfl

theorem red_le_modN {k : Nat} (hk : 1 ≤ k) (x : Nat) : red k x ≤ modN k := by
  unfold red
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (Nat.mod_lt x (modN_pos hk))

theorem red_pos_of_pos {k x : Nat} (hk : 1 ≤ k) (hx : 0 < x) : 0 < red k x := by
  unfold red
  have hne : x ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  split
  · exact modN_pos hk
  · next h => exact Nat.pos_of_ne_zero h

theorem red_eq_zero_iff {k : Nat} (hk : 1 ≤ k) (x : Nat) : red k x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact hx
    · have := red_pos_of_pos hk (Nat.pos_of_ne_zero hx)
      omega
  · intro h; subst h; rfl

theorem red_mod_eq (k x : Nat) : red k x % modN k = x % modN k := by
  unfold red
  split
  · next h => subst h; rfl
  · split
    · next h => rw [Nat.mod_self, h]
    · rw [Nat.mod_mod]

theorem red_eq_self {k x : Nat} (hx : x ≤ modN k) : red k x = x := by
  unfold red
  split
  · next h => exact h.symm
  · next hne =>
    by_cases hEq : x = modN k
    · subst hEq; simp [Nat.mod_self]
    · have hlt : x < modN k := by omega
      have hmod : x % modN k = x := Nat.mod_eq_of_lt hlt
      simp [hmod, hne]

theorem red_of_mod_eq {k x y : Nat} (hzero : (x = 0) ↔ (y = 0))
    (hmod : x % modN k = y % modN k) : red k x = red k y := by
  unfold red
  by_cases hx : x = 0
  · have hy : y = 0 := hzero.mp hx
    simp [hx, hy]
  · have hy : y ≠ 0 := fun h => hx (hzero.mpr h)
    simp [hx, hy, hmod]

theorem pow_two_k_mod {k : Nat} (hk : 1 ≤ k) : 2 ^ k % modN k = 1 % modN k := by
  rw [← modN_add_one hk, Nat.add_mod_left]

theorem rot_red {k s : Nat} (hk : 1 ≤ k) (x : Nat) : rot k s (red k x) = rot k s x := by
  unfold rot
  apply red_of_mod_eq
  · have hp : 0 < 2 ^ (k - s) := Nat.pow_pos (by omega)
    constructor
    · intro h
      have hr : red k x = 0 := by
        cases Nat.mul_eq_zero.mp h with
        | inl h1 => omega
        | inr h2 => exact h2
      rw [(red_eq_zero_iff hk x).mp hr, Nat.mul_zero]
    · intro h
      have hx : x = 0 := by
        cases Nat.mul_eq_zero.mp h with
        | inl h1 => omega
        | inr h2 => exact h2
      rw [hx, red_zero, Nat.mul_zero]
  · rw [Nat.mul_mod, red_mod_eq k x, ← Nat.mul_mod]

theorem rot_zero {k : Nat} (hk : 1 ≤ k) (x : Nat) : rot k 0 x = red k x := by
  unfold rot
  rw [Nat.sub_zero]
  apply red_of_mod_eq
  · have hp : 0 < 2 ^ k := Nat.pow_pos (by omega)
    constructor
    · intro h
      cases Nat.mul_eq_zero.mp h with
      | inl h1 => omega
      | inr h2 => exact h2
    · intro h; rw [h, Nat.mul_zero]
  · rw [Nat.mul_mod, pow_two_k_mod hk, ← Nat.mul_mod, Nat.one_mul]

/-- Exact division-remainder formula for cyclic rotation: `rot k s x = x / 2^s + (x % 2^s) * 2^{k-s}`. -/
theorem rot_eq_div_add_mod {k s x : Nat} (hk : 1 ≤ k) (hs : s ≤ k) (hx : x ≤ modN k) :
    rot k s x = x / 2 ^ s + (x % 2 ^ s) * 2 ^ (k - s) := by
  let q := x / 2 ^ s
  let rem := x % 2 ^ s
  let y := q + rem * 2 ^ (k - s)
  have h2s : 0 < 2 ^ s := Nat.pow_pos (by omega)
  have h2ks : 0 < 2 ^ (k - s) := Nat.pow_pos (by omega)
  have hpow_mul : 2 ^ s * 2 ^ (k - s) = 2 ^ k := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hs]
  have hpow_mul' : 2 ^ (k - s) * 2 ^ s = 2 ^ k := by
    rw [Nat.mul_comm, hpow_mul]
  have hdiv : 2 ^ s * q + rem = x := Nat.div_add_mod x (2 ^ s)
  have hrem_lt : rem < 2 ^ s := Nat.mod_lt x h2s
  have hscale : 2 ^ s * y = x + modN k * rem := by
    calc 2 ^ s * y
        = 2 ^ s * q + rem * (2 ^ s * 2 ^ (k - s)) := by dsimp [y]; grind
      _ = 2 ^ s * q + rem * (modN k + 1) := by rw [hpow_mul, modN_add_one hk]
      _ = (2 ^ s * q + rem) + modN k * rem := by grind
      _ = x + modN k * rem := by rw [hdiv]
  have hy_le : y ≤ modN k := by
    have h1 : 2 ^ s * y ≤ 2 ^ s * modN k := by
      calc 2 ^ s * y
          = x + modN k * rem := hscale
        _ ≤ modN k + modN k * rem := Nat.add_le_add_right hx _
        _ = modN k * (rem + 1) := by grind
        _ ≤ modN k * 2 ^ s := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ s * modN k := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_left h1 h2s
  have hmul_eq : 2 ^ (k - s) * x = modN k * q + y := by
    calc 2 ^ (k - s) * x
        = 2 ^ (k - s) * (2 ^ s * q + rem) := by rw [hdiv]
      _ = (2 ^ (k - s) * 2 ^ s) * q + rem * 2 ^ (k - s) := by grind
      _ = (modN k + 1) * q + rem * 2 ^ (k - s) := by rw [hpow_mul', modN_add_one hk]
      _ = modN k * q + (q + rem * 2 ^ (k - s)) := by grind
  have hzero : (2 ^ (k - s) * x = 0) ↔ (y = 0) := by
    constructor
    · intro h
      have hx0 : x = 0 := by
        cases Nat.mul_eq_zero.mp h with
        | inl h1 => omega
        | inr h2 => exact h2
      have : 2 ^ s * y = 0 := by rw [hscale]; dsimp only [rem]; rw [hx0]; simp
      cases Nat.mul_eq_zero.mp this with
      | inl h1 => omega
      | inr h2 => exact h2
    · intro hy0
      have hx0 : x = 0 := by rw [hy0, Nat.mul_zero] at hscale; omega
      rw [hx0, Nat.mul_zero]
  have hmod : (2 ^ (k - s) * x) % modN k = y % modN k := by
    rw [hmul_eq, Nat.mul_add_mod]
  unfold rot
  rw [red_of_mod_eq hzero hmod, red_eq_self hy_le]

/-- Exact single-element cyclic scaling identity: `2^s * rot k s x = x + (2^k - 1) * (x % 2^s)`. -/
theorem pow_mul_rot_eq {k s x : Nat} (hk : 1 ≤ k) (hs : s ≤ k) (hx : x ≤ modN k) :
    2 ^ s * rot k s x = x + modN k * (x % 2 ^ s) := by
  rw [rot_eq_div_add_mod hk hs hx]
  have hpow : 2 ^ s * 2 ^ (k - s) = modN k + 1 := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hs, modN_add_one hk]
  have hdiv : 2 ^ s * (x / 2 ^ s) + x % 2 ^ s = x := Nat.div_add_mod x (2 ^ s)
  calc 2 ^ s * (x / 2 ^ s + (x % 2 ^ s) * 2 ^ (k - s))
      = 2 ^ s * (x / 2 ^ s) + (x % 2 ^ s) * (2 ^ s * 2 ^ (k - s)) := by grind
    _ = 2 ^ s * (x / 2 ^ s) + (x % 2 ^ s) * (modN k + 1) := by rw [hpow]
    _ = (2 ^ s * (x / 2 ^ s) + x % 2 ^ s) + modN k * (x % 2 ^ s) := by grind
    _ = x + modN k * (x % 2 ^ s) := by rw [hdiv]

/-- Exact cyclic-scaling congruence for ANY `x : Nat`: `2^s * red_k(2^{k-s} * x) ≡ x (mod 2^k - 1)`. -/
theorem pow_mul_rot_mod {k s : Nat} (hk : 1 ≤ k) (hs : s ≤ k) (x : Nat) :
    (2 ^ s * rot k s x) % modN k = x % modN k := by
  rw [← rot_red hk x, pow_mul_rot_eq hk hs (red_le_modN hk x), Nat.add_mul_mod_self_left, red_mod_eq k x]

/-- Exact 2-adic rotation lower bound: for all `k ≥ 1`, `s ≤ k`, `x ≤ 2^k - 1`, `x ≤ 2^s * rot k s x`. -/
theorem two_adic_rotation_lower_bound {k s x : Nat} (hk : 1 ≤ k) (hs : s ≤ k) (hx : x ≤ modN k) :
    x ≤ 2 ^ s * rot k s x := by
  rw [pow_mul_rot_eq hk hs hx]; omega

/-- Exact list cyclic-scaling identity: `2^r * V_r(E) = V_0(E) + (2^k - 1) * P_r(E)`. -/
theorem V_rot_scaling_identity {k r : Nat} (hk : 1 ≤ k) (hr : r ≤ k) (E : List Nat) :
    2 ^ r * V_rot k r E = V_rot k 0 E + modN k * P_pref k r E := by
  induction E with
  | nil => simp [V_rot, P_pref]
  | cons e es ih =>
    simp only [V_rot, P_pref, List.map_cons, List.sum_cons] at ih ⊢
    have hhead : 2 ^ r * rot k r e = rot k 0 e + modN k * (red k e % 2 ^ r) := by
      rw [← rot_red hk e, rot_zero hk e]
      exact pow_mul_rot_eq hk hr (red_le_modN hk e)
    grind

/-- Minimum of `f` over `{0, ..., n - 1}` (returns `0` when `n = 0`). -/
def minRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | 1, f => f 0
  | n + 2, f => min (minRange (n + 1) f) (f (n + 1))

theorem minRange_le {n : Nat} (hn : 1 ≤ n) (f : Nat → Nat) {i : Nat} (hi : i < n) :
    minRange n f ≤ f i := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; exact Nat.le_refl _
    | succ m' =>
      simp only [minRange]
      by_cases hEq : i = m' + 1
      · subst hEq; exact Nat.min_le_right _ _
      · have hlt : i < m' + 1 := by omega
        exact Nat.le_trans (Nat.min_le_left _ _) (ih (by omega) hlt)

theorem exists_minRange {n : Nat} (hn : 1 ≤ n) (f : Nat → Nat) :
    ∃ i, i < n ∧ minRange n f = f i := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact ⟨0, Nat.zero_lt_one, rfl⟩
    | succ m' =>
      simp only [minRange]
      obtain ⟨j, hj, hmin⟩ := ih (by omega)
      by_cases hle : minRange (m' + 1) f ≤ f (m' + 1)
      · refine ⟨j, Nat.lt_succ_of_lt hj, ?_⟩
        rw [Nat.min_eq_left hle, hmin]
      · refine ⟨m' + 1, Nat.lt_succ_self _, ?_⟩
        rw [Nat.min_eq_right (by omega)]

/-- Exact `Val_min(E) = min_{s < k} V_s(E)` from Paper 17 Theorem 5.3. -/
def Val_min (k : Nat) (E : List Nat) : Nat := minRange k (fun s => V_rot k s E)

/-- Binary bit `j` of `x`. -/
def bit (j x : Nat) : Nat := (x / 2 ^ j) % 2

/-- Bit-count vector `c_j(E) = ∑_{e ∈ E} bit_j(red_k(e))`. -/
def bitCount (k : Nat) (E : List Nat) (j : Nat) : Nat :=
  (E.map (fun e => bit j (red k e))).sum

/-- Bit-submask relation `m ⊆ x` over `k`-bit residues. -/
def isBitSubmask (k m x : Nat) : Prop :=
  m ≤ modN k ∧ ∀ j, j < k → bit j m ≤ bit j x

/-- Elementwise bit-submask relation `M ⊆ Xs` (zero-import core inductive predicate). -/
inductive ForallSubmask (k : Nat) : List Nat → List Nat → Prop
  | nil : ForallSubmask k [] []
  | cons {m x : Nat} {ms xs : List Nat} :
      isBitSubmask k m x → ForallSubmask k ms xs → ForallSubmask k (m :: ms) (x :: xs)

theorem sumRange_const_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [sumRange, ih]

/-- Cyclic value of an arbitrary bit-count vector `c` rotated by `r`. -/
def V_vec (k r : Nat) (c : Nat → Nat) : Nat :=
  sumRange k (fun j => c ((j + r) % k) * 2 ^ j)

/-- Low-`r`-bit prefix value of a bit-count vector `c`. -/
def P_vec (r : Nat) (c : Nat → Nat) : Nat :=
  sumRange r (fun j => c j * 2 ^ j)

theorem bit_le_one (j x : Nat) : bit j x ≤ 1 := by
  unfold bit; have := Nat.mod_lt (x / 2 ^ j) (by omega : 0 < 2); omega

theorem mod_pow_two_eq_sumRange (r x : Nat) :
    x % 2 ^ r = sumRange r (fun j => bit j x * 2 ^ j) := by
  induction r with
  | zero => simp [sumRange, Nat.mod_one]
  | succ m ih =>
    simp only [sumRange, ← ih]
    have h2m : 0 < 2 ^ m := Nat.pow_pos (by omega)
    have hdiv1 : 2 ^ m * (x / 2 ^ m) + x % 2 ^ m = x := Nat.div_add_mod x (2 ^ m)
    have hdiv2 : 2 * ((x / 2 ^ m) / 2) + (x / 2 ^ m) % 2 = x / 2 ^ m := Nat.div_add_mod (x / 2 ^ m) 2
    have hrem : x % 2 ^ m < 2 ^ m := Nat.mod_lt x h2m
    have hbit : bit m x ≤ 1 := bit_le_one m x
    have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
    have hx : x = 2 ^ (m + 1) * ((x / 2 ^ m) / 2) + (x % 2 ^ m + bit m x * 2 ^ m) := by
      unfold bit
      calc x = 2 ^ m * (2 * ((x / 2 ^ m) / 2) + (x / 2 ^ m) % 2) + x % 2 ^ m := by
              rw [hdiv2, hdiv1]
           _ = (2 ^ m * 2) * ((x / 2 ^ m) / 2) + (x % 2 ^ m + (x / 2 ^ m) % 2 * 2 ^ m) := by grind
           _ = 2 ^ (m + 1) * ((x / 2 ^ m) / 2) + (x % 2 ^ m + (x / 2 ^ m) % 2 * 2 ^ m) := by rw [← hpow]
    have hbit_mul : bit m x * 2 ^ m ≤ 2 ^ m := by
      have := Nat.mul_le_mul_right (2 ^ m) hbit; omega
    have hlt : x % 2 ^ m + bit m x * 2 ^ m < 2 ^ (m + 1) := by
      rw [hpow]; omega
    calc x % 2 ^ (m + 1)
        = (2 ^ (m + 1) * ((x / 2 ^ m) / 2) + (x % 2 ^ m + bit m x * 2 ^ m)) % 2 ^ (m + 1) := by
            rw [← hx]
      _ = (x % 2 ^ m + bit m x * 2 ^ m) % 2 ^ (m + 1) := Nat.mul_add_mod _ _ _
      _ = x % 2 ^ m + bit m x * 2 ^ m := Nat.mod_eq_of_lt hlt

theorem eq_sumRange_bits {k x : Nat} (hx : x < 2 ^ k) :
    x = sumRange k (fun j => bit j x * 2 ^ j) := by
  calc x = x % 2 ^ k := (Nat.mod_eq_of_lt hx).symm
       _ = sumRange k (fun j => bit j x * 2 ^ j) := mod_pow_two_eq_sumRange k x

theorem sumRange_bits_lt {k : Nat} {b : Nat → Nat} (hb : ∀ j, j < k → b j ≤ 1) :
    sumRange k (fun j => b j * 2 ^ j) < 2 ^ k := by
  induction k with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange]
    have h1 := ih (fun j hj => hb j (Nat.lt_succ_of_lt hj))
    have h2 := hb m (Nat.lt_succ_self m)
    have h2m : b m * 2 ^ m ≤ 2 ^ m := by
      have := Nat.mul_le_mul_right (2 ^ m) h2; omega
    have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
    rw [hpow]; omega

theorem bit_sumRange_of_le_one {k : Nat} {b : Nat → Nat} (hb : ∀ j, j < k → b j ≤ 1)
    {j : Nat} (hj : j < k) :
    bit j (sumRange k (fun i => b i * 2 ^ i)) = b j := by
  have hsplit : k = (j + 1) + (k - (j + 1)) := by omega
  have hsum : sumRange k (fun i => b i * 2 ^ i) =
      sumRange j (fun i => b i * 2 ^ i) + b j * 2 ^ j +
      sumRange (k - (j + 1)) (fun i => b ((j + 1) + i) * 2 ^ ((j + 1) + i)) := by
    calc sumRange k (fun i => b i * 2 ^ i)
        = sumRange ((j + 1) + (k - (j + 1))) (fun i => b i * 2 ^ i) := by rw [← hsplit]
      _ = sumRange (j + 1) (fun i => b i * 2 ^ i) +
          sumRange (k - (j + 1)) (fun i => b ((j + 1) + i) * 2 ^ ((j + 1) + i)) := sumRange_split _ _ _
      _ = sumRange j (fun i => b i * 2 ^ i) + b j * 2 ^ j +
          sumRange (k - (j + 1)) (fun i => b ((j + 1) + i) * 2 ^ ((j + 1) + i)) := rfl
  have htail : sumRange (k - (j + 1)) (fun i => b ((j + 1) + i) * 2 ^ ((j + 1) + i)) =
      2 ^ j * (2 * sumRange (k - (j + 1)) (fun i => b ((j + 1) + i) * 2 ^ i)) := by
    rw [← sumRange_mul_left, ← sumRange_mul_left]
    apply sumRange_congr
    intro i _
    have hp : 2 ^ ((j + 1) + i) = 2 ^ j * (2 * 2 ^ i) := by
      rw [Nat.pow_add, Nat.pow_succ]; grind
    rw [hp]; grind
  have hpref_lt : sumRange j (fun i => b i * 2 ^ i) < 2 ^ j :=
    sumRange_bits_lt (fun i hi => hb i (by omega))
  have h2j : 0 < 2 ^ j := Nat.pow_pos (by omega)
  have htotal : sumRange k (fun i => b i * 2 ^ i) =
      sumRange j (fun i => b i * 2 ^ i) +
      2 ^ j * (b j + 2 * sumRange (k - (j + 1)) (fun i => b ((j + 1) + i) * 2 ^ i)) := by
    rw [hsum, htail]; grind
  unfold bit
  rw [htotal, Nat.add_mul_div_left _ _ h2j, Nat.div_eq_of_lt hpref_lt, Nat.zero_add,
      Nat.add_mul_mod_self_left]
  have hbj := hb j hj
  exact Nat.mod_eq_of_lt (by omega)

/-- Exact digit-vector cyclic scaling identity: `2^r * V_vec k r c = V_vec k 0 c + (2^k - 1) * P_vec r c`. -/
theorem V_vec_scaling_identity {k r : Nat} (hk : 1 ≤ k) (hr : r ≤ k) (c : Nat → Nat) :
    2 ^ r * V_vec k r c = V_vec k 0 c + modN k * P_vec r c := by
  have hk1 : k = (k - r) + r := by omega
  have hVr : V_vec k r c =
      sumRange (k - r) (fun j => c (r + j) * 2 ^ j) +
      sumRange r (fun i => c i * 2 ^ ((k - r) + i)) := by
    calc V_vec k r c
        = sumRange ((k - r) + r) (fun j => c ((j + r) % k) * 2 ^ j) := by
            unfold V_vec; rw [← hk1]
      _ = sumRange (k - r) (fun j => c ((j + r) % k) * 2 ^ j) +
          sumRange r (fun i => c (((k - r) + i + r) % k) * 2 ^ ((k - r) + i)) := sumRange_split _ _ _
      _ = sumRange (k - r) (fun j => c (r + j) * 2 ^ j) +
          sumRange r (fun i => c i * 2 ^ ((k - r) + i)) := by
          congr 1
          · apply sumRange_congr; intro j hj
            have hmod : (j + r) % k = r + j := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [hmod]
          · apply sumRange_congr; intro i hi
            have hmod : ((k - r) + i + r) % k = i := by
              have h1 : (k - r) + i + r = k + i := by omega
              rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
  have hV0 : V_vec k 0 c = P_vec r c + sumRange (k - r) (fun j => c (r + j) * 2 ^ (r + j)) := by
    have hk2 : k = r + (k - r) := by omega
    calc V_vec k 0 c
        = sumRange (r + (k - r)) (fun j => c ((j + 0) % k) * 2 ^ j) := by
            unfold V_vec; rw [← hk2]
      _ = sumRange r (fun j => c ((j + 0) % k) * 2 ^ j) +
          sumRange (k - r) (fun j => c (((r + j) + 0) % k) * 2 ^ (r + j)) := sumRange_split _ _ _
      _ = P_vec r c + sumRange (k - r) (fun j => c (r + j) * 2 ^ (r + j)) := by
          unfold P_vec; congr 1
          · apply sumRange_congr; intro j hj
            rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
          · apply sumRange_congr; intro j hj
            rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  have hpart1 : 2 ^ r * sumRange (k - r) (fun j => c (r + j) * 2 ^ j) =
      sumRange (k - r) (fun j => c (r + j) * 2 ^ (r + j)) := by
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro j _
    rw [Nat.pow_add]; grind
  have hpart2 : 2 ^ r * sumRange r (fun i => c i * 2 ^ ((k - r) + i)) = 2 ^ k * P_vec r c := by
    unfold P_vec
    rw [← sumRange_mul_left, ← sumRange_mul_left]
    apply sumRange_congr; intro i _
    have hp : 2 ^ r * 2 ^ ((k - r) + i) = 2 ^ k * 2 ^ i := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    calc 2 ^ r * (c i * 2 ^ ((k - r) + i))
        = c i * (2 ^ r * 2 ^ ((k - r) + i)) := by grind
      _ = c i * (2 ^ k * 2 ^ i) := by rw [hp]
      _ = 2 ^ k * (c i * 2 ^ i) := by grind
  rw [hVr, Nat.mul_add, hpart1, hpart2, hV0, ← modN_add_one hk]
  grind

/-- Exact Binary Interval Coverage Lemma: if `P_i ≥ 2^i - 1` for all `i < r`, then subset sums cover `[0, P_r]`. -/
theorem binary_interval_coverage {r : Nat} {c : Nat → Nat}
    (hcov : ∀ i, i < r → 2 ^ i ≤ P_vec i c + 1) :
    ∀ t, t ≤ P_vec r c →
      ∃ d : Nat → Nat, (∀ j, j < r → d j ≤ c j) ∧ P_vec r d = t := by
  induction r with
  | zero =>
    intro t ht
    simp only [P_vec, sumRange] at ht
    exact ⟨fun _ => 0, fun _ h => by omega, by simp [P_vec, sumRange]; omega⟩
  | succ m ih =>
    intro t ht
    have hPr : P_vec (m + 1) c = P_vec m c + c m * 2 ^ m := rfl
    have h2m : 0 < 2 ^ m := Nat.pow_pos (by omega)
    let q := min (c m) (t / 2 ^ m)
    have hq_le_c : q ≤ c m := Nat.min_le_left _ _
    have hq_le_div : q ≤ t / 2 ^ m := Nat.min_le_right _ _
    have hmul_le_t : q * 2 ^ m ≤ t := by
      calc q * 2 ^ m ≤ (t / 2 ^ m) * 2 ^ m := Nat.mul_le_mul_right _ hq_le_div
        _ = 2 ^ m * (t / 2 ^ m) := Nat.mul_comm _ _
        _ ≤ t := by have := Nat.div_add_mod t (2 ^ m); omega
    have hrem_le : t - q * 2 ^ m ≤ P_vec m c := by
      by_cases hcmp : c m ≤ t / 2 ^ m
      · have hqeq : q = c m := Nat.min_eq_left hcmp
        rw [hqeq]; omega
      · have hqeq : q = t / 2 ^ m := Nat.min_eq_right (by omega)
        rw [hqeq]
        have hdiv := Nat.div_add_mod t (2 ^ m)
        have hmod_lt : t % 2 ^ m < 2 ^ m := Nat.mod_lt t h2m
        have hcm := hcov m (Nat.lt_succ_self m)
        have : t - (t / 2 ^ m) * 2 ^ m = t % 2 ^ m := by
          rw [Nat.mul_comm]; omega
        omega
    obtain ⟨d0, hd0_le, hd0_sum⟩ :=
      ih (fun i hi => hcov i (Nat.lt_succ_of_lt hi)) (t - q * 2 ^ m) hrem_le
    refine ⟨fun j => if j = m then q else d0 j, ?_, ?_⟩
    · intro j hj
      by_cases hjm : j = m
      · subst hjm; simp [hq_le_c]
      · simp [hjm]; exact hd0_le j (by omega)
    · simp only [P_vec, sumRange, ↓reduceIte]
      have hcongr : sumRange m (fun j => (if j = m then q else d0 j) * 2 ^ j) = P_vec m d0 := by
        apply sumRange_congr; intro j hj
        have hne : j ≠ m := by omega
        simp [hne]
      rw [hcongr, hd0_sum]; omega

/-- Exact cyclic bit-shift formula: `bit j (rot k s x) = bit ((j + s) % k) x`. -/
theorem bit_rot {k s x j : Nat} (hk : 1 ≤ k) (hs : s ≤ k) (hx : x ≤ modN k) (hj : j < k) :
    bit j (rot k s x) = bit ((j + s) % k) x := by
  let b : Nat → Nat := fun i => bit ((i + s) % k) x
  let y := sumRange k (fun i => b i * 2 ^ i)
  have hy_eq_V : y = V_vec k s (fun i => bit i x) := rfl
  have hV0 : V_vec k 0 (fun i => bit i x) = x := by
    have hlt : x < 2 ^ k := by have := modN_add_one hk; omega
    calc V_vec k 0 (fun i => bit i x)
        = sumRange k (fun i => bit i x * 2 ^ i) := by
            unfold V_vec; apply sumRange_congr; intro i hi
            rw [Nat.add_zero, Nat.mod_eq_of_lt hi]
      _ = x := (eq_sumRange_bits hlt).symm
  have hPs : P_vec s (fun i => bit i x) = x % 2 ^ s :=
    (mod_pow_two_eq_sumRange s x).symm
  have hscale_y : 2 ^ s * y = 2 ^ s * rot k s x := by
    rw [hy_eq_V, V_vec_scaling_identity hk hs, hV0, hPs, pow_mul_rot_eq hk hs hx]
  have hy_eq_rot : y = rot k s x := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hscale_y
  rw [← hy_eq_rot]
  exact bit_sumRange_of_le_one (fun i _ => bit_le_one _ _) hj

theorem V_rot_eq_V_vec {k r : Nat} (hk : 1 ≤ k) (hr : r ≤ k) (E : List Nat) :
    V_rot k r E = V_vec k r (bitCount k E) := by
  induction E with
  | nil =>
    simp only [V_rot, List.map_nil, List.sum_nil, V_vec, bitCount]
    have hcongr : sumRange k (fun j => 0 * 2 ^ j) = sumRange k (fun _ => 0) :=
      sumRange_congr (fun _ _ => Nat.zero_mul _)
    rw [hcongr, sumRange_const_zero]
  | cons e es ih =>
    simp only [V_rot, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, ← rot_red hk e]
    have hlt : rot k r (red k e) < 2 ^ k := by
      have h1 : rot k r (red k e) ≤ modN k := red_le_modN hk _
      have h2 := modN_add_one hk; omega
    calc rot k r (red k e) + V_vec k r (bitCount k es)
        = sumRange k (fun j => bit j (rot k r (red k e)) * 2 ^ j) + V_vec k r (bitCount k es) := by
            rw [← eq_sumRange_bits hlt]
      _ = V_vec k r (bitCount k (e :: es)) := by
            unfold V_vec
            rw [← sumRange_add]
            apply sumRange_congr; intro j hj
            rw [bit_rot hk hr (red_le_modN hk e) hj]
            simp only [bitCount, List.map_cons, List.sum_cons, Nat.add_mul]

theorem V_vec_mod_shift {k s : Nat} (hk : 1 ≤ k) (hs : s ≤ k) (d : Nat → Nat) :
    (2 ^ s * V_vec k s d) % modN k = V_vec k 0 d % modN k := by
  rw [V_vec_scaling_identity hk hs d, Nat.add_mul_mod_self_left]

theorem V_vec_mod_unshift {k s : Nat} (hk : 1 ≤ k) (hs : s ≤ k) (d : Nat → Nat) :
    (2 ^ (k - s) * V_vec k 0 d) % modN k = V_vec k s d % modN k := by
  have hpow : 2 ^ (k - s) * 2 ^ s = 2 ^ k := by
    rw [← Nat.pow_add]; congr 1; omega
  calc (2 ^ (k - s) * V_vec k 0 d) % modN k
      = ((2 ^ (k - s) % modN k) * (V_vec k 0 d % modN k)) % modN k := Nat.mul_mod _ _ _
    _ = ((2 ^ (k - s) % modN k) * ((2 ^ s * V_vec k s d) % modN k)) % modN k := by
        rw [← V_vec_mod_shift hk hs d]
    _ = (2 ^ (k - s) * (2 ^ s * V_vec k s d)) % modN k := (Nat.mul_mod _ _ _).symm
    _ = (2 ^ k * V_vec k s d) % modN k := by rw [← Nat.mul_assoc, hpow]
    _ = ((2 ^ k % modN k) * (V_vec k s d % modN k)) % modN k := Nat.mul_mod _ _ _
    _ = ((1 % modN k) * (V_vec k s d % modN k)) % modN k := by rw [pow_two_k_mod hk]
    _ = (1 * V_vec k s d) % modN k := (Nat.mul_mod _ _ _).symm
    _ = V_vec k s d % modN k := by rw [Nat.one_mul]

/-- Extracting bit counts from a bit-submask list `M ⊆ E.map (red k)`. -/
theorem digit_le_of_submask {k : Nat} (hk : 1 ≤ k) {E M : List Nat}
    (hM : ForallSubmask k M (E.map (red k))) :
    (∀ j, j < k → (M.map (bit j)).sum ≤ bitCount k E j) ∧
    M.sum = V_vec k 0 (fun j => (M.map (bit j)).sum) := by
  induction E generalizing M with
  | nil =>
    cases hM
    refine ⟨fun _ _ => Nat.le_refl 0, ?_⟩
    simp only [List.sum_nil, List.map_nil, V_vec]
    have hcongr : sumRange k (fun j => 0 * 2 ^ j) = sumRange k (fun _ => 0) :=
      sumRange_congr (fun _ _ => Nat.zero_mul _)
    rw [hcongr, sumRange_const_zero]
  | cons e es ih =>
    cases hM with
    | cons hhead htail =>
      rename_i m ms
      obtain ⟨hle_t, hsum_t⟩ := ih htail
      refine ⟨?_, ?_⟩
      · intro j hj
        simp only [List.map_cons, List.sum_cons, bitCount]
        exact Nat.add_le_add (hhead.2 j hj) (hle_t j hj)
      · simp only [List.sum_cons]
        rw [hsum_t]
        have hmlt : m < 2 ^ k := by have := hhead.1; have := modN_add_one hk; omega
        calc m + V_vec k 0 (fun j => (List.map (bit j) ms).sum)
            = sumRange k (fun j => bit j m * 2 ^ j) + V_vec k 0 (fun j => (List.map (bit j) ms).sum) := by
                rw [← eq_sumRange_bits hmlt]
          _ = V_vec k 0 (fun j => (List.map (bit j) (m :: ms)).sum) := by
                unfold V_vec
                rw [← sumRange_add]
                apply sumRange_congr; intro j hj
                rw [Nat.add_zero, Nat.mod_eq_of_lt hj]
                simp only [List.map_cons, List.sum_cons, Nat.add_mul]

/-- Allocating a bit-submask list `M ⊆ E.map (red k)` realizing any digit vector `d ≤ bitCount k E`. -/
theorem exists_submask_of_digit_le {k : Nat} (hk : 1 ≤ k) (E : List Nat) :
    ∀ d : Nat → Nat, (∀ j, j < k → d j ≤ bitCount k E j) →
      ∃ M : List Nat, ForallSubmask k M (E.map (red k)) ∧
        M.sum = V_vec k 0 d := by
  induction E with
  | nil =>
    intro d hd
    refine ⟨[], ForallSubmask.nil, ?_⟩
    simp only [List.sum_nil, V_vec]
    have hz : ∀ j, j < k → d ((j + 0) % k) * 2 ^ j = 0 := by
      intro j hj
      have hdj := hd j hj
      simp only [bitCount, List.map_nil, List.sum_nil] at hdj
      rw [Nat.add_zero, Nat.mod_eq_of_lt hj]
      have : d j = 0 := by omega
      rw [this, Nat.zero_mul]
    rw [sumRange_congr hz, sumRange_const_zero]
  | cons e es ih =>
    intro d hd
    let dh : Nat → Nat := fun j => min (d j) (bit j (red k e))
    let dt : Nat → Nat := fun j => d j - dh j
    have hdh_le : ∀ j, j < k → dh j ≤ bit j (red k e) := fun j _ => Nat.min_le_right _ _
    have hdh_le1 : ∀ j, j < k → dh j ≤ 1 := fun j hj =>
      Nat.le_trans (hdh_le j hj) (bit_le_one j (red k e))
    have hdt_le : ∀ j, j < k → dt j ≤ bitCount k es j := by
      intro j hj
      have hdj := hd j hj
      simp only [bitCount, List.map_cons, List.sum_cons] at hdj
      dsimp only [dt, dh]
      by_cases hcmp : d j ≤ bit j (red k e)
      · rw [Nat.min_eq_left hcmp]; unfold bitCount; omega
      · rw [Nat.min_eq_right (by omega)]; unfold bitCount; omega
    obtain ⟨ms, hms, hms_sum⟩ := ih dt hdt_le
    let m := sumRange k (fun j => dh j * 2 ^ j)
    have hm_sub : isBitSubmask k m (red k e) := by
      refine ⟨?_, ?_⟩
      · have hlt := sumRange_bits_lt hdh_le1
        have := modN_add_one hk; omega
      · intro j hj
        rw [bit_sumRange_of_le_one hdh_le1 hj]
        exact hdh_le j hj
    refine ⟨m :: ms, ForallSubmask.cons hm_sub hms, ?_⟩
    simp only [List.sum_cons]
    rw [hms_sum]
    dsimp only [m]; unfold V_vec
    rw [← sumRange_add]
    apply sumRange_congr; intro j hj
    rw [Nat.add_zero, Nat.mod_eq_of_lt hj]
    have hadd : dh j + dt j = d j := by
      dsimp only [dt, dh]
      have hle : min (d j) (bit j (red k e)) ≤ d j := Nat.min_le_left _ _
      omega
    rw [← Nat.add_mul, hadd]

/-- Sufficiency of Paper 17 Thm. 5.3: if `Val_min k E ≤ 2^k - 2`, no nonempty bit-submask sums to `0 (mod 2^k - 1)`. -/
theorem frobenius_cyclic_sufficiency {k : Nat} (hk : 1 ≤ k) (E : List Nat) (hval : Val_min k E ≤ 2 ^ k - 2) :
    ∀ M : List Nat, ForallSubmask k M (E.map (red k)) →
      0 < M.sum → M.sum % modN k ≠ 0 := by
  obtain ⟨s, hs, hmin⟩ := exists_minRange hk (fun s => V_rot k s E)
  have hVs : V_rot k s E ≤ 2 ^ k - 2 := by rw [← hmin]; exact hval
  intro M hM hMpos hdiv
  obtain ⟨hd_le, hMsum⟩ := digit_le_of_submask hk hM
  let d : Nat → Nat := fun j => (M.map (bit j)).sum
  let S' := V_vec k s d
  have hS'_le : S' ≤ 2 ^ k - 2 := by
    have h1 : S' ≤ V_vec k s (bitCount k E) := by
      unfold S' V_vec
      apply sumRange_le; intro j _
      exact Nat.mul_le_mul_right _ (hd_le _ (Nat.mod_lt _ (by omega)))
    rw [← V_rot_eq_V_vec hk (Nat.le_of_lt hs) E] at h1
    exact Nat.le_trans h1 hVs
  have hS'_pos : 0 < S' := by
    rw [hMsum] at hMpos
    obtain ⟨j0, hj0, hterm⟩ := exists_pos_of_sumRange_pos hMpos
    have hdj0 : 0 < d j0 := by
      rw [Nat.add_zero, Nat.mod_eq_of_lt hj0] at hterm
      change 0 < d j0 * 2 ^ j0 at hterm
      by_cases hz : d j0 = 0
      · rw [hz, Nat.zero_mul] at hterm; omega
      · omega
    let j1 := (j0 + (k - s)) % k
    have hj1 : j1 < k := Nat.mod_lt _ (by omega)
    have hrot_idx : (j1 + s) % k = j0 := by
      dsimp only [j1]
      rw [Nat.mod_add_mod]
      have h1 : j0 + (k - s) + s = j0 + k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj0]
    unfold S' V_vec
    apply sumRange_pos_of_mem hj1
    rw [hrot_idx]
    exact Nat.mul_pos hdj0 (Nat.pow_pos (by omega))
  have hS'_mod : S' % modN k = 0 := by
    dsimp only [S']
    rw [← V_vec_mod_unshift hk (Nat.le_of_lt hs) d, ← hMsum, Nat.mul_mod, hdiv]
    simp
  have hS'_lt : S' < modN k := by unfold modN; omega
  rw [Nat.mod_eq_of_lt hS'_lt] at hS'_mod
  omega

/-- Necessity of Paper 17 Thm. 5.3: if `Val_min k E ≥ 2^k - 1`, some nonempty bit-submask sums to `0 (mod 2^k - 1)`. -/
theorem frobenius_cyclic_necessity {k : Nat} (hk : 1 ≤ k) (E : List Nat) (hval : modN k ≤ Val_min k E) :
    ∃ M : List Nat, ForallSubmask k M (E.map (red k)) ∧
      0 < M.sum ∧ M.sum % modN k = 0 := by
  obtain ⟨s0, hs0, hmin⟩ := exists_minRange hk (fun s => V_rot k s E)
  let c' : Nat → Nat := fun j => bitCount k E ((j + s0) % k)
  have hV'_eq : ∀ r, r ≤ k → V_vec k r c' = V_rot k ((r + s0) % k) E := by
    intro r _
    have hlt : (r + s0) % k < k := Nat.mod_lt _ (by omega)
    rw [V_rot_eq_V_vec hk (Nat.le_of_lt hlt) E]
    unfold V_vec
    apply sumRange_congr; intro j _
    dsimp only [c']
    rw [Nat.mod_add_mod, Nat.add_mod_mod]
    have : j + r + s0 = j + (r + s0) := by omega
    rw [this]
  have hV'0_ge : modN k ≤ V_vec k 0 c' := by
    rw [hV'_eq 0 (Nat.zero_le k), Nat.zero_add, Nat.mod_eq_of_lt hs0, ← hmin]
    exact hval
  have hV'0_le : ∀ r, r ≤ k → V_vec k 0 c' ≤ V_vec k r c' := by
    intro r hr
    rw [hV'_eq 0 (Nat.zero_le k), Nat.zero_add, Nat.mod_eq_of_lt hs0, ← hmin, hV'_eq r hr]
    exact minRange_le hk (fun s => V_rot k s E) (Nat.mod_lt _ (by omega))
  have hcov : ∀ i, i < k → 2 ^ i ≤ P_vec i c' + 1 := by
    intro i hi
    have hscale := V_vec_scaling_identity hk (Nat.le_of_lt hi) c'
    have hVi := hV'0_le i (Nat.le_of_lt hi)
    have h2i : 1 ≤ 2 ^ i := Nat.pow_pos (by omega)
    have hn : 0 < modN k := modN_pos hk
    have hmul : modN k * (2 ^ i - 1) ≤ modN k * P_vec i c' := by
      calc modN k * (2 ^ i - 1)
          ≤ V_vec k 0 c' * (2 ^ i - 1) := Nat.mul_le_mul_right _ hV'0_ge
        _ = 2 ^ i * V_vec k 0 c' - V_vec k 0 c' := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm]
        _ ≤ 2 ^ i * V_vec k i c' - V_vec k 0 c' :=
            Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hVi) _
        _ = modN k * P_vec i c' := by omega
    have := Nat.le_of_mul_le_mul_left hmul hn
    omega
  have hPk_eq : P_vec k c' = V_vec k 0 c' := by
    unfold P_vec V_vec
    apply sumRange_congr; intro j hj
    rw [Nat.add_zero, Nat.mod_eq_of_lt hj]
  have hn_le_Pk : modN k ≤ P_vec k c' := by rw [hPk_eq]; exact hV'0_ge
  obtain ⟨d', hd'_le, hd'_sum⟩ := binary_interval_coverage hcov (modN k) hn_le_Pk
  let d : Nat → Nat := fun i => d' ((i + (k - s0)) % k)
  have hd_le : ∀ i, i < k → d i ≤ bitCount k E i := by
    intro i hi
    dsimp only [d]
    have hidx : (i + (k - s0)) % k < k := Nat.mod_lt _ (by omega)
    have h1 := hd'_le _ hidx
    dsimp only [c'] at h1
    rw [Nat.mod_add_mod] at h1
    have h2 : i + (k - s0) + s0 = i + k := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi] at h1
    exact h1
  have hVs0_eq : V_vec k s0 d = modN k := by
    have heq : V_vec k s0 d = P_vec k d' := by
      unfold V_vec P_vec
      apply sumRange_congr; intro j hj
      dsimp only [d]
      rw [Nat.mod_add_mod]
      have h1 : j + s0 + (k - s0) = j + k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    rw [heq, hd'_sum]
  obtain ⟨M, hM, hMsum⟩ := exists_submask_of_digit_le hk E d hd_le
  refine ⟨M, hM, ?_, ?_⟩
  · have hpos_d' : 0 < P_vec k d' := by rw [hd'_sum]; exact modN_pos hk
    obtain ⟨j0, hj0, hterm⟩ := exists_pos_of_sumRange_pos hpos_d'
    have hdj0 : 0 < d' j0 := by
      by_cases hz : d' j0 = 0
      · rw [hz, Nat.zero_mul] at hterm; omega
      · omega
    let i0 := (j0 + s0) % k
    have hi0 : i0 < k := Nat.mod_lt _ (by omega)
    have hdi0 : d i0 = d' j0 := by
      dsimp only [d, i0]
      rw [Nat.mod_add_mod]
      have h1 : j0 + s0 + (k - s0) = j0 + k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj0]
    rw [hMsum]; unfold V_vec
    apply sumRange_pos_of_mem hi0
    rw [Nat.add_zero, Nat.mod_eq_of_lt hi0, hdi0]
    exact Nat.mul_pos hdj0 (Nat.pow_pos (by omega))
  · rw [hMsum, ← V_vec_mod_shift hk (Nat.le_of_lt hs0) d, hVs0_eq, Nat.mul_mod_left]

/-- Flagship Theorem 1 (Paper 17 Theorem 5.3 & Corollary 5.4):
    Exact cyclic-value modular reduction, list prefix scaling identity,
    2-adic rotation lower bound, AND full iff characterization of exactness
    via `Val_min(E) ≤ 2^k - 2` (proved via binary interval coverage `[0, P_k]`). -/
theorem frobenius_cyclic_value_and_rotation_law :
    -- (1) Exact cyclic-scaling congruence `2^s * rot k s x ≡ x (mod 2^k - 1)`
    (∀ k s x : Nat, 1 ≤ k → s ≤ k → (2 ^ s * rot k s x) % modN k = x % modN k) ∧
    -- (2) Exact list prefix identity `2^r * V_r(E) = V_0(E) + (2^k - 1) * P_r(E)`
    (∀ k r : Nat, ∀ E : List Nat, 1 ≤ k → r ≤ k →
      2 ^ r * V_rot k r E = V_rot k 0 E + modN k * P_pref k r E) ∧
    -- (3) Exact 2-adic rotation lower bound `x ≤ 2^s * red_k(2^{k-s} * x)` for all `x < 2^k - 1`
    (∀ k s x : Nat, 1 ≤ k → s ≤ k → x < modN k → x ≤ 2 ^ s * rot k s x) ∧
    -- (4) Full iff of Paper 17 Theorem 5.3: `Val_min(E) ≤ 2^k - 2` iff no nonempty bit-submask sums to `0 (mod 2^k - 1)`
    (∀ k : Nat, 1 ≤ k → ∀ E : List Nat,
      (Val_min k E ≤ 2 ^ k - 2) ↔
      (∀ M : List Nat, ForallSubmask k M (E.map (red k)) →
        0 < M.sum → M.sum % modN k ≠ 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun k s x hk hs => pow_mul_rot_mod hk hs x
  · exact fun k r E hk hr => V_rot_scaling_identity hk hr E
  · exact fun k s x hk hs hx => two_adic_rotation_lower_bound hk hs (Nat.le_of_lt hx)
  · intro k hk E
    constructor
    · exact frobenius_cyclic_sufficiency hk E
    · intro hno
      by_cases hle : Val_min k E ≤ 2 ^ k - 2
      · exact hle
      · have hge : modN k ≤ Val_min k E := by unfold modN; omega
        obtain ⟨M, hM, hpos, hmod⟩ := frobenius_cyclic_necessity hk E hge
        exact False.elim (hno M hM hpos hmod)

end FrobeniusCyclicLaw

-- ============================================================================
-- Section 2: Paper 17 Theorem 5.5 -- Closed-Form Lucas-Fibonacci Recurrence (`R_half`)
-- ============================================================================

section LucasFibonacciRecombination

/-- Standard Fibonacci sequence `fib 0 = 0, fib 1 = 1, fib (n + 2) = fib (n + 1) + fib n`. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- Standard Lucas sequence `lucas 0 = 2, lucas 1 = 1, lucas (n + 2) = lucas (n + 1) + lucas n`. -/
def lucas : Nat → Nat
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

theorem fib_mono_step (n : Nat) : fib n ≤ fib (n + 1) := by
  match n with
  | 0 => decide
  | 1 => decide
  | m + 2 => simp only [fib]; omega

theorem fib_mono {a b : Nat} (h : a ≤ b) : fib a ≤ fib b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact Nat.le_refl 0
  | succ m ih =>
    by_cases hEq : a = m + 1
    · subst hEq; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (fib_mono_step m)

theorem fib_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ fib n := by
  have h1 : fib 1 ≤ fib n := fib_mono hn
  exact h1

/-- Exact closed-form Lucas-Fibonacci identity: `lucas (n + 1) = fib n + fib (n + 2)`. -/
theorem lucas_succ_eq_fib_add : ∀ n : Nat, lucas (n + 1) = fib n + fib (n + 2)
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    have ih1 := lucas_succ_eq_fib_add (m + 1)
    have ih0 := lucas_succ_eq_fib_add m
    simp only [lucas, fib] at ih1 ih0 ⊢
    omega

/-- Exact Lucas-Fibonacci identity for all `n ≥ 1`: `lucas n = fib (n - 1) + fib (n + 1)`. -/
theorem lucas_eq_fib_pred_add_succ {n : Nat} (hn : 1 ≤ n) :
    lucas n = fib (n - 1) + fib (n + 1) := by
  cases n with
  | zero => omega
  | succ m => exact lucas_succ_eq_fib_add m

theorem sumRange_fib (n : Nat) :
    sumRange n (fun i => fib (i + 1)) = fib (n + 2) - 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih]
    have hm : 1 ≤ fib (m + 2) := fib_pos (by omega)
    have hrec : fib (m + 1 + 2) = fib (m + 2) + fib (m + 1) := rfl
    omega

theorem sumRange_rev (n : Nat) (f : Nat → Nat) :
    sumRange n (fun i => f (n - 1 - i)) = sumRange n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hsplit : m + 1 = 1 + m := by omega
    calc sumRange (m + 1) (fun i => f (m - i))
        = sumRange (1 + m) (fun i => f (m - i)) := by rw [← hsplit]
      _ = sumRange 1 (fun i => f (m - i)) + sumRange m (fun i => f (m - (1 + i))) := sumRange_split _ _ _
      _ = f m + sumRange m (fun i => f (m - 1 - i)) := by
          simp only [sumRange, Nat.zero_add, Nat.sub_zero]
          congr 1; apply sumRange_congr; intro i _; congr 1; omega
      _ = f m + sumRange m f := by rw [ih]
      _ = sumRange (m + 1) f := by simp only [sumRange]; omega

/-- Plain `all_A` row `m` total exponent weight: `∑_{q = 0}^{m} fib(m + 1 - q) = fib(m + 3) - 1`. -/
theorem plain_allA_row_weight (m : Nat) :
    sumRange (m + 1) (fun q => fib (m + 1 - q)) = fib (m + 3) - 1 := by
  have hcongr : sumRange (m + 1) (fun q => fib (m + 1 - q)) =
      sumRange (m + 1) (fun q => fib ((m + 1 - 1 - q) + 1)) := by
    apply sumRange_congr; intro q hq; congr 1; omega
  rw [hcongr, sumRange_rev (m + 1) (fun i => fib (i + 1)), sumRange_fib]

/-- Exact `R_half` single-halving row `L = r - 1` rotated weight: `2*(F_{r+2}-1) - (F_{r+1}-1) = L_{r+1} - 1`. -/
theorem r_half_row_L_weight {r : Nat} (hr : 1 ≤ r) :
    2 * (fib (r + 2) - 1) - (fib (r + 1) - 1) = lucas (r + 1) - 1 := by
  have hL := lucas_succ_eq_fib_add r
  have hrec : fib (r + 2) = fib (r + 1) + fib r := rfl
  have h1 : 1 ≤ fib (r + 1) := fib_pos (by omega)
  have h2 : 1 ≤ fib (r + 2) := fib_pos (by omega)
  omega

/-- Exact `R_half` recombination gap: `lucas (r + 1) + fib (r - 1) = fib (r + 3)` for all `r ≥ 1`. -/
theorem fib_sub_lucas_eq {r : Nat} (hr : 1 ≤ r) :
    lucas (r + 1) + fib (r - 1) = fib (r + 3) := by
  cases r with
  | zero => omega
  | succ m =>
    have hL : lucas (m + 2) = fib (m + 1) + fib (m + 3) := lucas_succ_eq_fib_add (m + 1)
    have h1 : fib (m + 4) = fib (m + 3) + fib (m + 2) := rfl
    have h2 : fib (m + 2) = fib (m + 1) + fib m := rfl
    change lucas (m + 2) + fib m = fib (m + 4)
    omega

/-- Strict `R_half` degree advantage over plain `all_A` for EVERY `r ≥ 5`: `lucas (r + 1) + 1 < fib (r + 3) - 1`. -/
theorem r_half_strictly_beats_plain {r : Nat} (hr : 5 ≤ r) :
    lucas (r + 1) + 1 < fib (r + 3) - 1 := by
  have hgap := fib_sub_lucas_eq (by omega : 1 ≤ r)
  have hf4 : 3 ≤ fib (r - 1) := by
    have := fib_mono (show 4 ≤ r - 1 by omega)
    exact this
  omega

/-- Dirty-history degree bound for `R_half` (Paper 17 Theorem 5.5): `2 * ((r + 2) / 2) ≤ lucas (r + 1) + 1`. -/
theorem r_half_dirty_history_bound : ∀ r : Nat, 1 ≤ r → 2 * ((r + 2) / 2) ≤ lucas (r + 1) + 1 := by
  intro r hr
  have hlin : ∀ n : Nat, n + 2 ≤ lucas (n + 1) + 1 := by
    intro n
    induction n with
    | zero => decide
    | succ m ih =>
      cases m with
      | zero => decide
      | succ m' =>
        have hrec : lucas (m' + 3) = lucas (m' + 2) + lucas (m' + 1) := rfl
        have hpos : 1 ≤ lucas (m' + 1) := by
          rw [lucas_succ_eq_fib_add]
          have := fib_pos (show 1 ≤ m' + 2 by omega); omega
        change m' + 4 ≤ lucas (m' + 3) + 1
        change m' + 3 ≤ lucas (m' + 2) + 1 at ih
        omega
  have := hlin r
  omega

/-- Flagship Theorem 2 (Paper 17 Theorem 5.5):
    Exact closed-form Lucas-Fibonacci identity, plain `all_A` weight, all-branch
    `R_half` single-halving recombination bound `≤ lucas (r + 1) + 1`, strict
    improvement over `fib (r + 3) - 1` for EVERY `r ≥ 5`, pure dirty-history
    safety, and explicit positive-density winners at `k = 5, 7, 12`. -/
theorem lucas_fibonacci_rhalf_recombination_law :
    -- (1) Exact closed-form Lucas-Fibonacci identity for all `n ≥ 1`
    (∀ n : Nat, 1 ≤ n → lucas n = fib (n - 1) + fib (n + 1)) ∧
    -- (2) Plain `all_A` row `m` total weight `∑_{q=0}^m fib(m + 1 - q) = fib(m + 3) - 1`
    (∀ m : Nat, sumRange (m + 1) (fun q => fib (m + 1 - q)) = fib (m + 3) - 1) ∧
    -- (3) Exact `R_half` single-halving recombination across ALL 4 branches at row `L = r - 1` & `L + 1 = r`
    (∀ r : Nat, 1 ≤ r →
      -- Row L rotated weight
      2 * (fib (r + 2) - 1) - (fib (r + 1) - 1) = lucas (r + 1) - 1 ∧
      -- Row L + 1 (`X` branch)
      2 + (lucas (r + 1) - 1) = lucas (r + 1) + 1 ∧
      -- Row L + 1 (`I` branch)
      2 + (fib (r + 1) - 1) ≤ lucas (r + 1) + 1 ∧
      -- Row L + 1 (`A` after `A/X` recombination branch)
      1 + (fib (r + 2) - 1) < lucas (r + 1) + 1 ∧
      -- Row L + 1 (`A` after `I` branch)
      2 + (fib (r + 1) - 1) + 2 * ((fib (r + 2) - 1) - (fib (r + 1) - 1)) = lucas (r + 1) + 1 ∧
      -- Pure dirty-history bound
      2 * ((r + 2) / 2) ≤ lucas (r + 1) + 1) ∧
    -- (4) Strict degree reduction `lucas (r + 1) + 1 < fib (r + 3) - 1` for EVERY `r ≥ 5`
    (∀ r : Nat, 5 ≤ r → lucas (r + 1) + 1 < fib (r + 3) - 1) ∧
    -- (5) Concrete `R_half` winners beating plain `r*(k)` at `k = 5 (r=6), k = 7 (r=9), k = 12 (r=16)`
    ((lucas 7 + 1 ≤ 2 ^ 5 - 2 ∧ 2 ^ 5 - 2 < fib 9 - 1) ∧
     (lucas 10 + 1 ≤ 2 ^ 7 - 2 ∧ 2 ^ 7 - 2 < fib 12 - 1) ∧
     (lucas 17 + 1 ≤ 2 ^ 12 - 2 ∧ 2 ^ 12 - 2 < fib 19 - 1)) := by
  refine ⟨fun n hn => lucas_eq_fib_pred_add_succ hn, plain_allA_row_weight, ?_,
          fun r hr => r_half_strictly_beats_plain hr, by decide⟩
  intro r hr
  have hL := lucas_succ_eq_fib_add r
  have hrec : fib (r + 2) = fib (r + 1) + fib r := rfl
  have hf_r : 1 ≤ fib r := fib_pos hr
  have hf1 : 1 ≤ fib (r + 1) := fib_pos (by omega)
  have hf2 : 1 ≤ fib (r + 2) := fib_pos (by omega)
  refine ⟨r_half_row_L_weight hr, ?_, ?_, ?_, ?_, r_half_dirty_history_bound r hr⟩ <;> omega

end LucasFibonacciRecombination

-- ============================================================================
-- Section 3: Paper 17 Theorem 5.6 -- Unconditional Non-Wrapping Composed-Round Barrier
-- ============================================================================

section NonWrappingFrobeniusBarrier

/-- Exact 4x-per-3-steps Fibonacci growth: `4 * fib (m + 2) ≤ fib (m + 5)` for EVERY `m : Nat`. -/
theorem fib_step_four (m : Nat) : 4 * fib (m + 2) ≤ fib (m + 5) := by
  have h5 : fib (m + 5) = fib (m + 4) + fib (m + 3) := rfl
  have h4 : fib (m + 4) = fib (m + 3) + fib (m + 2) := rfl
  have h3 : fib (m + 3) = fib (m + 2) + fib (m + 1) := rfl
  have h2 : fib (m + 2) = fib (m + 1) + fib m := rfl
  have hm : fib m ≤ fib (m + 1) := fib_mono_step m
  omega

/-- Exact integer exponential lower bound `2^(2*k) ≤ fib (3*k + 2)` for ALL `k : Nat`. -/
theorem pow_two_two_k_le_fib (k : Nat) : 2 ^ (2 * k) ≤ fib (3 * k + 2) := by
  induction k with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
      have he : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [he, Nat.pow_add]; grind
    have hidx : 3 * (m + 1) + 2 = 3 * m + 5 := by omega
    rw [hpow, hidx]
    exact Nat.le_trans (Nat.mul_le_mul_left 4 ih) (fib_step_four (3 * m))

/-- Classical Fibonacci addition identity: `fib (a + b + 1) = fib (a + 1) * fib (b + 1) + fib a * fib b`. -/
theorem fib_add_succ (a : Nat) : ∀ b : Nat,
    fib (a + b + 1) = fib (a + 1) * fib (b + 1) + fib a * fib b
  | 0 => by simp [fib]
  | 1 => by simp [fib]
  | b + 2 => by
    have ih1 := fib_add_succ a (b + 1)
    have ih0 := fib_add_succ a b
    have hstep : fib (a + (b + 2) + 1) = fib (a + (b + 1) + 1) + fib (a + b + 1) := rfl
    have hb1 : fib (b + 3) = fib (b + 2) + fib (b + 1) := rfl
    have hb0 : fib (b + 2) = fib (b + 1) + fib b := rfl
    rw [hstep, ih1, ih0, hb1, hb0]; grind

/-- Sharper `512x`-per-13-steps Fibonacci growth (`2^9 < φ^13`): `512 * fib (m + 4) ≤ fib (m + 17)`. -/
theorem fib_step_512 (m : Nat) : 512 * fib (m + 4) ≤ fib (m + 17) := by
  have hadd := fib_add_succ 13 (m + 3)
  have hidx : 13 + (m + 3) + 1 = m + 17 := by omega
  have hidx4 : m + 3 + 1 = m + 4 := by omega
  rw [hidx, hidx4] at hadd
  have hf14 : fib 14 = 377 := by decide
  have hf13 : fib 13 = 233 := by decide
  rw [hf14, hf13] at hadd
  have h4 : fib (m + 4) = fib (m + 3) + fib (m + 2) := rfl
  have h3 : fib (m + 3) = fib (m + 2) + fib (m + 1) := rfl
  have h2 : fib (m + 2) = fib (m + 1) + fib m := rfl
  have hm : fib m ≤ fib (m + 1) := fib_mono_step m
  omega

/-- Sharp `26/9`-rate exponential lower bound: `3 * 2^(9*q) ≤ fib (13*q + 4)` for ALL `q : Nat`. -/
theorem three_mul_pow_nine_le_fib (q : Nat) : 3 * 2 ^ (9 * q) ≤ fib (13 * q + 4) := by
  induction q with
  | zero => decide
  | succ m ih =>
    have hpow : 3 * 2 ^ (9 * (m + 1)) = 512 * (3 * 2 ^ (9 * m)) := by
      have he : 9 * (m + 1) = 9 * m + 9 := by omega
      rw [he, Nat.pow_add]; grind
    have hidx : 13 * (m + 1) + 4 = 13 * m + 17 := by omega
    rw [hpow, hidx]
    exact Nat.le_trans (Nat.mul_le_mul_left 512 ih) (fib_step_512 (13 * m))

/-- Relay-flat `all_A` unreduced exponent recurrence lower bound: `fib (r - q + 1) ≤ E r q`. -/
theorem relay_flat_allA_fib_lower (E : Nat → Nat → Nat)
    (h0 : 1 ≤ E 0 0)
    (h10 : 1 ≤ E 1 0) (h11 : 1 ≤ E 1 1)
    (hrec : ∀ r q, q ≤ r → E (r + 1) q + E r q ≤ E (r + 2) q)
    (hdiag : ∀ r, E (r + 1) (r + 1) ≤ E (r + 2) (r + 1) ∧ 1 ≤ E (r + 2) (r + 2)) :
    ∀ r q, q ≤ r → fib (r - q + 1) ≤ E r q
  | 0, q, hq => by
    have : q = 0 := by omega
    subst this; exact h0
  | 1, q, hq => by
    by_cases hq0 : q = 0
    · subst hq0; exact h10
    · have : q = 1 := by omega
      subst this; exact h11
  | r + 2, q, hq => by
    by_cases hq2 : q = r + 2
    · subst hq2
      have : r + 2 - (r + 2) + 1 = 1 := by omega
      rw [this]; exact (hdiag r).2
    · by_cases hq1 : q = r + 1
      · subst hq1
        have hprev := relay_flat_allA_fib_lower E h0 h10 h11 hrec hdiag (r + 1) (r + 1) (Nat.le_refl _)
        have h1 : r + 2 - (r + 1) + 1 = 2 := by omega
        have h2 : r + 1 - (r + 1) + 1 = 1 := by omega
        rw [h2] at hprev; rw [h1]
        exact Nat.le_trans hprev (hdiag r).1
      · have hqr : q ≤ r := by omega
        have ih1 := relay_flat_allA_fib_lower E h0 h10 h11 hrec hdiag (r + 1) q (by omega)
        have ih0 := relay_flat_allA_fib_lower E h0 h10 h11 hrec hdiag r q hqr
        have hf : fib (r + 2 - q + 1) = fib (r + 1 - q + 1) + fib (r - q + 1) := by
          have ha : r + 2 - q + 1 = (r - q + 1) + 2 := by omega
          have hb : r + 1 - q + 1 = (r - q + 1) + 1 := by omega
          rw [ha, hb]; rfl
        rw [hf]
        exact Nat.le_trans (Nat.add_le_add ih1 ih0) (hrec r q hqr)

/-- Non-wrapping sum bound from Paper 17 Corollary 5.4's 2-adic rotation inequality. -/
theorem nonwrapping_sum_le_scaled_Vrot {k s : Nat} (hk : 1 ≤ k) (hs : s ≤ k) (E : List Nat)
    (hnowrap : ∀ x, x ∈ E → x ≤ modN k) :
    E.sum ≤ 2 ^ s * V_rot k s E := by
  induction E with
  | nil => simp [V_rot]
  | cons x xs ih =>
    simp only [List.sum_cons, V_rot, List.map_cons, Nat.mul_add]
    have hx : x ≤ 2 ^ s * rot k s x :=
      two_adic_rotation_lower_bound hk hs (hnowrap x (List.Mem.head _))
    have hxs : xs.sum ≤ 2 ^ s * V_rot k s xs :=
      ih (fun y hy => hnowrap y (List.Mem.tail _ hy))
    exact Nat.add_le_add hx hxs

/-- Core pure-`Nat` barrier: `fib (R + 2) - 1 ≤ 2^(k-1) * (2^k - 2)` forces `fib(R+2) < 2^(2k-1)`, `R < 3k`, and `9*R ≤ 26*k + 87`. -/
theorem fib_barrier_implies_round_bounds {k R : Nat} (hk : 2 ≤ k)
    (hbound : fib (R + 2) - 1 ≤ 2 ^ (k - 1) * (2 ^ k - 2)) :
    fib (R + 2) < 2 ^ (2 * k - 1) ∧ fib (R + 2) < 2 ^ (2 * k) ∧
    R < 3 * k ∧ 9 * R ≤ 26 * k + 87 := by
  have h2k_ge : 4 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
    exact this
  have hprod : 2 ^ (k - 1) * 2 ^ k = 2 ^ (2 * k - 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hsub_mul : 2 ^ (k - 1) * (2 ^ k - 2) = 2 ^ (2 * k - 1) - 2 ^ k := by
    rw [Nat.mul_sub_left_distrib, hprod]
    have h2 : 2 ^ (k - 1) * 2 = 2 ^ k := by
      rw [← Nat.pow_succ]; congr 1; omega
    rw [h2]
  have h2k_le : 2 ^ k ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt1 : fib (R + 2) < 2 ^ (2 * k - 1) := by omega
  have hlt2 : fib (R + 2) < 2 ^ (2 * k) := by
    have : 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hR_3k : R < 3 * k := by
    by_cases hge : 3 * k ≤ R
    · have h1 := fib_mono (show 3 * k + 2 ≤ R + 2 by omega)
      have h2 := pow_two_two_k_le_fib k
      omega
    · omega
  have hR_26_9 : 9 * R ≤ 26 * k + 87 := by
    let q := (2 * k + 6) / 9
    have hq_hi : 9 * q ≤ 2 * k + 6 := by omega
    have hq_lo : 2 * k - 1 ≤ 9 * q + 1 := by omega
    have hpow_le : 2 ^ (2 * k - 1) ≤ 2 ^ (9 * q + 1) := Nat.pow_le_pow_right (by omega) hq_lo
    have hpow_eq : 2 ^ (9 * q + 1) = 2 * 2 ^ (9 * q) := by rw [Nat.pow_succ]; omega
    have h3 : 2 ^ (2 * k - 1) ≤ 3 * 2 ^ (9 * q) := by omega
    have hfib_q := three_mul_pow_nine_le_fib q
    have hR_lt : R + 2 < 13 * q + 4 := by
      by_cases hge : 13 * q + 4 ≤ R + 2
      · have := fib_mono hge; omega
      · omega
    omega
  exact ⟨hlt1, hlt2, hR_3k, hR_26_9⟩

/-- Flagship Theorem 3 (Paper 17 Theorem 5.6):
    Unconditional non-wrapping Frobenius composed-round barrier in pure `Nat`
    (zero floating point!): relay-flat `all_A` Fibonacci weight lower bound +
    non-wrapping `Val_min ≤ 2^k - 2` forces `fib (R + 2) - 1 ≤ 2^(k-1) * (2^k - 2)`,
    `fib (R + 2) < 2^(2*k - 1)`, `R < 3 * k`, and `9 * R ≤ 26 * k + 87`. -/
theorem nonwrapping_frobenius_composed_round_barrier :
    -- (1) Exact Fibonacci exponential lower bounds `2^(2*k) ≤ fib (3*k + 2)` and `3 * 2^(9*q) ≤ fib (13*q + 4)`
    (∀ k : Nat, 2 ^ (2 * k) ≤ fib (3 * k + 2)) ∧
    (∀ q : Nat, 3 * 2 ^ (9 * q) ≤ fib (13 * q + 4)) ∧
    -- (2) Relay-flat `all_A` unreduced total weight at row `r` is at least `fib (r + 3) - 1`
    (∀ E : Nat → Nat → Nat,
      1 ≤ E 0 0 → 1 ≤ E 1 0 → 1 ≤ E 1 1 →
      (∀ r q, q ≤ r → E (r + 1) q + E r q ≤ E (r + 2) q) →
      (∀ r, E (r + 1) (r + 1) ≤ E (r + 2) (r + 1) ∧ 1 ≤ E (r + 2) (r + 2)) →
      ∀ r : Nat, fib (r + 3) - 1 ≤ sumRange (r + 1) (E r)) ∧
    -- (3) End-to-end non-wrapping composed-round barrier for EVERY `k ≥ 2` and ANY non-wrapping list `E`
    (∀ k R : Nat, 2 ≤ k → ∀ E : List Nat,
      (∀ x, x ∈ E → x ≤ 2 ^ k - 2) →
      fib (R + 2) - 1 ≤ E.sum →
      Val_min k E ≤ 2 ^ k - 2 →
      fib (R + 2) - 1 ≤ 2 ^ (k - 1) * (2 ^ k - 2) ∧
      fib (R + 2) < 2 ^ (2 * k - 1) ∧
      fib (R + 2) < 2 ^ (2 * k) ∧
      R < 3 * k ∧
      9 * R ≤ 26 * k + 87) := by
  refine ⟨pow_two_two_k_le_fib, three_mul_pow_nine_le_fib, ?_, ?_⟩
  · intro E h0 h10 h11 hrec hdiag r
    rw [← plain_allA_row_weight r]
    apply sumRange_le; intro q hq
    have hidx : r + 1 - q = r - q + 1 := by omega
    rw [hidx]
    exact relay_flat_allA_fib_lower E h0 h10 h11 hrec hdiag r q (by omega)
  · intro k R hk E hnowrap hsum hval
    have hk1 : 1 ≤ k := by omega
    obtain ⟨s, hs, hmin⟩ := exists_minRange hk1 (fun s => V_rot k s E)
    have hVs : V_rot k s E ≤ 2 ^ k - 2 := by rw [← hmin]; exact hval
    have hE_le : E.sum ≤ 2 ^ s * V_rot k s E :=
      nonwrapping_sum_le_scaled_Vrot hk1 (Nat.le_of_lt hs) E
        (fun x hx => Nat.le_trans (hnowrap x hx) (by unfold modN; omega))
    have h2s : 2 ^ s ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hbound : fib (R + 2) - 1 ≤ 2 ^ (k - 1) * (2 ^ k - 2) :=
      Nat.le_trans hsum (Nat.le_trans hE_le (Nat.mul_le_mul h2s hVs))
    obtain ⟨h1, h2, h3, h4⟩ := fib_barrier_implies_round_bounds hk hbound
    exact ⟨hbound, h1, h2, h3, h4⟩

end NonWrappingFrobeniusBarrier

-- ============================================================================
-- Section 4: `S4+` `k = 3` Shortened Algebraic Closure & Sub-case 2c Certificate
-- ============================================================================

section S4PlusK3

local infixl:65 " +q " => Q.add
local infixl:65 " -q " => Q.sub
local infixl:70 " *q " => Q.mul

/-- Exact `k = 3` geometric sequence `G_0 = 1`, `G_{h+1} = (3 + G_h) / c`. -/
def G_seq (c : Q) (hc : 0 < c.num) : Nat → Q
  | 0 => Q.one
  | h + 1 => Q.divPos (Q.ofNat 3 +q G_seq c hc h) c hc

/-- Exact negative powers `u_h = c^{-h}`. -/
def u_seq (c : Q) (hc : 0 < c.num) : Nat → Q
  | 0 => Q.one
  | h + 1 => Q.divPos (u_seq c hc h) c hc

/-- Exact `(G3)` recurrence identity: `(c - 1) * G_h = 3 * (1 - c^{-h}) + (c - 1) * c^{-h}`. -/
theorem G_seq_identity_G3 (c : Q) (hc : 0 < c.num) :
    ∀ h : Nat, Q.eqv ((c -q Q.one) *q G_seq c hc h)
      (Q.ofNat 3 *q (Q.one -q u_seq c hc h) +q (c -q Q.one) *q u_seq c hc h)
  | 0 => by
    simp only [G_seq, u_seq, Q.eqv, Q.add, Q.sub, Q.mul, Q.ofNat, Q.one, Int.natCast_mul]
    grind
  | h + 1 => by
    have ih := G_seq_identity_G3 c hc h
    apply Q.eqv_cancel_mul_right hc
    have hG : Q.eqv (G_seq c hc (h + 1) *q c) (Q.ofNat 3 +q G_seq c hc h) :=
      Q.divPos_mul_cancel hc
    have hu : Q.eqv (u_seq c hc (h + 1) *q c) (u_seq c hc h) :=
      Q.divPos_mul_cancel hc
    have hL : Q.eqv (((c -q Q.one) *q G_seq c hc (h + 1)) *q c)
        ((c -q Q.one) *q (Q.ofNat 3 +q G_seq c hc h)) := by
      have hassoc : Q.eqv (((c -q Q.one) *q G_seq c hc (h + 1)) *q c)
          ((c -q Q.one) *q (G_seq c hc (h + 1) *q c)) := by
        simp only [Q.eqv, Q.sub, Q.mul, Q.one, Int.natCast_mul]; grind
      exact Q.eqv_trans hassoc (Q.eqv_mul (Q.eqv_refl _) hG)
    have hL2 : Q.eqv ((c -q Q.one) *q (Q.ofNat 3 +q G_seq c hc h))
        (Q.ofNat 3 *q (c -q Q.one) +q (c -q Q.one) *q G_seq c hc h) := by
      simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.ofNat, Q.one, Int.natCast_mul]; grind
    have hL3 : Q.eqv (Q.ofNat 3 *q (c -q Q.one) +q (c -q Q.one) *q G_seq c hc h)
        (Q.ofNat 3 *q (c -q Q.one) +q
          (Q.ofNat 3 *q (Q.one -q u_seq c hc h) +q (c -q Q.one) *q u_seq c hc h)) :=
      Q.eqv_add (Q.eqv_refl _) ih
    have hR : Q.eqv ((Q.ofNat 3 *q (Q.one -q u_seq c hc (h + 1)) +q
          (c -q Q.one) *q u_seq c hc (h + 1)) *q c)
        (Q.ofNat 3 *q (c -q u_seq c hc h) +q (c -q Q.one) *q u_seq c hc h) := by
      have h1 : Q.eqv ((Q.ofNat 3 *q (Q.one -q u_seq c hc (h + 1)) +q
            (c -q Q.one) *q u_seq c hc (h + 1)) *q c)
          (Q.ofNat 3 *q (c -q (u_seq c hc (h + 1) *q c)) +q
            (c -q Q.one) *q (u_seq c hc (h + 1) *q c)) := by
        simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.ofNat, Q.one, Int.natCast_mul]; grind
      exact Q.eqv_trans h1 (Q.eqv_add (Q.eqv_mul (Q.eqv_refl _) (Q.eqv_sub (Q.eqv_refl _) hu))
        (Q.eqv_mul (Q.eqv_refl _) hu))
    have hmid : Q.eqv (Q.ofNat 3 *q (c -q Q.one) +q
          (Q.ofNat 3 *q (Q.one -q u_seq c hc h) +q (c -q Q.one) *q u_seq c hc h))
        (Q.ofNat 3 *q (c -q u_seq c hc h) +q (c -q Q.one) *q u_seq c hc h) := by
      simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.ofNat, Q.one, Int.natCast_mul]; grind
    exact Q.eqv_trans (Q.eqv_trans (Q.eqv_trans hL hL2) (Q.eqv_trans hL3 hmid)) (Q.eqv_symm hR)

/-- Paper 17 Theorem 3.3 shortened `h ≥ 2` exact polynomial identity:
    under `(G3)`, `(c + 1)(G(c + 2) - 3u) - 6(cG - 1) = 3c + u(c^2 - 9c + 5)`. -/
theorem s4plus_k3_h_ge_2_identity (c u G : Q)
    (hG3 : Q.eqv ((c -q Q.one) *q G) (Q.ofNat 3 *q (Q.one -q u) +q (c -q Q.one) *q u)) :
    Q.eqv ((c +q Q.one) *q (G *q (c +q Q.ofNat 2) -q Q.ofNat 3 *q u) -q
           Q.ofNat 6 *q (c *q G -q Q.one))
          (Q.ofNat 3 *q c +q u *q (c *q c -q Q.ofNat 9 *q c +q Q.ofNat 5)) := by
  have h1 : Q.eqv ((c +q Q.one) *q (G *q (c +q Q.ofNat 2) -q Q.ofNat 3 *q u) -q
        Q.ofNat 6 *q (c *q G -q Q.one))
      ((c -q Q.ofNat 2) *q ((c -q Q.one) *q G) -q
        Q.ofNat 3 *q (c +q Q.one) *q u +q Q.ofNat 6) := by
    simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.ofNat, Q.one, Int.natCast_mul]; grind
  have h2 : Q.eqv ((c -q Q.ofNat 2) *q ((c -q Q.one) *q G) -q
        Q.ofNat 3 *q (c +q Q.one) *q u +q Q.ofNat 6)
      ((c -q Q.ofNat 2) *q (Q.ofNat 3 *q (Q.one -q u) +q (c -q Q.one) *q u) -q
        Q.ofNat 3 *q (c +q Q.one) *q u +q Q.ofNat 6) :=
    Q.eqv_add (Q.eqv_sub (Q.eqv_mul (Q.eqv_refl _) hG3) (Q.eqv_refl _)) (Q.eqv_refl _)
  have h3 : Q.eqv ((c -q Q.ofNat 2) *q (Q.ofNat 3 *q (Q.one -q u) +q (c -q Q.one) *q u) -q
        Q.ofNat 3 *q (c +q Q.one) *q u +q Q.ofNat 6)
      (Q.ofNat 3 *q c +q u *q (c *q c -q Q.ofNat 9 *q c +q Q.ofNat 5)) := by
    simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.ofNat, Q.one, Int.natCast_mul]; grind
  exact Q.eqv_trans (Q.eqv_trans h1 h2) h3

/-- Strict positivity of the shortened `h ≥ 2` RHS for ALL rational `c > 1` and `0 < u ≤ c^{-2}`. -/
theorem s4plus_k3_h_ge_2_pos (c u : Q) (hc : Q.lt Q.one c) (hu_pos : Q.lt Q.zero u)
    (hu_le : Q.le (c *q c *q u) Q.one) :
    Q.lt Q.zero (Q.ofNat 3 *q c +q u *q (c *q c -q Q.ofNat 9 *q c +q Q.ofNat 5)) := by
  let t := c -q Q.one
  have ht : Q.lt Q.zero t := Q.lt_iff_pos_sub.mp hc
  have hc_pos : Q.lt Q.zero c := Q.lt_zero_of_lt_one hc
  have h1mu : Q.le Q.zero (Q.one -q c *q c *q u) := Q.le_iff_nonneg_sub.mp hu_le
  have h3c : Q.le Q.zero (Q.ofNat 3 *q c) := by
    have hpos3c := Q.mul_pos (Q.ofNat_pos (by omega : 0 < 3)) hc_pos
    simp only [Q.le, Q.lt, Q.zero] at hpos3c ⊢; omega
  have hterm1 : Q.le Q.zero (Q.ofNat 3 *q c *q (Q.one -q c *q c *q u)) := Q.mul_nonneg h3c h1mu
  have hquad : Q.lt Q.zero (Q.ofNat 2 +q Q.ofNat 10 *q t +q Q.ofNat 3 *q t *q t) :=
    Q.add_pos (Q.add_pos (by simp [Q.lt, Q.zero, Q.ofNat])
      (Q.mul_pos (by simp [Q.lt, Q.zero, Q.ofNat]) ht))
      (Q.mul_pos (Q.mul_pos (by simp [Q.lt, Q.zero, Q.ofNat]) ht) ht)
  have hterm2 : Q.lt Q.zero (u *q (t *q (Q.ofNat 2 +q Q.ofNat 10 *q t +q Q.ofNat 3 *q t *q t))) :=
    Q.mul_pos hu_pos (Q.mul_pos ht hquad)
  have hsum := Q.add_pos_of_nonneg_of_pos hterm1 hterm2
  refine Q.lt_of_eqv_right ?_ hsum
  simp only [t, Q.eqv, Q.add, Q.sub, Q.mul, Q.ofNat, Q.one, Int.natCast_mul]
  grind

/-- Positive denominator `4*c + 5 > 0` whenever `c > 1`. -/
theorem four_c_plus_five_pos {c : Q} (hc : Q.lt Q.one c) :
    0 < (Q.ofNat 4 *q c +q Q.ofNat 5).num := by
  have hcn : (c.den : Int) < c.num := by simp only [Q.lt, Q.one] at hc; omega
  have hcd : (0 : Int) < (c.den : Int) := Q.den_pos_int c
  simp only [Q.add, Q.mul, Q.ofNat]
  omega

/-- Exact `h = 1` threshold `e_1 = (21 - 12*c) / (4*c + 5)`. -/
def e1_k3 (c : Q) (hc : Q.lt Q.one c) : Q :=
  Q.divPos (Q.ofNat 21 -q Q.ofNat 12 *q c) (Q.ofNat 4 *q c +q Q.ofNat 5) (four_c_plus_five_pos hc)

/-- Exact Sub-case 2c quadratic `φ(c, e) = e^2*c^2 + 4*e*c^2 - c - 4`. -/
def phi_k3 (c e : Q) : Q :=
  e *q e *q c *q c +q Q.ofNat 4 *q e *q c *q c -q c -q Q.ofNat 4

/-- Corrected `h = 1` Sub-case 2c certificate (Paper 17 Theorem 3.3):
    `(4c + 5)^2 * φ(c, e_1) = -t * (135 + 803*t + 616*t^2 + 48*t^3)` with `t = c - 1`. -/
theorem s4plus_k3_subcase2c_identity (c : Q) (hc : Q.lt Q.one c) :
    let t := c -q Q.one
    let d := Q.ofNat 4 *q c +q Q.ofNat 5
    Q.eqv (d *q d *q phi_k3 c (e1_k3 c hc))
          (Q.neg (t *q (Q.ofNat 135 +q Q.ofNat 803 *q t +q
                        Q.ofNat 616 *q t *q t +q Q.ofNat 48 *q t *q t *q t))) := by
  intro t d
  have hmul : Q.eqv (e1_k3 c hc *q d) (Q.ofNat 21 -q Q.ofNat 12 *q c) :=
    Q.divPos_mul_cancel (four_c_plus_five_pos hc)
  have h1 : Q.eqv (d *q d *q phi_k3 c (e1_k3 c hc))
      ((e1_k3 c hc *q d) *q (e1_k3 c hc *q d) *q c *q c +q
        Q.ofNat 4 *q (e1_k3 c hc *q d) *q d *q c *q c -q (c +q Q.ofNat 4) *q d *q d) := by
    unfold phi_k3
    simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.ofNat, Int.natCast_mul]; grind
  have h2 : Q.eqv ((e1_k3 c hc *q d) *q (e1_k3 c hc *q d) *q c *q c +q
        Q.ofNat 4 *q (e1_k3 c hc *q d) *q d *q c *q c -q (c +q Q.ofNat 4) *q d *q d)
      ((Q.ofNat 21 -q Q.ofNat 12 *q c) *q (Q.ofNat 21 -q Q.ofNat 12 *q c) *q c *q c +q
        Q.ofNat 4 *q (Q.ofNat 21 -q Q.ofNat 12 *q c) *q d *q c *q c -q
        (c +q Q.ofNat 4) *q d *q d) :=
    Q.eqv_sub
      (Q.eqv_add
        (Q.eqv_mul (Q.eqv_mul (Q.eqv_mul hmul hmul) (Q.eqv_refl _)) (Q.eqv_refl _))
        (Q.eqv_mul (Q.eqv_mul (Q.eqv_mul (Q.eqv_mul (Q.eqv_refl _) hmul) (Q.eqv_refl _)) (Q.eqv_refl _)) (Q.eqv_refl _)))
      (Q.eqv_refl _)
  have h3 : Q.eqv ((Q.ofNat 21 -q Q.ofNat 12 *q c) *q (Q.ofNat 21 -q Q.ofNat 12 *q c) *q c *q c +q
        Q.ofNat 4 *q (Q.ofNat 21 -q Q.ofNat 12 *q c) *q d *q c *q c -q
        (c +q Q.ofNat 4) *q d *q d)
      (Q.neg (t *q (Q.ofNat 135 +q Q.ofNat 803 *q t +q
                    Q.ofNat 616 *q t *q t +q Q.ofNat 48 *q t *q t *q t))) := by
    simp only [t, d, Q.eqv, Q.neg, Q.add, Q.sub, Q.mul, Q.ofNat, Q.one, Int.natCast_mul]
    grind
  exact Q.eqv_trans (Q.eqv_trans h1 h2) h3

/-- Strict negativity of `φ(c, e)` and `M_1 < 1/c` for ALL `c > 1` and ALL `0 < e ≤ e_1`. -/
theorem s4plus_k3_subcase2c_neg_and_M1 (c e : Q) (hc : Q.lt Q.one c)
    (he_pos : Q.lt Q.zero e) (he_le : Q.le e (e1_k3 c hc)) :
    Q.lt (phi_k3 c e) Q.zero ∧
    Q.lt Q.zero (c +q Q.ofNat 4 -q e *q e *q c *q c) ∧
    Q.lt (Q.ofNat 4 *q e *q c *q c) (c +q Q.ofNat 4 -q e *q e *q c *q c) := by
  let t := c -q Q.one
  let d := Q.ofNat 4 *q c +q Q.ofNat 5
  have ht : Q.lt Q.zero t := Q.lt_iff_pos_sub.mp hc
  have hd_pos : Q.lt Q.zero d := Q.lt_zero_of_num_pos (four_c_plus_five_pos hc)
  have hpoly_pos : Q.lt Q.zero (t *q (Q.ofNat 135 +q Q.ofNat 803 *q t +q
      Q.ofNat 616 *q t *q t +q Q.ofNat 48 *q t *q t *q t)) :=
    Q.mul_pos ht (Q.add_pos (Q.add_pos (Q.add_pos
      (by simp [Q.lt, Q.zero, Q.ofNat])
      (Q.mul_pos (by simp [Q.lt, Q.zero, Q.ofNat]) ht))
      (Q.mul_pos (Q.mul_pos (by simp [Q.lt, Q.zero, Q.ofNat]) ht) ht))
      (Q.mul_pos (Q.mul_pos (Q.mul_pos (by simp [Q.lt, Q.zero, Q.ofNat]) ht) ht) ht))
  have hid := s4plus_k3_subcase2c_identity c hc
  have hneg_prod : Q.lt Q.zero (Q.neg (d *q d *q phi_k3 c (e1_k3 c hc))) := by
    have heqv : Q.eqv (t *q (Q.ofNat 135 +q Q.ofNat 803 *q t +q
        Q.ofNat 616 *q t *q t +q Q.ofNat 48 *q t *q t *q t))
        (Q.neg (d *q d *q phi_k3 c (e1_k3 c hc))) := by
      have hsym := Q.eqv_symm hid
      simp only [Q.eqv, Q.neg] at hsym ⊢
      grind
    exact Q.lt_of_eqv_right heqv hpoly_pos
  have hneg_phi1 : Q.lt Q.zero (Q.neg (phi_k3 c (e1_k3 c hc))) := by
    have hd2 : Q.lt Q.zero (d *q d) := Q.mul_pos hd_pos hd_pos
    have hmul_neg : Q.lt Q.zero ((d *q d) *q Q.neg (phi_k3 c (e1_k3 c hc))) := by
      refine Q.lt_of_eqv_right ?_ hneg_prod
      simp only [Q.eqv, Q.neg, Q.mul, Int.natCast_mul]; grind
    exact Q.pos_of_mul_pos_right hd2 hmul_neg
  have hdiff_nonneg : Q.le Q.zero (phi_k3 c (e1_k3 c hc) -q phi_k3 c e) := by
    have hsub_e : Q.le Q.zero (e1_k3 c hc -q e) := Q.le_iff_nonneg_sub.mp he_le
    have he1_pos : Q.lt Q.zero (e1_k3 c hc) := by
      have h1 : Q.lt Q.zero e := he_pos
      have h2 : Q.le e (e1_k3 c hc) := he_le
      simp only [Q.lt, Q.le, Q.zero] at h1 h2 ⊢
      have hed := Q.den_pos_int e
      have he1d := Q.den_pos_int (e1_k3 c hc)
      have hpos1 : 0 < e.num * ((e1_k3 c hc).den : Int) := Int.mul_pos (by omega) he1d
      have hpos2 : 0 < (e1_k3 c hc).num * (e.den : Int) := by omega
      by_cases h : 0 < (e1_k3 c hc).num
      · omega
      · have := Int.mul_nonpos_of_nonpos_of_nonneg (show (e1_k3 c hc).num ≤ 0 by omega) (by omega : 0 ≤ (e.den : Int))
        omega
    have hfactor : Q.le Q.zero ((e1_k3 c hc -q e) *q (c *q c *q (e1_k3 c hc +q e +q Q.ofNat 4))) := by
      have hc_pos : Q.lt Q.zero c := by
        simp only [Q.lt, Q.one, Q.zero] at hc ⊢; have := Q.den_pos_int c; omega
      have hsum4 : Q.lt Q.zero (e1_k3 c hc +q e +q Q.ofNat 4) :=
        Q.add_pos (Q.add_pos he1_pos he_pos) (by simp [Q.lt, Q.zero, Q.ofNat])
      have hc2s : Q.lt Q.zero (c *q c *q (e1_k3 c hc +q e +q Q.ofNat 4)) :=
        Q.mul_pos (Q.mul_pos hc_pos hc_pos) hsum4
      exact Q.mul_nonneg hsub_e (by simp only [Q.le, Q.lt, Q.zero] at hc2s ⊢; omega)
    have heqv_diff : Q.eqv ((e1_k3 c hc -q e) *q (c *q c *q (e1_k3 c hc +q e +q Q.ofNat 4)))
        (phi_k3 c (e1_k3 c hc) -q phi_k3 c e) := by
      unfold phi_k3
      simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.ofNat, Int.natCast_mul]; grind
    simp only [Q.le, Q.zero] at hfactor ⊢
    simp only [Q.eqv] at heqv_diff
    have hd1 := Q.den_pos_int ((e1_k3 c hc -q e) *q (c *q c *q (e1_k3 c hc +q e +q Q.ofNat 4)))
    have hd2 := Q.den_pos_int (phi_k3 c (e1_k3 c hc) -q phi_k3 c e)
    have hnn1 : 0 ≤ ((e1_k3 c hc -q e) *q (c *q c *q (e1_k3 c hc +q e +q Q.ofNat 4))).num *
        ((phi_k3 c (e1_k3 c hc) -q phi_k3 c e).den : Int) := Int.mul_nonneg (by omega) (by omega)
    have hnn2 : 0 ≤ (phi_k3 c (e1_k3 c hc) -q phi_k3 c e).num *
        (((e1_k3 c hc -q e) *q (c *q c *q (e1_k3 c hc +q e +q Q.ofNat 4))).den : Int) := by omega
    by_cases h : 0 ≤ (phi_k3 c (e1_k3 c hc) -q phi_k3 c e).num
    · omega
    · have := Int.mul_neg_of_neg_of_pos (show (phi_k3 c (e1_k3 c hc) -q phi_k3 c e).num < 0 by omega) hd1
      omega
  have hneg_phi : Q.lt (phi_k3 c e) Q.zero := by
    have hsum_pos := Q.add_pos_of_nonneg_of_pos hdiff_nonneg hneg_phi1
    have heqv_neg : Q.eqv ((phi_k3 c (e1_k3 c hc) -q phi_k3 c e) +q Q.neg (phi_k3 c (e1_k3 c hc)))
        (Q.neg (phi_k3 c e)) := by
      simp only [Q.eqv, Q.add, Q.sub, Q.neg, Int.natCast_mul]; grind
    have hpos_nege := Q.lt_of_eqv_right heqv_neg hsum_pos
    simp only [Q.lt, Q.zero, Q.neg] at hpos_nege ⊢; omega
  have hM1_lt : Q.lt (Q.ofNat 4 *q e *q c *q c) (c +q Q.ofNat 4 -q e *q e *q c *q c) := by
    apply Q.lt_iff_pos_sub.mpr
    have hpos_nege : Q.lt Q.zero (Q.neg (phi_k3 c e)) := by
      simp only [Q.lt, Q.zero, Q.neg] at hneg_phi ⊢; omega
    refine Q.lt_of_eqv_right ?_ hpos_nege
    unfold phi_k3
    simp only [Q.eqv, Q.neg, Q.add, Q.sub, Q.mul, Q.ofNat, Int.natCast_mul]; grind
  have hc_pos : Q.lt Q.zero c := by
    simp only [Q.lt, Q.one, Q.zero] at hc ⊢; have := Q.den_pos_int c; omega
  have h4ec2 : Q.lt Q.zero (Q.ofNat 4 *q e *q c *q c) :=
    Q.mul_pos (Q.mul_pos (Q.mul_pos (by simp [Q.lt, Q.zero, Q.ofNat]) he_pos) hc_pos) hc_pos
  have hden_pos : Q.lt Q.zero (c +q Q.ofNat 4 -q e *q e *q c *q c) := by
    have hdiff := Q.lt_iff_pos_sub.mp hM1_lt
    have hsum := Q.add_pos h4ec2 hdiff
    refine Q.lt_of_eqv_right ?_ hsum
    simp only [Q.eqv, Q.add, Q.sub, Int.natCast_mul]; grind
  exact ⟨hneg_phi, hden_pos, hM1_lt⟩

/-- Flagship Theorem 4 (Paper 17 Theorem 3.3, `S4+` `k = 3` Closure):
    Mechanizes ALL key algebraic certificates closing `S4+` at `k = 3` over
    exact rationals `Q`: (1) `(G3)` recurrence for `G_seq`, (2) shortened
    `h ≥ 2` identity & strict positivity for ALL `c > 1, 0 < u ≤ c^{-2}`,
    (3) corrected `h = 1` Sub-case 2c certificate `(4c+5)^2 φ(c, e_1) = -t(135 + 803t + 616t^2 + 48t^3) < 0`
    and contradiction `M_1 < 1/c` for ALL `0 < e ≤ e_1`, and (4) Sub-case 2a/2b closures. -/
theorem s4plus_k3_shortened_and_subcase2c_closure :
    -- (1) Exact `(G3)` recurrence identity for `G_seq c h`
    (∀ (c : Q) (hc : 0 < c.num) (h : Nat),
      Q.eqv ((c -q Q.one) *q G_seq c hc h)
        (Q.ofNat 3 *q (Q.one -q u_seq c hc h) +q (c -q Q.one) *q u_seq c hc h)) ∧
    -- (2) Shortened `h ≥ 2` identity & strict positivity for ALL `c > 1, 0 < u ≤ c^{-2}`
    (∀ (c u G : Q), Q.lt Q.one c → Q.lt Q.zero u → Q.le (c *q c *q u) Q.one →
      Q.eqv ((c -q Q.one) *q G) (Q.ofNat 3 *q (Q.one -q u) +q (c -q Q.one) *q u) →
      Q.eqv ((c +q Q.one) *q (G *q (c +q Q.ofNat 2) -q Q.ofNat 3 *q u) -q
             Q.ofNat 6 *q (c *q G -q Q.one))
            (Q.ofNat 3 *q c +q u *q (c *q c -q Q.ofNat 9 *q c +q Q.ofNat 5)) ∧
      Q.lt (Q.ofNat 6 *q (c *q G -q Q.one))
           ((c +q Q.one) *q (G *q (c +q Q.ofNat 2) -q Q.ofNat 3 *q u))) ∧
    -- (3) Corrected `h = 1` Sub-case 2c certificate & `M_1 < 1/c` for ALL `c > 1, 0 < e ≤ e_1`
    (∀ (c : Q) (hc : Q.lt Q.one c),
      let t := c -q Q.one
      let d := Q.ofNat 4 *q c +q Q.ofNat 5
      Q.eqv (d *q d *q phi_k3 c (e1_k3 c hc))
            (Q.neg (t *q (Q.ofNat 135 +q Q.ofNat 803 *q t +q
                          Q.ofNat 616 *q t *q t +q Q.ofNat 48 *q t *q t *q t))) ∧
      (∀ e : Q, Q.lt Q.zero e → Q.le e (e1_k3 c hc) →
        Q.lt (phi_k3 c e) Q.zero ∧
        Q.lt Q.zero (c +q Q.ofNat 4 -q e *q e *q c *q c) ∧
        Q.lt (Q.ofNat 4 *q e *q c *q c) (c +q Q.ofNat 4 -q e *q e *q c *q c))) ∧
    -- (4) Sub-case 2a identity `(3 + e_1)(4c + 5) = 36` & Sub-case 2b strict gap `c(4c+5)(e_2 - e_1) = 2(8c-5)(c-1) > 0`
    (∀ (c : Q) (hc : Q.lt Q.one c),
      Q.eqv ((Q.ofNat 3 +q e1_k3 c hc) *q (Q.ofNat 4 *q c +q Q.ofNat 5)) (Q.ofNat 36) ∧
      Q.lt Q.zero ((Q.ofNat 4 *q c *q c -q Q.ofNat 5 *q c +q Q.ofNat 10) -q
                   c *q (Q.ofNat 21 -q Q.ofNat 12 *q c))) := by
  refine ⟨G_seq_identity_G3, ?_, ?_, ?_⟩
  · intro c u G hc hu hle hG3
    have hid := s4plus_k3_h_ge_2_identity c u G hG3
    have hpos := s4plus_k3_h_ge_2_pos c u hc hu hle
    exact ⟨hid, Q.lt_iff_pos_sub.mpr (Q.lt_of_eqv_right (Q.eqv_symm hid) hpos)⟩
  · intro c hc
    exact ⟨s4plus_k3_subcase2c_identity c hc, fun e he hle => s4plus_k3_subcase2c_neg_and_M1 c e hc he hle⟩
  · intro c hc
    constructor
    · have hmul : Q.eqv (e1_k3 c hc *q (Q.ofNat 4 *q c +q Q.ofNat 5))
          (Q.ofNat 21 -q Q.ofNat 12 *q c) := Q.divPos_mul_cancel (four_c_plus_five_pos hc)
      have h1 : Q.eqv ((Q.ofNat 3 +q e1_k3 c hc) *q (Q.ofNat 4 *q c +q Q.ofNat 5))
          (Q.ofNat 3 *q (Q.ofNat 4 *q c +q Q.ofNat 5) +q
           e1_k3 c hc *q (Q.ofNat 4 *q c +q Q.ofNat 5)) := by
        simp only [Q.eqv, Q.add, Q.mul, Q.ofNat, Int.natCast_mul]; grind
      have h2 := Q.eqv_add (Q.eqv_refl (Q.ofNat 3 *q (Q.ofNat 4 *q c +q Q.ofNat 5))) hmul
      have h3 : Q.eqv (Q.ofNat 3 *q (Q.ofNat 4 *q c +q Q.ofNat 5) +q
            (Q.ofNat 21 -q Q.ofNat 12 *q c)) (Q.ofNat 36) := by
        simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.ofNat, Int.natCast_mul]; grind
      exact Q.eqv_trans (Q.eqv_trans h1 h2) h3
    · let t := c -q Q.one
      have ht : Q.lt Q.zero t := Q.lt_iff_pos_sub.mp hc
      have h8c5 : Q.lt Q.zero (Q.ofNat 3 +q Q.ofNat 8 *q t) :=
        Q.add_pos (Q.ofNat_pos (by omega : 0 < 3))
          (Q.mul_pos (Q.ofNat_pos (by omega : 0 < 8)) ht)
      have hprod := Q.mul_pos (Q.mul_pos (Q.ofNat_pos (by omega : 0 < 2)) h8c5) ht
      refine Q.lt_of_eqv_right ?_ hprod
      simp only [t, Q.eqv, Q.add, Q.sub, Q.mul, Q.ofNat, Q.one, Int.natCast_mul]; grind

end S4PlusK3

-- ============================================================================
-- Section 5: Paper 17 Theorem 4.2 -- Exact Onset Polynomial & Miracle Identities
-- ============================================================================

section S4PlusAllK5

local infixl:65 " +q " => Q.add
local infixl:65 " -q " => Q.sub
local infixl:70 " *q " => Q.mul

/-- Exact sharp onset polynomial `Phi(k, j) = k^2*j - k*j^2 + 2*k*j - j^2 - 2*k^2`. -/
def Phi (k j : Int) : Int :=
  k * k * j - k * j * j + 2 * k * j - j * j - 2 * k * k

theorem Phi_4_2 : Phi 4 2 = -4 := rfl
theorem Phi_4_3 : Phi 4 3 = -5 := rfl

/-- At `k = 4`, `5 * Phi 4 j = -(5*j - 12)^2 - 16 ≤ -16`, so `Phi 4 j < 0` for EVERY `j : Int`. -/
theorem Phi_4_neg_all (j : Int) : Phi 4 j < 0 := by
  have hid : 5 * Phi 4 j = -((5 * j - 12) * (5 * j - 12)) - 16 := by unfold Phi; grind
  have hsq : 0 ≤ (5 * j - 12) * (5 * j - 12) := by
    by_cases h : 0 ≤ 5 * j - 12
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  omega

/-- Exact sharp onset factorization at `j = 3`: `Phi k 3 = (k - 5)*(k + 2) + 1 ≥ 1` for EVERY `k ≥ 5`. -/
theorem Phi_k_3_eq_and_pos (k : Int) (hk : 5 ≤ k) :
    Phi k 3 = (k - 5) * (k + 2) + 1 ∧ 1 ≤ Phi k 3 := by
  have hid : Phi k 3 = (k - 5) * (k + 2) + 1 := by unfold Phi; grind
  have hnn : 0 ≤ (k - 5) * (k + 2) := Int.mul_nonneg (by omega) (by omega)
  exact ⟨hid, by omega⟩

/-- General miracle identity: at `c = 1 + eps` and `e = (k + (k - 1)*eps) / (k * c^2)`,
    cleared form `k * c^2 * (1 - (k + 1)/c + k*e) = k * eps^2`, i.e., `T_0 - T_1 = eps^2 / c^2`. -/
theorem miracle_T0_sub_T1_general (k eps : Q) :
    let c := Q.one +q eps
    Q.eqv (k *q c *q c -q k *q (k +q Q.one) *q c +q k *q (k +q (k -q Q.one) *q eps))
          (k *q eps *q eps) := by
  intro c
  simp only [c, Q.eqv, Q.add, Q.sub, Q.mul, Q.one, Int.natCast_mul]
  grind

/-- Exact integer polynomial definitions for the universal `c = 101/100, j = 3, θ = 0` family (`k ≥ 5`). -/
def k5_Ne (k : Int) : Int := 10100 * k - 100
def k5_NT0 (k : Int) : Int := 101 * k * k + 10200 * k - 100
def k5_NT1 (k : Int) : Int :=
  10201 * k * (k - 1) + 10100 * k * (k + 1) - (2 * k - 1) * k5_Ne k
def k5_Dnu (k : Int) : Int := k5_NT0 k + (2 * k - 4) * k5_Ne k
def k5_Nnu (k : Int) : Int := 201 * k - 304
def k5_RHS (k : Int) : Int := k5_NT0 k + (k + 2) * k5_Ne k
def k5_Dmu1 (k : Int) : Int := k5_NT0 k + (2 * k - 2) * k5_Ne k
def k5_LHS_rho (k : Int) : Int :=
  302 * 101 * k * k5_Dnu k + 10201 * 101 * k * k * k * k5_Nnu k

/-- Exact cleared `c = 101/100` miracle identity: `10201*k*T_0 - 10201*k*T_1 = k` (i.e. `T_0 - T_1 = 1/10201`). -/
theorem k5_miracle_cleared (k : Int) : k5_NT0 k - k5_NT1 k = k := by
  unfold k5_NT0 k5_NT1 k5_Ne; grind

theorem int_pos_poly4 {a0 a1 a2 a3 a4 d : Int}
    (h0 : 0 < a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4) (hd : 0 ≤ d) :
    0 < a0 + a1 * d + a2 * d * d + a3 * d * d * d + a4 * d * d * d * d := by
  have hd2 : 0 ≤ d * d := Int.mul_nonneg hd hd
  have hd3 : 0 ≤ d * d * d := Int.mul_nonneg hd2 hd
  have hd4 : 0 ≤ d * d * d * d := Int.mul_nonneg hd3 hd
  have t1 : 0 ≤ a1 * d := Int.mul_nonneg h1 hd
  have t2 : 0 ≤ a2 * d * d := by
    have : a2 * d * d = a2 * (d * d) := by grind
    rw [this]; exact Int.mul_nonneg h2 hd2
  have t3 : 0 ≤ a3 * d * d * d := by
    have : a3 * d * d * d = a3 * (d * d * d) := by grind
    rw [this]; exact Int.mul_nonneg h3 hd3
  have t4 : 0 ≤ a4 * d * d * d * d := by
    have : a4 * d * d * d * d = a4 * (d * d * d * d) := by grind
    rw [this]; exact Int.mul_nonneg h4 hd4
  omega

/-- ALL 9 strictly positive polynomial certificates in `d = k - 5 ≥ 0` from Paper 17 Theorem 4.2. -/
theorem k5_nine_positive_certificates (k : Int) (hk : 5 ≤ k) :
    let d := k - 5
    -- (1) `τ = C - c > 0`
    (100 * k5_NT0 k - 101 * 10201 * k = 190995 + 90699 * d + 10100 * d * d ∧
      0 < 100 * k5_NT0 k - 101 * 10201 * k) ∧
    -- (2) `D_ν > 0`
    (k5_Dnu k = 355825 + 172610 * d + 20301 * d * d ∧ 0 < k5_Dnu k) ∧
    -- (3) Strict contraction `ρ_min < 1`
    (k5_LHS_rho k - k5_RHS k * k5_Dnu k =
        1985250 + 34809950 * d + 11884670 * d * d + 999698 * d * d * d ∧
      0 < k5_LHS_rho k - k5_RHS k * k5_Dnu k) ∧
    -- (4) `1/c < ν_norm`
    (10201 * k * k5_Nnu k - 100 * k5_Dnu k = 172005 + 141906 * d + 20301 * d * d ∧
      0 < 10201 * k * k5_Nnu k - 100 * k5_Dnu k) ∧
    -- (5) `ν_norm < 1`
    (k5_Dnu k - 101 * k * k5_Nnu k = 1820 + 304 * d ∧
      0 < k5_Dnu k - 101 * k * k5_Nnu k) ∧
    -- (6) Stopping window `e*c < μ_1`
    (10201 * k * k * (201 * k - 102) - (101 * k - 1) * k5_Dmu1 k =
        148575 + 79690 * d + 9999 * d * d ∧
      0 < 10201 * k * k * (201 * k - 102) - (101 * k - 1) * k5_Dmu1 k) ∧
    -- (7) Safe step size `e*c < ρ_min`
    (101 * k * k5_RHS k * k5_Dnu k - (101 * k - 1) * k5_LHS_rho k =
        143544444625 + 99452977950 * d + 25208895020 * d * d +
        2742620458 * d * d * d + 106121003 * d * d * d * d ∧
      0 < 101 * k * k5_RHS k * k5_Dnu k - (101 * k - 1) * k5_LHS_rho k) ∧
    -- (8) Split legality `2(1 - e) < C - 1`
    (k5_NT0 k + 2 * k5_Ne k - 3 * 10201 * k = 1210 + 807 * d + 101 * d * d ∧
      0 < k5_NT0 k + 2 * k5_Ne k - 3 * 10201 * k) ∧
    -- (9) Inner split legality `2(1 - e) + (1/c - e) < C`
    (k5_NT0 k + 3 * k5_Ne k - 302 * 101 * k = 52115 + 11008 * d + 101 * d * d ∧
      0 < k5_NT0 k + 3 * k5_Ne k - 302 * 101 * k) := by
  intro d
  have hd : 0 ≤ d := by omega
  have h1 : 100 * k5_NT0 k - 101 * 10201 * k = 190995 + 90699 * d + 10100 * d * d := by
    unfold k5_NT0; grind
  have h2 : k5_Dnu k = 355825 + 172610 * d + 20301 * d * d := by
    unfold k5_Dnu k5_NT0 k5_Ne; grind
  have h3 : k5_LHS_rho k - k5_RHS k * k5_Dnu k =
      1985250 + 34809950 * d + 11884670 * d * d + 999698 * d * d * d := by
    unfold k5_LHS_rho k5_RHS k5_Dnu k5_Nnu k5_NT0 k5_Ne; grind
  have h4 : 10201 * k * k5_Nnu k - 100 * k5_Dnu k = 172005 + 141906 * d + 20301 * d * d := by
    unfold k5_Nnu k5_Dnu k5_NT0 k5_Ne; grind
  have h5 : k5_Dnu k - 101 * k * k5_Nnu k = 1820 + 304 * d := by
    unfold k5_Nnu k5_Dnu k5_NT0 k5_Ne; grind
  have h6 : 10201 * k * k * (201 * k - 102) - (101 * k - 1) * k5_Dmu1 k =
      148575 + 79690 * d + 9999 * d * d := by
    unfold k5_Dmu1 k5_NT0 k5_Ne; grind
  have h7 : 101 * k * k5_RHS k * k5_Dnu k - (101 * k - 1) * k5_LHS_rho k =
      143544444625 + 99452977950 * d + 25208895020 * d * d +
      2742620458 * d * d * d + 106121003 * d * d * d * d := by
    unfold k5_LHS_rho k5_RHS k5_Dnu k5_Nnu k5_NT0 k5_Ne; grind
  have h8 : k5_NT0 k + 2 * k5_Ne k - 3 * 10201 * k = 1210 + 807 * d + 101 * d * d := by
    unfold k5_NT0 k5_Ne; grind
  have h9 : k5_NT0 k + 3 * k5_Ne k - 302 * 101 * k = 52115 + 11008 * d + 101 * d * d := by
    unfold k5_NT0 k5_Ne; grind
  refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩, ⟨h3, ?_⟩, ⟨h4, ?_⟩, ⟨h5, ?_⟩, ⟨h6, ?_⟩, ⟨h7, ?_⟩, ⟨h8, ?_⟩, ⟨h9, ?_⟩⟩
  · rw [h1]; have := int_pos_poly4 (a0:=190995) (a1:=90699) (a2:=10100) (a3:=0) (a4:=0) (d:=d)
      (by omega) (by omega) (by omega) (by omega) (by omega) hd; omega
  · rw [h2]; have := int_pos_poly4 (a0:=355825) (a1:=172610) (a2:=20301) (a3:=0) (a4:=0) (d:=d)
      (by omega) (by omega) (by omega) (by omega) (by omega) hd; omega
  · rw [h3]; have := int_pos_poly4 (a0:=1985250) (a1:=34809950) (a2:=11884670) (a3:=999698) (a4:=0) (d:=d)
      (by omega) (by omega) (by omega) (by omega) (by omega) hd; omega
  · rw [h4]; have := int_pos_poly4 (a0:=172005) (a1:=141906) (a2:=20301) (a3:=0) (a4:=0) (d:=d)
      (by omega) (by omega) (by omega) (by omega) (by omega) hd; omega
  · rw [h5]; omega
  · rw [h6]; have := int_pos_poly4 (a0:=148575) (a1:=79690) (a2:=9999) (a3:=0) (a4:=0) (d:=d)
      (by omega) (by omega) (by omega) (by omega) (by omega) hd; omega
  · rw [h7]; exact int_pos_poly4 (by omega) (by omega) (by omega) (by omega) (by omega) hd
  · rw [h8]; have := int_pos_poly4 (a0:=1210) (a1:=807) (a2:=101) (a3:=0) (a4:=0) (d:=d)
      (by omega) (by omega) (by omega) (by omega) (by omega) hd; omega
  · rw [h9]; have := int_pos_poly4 (a0:=52115) (a1:=11008) (a2:=101) (a3:=0) (a4:=0) (d:=d)
      (by omega) (by omega) (by omega) (by omega) (by omega) hd; omega

/-- Exact rational `c = 101 / 100` for the universal `k ≥ 5` family (Paper 17 Thm 4.2). -/
def c_k5 : Q := Q.mkPos 101 100 (by omega)

/-- Exact rational `e = 100*(101*k - 1) / (10201*k)` for `k ≥ 5`. -/
def e_k5 (k : Nat) (hk : 5 ≤ k) : Q :=
  Q.mkPos (k5_Ne (k : Int)) (10201 * k) (by omega)

/-- Exact rational `T_0 = k - (k - 1)*e = (101*k^2 + 10200*k - 100) / (10201*k)`. -/
def T0_k5 (k : Nat) (hk : 5 ≤ k) : Q :=
  Q.mkPos (k5_NT0 (k : Int)) (10201 * k) (by omega)

/-- Exact rational `T_1 = (k - 1) + (k + 1)/c - (2*k - 1)*e`. -/
def T1_k5 (k : Nat) (hk : 5 ≤ k) : Q :=
  Q.mkPos (k5_NT1 (k : Int)) (10201 * k) (by omega)

theorem k5_Dnu_pos (k : Nat) (hk : 5 ≤ k) : 0 < k5_Dnu (k : Int) :=
  (k5_nine_positive_certificates (k : Int) (by omega)).2.1.2

theorem k5_LHS_rho_pos (k : Nat) (hk : 5 ≤ k) : 0 < k5_LHS_rho (k : Int) := by
  have hD := k5_Dnu_pos k hk
  have hN : 0 < k5_Nnu (k : Int) := by unfold k5_Nnu; omega
  unfold k5_LHS_rho
  have h1 : 0 < 302 * 101 * (k : Int) * k5_Dnu (k : Int) :=
    Int.mul_pos (by omega) hD
  have hk2 : 0 < (k : Int) * (k : Int) := Int.mul_pos (by omega) (by omega)
  have hk3 : 0 < (k : Int) * (k : Int) * (k : Int) := Int.mul_pos hk2 (by omega)
  have h2 : 0 < 10201 * 101 * (k : Int) * (k : Int) * (k : Int) * k5_Nnu (k : Int) := by
    have : 10201 * 101 * (k : Int) * (k : Int) * (k : Int) * k5_Nnu (k : Int) =
        (10201 * 101) * ((k : Int) * (k : Int) * (k : Int)) * k5_Nnu (k : Int) := by grind
    rw [this]; exact Int.mul_pos (Int.mul_pos (by omega) hk3) hN
  omega

theorem k5_Dmu1_pos (k : Nat) (hk : 5 ≤ k) : 0 < k5_Dmu1 (k : Int) := by
  have hD := k5_Dnu_pos k hk
  have hNe : 0 < k5_Ne (k : Int) := by unfold k5_Ne; omega
  have hdiff : k5_Dmu1 (k : Int) = k5_Dnu (k : Int) + 2 * k5_Ne (k : Int) := by
    unfold k5_Dmu1 k5_Dnu; grind
  omega

/-- Exact rational `ν_norm = 101*k*N_ν(k) / D_ν(k)` for `k ≥ 5`. -/
def nu_k5 (k : Nat) (hk : 5 ≤ k) : Q :=
  Q.mkPos (101 * (k : Int) * k5_Nnu (k : Int)) (k5_Dnu (k : Int)).toNat
    (by have := k5_Dnu_pos k hk; omega)

/-- Exact rational contraction factor `ρ_min = (RHS_num(k) * D_ν(k)) / LHS_rho(k)` for `k ≥ 5`. -/
def rho_k5 (k : Nat) (hk : 5 ≤ k) : Q :=
  Q.mkPos (k5_RHS (k : Int) * k5_Dnu (k : Int)) (k5_LHS_rho (k : Int)).toNat
    (by have := k5_LHS_rho_pos k hk; omega)

/-- Exact rational depth-1 floor measure `μ_1 = 101*k*(201*k - 102) / D_μ1(k)` for `k ≥ 5`. -/
def mu1_k5 (k : Nat) (hk : 5 ≤ k) : Q :=
  Q.mkPos (101 * (k : Int) * (201 * (k : Int) - 102)) (k5_Dmu1 (k : Int)).toNat
    (by have := k5_Dmu1_pos k hk; omega)

/-- Flagship Theorem 5 (Paper 17 Lemma 4.1 & Theorem 4.2):
    Exact sharp onset polynomial `Phi(k, j)` (`k = 4` strictly negative for ALL `j`,
    `k ≥ 5` strictly positive at `j = 3`), universal miracle identities
    `c^2*(T_0 - T_1) = eps^2` and `T_0 - T_1 = 1/10201`, ALL 9 positive polynomial
    certificates in `d = k - 5 ≥ 0`, AND exact rational `Q` inequalities
    `0 < τ`, `e*c < 1 < e*c^2`, `1/c < ν_norm < 1`, `e*c < ρ_min < 1`, `e*c < μ_1`
    for EVERY integer `k ≥ 5`. -/
theorem s4plus_all_k5_onset_and_miracle_identities :
    -- (1) Sharp onset polynomial `Phi`: `Phi 4 2 = -4`, `Phi 4 3 = -5`, `∀ j, Phi 4 j < 0`,
    --     and `∀ k ≥ 5, Phi k 3 = (k - 5)*(k + 2) + 1 ≥ 1`
    (Phi 4 2 = -4 ∧ Phi 4 3 = -5 ∧ (∀ j : Int, Phi 4 j < 0) ∧
     ∀ k : Int, 5 ≤ k → Phi k 3 = (k - 5) * (k + 2) + 1 ∧ 1 ≤ Phi k 3) ∧
    -- (2) General miracle identity `k*c^2*(T_0 - T_1) = k*eps^2` AND `c = 101/100` identity `T_0 - T_1 = 1/10201`
    ((∀ k eps : Q,
        let c := Q.one +q eps
        Q.eqv (k *q c *q c -q k *q (k +q Q.one) *q c +q k *q (k +q (k -q Q.one) *q eps))
              (k *q eps *q eps)) ∧
     (∀ (k : Nat) (hk : 5 ≤ k),
        Q.eqv (T0_k5 k hk -q T1_k5 k hk) (Q.mkPos 1 10201 (by omega)))) ∧
    -- (3) Exact rational `Q` certificates for EVERY `k ≥ 5`: `0 < τ`, `e*c < 1 < e*c^2`,
    --     `1/c < ν_norm < 1`, `e*c < ρ_min < 1`, `e*c < μ_1`, plus split legality
    (∀ (k : Nat) (hk : 5 ≤ k),
      Q.lt c_k5 (T0_k5 k hk) ∧
      Q.lt (e_k5 k hk *q c_k5) Q.one ∧
      Q.lt Q.one (e_k5 k hk *q c_k5 *q c_k5) ∧
      Q.lt (Q.mkPos 100 101 (by omega)) (nu_k5 k hk) ∧
      Q.lt (nu_k5 k hk) Q.one ∧
      Q.lt (e_k5 k hk *q c_k5) (rho_k5 k hk) ∧
      Q.lt (rho_k5 k hk) Q.one ∧
      Q.lt (e_k5 k hk *q c_k5) (mu1_k5 k hk) ∧
      0 < k5_NT0 (k : Int) + 2 * k5_Ne (k : Int) - 3 * 10201 * (k : Int) ∧
      0 < k5_NT0 (k : Int) + 3 * k5_Ne (k : Int) - 302 * 101 * (k : Int)) := by
  refine ⟨⟨Phi_4_2, Phi_4_3, Phi_4_neg_all, Phi_k_3_eq_and_pos⟩,
          ⟨miracle_T0_sub_T1_general, ?_⟩, ?_⟩
  · intro k hk
    have hmir := k5_miracle_cleared (k : Int)
    simp only [T0_k5, T1_k5, Q.mkPos, Q.eqv, Q.sub, Int.natCast_mul]
    grind
  · intro k hk
    have hc := k5_nine_positive_certificates (k : Int) (by omega)
    have hD_pos := k5_Dnu_pos k hk
    have hL_pos := k5_LHS_rho_pos k hk
    have hM_pos := k5_Dmu1_pos k hk
    have hD_cast : (((k5_Dnu (k : Int)).toNat : Nat) : Int) = k5_Dnu (k : Int) := by omega
    have hL_cast : (((k5_LHS_rho (k : Int)).toNat : Nat) : Int) = k5_LHS_rho (k : Int) := by omega
    have hM_cast : (((k5_Dmu1 (k : Int)).toNat : Nat) : Int) = k5_Dmu1 (k : Int) := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc.2.2.2.2.2.2.2.1.2, hc.2.2.2.2.2.2.2.2.2⟩
    · simp only [c_k5, T0_k5, Q.mkPos, Q.lt, Int.natCast_mul]
      have := hc.1.2; omega
    · simp only [e_k5, c_k5, Q.mkPos, Q.lt, Q.mul, Q.one, Int.natCast_mul, k5_Ne]
      omega
    · simp only [e_k5, c_k5, Q.mkPos, Q.lt, Q.mul, Q.one, Int.natCast_mul, k5_Ne]
      omega
    · simp only [nu_k5, Q.mkPos, Q.lt]; rw [hD_cast]
      have := hc.2.2.2.1.2; grind
    · simp only [nu_k5, Q.mkPos, Q.lt, Q.one]; rw [hD_cast]
      have := hc.2.2.2.2.1.2; omega
    · simp only [e_k5, c_k5, rho_k5, Q.mkPos, Q.lt, Q.mul, Int.natCast_mul]; rw [hL_cast]
      have h7 := hc.2.2.2.2.2.2.1.2
      have hNe : k5_Ne (k : Int) = 100 * (101 * (k : Int) - 1) := by unfold k5_Ne; omega
      rw [hNe]
      have hpos : 0 < (101 * (k : Int) * k5_RHS (k : Int) * k5_Dnu (k : Int) -
          (101 * (k : Int) - 1) * k5_LHS_rho (k : Int)) * 10100 :=
        Int.mul_pos h7 (by omega : (0 : Int) < 10100)
      have hfac : (101 * (k : Int) * k5_RHS (k : Int) * k5_Dnu (k : Int) -
          (101 * (k : Int) - 1) * k5_LHS_rho (k : Int)) * 10100 =
          k5_RHS (k : Int) * k5_Dnu (k : Int) * ((10201 : Int) * (k : Int) * (100 : Int)) -
          100 * (101 * (k : Int) - 1) * 101 * k5_LHS_rho (k : Int) := by grind
      have hcast1 : ((10201 : Nat) : Int) = 10201 := rfl
      have hcast2 : ((100 : Nat) : Int) = 100 := rfl
      rw [hcast1, hcast2]
      omega
    · simp only [rho_k5, Q.mkPos, Q.lt, Q.one]; rw [hL_cast]
      have := hc.2.2.1.2; omega
    · simp only [e_k5, c_k5, mu1_k5, Q.mkPos, Q.lt, Q.mul, Int.natCast_mul]; rw [hM_cast]
      have h6 := hc.2.2.2.2.2.1.2
      have hNe : k5_Ne (k : Int) = 100 * (101 * (k : Int) - 1) := by unfold k5_Ne; omega
      rw [hNe]
      have hpos : 0 < (10201 * (k : Int) * (k : Int) * (201 * (k : Int) - 102) -
          (101 * (k : Int) - 1) * k5_Dmu1 (k : Int)) * 10100 :=
        Int.mul_pos h6 (by omega : (0 : Int) < 10100)
      have hfac : (10201 * (k : Int) * (k : Int) * (201 * (k : Int) - 102) -
          (101 * (k : Int) - 1) * k5_Dmu1 (k : Int)) * 10100 =
          101 * (k : Int) * (201 * (k : Int) - 102) * ((10201 : Int) * (k : Int) * (100 : Int)) -
          100 * (101 * (k : Int) - 1) * 101 * k5_Dmu1 (k : Int) := by grind
      have hcast1 : ((10201 : Nat) : Int) = 10201 := rfl
      have hcast2 : ((100 : Nat) : Int) = 100 := rfl
      rw [hcast1, hcast2]
      omega

end S4PlusAllK5

-- ============================================================================
-- Section 6: `τ = θ = 0` Dichotomy & `B_1+` Universal Cubic Positivity (Paper 17 Thms 2.3 & 3.4)
-- ============================================================================

section Tau0Theta0AndB1PlusCubic

local infixl:65 " +q " => Q.add
local infixl:65 " -q " => Q.sub
local infixl:70 " *q " => Q.mul

/-- Exact algebraic core of Paper 17 Theorem 3.4 (`τ = θ = 0` closure):
    at `τ = 0, θ = 0`, for EVERY `k ≥ 2` and rational `c > 1`, depth-0 `(H3)`
    (`e*c < 1 → k - (k - 1)*e ≤ c`) forces `1 ≤ e*c ∨ (k - 1) ≤ c`. -/
theorem s4plus_tau0_theta0_dichotomy (k : Nat) (hk : 2 ≤ k) (c e : Q)
    (hc : Q.lt Q.one c)
    (hH3 : Q.lt (e *q c) Q.one → Q.le (Q.ofNat k -q Q.ofNat (k - 1) *q e) c) :
    Q.le Q.one (e *q c) ∨ Q.le (Q.ofNat (k - 1)) c := by
  by_cases hec : Q.le Q.one (e *q c)
  · exact Or.inl hec
  · apply Or.inr
    have hec_lt : Q.lt (e *q c) Q.one := by
      simp only [Q.le, Q.lt] at hec ⊢; omega
    have hT0 : Q.le (Q.ofNat k -q Q.ofNat (k - 1) *q e) c := hH3 hec_lt
    by_cases hc_ge : Q.le (Q.ofNat (k - 1)) c
    · exact hc_ge
    · exfalso
      have hc_lt : Q.lt c (Q.ofNat (k - 1)) := by
        simp only [Q.le, Q.lt] at hc_ge ⊢; omega
      have hc_pos : Q.lt Q.zero c := Q.lt_zero_of_lt_one hc
      have ht1 : Q.le Q.zero (c *q (c -q (Q.ofNat k -q Q.ofNat (k - 1) *q e))) :=
        Q.mul_nonneg (by simp only [Q.le, Q.lt, Q.zero] at hc_pos ⊢; omega)
          (Q.le_iff_nonneg_sub.mp hT0)
      have ht2 : Q.lt Q.zero ((c -q Q.one) *q (Q.ofNat (k - 1) -q c)) :=
        Q.mul_pos (Q.lt_iff_pos_sub.mp hc) (Q.lt_iff_pos_sub.mp hc_lt)
      have ht3 : Q.lt Q.zero (Q.ofNat (k - 1) *q (Q.one -q e *q c)) :=
        Q.mul_pos (Q.ofNat_pos (by omega : 0 < k - 1)) (Q.lt_iff_pos_sub.mp hec_lt)
      have hsum_pos : Q.lt Q.zero
          (c *q (c -q (Q.ofNat k -q Q.ofNat (k - 1) *q e)) +q
           (c -q Q.one) *q (Q.ofNat (k - 1) -q c) +q
           Q.ofNat (k - 1) *q (Q.one -q e *q c)) :=
        Q.add_pos (Q.add_pos_of_nonneg_of_pos ht1 ht2) ht3
      have hsum_zero : Q.eqv
          (c *q (c -q (Q.ofNat k -q Q.ofNat (k - 1) *q e)) +q
           (c -q Q.one) *q (Q.ofNat (k - 1) -q c) +q
           Q.ofNat (k - 1) *q (Q.one -q e *q c)) Q.zero := by
        have hk_cast : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
        simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.ofNat, Q.one, Q.zero, Int.natCast_mul]
        rw [hk_cast]
        grind
      have h00 := Q.lt_of_eqv_right hsum_zero hsum_pos
      simp only [Q.lt, Q.zero] at h00; omega

/-- Universal `B.1+` cubic `P(c) = c^3 - δβ c^2 - (1 + δ)β c + δβ^2`. -/
def P_b1 (δ β c : Q) : Q :=
  c *q c *q c -q δ *q β *q c *q c -q (Q.one +q δ) *q β *q c +q δ *q β *q β

/-- Formal derivative `P'(c) = 3c^2 - 2δβ c - (1 + δ)β`. -/
def P_b1_deriv (δ β c : Q) : Q :=
  Q.ofNat 3 *q c *q c -q Q.ofNat 2 *q δ *q β *q c -q (Q.one +q δ) *q β

/-- Geometric sum `β_k(δ) = ∑_{i=0}^{k-1} δ^i`. -/
def beta_seq (δ : Q) : Nat → Q
  | 0 => Q.zero
  | k + 1 => Q.one +q δ *q beta_seq δ k

theorem beta_seq_geom_id (δ : Q) :
    ∀ k : Nat, Q.eqv (Q.one +q δ *q beta_seq δ k) (beta_seq δ k +q Q.pow δ k)
  | 0 => by
    simp only [beta_seq, Q.pow, Q.eqv, Q.add, Q.mul, Q.zero, Q.one, Int.natCast_mul]; grind
  | k + 1 => by
    have ih := beta_seq_geom_id δ k
    have h1 : Q.eqv (Q.one +q δ *q beta_seq δ (k + 1))
        (Q.one +q δ *q (beta_seq δ k +q Q.pow δ k)) :=
      Q.eqv_add (Q.eqv_refl _) (Q.eqv_mul (Q.eqv_refl _) ih)
    have h2 : Q.eqv (Q.one +q δ *q (beta_seq δ k +q Q.pow δ k))
        (beta_seq δ (k + 1) +q Q.pow δ (k + 1)) := by
      simp only [beta_seq, Q.pow, Q.eqv, Q.add, Q.mul, Q.one, Int.natCast_mul]; grind
    exact Q.eqv_trans h1 h2

theorem Q_pow_pos {δ : Q} (hδ : Q.lt Q.zero δ) : ∀ k : Nat, Q.lt Q.zero (Q.pow δ k)
  | 0 => by simp [Q.pow, Q.lt, Q.zero, Q.one]
  | k + 1 => Q.mul_pos hδ (Q_pow_pos hδ k)

theorem beta_seq_nonneg {δ : Q} (hδ : Q.lt Q.zero δ) : ∀ k : Nat, Q.le Q.zero (beta_seq δ k)
  | 0 => by simp [beta_seq, Q.le, Q.zero]
  | k + 1 => by
    have hδ_nn : Q.le Q.zero δ := by simp only [Q.le, Q.lt, Q.zero] at hδ ⊢; omega
    have hpos := Q.add_pos_of_nonneg_of_pos
      (Q.mul_nonneg hδ_nn (beta_seq_nonneg hδ k))
      (by simp [Q.lt, Q.zero, Q.one] : Q.lt Q.zero Q.one)
    have hlt : Q.lt Q.zero (beta_seq δ (k + 1)) := by
      refine Q.lt_of_eqv_right ?_ hpos
      simp only [beta_seq, Q.eqv, Q.add, Q.mul, Q.one, Int.natCast_mul]; grind
    simp only [Q.le, Q.lt, Q.zero] at hlt ⊢; omega

theorem beta_seq_ge_one {δ : Q} (hδ : Q.lt Q.zero δ) {k : Nat} (hk : 1 ≤ k) :
    Q.le Q.one (beta_seq δ k) := by
  cases k with
  | zero => omega
  | succ m =>
    apply Q.le_iff_nonneg_sub.mpr
    have hδ_nn : Q.le Q.zero δ := by simp only [Q.le, Q.lt, Q.zero] at hδ ⊢; omega
    have hnn := Q.mul_nonneg hδ_nn (beta_seq_nonneg hδ m)
    have heqv : Q.eqv (δ *q beta_seq δ m) (beta_seq δ (m + 1) -q Q.one) := by
      simp only [beta_seq, Q.eqv, Q.add, Q.sub, Q.mul, Q.one, Int.natCast_mul]; grind
    simp only [Q.le, Q.zero] at hnn ⊢
    simp only [Q.eqv] at heqv
    have hd1 := Q.den_pos_int (δ *q beta_seq δ m)
    have hd2 := Q.den_pos_int (beta_seq δ (m + 1) -q Q.one)
    have h1 := Int.mul_nonneg (show 0 ≤ (δ *q beta_seq δ m).num by omega) (by omega : 0 ≤ ((beta_seq δ (m + 1) -q Q.one).den : Int))
    by_cases h : 0 ≤ (beta_seq δ (m + 1) -q Q.one).num
    · omega
    · have := Int.mul_neg_of_neg_of_pos (show (beta_seq δ (m + 1) -q Q.one).num < 0 by omega) hd1
      omega

/-- Two exact factorization identities for `P_b1` from Paper 17 Section 2 (Theorem 2.3). -/
theorem P_b1_factorizations (δ β c : Q) :
    Q.eqv (P_b1 δ β c) ((c *q c -q β) *q (c -q δ *q β) -q δ *q β *q c) ∧
    Q.eqv (P_b1 δ β c)
      ((c -q δ *q β) *q (c *q c -q δ *q β *q c -q β) -q
       δ *q β *q c *q (Q.one +q δ *q β -q c)) := by
  constructor <;>
    (unfold P_b1; simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.one, Int.natCast_mul]; grind)

/-- Exact Williams / Fortnow–Van Melkebeek `2 cos(π/7)` minimal polynomial & cyclotomic equivalence. -/
theorem P_b1_cos_pi_over_7 :
    (∀ c : Q, Q.eqv (P_b1 Q.one Q.one c)
        (c *q c *q c -q c *q c -q Q.ofNat 2 *q c +q Q.one)) ∧
    (∀ x z : Q, Q.eqv (x *q z) (z *q z +q Q.one) →
      Q.eqv (P_b1 Q.one Q.one x *q (z *q z *q z))
            (Q.pow z 6 -q Q.pow z 5 +q Q.pow z 4 -q Q.pow z 3 +q
             Q.pow z 2 -q z +q Q.one)) ∧
    (Q.lt (P_b1 Q.one Q.one Q.one) Q.zero ∧
     Q.lt Q.zero (P_b1 Q.one Q.one (Q.ofNat 2)) ∧
     Q.lt (P_b1 Q.one Q.one (Q.mkPos 18019 10000 (by omega))) Q.zero ∧
     Q.lt Q.zero (P_b1 Q.one Q.one (Q.mkPos 18020 10000 (by omega)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c; unfold P_b1
    simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.ofNat, Q.one, Int.natCast_mul]; grind
  · intro x z hxz
    have h1 : Q.eqv (P_b1 Q.one Q.one x *q (z *q z *q z))
        ((x *q z) *q (x *q z) *q (x *q z) -q (x *q z) *q (x *q z) *q z -q
         Q.ofNat 2 *q (x *q z) *q (z *q z) +q z *q z *q z) := by
      unfold P_b1; simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.ofNat, Q.one, Int.natCast_mul]; grind
    have h2 : Q.eqv
        ((x *q z) *q (x *q z) *q (x *q z) -q (x *q z) *q (x *q z) *q z -q
         Q.ofNat 2 *q (x *q z) *q (z *q z) +q z *q z *q z)
        ((z *q z +q Q.one) *q (z *q z +q Q.one) *q (z *q z +q Q.one) -q
         (z *q z +q Q.one) *q (z *q z +q Q.one) *q z -q
         Q.ofNat 2 *q (z *q z +q Q.one) *q (z *q z) +q z *q z *q z) :=
      Q.eqv_add
        (Q.eqv_sub
          (Q.eqv_sub (Q.eqv_mul (Q.eqv_mul hxz hxz) hxz)
            (Q.eqv_mul (Q.eqv_mul hxz hxz) (Q.eqv_refl _)))
          (Q.eqv_mul (Q.eqv_mul (Q.eqv_refl _) hxz) (Q.eqv_refl _)))
        (Q.eqv_refl _)
    have h3 : Q.eqv
        ((z *q z +q Q.one) *q (z *q z +q Q.one) *q (z *q z +q Q.one) -q
         (z *q z +q Q.one) *q (z *q z +q Q.one) *q z -q
         Q.ofNat 2 *q (z *q z +q Q.one) *q (z *q z) +q z *q z *q z)
        (Q.pow z 6 -q Q.pow z 5 +q Q.pow z 4 -q Q.pow z 3 +q
         Q.pow z 2 -q z +q Q.one) := by
      simp only [Q.pow, Q.eqv, Q.add, Q.sub, Q.mul, Q.ofNat, Q.one, Int.natCast_mul]; grind
    exact Q.eqv_trans (Q.eqv_trans h1 h2) h3
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp only [P_b1, Q.lt, Q.add, Q.sub, Q.mul, Q.one, Q.zero, Q.ofNat, Q.mkPos]; decide)

/-- Universal strict monotonicity and root uniqueness of `P_b1` on `[β, ∞)` for EVERY `δ > 0, β ≥ 1`:
    if `β ≤ c₁ < c₂` and `0 ≤ P_b1 δ β c₁`, then `0 < c₁ - δβ`, `0 < P'(c₁)`, and `P(c₁) < P(c₂)`. -/
theorem P_b1_strict_mono_above_root (δ β c₁ c₂ : Q)
    (hδ : Q.lt Q.zero δ) (hβ : Q.le Q.one β)
    (hc1 : Q.le β c₁) (hP1 : Q.le Q.zero (P_b1 δ β c₁)) (hlt : Q.lt c₁ c₂) :
    Q.lt Q.zero (c₁ -q δ *q β) ∧
    Q.lt Q.zero (P_b1_deriv δ β c₁) ∧
    Q.lt (P_b1 δ β c₁) (P_b1 δ β c₂) := by
  have hβ_pos : Q.lt Q.zero β := by
    simp only [Q.le, Q.lt, Q.one, Q.zero] at hβ ⊢; have := Q.den_pos_int β; omega
  have hc1_ge1 : Q.le Q.one c₁ := by
    simp only [Q.le, Q.one] at hβ hc1 ⊢
    have h1 := Q.den_pos_int β; have h2 := Q.den_pos_int c₁
    have hmul : (β.den : Int) * (c₁.den : Int) ≤ β.num * (c₁.den : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hcomm : (c₁.den : Int) * (β.den : Int) = (β.den : Int) * (c₁.den : Int) := Int.mul_comm _ _
    have h3 : (1 * (c₁.den : Int)) * (β.den : Int) ≤ (c₁.num * ((1 : Nat) : Int)) * (β.den : Int) := by
      have hc : ((1 : Nat) : Int) = 1 := rfl
      rw [hc, Int.one_mul, Int.mul_one]; omega
    exact Int.le_of_mul_le_mul_right h3 h1
  have hc1_pos : Q.lt Q.zero c₁ := by
    simp only [Q.le, Q.lt, Q.one, Q.zero] at hc1_ge1 ⊢; have := Q.den_pos_int c₁; omega
  have hc1sq_gt_β : Q.lt β (c₁ *q c₁) := by
    by_cases heq : Q.eqv c₁ Q.one
    · exfalso
      have hβ1 : Q.eqv β Q.one := by
        simp only [Q.eqv, Q.le, Q.one] at heq hβ hc1 ⊢
        have hd1 := Q.den_pos_int c₁; have hd2 := Q.den_pos_int β
        have h1 : β.num * (c₁.den : Int) ≤ (c₁.den : Int) * (β.den : Int) := by
          calc β.num * (c₁.den : Int) ≤ c₁.num * (β.den : Int) := hc1
            _ = (c₁.den : Int) * (β.den : Int) := by rw [show c₁.num = (c₁.den : Int) by omega]
        have h2 : β.num ≤ (β.den : Int) := Int.le_of_mul_le_mul_right (by grind) hd1
        omega
      have hP1_neg : Q.eqv (P_b1 δ β c₁) (Q.neg δ) := by
        have hstep1 : Q.eqv (P_b1 δ β c₁) (P_b1 δ Q.one Q.one) := by
          unfold P_b1
          exact Q.eqv_add
            (Q.eqv_sub
              (Q.eqv_sub (Q.eqv_mul (Q.eqv_mul heq heq) heq)
                (Q.eqv_mul (Q.eqv_mul (Q.eqv_mul (Q.eqv_refl _) hβ1) heq) heq))
              (Q.eqv_mul (Q.eqv_mul (Q.eqv_refl _) hβ1) heq))
            (Q.eqv_mul (Q.eqv_mul (Q.eqv_refl _) hβ1) hβ1)
        have hstep2 : Q.eqv (P_b1 δ Q.one Q.one) (Q.neg δ) := by
          unfold P_b1; simp only [Q.eqv, Q.neg, Q.add, Q.sub, Q.mul, Q.one, Int.natCast_mul]; grind
        exact Q.eqv_trans hstep1 hstep2
      have hneg_lt : Q.lt (P_b1 δ β c₁) Q.zero := by
        have hδ_neg : Q.lt (Q.neg δ) Q.zero := by
          simp only [Q.lt, Q.neg, Q.zero] at hδ ⊢; omega
        exact Q.lt_of_eqv_left (Q.eqv_symm hP1_neg) hδ_neg
      simp only [Q.le, Q.lt, Q.zero] at hP1 hneg_lt; omega
    · have hc1_gt1 : Q.lt Q.one c₁ := by
        simp only [Q.le, Q.eqv, Q.lt, Q.one] at hc1_ge1 heq ⊢; omega
      have hprod : Q.lt Q.zero (c₁ *q (c₁ -q Q.one) +q (c₁ -q β)) :=
        Q.add_pos_of_nonneg_of_pos (Q.le_iff_nonneg_sub.mp hc1)
          (Q.mul_pos hc1_pos (Q.lt_iff_pos_sub.mp hc1_gt1)) |> fun h =>
        Q.lt_of_eqv_right (by simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.one, Int.natCast_mul]; grind) h
      apply Q.lt_iff_pos_sub.mpr
      refine Q.lt_of_eqv_right ?_ hprod
      simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.one, Int.natCast_mul]; grind
  have hc1sq_sub : Q.lt Q.zero (c₁ *q c₁ -q β) := Q.lt_iff_pos_sub.mp hc1sq_gt_β
  have hZ0_pos : Q.lt Q.zero (c₁ -q δ *q β) := by
    have hfac := (P_b1_factorizations δ β c₁).1
    have hprod_pos : Q.lt Q.zero ((c₁ *q c₁ -q β) *q (c₁ -q δ *q β)) := by
      have hδβc : Q.lt Q.zero (δ *q β *q c₁) := Q.mul_pos (Q.mul_pos hδ hβ_pos) hc1_pos
      have hsum := Q.add_pos_of_nonneg_of_pos hP1 hδβc
      refine Q.lt_of_eqv_right ?_ hsum
      have h1 := Q.eqv_add hfac (Q.eqv_refl (δ *q β *q c₁))
      have h2 : Q.eqv (((c₁ *q c₁ -q β) *q (c₁ -q δ *q β) -q δ *q β *q c₁) +q δ *q β *q c₁)
          ((c₁ *q c₁ -q β) *q (c₁ -q δ *q β)) := by
        simp only [Q.eqv, Q.add, Q.sub, Int.natCast_mul]; grind
      exact Q.eqv_trans h1 h2
    exact Q.pos_of_mul_pos_right hc1sq_sub hprod_pos
  have hderiv_pos : Q.lt Q.zero (P_b1_deriv δ β c₁) := by
    have h2c2Z : Q.lt Q.zero (Q.ofNat 2 *q c₁ *q c₁ *q (c₁ -q δ *q β)) :=
      Q.mul_pos (Q.mul_pos (Q.mul_pos (Q.ofNat_pos (by omega : 0 < 2)) hc1_pos) hc1_pos) hZ0_pos
    have hδβs : Q.lt Q.zero (δ *q β *q (c₁ *q c₁ -q β)) :=
      Q.mul_pos (Q.mul_pos hδ hβ_pos) hc1sq_sub
    have hrhs_pos := Q.add_pos_of_nonneg_of_pos hP1 (Q.add_pos h2c2Z hδβs)
    have hderiv_id : Q.eqv (P_b1 δ β c₁ +q (Q.ofNat 2 *q c₁ *q c₁ *q (c₁ -q δ *q β) +q
        δ *q β *q (c₁ *q c₁ -q β))) (c₁ *q P_b1_deriv δ β c₁) := by
      unfold P_b1 P_b1_deriv
      simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.ofNat, Q.one, Int.natCast_mul]; grind
    exact Q.pos_of_mul_pos_right hc1_pos (Q.lt_of_eqv_right hderiv_id hrhs_pos)
  have hstep_pos : Q.lt (P_b1 δ β c₁) (P_b1 δ β c₂) := by
    let h := c₂ -q c₁
    have hh : Q.lt Q.zero h := Q.lt_iff_pos_sub.mp hlt
    have h3c : Q.lt Q.zero (Q.ofNat 2 *q c₁ +q (c₁ -q δ *q β)) :=
      Q.add_pos (Q.mul_pos (Q.ofNat_pos (by omega : 0 < 2)) hc1_pos) hZ0_pos
    have hquad_pos : Q.lt Q.zero
        (h *q (P_b1_deriv δ β c₁ +q h *q (Q.ofNat 2 *q c₁ +q (c₁ -q δ *q β)) +q h *q h)) :=
      Q.mul_pos hh (Q.add_pos (Q.add_pos hderiv_pos (Q.mul_pos hh h3c)) (Q.mul_pos hh hh))
    apply Q.lt_iff_pos_sub.mpr
    refine Q.lt_of_eqv_right ?_ hquad_pos
    simp only [h, P_b1, P_b1_deriv, Q.eqv, Q.add, Q.sub, Q.mul, Q.ofNat, Q.one, Int.natCast_mul]
    grind
  exact ⟨hZ0_pos, hderiv_pos, hstep_pos⟩

/-- Exact endpoint identities & strict sign bracket for `P_b1` on `(β_k, 1 + δ*β_k)` for ALL `k ≥ 1, 0 < δ ≤ 1`. -/
theorem P_b1_endpoints_and_bracket (δ : Q) (k : Nat) (hδ : Q.lt Q.zero δ)
    (hδ1 : Q.le δ Q.one) (hk : 1 ≤ k) :
    let β := beta_seq δ k
    (Q.eqv (P_b1 δ β Q.zero) (δ *q β *q β) ∧ Q.lt Q.zero (P_b1 δ β Q.zero)) ∧
    (Q.eqv (P_b1 δ β β) (Q.neg (Q.pow δ k *q β *q β)) ∧ Q.lt (P_b1 δ β β) Q.zero) ∧
    (Q.eqv (P_b1 δ β (Q.one +q δ *q β)) (Q.pow δ k) ∧ Q.lt Q.zero (P_b1 δ β (Q.one +q δ *q β))) ∧
    Q.lt Q.zero (P_b1 δ β (β +q Q.one)) := by
  intro β
  have hβ_ge1 : Q.le Q.one β := beta_seq_ge_one hδ hk
  have hβ_pos : Q.lt Q.zero β := by
    simp only [Q.le, Q.lt, Q.one, Q.zero] at hβ_ge1 ⊢; have := Q.den_pos_int β; omega
  have hgeom : Q.eqv (Q.one +q δ *q β) (β +q Q.pow δ k) := beta_seq_geom_id δ k
  have hδk_pos : Q.lt Q.zero (Q.pow δ k) := Q_pow_pos hδ k
  have hP0_eq : Q.eqv (P_b1 δ β Q.zero) (δ *q β *q β) := by
    unfold P_b1; simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.zero, Q.one, Int.natCast_mul]; grind
  have hP0_pos : Q.lt Q.zero (P_b1 δ β Q.zero) :=
    Q.lt_of_eqv_right (Q.eqv_symm hP0_eq) (Q.mul_pos (Q.mul_pos hδ hβ_pos) hβ_pos)
  have hPβ_eq : Q.eqv (P_b1 δ β β) (Q.neg (Q.pow δ k *q β *q β)) := by
    have h1 : Q.eqv (P_b1 δ β β) ((β -q (Q.one +q δ *q β)) *q (β *q β)) := by
      unfold P_b1; simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.one, Int.natCast_mul]; grind
    have h2 : Q.eqv ((β -q (Q.one +q δ *q β)) *q (β *q β))
        ((β -q (β +q Q.pow δ k)) *q (β *q β)) :=
      Q.eqv_mul (Q.eqv_sub (Q.eqv_refl _) hgeom) (Q.eqv_refl _)
    have h3 : Q.eqv ((β -q (β +q Q.pow δ k)) *q (β *q β)) (Q.neg (Q.pow δ k *q β *q β)) := by
      simp only [Q.eqv, Q.neg, Q.add, Q.sub, Q.mul, Int.natCast_mul]; grind
    exact Q.eqv_trans (Q.eqv_trans h1 h2) h3
  have hPβ_neg : Q.lt (P_b1 δ β β) Q.zero := by
    have hpos : Q.lt Q.zero (Q.pow δ k *q β *q β) := Q.mul_pos (Q.mul_pos hδk_pos hβ_pos) hβ_pos
    have hneg : Q.lt (Q.neg (Q.pow δ k *q β *q β)) Q.zero := by
      simp only [Q.lt, Q.neg, Q.zero] at hpos ⊢; omega
    exact Q.lt_of_eqv_left (Q.eqv_symm hPβ_eq) hneg
  have hPhi_eq : Q.eqv (P_b1 δ β (Q.one +q δ *q β)) (Q.pow δ k) := by
    have h1 : Q.eqv (P_b1 δ β (Q.one +q δ *q β)) ((Q.one +q δ *q β) -q β) := by
      unfold P_b1; simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.one, Int.natCast_mul]; grind
    have h2 : Q.eqv ((Q.one +q δ *q β) -q β) ((β +q Q.pow δ k) -q β) :=
      Q.eqv_sub hgeom (Q.eqv_refl _)
    have h3 : Q.eqv ((β +q Q.pow δ k) -q β) (Q.pow δ k) := by
      simp only [Q.eqv, Q.add, Q.sub, Int.natCast_mul]; grind
    exact Q.eqv_trans (Q.eqv_trans h1 h2) h3
  have hPhi_pos : Q.lt Q.zero (P_b1 δ β (Q.one +q δ *q β)) :=
    Q.lt_of_eqv_right (Q.eqv_symm hPhi_eq) hδk_pos
  have hPβ1_pos : Q.lt Q.zero (P_b1 δ β (β +q Q.one)) := by
    by_cases hδeq : Q.eqv δ Q.one
    · have heq_arg : Q.eqv (Q.one +q δ *q β) (β +q Q.one) := by
        have h1 := Q.eqv_add (Q.eqv_refl Q.one) (Q.eqv_mul hδeq (Q.eqv_refl β))
        have h2 : Q.eqv (Q.one +q Q.one *q β) (β +q Q.one) := by
          simp only [Q.eqv, Q.add, Q.mul, Q.one, Int.natCast_mul]; grind
        exact Q.eqv_trans h1 h2
      have hP_eq : Q.eqv (P_b1 δ β (Q.one +q δ *q β)) (P_b1 δ β (β +q Q.one)) := by
        unfold P_b1
        exact Q.eqv_add
          (Q.eqv_sub
            (Q.eqv_sub (Q.eqv_mul (Q.eqv_mul heq_arg heq_arg) heq_arg)
              (Q.eqv_mul (Q.eqv_mul (Q.eqv_refl _) heq_arg) heq_arg))
            (Q.eqv_mul (Q.eqv_refl _) heq_arg))
          (Q.eqv_refl _)
      exact Q.lt_of_eqv_right hP_eq hPhi_pos
    · have hδ_lt1 : Q.lt δ Q.one := by simp only [Q.le, Q.eqv, Q.lt, Q.one] at hδ1 hδeq ⊢; omega
      have harg_lt : Q.lt (Q.one +q δ *q β) (β +q Q.one) := by
        apply Q.lt_iff_pos_sub.mpr
        have hprod := Q.mul_pos (Q.lt_iff_pos_sub.mp hδ_lt1) hβ_pos
        refine Q.lt_of_eqv_right ?_ hprod
        simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.one, Int.natCast_mul]; grind
      have hβ_le_hi : Q.le β (Q.one +q δ *q β) := by
        apply Q.le_iff_nonneg_sub.mpr
        have hpos : Q.lt Q.zero ((Q.one +q δ *q β) -q β) :=
          Q.lt_of_eqv_right (Q.eqv_symm (Q.eqv_trans (Q.eqv_sub hgeom (Q.eqv_refl _))
            (by simp only [Q.eqv, Q.add, Q.sub, Int.natCast_mul]; grind))) hδk_pos
        simp only [Q.le, Q.lt, Q.zero] at hpos ⊢; omega
      have hmono := (P_b1_strict_mono_above_root δ β (Q.one +q δ *q β) (β +q Q.one) hδ hβ_ge1
        hβ_le_hi (by simp only [Q.le, Q.lt, Q.zero] at hPhi_pos ⊢; omega) harg_lt).2.2
      have hsum := Q.add_pos hPhi_pos (Q.lt_iff_pos_sub.mp hmono)
      refine Q.lt_of_eqv_right ?_ hsum
      simp only [Q.eqv, Q.add, Q.sub, Int.natCast_mul]; grind
  exact ⟨⟨hP0_eq, hP0_pos⟩, ⟨hPβ_eq, hPβ_neg⟩, ⟨hPhi_eq, hPhi_pos⟩, hPβ1_pos⟩

/-- Flagship Theorem 6 (Paper 17 Theorem 3.4 & Theorem 2.3, `B.1+` Universal Cubic Law):
    (1) At `τ = θ = 0`, for EVERY `k ≥ 2` and rational `c > 1`, depth-0 `(H3)` forces
        `1 ≤ e*c ∨ (k - 1) ≤ c`;
    (2) Exact `2 cos(π/7)` Williams / Fortnow–Van Melkebeek minimal polynomial & cyclotomic
        identity at `k = 1, δ = 1, β = 1` with tight rational bracket `(18019/10000, 18020/10000)`;
    (3) Exact endpoint signs `P(0) = δβ_k^2 > 0`, `P(β_k) = -δ^k β_k^2 < 0`,
        `P(1 + δβ_k) = δ^k > 0`, `P(β_k + 1) > 0` for EVERY `k ≥ 1, 0 < δ ≤ 1`;
    (4) Universal strict monotonicity & root uniqueness on `[β, ∞)` for EVERY `δ > 0, β ≥ 1`,
        plus Section 2 standing assumptions `0 < c - δβ < 1 ∧ β < c*(c - δβ)`. -/
theorem s4plus_tau0_theta0_and_b1plus_cubic_law :
    -- (1) Exact `τ = θ = 0` dichotomy for ALL `k ≥ 2` (Paper 17 Theorem 3.4)
    (∀ (k : Nat), 2 ≤ k → ∀ (c e : Q), Q.lt Q.one c →
      (Q.lt (e *q c) Q.one → Q.le (Q.ofNat k -q Q.ofNat (k - 1) *q e) c) →
      Q.le Q.one (e *q c) ∨ Q.le (Q.ofNat (k - 1)) c) ∧
    -- (2) Exact `2 cos(π/7)` minimal polynomial, cyclotomic identity, & rational bracket
    ((∀ c : Q, Q.eqv (P_b1 Q.one Q.one c)
        (c *q c *q c -q c *q c -q Q.ofNat 2 *q c +q Q.one)) ∧
     (∀ x z : Q, Q.eqv (x *q z) (z *q z +q Q.one) →
      Q.eqv (P_b1 Q.one Q.one x *q (z *q z *q z))
            (Q.pow z 6 -q Q.pow z 5 +q Q.pow z 4 -q Q.pow z 3 +q
             Q.pow z 2 -q z +q Q.one)) ∧
     (Q.lt (P_b1 Q.one Q.one Q.one) Q.zero ∧
      Q.lt Q.zero (P_b1 Q.one Q.one (Q.ofNat 2)) ∧
      Q.lt (P_b1 Q.one Q.one (Q.mkPos 18019 10000 (by omega))) Q.zero ∧
      Q.lt Q.zero (P_b1 Q.one Q.one (Q.mkPos 18020 10000 (by omega))))) ∧
    -- (3) Exact endpoint signs & root bracket `(β_k, 1 + δβ_k)` for ALL `k ≥ 1, 0 < δ ≤ 1`
    (∀ (δ : Q) (k : Nat), Q.lt Q.zero δ → Q.le δ Q.one → 1 ≤ k →
      let β := beta_seq δ k
      (Q.eqv (P_b1 δ β Q.zero) (δ *q β *q β) ∧ Q.lt Q.zero (P_b1 δ β Q.zero)) ∧
      (Q.eqv (P_b1 δ β β) (Q.neg (Q.pow δ k *q β *q β)) ∧ Q.lt (P_b1 δ β β) Q.zero) ∧
      (Q.eqv (P_b1 δ β (Q.one +q δ *q β)) (Q.pow δ k) ∧ Q.lt Q.zero (P_b1 δ β (Q.one +q δ *q β))) ∧
      Q.lt Q.zero (P_b1 δ β (β +q Q.one))) ∧
    -- (4) Universal strict monotonicity, root uniqueness, & Section 2 standing assumptions for ALL `δ > 0, β ≥ 1`
    (∀ (δ β c₁ c₂ : Q), Q.lt Q.zero δ → Q.le Q.one β → Q.le β c₁ →
      Q.le Q.zero (P_b1 δ β c₁) → Q.lt c₁ c₂ →
      Q.lt Q.zero (c₁ -q δ *q β) ∧ Q.lt Q.zero (P_b1_deriv δ β c₁) ∧
      Q.lt (P_b1 δ β c₁) (P_b1 δ β c₂)) ∧
    (∀ (δ β c : Q), Q.lt Q.zero δ → Q.le Q.one β → Q.le β c →
      Q.lt c (Q.one +q δ *q β) → Q.le Q.zero (P_b1 δ β c) →
      Q.lt Q.zero (c -q δ *q β) ∧ Q.lt (c -q δ *q β) Q.one ∧ Q.lt β (c *q (c -q δ *q β))) := by
  refine ⟨fun k hk c e hc hH3 => s4plus_tau0_theta0_dichotomy k hk c e hc hH3,
          P_b1_cos_pi_over_7,
          fun δ k hδ hδ1 hk => P_b1_endpoints_and_bracket δ k hδ hδ1 hk,
          P_b1_strict_mono_above_root, ?_⟩
  intro δ β c hδ hβ hc hlt_hi hP
  have hZ0 : Q.lt Q.zero (c -q δ *q β) :=
    (P_b1_strict_mono_above_root δ β c (Q.one +q δ *q β) hδ hβ hc hP hlt_hi).1
  have hZ0_lt1 : Q.lt (c -q δ *q β) Q.one := by
    apply Q.lt_iff_pos_sub.mpr
    refine Q.lt_of_eqv_right ?_ (Q.lt_iff_pos_sub.mp hlt_hi)
    simp only [Q.eqv, Q.add, Q.sub, Q.one, Int.natCast_mul]; grind
  have hβ_pos : Q.lt Q.zero β := by
    simp only [Q.le, Q.lt, Q.one, Q.zero] at hβ ⊢; have := Q.den_pos_int β; omega
  have hc_pos : Q.lt Q.zero c := by
    have h1 := Q.le_iff_nonneg_sub.mp hc
    have h2 := Q.add_pos_of_nonneg_of_pos h1 hβ_pos
    refine Q.lt_of_eqv_right ?_ h2
    simp only [Q.eqv, Q.add, Q.sub, Int.natCast_mul]; grind
  have hterm_pos : Q.lt Q.zero (δ *q β *q c *q (Q.one +q δ *q β -q c)) :=
    Q.mul_pos (Q.mul_pos (Q.mul_pos hδ hβ_pos) hc_pos) (Q.lt_iff_pos_sub.mp hlt_hi)
  have hfac2 := (P_b1_factorizations δ β c).2
  have hprod_pos : Q.lt Q.zero ((c -q δ *q β) *q (c *q c -q δ *q β *q c -q β)) := by
    have hsum := Q.add_pos_of_nonneg_of_pos hP hterm_pos
    refine Q.lt_of_eqv_right ?_ hsum
    have h1 := Q.eqv_add hfac2 (Q.eqv_refl (δ *q β *q c *q (Q.one +q δ *q β -q c)))
    have h2 : Q.eqv (((c -q δ *q β) *q (c *q c -q δ *q β *q c -q β) -q
        δ *q β *q c *q (Q.one +q δ *q β -q c)) +q δ *q β *q c *q (Q.one +q δ *q β -q c))
        ((c -q δ *q β) *q (c *q c -q δ *q β *q c -q β)) := by
      simp only [Q.eqv, Q.add, Q.sub, Int.natCast_mul]; grind
    exact Q.eqv_trans h1 h2
  have hquad_pos := Q.pos_of_mul_pos_right hZ0 hprod_pos
  have hcZ0 : Q.lt β (c *q (c -q δ *q β)) := by
    apply Q.lt_iff_pos_sub.mpr
    refine Q.lt_of_eqv_right ?_ hquad_pos
    simp only [Q.eqv, Q.sub, Q.mul, Int.natCast_mul]; grind
  exact ⟨hZ0, hZ0_lt1, hcZ0⟩

end Tau0Theta0AndB1PlusCubic

end AlgebraicAlternationAndFrobeniusLaws

-- ============================================================================
-- Section 7: Kernel Axiom Audit (ALL 6 Flagship Theorems -- Standard Axioms Only)
-- ============================================================================

#print axioms AlgebraicAlternationAndFrobeniusLaws.frobenius_cyclic_value_and_rotation_law
#print axioms AlgebraicAlternationAndFrobeniusLaws.lucas_fibonacci_rhalf_recombination_law
#print axioms AlgebraicAlternationAndFrobeniusLaws.nonwrapping_frobenius_composed_round_barrier
#print axioms AlgebraicAlternationAndFrobeniusLaws.s4plus_k3_shortened_and_subcase2c_closure
#print axioms AlgebraicAlternationAndFrobeniusLaws.s4plus_all_k5_onset_and_miracle_identities
#print axioms AlgebraicAlternationAndFrobeniusLaws.s4plus_tau0_theta0_and_b1plus_cubic_law
