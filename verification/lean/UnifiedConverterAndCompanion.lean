/-
  UnifiedConverterAndCompanion.lean
  =================================
  Pure Lean 4 (zero Mathlib, zero `import`s, zero `sorry`, zero `admit`, zero `axiom`,
  zero `unsafe`, standard axioms only!) formal parametric mechanization of Paper 7
  Sections 2–3 (Unified Coloring Converter, Homogenized Gate, Companion Subgroups, & CRT):

    1. **`unified_5line_coloring_converter_exact`** (Parametric over EVERY abstract field
       `FieldBase F` and EVERY `p ≥ 2`):
       (a) For EVERY coloring `c : Fin p → F` with nonzero adjacent cyclic differences
           `δ(a) = c((a+1)%p) - c(a) ≠ 0`, EVERY multiplier `σ : F` (including `σ = 0`!),
           and EVERY `(a, z, Y) : Fin p × F × Bool`, every non-call step is an explicit
           two-sided bijection on `Fin p × F`, `shiftBwd` factors as `neg ∘ shiftFwd ∘ neg`,
           and the 5-line unified coloring converter satisfies
             `step5 (shiftBwd Y (step3 (shiftFwd Y (step1 (a, z))))) = (a, z + if Y then σ else 0)`.
       (b) For EVERY `p ≥ 2` and EVERY field `F` with a third element `t ∉ {0, 1}` (`|F| ≥ 3`),
           constructs an explicit valid adjacent-distinct coloring `c : Fin p → F`.
    2. **`homogenized_deg2_6call_gate_exact`** (Parametric over EVERY `FieldBase F` with
       three distinct points `0, s1, s2`, e.g. `{0, 1, ω} ⊂ F_4` or `{0, 1, 2} ⊂ F_p, p ≥ 3`):
       Mechanizes the Paper 7 Section 3 homogenized degree-2 local gate for EVERY degree-≤2
       polynomial `P(u, v) = c0 + c1*u + c2*v + c3*u*v` (covering `AND, OR, NAND, XOR, NOT`),
       ANY dirty operands `(X0, X1)`, ANY target `Z`, ANY child values `(U, V)`, and ANY `σ : F`:
       proves every non-call scaling is invertible, the 6-call (3 per operand, all `+1`)
       program adds `σ * P(U, V)` into `Z` cleanly, and the 3rd-step undo scaling restores
       `(X0, X1)` identically!
    3. **`companion_commuting_subgroups_exact`** (Parametric for ANY state type `Ω`, ANY `b ≥ 1`,
       and ANY per-coordinate orders `ord : Fin b → Nat` with `ord i ≥ 1` -- covering both
       uniform prime characteristic `p` and mixed odd Abelian products `∏ A_i`!):
       For ANY 2-call unconditional program `P2 ∘ Q(ε2, Y) ∘ P1 ∘ Q(ε1, Y) ∘ P0 = T(Y)`
       normalized at `Y = 0` with `P2, P0` bijections and disjoint-support additive, commuting
       `Q`, proves:
         - `P2 ∘ P1 ∘ P0 = id`,
         - `T(Y) = H(Y) ∘ L(Y)` with `H(Y) = P2 ∘ Q(ε2, Y) ∘ P2⁻¹` and `L(Y) = P0⁻¹ ∘ Q(ε1, Y) ∘ P0`,
         - exact cross-commutation `H(e_j) ∘ L(e_i) = L(e_i) ∘ H(e_j)` for ALL `i ≠ j`,
         - full elementwise commutativity of the generated subgroups `Γ_i = ⟨H(e_i), L(e_i)⟩`
           and `Γ_j = ⟨H(e_j), L(e_j)⟩` for ALL `i ≠ j`, AND
         - exact order inheritance `H(e_i)^[ord i] = id` and `L(e_i)^[ord i] = id`!
    4. **`nested_threshold_xor_and_twos_complement_exact`** (Paper 7 Thm 3.2, ALL `L ≥ 1`,
       `P ≥ 1`, `K : Nat`):
       (a) Nested-Interval XOR Identity: `a ≤ b → decide (a ≤ V ∧ V < b) = xor (decide (a ≤ V)) (decide (b ≤ V))`.
       (b) Exact Two's-Complement Carry-Out Identity: for ALL `L ≥ 1`, `B < 2^L`, `U + C < 2^L`,
           `(U + C + (2^L - 1 - B) + 1) / 2^L = if B ≤ U + C then 1 else 0`.
       (c) Multi-Interval CRT Telescoping XOR Identity: for ALL `P ≥ 1`, `t ≤ P`, `V < (K + 1) * P`,
           the telescoping XOR of `2K + 1` threshold comparisons equals `decide (t ≤ V % P)`.
    5. **`wilson_homogenized_degree_extraction`** (Paper 7 Thm 3.1, ALL primes `p ≥ 2`):
       Self-contained pure Lean 4 proofs of Extended-GCD modular inversion, Euclid's Lemma,
       the Binomial Theorem, Fermat's Little Theorem (`a % p = 0 → a^(p-1) % p = 0` and
       `a % p ≠ 0 → a^(p-1) % p = 1`), the finite-field Power-Sum Vanishing & Wilson Top-Degree
       Identity (`∑_{i<p} i^k ≡ 0` for `k < p - 1`, `∑_{i<p} i^(p-1) ≡ p - 1 mod p` without
       primitive roots!), 1-shift leading-coefficient extraction for ANY polynomial
       `Q(x) = ∑_{d<p} c_d x^d` (`∑_{i<p} Q(U + i*W) ≡ (p - 1) * c_{p-1} * W^(p-1) mod p`),
       AND full 1-shift Wilson Homogenized Telescoping (`((p - 1) * ∑_{i<p} H_Q(U + i*W, i)) % p = Q(W) % p`
       with ZERO scaling and exact restoration `(U + p * W) % p = U % p`)!
-/

namespace UnifiedConverterAndCompanion

/-! ## Section 0: Abstract Commutative Field `FieldBase` (Zero Imports!) -/

/-- Minimal self-contained commutative field interface (zero Mathlib / zero imports). -/
structure FieldBase (F : Type) where
  zero         : F
  one          : F
  add          : F → F → F
  neg          : F → F
  mul          : F → F → F
  inv          : F → F
  zero_ne_one  : zero ≠ one
  add_assoc    : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm     : ∀ a b, add a b = add b a
  zero_add     : ∀ a, add zero a = a
  add_neg      : ∀ a, add a (neg a) = zero
  mul_assoc    : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm     : ∀ a b, mul a b = mul b a
  one_mul      : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv      : ∀ a, a ≠ zero → mul a (inv a) = one

namespace FieldBase

variable {F : Type} (fb : FieldBase F)

/-- Field subtraction `a - b := a + (-b)`. -/
def sub (a b : F) : F := fb.add a (fb.neg b)

/-- Field division `a / b := a * b⁻¹`. -/
def div (a b : F) : F := fb.mul a (fb.inv b)

theorem add_zero (a : F) : fb.add a fb.zero = a := by
  rw [fb.add_comm, fb.zero_add]

theorem neg_add (a : F) : fb.add (fb.neg a) a = fb.zero := by
  rw [fb.add_comm, fb.add_neg]

theorem mul_one (a : F) : fb.mul a fb.one = a := by
  rw [fb.mul_comm, fb.one_mul]

theorem right_distrib (a b c : F) : fb.mul (fb.add a b) c = fb.add (fb.mul a c) (fb.mul b c) := by
  rw [fb.mul_comm, fb.left_distrib, fb.mul_comm c a, fb.mul_comm c b]

theorem inv_mul (a : F) (ha : a ≠ fb.zero) : fb.mul (fb.inv a) a = fb.one := by
  rw [fb.mul_comm, fb.mul_inv a ha]

theorem add_left_cancel {a b c : F} (h : fb.add a b = fb.add a c) : b = c := by
  have h1 := congrArg (fb.add (fb.neg a)) h
  rw [← fb.add_assoc, ← fb.add_assoc, fb.neg_add, fb.zero_add, fb.zero_add] at h1
  exact h1

theorem mul_zero (a : F) : fb.mul a fb.zero = fb.zero := by
  apply fb.add_left_cancel (a := fb.mul a fb.zero)
  rw [fb.add_zero, ← fb.left_distrib, fb.zero_add]

theorem zero_mul (a : F) : fb.mul fb.zero a = fb.zero := by
  rw [fb.mul_comm, fb.mul_zero]

theorem neg_eq_of_add_eq_zero {a b : F} (h : fb.add a b = fb.zero) : b = fb.neg a := by
  apply fb.add_left_cancel (a := a)
  rw [h, fb.add_neg]

theorem neg_neg (a : F) : fb.neg (fb.neg a) = a :=
  (fb.neg_eq_of_add_eq_zero (fb.neg_add a)).symm

theorem neg_zero : fb.neg fb.zero = fb.zero :=
  (fb.neg_eq_of_add_eq_zero (fb.zero_add fb.zero)).symm

theorem neg_add_rev (a b : F) : fb.neg (fb.add a b) = fb.add (fb.neg a) (fb.neg b) := by
  symm
  apply fb.neg_eq_of_add_eq_zero
  rw [fb.add_assoc, ← fb.add_assoc b (fb.neg a), fb.add_comm b (fb.neg a),
      fb.add_assoc (fb.neg a) b (fb.neg b), fb.add_neg, fb.add_zero, fb.add_neg]

theorem mul_neg (a b : F) : fb.mul a (fb.neg b) = fb.neg (fb.mul a b) := by
  apply fb.neg_eq_of_add_eq_zero
  rw [← fb.left_distrib, fb.add_neg, fb.mul_zero]

theorem neg_mul (a b : F) : fb.mul (fb.neg a) b = fb.neg (fb.mul a b) := by
  rw [fb.mul_comm, fb.mul_neg, fb.mul_comm]

theorem neg_mul_neg (a b : F) : fb.mul (fb.neg a) (fb.neg b) = fb.mul a b := by
  rw [fb.neg_mul, fb.mul_neg, fb.neg_neg]

theorem mul_sub (a b c : F) : fb.mul a (fb.sub b c) = fb.sub (fb.mul a b) (fb.mul a c) := by
  simp only [sub, fb.left_distrib, fb.mul_neg]

theorem sub_mul (a b c : F) : fb.mul (fb.sub a b) c = fb.sub (fb.mul a c) (fb.mul b c) := by
  simp only [sub, fb.right_distrib, fb.neg_mul]

theorem sub_self (a : F) : fb.sub a a = fb.zero := fb.add_neg a

theorem sub_add_cancel (a b : F) : fb.add (fb.sub a b) b = a := by
  simp only [sub, fb.add_assoc, fb.neg_add, fb.add_zero]

theorem add_sub_cancel (a b : F) : fb.sub (fb.add a b) b = a := by
  simp only [sub, fb.add_assoc, fb.add_neg, fb.add_zero]

theorem neg_sub (a b : F) : fb.neg (fb.sub a b) = fb.sub b a := by
  simp only [sub, fb.neg_add_rev, fb.neg_neg, fb.add_comm]

theorem sub_ne_zero {a b : F} (h : a ≠ b) : fb.sub a b ≠ fb.zero := by
  intro hsub
  apply h
  have h1 := congrArg (fun x => fb.add x b) hsub
  rw [fb.sub_add_cancel, fb.zero_add] at h1
  exact h1

theorem neg_ne_zero {a : F} (ha : a ≠ fb.zero) : fb.neg a ≠ fb.zero := by
  intro h
  apply ha
  have h1 := congrArg fb.neg h
  rw [fb.neg_neg, fb.neg_zero] at h1
  exact h1

theorem mul_ne_zero {a b : F} (ha : a ≠ fb.zero) (hb : b ≠ fb.zero) : fb.mul a b ≠ fb.zero := by
  intro h
  apply hb
  have h1 := congrArg (fb.mul (fb.inv a)) h
  rw [← fb.mul_assoc, fb.inv_mul a ha, fb.one_mul, fb.mul_zero] at h1
  exact h1

theorem inv_ne_zero {a : F} (ha : a ≠ fb.zero) : fb.inv a ≠ fb.zero := by
  intro h
  apply fb.zero_ne_one
  have h1 := fb.mul_inv a ha
  rw [h, fb.mul_zero] at h1
  exact h1

theorem inv_mul_cancel_left {a : F} (ha : a ≠ fb.zero) (b : F) :
    fb.mul (fb.inv a) (fb.mul a b) = b := by
  rw [← fb.mul_assoc, fb.inv_mul a ha, fb.one_mul]

theorem mul_inv_cancel_left {a : F} (ha : a ≠ fb.zero) (b : F) :
    fb.mul a (fb.mul (fb.inv a) b) = b := by
  rw [← fb.mul_assoc, fb.mul_inv a ha, fb.one_mul]

theorem mul_inv_cancel_right {b : F} (hb : b ≠ fb.zero) (a : F) :
    fb.mul (fb.mul a b) (fb.inv b) = a := by
  rw [fb.mul_assoc, fb.mul_inv b hb, fb.mul_one]

theorem inv_mul_eq {a b : F} (ha : a ≠ fb.zero) (hb : b ≠ fb.zero) :
    fb.inv (fb.mul a b) = fb.mul (fb.inv a) (fb.inv b) := by
  have hab : fb.mul a b ≠ fb.zero := fb.mul_ne_zero ha hb
  have h1 : fb.mul (fb.mul a b) (fb.mul (fb.inv a) (fb.inv b)) = fb.one := by
    rw [fb.mul_assoc, ← fb.mul_assoc b (fb.inv a), fb.mul_comm b (fb.inv a),
        fb.mul_assoc (fb.inv a) b (fb.inv b), fb.mul_inv b hb, fb.mul_one, fb.mul_inv a ha]
  have h2 := congrArg (fb.mul (fb.inv (fb.mul a b))) h1
  rw [fb.inv_mul_cancel_left hab, fb.mul_one] at h2
  exact h2.symm

theorem inv_neg {a : F} (ha : a ≠ fb.zero) : fb.inv (fb.neg a) = fb.neg (fb.inv a) := by
  have hna : fb.neg a ≠ fb.zero := fb.neg_ne_zero ha
  have h1 : fb.mul (fb.neg a) (fb.neg (fb.inv a)) = fb.one := by
    rw [fb.neg_mul_neg, fb.mul_inv a ha]
  have h2 := congrArg (fb.mul (fb.inv (fb.neg a))) h1
  rw [fb.inv_mul_cancel_left hna, fb.mul_one] at h2
  exact h2.symm

end FieldBase


/-! ## Section 1: Theorem 1 -- The 5-Line Unified Coloring Converter (Paper 7 Thm 2.1) -/

/-- Cyclic successor `(a + 1) mod p` on `Fin p`. -/
def nextFin {p : Nat} (hp : 0 < p) (a : Fin p) : Fin p :=
  ⟨(a.val + 1) % p, Nat.mod_lt _ hp⟩

/-- Adjacent cyclic coloring difference `δ(a) := c((a + 1) % p) - c(a)`. -/
def delta {F : Type} (fb : FieldBase F) {p : Nat} (hp : 0 < p) (c : Fin p → F) (a : Fin p) : F :=
  fb.sub (c (nextFin hp a)) (c a)

/-- Forward source shift `Q_Y : (a, z) ↦ ((a + Y) mod p, z)`. -/
def shiftFwd {F : Type} {p : Nat} (hp : 0 < p) (Y : Bool) (s : Fin p × F) : Fin p × F :=
  (⟨(s.1.val + if Y then 1 else 0) % p, Nat.mod_lt _ hp⟩, s.2)

/-- Backward source shift `Q_{-Y} : (a, z) ↦ ((a - Y) mod p, z)`. -/
def shiftBwd {F : Type} {p : Nat} (hp : 0 < p) (Y : Bool) (s : Fin p × F) : Fin p × F :=
  (⟨(s.1.val + p - if Y then 1 else 0) % p, Nat.mod_lt _ hp⟩, s.2)

/-- Source negation `N : (a, z) ↦ ((-a) mod p, z)`. -/
def negSrc {F : Type} {p : Nat} (hp : 0 < p) (s : Fin p × F) : Fin p × F :=
  (⟨(p - s.1.val) % p, Nat.mod_lt _ hp⟩, s.2)

/-- Step 1 of the 5-line converter: `(a, z) ↦ (a, δ(a) * z - σ * c(a))`. -/
def convStep1 {F : Type} (fb : FieldBase F) {p : Nat} (hp : 0 < p)
    (c : Fin p → F) (σ : F) (s : Fin p × F) : Fin p × F :=
  (s.1, fb.sub (fb.mul (delta fb hp c s.1) s.2) (fb.mul σ (c s.1)))

/-- Explicit inverse of Step 1: `(a, z) ↦ (a, δ(a)⁻¹ * (z + σ * c(a)))`. -/
def convStep1Inv {F : Type} (fb : FieldBase F) {p : Nat} (hp : 0 < p)
    (c : Fin p → F) (σ : F) (s : Fin p × F) : Fin p × F :=
  (s.1, fb.mul (fb.inv (delta fb hp c s.1)) (fb.add s.2 (fb.mul σ (c s.1))))

/-- Step 3 of the 5-line converter: `(a, z) ↦ (a, z + σ * c(a))`. -/
def convStep3 {F : Type} (fb : FieldBase F) {p : Nat}
    (c : Fin p → F) (σ : F) (s : Fin p × F) : Fin p × F :=
  (s.1, fb.add s.2 (fb.mul σ (c s.1)))

/-- Explicit inverse of Step 3: `(a, z) ↦ (a, z - σ * c(a))`. -/
def convStep3Inv {F : Type} (fb : FieldBase F) {p : Nat}
    (c : Fin p → F) (σ : F) (s : Fin p × F) : Fin p × F :=
  (s.1, fb.sub s.2 (fb.mul σ (c s.1)))

/-- Step 5 of the 5-line converter: `(a, z) ↦ (a, z / δ(a))`. -/
def convStep5 {F : Type} (fb : FieldBase F) {p : Nat} (hp : 0 < p)
    (c : Fin p → F) (s : Fin p × F) : Fin p × F :=
  (s.1, fb.div s.2 (delta fb hp c s.1))

/-- Explicit inverse of Step 5: `(a, z) ↦ (a, z * δ(a))`. -/
def convStep5Inv {F : Type} (fb : FieldBase F) {p : Nat} (hp : 0 < p)
    (c : Fin p → F) (s : Fin p × F) : Fin p × F :=
  (s.1, fb.mul s.2 (delta fb hp c s.1))

/-- Standard 2/3-coloring of `C_p`: alternate `0, 1`, replacing `p - 1` by `t ∉ {0, 1}` when `p` is odd. -/
def stdColoring {F : Type} (fb : FieldBase F) (p : Nat) (t : F) (a : Fin p) : F :=
  if p % 2 = 1 ∧ a.val = p - 1 then t
  else if a.val % 2 = 0 then fb.zero
  else fb.one

/-- `Q_{-Y}` factors identically as `N ∘ Q_Y ∘ N` (so Step 4 needs only the forward call `Q_Y`!). -/
theorem shiftBwd_eq_negSrc_shiftFwd_negSrc {F : Type} {p : Nat} (hp : p ≥ 2)
    (Y : Bool) (s : Fin p × F) :
    negSrc (by omega) (shiftFwd (by omega) Y (negSrc (by omega) s)) =
    shiftBwd (by omega) Y s := by
  rcases s with ⟨⟨a, ha⟩, z⟩
  apply Prod.ext
  · apply Fin.ext
    simp only [negSrc, shiftFwd, shiftBwd]
    cases Y
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero, Nat.add_mod_right]
      by_cases ha0 : a = 0
      · subst ha0; simp
      · have hlt : p - a < p := by omega
        rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
        have hsub : p - (p - a) = a := by omega
        rw [hsub]
    · simp only [↓reduceIte]
      by_cases ha0 : a = 0
      · subst ha0
        rw [Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < p),
            Nat.zero_add, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
      · have hlt : p - a < p := by omega
        rw [Nat.mod_eq_of_lt hlt]
        by_cases ha1 : a = 1
        · subst ha1
          have h1 : p - 1 + 1 = p := by omega
          rw [h1, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
          have h2 : 1 + p - 1 = p := by omega
          rw [h2, Nat.mod_self]
        · have hlt2 : p - a + 1 < p := by omega
          rw [Nat.mod_eq_of_lt hlt2]
          have h1 : p - (p - a + 1) = a - 1 := by omega
          have h2 : a + p - 1 = (a - 1) + p := by omega
          rw [h1, h2, Nat.add_mod_right]
  · rfl

/-- **Flagship Theorem 1 (`unified_5line_coloring_converter_exact`):**
    Over EVERY commutative field `FieldBase F` and EVERY `p ≥ 2`:
      (a) For EVERY valid coloring `c : Fin p → F` (`δ(a) ≠ 0`) and EVERY `σ : F`
          (including `σ = 0`!), Steps 1, 3, and 5 are exact two-sided bijections on
          `Fin p × F`, `shiftBwd = negSrc ∘ shiftFwd ∘ negSrc`, and the 5-line converter
          computes `(a, z) ↦ (a, z + if Y then σ else 0)` identically!
      (b) For EVERY `t ∈ F \ {0, 1}` (i.e. `|F| ≥ 3`), there exists a valid coloring
          `c : Fin p → F` with `∀ a, δ(a) ≠ 0`! -/
theorem unified_5line_coloring_converter_exact {F : Type} (fb : FieldBase F)
    (p : Nat) (hp : p ≥ 2) :
    (∀ (c : Fin p → F),
      (∀ a : Fin p, delta fb (by omega) c a ≠ fb.zero) →
      ∀ (σ : F),
        (∀ s : Fin p × F, convStep1Inv fb (by omega) c σ (convStep1 fb (by omega) c σ s) = s) ∧
        (∀ s : Fin p × F, convStep1 fb (by omega) c σ (convStep1Inv fb (by omega) c σ s) = s) ∧
        (∀ s : Fin p × F, convStep3Inv fb c σ (convStep3 fb c σ s) = s) ∧
        (∀ s : Fin p × F, convStep3 fb c σ (convStep3Inv fb c σ s) = s) ∧
        (∀ s : Fin p × F, convStep5Inv fb (by omega) c (convStep5 fb (by omega) c s) = s) ∧
        (∀ s : Fin p × F, convStep5 fb (by omega) c (convStep5Inv fb (by omega) c s) = s) ∧
        (∀ (a : Fin p) (z : F) (Y : Bool),
          convStep5 fb (by omega) c
            (shiftBwd (by omega) Y
              (convStep3 fb c σ
                (shiftFwd (by omega) Y
                  (convStep1 fb (by omega) c σ (a, z))))) =
          (a, fb.add z (if Y then σ else fb.zero)))) ∧
    (∀ (t : F), t ≠ fb.zero → t ≠ fb.one →
      ∃ c : Fin p → F, ∀ a : Fin p, delta fb (by omega) c a ≠ fb.zero) := by
  have hp0 : 0 < p := by omega
  constructor
  · -- Part (a): Bijectivity of every non-call step & exact 5-line converter identity
    intro c hδ σ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a, z⟩
      simp only [convStep1Inv, convStep1]
      apply Prod.ext; · rfl
      rw [fb.sub_add_cancel, fb.inv_mul_cancel_left (hδ a)]
    · rintro ⟨a, z⟩
      simp only [convStep1Inv, convStep1]
      apply Prod.ext; · rfl
      rw [fb.mul_inv_cancel_left (hδ a), fb.add_sub_cancel]
    · rintro ⟨a, z⟩
      simp only [convStep3Inv, convStep3]
      apply Prod.ext; · rfl
      exact fb.add_sub_cancel z (fb.mul σ (c a))
    · rintro ⟨a, z⟩
      simp only [convStep3Inv, convStep3]
      apply Prod.ext; · rfl
      exact fb.sub_add_cancel z (fb.mul σ (c a))
    · rintro ⟨a, z⟩
      simp only [convStep5Inv, convStep5, FieldBase.div]
      apply Prod.ext; · rfl
      rw [fb.mul_assoc, fb.inv_mul _ (hδ a), fb.mul_one]
    · rintro ⟨a, z⟩
      simp only [convStep5Inv, convStep5, FieldBase.div]
      apply Prod.ext; · rfl
      exact fb.mul_inv_cancel_right (hδ a) z
    · intro a z Y
      have ha := a.isLt
      cases Y
      · -- Y = false: source stays at a, σ*c(a) cancels, δ(a) cancels
        have hfwd : ∀ s : Fin p × F, shiftFwd hp0 false s = s := by
          rintro ⟨x, y⟩
          apply Prod.ext
          · apply Fin.ext; simp [shiftFwd, Nat.mod_eq_of_lt x.isLt]
          · rfl
        have hbwd : ∀ s : Fin p × F, shiftBwd hp0 false s = s := by
          rintro ⟨x, y⟩
          apply Prod.ext
          · apply Fin.ext
            simp only [shiftBwd, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.add_mod_right,
              Nat.mod_eq_of_lt x.isLt]
          · rfl
        rw [hfwd, hbwd]
        simp only [convStep1, convStep3, convStep5, FieldBase.div, Bool.false_eq_true, ↓reduceIte]
        apply Prod.ext; · rfl
        rw [fb.sub_add_cancel, fb.mul_comm (delta fb hp0 c a) z,
            fb.mul_inv_cancel_right (hδ a), fb.add_zero]
      · -- Y = true: source shifts to nextFin hp0 a then restores to a
        have ha_back : ((a.val + 1) % p + p - 1) % p = a.val := by
          by_cases hlast : a.val + 1 = p
          · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          · have hlt : a.val + 1 < p := by omega
            rw [Nat.mod_eq_of_lt hlt]
            have h1 : a.val + 1 + p - 1 = a.val + p := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
        have hab_fin : (⟨((a.val + 1) % p + p - 1) % p, Nat.mod_lt _ hp0⟩ : Fin p) = a := Fin.ext ha_back
        simp only [convStep1, shiftFwd, convStep3, shiftBwd, convStep5, ↓reduceIte]
        apply Prod.ext
        · exact hab_fin
        · rw [hab_fin]
          show fb.div
            (fb.add (fb.sub (fb.mul (delta fb hp0 c a) z) (fb.mul σ (c a))) (fb.mul σ (c (nextFin hp0 a))))
            (delta fb hp0 c a) = fb.add z σ
          have hnum :
              fb.add (fb.sub (fb.mul (delta fb hp0 c a) z) (fb.mul σ (c a))) (fb.mul σ (c (nextFin hp0 a))) =
              fb.mul (fb.add z σ) (delta fb hp0 c a) := by
            simp only [FieldBase.sub, delta]
            rw [fb.add_assoc, fb.add_comm (fb.neg (fb.mul σ (c a))) (fb.mul σ (c (nextFin hp0 a))),
                ← fb.mul_neg, ← fb.left_distrib,
                fb.mul_comm (fb.add (c (nextFin hp0 a)) (fb.neg (c a))) z,
                ← fb.right_distrib]
          rw [hnum, FieldBase.div, fb.mul_inv_cancel_right (hδ a)]
  · -- Part (b): Explicit valid coloring for EVERY p ≥ 2 whenever ∃ t ∉ {0, 1}
    intro t ht0 ht1
    refine ⟨stdColoring fb p t, ?_⟩
    intro a
    have ha := a.isLt
    unfold delta
    apply fb.sub_ne_zero
    unfold stdColoring nextFin
    by_cases hodd : p % 2 = 1
    · -- Odd p ≥ 3
      have hp3 : p ≥ 3 := by omega
      by_cases hlast : a.val = p - 1
      · -- a = p - 1 (color t), next = 0 (color 0)
        have hnxt : (a.val + 1) % p = 0 := by
          have : a.val + 1 = p := by omega
          rw [this, Nat.mod_self]
        have h0ne : (0 : Nat) ≠ p - 1 := by omega
        simp only [hnxt]
        simp only [hlast, hodd, h0ne, and_true, and_false, ↓reduceIte]
        exact ht0.symm
      · by_cases hpen : a.val = p - 2
        · -- a = p - 2 (odd, color 1), next = p - 1 (color t)
          have hnxt : (a.val + 1) % p = p - 1 := by
            have : a.val + 1 = p - 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          have hmod : a.val % 2 ≠ 0 := by omega
          simp only [hnxt, hlast, hodd, hmod, and_true, and_false, ↓reduceIte]
          exact ht1
        · -- a ≤ p - 3: neither a nor a + 1 equals p - 1; opposite parities ⇒ {0, 1}
          have hnxt : (a.val + 1) % p = a.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hnxt_ne : a.val + 1 ≠ p - 1 := by omega
          simp only [hnxt, hlast, hnxt_ne, and_false, ↓reduceIte]
          by_cases hev : a.val % 2 = 0
          · have hne : (a.val + 1) % 2 ≠ 0 := by omega
            simp only [hev, hne, ↓reduceIte]
            exact fb.zero_ne_one.symm
          · have hev' : (a.val + 1) % 2 = 0 := by omega
            simp only [hev, hev', ↓reduceIte]
            exact fb.zero_ne_one
    · -- Even p ≥ 2: pure alternating 0, 1
      simp only [hodd, false_and, ↓reduceIte]
      by_cases hlast : a.val + 1 = p
      · have hnxt : (a.val + 1) % p = 0 := by rw [hlast, Nat.mod_self]
        have ha_odd : a.val % 2 ≠ 0 := by omega
        simp only [hnxt, Nat.zero_mod, ha_odd, ↓reduceIte]
        exact fb.zero_ne_one
      · have hnxt : (a.val + 1) % p = a.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hnxt]
        by_cases hev : a.val % 2 = 0
        · have hne : (a.val + 1) % 2 ≠ 0 := by omega
          simp only [hev, hne, ↓reduceIte]
          exact fb.zero_ne_one.symm
        · have hev' : (a.val + 1) % 2 = 0 := by omega
          simp only [hev, hev', ↓reduceIte]
          exact fb.zero_ne_one


/-! ## Section 2: Theorem 2 -- Homogenized Degree-2 6-Call Local Gate (Paper 7 Sec. 3) -/

/-- General bivariate degree-≤2 polynomial `P(u, v) = c0 + c1*u + c2*v + c3*u*v`
    (uniformly covers `AND, OR, NAND, XOR, NOT` and every quadratic Boolean gate!). -/
def evalPoly2 {F : Type} (fb : FieldBase F) (c0 c1 c2 c3 u v : F) : F :=
  fb.add (fb.add (fb.add c0 (fb.mul c1 u)) (fb.mul c2 v)) (fb.mul c3 (fb.mul u v))

/-- Homogenized degree-2 form `H(u, v, t) = c0*t² + c1*u*t + c2*v*t + c3*u*v`. -/
def homPoly2 {F : Type} (fb : FieldBase F) (c0 c1 c2 c3 u v t : F) : F :=
  fb.add
    (fb.add
      (fb.add (fb.mul c0 (fb.mul t t)) (fb.mul c1 (fb.mul u t)))
      (fb.mul c2 (fb.mul v t)))
    (fb.mul c3 (fb.mul u v))

/-- Exact homogeneity of `homPoly2`: `H(λ u, λ v, λ t) = λ² H(u, v, t)`. -/
private theorem homPoly2_scale {F : Type} (fb : FieldBase F) (c0 c1 c2 c3 lam u v t : F) :
    homPoly2 fb c0 c1 c2 c3 (fb.mul lam u) (fb.mul lam v) (fb.mul lam t) =
    fb.mul (fb.mul lam lam) (homPoly2 fb c0 c1 c2 c3 u v t) := by
  have hsq : ∀ x y : F, fb.mul (fb.mul lam x) (fb.mul lam y) = fb.mul (fb.mul lam lam) (fb.mul x y) := by
    intro x y
    rw [fb.mul_assoc lam x _, ← fb.mul_assoc x lam y, fb.mul_comm x lam,
        fb.mul_assoc lam x y, ← fb.mul_assoc lam lam (fb.mul x y)]
  have hcoeff : ∀ c x y : F,
      fb.mul c (fb.mul (fb.mul lam x) (fb.mul lam y)) =
      fb.mul (fb.mul lam lam) (fb.mul c (fb.mul x y)) := by
    intro c x y
    rw [hsq, ← fb.mul_assoc, fb.mul_comm c (fb.mul lam lam), fb.mul_assoc]
  simp only [homPoly2, hcoeff, fb.left_distrib]

/-- Exact quadratic expansion of `Q(s) := H(X0 + s U, X1 + s V, s) = A0 + A1 * s + P(U, V) * s²`. -/
private theorem homPoly2_quadratic {F : Type} (fb : FieldBase F) (c0 c1 c2 c3 X0 X1 U V s : F) :
    homPoly2 fb c0 c1 c2 c3 (fb.add X0 (fb.mul s U)) (fb.add X1 (fb.mul s V)) s =
    fb.add
      (fb.add
        (fb.mul c3 (fb.mul X0 X1))
        (fb.mul
          (fb.add (fb.add (fb.mul c1 X0) (fb.mul c2 X1))
            (fb.add (fb.mul c3 (fb.mul X0 V)) (fb.mul c3 (fb.mul U X1))))
          s))
      (fb.mul (evalPoly2 fb c0 c1 c2 c3 U V) (fb.mul s s)) := by
  simp only [homPoly2, evalPoly2]
  have h1 : fb.mul c1 (fb.mul (fb.add X0 (fb.mul s U)) s) =
      fb.add (fb.mul (fb.mul c1 X0) s) (fb.mul (fb.mul c1 U) (fb.mul s s)) := by
    rw [fb.right_distrib, fb.left_distrib, fb.mul_assoc c1 X0 s,
        fb.mul_assoc s U s, fb.mul_comm U s, ← fb.mul_assoc s s U,
        fb.mul_comm (fb.mul s s) U, ← fb.mul_assoc c1 U (fb.mul s s)]
  have h2 : fb.mul c2 (fb.mul (fb.add X1 (fb.mul s V)) s) =
      fb.add (fb.mul (fb.mul c2 X1) s) (fb.mul (fb.mul c2 V) (fb.mul s s)) := by
    rw [fb.right_distrib, fb.left_distrib, fb.mul_assoc c2 X1 s,
        fb.mul_assoc s V s, fb.mul_comm V s, ← fb.mul_assoc s s V,
        fb.mul_comm (fb.mul s s) V, ← fb.mul_assoc c2 V (fb.mul s s)]
  have h3 : fb.mul c3 (fb.mul (fb.add X0 (fb.mul s U)) (fb.add X1 (fb.mul s V))) =
      fb.add
        (fb.add (fb.mul c3 (fb.mul X0 X1))
          (fb.add (fb.mul (fb.mul c3 (fb.mul X0 V)) s) (fb.mul (fb.mul c3 (fb.mul U X1)) s)))
        (fb.mul (fb.mul c3 (fb.mul U V)) (fb.mul s s)) := by
    have hprod : fb.mul (fb.add X0 (fb.mul s U)) (fb.add X1 (fb.mul s V)) =
        fb.add
          (fb.add (fb.mul X0 X1) (fb.add (fb.mul (fb.mul X0 V) s) (fb.mul (fb.mul U X1) s)))
          (fb.mul (fb.mul U V) (fb.mul s s)) := by
      rw [fb.right_distrib, fb.left_distrib, fb.left_distrib]
      have ha : fb.mul X0 (fb.mul s V) = fb.mul (fb.mul X0 V) s := by
        rw [fb.mul_comm s V, ← fb.mul_assoc]
      have hb : fb.mul (fb.mul s U) X1 = fb.mul (fb.mul U X1) s := by
        rw [fb.mul_comm s U, fb.mul_assoc, fb.mul_comm s X1, ← fb.mul_assoc]
      have hc : fb.mul (fb.mul s U) (fb.mul s V) = fb.mul (fb.mul U V) (fb.mul s s) := by
        rw [fb.mul_assoc s U _, ← fb.mul_assoc U s V, fb.mul_comm U s,
            fb.mul_assoc s U V, ← fb.mul_assoc s s (fb.mul U V), fb.mul_comm (fb.mul s s)]
      rw [ha, hb, hc, fb.add_assoc, ← fb.add_assoc (fb.mul (fb.mul X0 V) s)]
      rw [← fb.add_assoc (fb.mul X0 X1)]
    rw [hprod, fb.left_distrib, fb.left_distrib, fb.left_distrib,
        ← fb.mul_assoc c3 (fb.mul X0 V) s, ← fb.mul_assoc c3 (fb.mul U X1) s,
        ← fb.mul_assoc c3 (fb.mul U V) (fb.mul s s)]
  rw [h1, h2, h3]
  -- Collect like powers of `s` on the RHS as well, then match via pure AC rewrites
  simp only [fb.right_distrib]
  -- Name the 9 atomic terms to make AC rearrangement completely transparent
  let t00 := fb.mul c0 (fb.mul s s)
  let t10 := fb.mul (fb.mul c1 X0) s
  let t11 := fb.mul (fb.mul c1 U) (fb.mul s s)
  let t20 := fb.mul (fb.mul c2 X1) s
  let t21 := fb.mul (fb.mul c2 V) (fb.mul s s)
  let t30 := fb.mul c3 (fb.mul X0 X1)
  let t3a := fb.mul (fb.mul c3 (fb.mul X0 V)) s
  let t3b := fb.mul (fb.mul c3 (fb.mul U X1)) s
  let t32 := fb.mul (fb.mul c3 (fb.mul U V)) (fb.mul s s)
  change fb.add (fb.add (fb.add t00 (fb.add t10 t11)) (fb.add t20 t21))
           (fb.add (fb.add t30 (fb.add t3a t3b)) t32) =
         fb.add (fb.add t30 (fb.add (fb.add t10 t20) (fb.add t3a t3b)))
           (fb.add (fb.add (fb.add t00 t11) t21) t32)
  have hL : fb.add (fb.add (fb.add t00 (fb.add t10 t11)) (fb.add t20 t21))
              (fb.add (fb.add t30 (fb.add t3a t3b)) t32) =
            fb.add (fb.add (fb.add t10 t20) (fb.add t30 (fb.add t3a t3b)))
              (fb.add (fb.add (fb.add t00 t11) t21) t32) := by
    -- Rearrange (t00 + (t10 + t11)) + (t20 + t21) = (t10 + t20) + ((t00 + t11) + t21)
    have hfront : fb.add (fb.add t00 (fb.add t10 t11)) (fb.add t20 t21) =
        fb.add (fb.add t10 t20) (fb.add (fb.add t00 t11) t21) := by
      have hA : fb.add t00 (fb.add t10 t11) = fb.add t10 (fb.add t00 t11) := by
        rw [← fb.add_assoc, fb.add_comm t00 t10, fb.add_assoc]
      rw [hA, fb.add_assoc t10 (fb.add t00 t11) (fb.add t20 t21),
          ← fb.add_assoc (fb.add t00 t11) t20 t21, fb.add_comm (fb.add t00 t11) t20,
          fb.add_assoc t20 (fb.add t00 t11) t21, ← fb.add_assoc t10 t20]
    rw [hfront, fb.add_assoc (fb.add t10 t20), ← fb.add_assoc (fb.add (fb.add t00 t11) t21),
        fb.add_comm (fb.add (fb.add t00 t11) t21) (fb.add t30 (fb.add t3a t3b)),
        fb.add_assoc (fb.add t30 (fb.add t3a t3b)), ← fb.add_assoc (fb.add t10 t20)]
  rw [hL]
  congr 1
  rw [← fb.add_assoc, fb.add_comm (fb.add t10 t20) t30, fb.add_assoc]

/-- Explicit 3-register state `(Z, r0, r1)` update for the Paper 7 homogenized
    degree-2 6-call local gate (3 child calls `+U` on `r0`, 3 child calls `+V` on `r1`,
    zero negative calls!). -/
def homDeg2Gate {F : Type} (fb : FieldBase F) (s1 s2 c0 c1 c2 c3 σ U V : F)
    (st : F × F × F) : F × F × F :=
  let d21 := fb.sub s2 s1
  let d12 := fb.sub s1 s2
  -- Step scaling constants γ1, γ2, γ3, γ4
  let γ1 := fb.inv s1
  let γ2 := fb.mul s1 (fb.inv d21)
  let γ3 := fb.neg (fb.mul d21 (fb.inv s2))
  let γ4 := fb.neg s2
  -- Lagrange leading-coefficient weights w0, w1, w2 and rescaled β_i = μ_i⁻² * w_i
  let w0 := fb.inv (fb.mul (fb.neg s1) (fb.neg s2))
  let w1 := fb.inv (fb.mul s1 d12)
  let w2 := fb.inv (fb.mul s2 d21)
  let β0 := w0
  let β1 := fb.mul (fb.mul s1 s1) w1
  let β2 := fb.mul (fb.mul d21 d21) w2
  -- Sample 0 (0 calls so far): operands = (X0, X1), t_0 = 0
  let (Z0, a0_0, a1_0) := st
  let Z1 := fb.add Z0 (fb.mul σ (fb.mul β0 (homPoly2 fb c0 c1 c2 c3 a0_0 a1_0 fb.zero)))
  -- Step 1 (calls 1 & 2): scale by γ1, invoke (+U, +V), sample at t_1 = μ_1 * s1 = 1
  let a0_1 := fb.add (fb.mul γ1 a0_0) U
  let a1_1 := fb.add (fb.mul γ1 a1_0) V
  let Z2 := fb.add Z1 (fb.mul σ (fb.mul β1 (homPoly2 fb c0 c1 c2 c3 a0_1 a1_1 fb.one)))
  -- Step 2 (calls 3 & 4): scale by γ2, invoke (+U, +V), sample at t_2 = μ_2 * s2
  let a0_2 := fb.add (fb.mul γ2 a0_1) U
  let a1_2 := fb.add (fb.mul γ2 a1_1) V
  let Z3 := fb.add Z2 (fb.mul σ (fb.mul β2 (homPoly2 fb c0 c1 c2 c3 a0_2 a1_2 (fb.mul (fb.inv d21) s2))))
  -- Step 3 undo (calls 5 & 6): scale by γ3, invoke (+U, +V), final scale by γ4
  let a0_3 := fb.mul γ4 (fb.add (fb.mul γ3 a0_2) U)
  let a1_3 := fb.mul γ4 (fb.add (fb.mul γ3 a1_2) V)
  (Z3, a0_3, a1_3)

/-- **Flagship Theorem 2 (`homogenized_deg2_6call_gate_exact`):**
    Over EVERY commutative field `FieldBase F` with three distinct points `(0, s1, s2)`
    (`s1 ≠ 0`, `s2 ≠ 0`, `s1 ≠ s2`), EVERY degree-≤2 polynomial `P(u, v) = c0 + c1*u + c2*v + c3*u*v`,
    EVERY dirty initial state `(Z, X0, X1)`, EVERY child values `(U, V)`, and EVERY `σ : F`:
      (1) All 4 operand scaling factors `γ1, γ2, γ3, γ4` are nonzero (hence every scaling step
          is a bijection on `F × F × F`).
      (2) The 6-call homogenized local gate adds `σ * P(U, V)` cleanly into `Z` AND restores
          `(X0, X1)` identically! -/
theorem homogenized_deg2_6call_gate_exact {F : Type} (fb : FieldBase F)
    (s1 s2 : F) (hs1 : s1 ≠ fb.zero) (hs2 : s2 ≠ fb.zero) (hs12 : s1 ≠ s2)
    (c0 c1 c2 c3 σ U V Z X0 X1 : F) :
    (fb.inv s1 ≠ fb.zero ∧
     fb.mul s1 (fb.inv (fb.sub s2 s1)) ≠ fb.zero ∧
     fb.neg (fb.mul (fb.sub s2 s1) (fb.inv s2)) ≠ fb.zero ∧
     fb.neg s2 ≠ fb.zero) ∧
    homDeg2Gate fb s1 s2 c0 c1 c2 c3 σ U V (Z, X0, X1) =
      (fb.add Z (fb.mul σ (evalPoly2 fb c0 c1 c2 c3 U V)), X0, X1) := by
  have hd12 : fb.sub s1 s2 ≠ fb.zero := fb.sub_ne_zero hs12
  have hd21 : fb.sub s2 s1 ≠ fb.zero := fb.sub_ne_zero hs12.symm
  have hd21_eq : fb.sub s2 s1 = fb.neg (fb.sub s1 s2) := (fb.neg_sub s1 s2).symm
  -- (1) Invertibility of all 4 operand scalings
  refine ⟨⟨fb.inv_ne_zero hs1,
           fb.mul_ne_zero hs1 (fb.inv_ne_zero hd21),
           fb.neg_ne_zero (fb.mul_ne_zero hd21 (fb.inv_ne_zero hs2)),
           fb.neg_ne_zero hs2⟩, ?_⟩
  -- (2) Operand trajectory lemma (shared by both operands `(X0, U)` and `(X1, V)`)
  have hop1 : ∀ X W : F,
      fb.add (fb.mul (fb.inv s1) X) W = fb.mul (fb.inv s1) (fb.add X (fb.mul s1 W)) := by
    intro X W
    rw [fb.left_distrib, fb.inv_mul_cancel_left hs1]
  have hop2 : ∀ X W : F,
      fb.add (fb.mul (fb.mul s1 (fb.inv (fb.sub s2 s1)))
               (fb.mul (fb.inv s1) (fb.add X (fb.mul s1 W)))) W =
      fb.mul (fb.inv (fb.sub s2 s1)) (fb.add X (fb.mul s2 W)) := by
    intro X W
    have hkill : fb.mul (fb.mul s1 (fb.inv (fb.sub s2 s1)))
                   (fb.mul (fb.inv s1) (fb.add X (fb.mul s1 W))) =
                 fb.mul (fb.inv (fb.sub s2 s1)) (fb.add X (fb.mul s1 W)) := by
      rw [fb.mul_comm s1 (fb.inv (fb.sub s2 s1)), fb.mul_assoc,
          fb.mul_inv_cancel_left hs1]
    rw [hkill]
    have h1 : fb.add (fb.mul (fb.inv (fb.sub s2 s1)) (fb.add X (fb.mul s1 W)))
                (fb.mul (fb.inv (fb.sub s2 s1)) (fb.mul (fb.sub s2 s1) W)) =
              fb.mul (fb.inv (fb.sub s2 s1)) (fb.add X (fb.mul s2 W)) := by
      rw [← fb.left_distrib, fb.add_assoc, fb.sub_mul, fb.add_comm (fb.mul s1 W), fb.sub_add_cancel]
    rw [fb.inv_mul_cancel_left hd21 W] at h1
    exact h1
  have hop3 : ∀ X W : F,
      fb.mul (fb.neg s2)
        (fb.add (fb.mul (fb.neg (fb.mul (fb.sub s2 s1) (fb.inv s2)))
                  (fb.mul (fb.inv (fb.sub s2 s1)) (fb.add X (fb.mul s2 W)))) W) = X := by
    intro X W
    have hstep :
        fb.mul (fb.neg (fb.mul (fb.sub s2 s1) (fb.inv s2)))
          (fb.mul (fb.inv (fb.sub s2 s1)) (fb.add X (fb.mul s2 W))) =
        fb.neg (fb.mul (fb.inv s2) (fb.add X (fb.mul s2 W))) := by
      rw [fb.neg_mul, fb.mul_comm (fb.sub s2 s1) (fb.inv s2), fb.mul_assoc,
          fb.mul_inv_cancel_left hd21]
    rw [hstep, fb.left_distrib, fb.neg_mul_neg, fb.mul_inv_cancel_left hs2,
        fb.neg_mul, fb.add_assoc, fb.add_neg, fb.add_zero]
  -- (3) Three Lagrange weight identities at (0, s1, s2)
  let d12 := fb.sub s1 s2
  let d21 := fb.sub s2 s1
  let w0 := fb.inv (fb.mul (fb.neg s1) (fb.neg s2))
  let w1 := fb.inv (fb.mul s1 d12)
  let w2 := fb.inv (fb.mul s2 d21)
  have hw0 : w0 = fb.mul (fb.inv s1) (fb.inv s2) := by
    change fb.inv (fb.mul (fb.neg s1) (fb.neg s2)) = fb.mul (fb.inv s1) (fb.inv s2)
    rw [fb.neg_mul_neg, fb.inv_mul_eq hs1 hs2]
  have hw1 : w1 = fb.mul (fb.inv s1) (fb.inv d12) := fb.inv_mul_eq hs1 hd12
  have hw2 : w2 = fb.neg (fb.mul (fb.inv s2) (fb.inv d12)) := by
    change fb.inv (fb.mul s2 (fb.sub s2 s1)) = fb.neg (fb.mul (fb.inv s2) (fb.inv d12))
    rw [fb.inv_mul_eq hs2 hd21, hd21_eq, fb.inv_neg hd12, fb.mul_neg]
  have hlag0 : fb.add (fb.add w0 w1) w2 = fb.zero := by
    have hD : fb.mul (fb.mul s1 s2) d12 ≠ fb.zero :=
      fb.mul_ne_zero (fb.mul_ne_zero hs1 hs2) hd12
    have hmul0 : fb.mul (fb.mul (fb.mul s1 s2) d12) (fb.add (fb.add w0 w1) w2) = fb.zero := by
      rw [fb.left_distrib, fb.left_distrib, hw0, hw1, hw2]
      have ht0 : fb.mul (fb.mul (fb.mul s1 s2) d12) (fb.mul (fb.inv s1) (fb.inv s2)) = d12 := by
        rw [fb.mul_comm (fb.mul s1 s2) d12, fb.mul_assoc,
            ← fb.inv_mul_eq hs1 hs2, fb.mul_inv _ (fb.mul_ne_zero hs1 hs2), fb.mul_one]
      have ht1 : fb.mul (fb.mul (fb.mul s1 s2) d12) (fb.mul (fb.inv s1) (fb.inv d12)) = s2 := by
        rw [fb.mul_comm s1 s2, fb.mul_assoc s2 s1 d12, fb.mul_assoc s2 (fb.mul s1 d12),
            ← fb.inv_mul_eq hs1 hd12, fb.mul_inv _ (fb.mul_ne_zero hs1 hd12), fb.mul_one]
      have ht2 : fb.mul (fb.mul (fb.mul s1 s2) d12) (fb.neg (fb.mul (fb.inv s2) (fb.inv d12))) =
          fb.neg s1 := by
        rw [fb.mul_neg, fb.mul_assoc s1 s2 d12, fb.mul_assoc s1 (fb.mul s2 d12),
            ← fb.inv_mul_eq hs2 hd12, fb.mul_inv _ (fb.mul_ne_zero hs2 hd12), fb.mul_one]
      rw [ht0, ht1, ht2]
      change fb.add (fb.add (fb.sub s1 s2) s2) (fb.neg s1) = fb.zero
      rw [fb.sub_add_cancel, fb.add_neg]
    have hfin := congrArg (fb.mul (fb.inv (fb.mul (fb.mul s1 s2) d12))) hmul0
    rw [fb.inv_mul_cancel_left hD, fb.mul_zero] at hfin
    exact hfin
  have hlag1 : fb.add (fb.mul w1 s1) (fb.mul w2 s2) = fb.zero := by
    rw [hw1, hw2, fb.mul_comm (fb.mul (fb.inv s1) (fb.inv d12)) s1,
        fb.mul_inv_cancel_left hs1,
        fb.neg_mul, fb.mul_comm (fb.mul (fb.inv s2) (fb.inv d12)) s2,
        fb.mul_inv_cancel_left hs2, fb.add_neg]
  have hlag2 : fb.add (fb.mul w1 (fb.mul s1 s1)) (fb.mul w2 (fb.mul s2 s2)) = fb.one := by
    have ht1 : fb.mul w1 (fb.mul s1 s1) = fb.mul s1 (fb.inv d12) := by
      rw [hw1, ← fb.mul_assoc, fb.mul_comm (fb.mul (fb.inv s1) (fb.inv d12)) s1,
          fb.mul_inv_cancel_left hs1, fb.mul_comm]
    have ht2 : fb.mul w2 (fb.mul s2 s2) = fb.neg (fb.mul s2 (fb.inv d12)) := by
      rw [hw2, fb.neg_mul, ← fb.mul_assoc,
          fb.mul_comm (fb.mul (fb.inv s2) (fb.inv d12)) s2,
          fb.mul_inv_cancel_left hs2, fb.mul_comm]
    rw [ht1, ht2]
    change fb.sub (fb.mul s1 (fb.inv d12)) (fb.mul s2 (fb.inv d12)) = fb.one
    rw [← fb.sub_mul, fb.mul_inv d12 hd12]
  -- (4) Unfold `homDeg2Gate` and close both target and operand restoration!
  unfold homDeg2Gate
  dsimp only
  rw [hop1 X0 U, hop1 X1 V, hop2 X0 U, hop2 X1 V, hop3 X0 U, hop3 X1 V]
  apply Prod.ext
  · -- Target register: combine the three scaled homogeneous samples!
    have hsample0 :
        homPoly2 fb c0 c1 c2 c3 X0 X1 fb.zero = fb.mul c3 (fb.mul X0 X1) := by
      simp only [homPoly2, fb.mul_zero, fb.zero_add]
    have hsample1 :
        fb.mul (fb.mul (fb.mul s1 s1) w1)
          (homPoly2 fb c0 c1 c2 c3
            (fb.mul (fb.inv s1) (fb.add X0 (fb.mul s1 U)))
            (fb.mul (fb.inv s1) (fb.add X1 (fb.mul s1 V)))
            fb.one) =
        fb.mul w1 (homPoly2 fb c0 c1 c2 c3 (fb.add X0 (fb.mul s1 U)) (fb.add X1 (fb.mul s1 V)) s1) := by
      have hsc := homPoly2_scale fb c0 c1 c2 c3 (fb.inv s1)
                    (fb.add X0 (fb.mul s1 U)) (fb.add X1 (fb.mul s1 V)) s1
      rw [fb.inv_mul s1 hs1] at hsc
      rw [hsc, fb.mul_comm (fb.mul s1 s1) w1, fb.mul_assoc w1 (fb.mul s1 s1),
          ← fb.mul_assoc (fb.mul s1 s1) (fb.mul (fb.inv s1) (fb.inv s1)),
          ← fb.inv_mul_eq hs1 hs1, fb.mul_inv _ (fb.mul_ne_zero hs1 hs1), fb.one_mul]
    have hsample2 :
        fb.mul (fb.mul (fb.mul d21 d21) w2)
          (homPoly2 fb c0 c1 c2 c3
            (fb.mul (fb.inv d21) (fb.add X0 (fb.mul s2 U)))
            (fb.mul (fb.inv d21) (fb.add X1 (fb.mul s2 V)))
            (fb.mul (fb.inv d21) s2)) =
        fb.mul w2 (homPoly2 fb c0 c1 c2 c3 (fb.add X0 (fb.mul s2 U)) (fb.add X1 (fb.mul s2 V)) s2) := by
      rw [homPoly2_scale, fb.mul_comm (fb.mul d21 d21) w2, fb.mul_assoc w2 (fb.mul d21 d21),
          ← fb.mul_assoc (fb.mul d21 d21) (fb.mul (fb.inv d21) (fb.inv d21)),
          ← fb.inv_mul_eq hd21 hd21, fb.mul_inv _ (fb.mul_ne_zero hd21 hd21), fb.one_mul]
    rw [hsample0, hsample1, hsample2]
    rw [fb.add_assoc Z, fb.add_assoc Z, ← fb.left_distrib σ, ← fb.left_distrib σ]
    apply congrArg (fb.add Z)
    apply congrArg (fb.mul σ)
    rw [homPoly2_quadratic fb c0 c1 c2 c3 X0 X1 U V s1,
        homPoly2_quadratic fb c0 c1 c2 c3 X0 X1 U V s2]
    let A0 := fb.mul c3 (fb.mul X0 X1)
    let A1 := fb.add (fb.add (fb.mul c1 X0) (fb.mul c2 X1))
                (fb.add (fb.mul c3 (fb.mul X0 V)) (fb.mul c3 (fb.mul U X1)))
    let P := evalPoly2 fb c0 c1 c2 c3 U V
    change fb.add (fb.add (fb.mul w0 A0)
      (fb.mul w1 (fb.add (fb.add A0 (fb.mul A1 s1)) (fb.mul P (fb.mul s1 s1)))))
      (fb.mul w2 (fb.add (fb.add A0 (fb.mul A1 s2)) (fb.mul P (fb.mul s2 s2)))) = P
    rw [fb.add_assoc (fb.mul w0 A0)]
    rw [fb.left_distrib w1, fb.left_distrib w1, fb.left_distrib w2, fb.left_distrib w2]
    have hre1 : fb.mul w1 (fb.mul A1 s1) = fb.mul (fb.mul w1 s1) A1 := by
      rw [fb.mul_comm A1 s1, ← fb.mul_assoc]
    have hre2 : fb.mul w2 (fb.mul A1 s2) = fb.mul (fb.mul w2 s2) A1 := by
      rw [fb.mul_comm A1 s2, ← fb.mul_assoc]
    have hre3 : fb.mul w1 (fb.mul P (fb.mul s1 s1)) = fb.mul (fb.mul w1 (fb.mul s1 s1)) P := by
      rw [fb.mul_comm P (fb.mul s1 s1), ← fb.mul_assoc]
    have hre4 : fb.mul w2 (fb.mul P (fb.mul s2 s2)) = fb.mul (fb.mul w2 (fb.mul s2 s2)) P := by
      rw [fb.mul_comm P (fb.mul s2 s2), ← fb.mul_assoc]
    rw [hre1, hre2, hre3, hre4]
    -- Group into (w0 + w1 + w2) * A0 + (w1*s1 + w2*s2) * A1 + (w1*s1² + w2*s2²) * P
    have hgrp :
        fb.add (fb.mul w0 A0)
          (fb.add
            (fb.add (fb.add (fb.mul w1 A0) (fb.mul (fb.mul w1 s1) A1)) (fb.mul (fb.mul w1 (fb.mul s1 s1)) P))
            (fb.add (fb.add (fb.mul w2 A0) (fb.mul (fb.mul w2 s2) A1)) (fb.mul (fb.mul w2 (fb.mul s2 s2)) P))) =
        fb.add
          (fb.add (fb.mul (fb.add (fb.add w0 w1) w2) A0)
                  (fb.mul (fb.add (fb.mul w1 s1) (fb.mul w2 s2)) A1))
          (fb.mul (fb.add (fb.mul w1 (fb.mul s1 s1)) (fb.mul w2 (fb.mul s2 s2))) P) := by
      simp only [fb.right_distrib]
      let a0 := fb.mul w0 A0
      let a1 := fb.mul w1 A0
      let a2 := fb.mul w2 A0
      let b1 := fb.mul (fb.mul w1 s1) A1
      let b2 := fb.mul (fb.mul w2 s2) A1
      let p1 := fb.mul (fb.mul w1 (fb.mul s1 s1)) P
      let p2 := fb.mul (fb.mul w2 (fb.mul s2 s2)) P
      change fb.add a0 (fb.add (fb.add (fb.add a1 b1) p1) (fb.add (fb.add a2 b2) p2)) =
             fb.add (fb.add (fb.add (fb.add a0 a1) a2) (fb.add b1 b2)) (fb.add p1 p2)
      -- First pair (a1 + b1) + p1 with (a2 + b2) + p2 into ((a1 + a2) + (b1 + b2)) + (p1 + p2)
      have hpair : ∀ x1 y1 x2 y2 : F,
          fb.add (fb.add x1 y1) (fb.add x2 y2) = fb.add (fb.add x1 x2) (fb.add y1 y2) := by
        intro x1 y1 x2 y2
        rw [fb.add_assoc x1 y1, ← fb.add_assoc y1 x2 y2, fb.add_comm y1 x2,
            fb.add_assoc x2 y1 y2, ← fb.add_assoc x1 x2]
      rw [hpair (fb.add a1 b1) p1 (fb.add a2 b2) p2, hpair a1 b1 a2 b2,
          ← fb.add_assoc a0, ← fb.add_assoc a0, ← fb.add_assoc a0 a1 a2]
    rw [hgrp, hlag0, hlag1, hlag2, fb.zero_mul, fb.zero_mul, fb.one_mul, fb.zero_add, fb.zero_add]
  · rfl


/-! ## Section 3: Theorem 3 -- Exact Group-Theoretic Core of Companion Space (Paper 7 Thm 2.2) -/

/-- A concrete bijection on `Ω` bundled with its two-sided inverse. -/
structure Bij (Ω : Type) where
  toFun     : Ω → Ω
  invFun    : Ω → Ω
  left_inv  : ∀ ω, invFun (toFun ω) = ω
  right_inv : ∀ ω, toFun (invFun ω) = ω

/-- `n`-fold function iteration `f^[n]`. -/
def iterFn {Ω : Type} : Nat → (Ω → Ω) → Ω → Ω
  | 0, _, ω => ω
  | n + 1, f, ω => f (iterFn n f ω)

private theorem iterFn_add {Ω : Type} (m n : Nat) (f : Ω → Ω) (ω : Ω) :
    iterFn (m + n) f ω = iterFn m f (iterFn n f ω) := by
  induction m with
  | zero =>
      rw [Nat.zero_add]; rfl
  | succ m ih =>
      rw [Nat.succ_add]; exact congrArg f ih

private theorem iterFn_conj_to {Ω : Type} (W : Bij Ω) (f : Ω → Ω) (n : Nat) (ω : Ω) :
    iterFn n (fun x => W.toFun (f (W.invFun x))) ω = W.toFun (iterFn n f (W.invFun ω)) := by
  induction n with
  | zero => simp [iterFn, W.right_inv]
  | succ n ih => simp only [iterFn, ih, W.left_inv]

private theorem iterFn_conj_inv {Ω : Type} (W : Bij Ω) (f : Ω → Ω) (n : Nat) (ω : Ω) :
    iterFn n (fun x => W.invFun (f (W.toFun x))) ω = W.invFun (iterFn n f (W.toFun ω)) := by
  induction n with
  | zero => simp [iterFn, W.left_inv]
  | succ n ih => simp only [iterFn, ih, W.right_inv]

/-- Boolean zero vector in `{0, 1}^b`. -/
def vecZero {b : Nat} : Fin b → Bool := fun _ => false

/-- Unit basis vector `e_i ∈ {0, 1}^b`. -/
def vecUnit {b : Nat} (i : Fin b) : Fin b → Bool := fun k => k == i

/-- Disjoint-support sum `e_i + e_j ∈ {0, 1}^b`. -/
def vecPair {b : Nat} (i j : Fin b) : Fin b → Bool := fun k => (k == i) || (k == j)

/-- Evaluate a positive word in the two generators `(h, l)` of `Γ_i = ⟨H_i, L_i⟩`.
    Because `H_i` and `L_i` have finite order (`ord i ≥ 1`), every element of `⟨H_i, L_i⟩`
    is represented by a positive word `w : List Bool`! -/
def evalGenWord {Ω : Type} (h l : Ω → Ω) : List Bool → Ω → Ω
  | [], ω => ω
  | true :: ws, ω => h (evalGenWord h l ws ω)
  | false :: ws, ω => l (evalGenWord h l ws ω)

private theorem comm_evalGenWord_left {Ω : Type} (f h l : Ω → Ω)
    (hfh : ∀ ω, f (h ω) = h (f ω))
    (hfl : ∀ ω, f (l ω) = l (f ω)) :
    ∀ (w : List Bool) (ω : Ω), f (evalGenWord h l w ω) = evalGenWord h l w (f ω)
  | [], _ => rfl
  | true :: ws, ω => by simp only [evalGenWord, hfh, comm_evalGenWord_left f h l hfh hfl ws ω]
  | false :: ws, ω => by simp only [evalGenWord, hfl, comm_evalGenWord_left f h l hfh hfl ws ω]

private theorem evalGenWord_comm {Ω : Type} (h1 l1 h2 l2 : Ω → Ω)
    (hh : ∀ ω, h1 (h2 ω) = h2 (h1 ω))
    (hl : ∀ ω, h1 (l2 ω) = l2 (h1 ω))
    (lh : ∀ ω, l1 (h2 ω) = h2 (l1 ω))
    (ll : ∀ ω, l1 (l2 ω) = l2 (l1 ω)) :
    ∀ (w1 w2 : List Bool) (ω : Ω),
      evalGenWord h1 l1 w1 (evalGenWord h2 l2 w2 ω) =
      evalGenWord h2 l2 w2 (evalGenWord h1 l1 w1 ω)
  | [], _, _ => rfl
  | true :: ws, w2, ω => by
      simp only [evalGenWord]
      rw [evalGenWord_comm h1 l1 h2 l2 hh hl lh ll ws w2 ω,
          comm_evalGenWord_left h1 h2 l2 hh hl w2]
  | false :: ws, w2, ω => by
      simp only [evalGenWord]
      rw [evalGenWord_comm h1 l1 h2 l2 hh hl lh ll ws w2 ω,
          comm_evalGenWord_left l1 h2 l2 lh ll w2]

/-- **Flagship Theorem 3 (`companion_commuting_subgroups_exact`):**
    Mechanizes the exact group-theoretic core of Paper 7 Theorem 2.2 (including its
    generalization to arbitrary mixed per-coordinate orders `ord : Fin b → Nat`!):
    Given ANY state space `Ω`, ANY `b ≥ 1`, ANY 2-call unconditional program
      `P2 ∘ Q(ε2, Y) ∘ P1 ∘ Q(ε1, Y) ∘ P0 = T(Y)`
    with `P2, P0` bijections, `Q(ε, 0) = id`, `T(0) = id`, disjoint-support additivity
    and commutativity of `Q`, disjoint-support additivity of `T`, and finite coordinate
    orders `Q(ε, e_i)^[ord i] = id` (`ord i ≥ 1`):
      (1) Normalization: `P2 ∘ P1 ∘ P0 = id`.
      (2) Conjugate factorization: `T(Y) = H(Y) ∘ L(Y)` for ALL `Y : Fin b → Bool`,
          where `H(Y) = P2 ∘ Q(ε2, Y) ∘ P2⁻¹` and `L(Y) = P0⁻¹ ∘ Q(ε1, Y) ∘ P0`.
      (3) Order inheritance: `H(e_i)^[ord i] = id` and `L(e_i)^[ord i] = id` for ALL `i`.
      (4) Exact cross-commutation: `H(e_j) ∘ L(e_i) = L(e_i) ∘ H(e_j)` for ALL `i ≠ j`.
      (5) Full subgroup commutativity: every element of `Γ_i = ⟨H(e_i), L(e_i)⟩` commutes
          with every element of `Γ_j = ⟨H(e_j), L(e_j)⟩` for ALL `i ≠ j`! -/
theorem companion_commuting_subgroups_exact
    {Ω : Type} (b : Nat) (_hb : b ≥ 1)
    (P0 P2 : Bij Ω) (P1 : Ω → Ω)
    (Q : Bool → (Fin b → Bool) → Ω → Ω) (ε1 ε2 : Bool)
    (T : (Fin b → Bool) → Ω → Ω)
    (ord : Fin b → Nat) (hord : ∀ i : Fin b, ord i ≥ 1)
    (hprog : ∀ (Y : Fin b → Bool) (ω : Ω),
      P2.toFun (Q ε2 Y (P1 (Q ε1 Y (P0.toFun ω)))) = T Y ω)
    (hQ0 : ∀ (ε : Bool) (ω : Ω), Q ε vecZero ω = ω)
    (hT0 : ∀ ω : Ω, T vecZero ω = ω)
    (hQ_disj : ∀ (ε : Bool) (i j : Fin b), i ≠ j → ∀ ω : Ω,
      Q ε (vecPair i j) ω = Q ε (vecUnit i) (Q ε (vecUnit j) ω))
    (hQ_comm : ∀ (ε : Bool) (i j : Fin b) (ω : Ω),
      Q ε (vecUnit i) (Q ε (vecUnit j) ω) = Q ε (vecUnit j) (Q ε (vecUnit i) ω))
    (hT_disj : ∀ (i j : Fin b), i ≠ j → ∀ ω : Ω,
      T (vecPair i j) ω = T (vecUnit i) (T (vecUnit j) ω))
    (hQ_ord : ∀ (ε : Bool) (i : Fin b) (ω : Ω),
      iterFn (ord i) (Q ε (vecUnit i)) ω = ω) :
    let H := fun (Y : Fin b → Bool) (ω : Ω) => P2.toFun (Q ε2 Y (P2.invFun ω))
    let L := fun (Y : Fin b → Bool) (ω : Ω) => P0.invFun (Q ε1 Y (P0.toFun ω))
    (∀ ω : Ω, P2.toFun (P1 (P0.toFun ω)) = ω) ∧
    (∀ (Y : Fin b → Bool) (ω : Ω), T Y ω = H Y (L Y ω)) ∧
    (∀ (i : Fin b) (ω : Ω),
      iterFn (ord i) (H (vecUnit i)) ω = ω ∧ iterFn (ord i) (L (vecUnit i)) ω = ω) ∧
    (∀ (i j : Fin b), i ≠ j → ∀ ω : Ω,
      H (vecUnit j) (L (vecUnit i) ω) = L (vecUnit i) (H (vecUnit j) ω)) ∧
    (∀ (i j : Fin b), i ≠ j → ∀ (wi wj : List Bool) (ω : Ω),
      evalGenWord (H (vecUnit i)) (L (vecUnit i)) wi
        (evalGenWord (H (vecUnit j)) (L (vecUnit j)) wj ω) =
      evalGenWord (H (vecUnit j)) (L (vecUnit j)) wj
        (evalGenWord (H (vecUnit i)) (L (vecUnit i)) wi ω)) := by
  intro H L
  -- (1) Normalization at Y = 0
  have hnorm : ∀ ω : Ω, P2.toFun (P1 (P0.toFun ω)) = ω := by
    intro ω
    have h0 := hprog vecZero ω
    rw [hQ0 ε1, hQ0 ε2, hT0] at h0
    exact h0
  have hP1 : ∀ x : Ω, P1 x = P2.invFun (P0.invFun x) := by
    intro x
    have h1 := congrArg P2.invFun (hnorm (P0.invFun x))
    rw [P2.left_inv, P0.right_inv] at h1
    exact h1
  -- (2) Conjugate factorization T(Y) = H(Y) ∘ L(Y)
  have hfac : ∀ (Y : Fin b → Bool) (ω : Ω), T Y ω = H Y (L Y ω) := by
    intro Y ω
    rw [← hprog Y ω, hP1]
  -- (3) Order inheritance for H(e_i) and L(e_i)
  have hH_ord : ∀ (i : Fin b) (ω : Ω), iterFn (ord i) (H (vecUnit i)) ω = ω := by
    intro i ω
    change iterFn (ord i) (fun x => P2.toFun (Q ε2 (vecUnit i) (P2.invFun x))) ω = ω
    rw [iterFn_conj_to P2 (Q ε2 (vecUnit i)) (ord i) ω, hQ_ord ε2 i, P2.right_inv]
  have hL_ord : ∀ (i : Fin b) (ω : Ω), iterFn (ord i) (L (vecUnit i)) ω = ω := by
    intro i ω
    change iterFn (ord i) (fun x => P0.invFun (Q ε1 (vecUnit i) (P0.toFun x))) ω = ω
    rw [iterFn_conj_inv P0 (Q ε1 (vecUnit i)) (ord i) ω, hQ_ord ε1 i, P0.left_inv]
  -- Inherited disjoint-support additivity and within-family commutativity
  have hH_disj : ∀ (i j : Fin b), i ≠ j → ∀ ω : Ω,
      H (vecPair i j) ω = H (vecUnit i) (H (vecUnit j) ω) := by
    intro i j hij ω
    show P2.toFun (Q ε2 (vecPair i j) (P2.invFun ω)) =
         P2.toFun (Q ε2 (vecUnit i) (P2.invFun (P2.toFun (Q ε2 (vecUnit j) (P2.invFun ω)))))
    rw [P2.left_inv, hQ_disj ε2 i j hij]
  have hL_disj : ∀ (i j : Fin b), i ≠ j → ∀ ω : Ω,
      L (vecPair i j) ω = L (vecUnit i) (L (vecUnit j) ω) := by
    intro i j hij ω
    show P0.invFun (Q ε1 (vecPair i j) (P0.toFun ω)) =
         P0.invFun (Q ε1 (vecUnit i) (P0.toFun (P0.invFun (Q ε1 (vecUnit j) (P0.toFun ω)))))
    rw [P0.right_inv, hQ_disj ε1 i j hij]
  have hH_comm : ∀ (i j : Fin b) (ω : Ω),
      H (vecUnit i) (H (vecUnit j) ω) = H (vecUnit j) (H (vecUnit i) ω) := by
    intro i j ω
    show P2.toFun (Q ε2 (vecUnit i) (P2.invFun (P2.toFun (Q ε2 (vecUnit j) (P2.invFun ω))))) =
         P2.toFun (Q ε2 (vecUnit j) (P2.invFun (P2.toFun (Q ε2 (vecUnit i) (P2.invFun ω)))))
    rw [P2.left_inv, P2.left_inv, hQ_comm ε2 i j]
  have hL_comm : ∀ (i j : Fin b) (ω : Ω),
      L (vecUnit i) (L (vecUnit j) ω) = L (vecUnit j) (L (vecUnit i) ω) := by
    intro i j ω
    show P0.invFun (Q ε1 (vecUnit i) (P0.toFun (P0.invFun (Q ε1 (vecUnit j) (P0.toFun ω))))) =
         P0.invFun (Q ε1 (vecUnit j) (P0.toFun (P0.invFun (Q ε1 (vecUnit i) (P0.toFun ω)))))
    rw [P0.right_inv, P0.right_inv, hQ_comm ε1 i j]
  -- (4) Exact cross-commutation H(e_j) ∘ L(e_i) = L(e_i) ∘ H(e_j) for all i ≠ j
  have hcross : ∀ (i j : Fin b), i ≠ j → ∀ ω : Ω,
      H (vecUnit j) (L (vecUnit i) ω) = L (vecUnit i) (H (vecUnit j) ω) := by
    intro i j hij ω
    have hL_step : ∀ x : Ω, L (vecUnit j) (iterFn (ord j - 1) (L (vecUnit j)) x) = x := by
      intro x
      have h1 : (ord j - 1) + 1 = ord j := Nat.sub_add_cancel (hord j)
      have h2 := hL_ord j x
      rw [← h1] at h2
      exact h2
    have hH_inj : ∀ x y : Ω, H (vecUnit i) x = H (vecUnit i) y → x = y := by
      intro x y hxy
      have h1 : (ord i - 1) + 1 = ord i := Nat.sub_add_cancel (hord i)
      have h2 := congrArg (iterFn (ord i - 1) (H (vecUnit i))) hxy
      have hstep : ∀ z : Ω, iterFn (ord i - 1) (H (vecUnit i)) (H (vecUnit i) z) = z := by
        intro z
        change iterFn (ord i - 1) (H (vecUnit i)) (iterFn 1 (H (vecUnit i)) z) = z
        rw [← iterFn_add, h1, hH_ord i z]
      rw [hstep x, hstep y] at h2
      exact h2
    let u := iterFn (ord j - 1) (L (vecUnit j)) ω
    have heq :
        H (vecUnit i) (H (vecUnit j) (L (vecUnit i) (L (vecUnit j) u))) =
        H (vecUnit i) (L (vecUnit i) (H (vecUnit j) (L (vecUnit j) u))) := by
      calc H (vecUnit i) (H (vecUnit j) (L (vecUnit i) (L (vecUnit j) u)))
          = H (vecPair i j) (L (vecPair i j) u) := by
              rw [hH_disj i j hij, hL_disj i j hij]
        _ = T (vecPair i j) u := (hfac (vecPair i j) u).symm
        _ = T (vecUnit i) (T (vecUnit j) u) := hT_disj i j hij u
        _ = H (vecUnit i) (L (vecUnit i) (H (vecUnit j) (L (vecUnit j) u))) := by
              rw [hfac (vecUnit i), hfac (vecUnit j)]
    have hcancel := hH_inj _ _ heq
    rw [hL_step ω] at hcancel
    exact hcancel
  -- (5) Full subgroup commutativity ⟨H_i, L_i⟩ commutes with ⟨H_j, L_j⟩ for i ≠ j
  refine ⟨hnorm, hfac, fun i ω => ⟨hH_ord i ω, hL_ord i ω⟩, hcross, ?_⟩
  intro i j hij wi wj ω
  exact evalGenWord_comm
    (H (vecUnit i)) (L (vecUnit i)) (H (vecUnit j)) (L (vecUnit j))
    (hH_comm i j)
    (hcross j i hij.symm)
    (fun x => (hcross i j hij x).symm)
    (hL_comm i j)
    wi wj ω


/-! ## Section 4: Theorem 4 -- Nested-Interval XOR, Two's-Complement Carry-Out, & CRT Telescoping -/

/-- Telescoping XOR sum of `2K + 1` threshold comparisons for CRT interval reconstruction:
      `⊕_{k=0}^{K} [V ≥ k*P + t] ⊕ ⊕_{k=1}^{K} [V ≥ k*P]`. -/
def threshXorSum (P t V : Nat) : Nat → Bool
  | 0 => decide (t ≤ V)
  | k + 1 =>
      xor (threshXorSum P t V k)
          (xor (decide ((k + 1) * P + t ≤ V)) (decide ((k + 1) * P ≤ V)))

private theorem threshXorSum_of_ge (P t V : Nat) (ht : t ≤ P) :
    ∀ k : Nat, (k + 1) * P ≤ V → threshXorSum P t V k = true
  | 0, h => by
      simp only [threshXorSum, decide_eq_true_iff]
      omega
  | k + 1, h => by
      have hstep : (k + 1 + 1) * P = (k + 1) * P + P := by rw [Nat.add_mul, Nat.one_mul]
      have hprev : (k + 1) * P ≤ V := by omega
      have ih := threshXorSum_of_ge P t V ht k hprev
      have h1 : (k + 1) * P + t ≤ V := by omega
      simp only [threshXorSum, ih, decide_eq_true h1, decide_eq_true hprev]
      rfl

/-- **Flagship Theorem 4 (`nested_threshold_xor_and_twos_complement_exact`):**
    Mechanizes Paper 7 Theorem 3.2 parametrically for ALL bit-widths `L ≥ 1` and moduli `P ≥ 1`:
      (a) Nested-Interval XOR Identity: for ALL `a ≤ b` and ALL `V : Nat`,
            `decide (a ≤ V ∧ V < b) = xor (decide (a ≤ V)) (decide (b ≤ V))`.
      (b) Exact Two's-Complement Carry-Out Identity: for ALL `L ≥ 1`, `B < 2^L`, `U + C < 2^L`,
            `(U + C + (2^L - 1 - B) + 1) / 2^L = if B ≤ U + C then 1 else 0`.
      (c) Multi-Interval CRT Telescoping XOR Identity: for ALL `P ≥ 1`, `K`, `t ≤ P`,
          and `V < (K + 1) * P`, `threshXorSum P t V K = decide (t ≤ V % P)`! -/
theorem nested_threshold_xor_and_twos_complement_exact :
    (∀ a b V : Nat, a ≤ b →
      decide (a ≤ V ∧ V < b) = xor (decide (a ≤ V)) (decide (b ≤ V))) ∧
    (∀ L U C B : Nat, L ≥ 1 → B < 2 ^ L → U + C < 2 ^ L →
      (U + C + (2 ^ L - 1 - B) + 1) / 2 ^ L = if B ≤ U + C then 1 else 0) ∧
    (∀ P K t V : Nat, P ≥ 1 → t ≤ P → V < (K + 1) * P →
      threshXorSum P t V K = decide (t ≤ V % P)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (a) Nested-Interval XOR Identity
    intro a b V hab
    by_cases h1 : a ≤ V <;> by_cases h2 : b ≤ V
    · simp [h1, h2]
    · have hboth : a ≤ V ∧ V < b := by omega
      simp [h1, h2, hboth]
    · exfalso; omega
    · simp [h1, h2]
  · -- (b) Exact Two's-Complement Carry-Out Identity
    intro L U C B hL hB hUC
    have hMpos : 0 < 2 ^ L := Nat.pow_pos (by omega)
    have hsum : U + C + (2 ^ L - 1 - B) + 1 = U + C + 2 ^ L - B := by omega
    rw [hsum]
    by_cases hge : B ≤ U + C
    · simp only [hge, ↓reduceIte]
      have hrew : U + C + 2 ^ L - B = (U + C - B) + 1 * 2 ^ L := by omega
      rw [hrew, Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    · simp only [hge, ↓reduceIte]
      exact Nat.div_eq_of_lt (by omega)
  · -- (c) Multi-Interval CRT Telescoping XOR Identity
    intro P K t V hP ht
    induction K with
    | zero =>
        intro hV
        have hVlt : V < P := by simpa [Nat.one_mul] using hV
        simp only [threshXorSum, Nat.mod_eq_of_lt hVlt]
    | succ k ih =>
        intro hV
        by_cases hlo : V < (k + 1) * P
        · have hnot1 : ¬ ((k + 1) * P + t ≤ V) := by omega
          have hnot2 : ¬ ((k + 1) * P ≤ V) := by omega
          simp only [threshXorSum, decide_eq_false hnot1, decide_eq_false hnot2,
            Bool.xor_false, ih hlo]
        · have hge : (k + 1) * P ≤ V := by omega
          have hhi : V < (k + 1) * P + P := by
            have : (k + 1 + 1) * P = (k + 1) * P + P := by rw [Nat.add_mul, Nat.one_mul]
            omega
          have hprev := threshXorSum_of_ge P t V ht k hge
          simp only [threshXorSum, hprev, decide_eq_true hge]
          have hxor : ∀ b : Bool, xor true (xor b true) = b := by
            intro b; cases b <;> rfl
          rw [hxor]
          have hmod : V % P = V - (k + 1) * P := by
            have hrew : (V - (k + 1) * P) + (k + 1) * P = V := by omega
            have h1 : ((V - (k + 1) * P) + (k + 1) * P) % P = V - (k + 1) * P := by
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            rw [hrew] at h1
            exact h1
          rw [hmod]
          by_cases hcmp : (k + 1) * P + t ≤ V
          · have hcmp' : t ≤ V - (k + 1) * P := by omega
            simp [hcmp, hcmp']
          · have hcmp' : ¬ (t ≤ V - (k + 1) * P) := by omega
            simp [hcmp, hcmp']


/-! ## Section 5: Theorem 5 -- Self-Contained Fermat/Wilson Homogenized Degree Extraction -/

/-- Primality predicate on `Nat`: `p ≥ 2` and no strict nontrivial divisor `1 < d < p`. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, 1 < d → d < p → p % d ≠ 0

/-- Finite sum `∑_{i=0}^{n-1} f i`. -/
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

/-- Binomial coefficient via Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Evaluate polynomial `Q(x) = ∑_{d=0}^{p-1} c_d * x^d`. -/
def evalPoly (p : Nat) (c : Nat → Nat) (x : Nat) : Nat :=
  sumNat p (fun d => c d * x ^ d)

/-- Evaluate homogenized polynomial `H_Q(u, t) = ∑_{d=0}^{p-1} c_d * u^d * t^(p - 1 - d)`. -/
def evalHomPoly (p : Nat) (c : Nat → Nat) (u t : Nat) : Nat :=
  sumNat p (fun d => c d * u ^ d * t ^ (p - 1 - d))

/-! ### 5.1 Basic `sumNat` and `choose` Combinatorics -/

private theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumNat]
      rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumNat_congr_mod {n m : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i % m = g i % m) :
    sumNat n f % m = sumNat n g % m := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumNat]
      rw [Nat.add_mod, ih (fun i hi => h i (by omega)), h n (by omega), ← Nat.add_mod]

private theorem sumNat_mod_zero {n m : Nat} {f : Nat → Nat}
    (h : ∀ i, i < n → f i % m = 0) :
    sumNat n f % m = 0 := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
      simp only [sumNat]
      rw [Nat.add_mod, ih (fun i hi => h i (by omega)), h n (by omega), Nat.add_zero, Nat.zero_mod]

private theorem sumNat_const (n c : Nat) : sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
      simp only [sumNat, ih, Nat.add_mul, Nat.one_mul]

private theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumNat, ih]; omega

private theorem sumNat_mul_left (c n : Nat) (f : Nat → Nat) :
    c * sumNat n f = sumNat n (fun i => c * f i) := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
      simp only [sumNat, Nat.mul_add, ih]

private theorem sumNat_mul_right (n c : Nat) (f : Nat → Nat) :
    sumNat n f * c = sumNat n (fun i => f i * c) := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
      simp only [sumNat, Nat.add_mul, ih]

private theorem sumNat_swap (n m : Nat) (f : Nat → Nat → Nat) :
    sumNat n (fun i => sumNat m (fun j => f i j)) =
    sumNat m (fun j => sumNat n (fun i => f i j)) := by
  induction n with
  | zero =>
      simp only [sumNat]
      induction m with
      | zero => rfl
      | succ m ihm => simp only [sumNat, ← ihm, Nat.add_zero]
  | succ n ih =>
      simp only [sumNat, ih, sumNat_add]

private theorem sumNat_shift_zero (n : Nat) (f : Nat → Nat) :
    sumNat (n + 1) f = f 0 + sumNat n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
      change sumNat (n + 1) f + f (n + 1) = f 0 + (sumNat n (fun i => f (i + 1)) + f (n + 1))
      rw [ih]; omega

private theorem sumNat_succ_shift (n : Nat) (f : Nat → Nat) :
    sumNat n (fun i => f (i + 1)) + f 0 = sumNat n f + f n := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
      simp only [sumNat]; omega

private theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => omega
      | succ k => rfl
  | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
          change choose n k + choose n (k + 1) = 0
          rw [ih (k := k) (by omega), ih (k := k + 1) (by omega)]

private theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change choose n n + choose n (n + 1) = 1
      rw [ih, choose_eq_zero_of_lt (by omega)]

private theorem choose_one_right (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change choose n 0 + choose n 1 = n + 1
      rw [ih]; simp [choose]; omega

private theorem choose_succ_self (n : Nat) : choose (n + 1) n = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change choose (n + 1) n + choose (n + 1) (n + 1) = n + 1 + 1
      rw [ih, choose_self]

private theorem succ_mul_choose_succ (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => rfl
      | succ k => simp [choose]
  | succ n ih =>
      cases k with
      | zero =>
          simp only [choose, Nat.mul_one]
          rw [choose_one_right]; omega
      | succ k =>
          have h1 := ih k
          have h2 := ih (k + 1)
          have hstep : choose (n + 2) (k + 2) = choose (n + 1) (k + 1) + choose (n + 1) (k + 2) := rfl
          rw [hstep, Nat.mul_add]
          have hsplit : (k + 1 + 1) * choose (n + 1) (k + 1) =
              (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          rw [hsplit, h1, h2]
          have hrec : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
          have hcomb : (n + 1) * choose n k + choose (n + 1) (k + 1) + (n + 1) * choose n (k + 1) =
              (n + 1) * (choose n k + choose n (k + 1)) + choose (n + 1) (k + 1) := by
            rw [Nat.mul_add]; omega
          rw [hcomb, ← hrec, Nat.add_mul (n + 1) 1, Nat.one_mul]

/-- Pure `Nat` Binomial Theorem: `(a + b)^n = ∑_{k=0}^{n} choose n k * a^k * b^(n - k)`. -/
private theorem binom_thm (a b n : Nat) :
    (a + b) ^ n = sumNat (n + 1) (fun k => choose n k * a ^ k * b ^ (n - k)) := by
  induction n with
  | zero => simp [sumNat, choose]
  | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_add, ih, sumNat_mul_right, sumNat_mul_right]
      rw [sumNat_shift_zero (n + 1)]
      have hterm0 : choose (n + 1) 0 * a ^ 0 * b ^ (n + 1 - 0) =
          choose n 0 * a ^ 0 * b ^ (n - 0) * b := by
        simp [choose, Nat.pow_succ]
      have hsplit :
          sumNat (n + 1) (fun k => choose (n + 1) (k + 1) * a ^ (k + 1) * b ^ (n + 1 - (k + 1))) =
          sumNat (n + 1) (fun k => choose n k * a ^ k * b ^ (n - k) * a) +
          sumNat n (fun k => choose n (k + 1) * a ^ (k + 1) * b ^ (n - (k + 1)) * b) := by
        have hstep :
            sumNat (n + 1) (fun k => choose (n + 1) (k + 1) * a ^ (k + 1) * b ^ (n + 1 - (k + 1))) =
            sumNat (n + 1) (fun k => choose n k * a ^ k * b ^ (n - k) * a +
                                     choose n (k + 1) * a ^ (k + 1) * b ^ (n - k)) := by
          apply sumNat_congr
          intro k _
          have hsub : n + 1 - (k + 1) = n - k := by omega
          rw [hsub]
          change (choose n k + choose n (k + 1)) * a ^ (k + 1) * b ^ (n - k) = _
          rw [Nat.add_mul, Nat.add_mul]
          congr 1
          rw [Nat.pow_succ, ← Nat.mul_assoc (choose n k) (a ^ k) a,
              Nat.mul_right_comm (choose n k * a ^ k) a (b ^ (n - k))]
        rw [hstep, sumNat_add]
        congr 1
        simp only [sumNat, choose_eq_zero_of_lt (show n < n + 1 by omega), Nat.zero_mul, Nat.add_zero]
        apply sumNat_congr
        intro k hk
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub, Nat.pow_succ b (n - (k + 1)), ← Nat.mul_assoc]
      rw [hsplit, hterm0]
      have hB : choose n 0 * a ^ 0 * b ^ (n - 0) * b +
                sumNat n (fun k => choose n (k + 1) * a ^ (k + 1) * b ^ (n - (k + 1)) * b) =
                sumNat (n + 1) (fun k => choose n k * a ^ k * b ^ (n - k) * b) :=
        (sumNat_shift_zero n (fun k => choose n k * a ^ k * b ^ (n - k) * b)).symm
      omega

/-! ### 5.2 Self-Contained Extended-GCD, Euclid's Lemma, Fermat's Little Theorem, & Power Sums -/

private def extGcd : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
      let res := extGcd (b % (a + 1)) (a + 1)
      (res.2 - ((b / (a + 1) : Nat) : Int) * res.1, res.1)
termination_by a _ => a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

private theorem extGcd_spec (a b : Nat) :
    (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 = (Nat.gcd a b : Int) := by
  match a with
  | 0 => simp [extGcd, Nat.gcd_zero_left]
  | a + 1 =>
      have hih := extGcd_spec (b % (a + 1)) (a + 1)
      rw [Nat.gcd_rec]
      simp only [extGcd]
      have hdm : ((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int) + ((b % (a + 1) : Nat) : Int) = (b : Int) := by
        have h := Nat.div_add_mod b (a + 1)
        omega
      let s := (extGcd (b % (a + 1)) (a + 1)).1
      let t := (extGcd (b % (a + 1)) (a + 1)).2
      have hlin : ((a + 1 : Nat) : Int) * (t - ((b / (a + 1) : Nat) : Int) * s) + (b : Int) * s =
                  ((b % (a + 1) : Nat) : Int) * s + ((a + 1 : Nat) : Int) * t := by
        rw [Int.mul_sub, ← Int.mul_assoc]
        have hsub : (b : Int) * s - ((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int) * s =
                    ((b % (a + 1) : Nat) : Int) * s := by
          rw [← Int.sub_mul]; congr 1; omega
        omega
      exact hlin.trans hih
termination_by a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

private theorem prime_mod_inv {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    ∃ u : Nat, a * u % p = 1 := by
  have hp2 : p ≥ 2 := hp.1
  have hg1 : Nat.gcd a p = 1 := by
    let g := Nat.gcd a p
    have hg_div_p : p % g = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a p)
    have hg_div_a : a % g = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a p)
    have hg_le : g ≤ p := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right a p)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a (by omega)
    by_cases hg_eq : g = p
    · exfalso; rw [hg_eq] at hg_div_a; exact ha hg_div_a
    · by_cases hg_gt1 : 1 < g
      · exfalso; exact hp.2 g hg_gt1 (by omega) hg_div_p
      · omega
  have hbez := extGcd_spec a p
  rw [hg1] at hbez
  let x : Int := (extGcd a p).1
  let y : Int := (extGcd a p).2
  let uInt : Int := x % (p : Int)
  have hu_nonneg : 0 ≤ uInt := Int.emod_nonneg x (by omega)
  refine ⟨uInt.toNat, ?_⟩
  have hu_eq : (uInt.toNat : Int) = uInt := Int.toNat_of_nonneg hu_nonneg
  have hmod : ((a * uInt.toNat : Nat) : Int) % (p : Int) = (1 : Int) := by
    rw [Int.natCast_mul, hu_eq]
    have h1 : ((a : Int) * (x % (p : Int))) % (p : Int) = ((a : Int) * x) % (p : Int) := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1]
    have h2 : (a : Int) * x = 1 + (p : Int) * (-y) := by
      have hbez' : (a : Int) * x + (p : Int) * y = 1 := hbez
      rw [Int.mul_neg]; omega
    rw [h2, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hcast : (((a * uInt.toNat) % p : Nat) : Int) = ((a * uInt.toNat : Nat) : Int) % (p : Int) :=
    Int.natCast_emod (a * uInt.toNat) p
  omega

private theorem prime_mul_mod_zero {p a b : Nat} (hp : IsPrime p)
    (hab : (a * b) % p = 0) (ha : a % p ≠ 0) : b % p = 0 := by
  obtain ⟨u, hu⟩ := prime_mod_inv hp ha
  calc b % p = (1 * b) % p := by rw [Nat.one_mul]
    _ = ((a * u % p) * b) % p := by rw [hu]
    _ = ((a * u) * b) % p := by rw [Nat.mul_mod (a * u % p), Nat.mod_mod, ← Nat.mul_mod]
    _ = (u * (a * b)) % p := by rw [Nat.mul_comm a u, Nat.mul_assoc]
    _ = (u % p * ((a * b) % p)) % p := Nat.mul_mod u (a * b) p
    _ = 0 := by rw [hab, Nat.mul_zero, Nat.zero_mod]

private theorem choose_prime_mod_zero {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    choose p k % p = 0 := by
  have hp2 := hp.1
  have hmul : k * choose p k = p * choose (p - 1) (k - 1) := by
    have h1 : (p - 1) + 1 = p := by omega
    have h2 : (k - 1) + 1 = k := by omega
    have h := succ_mul_choose_succ (p - 1) (k - 1)
    rw [h1, h2] at h
    exact h
  have hdiv : (k * choose p k) % p = 0 := by
    rw [hmul, Nat.mul_mod_right]
  have hk_ne : k % p ≠ 0 := by rw [Nat.mod_eq_of_lt hkp]; omega
  exact prime_mul_mod_zero hp hdiv hk_ne

private theorem pow_prime_mod {p : Nat} (hp : IsPrime p) :
    ∀ a : Nat, a ^ p % p = a % p := by
  have hp2 := hp.1
  intro a
  induction a with
  | zero =>
      have hp1 : p = (p - 1) + 1 := by omega
      rw [hp1, Nat.pow_succ, Nat.mul_zero]
  | succ a ih =>
      have hbin := binom_thm a 1 p
      have h1 : (a + 1) ^ p = sumNat (p + 1) (fun k => choose p k * a ^ k) := by
        rw [hbin]
        apply sumNat_congr
        intro k _
        rw [Nat.one_pow, Nat.mul_one]
      have hsplit : sumNat (p + 1) (fun k => choose p k * a ^ k) =
          1 + sumNat (p - 1) (fun j => choose p (j + 1) * a ^ (j + 1)) + a ^ p := by
        have htop : sumNat (p + 1) (fun k => choose p k * a ^ k) =
            sumNat p (fun k => choose p k * a ^ k) + a ^ p := by
          simp only [sumNat, choose_self, Nat.one_mul]
        have hfront : sumNat p (fun k => choose p k * a ^ k) =
            1 + sumNat (p - 1) (fun j => choose p (j + 1) * a ^ (j + 1)) := by
          have hp1 : (p - 1) + 1 = p := by omega
          have hs := sumNat_shift_zero (p - 1) (fun k => choose p k * a ^ k)
          rw [hp1] at hs
          simpa only [choose, Nat.pow_zero, Nat.mul_one] using hs
        rw [htop, hfront]
      have hmid : sumNat (p - 1) (fun j => choose p (j + 1) * a ^ (j + 1)) % p = 0 := by
        apply sumNat_mod_zero
        intro j hj
        rw [Nat.mul_mod, choose_prime_mod_zero hp (by omega) (by omega), Nat.zero_mul, Nat.zero_mod]
      rw [h1, hsplit, Nat.add_mod, Nat.add_mod 1, hmid, Nat.add_zero, Nat.mod_mod, ih,
          ← Nat.add_mod, Nat.add_comm]

private theorem fermat_indicator {p : Nat} (hp : IsPrime p) (a : Nat) :
    (a % p = 0 → a ^ (p - 1) % p = 0) ∧ (a % p ≠ 0 → a ^ (p - 1) % p = 1) := by
  have hp2 := hp.1
  constructor
  · intro ha0
    have h1 : p - 1 = (p - 2) + 1 := by omega
    rw [h1, Nat.pow_succ, Nat.mul_mod, ha0, Nat.mul_zero, Nat.zero_mod]
  · intro hane
    obtain ⟨u, hu⟩ := prime_mod_inv hp hane
    have hpow : a * a ^ (p - 1) = a ^ p := by
      have h1 : (p - 1) + 1 = p := by omega
      have h2 : a ^ ((p - 1) + 1) = a * a ^ (p - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h1] at h2
      exact h2.symm
    calc a ^ (p - 1) % p
        = (1 * a ^ (p - 1)) % p := by rw [Nat.one_mul]
      _ = ((a * u % p) * a ^ (p - 1)) % p := by rw [hu]
      _ = ((a * u) * a ^ (p - 1)) % p := by
            rw [Nat.mul_mod (a * u % p), Nat.mod_mod, ← Nat.mul_mod]
      _ = (u * (a * a ^ (p - 1))) % p := by rw [Nat.mul_comm a u, Nat.mul_assoc]
      _ = (u % p * (a ^ p % p)) % p := by rw [hpow, Nat.mul_mod]
      _ = (u % p * (a % p)) % p := by rw [pow_prime_mod hp a]
      _ = (a * u) % p := by rw [← Nat.mul_mod, Nat.mul_comm]
      _ = 1 := hu

/-- Power-Sum Vanishing Lemma (ZERO primitive roots!):
    For EVERY prime `p ≥ 2` and EVERY `k < p - 1`, `∑_{i=0}^{p-1} i^k ≡ 0 (mod p)`. -/
private theorem pow_sum_lt_prime {p : Nat} (hp : IsPrime p) :
    ∀ k : Nat, k < p - 1 → sumNat p (fun i => i ^ k) % p = 0 := by
  have hp2 := hp.1
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro hlt
      let S := fun m => sumNat p (fun i => i ^ m)
      have htele : sumNat p (fun i => (i + 1) ^ (k + 1)) = S (k + 1) + p ^ (k + 1) := by
        have h := sumNat_succ_shift p (fun i => i ^ (k + 1))
        have h0 : (0 : Nat) ^ (k + 1) = 0 := by rw [Nat.pow_succ, Nat.mul_zero]
        rw [h0, Nat.add_zero] at h
        exact h
      have hexp : sumNat p (fun i => (i + 1) ^ (k + 1)) =
          sumNat k (fun j => choose (k + 1) j * S j) + (k + 1) * S k + S (k + 1) := by
        have hpt : ∀ i : Nat, (i + 1) ^ (k + 1) =
            sumNat k (fun j => choose (k + 1) j * i ^ j) +
            (k + 1) * i ^ k + i ^ (k + 1) := by
          intro i
          rw [binom_thm i 1 (k + 1)]
          simp only [sumNat, Nat.one_pow, Nat.mul_one, choose_self, choose_succ_self, Nat.one_mul]
        rw [sumNat_congr (fun i _ => hpt i), sumNat_add, sumNat_add, sumNat_swap]
        congr 1
        · congr 1
          · apply sumNat_congr; intro j _; exact (sumNat_mul_left (choose (k + 1) j) p _).symm
          · exact (sumNat_mul_left (k + 1) p _).symm
      have heq : p ^ (k + 1) = sumNat k (fun j => choose (k + 1) j * S j) + (k + 1) * S k := by
        omega
      have hp_zero : p ^ (k + 1) % p = 0 := by
        rw [Nat.pow_succ, Nat.mul_mod_left]
      have hlow_zero : sumNat k (fun j => choose (k + 1) j * S j) % p = 0 := by
        apply sumNat_mod_zero
        intro j hj
        rw [Nat.mul_mod, ih j hj (by omega), Nat.mul_zero, Nat.zero_mod]
      have hprod_zero : ((k + 1) * S k) % p = 0 := by
        have h1 : (sumNat k (fun j => choose (k + 1) j * S j) + (k + 1) * S k) % p = 0 := by
          rw [← heq]; exact hp_zero
        rw [Nat.add_mod, hlow_zero, Nat.zero_add, Nat.mod_mod] at h1
        exact h1
      have hk_ne : (k + 1) % p ≠ 0 := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact prime_mul_mod_zero hp hprod_zero hk_ne

/-- Wilson / Fermat Top-Degree Power Sum: for EVERY prime `p ≥ 2`, `∑_{i=0}^{p-1} i^(p-1) ≡ p - 1 (mod p)`. -/
private theorem pow_sum_top_prime {p : Nat} (hp : IsPrime p) :
    sumNat p (fun i => i ^ (p - 1)) % p = p - 1 := by
  have hp2 := hp.1
  have hsh : sumNat p (fun i => i ^ (p - 1)) =
      0 ^ (p - 1) + sumNat (p - 1) (fun j => (j + 1) ^ (p - 1)) := by
    have hp1 : (p - 1) + 1 = p := by omega
    have hs := sumNat_shift_zero (p - 1) (fun i => i ^ (p - 1))
    rw [hp1] at hs
    exact hs
  rw [hsh]
  have h0 : (0 : Nat) ^ (p - 1) = 0 := by
    have : p - 1 = (p - 2) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_zero]
  rw [h0, Nat.zero_add]
  have hcongr : sumNat (p - 1) (fun j => (j + 1) ^ (p - 1)) % p =
      sumNat (p - 1) (fun _ => 1) % p := by
    apply sumNat_congr_mod
    intro j hj
    have hne : (j + 1) % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [(fermat_indicator hp (j + 1)).2 hne, Nat.mod_eq_of_lt (by omega)]
  rw [hcongr, sumNat_const, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]

private theorem mul_mod_congr_right {a b c m : Nat} (h : b % m = c % m) :
    (a * b) % m = (a * c) % m := by
  rw [Nat.mul_mod a b, h, ← Nat.mul_mod a c]

/-- Master 1-shift monomial extraction lemma over `Fin p`:
    - If `d + m < p - 1`, `∑_{i<p} (U + i*W)^d * i^m ≡ 0 (mod p)`.
    - If `d + m = p - 1`, `∑_{i<p} (U + i*W)^d * i^m ≡ (p - 1) * W^d (mod p)`. -/
private theorem shift_monomial_sum_mod {p d m U W : Nat} (hp : IsPrime p)
    (hdm : d + m ≤ p - 1) :
    sumNat p (fun i => (U + i * W) ^ d * i ^ m) % p =
      if d + m = p - 1 then ((p - 1) * W ^ d) % p else 0 := by
  have hp2 := hp.1
  have hexp :
      sumNat p (fun i => (U + i * W) ^ d * i ^ m) =
      sumNat (d + 1) (fun j => choose d j * U ^ (d - j) * W ^ j * sumNat p (fun i => i ^ (j + m))) := by
    have hpt : ∀ i : Nat,
        (U + i * W) ^ d * i ^ m =
        sumNat (d + 1) (fun j => choose d j * U ^ (d - j) * W ^ j * i ^ (j + m)) := by
      intro i
      rw [Nat.add_comm U (i * W), binom_thm (i * W) U d, sumNat_mul_right]
      apply sumNat_congr
      intro j _
      rw [Nat.mul_pow, Nat.pow_add]
      calc choose d j * (i ^ j * W ^ j) * U ^ (d - j) * i ^ m
          = choose d j * ((i ^ j * W ^ j) * U ^ (d - j) * i ^ m) := by
              rw [Nat.mul_assoc (choose d j), Nat.mul_assoc (choose d j)]
        _ = choose d j * (U ^ (d - j) * W ^ j * (i ^ j * i ^ m)) := by
              congr 1
              rw [Nat.mul_comm (i ^ j) (W ^ j), Nat.mul_assoc (W ^ j) (i ^ j),
                  Nat.mul_comm (i ^ j) (U ^ (d - j)), ← Nat.mul_assoc (W ^ j),
                  Nat.mul_comm (W ^ j) (U ^ (d - j)), Nat.mul_assoc (U ^ (d - j) * W ^ j)]
        _ = choose d j * U ^ (d - j) * W ^ j * (i ^ j * i ^ m) := by
              rw [← Nat.mul_assoc (choose d j), ← Nat.mul_assoc (choose d j)]
    rw [sumNat_congr (fun i _ => hpt i), sumNat_swap]
    apply sumNat_congr
    intro j _
    exact (sumNat_mul_left _ p _).symm
  rw [hexp]
  by_cases htop : d + m = p - 1
  · simp only [htop, ↓reduceIte]
    simp only [sumNat, choose_self, Nat.sub_self, Nat.pow_zero, Nat.one_mul, htop]
    have hlow : sumNat d (fun j => choose d j * U ^ (d - j) * W ^ j * sumNat p (fun i => i ^ (j + m))) % p = 0 := by
      apply sumNat_mod_zero
      intro j hj
      rw [Nat.mul_mod, pow_sum_lt_prime hp (j + m) (by omega), Nat.mul_zero, Nat.zero_mod]
    rw [Nat.add_mod, hlow, Nat.zero_add, Nat.mod_mod]
    have htop' : sumNat p (fun i => i ^ (p - 1)) % p = (p - 1) % p := by
      rw [pow_sum_top_prime hp, Nat.mod_eq_of_lt (by omega)]
    rw [mul_mod_congr_right htop', Nat.mul_comm]
  · simp only [htop, ↓reduceIte]
    apply sumNat_mod_zero
    intro j hj
    rw [Nat.mul_mod, pow_sum_lt_prime hp (j + m) (by omega), Nat.mul_zero, Nat.zero_mod]

/-- **Flagship Theorem 5 (`wilson_homogenized_degree_extraction`):**
    Self-contained pure Lean 4 proof for EVERY prime `p ≥ 2` (`IsPrime p`):
      (1) **Fermat / Wilson Indicator Identity:**
            `a % p = 0 → a^(p-1) % p = 0` AND `a % p ≠ 0 → a^(p-1) % p = 1`.
      (2) **Finite-Field Power-Sum Vanishing & Top-Degree Identity:**
            `∀ k < p - 1, (∑_{i<p} i^k) % p = 0` AND `(∑_{i<p} i^(p-1)) % p = p - 1`.
      (3) **1-Shift Leading-Coefficient Extraction (Unhomogenized `Q(U + i*W)`):**
            For ANY polynomial `Q(x) = ∑_{d<p} c_d x^d` and ANY `U, W : Nat`,
              `(∑_{i<p} Q(U + i*W)) % p = ((p - 1) * c(p - 1) * W^(p - 1)) % p`
              `= if W % p = 0 then 0 else ((p - 1) * c(p - 1)) % p`.
      (4) **Full 1-Shift Wilson Homogenized Telescoping (`H_Q(U + i*W, i)` + Exact Restoration):**
            For ANY polynomial `Q(x) = ∑_{d<p} c_d x^d` and ANY `U, W : Nat`,
              `(∑_{i<p} H_Q(U + i*W, i)) % p = ((p - 1) * Q(W)) % p`,
              `((p - 1) * ∑_{i<p} H_Q(U + i*W, i)) % p = Q(W) % p` (ZERO scaling!), AND
              `(U + p * W) % p = U % p` (exact `p`-shift restoration)! -/
theorem wilson_homogenized_degree_extraction (p : Nat) (hp : IsPrime p) :
    (∀ a : Nat,
      (a % p = 0 → a ^ (p - 1) % p = 0) ∧
      (a % p ≠ 0 → a ^ (p - 1) % p = 1)) ∧
    ((∀ k : Nat, k < p - 1 → sumNat p (fun i => i ^ k) % p = 0) ∧
     sumNat p (fun i => i ^ (p - 1)) % p = p - 1) ∧
    (∀ (c : Nat → Nat) (U W : Nat),
      sumNat p (fun i => evalPoly p c (U + i * W)) % p =
        ((p - 1) * c (p - 1) * W ^ (p - 1)) % p ∧
      sumNat p (fun i => evalPoly p c (U + i * W)) % p =
        if W % p = 0 then 0 else ((p - 1) * c (p - 1)) % p) ∧
    (∀ (c : Nat → Nat) (U W : Nat),
      sumNat p (fun i => evalHomPoly p c (U + i * W) i) % p =
        ((p - 1) * evalPoly p c W) % p ∧
      ((p - 1) * sumNat p (fun i => evalHomPoly p c (U + i * W) i)) % p =
        evalPoly p c W % p ∧
      (U + p * W) % p = U % p) := by
  have hp2 := hp.1
  have hneg1_sq : ((p - 1) * (p - 1)) % p = 1 := by
    have h : (p - 1) * (p - 1) = 1 + (p - 2) * p := by
      have hsq : p * p = (p - 1) * (p - 1) + (p - 1) + (p - 1) + 1 := by
        have h1 : (p - 1) + 1 = p := by omega
        calc p * p = ((p - 1) + 1) * ((p - 1) + 1) := by rw [h1]
          _ = (p - 1) * (p - 1) + (p - 1) + (p - 1) + 1 := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      have h2 : (p - 2) * p + 2 * p = p * p := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    rw [h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun a => fermat_indicator hp a,
          ⟨fun k hk => pow_sum_lt_prime hp k hk, pow_sum_top_prime hp⟩,
          ?_, ?_⟩
  · -- (3) Unhomogenized 1-shift leading-coefficient extraction
    intro c U W
    have hsum :
        sumNat p (fun i => evalPoly p c (U + i * W)) % p =
        ((p - 1) * c (p - 1) * W ^ (p - 1)) % p := by
      unfold evalPoly
      rw [sumNat_swap]
      have hsplit : sumNat p (fun d => sumNat p (fun i => c d * (U + i * W) ^ d)) =
          sumNat (p - 1) (fun d => sumNat p (fun i => c d * (U + i * W) ^ d)) +
          sumNat p (fun i => c (p - 1) * (U + i * W) ^ (p - 1)) := by
        have hp1 : (p - 1) + 1 = p := by omega
        have hs : sumNat ((p - 1) + 1) (fun d => sumNat p (fun i => c d * (U + i * W) ^ d)) =
            sumNat (p - 1) (fun d => sumNat p (fun i => c d * (U + i * W) ^ d)) +
            sumNat p (fun i => c (p - 1) * (U + i * W) ^ (p - 1)) := rfl
        rw [hp1] at hs
        exact hs
      rw [hsplit]
      have hlow : sumNat (p - 1) (fun d => sumNat p (fun i => c d * (U + i * W) ^ d)) % p = 0 := by
        apply sumNat_mod_zero
        intro d hd
        rw [← sumNat_mul_left]
        have hmono := shift_monomial_sum_mod (d := d) (m := 0) (U := U) (W := W) hp (by omega)
        have hne : ¬ (d + 0 = p - 1) := by omega
        simp only [hne, ↓reduceIte] at hmono
        have hclean : sumNat p (fun i => (U + i * W) ^ d) =
            sumNat p (fun i => (U + i * W) ^ d * i ^ 0) := by
          apply sumNat_congr; intro i _; simp
        rw [Nat.mul_mod, hclean, hmono, Nat.mul_zero, Nat.zero_mod]
      rw [Nat.add_mod, hlow, Nat.zero_add, Nat.mod_mod, ← sumNat_mul_left]
      have hmono := shift_monomial_sum_mod (d := p - 1) (m := 0) (U := U) (W := W) hp (by omega)
      have heq : p - 1 + 0 = p - 1 := Nat.add_zero _
      simp only [heq, ↓reduceIte] at hmono
      have hclean : sumNat p (fun i => (U + i * W) ^ (p - 1)) =
          sumNat p (fun i => (U + i * W) ^ (p - 1) * i ^ 0) := by
        apply sumNat_congr; intro i _; simp
      rw [hclean, mul_mod_congr_right hmono, ← Nat.mul_assoc, Nat.mul_comm (c (p - 1)) (p - 1)]
    refine ⟨hsum, ?_⟩
    rw [hsum]
    by_cases hW : W % p = 0
    · simp only [hW, ↓reduceIte]
      rw [Nat.mul_mod, (fermat_indicator hp W).1 hW, Nat.mul_zero, Nat.zero_mod]
    · simp only [hW, ↓reduceIte]
      rw [Nat.mul_mod, (fermat_indicator hp W).2 hW, Nat.mul_one, Nat.mod_mod]
  · -- (4) Full 1-shift Wilson Homogenized Telescoping + exact p-shift restoration
    intro c U W
    have hhom :
        sumNat p (fun i => evalHomPoly p c (U + i * W) i) % p =
        ((p - 1) * evalPoly p c W) % p := by
      unfold evalHomPoly evalPoly
      rw [sumNat_swap, sumNat_mul_left]
      apply sumNat_congr_mod
      intro d hd
      have hpull : sumNat p (fun i => c d * (U + i * W) ^ d * i ^ (p - 1 - d)) =
          c d * sumNat p (fun i => (U + i * W) ^ d * i ^ (p - 1 - d)) := by
        rw [sumNat_mul_left]
        apply sumNat_congr; intro i _; rw [Nat.mul_assoc]
      rw [hpull]
      have hmono := shift_monomial_sum_mod (d := d) (m := p - 1 - d) (U := U) (W := W) hp (by omega)
      have heq : d + (p - 1 - d) = p - 1 := by omega
      simp only [heq, ↓reduceIte] at hmono
      rw [mul_mod_congr_right hmono, ← Nat.mul_assoc, Nat.mul_comm (c d) (p - 1), Nat.mul_assoc]
    refine ⟨hhom, ?_, ?_⟩
    · rw [mul_mod_congr_right hhom, ← Nat.mul_assoc,
          Nat.mul_mod ((p - 1) * (p - 1)), hneg1_sq, Nat.one_mul, Nat.mod_mod]
    · rw [Nat.mul_comm p W, Nat.add_mul_mod_self_right]

end UnifiedConverterAndCompanion

#print axioms UnifiedConverterAndCompanion.unified_5line_coloring_converter_exact
#print axioms UnifiedConverterAndCompanion.shiftBwd_eq_negSrc_shiftFwd_negSrc
#print axioms UnifiedConverterAndCompanion.homogenized_deg2_6call_gate_exact
#print axioms UnifiedConverterAndCompanion.companion_commuting_subgroups_exact
#print axioms UnifiedConverterAndCompanion.nested_threshold_xor_and_twos_complement_exact
#print axioms UnifiedConverterAndCompanion.wilson_homogenized_degree_extraction
