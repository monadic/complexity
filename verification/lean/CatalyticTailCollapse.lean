/-
  CatalyticTailCollapse.lean
  ==========================
  Pure Lean 4 (zero Mathlib, zero `sorry`, standard axioms only) formal
  mechanization of our core Catalytic Algebraic Pebbling Theorems (Paper 6
  Lemma 2.1 & Lemma 6.1):

    1. Abstract Graded Algebra (`GradedAlg`): any additive/multiplicative
       coefficient domain with `0 * x = 0`, `x * 0 = 0`, `0 + x = x`, `x + 0 = x`
       (instantiated by homogeneous degree-`k` components of `F[x, τ]` over ANY
       field `F`, including `F_2`!).
    2. Exact One-Step Backward Collapse Lemma: across any MAC `(i, j, k')` with
       `j ≠ i, k' ≠ i` (valid for both strict bilinear `j ≠ k'` and squaring
       `j = k'`), if every register vanishes in degrees `[L + 1, U]` AFTER the
       MAC, then:
         (a) every register vanishes in degrees `[2 * L + 1, U]` BEFORE the MAC;
         (b) the MAC injects IDENTICALLY ZERO into degree `U + 1` whenever
             `2 * L + 1 ≤ U + 1` (i.e. `2 * L ≤ U`).
    3. Full Inductive **Homogeneous Tail-Collapse Theorem (Paper 6 Lemma 6.1)**:
       Starting from any restored final state `R_T` whose homogeneous degrees
       `2 ≤ k ≤ d - 1` all vanish across all `w = 1 + c` registers, across ANY
       sequence of `b` trailing MACs separated by arbitrary invertible affine
       gaps (preserving degree-wise zero vectors):
         (a) before the `b`-th MAC from the end, ALL registers vanish identically
             in degrees `[2^b + 1, d - 1]`;
         (b) whenever `2^b < d` (i.e. `2^b + 1 ≤ d`), the `b`-th MAC from the end
             contributes IDENTICALLY ZERO to homogeneous degree `d`!
    4. Dual **Forward Degree-Doubling Theorem**: starting from a degree-`≤ 1`
       state (`∀ k ≥ 2, R_0 k = 0`), after `m` MACs separated by arbitrary affine
       gaps, EVERY register vanishes in all degrees `k > 2^m`, and MAC `m + 1`
       injects identically zero into every degree `k > 2^(m + 1)`.
    5. Immediate **Mechanized Front + Tail Exclusion Corollary**: for any
       homogeneous degree `d ≥ 3` (`2^1 = 2 < d`), BOTH MAC `1` (first MAC) AND
       MAC `m` (last MAC) contribute identically zero to degree `d`, forcing
       `m ≥ 3` before even using UFD / prime-ideal arguments!
-/

namespace CatalyticTailCollapse

/-- Minimal graded-component algebra: zero, addition, multiplication, and
    scalar multiplication preserving `0`. Satisfied by `F[x, τ]_k` over ANY
    field `F` (including `F_2`). -/
structure GradedAlg (α : Type) where
  zero     : α
  add      : α → α → α
  mul      : α → α → α
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  zero_mul : ∀ x, mul zero x = zero
  mul_zero : ∀ x, mul x zero = zero

/-- Graded convolution sum `∑_{a = 1}^{k - 1} f(a) * g(k - a)` in `G`. -/
def convAux {α : Type} (G : GradedAlg α) (f g : Nat → α) (k : Nat) : Nat → α
  | 0 => G.zero
  | n + 1 => G.add (convAux G f g k n) (G.mul (f (n + 1)) (g (k - (n + 1))))

/-- Exact degree-`k` MAC injection (bilinear convolution over `1 ≤ a ≤ k - 1`):
    for `k ≥ 2`, sums `f(a) * g(k - a)` for `a = 1, ..., k - 1`. -/
def macConv {α : Type} (G : GradedAlg α) (f g : Nat → α) (k : Nat) : α :=
  convAux G f g k (k - 1)

/-- If every term `f(a) * g(k - a)` for `1 ≤ a ≤ n` equals `0`, then `convAux ... n = 0`. -/
theorem convAux_eq_zero {α : Type} (G : GradedAlg α) (f g : Nat → α) (k : Nat) :
    ∀ n, (∀ a, 1 ≤ a → a ≤ n → f a = G.zero ∨ g (k - a) = G.zero) →
      convAux G f g k n = G.zero
  | 0, _ => rfl
  | n + 1, h => by
    simp only [convAux]
    have hprev : convAux G f g k n = G.zero :=
      convAux_eq_zero G f g k n (fun a h1 h2 => h a h1 (Nat.le_succ_of_le h2))
    rw [hprev, G.zero_add]
    rcases h (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) (Nat.le_refl _) with hf | hg
    · rw [hf, G.zero_mul]
    · rw [hg, G.mul_zero]

/-- If `f` and `g` vanish on `[L + 1, U]`, then `macConv G f g k = 0` for EVERY
    `k ∈ [2 * L + 1, U + 1]`! -/
theorem macConv_vanishes {α : Type} (G : GradedAlg α) (f g : Nat → α) (L U k : Nat)
    (hf : ∀ a, L + 1 ≤ a → a ≤ U → f a = G.zero)
    (hg : ∀ a, L + 1 ≤ a → a ≤ U → g a = G.zero)
    (hk_lo : 2 * L + 1 ≤ k) (hk_hi : k ≤ U + 1) :
    macConv G f g k = G.zero := by
  unfold macConv
  apply convAux_eq_zero
  intro a ha1 ha2
  by_cases hbig : L + 1 ≤ a
  · left
    exact hf a hbig (by omega)
  · right
    apply hg (k - a) <;> omega

/-- Dual forward lemma: if `f` and `g` vanish on ALL degrees `> D`, then
    `macConv G f g k = 0` for ALL `k > 2 * D`! -/
theorem macConv_vanishes_above {α : Type} (G : GradedAlg α) (f g : Nat → α) (D k : Nat)
    (hf : ∀ a, D < a → f a = G.zero)
    (hg : ∀ a, D < a → g a = G.zero)
    (hk : 2 * D < k) :
    macConv G f g k = G.zero := by
  unfold macConv
  apply convAux_eq_zero
  intro a ha1 ha2
  by_cases hbig : D < a
  · left; exact hf a hbig
  · right; apply hg (k - a); omega

/-! ## Section 2: Abstract Catalytic MAC Program (Registers + Affine Gaps) -/

/-- A degree-graded register state across `w = 1 + c` registers (`Fin w`). -/
abbrev RegState (α : Type) (w : Nat) := Nat → Fin w → α

/-- Degree-`k` vector vanishes across all `w` registers. -/
def RegZeroAt {α : Type} (G : GradedAlg α) {w : Nat} (R : RegState α w) (k : Nat) : Prop :=
  ∀ r : Fin w, R k r = G.zero

/-- One MAC step `(i, j, k')` with `j ≠ i` and `k' ≠ i` (in `J_t⁻¹`-aligned
    coordinates, Paper 6 Lemma 2.1) plus an arbitrary invertible affine gap
    preserving degree-wise zero vectors! -/
structure MacStep {α : Type} (G : GradedAlg α) (w : Nat) where
  before     : RegState α w
  afterMac   : RegState α w
  afterGap   : RegState α w
  target     : Fin w
  src1       : Fin w
  src2       : Fin w
  h_src1_ne  : src1 ≠ target
  h_src2_ne  : src2 ≠ target
  h_other    : ∀ k r, r ≠ target → afterMac k r = before k r
  h_target   : ∀ k, 2 ≤ k →
    afterMac k target =
      G.add (before k target)
        (macConv G (fun a => before a src1) (fun a => before a src2) k)
  -- Arbitrary invertible affine gap between MACs preserves (for k ≥ 2) `RegZeroAt` in BOTH directions!
  h_gap_zero : ∀ k, 2 ≤ k → (RegZeroAt G afterGap k ↔ RegZeroAt G afterMac k)

/-- The exact degree-`k` injection of a MAC step `S` into its target register. -/
def MacStep.injection {α : Type} {G : GradedAlg α} {w : Nat}
    (S : MacStep G w) (k : Nat) : α :=
  macConv G (fun a => S.before a S.src1) (fun a => S.before a S.src2) k

/-- **Theorem 1 (One-Step Backward Tail-Collapse):**
    If `S.afterGap` vanishes in all degrees `[L + 1, U]` (`L ≥ 1`), then:
      (1) `S.before` vanishes in ALL degrees `[2 * L + 1, U]`;
      (2) For every `k ∈ [2 * L + 1, U + 1]`, `S.injection k = 0`! -/
theorem MacStep.backward_collapse {α : Type} {G : GradedAlg α} {w : Nat}
    (S : MacStep G w) (L U : Nat) (hL : 1 ≤ L)
    (hafter : ∀ k, L + 1 ≤ k → k ≤ U → RegZeroAt G S.afterGap k) :
    (∀ k, 2 * L + 1 ≤ k → k ≤ U → RegZeroAt G S.before k) ∧
    (∀ k, 2 * L + 1 ≤ k → k ≤ U + 1 → S.injection k = G.zero) := by
  have hafterMac : ∀ k, L + 1 ≤ k → k ≤ U → RegZeroAt G S.afterMac k :=
    fun k h1 h2 => (S.h_gap_zero k (by omega)).mp (hafter k h1 h2)
  have hsrc1 : ∀ a, L + 1 ≤ a → a ≤ U → S.before a S.src1 = G.zero := by
    intro a h1 h2
    rw [← S.h_other a S.src1 S.h_src1_ne]
    exact hafterMac a h1 h2 S.src1
  have hsrc2 : ∀ a, L + 1 ≤ a → a ≤ U → S.before a S.src2 = G.zero := by
    intro a h1 h2
    rw [← S.h_other a S.src2 S.h_src2_ne]
    exact hafterMac a h1 h2 S.src2
  have hinj : ∀ k, 2 * L + 1 ≤ k → k ≤ U + 1 → S.injection k = G.zero := by
    intro k hk1 hk2
    exact macConv_vanishes G _ _ L U k hsrc1 hsrc2 hk1 hk2
  refine ⟨?_, hinj⟩
  intro k hk1 hk2 r
  by_cases hrt : r = S.target
  · subst hrt
    have h2 : 2 ≤ k := by omega
    have hzero : S.afterMac k S.target = G.zero := hafterMac k (by omega) hk2 S.target
    have htar := S.h_target k h2
    have hconv : macConv G (fun a => S.before a S.src1) (fun a => S.before a S.src2) k = G.zero :=
      hinj k hk1 (by omega)
    rw [hconv, G.add_zero] at htar
    rw [← htar, hzero]
  · rw [← S.h_other k r hrt]
    exact hafterMac k (by omega) hk2 r

/-- A chained sequence of `m` MAC steps (indexed `0, 1, ..., m - 1`). -/
structure MacProgram {α : Type} (G : GradedAlg α) (w m : Nat) where
  steps : Fin m → MacStep G w
  hlink : ∀ (t : Nat) (ht : t + 1 < m),
    (steps ⟨t, by omega⟩).afterGap = (steps ⟨t + 1, ht⟩).before

/-- **Theorem 2 (Inductive Homogeneous Tail-Collapse Lemma -- Paper 6 Lemma 6.1):**
    Suppose a catalytic MAC program `P` of length `m` ends with
    `∀ k ∈ [2, d - 1], RegZeroAt G (endState) k`.
    Then for EVERY `b` (`1 ≤ b ≤ m`):
      (1) Before the `b`-th MAC from the end (index `m - b`), ALL registers
          vanish identically in degrees `[2^b + 1, d - 1]`;
      (2) Whenever `2^b < d`, the `b`-th MAC from the end injects IDENTICALLY
          ZERO into homogeneous degree `d`! -/
theorem MacProgram.homogeneous_tail_collapse {α : Type} {G : GradedAlg α} {w m d : Nat}
    (P : MacProgram G w m) (hm : 0 < m)
    (hend : ∀ k, 2 ≤ k → k ≤ d - 1 → RegZeroAt G (P.steps ⟨m - 1, by omega⟩).afterGap k) :
    ∀ (b : Nat) (hb1 : 1 ≤ b) (hbm : b ≤ m),
      (∀ k, 2 ^ b + 1 ≤ k → k ≤ d - 1 →
        RegZeroAt G (P.steps ⟨m - b, by omega⟩).before k) ∧
      (2 ^ b < d → (P.steps ⟨m - b, by omega⟩).injection d = G.zero) := by
  intro b
  induction b with
  | zero => intro hb1; omega
  | succ b ih =>
    intro _ hbm
    cases b with
    | zero =>
      -- Base case `b = 1`: last MAC `m - 1`, `L = 1`, `U = d - 1`
      have hbc := (P.steps ⟨m - 1, by omega⟩).backward_collapse 1 (d - 1) (Nat.le_refl 1) hend
      refine ⟨?_, ?_⟩
      · intro k hk1 hk2
        exact hbc.1 k (by simp at hk1; omega) hk2
      · intro hlt
        exact hbc.2 d (by simp at hlt ⊢; omega) (by omega)
    | succ b' =>
      -- Inductive step from `b' + 1` to `b' + 2`:
      have hprev := ih (by omega) (by omega)
      have hlink_eq :
          (P.steps ⟨m - (b' + 2), by omega⟩).afterGap =
          (P.steps ⟨m - (b' + 1), by omega⟩).before := by
        have h := P.hlink (m - (b' + 2)) (by omega)
        have hidx : m - (b' + 2) + 1 = m - (b' + 1) := by omega
        have hfin : (⟨m - (b' + 2) + 1, by omega⟩ : Fin m) = ⟨m - (b' + 1), by omega⟩ :=
          Fin.ext hidx
        rw [hfin] at h
        exact h
      have hafter : ∀ k, 2 ^ (b' + 1) + 1 ≤ k → k ≤ d - 1 →
          RegZeroAt G (P.steps ⟨m - (b' + 2), by omega⟩).afterGap k := by
        intro k hk1 hk2
        rw [hlink_eq]
        exact hprev.1 k hk1 hk2
      have hpow_ge1 : 1 ≤ 2 ^ (b' + 1) := Nat.one_le_pow (b' + 1) 2 (by omega)
      have hbc := (P.steps ⟨m - (b' + 2), by omega⟩).backward_collapse
        (2 ^ (b' + 1)) (d - 1) hpow_ge1 hafter
      have hpow_mul : 2 ^ (b' + 2) = 2 * 2 ^ (b' + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      refine ⟨?_, ?_⟩
      · intro k hk1 hk2
        exact hbc.1 k (by omega) hk2
      · intro hlt
        exact hbc.2 d (by omega) (by omega)

/-! ## Section 3: Dual Forward Degree-Doubling & Front+Tail Exclusion -/

/-- **Theorem 3 (One-Step Forward Degree Doubling):**
    If `S.before` vanishes in all degrees `> D` (`D ≥ 1`), then:
      (1) `S.injection k = 0` for all `k > 2 * D`;
      (2) `S.afterGap` vanishes in all degrees `> 2 * D`! -/
theorem MacStep.forward_doubling {α : Type} {G : GradedAlg α} {w : Nat}
    (S : MacStep G w) (D : Nat) (hD : 1 ≤ D)
    (hbefore : ∀ k, D < k → RegZeroAt G S.before k) :
    (∀ k, 2 * D < k → S.injection k = G.zero) ∧
    (∀ k, 2 * D < k → RegZeroAt G S.afterGap k) := by
  have hinj : ∀ k, 2 * D < k → S.injection k = G.zero := by
    intro k hk
    exact macConv_vanishes_above G _ _ D k
      (fun a ha => hbefore a ha S.src1)
      (fun a ha => hbefore a ha S.src2) hk
  refine ⟨hinj, ?_⟩
  intro k hk
  apply (S.h_gap_zero k (by omega)).mpr
  intro r
  by_cases hrt : r = S.target
  · subst hrt
    rw [S.h_target k (by omega)]
    have hb0 : S.before k S.target = G.zero := hbefore k (by omega) S.target
    have hi0 : S.injection k = G.zero := hinj k hk
    change G.add (S.before k S.target) (S.injection k) = G.zero
    rw [hb0, hi0, G.zero_add]
  · rw [S.h_other k r hrt]
    exact hbefore k (by omega) r

/-- **Theorem 4 (Inductive Forward Degree-Doubling Bound):**
    Starting from `∀ k > 1, RegZeroAt G (steps 0).before k`, for every `t < m`:
      (1) `steps t` injects IDENTICALLY ZERO into every degree `k > 2^(t + 1)`;
      (2) `(steps t).afterGap` vanishes in all degrees `k > 2^(t + 1)`. -/
theorem MacProgram.forward_degree_doubling {α : Type} {G : GradedAlg α} {w m : Nat}
    (P : MacProgram G w m) (hm : 0 < m)
    (hinit : ∀ k, 1 < k → RegZeroAt G (P.steps ⟨0, hm⟩).before k) :
    ∀ (t : Nat) (ht : t < m),
      (∀ k, 2 ^ (t + 1) < k → (P.steps ⟨t, ht⟩).injection k = G.zero) ∧
      (∀ k, 2 ^ (t + 1) < k → RegZeroAt G (P.steps ⟨t, ht⟩).afterGap k) := by
  intro t
  induction t with
  | zero =>
    intro ht
    have hfd := (P.steps ⟨0, ht⟩).forward_doubling 1 (Nat.le_refl 1) hinit
    exact hfd
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    have hlink_eq : (P.steps ⟨t, by omega⟩).afterGap = (P.steps ⟨t + 1, ht⟩).before :=
      P.hlink t ht
    have hbef : ∀ k, 2 ^ (t + 1) < k → RegZeroAt G (P.steps ⟨t + 1, ht⟩).before k := by
      intro k hk
      rw [← hlink_eq]
      exact hprev.2 k hk
    have hpow_ge1 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow (t + 1) 2 (by omega)
    have hfd := (P.steps ⟨t + 1, ht⟩).forward_doubling (2 ^ (t + 1)) hpow_ge1 hbef
    have hpow_mul : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow_mul]
    exact hfd

/-- **Corollary 5 (Simultaneous Front + Tail Degree-`d` Exclusion, `d ≥ 3`):**
    In ANY catalytic MAC program computing a homogeneous degree-`d` polynomial
    (`d ≥ 3`) with restored catalytic registers (`R_T^{[k]} = 0` for `2 ≤ k ≤ d - 1`):
      - The FIRST MAC (`t = 0`) injects identically zero into degree `d`;
      - The LAST MAC (`t = m - 1`) injects identically zero into degree `d`;
      - Consequently, if SOME MAC injects a nonzero degree-`d` term, then `m ≥ 3`! -/
theorem MacProgram.front_and_tail_zero_for_deg_ge3 {α : Type} {G : GradedAlg α} {w m d : Nat}
    (P : MacProgram G w m) (hm : 0 < m) (hd : 3 ≤ d)
    (hinit : ∀ k, 1 < k → RegZeroAt G (P.steps ⟨0, hm⟩).before k)
    (hend : ∀ k, 2 ≤ k → k ≤ d - 1 → RegZeroAt G (P.steps ⟨m - 1, by omega⟩).afterGap k)
    (hnonzero : ∃ t : Fin m, (P.steps t).injection d ≠ G.zero) :
    3 ≤ m := by
  have hfirst : (P.steps ⟨0, hm⟩).injection d = G.zero :=
    (P.forward_degree_doubling hm hinit 0 hm).1 d (by omega)
  have hlast : (P.steps ⟨m - 1, by omega⟩).injection d = G.zero :=
    (P.homogeneous_tail_collapse hm hend 1 (Nat.le_refl 1) (by omega)).2 (by omega)
  rcases hnonzero with ⟨⟨t, ht⟩, hne⟩
  have ht0 : t ≠ 0 := by
    intro h0; subst h0; exact hne hfirst
  have htm : t ≠ m - 1 := by
    intro hlast_eq
    have hfin : (⟨t, ht⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hlast_eq
    rw [hfin] at hne
    exact hne hlast
  omega

end CatalyticTailCollapse

#print axioms CatalyticTailCollapse.MacStep.backward_collapse
#print axioms CatalyticTailCollapse.MacProgram.homogeneous_tail_collapse
#print axioms CatalyticTailCollapse.MacStep.forward_doubling
#print axioms CatalyticTailCollapse.MacProgram.forward_degree_doubling
#print axioms CatalyticTailCollapse.MacProgram.front_and_tail_zero_for_deg_ge3
