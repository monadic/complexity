/-
  DirtyCrossCharLift.lean
  =======================
  Pure Lean 4 (zero Mathlib, zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`,
  standard axioms only!) formal parametric mechanization of Paper 7
  **Theorem 2.1** (Universal Closed-Form `L* = 2` Dirty-to-Dirty Cross-Characteristic
  Converter + Order & Parity Obstructions) & Theorem 3.1 Global Mixed-Radix Complement Safety:

    1. **`case1_dihedral_L2_exact`** (ALL odd `pj ≥ 3`, ALL `a : Bool`, `x : Fin pj`, `Y : Bool`):
       Explicit Dihedral `D_{2*pj}` fiber bijections `W1, W1_inv, W2, W2_inv` on `Bool × Fin pj`
       with exact two-sided inverses and `L = 2` conversion `(a, x) ↦ (a, (x + Y) mod pj)`.
    2. **`case2_a4_monodromy_L2_exact`** (ALL odd `ps ≥ 3`, ALL `a : Fin ps`, `x : Fin 4`, `Y : Bool`):
       Explicit closed-form `A_4`-monodromy fiber bijections `W1, W1_inv, W2, W2_inv` on
       `Fin ps × Fin 4` with exact two-sided inverses and `L = 2` conversion `(a, x) ↦ (a, tau4^Y x)`.
    3. **`case3_agl1_monodromy_L2_exact` & `agl1_uv_exists_all_odd_primes`**
       (ALL `ps ≥ 3`, ALL `pj ≥ 3` with modular inverses `u, v`; and explicit existence of
       `(u, v, u_inv, v_inv)` for EVERY odd prime `pj ≥ 3`):
       Explicit closed-form `AGL_1(F_{pj})`-monodromy fiber bijections `W1, W1_inv, W2, W2_inv` on
       `Fin ps × Fin pj` with exact two-sided inverses and `L = 2` conversion `(a, x) ↦ (a, (x + Y) mod pj)`.
    4. **`L1_order_obstruction`** (ALL `ps ≥ 2, pj ≥ 2` with `ps % pj ≠ 0`):
       No bijection `U, U_inv` on `Fin ps × Fin pj` conjugates `tau_s` to `tau_j` (`L = 1` impossible).
    5. **`odd_to_F2_parity_obstruction`** (ALL odd `Qs ≥ 1`, ALL odd `ps ≥ 3` dividing `Qs`):
       Full inversion-parity sign homomorphism on `Sym(Fin n)` proving `isOddPerm tau_s = false`
       and `isOddPerm tau_2 = true`, hence NO finite `L`-call conjugate product equals `tau_2`!
    6. **`global_mixed_radix_complement_safe`** (ALL `B ≥ 2, Q ≥ 1` with `2 * Q ≤ B`):
       For `G := (B / Q) * Q` and every `G ≤ z < B`, proves `B - 1 - z < Q`, `B - 1 - z < G`,
       and exact involution `B - 1 - (B - 1 - z) = z`.
-/

namespace DirtyCrossCharLift

/-! ## Section 1: Case 1 (`p_s = 2`, odd `p_j ≥ 3`) -- Dihedral `D_{2 p_j}` Exact `L = 2` Converter -/

/-- Additive negation modulo `m` on `Fin m`. -/
def negFin {m : Nat} (hm : 0 < m) (x : Fin m) : Fin m :=
  ⟨(m - x.val) % m, Nat.mod_lt _ hm⟩

/-- Addition modulo `m` on `Fin m`. -/
def addFin {m : Nat} (hm : 0 < m) (x y : Fin m) : Fin m :=
  ⟨(x.val + y.val) % m, Nat.mod_lt _ hm⟩

/-- Subtraction modulo `m` on `Fin m` (underflow-free). -/
def subFin {m : Nat} (hm : 0 < m) (x y : Fin m) : Fin m :=
  ⟨(x.val + m - y.val) % m, Nat.mod_lt _ hm⟩

/-- Explicit modular inverse of `2` modulo any odd `pj ≥ 3`: `(pj + 1) / 2`. -/
def inv2Fin {pj : Nat} (hpj : pj ≥ 3) : Fin pj :=
  ⟨(pj + 1) / 2, by omega⟩

/-- Unit `F_2` shift on the first slot of `Bool × Fin pj`, gated by `Y : Bool`. -/
def tau2 {pj : Nat} (Y : Bool) (s : Bool × Fin pj) : Bool × Fin pj :=
  (xor s.1 Y, s.2)

/-- Case 1 forward/inverse fiber bijection `W1`: `(a, x) ↦ (a, (-1)^a x mod pj)`. -/
def c1W1 {pj : Nat} (hpj : pj ≥ 3) (s : Bool × Fin pj) : Bool × Fin pj :=
  (s.1, if s.1 then negFin (by omega) s.2 else s.2)

/-- Case 1 inverse of `W1` (self-inverse). -/
def c1W1_inv {pj : Nat} (hpj : pj ≥ 3) (s : Bool × Fin pj) : Bool × Fin pj :=
  c1W1 hpj s

/-- Case 1 fiber bijection `W2`: `(a, x) ↦ (a, (-1)^a (x - 2⁻¹) mod pj)`. -/
def c1W2 {pj : Nat} (hpj : pj ≥ 3) (s : Bool × Fin pj) : Bool × Fin pj :=
  let y := subFin (by omega) s.2 (inv2Fin hpj)
  (s.1, if s.1 then negFin (by omega) y else y)

/-- Case 1 explicit inverse of `W2`: `(a, x) ↦ (a, (-1)^a x + 2⁻¹ mod pj)`. -/
def c1W2_inv {pj : Nat} (hpj : pj ≥ 3) (s : Bool × Fin pj) : Bool × Fin pj :=
  let y := if s.1 then negFin (by omega) s.2 else s.2
  (s.1, addFin (by omega) y (inv2Fin hpj))

private theorem negFin_negFin {m : Nat} (hm : 0 < m) (x : Fin m) :
    negFin hm (negFin hm x) = x := by
  apply Fin.ext
  have hx := x.isLt
  simp only [negFin]
  by_cases h0 : x.val = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · have hlt : m - x.val < m := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsub : m - (m - x.val) = x.val := by omega
    rw [hsub, Nat.mod_eq_of_lt hx]

private theorem addFin_subFin {m : Nat} (hm : 0 < m) (x y : Fin m) :
    addFin hm (subFin hm x y) y = x := by
  apply Fin.ext
  have hx := x.isLt
  have hy := y.isLt
  simp only [addFin, subFin]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h : x.val + m - y.val + y.val = x.val + m := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private theorem subFin_addFin {m : Nat} (hm : 0 < m) (x y : Fin m) :
    subFin hm (addFin hm x y) y = x := by
  apply Fin.ext
  have hx := x.isLt
  have hy := y.isLt
  simp only [addFin, subFin]
  have hsub : (x.val + y.val) % m + m - y.val = (x.val + y.val) % m + (m - y.val) := by omega
  rw [hsub, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h : x.val + y.val + (m - y.val) = x.val + m := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

/-- **Theorem 1 (`case1_dihedral_L2_exact` -- Parametric for ALL odd `pj ≥ 3`):**
    `c1W1, c1W2` are exact bijections on `Bool × Fin pj`, and their 2-call `tau2`-conjugation
    computes `(a, x) ↦ (a, (x + Y) mod pj)` identically for every `(a, x, Y)`. -/
theorem case1_dihedral_L2_exact (pj : Nat) (hpj : pj ≥ 3) (hodd : pj % 2 = 1) :
    (∀ s : Bool × Fin pj, c1W1_inv hpj (c1W1 hpj s) = s) ∧
    (∀ s : Bool × Fin pj, c1W1 hpj (c1W1_inv hpj s) = s) ∧
    (∀ s : Bool × Fin pj, c1W2_inv hpj (c1W2 hpj s) = s) ∧
    (∀ s : Bool × Fin pj, c1W2 hpj (c1W2_inv hpj s) = s) ∧
    (∀ (a : Bool) (x : Fin pj) (Y : Bool),
      c1W2_inv hpj (tau2 Y (c1W2 hpj (c1W1_inv hpj (tau2 Y (c1W1 hpj (a, x)))))) =
      (a, ⟨(x.val + if Y then 1 else 0) % pj, Nat.mod_lt _ (by omega)⟩)) := by
  have hm : 0 < pj := by omega
  have hW1_l : ∀ s : Bool × Fin pj, c1W1_inv hpj (c1W1 hpj s) = s := by
    rintro ⟨a, x⟩
    cases a <;> simp [c1W1_inv, c1W1, negFin_negFin hm]
  have hW2_l : ∀ s : Bool × Fin pj, c1W2_inv hpj (c1W2 hpj s) = s := by
    rintro ⟨a, x⟩
    cases a <;> simp [c1W2_inv, c1W2, negFin_negFin hm, addFin_subFin hm]
  have hW2_r : ∀ s : Bool × Fin pj, c1W2 hpj (c1W2_inv hpj s) = s := by
    rintro ⟨a, x⟩
    cases a <;> simp [c1W2_inv, c1W2, negFin_negFin hm, subFin_addFin hm]
  refine ⟨hW1_l, hW1_l, hW2_l, hW2_r, ?_⟩
  intro a x Y
  have hx := x.isLt
  have h2inv : 2 * ((pj + 1) / 2) = pj + 1 := by omega
  cases Y
  · -- Y = false: cancels directly via bijectivity!
    have h1 : tau2 false (c1W1 hpj (a, x)) = c1W1 hpj (a, x) := by
      cases a <;> rfl
    rw [h1, hW1_l]
    have h2 : tau2 false (c1W2 hpj (a, x)) = c1W2 hpj (a, x) := by
      cases a <;> rfl
    rw [h2, hW2_l]
    apply Prod.ext
    · rfl
    · apply Fin.ext; simp [Nat.mod_eq_of_lt hx]
  · -- Y = true: compute both cases of `a : Bool` cleanly in modular arithmetic
    have hstep :
        addFin hm (negFin hm (subFin hm (negFin hm x) (inv2Fin hpj))) (inv2Fin hpj) =
        ⟨(x.val + 1) % pj, Nat.mod_lt _ hm⟩ := by
      apply Fin.ext
      simp only [addFin, negFin, subFin, inv2Fin]
      let k := (pj + 1) / 2
      have hk_lt : k < pj := by omega
      have h2k : k + k = pj + 1 := by omega
      -- Evaluate `subFin (negFin x) k = (pj - x + pj - k) % pj`
      have hsub_val : ((pj - x.val) % pj + pj - k) % pj = (2 * pj - x.val - k) % pj := by
        by_cases hx0 : x.val = 0
        · rw [hx0, Nat.sub_zero, Nat.mod_self, Nat.zero_add]
          have h1 : 2 * pj - 0 - k = (pj - k) + pj := by omega
          rw [h1, Nat.add_mod_right]
        · have hlt : pj - x.val < pj := by omega
          rw [Nat.mod_eq_of_lt hlt]
          have h1 : pj - x.val + pj - k = 2 * pj - x.val - k := by omega
          rw [h1]
      change ((pj - ((pj - x.val) % pj + pj - k) % pj) % pj + k) % pj = (x.val + 1) % pj
      rw [hsub_val]
      -- Now evaluate `((pj - (2 * pj - x - k) % pj) % pj + k) % pj = (x + 1) % pj`
      have hmod_neg : ∀ z : Nat, ((pj - z % pj) % pj + k) % pj = (pj - z % pj + k) % pj := by
        intro z
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod_neg]
      by_cases hxk : x.val + k ≤ pj
      · by_cases hxk_eq : x.val + k = pj
        · have h1 : 2 * pj - x.val - k = pj := by omega
          rw [h1, Nat.mod_self, Nat.sub_zero]
          have hx1 : x.val + 1 = k := by omega
          rw [hx1, Nat.add_comm, Nat.add_mod_right]
        · have hlt : 2 * pj - x.val - k = (pj - x.val - k) + pj := by omega
          have hlt2 : pj - x.val - k < pj := by omega
          rw [hlt, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          have h2 : pj - (pj - x.val - k) + k = x.val + (k + k) := by omega
          rw [h2, h2k]
          have h3 : x.val + (pj + 1) = (x.val + 1) + pj := by omega
          rw [h3, Nat.add_mod_right]
      · have hlt : 2 * pj - x.val - k < pj := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have h2 : pj - (2 * pj - x.val - k) + k = x.val + 1 := by omega
        rw [h2]
    cases a
    · -- a = false
      simp only [c1W1, c1W1_inv, c1W2, c1W2_inv, tau2, Bool.false_xor, Bool.true_xor,
        Bool.false_eq_true, ↓reduceIte]
      exact Prod.ext rfl hstep
    · -- a = true
      simp only [c1W1, c1W1_inv, c1W2, c1W2_inv, tau2, Bool.true_xor, ↓reduceIte]
      exact Prod.ext rfl hstep


/-! ## Section 2: Case 2 (odd `p_s ≥ 3`, `p_j = 2`, `Q_j = 4`) -- `A_4`-Monodromy Exact `L = 2` Converter -/

/-- The fixed-point-free involution `τ = (0 1)(2 3)` (i.e. `x ↦ x ⊕ 1`) on `Fin 4`. -/
def tau4 (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨1, by omega⟩
  | 1 => ⟨0, by omega⟩
  | 2 => ⟨3, by omega⟩
  | _ => ⟨2, by omega⟩

/-- 3-cycle `(1 2 3)` in `A_4` acting on `Fin 4`. -/
def cyc123 (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨2, by omega⟩
  | 2 => ⟨3, by omega⟩
  | _ => ⟨1, by omega⟩

/-- Inverse 3-cycle `(1 3 2)` in `A_4` acting on `Fin 4`. -/
def cyc132 (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨3, by omega⟩
  | 2 => ⟨1, by omega⟩
  | _ => ⟨2, by omega⟩

/-- 3-cycle `(0 1 2) = tau4 ∘ (1 3 2)` in `A_4` acting on `Fin 4`. -/
def cyc012 (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨1, by omega⟩
  | 1 => ⟨2, by omega⟩
  | 2 => ⟨0, by omega⟩
  | _ => ⟨3, by omega⟩

/-- Inverse 3-cycle `(0 2 1)` in `A_4` acting on `Fin 4`. -/
def cyc021 (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨2, by omega⟩
  | 1 => ⟨0, by omega⟩
  | 2 => ⟨1, by omega⟩
  | _ => ⟨3, by omega⟩

/-- Forward cumulative monodromy `c_a` on `Fin 4` (closed form for all `ps ≥ 3`). -/
def c2Fwd (a : Nat) (x : Fin 4) : Fin 4 :=
  if a == 1 then cyc123 x
  else if a == 2 then cyc132 x
  else x

/-- Inverse cumulative monodromy `c_a⁻¹` on `Fin 4`. -/
def c2Inv (a : Nat) (x : Fin 4) : Fin 4 :=
  if a == 1 then cyc132 x
  else if a == 2 then cyc123 x
  else x

/-- Backward cumulative monodromy `d_a` on `Fin 4` (closed form valid for ALL odd `ps ≥ 3`!). -/
def d2Fwd (a : Nat) (x : Fin 4) : Fin 4 :=
  if a == 0 then x
  else if a == 1 then cyc021 x
  else if a == 2 then cyc012 x
  else if a % 2 == 0 then tau4 x
  else x

/-- Inverse backward cumulative monodromy `d_a⁻¹` on `Fin 4`. -/
def d2Inv (a : Nat) (x : Fin 4) : Fin 4 :=
  if a == 0 then x
  else if a == 1 then cyc012 x
  else if a == 2 then cyc021 x
  else if a % 2 == 0 then tau4 x
  else x

/-- Forward unit shift `a ↦ (a + Y) mod ps` on `Fin ps × X`. -/
def tauS {ps : Nat} {X : Type} (hps : 0 < ps) (Y : Bool) (s : Fin ps × X) : Fin ps × X :=
  (⟨(s.1.val + if Y then 1 else 0) % ps, Nat.mod_lt _ hps⟩, s.2)

/-- Backward unit shift `a ↦ (a - Y) mod ps` on `Fin ps × X`. -/
def tauS_inv {ps : Nat} {X : Type} (hps : 0 < ps) (Y : Bool) (s : Fin ps × X) : Fin ps × X :=
  (⟨(s.1.val + ps - if Y then 1 else 0) % ps, Nat.mod_lt _ hps⟩, s.2)

def c2W1 {ps : Nat} (s : Fin ps × Fin 4) : Fin ps × Fin 4 := (s.1, c2Inv s.1.val s.2)
def c2W1_inv {ps : Nat} (s : Fin ps × Fin 4) : Fin ps × Fin 4 := (s.1, c2Fwd s.1.val s.2)
def c2W2 {ps : Nat} (s : Fin ps × Fin 4) : Fin ps × Fin 4 := (s.1, d2Inv s.1.val s.2)
def c2W2_inv {ps : Nat} (s : Fin ps × Fin 4) : Fin ps × Fin 4 := (s.1, d2Fwd s.1.val s.2)

private theorem c2_fin4_facts :
    (∀ x : Fin 4, cyc123 (cyc132 x) = x) ∧
    (∀ x : Fin 4, cyc132 (cyc123 x) = x) ∧
    (∀ x : Fin 4, cyc012 (cyc021 x) = x) ∧
    (∀ x : Fin 4, cyc021 (cyc012 x) = x) ∧
    (∀ x : Fin 4, tau4 (tau4 x) = x) ∧
    (∀ x : Fin 4, cyc132 (cyc132 x) = cyc123 x) ∧
    (∀ x : Fin 4, cyc021 (cyc021 x) = cyc012 x) ∧
    (∀ x : Fin 4, cyc012 (cyc123 x) = tau4 x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x <;>
    (rcases x with ⟨v, hv⟩; match v with | 0 | 1 | 2 | 3 => rfl)

/-- **Theorem 2 (`case2_a4_monodromy_L2_exact` -- Parametric for ALL odd `ps ≥ 3`):**
    `c2W1, c2W2` are exact bijections on `Fin ps × Fin 4`, and their 2-call `tauS / tauS_inv`
    conjugation computes `(a, x) ↦ (a, if Y then tau4 x else x)` identically for every `(a, x, Y)`. -/
theorem case2_a4_monodromy_L2_exact (ps : Nat) (hps : ps ≥ 3) (hodd : ps % 2 = 1) :
    (∀ s : Fin ps × Fin 4, c2W1_inv (c2W1 s) = s) ∧
    (∀ s : Fin ps × Fin 4, c2W1 (c2W1_inv s) = s) ∧
    (∀ s : Fin ps × Fin 4, c2W2_inv (c2W2 s) = s) ∧
    (∀ s : Fin ps × Fin 4, c2W2 (c2W2_inv s) = s) ∧
    (∀ (a : Fin ps) (x : Fin 4) (Y : Bool),
      c2W2_inv (tauS_inv (by omega) Y (c2W2 (c2W1_inv (tauS (by omega) Y (c2W1 (a, x)))))) =
      (a, if Y then tau4 x else x)) := by
  have hps0 : 0 < ps := by omega
  rcases c2_fin4_facts with ⟨h123, h132, h012, h021, htau, h132_sq, h021_sq, hcomp⟩
  have hW1_l : ∀ s : Fin ps × Fin 4, c2W1_inv (c2W1 s) = s := by
    rintro ⟨a, x⟩
    simp only [c2W1_inv, c2W1, c2Fwd, c2Inv]
    apply Prod.ext; · rfl
    by_cases h1 : a.val = 1
    · simp [h1, h123]
    · by_cases h2 : a.val = 2
      · simp [h2, h132]
      · simp [h1, h2]
  have hW1_r : ∀ s : Fin ps × Fin 4, c2W1 (c2W1_inv s) = s := by
    rintro ⟨a, x⟩
    simp only [c2W1_inv, c2W1, c2Fwd, c2Inv]
    apply Prod.ext; · rfl
    by_cases h1 : a.val = 1
    · simp [h1, h132]
    · by_cases h2 : a.val = 2
      · simp [h2, h123]
      · simp [h1, h2]
  have hW2_l : ∀ s : Fin ps × Fin 4, c2W2_inv (c2W2 s) = s := by
    rintro ⟨a, x⟩
    simp only [c2W2_inv, c2W2, d2Fwd, d2Inv]
    apply Prod.ext; · rfl
    by_cases h0 : a.val = 0
    · simp [h0]
    · by_cases h1 : a.val = 1
      · simp [h1, h021]
      · by_cases h2 : a.val = 2
        · simp [h2, h012]
        · by_cases hev : a.val % 2 = 0
          · simp [h0, h1, h2, hev, htau]
          · simp [h0, h1, h2, hev]
  have hW2_r : ∀ s : Fin ps × Fin 4, c2W2 (c2W2_inv s) = s := by
    rintro ⟨a, x⟩
    simp only [c2W2_inv, c2W2, d2Fwd, d2Inv]
    apply Prod.ext; · rfl
    by_cases h0 : a.val = 0
    · simp [h0]
    · by_cases h1 : a.val = 1
      · simp [h1, h012]
      · by_cases h2 : a.val = 2
        · simp [h2, h021]
        · by_cases hev : a.val % 2 = 0
          · simp [h0, h1, h2, hev, htau]
          · simp [h0, h1, h2, hev]
  refine ⟨hW1_l, hW1_r, hW2_l, hW2_r, ?_⟩
  intro a x Y
  have ha := a.isLt
  cases Y
  · -- Y = false
    have ht1 : tauS hps0 false (c2W1 (a, x)) = c2W1 (a, x) := by
      simp only [tauS, c2W1]
      apply Prod.ext
      · apply Fin.ext; simp [Nat.mod_eq_of_lt ha]
      · rfl
    rw [ht1, hW1_l]
    have ht2 : tauS_inv hps0 false (c2W2 (a, x)) = c2W2 (a, x) := by
      simp only [tauS_inv, c2W2]
      apply Prod.ext
      · apply Fin.ext
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.add_mod_right,
          Nat.mod_eq_of_lt ha]
      · rfl
    rw [ht2, hW2_l]; rfl
  · -- Y = true
    have ha_back : ((a.val + 1) % ps + ps - 1) % ps = a.val := by
      by_cases hlast : a.val + 1 = ps
      · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · have hlt : a.val + 1 < ps := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have h1 : a.val + 1 + ps - 1 = a.val + ps := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    simp only [c2W1, c2W1_inv, c2W2, c2W2_inv, tauS, tauS_inv, ↓reduceIte]
    apply Prod.ext
    · apply Fin.ext; exact ha_back
    · simp only [ha_back]
      by_cases ha0 : a.val = 0
      · have h1 : (a.val + 1) % ps = 1 := by rw [ha0]; exact Nat.mod_eq_of_lt (by omega)
        rw [h1, ha0]
        simp [c2Inv, c2Fwd, d2Inv, d2Fwd, hcomp]
      · by_cases ha1 : a.val = 1
        · have h2 : (a.val + 1) % ps = 2 := by rw [ha1]; exact Nat.mod_eq_of_lt (by omega)
          rw [h2, ha1]
          simp [c2Inv, c2Fwd, d2Inv, d2Fwd, h132_sq, h021_sq, hcomp]
        · by_cases ha2 : a.val = 2
          · by_cases hps3 : ps = 3
            · have h0 : (a.val + 1) % ps = 0 := by rw [ha2, hps3]
              rw [h0, ha2]
              simp [c2Inv, c2Fwd, d2Inv, d2Fwd, hcomp]
            · have h3 : (a.val + 1) % ps = 3 := by
                rw [ha2]; exact Nat.mod_eq_of_lt (by omega)
              rw [h3, ha2]
              simp [c2Inv, c2Fwd, d2Inv, d2Fwd, hcomp]
          · -- a.val ≥ 3 (so ps ≥ 5 since ps is odd and a < ps)
            have hge3 : a.val ≥ 3 := by omega
            have hps5 : ps ≥ 5 := by omega
            have hca : c2Inv a.val x = x := by
              simp only [c2Inv, beq_iff_eq, ha1, ha2, ↓reduceIte]
            rw [hca]
            by_cases hlast : a.val + 1 = ps
            · -- a = ps - 1 (EVEN since ps is odd!), (a + 1) % ps = 0
              have ha_ev : a.val % 2 = 0 := by omega
              have h0 : (a.val + 1) % ps = 0 := by rw [hlast, Nat.mod_self]
              rw [h0]
              simp [c2Fwd, d2Inv, d2Fwd, ha0, ha1, ha2, ha_ev]
            · -- 3 ≤ a < ps - 1, so (a + 1) % ps = a + 1 ≥ 4
              have hnxt : (a.val + 1) % ps = a.val + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hnxt]
              have h1 : a.val + 1 ≠ 0 := by omega
              have h2 : a.val + 1 ≠ 1 := by omega
              have h3 : a.val + 1 ≠ 2 := by omega
              simp only [c2Fwd, d2Inv, d2Fwd, beq_iff_eq, h1, h2, h3, ha0, ha1, ha2, ↓reduceIte]
              by_cases ha_ev : a.val % 2 = 0
              · have hne : (a.val + 1) % 2 ≠ 0 := by omega
                simp only [ha_ev, hne, ↓reduceIte]
              · have hev : (a.val + 1) % 2 = 0 := by omega
                simp only [ha_ev, hev, ↓reduceIte]


/-! ## Section 3: Case 3 (odd `p_s ≥ 3`, odd `p_j ≥ 3`) -- `AGL_1(F_{p_j})` Exact `L = 2` Converter -/

/-- Forward cumulative scaling `c_a` in `AGL_1(F_{pj})`. -/
def c3Mul (pj u_inv v_inv a : Nat) : Nat :=
  if a == 1 then u_inv % pj
  else if a == 2 then v_inv % pj
  else 1

/-- Inverse cumulative scaling `c_a⁻¹` in `AGL_1(F_{pj})`. -/
def c3MulInv (pj u v a : Nat) : Nat :=
  if a == 1 then u % pj
  else if a == 2 then v % pj
  else 1

/-- Backward cumulative additive shift `e_a` in `AGL_1(F_{pj})`. -/
def d3Add (ps pj u_inv v_inv v a : Nat) : Nat :=
  if a == 0 then 0
  else if a == 1 then (u_inv * (ps - 3 + v) + 1) % pj
  else if a == 2 then (v_inv * (ps - 3) + 1) % pj
  else (ps - a) % pj

def c3W1 {ps pj : Nat} (hpj : pj ≥ 3) (u v : Nat) (s : Fin ps × Fin pj) : Fin ps × Fin pj :=
  (s.1, ⟨(c3MulInv pj u v s.1.val * s.2.val) % pj, Nat.mod_lt _ (by omega)⟩)

def c3W1_inv {ps pj : Nat} (hpj : pj ≥ 3) (u_inv v_inv : Nat) (s : Fin ps × Fin pj) : Fin ps × Fin pj :=
  (s.1, ⟨(c3Mul pj u_inv v_inv s.1.val * s.2.val) % pj, Nat.mod_lt _ (by omega)⟩)

def c3W2 {ps pj : Nat} (hpj : pj ≥ 3) (u v u_inv v_inv : Nat) (s : Fin ps × Fin pj) : Fin ps × Fin pj :=
  let e := d3Add ps pj u_inv v_inv v s.1.val
  let diff := (s.2.val + pj - e) % pj
  (s.1, ⟨(c3MulInv pj u v s.1.val * diff) % pj, Nat.mod_lt _ (by omega)⟩)

def c3W2_inv {ps pj : Nat} (hpj : pj ≥ 3) (v u_inv v_inv : Nat) (s : Fin ps × Fin pj) : Fin ps × Fin pj :=
  let e := d3Add ps pj u_inv v_inv v s.1.val
  (s.1, ⟨(c3Mul pj u_inv v_inv s.1.val * s.2.val + e) % pj, Nat.mod_lt _ (by omega)⟩)

private theorem mul_mod_inv_cancel {m a a_inv x : Nat} (_hm : 0 < m)
    (hinv : a * a_inv % m = 1) :
    (a * ((a_inv * x) % m)) % m = x % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
      Nat.mul_mod (a * a_inv), hinv, Nat.one_mul, Nat.mod_mod]

private theorem mul_mod_inv_cancel' {m a a_inv x : Nat} (hm : 0 < m)
    (hinv : a * a_inv % m = 1) :
    (a_inv * ((a * x) % m)) % m = x % m := by
  have hinv' : a_inv * a % m = 1 := by rw [Nat.mul_comm]; exact hinv
  exact mul_mod_inv_cancel hm hinv'

/-- **Theorem 3a (`case3_agl1_monodromy_L2_exact` -- Parametric for ALL `ps ≥ 3, pj ≥ 3`):**
    Given ANY modular-invertible `(u, v)` with `(u + v + ps) % pj = 2 % pj`,
    `c3W1, c3W2` are exact bijections on `Fin ps × Fin pj` and their 2-call `tauS / tauS_inv`
    conjugation computes `(a, x) ↦ (a, (x + Y) mod pj)` identically for every `(a, x, Y)`. -/
theorem case3_agl1_monodromy_L2_exact
    (ps pj : Nat) (hps : ps ≥ 3) (hpj : pj ≥ 3)
    (u v u_inv v_inv : Nat)
    (hu : u * u_inv % pj = 1)
    (hv : v * v_inv % pj = 1)
    (hsum : (u + v + ps) % pj = 2 % pj) :
    (∀ s : Fin ps × Fin pj, c3W1_inv hpj u_inv v_inv (c3W1 hpj u v s) = s) ∧
    (∀ s : Fin ps × Fin pj, c3W1 hpj u v (c3W1_inv hpj u_inv v_inv s) = s) ∧
    (∀ s : Fin ps × Fin pj, c3W2_inv hpj v u_inv v_inv (c3W2 hpj u v u_inv v_inv s) = s) ∧
    (∀ s : Fin ps × Fin pj, c3W2 hpj u v u_inv v_inv (c3W2_inv hpj v u_inv v_inv s) = s) ∧
    (∀ (a : Fin ps) (x : Fin pj) (Y : Bool),
      c3W2_inv hpj v u_inv v_inv
        (tauS_inv (by omega) Y
          (c3W2 hpj u v u_inv v_inv
            (c3W1_inv hpj u_inv v_inv
              (tauS (by omega) Y (c3W1 hpj u v (a, x)))))) =
      (a, ⟨(x.val + if Y then 1 else 0) % pj, Nat.mod_lt _ (by omega)⟩)) := by
  have hps0 : 0 < ps := by omega
  have hpj0 : 0 < pj := by omega
  have hmul_lr : ∀ a : Nat, c3Mul pj u_inv v_inv a * c3MulInv pj u v a % pj = 1 := by
    intro a
    simp only [c3Mul, c3MulInv, beq_iff_eq]
    by_cases h1 : a = 1
    · simp only [h1, ↓reduceIte]
      rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm, hu]
    · by_cases h2 : a = 2
      · simp only [h2, ↓reduceIte]
        have h21 : (2 : Nat) ≠ 1 := by omega
        simp only [h21, ↓reduceIte]
        rw [Nat.mul_mod (v_inv % pj) (v % pj), Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm, hv]
      · simp only [h1, h2, ↓reduceIte, Nat.one_mul]; exact Nat.mod_eq_of_lt (by omega)
  have hW1_l : ∀ s : Fin ps × Fin pj, c3W1_inv hpj u_inv v_inv (c3W1 hpj u v s) = s := by
    rintro ⟨a, x⟩; simp only [c3W1_inv, c3W1]; apply Prod.ext; · rfl
    apply Fin.ext; dsimp only
    rw [mul_mod_inv_cancel hpj0 (hmul_lr a.val), Nat.mod_eq_of_lt x.isLt]
  have hW1_r : ∀ s : Fin ps × Fin pj, c3W1 hpj u v (c3W1_inv hpj u_inv v_inv s) = s := by
    rintro ⟨a, x⟩; simp only [c3W1_inv, c3W1]; apply Prod.ext; · rfl
    apply Fin.ext; dsimp only
    rw [mul_mod_inv_cancel' hpj0 (hmul_lr a.val), Nat.mod_eq_of_lt x.isLt]
  have hd3_lt : ∀ a : Nat, d3Add ps pj u_inv v_inv v a < pj := by
    intro a; simp only [d3Add, beq_iff_eq]
    split
    · omega
    · split
      · exact Nat.mod_lt _ hpj0
      · split
        · exact Nat.mod_lt _ hpj0
        · exact Nat.mod_lt _ hpj0
  have hW2_l : ∀ s : Fin ps × Fin pj, c3W2_inv hpj v u_inv v_inv (c3W2 hpj u v u_inv v_inv s) = s := by
    rintro ⟨a, x⟩; simp only [c3W2_inv, c3W2]; apply Prod.ext; · rfl
    apply Fin.ext
    let e := d3Add ps pj u_inv v_inv v a.val
    have he : e < pj := hd3_lt a.val
    change (c3Mul pj u_inv v_inv a.val * ((c3MulInv pj u v a.val * ((x.val + pj - e) % pj)) % pj) + e) % pj = x.val
    rw [Nat.add_mod, mul_mod_inv_cancel hpj0 (hmul_lr a.val), Nat.mod_mod, ← Nat.add_mod]
    have h1 : x.val + pj - e + e = x.val + pj := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  have hW2_r : ∀ s : Fin ps × Fin pj, c3W2 hpj u v u_inv v_inv (c3W2_inv hpj v u_inv v_inv s) = s := by
    rintro ⟨a, x⟩; simp only [c3W2_inv, c3W2]; apply Prod.ext; · rfl
    apply Fin.ext
    let e := d3Add ps pj u_inv v_inv v a.val
    have he : e < pj := hd3_lt a.val
    change (c3MulInv pj u v a.val * (((c3Mul pj u_inv v_inv a.val * x.val + e) % pj + pj - e) % pj)) % pj = x.val
    have hdiff : ((c3Mul pj u_inv v_inv a.val * x.val + e) % pj + pj - e) % pj =
                 (c3Mul pj u_inv v_inv a.val * x.val) % pj := by
      have h1 : (c3Mul pj u_inv v_inv a.val * x.val + e) % pj + pj - e =
                (c3Mul pj u_inv v_inv a.val * x.val + e) % pj + (pj - e) := by omega
      rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : c3Mul pj u_inv v_inv a.val * x.val + e + (pj - e) =
                c3Mul pj u_inv v_inv a.val * x.val + pj := by omega
      rw [h2, Nat.add_mod_right]
    rw [hdiff, mul_mod_inv_cancel' hpj0 (hmul_lr a.val), Nat.mod_eq_of_lt x.isLt]
  refine ⟨hW1_l, hW1_r, hW2_l, hW2_r, ?_⟩
  intro a x Y
  have ha := a.isLt
  have hx := x.isLt
  cases Y
  · -- Y = false
    have ht1 : tauS hps0 false (c3W1 hpj u v (a, x)) = c3W1 hpj u v (a, x) := by
      simp only [tauS, c3W1]; apply Prod.ext
      · apply Fin.ext; simp [Nat.mod_eq_of_lt ha]
      · rfl
    rw [ht1, hW1_l]
    have ht2 : tauS_inv hps0 false (c3W2 hpj u v u_inv v_inv (a, x)) = c3W2 hpj u v u_inv v_inv (a, x) := by
      simp only [tauS_inv, c3W2]; apply Prod.ext
      · apply Fin.ext
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.add_mod_right,
          Nat.mod_eq_of_lt ha]
      · rfl
    rw [ht2, hW2_l]
    apply Prod.ext; · rfl
    apply Fin.ext; simp [Nat.mod_eq_of_lt hx]
  · -- Y = true
    have ha_back : ((a.val + 1) % ps + ps - 1) % ps = a.val := by
      by_cases hlast : a.val + 1 = ps
      · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · have hlt : a.val + 1 < ps := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have h1 : a.val + 1 + ps - 1 = a.val + ps := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    simp only [c3W1, c3W1_inv, c3W2, c3W2_inv, tauS, tauS_inv, ↓reduceIte]
    apply Prod.ext
    · apply Fin.ext; exact ha_back
    · apply Fin.ext
      simp only [ha_back]
      let b := (a.val + 1) % ps
      have hb_def : b = (a.val + 1) % ps := rfl
      have heb_lt : d3Add ps pj u_inv v_inv v b < pj := hd3_lt b
      suffices hrec : (c3Mul pj u_inv v_inv a.val * (c3MulInv pj u v b * d3Add ps pj u_inv v_inv v b) + 1) % pj =
                      d3Add ps pj u_inv v_inv v a.val % pj by
        let ma := c3Mul pj u_inv v_inv a.val
        let mai := c3MulInv pj u v a.val
        let mb := c3Mul pj u_inv v_inv b
        let mbi := c3MulInv pj u v b
        let ea := d3Add ps pj u_inv v_inv v a.val
        let eb := d3Add ps pj u_inv v_inv v b
        change (ma * ((mbi * (((mb * ((mai * x.val) % pj)) % pj + pj - eb) % pj)) % pj) + ea) % pj = (x.val + 1) % pj
        have hstep1 :
            (ma * ((mbi * (((mb * ((mai * x.val) % pj)) % pj + pj - eb) % pj)) % pj) + ea) % pj =
            (ma * (mbi * ((mb * (mai * x.val)) % pj + (pj - eb))) + ea) % pj := by
          have hsub : (mb * ((mai * x.val) % pj)) % pj + pj - eb =
                      (mb * ((mai * x.val) % pj)) % pj + (pj - eb) := by omega
          rw [hsub]
          have hmb_in : (mb * ((mai * x.val) % pj)) % pj = (mb * (mai * x.val)) % pj := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          rw [hmb_in]
          rw [Nat.add_mod (ma * _), Nat.mul_mod ma, Nat.mod_mod, ← Nat.mul_mod ma,
              ← Nat.mul_assoc ma mbi,
              Nat.mul_mod (ma * mbi), Nat.mod_mod, ← Nat.mul_mod (ma * mbi),
              Nat.mul_assoc ma mbi, ← Nat.add_mod]
        rw [hstep1]
        rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc]
        have hterm1 : (ma * (mbi * ((mb * (mai * x.val)) % pj))) % pj = x.val % pj := by
          rw [Nat.mul_mod ma, mul_mod_inv_cancel' hpj0 (hmul_lr b),
              ← Nat.mul_mod ma (mai * x.val), ← Nat.mul_assoc,
              Nat.mul_mod (ma * mai), hmul_lr a.val, Nat.one_mul, Nat.mod_mod]
        have hterm2 : (ma * (mbi * (pj - eb)) + ea) % pj = 1 % pj := by
          rw [Nat.add_mod, ← hrec, ← Nat.add_mod]
          have hcomb : ma * (mbi * (pj - eb)) + (ma * (mbi * eb) + 1) =
                       1 + (ma * mbi) * pj := by
            have h1 : mbi * (pj - eb) + mbi * eb = mbi * pj := by
              rw [← Nat.mul_add]; congr 1; omega
            have h2 : ma * (mbi * (pj - eb)) + ma * (mbi * eb) = ma * (mbi * pj) := by
              rw [← Nat.mul_add, h1]
            have h3 : ma * (mbi * pj) = (ma * mbi) * pj := (Nat.mul_assoc ma mbi pj).symm
            omega
          rw [hcomb, Nat.add_mul_mod_self_right]
        rw [Nat.add_mod, hterm1, hterm2, ← Nat.add_mod]
      -- Now verify the 4-branch recurrence `hrec`!
      by_cases ha0 : a.val = 0
      · have hb1 : b = 1 := by rw [hb_def, ha0]; exact Nat.mod_eq_of_lt (by omega)
        rw [hb1, ha0]
        simp only [c3Mul, c3MulInv, d3Add, beq_iff_eq]
        have h01 : (0 : Nat) ≠ 1 := by omega
        have h02 : (0 : Nat) ≠ 2 := by omega
        have h10 : (1 : Nat) ≠ 0 := by omega
        simp only [h01, h02, h10, ↓reduceIte, Nat.one_mul]
        rw [Nat.add_mod, Nat.mul_mod (u % pj), Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod u,
            Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.add_mod]
        rw [Nat.add_mod (u * u_inv * (ps - 3 + v) + u) 1,
            Nat.add_mod (u * u_inv * (ps - 3 + v)) u,
            Nat.mul_mod (u * u_inv), hu, Nat.one_mul, Nat.mod_mod,
            ← Nat.add_mod (ps - 3 + v) u, ← Nat.add_mod]
        have hre : ps - 3 + v + u + 1 = u + v + ps - 2 := by omega
        rw [hre]
        have h2lt : 2 < pj := by omega
        rw [Nat.mod_eq_of_lt h2lt] at hsum
        have hdm := Nat.div_add_mod (u + v + ps) pj
        rw [hsum] at hdm
        have hsub_eq : u + v + ps - 2 = pj * ((u + v + ps) / pj) := by omega
        rw [hsub_eq, Nat.mul_mod_right]
        rfl
      · by_cases ha1 : a.val = 1
        · have hb2 : b = 2 := by rw [hb_def, ha1]; exact Nat.mod_eq_of_lt (by omega)
          rw [hb2, ha1]
          simp only [c3Mul, c3MulInv, d3Add, beq_iff_eq]
          have h10 : (1 : Nat) ≠ 0 := by omega
          have h21 : (2 : Nat) ≠ 1 := by omega
          have h20 : (2 : Nat) ≠ 0 := by omega
          simp only [h10, h21, h20, ↓reduceIte]
          rw [Nat.mod_mod (u_inv * (ps - 3 + v) + 1) pj]
          rw [Nat.add_mod, Nat.mul_mod (u_inv % pj), Nat.mod_mod,
              Nat.mul_mod (v % pj), Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod v,
              Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc,
              Nat.add_mod (v * v_inv * _), Nat.mul_mod (v * v_inv), hv, Nat.one_mul,
              Nat.mod_mod, ← Nat.add_mod (ps - 3) v, ← Nat.mul_mod u_inv (ps - 3 + v), ← Nat.add_mod]
        · by_cases ha2 : a.val = 2
          · by_cases hps3 : ps = 3
            · have hb0 : b = 0 := by rw [hb_def, ha2, hps3]
              rw [ha2, hb0, hps3]
              simp only [c3Mul, c3MulInv, d3Add, beq_iff_eq, ↓reduceIte]
              have hne20 : (2 : Nat) ≠ 0 := by omega
              have hne21 : (2 : Nat) ≠ 1 := by omega
              have hne01 : (0 : Nat) ≠ 1 := by omega
              have hne02 : (0 : Nat) ≠ 2 := by omega
              simp only [hne20, hne21, hne01, hne02, ↓reduceIte, Nat.sub_self, Nat.mul_zero,
                Nat.zero_add, Nat.mod_mod]
            · have hb3 : b = 3 := by rw [hb_def, ha2]; exact Nat.mod_eq_of_lt (by omega)
              rw [ha2, hb3]
              simp only [c3Mul, c3MulInv, d3Add, beq_iff_eq]
              have hne20 : (2 : Nat) ≠ 0 := by omega
              have hne21 : (2 : Nat) ≠ 1 := by omega
              have hne30 : (3 : Nat) ≠ 0 := by omega
              have hne31 : (3 : Nat) ≠ 1 := by omega
              have hne32 : (3 : Nat) ≠ 2 := by omega
              simp only [hne20, hne21, hne30, hne31, hne32, ↓reduceIte, Nat.one_mul, Nat.mod_mod]
              rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
          · -- a ≥ 3
            have hge3 : a.val ≥ 3 := by omega
            have hma : c3Mul pj u_inv v_inv a.val = 1 := by
              simp only [c3Mul, beq_iff_eq, ha1, ha2, ↓reduceIte]
            have hea : d3Add ps pj u_inv v_inv v a.val = (ps - a.val) % pj := by
              simp only [d3Add, beq_iff_eq, ha0, ha1, ha2, ↓reduceIte]
            rw [hma, hea, Nat.one_mul, Nat.mod_mod]
            by_cases hlast : a.val + 1 = ps
            · have hb0 : b = 0 := by rw [hb_def, hlast, Nat.mod_self]
              rw [hb0]
              simp only [c3MulInv, d3Add, beq_iff_eq]
              have h01 : (0 : Nat) ≠ 1 := by omega
              have h02 : (0 : Nat) ≠ 2 := by omega
              simp only [h01, h02, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
              have h1 : ps - a.val = 1 := by omega
              rw [h1]
            · have hbnxt : b = a.val + 1 := by rw [hb_def]; exact Nat.mod_eq_of_lt (by omega)
              rw [hbnxt]
              have h1 : a.val + 1 ≠ 0 := by omega
              have h2 : a.val + 1 ≠ 1 := by omega
              have h3 : a.val + 1 ≠ 2 := by omega
              simp only [c3MulInv, d3Add, beq_iff_eq, h1, h2, h3, ↓reduceIte, Nat.one_mul]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have hsub : ps - (a.val + 1) + 1 = ps - a.val := by omega
              rw [hsub]

/-- Pure Lean 4 Extended Euclidean Algorithm (zero external imports!). -/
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

/-- Pure Lean 4 modular inverse from our self-contained Extended Euclidean Algorithm:
    for any `m ≥ 2` and `x` with `Nat.gcd x m = 1`, there exists `y` with `x * y % m = 1`. -/
private theorem exists_mod_inv_of_gcd_one (m x : Nat) (hm : m ≥ 2) (hg : Nat.gcd x m = 1) :
    ∃ y : Nat, x * y % m = 1 := by
  have hbez := extGcd_spec x m
  rw [hg] at hbez
  let a : Int := (extGcd x m).1
  let b : Int := (extGcd x m).2
  let yInt : Int := a % (m : Int)
  have hy_nonneg : 0 ≤ yInt := Int.emod_nonneg a (by omega)
  refine ⟨yInt.toNat, ?_⟩
  have hy_eq : (yInt.toNat : Int) = yInt := Int.toNat_of_nonneg hy_nonneg
  have hmod : ((x * yInt.toNat : Nat) : Int) % (m : Int) = (1 : Int) := by
    rw [Int.natCast_mul, hy_eq]
    have h1 : ((x : Int) * (a % (m : Int))) % (m : Int) = ((x : Int) * a) % (m : Int) := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1]
    have hbez' : (x : Int) * a + (m : Int) * b = 1 := hbez
    have h2 : (x : Int) * a = 1 - (m : Int) * b := by omega
    rw [h2]
    have h3 : (1 - (m : Int) * b) % (m : Int) = (1 : Int) % (m : Int) := by
      have hsub : 1 - (m : Int) * b = 1 + (m : Int) * (-b) := by
        rw [Int.mul_neg]; omega
      rw [hsub, Int.add_mul_emod_self_left]
    rw [h3]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hcast : (((x * yInt.toNat) % m : Nat) : Int) = ((x * yInt.toNat : Nat) : Int) % (m : Int) :=
    Int.natCast_emod (x * yInt.toNat) m
  omega

/-- **Theorem 3b (`agl1_uv_exists_all_odd_primes` -- Explicit 3-Branch `(u, v)` Existence):**
    For EVERY `ps ≥ 3` and EVERY odd prime `pj ≥ 3` (stated directly via primality
    `∀ d, 1 < d → d < pj → pj % d ≠ 0`), our explicit 3-branch choice produces
    `(u, v, u_inv, v_inv)` satisfying ALL hypotheses of `case3_agl1_monodromy_L2_exact`! -/
theorem agl1_uv_exists_all_odd_primes (ps pj : Nat) (_hps : ps ≥ 3) (hpj : pj ≥ 3)
    (hodd : pj % 2 = 1) (hprime : ∀ d, 1 < d → d < pj → pj % d ≠ 0) :
    ∃ u v u_inv v_inv : Nat,
      u * u_inv % pj = 1 ∧ v * v_inv % pj = 1 ∧ (u + v + ps) % pj = 2 % pj := by
  have hpj_inv_minus1 : (pj - 1) * (pj - 1) % pj = 1 := by
    have h : (pj - 1) * (pj - 1) = 1 + (pj - 2) * pj := by
      have h1 : (pj - 1) * (pj - 1) + 2 * pj - 1 = pj * pj := by
        have := Nat.sub_add_cancel (show 1 ≤ pj by omega)
        have hsq : pj * pj = (pj - 1) * (pj - 1) + (pj - 1) + (pj - 1) + 1 := by
          calc pj * pj = ((pj - 1) + 1) * ((pj - 1) + 1) := by rw [this]
            _ = (pj - 1) * (pj - 1) + (pj - 1) + (pj - 1) + 1 := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        omega
      have h2 : (pj - 2) * pj + 2 * pj = pj * pj := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    rw [h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  let c := (2 + pj - ps % pj) % pj
  have hc_def : c = (2 + pj - ps % pj) % pj := rfl
  have hps_mod : ps % pj < pj := Nat.mod_lt _ (by omega)
  have hc_sum : (c + ps) % pj = 2 % pj := by
    rw [hc_def, Nat.add_mod, Nat.mod_mod]
    have h2 : ((2 + pj - ps % pj) % pj + ps % pj) % pj = ((2 + pj - ps % pj) + ps % pj) % pj := by
      rw [Nat.add_mod (2 + pj - ps % pj) (ps % pj), Nat.mod_mod]
    rw [h2]
    have h1 : (2 + pj - ps % pj) + ps % pj = 2 + pj := by omega
    rw [h1, Nat.add_mod_right]
  by_cases hc0 : c = 0
  · refine ⟨1, pj - 1, 1, pj - 1, Nat.mod_eq_of_lt (by omega), hpj_inv_minus1, ?_⟩
    have h1 : 1 + (pj - 1) + ps = ps + pj := by omega
    rw [h1, Nat.add_mod_right]
    rw [hc0, Nat.zero_add] at hc_sum; exact hc_sum
  · by_cases hc1 : c = 1
    · refine ⟨2, pj - 1, (pj + 1) / 2, pj - 1, ?_, hpj_inv_minus1, ?_⟩
      · have h2 : 2 * ((pj + 1) / 2) = 1 + pj := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have h1 : 2 + (pj - 1) + ps = (1 + ps) + pj := by omega
        rw [h1, Nat.add_mod_right]
        rw [hc1] at hc_sum; exact hc_sum
    · -- 2 ≤ c < pj, so 1 ≤ c - 1 < pj
      have hc_lt : c < pj := Nat.mod_lt _ (by omega)
      have hv_pos : 0 < c - 1 := by omega
      have hv_lt : c - 1 < pj := by omega
      have hgcd : Nat.gcd (c - 1) pj = 1 := by
        let g := Nat.gcd (c - 1) pj
        have hgd1 : g ∣ (c - 1) := Nat.gcd_dvd_left (c - 1) pj
        have hgd2 : g ∣ pj := Nat.gcd_dvd_right (c - 1) pj
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left pj hv_pos
        have hg_le : g ≤ c - 1 := Nat.le_of_dvd hv_pos hgd1
        have hg_lt : g < pj := by omega
        by_cases hg1 : g = 1
        · exact hg1
        · exfalso
          have hmod0 : pj % g = 0 := Nat.mod_eq_zero_of_dvd hgd2
          exact hprime g (by omega) hg_lt hmod0
      obtain ⟨v_inv, hv_inv⟩ := exists_mod_inv_of_gcd_one pj (c - 1) (by omega) hgcd
      refine ⟨1, c - 1, 1, v_inv, Nat.mod_eq_of_lt (by omega), hv_inv, ?_⟩
      have h1 : 1 + (c - 1) + ps = c + ps := by omega
      rw [h1]; exact hc_sum


/-! ## Section 4: Theorem 4 -- Exact `L = 1` Order Obstruction (`ps % pj ≠ 0`) -/

/-- `k`-fold iteration of an endomorphism `f : α → α`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

private theorem iter_conj {α : Type} (U U_inv f g : α → α)
    (hright : ∀ s, U (U_inv s) = s)
    (hconj : ∀ s, U_inv (f (U s)) = g s) :
    ∀ k s, iter f k (U s) = U (iter g k s)
  | 0, _ => rfl
  | k + 1, s => by
      simp only [iter]
      rw [iter_conj U U_inv f g hright hconj k s]
      have h := congrArg U (hconj (iter g k s))
      rw [hright] at h
      exact h

/-- Unit shift on the first coordinate of `Fin ps × Fin pj`. -/
def tauS1 {ps pj : Nat} (hps : 0 < ps) (s : Fin ps × Fin pj) : Fin ps × Fin pj :=
  (⟨(s.1.val + 1) % ps, Nat.mod_lt _ hps⟩, s.2)

/-- Unit shift on the second coordinate of `Fin ps × Fin pj`. -/
def tauJ1 {ps pj : Nat} (hpj : 0 < pj) (s : Fin ps × Fin pj) : Fin ps × Fin pj :=
  (s.1, ⟨(s.2.val + 1) % pj, Nat.mod_lt _ hpj⟩)

private theorem iter_tauS1 {ps pj : Nat} (hps : 0 < ps) (k : Nat) (a : Fin ps) (x : Fin pj) :
    iter (tauS1 hps) k (a, x) = (⟨(a.val + k) % ps, Nat.mod_lt _ hps⟩, x) := by
  induction k with
  | zero =>
      simp only [iter, Nat.add_zero]
      apply Prod.ext
      · apply Fin.ext; exact (Nat.mod_eq_of_lt a.isLt).symm
      · rfl
  | succ k ih =>
      simp only [iter]
      rw [ih]
      simp only [tauS1]
      apply Prod.ext
      · apply Fin.ext; dsimp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      · rfl

private theorem iter_tauJ1 {ps pj : Nat} (hpj : 0 < pj) (k : Nat) (a : Fin ps) (x : Fin pj) :
    iter (tauJ1 hpj) k (a, x) = (a, ⟨(x.val + k) % pj, Nat.mod_lt _ hpj⟩) := by
  induction k with
  | zero =>
      simp only [iter, Nat.add_zero]
      apply Prod.ext
      · rfl
      · apply Fin.ext; exact (Nat.mod_eq_of_lt x.isLt).symm
  | succ k ih =>
      simp only [iter]
      rw [ih]
      simp only [tauJ1]
      apply Prod.ext
      · rfl
      · apply Fin.ext; dsimp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- **Theorem 4 (`L1_order_obstruction` -- Parametric for ALL `ps ≥ 2, pj ≥ 2` with `ps % pj ≠ 0`):**
    NO bijection `U, U_inv` on `Fin ps × Fin pj` conjugates `tau_s` to `tau_j`. -/
theorem L1_order_obstruction (ps pj : Nat) (hps : ps ≥ 2) (hpj : pj ≥ 2) (hndiv : ps % pj ≠ 0) :
    ¬ ∃ (U U_inv : Fin ps × Fin pj → Fin ps × Fin pj),
        (∀ s, U_inv (U s) = s) ∧
        (∀ s, U (U_inv s) = s) ∧
        (∀ s, U_inv (tauS1 (by omega) (U s)) = tauJ1 (by omega) s) := by
  rintro ⟨U, U_inv, hleft, hright, hconj⟩
  have hps0 : 0 < ps := by omega
  have hpj0 : 0 < pj := by omega
  let s0 : Fin ps × Fin pj := (⟨0, hps0⟩, ⟨0, hpj0⟩)
  have hit := iter_conj U U_inv (tauS1 hps0) (tauJ1 hpj0) hright hconj ps s0
  have hU_ps : iter (tauS1 hps0) ps (U s0) = U s0 := by
    rcases hUs : U s0 with ⟨a, x⟩
    rw [iter_tauS1 hps0 ps a x]
    apply Prod.ext
    · apply Fin.ext; dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    · rfl
  rw [hU_ps] at hit
  have hEq := congrArg U_inv hit
  rw [hleft s0, hleft] at hEq
  rw [iter_tauJ1 hpj0 ps ⟨0, hps0⟩ ⟨0, hpj0⟩] at hEq
  have h2 := congrArg (fun p : Fin ps × Fin pj => p.2.val) hEq
  simp only [Nat.zero_add] at h2
  exact hndiv h2.symm


/-! ## Section 5: Theorem 5 -- Exact `odd → F_2` Permutation-Parity Obstruction (ALL `L : Nat`!) -/

/-- Bundled bijection on a type `α`. -/
structure Bij (α : Type) where
  toFun : α → α
  invFun : α → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

def Bij.id (α : Type) : Bij α :=
  ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

def Bij.comp {α : Type} (g f : Bij α) : Bij α :=
  ⟨fun x => g.toFun (f.toFun x),
   fun x => f.invFun (g.invFun x),
   fun x => by simp [g.left_inv, f.left_inv],
   fun x => by simp [f.right_inv, g.right_inv]⟩

def Bij.inv {α : Type} (f : Bij α) : Bij α :=
  ⟨f.invFun, f.toFun, f.right_inv, f.left_inv⟩

def Bij.conj {α : Type} (w t : Bij α) : Bij α :=
  Bij.comp (Bij.inv w) (Bij.comp t w)

/-- Pure-`Nat` list summation (self-contained, zero imports). -/
def sumList {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + sumList xs f

private theorem sumList_append {α : Type} (l1 l2 : List α) (f : α → Nat) :
    sumList (l1 ++ l2) f = sumList l1 f + sumList l2 f := by
  induction l1 with
  | nil => simp [sumList]
  | cons x xs ih => simp only [List.cons_append, sumList, ih, Nat.add_assoc]

private theorem sumList_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    sumList (l.map g) f = sumList l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumList, ih]

private theorem sumList_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    sumList (l.flatMap g) f = sumList l (fun x => sumList (g x) f) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, sumList_append, sumList, ih]

private theorem sumList_add {α : Type} (l : List α) (f g : α → Nat) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumList, ih]; omega

private theorem sumList_zero {α : Type} (l : List α) :
    sumList l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp only [sumList, Nat.zero_add, ih]

private theorem sumList_const {α : Type} (l : List α) (c : Nat) :
    sumList l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumList]
  | cons _ xs ih => simp only [sumList, List.length_cons, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem sumList_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    sumList la (fun a => sumList lb (fun b => f a b)) =
    sumList lb (fun b => sumList la (fun a => f a b)) := by
  induction la with
  | nil => simp only [sumList, sumList_zero]
  | cons a as ih =>
      simp only [sumList, ih, ← sumList_add]

private theorem sumList_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [sumList]
      rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem sumList_filter {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    sumList (l.filter p) f = sumList l (fun x => if p x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      cases hpx : p x <;> simp [List.filter, hpx, sumList, ih]

private theorem sumList_ite_eq_of_nodup {α : Type} [DecidableEq α] :
    (l : List α) → l.Nodup → (y : α) → y ∈ l → (v : Nat) →
    sumList l (fun x => if x = y then v else 0) = v
  | [], _, _, hy, _ => by simp at hy
  | x :: xs, hnd, y, hy, v => by
      rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd_xs⟩
      simp only [sumList]
      by_cases hxy : x = y
      · subst hxy
        have hzero : sumList xs (fun z => if z = x then v else 0) = 0 := by
          rw [sumList_congr (g := fun _ => 0)]
          · exact sumList_zero xs
          · intro z hz
            have hne : z ≠ x := fun h => hx_not (h ▸ hz)
            simp [hne]
        simp [hzero]
      · simp only [hxy, ↓reduceIte, Nat.zero_add]
        have hy_xs : y ∈ xs := by
          rcases List.mem_cons.mp hy with rfl | hmem
          · exact absurd rfl hxy
          · exact hmem
        exact sumList_ite_eq_of_nodup xs hnd_xs y hy_xs v

/-- Any bijection on a `Nodup` list preserves `sumList`! -/
private theorem sumList_bij {α : Type} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (Φ Φ_inv : α → α)
    (hmem : ∀ x ∈ l, Φ x ∈ l)
    (hmem_inv : ∀ y ∈ l, Φ_inv y ∈ l)
    (hleft : ∀ x ∈ l, Φ_inv (Φ x) = x)
    (hright : ∀ y ∈ l, Φ (Φ_inv y) = y)
    (h : α → Nat) :
    sumList l (fun x => h (Φ x)) = sumList l h := by
  have h1 : sumList l (fun x => h (Φ x)) =
      sumList l (fun x => sumList l (fun y => if y = Φ x then h y else 0)) := by
    apply sumList_congr; intro x hx
    have hEq := sumList_ite_eq_of_nodup l hnd (Φ x) (hmem x hx) (h (Φ x))
    symm
    calc sumList l (fun y => if y = Φ x then h y else 0)
        = sumList l (fun y => if y = Φ x then h (Φ x) else 0) := by
            apply sumList_congr; intro y _
            by_cases heq : y = Φ x
            · simp [heq]
            · simp [heq]
      _ = h (Φ x) := hEq
  rw [h1, sumList_swap]
  apply sumList_congr; intro y hy
  have h2 : sumList l (fun x => if y = Φ x then h y else 0) =
      sumList l (fun x => if x = Φ_inv y then h y else 0) := by
    apply sumList_congr; intro x hx
    by_cases hxy : y = Φ x
    · have hx' : x = Φ_inv y := by rw [hxy, hleft x hx]
      rw [ite_eq_left_iff.mpr (fun h => absurd hxy h),
          ite_eq_left_iff.mpr (fun h => absurd hx' h)]
    · have hx' : x ≠ Φ_inv y := by
        intro heq; apply hxy; rw [heq, hright y hy]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hxy),
          ite_eq_right_iff.mpr (fun h => absurd h hx')]
  rw [h2]
  exact sumList_ite_eq_of_nodup l hnd (Φ_inv y) (hmem_inv y hy) (h y)

/-- All strictly ordered pairs `(i, j) ∈ Fin n × Fin n` with `i < j`. -/
def orderedPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun i =>
    ((List.finRange n).filter (fun j => decide (i.val < j.val))).map (fun j => (i, j)))

private theorem mem_orderedPairs {n : Nat} (p : Fin n × Fin n) :
    p ∈ orderedPairs n ↔ p.1.val < p.2.val := by
  rcases p with ⟨i, j⟩
  simp only [orderedPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨i', ⟨j', hlt, heq⟩⟩
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    subst h1; subst h2; exact hlt
  · intro hlt
    exact ⟨i, ⟨j, hlt, rfl⟩⟩

private theorem nodup_map_inj {α β : Type} (f : α → β)
    (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
      rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_map_inj f hinj has⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
      exact ha ((hinj b a hfb) ▸ hb)

private theorem nodup_orderedPairs (n : Nat) : (orderedPairs n).Nodup := by
  unfold orderedPairs
  have hdisj : ∀ (l : List (Fin n)), l.Nodup →
      (l.flatMap (fun i =>
        ((List.finRange n).filter (fun j => decide (i.val < j.val))).map (fun j => (i, j)))).Nodup := by
    intro l hnd
    induction l with
    | nil => exact List.nodup_nil
    | cons i is ih =>
        rcases List.nodup_cons.mp hnd with ⟨hi_not, hnd_is⟩
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hnd_is, ?_⟩
        · exact nodup_map_inj (fun j => (i, j)) (fun _ _ hab => congrArg Prod.snd hab)
            ((List.nodup_finRange n).filter _)
        · intro p hp1 p' hp2 heq
          subst heq
          simp only [List.mem_map] at hp1
          rcases hp1 with ⟨j, _, rfl⟩
          simp only [List.mem_flatMap, List.mem_map] at hp2
          rcases hp2 with ⟨i', hi', ⟨j', _, heq'⟩⟩
          have hii : i' = i := congrArg Prod.fst heq'
          exact hi_not (hii ▸ hi')
  exact hdisj (List.finRange n) (List.nodup_finRange n)

/-- Exact inversion count of `f : Fin n → Fin n` over all `i < j`. -/
def invCount {n : Nat} (f : Fin n → Fin n) : Nat :=
  sumList (orderedPairs n) (fun p => if (f p.2).val < (f p.1).val then 1 else 0)

/-- Permutation sign (`true` = odd permutation, `false` = even permutation). -/
def isOddPerm {n : Nat} (f : Fin n → Fin n) : Bool :=
  decide (invCount f % 2 = 1)

private theorem sumList_xor_mod2 {α : Type} (l : List α) (a b : α → Bool) :
    sumList l (fun x => if xor (a x) (b x) then 1 else 0) % 2 =
    (sumList l (fun x => if a x then 1 else 0) + sumList l (fun x => if b x then 1 else 0)) % 2 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [sumList]
      have hpt : (if xor (a x) (b x) then 1 else 0) % 2 =
                 ((if a x then 1 else 0) + (if b x then 1 else 0)) % 2 := by
        cases a x <;> cases b x <;> rfl
      omega

/-- **Exact Permutation-Sign Homomorphism on `Sym(Fin n)` (ALL `n : Nat`):**
    For ANY two bijections `f, g : Bij (Fin n)`,
    `isOddPerm (f ∘ g) = xor (isOddPerm f) (isOddPerm g)`! -/
theorem isOddPerm_comp {n : Nat} (f g : Bij (Fin n)) :
    isOddPerm (Bij.comp f g).toFun = xor (isOddPerm f.toFun) (isOddPerm g.toFun) := by
  let Φ : Fin n × Fin n → Fin n × Fin n := fun p =>
    if (g.toFun p.1).val < (g.toFun p.2).val then (g.toFun p.1, g.toFun p.2)
    else (g.toFun p.2, g.toFun p.1)
  let Φ_inv : Fin n × Fin n → Fin n × Fin n := fun p =>
    if (g.invFun p.1).val < (g.invFun p.2).val then (g.invFun p.1, g.invFun p.2)
    else (g.invFun p.2, g.invFun p.1)
  have hg_inj : ∀ u v : Fin n, g.toFun u = g.toFun v → u = v := by
    intro u v h; have := congrArg g.invFun h; rwa [g.left_inv, g.left_inv] at this
  have hginv_inj : ∀ u v : Fin n, g.invFun u = g.invFun v → u = v := by
    intro u v h; have := congrArg g.toFun h; rwa [g.right_inv, g.right_inv] at this
  have hf_inj : ∀ u v : Fin n, f.toFun u = f.toFun v → u = v := by
    intro u v h; have := congrArg f.invFun h; rwa [f.left_inv, f.left_inv] at this
  -- Pointwise identity on `orderedPairs n`:
  have hpt : ∀ p ∈ orderedPairs n,
      (if (f.toFun (g.toFun p.2)).val < (f.toFun (g.toFun p.1)).val then 1 else 0) =
      (if xor (decide ((g.toFun p.2).val < (g.toFun p.1).val))
              (decide ((f.toFun (Φ p).2).val < (f.toFun (Φ p).1).val)) then 1 else 0) := by
    intro p hp
    have hlt : p.1.val < p.2.val := (mem_orderedPairs p).mp hp
    have hne : p.1 ≠ p.2 := fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt
    have hgne : (g.toFun p.1).val ≠ (g.toFun p.2).val :=
      fun h => hne (hg_inj _ _ (Fin.ext h))
    have hfgne : (f.toFun (g.toFun p.1)).val ≠ (f.toFun (g.toFun p.2)).val :=
      fun h => hne (hg_inj _ _ (hf_inj _ _ (Fin.ext h)))
    by_cases h12 : (g.toFun p.1).val < (g.toFun p.2).val
    · have h21 : ¬ ((g.toFun p.2).val < (g.toFun p.1).val) := by omega
      simp only [Φ, h12, h21, ↓reduceIte, decide_false, Bool.false_xor]
      by_cases hf : (f.toFun (g.toFun p.2)).val < (f.toFun (g.toFun p.1)).val <;> simp [hf]
    · have h21 : (g.toFun p.2).val < (g.toFun p.1).val := by omega
      simp only [Φ, h12, h21, ↓reduceIte, decide_true, Bool.true_xor]
      by_cases hf : (f.toFun (g.toFun p.2)).val < (f.toFun (g.toFun p.1)).val
      · have hf' : ¬ ((f.toFun (g.toFun p.1)).val < (f.toFun (g.toFun p.2)).val) := by omega
        simp [hf, hf']
      · have hf' : (f.toFun (g.toFun p.1)).val < (f.toFun (g.toFun p.2)).val := by omega
        simp [hf, hf']
  -- Φ is a bijection on `orderedPairs n`!
  have hΦ_mem : ∀ p ∈ orderedPairs n, Φ p ∈ orderedPairs n := by
    intro p hp
    have hlt := (mem_orderedPairs p).mp hp
    have hne : p.1 ≠ p.2 := fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt
    have hgne : (g.toFun p.1).val ≠ (g.toFun p.2).val := fun h => hne (hg_inj _ _ (Fin.ext h))
    rw [mem_orderedPairs]
    by_cases h12 : (g.toFun p.1).val < (g.toFun p.2).val
    · simp [Φ, h12]
    · simp only [Φ, h12, ↓reduceIte]; omega
  have hΦinv_mem : ∀ q ∈ orderedPairs n, Φ_inv q ∈ orderedPairs n := by
    intro q hq
    have hlt := (mem_orderedPairs q).mp hq
    have hne : q.1 ≠ q.2 := fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt
    have hgne : (g.invFun q.1).val ≠ (g.invFun q.2).val := fun h => hne (hginv_inj _ _ (Fin.ext h))
    rw [mem_orderedPairs]
    by_cases h12 : (g.invFun q.1).val < (g.invFun q.2).val
    · simp [Φ_inv, h12]
    · simp only [Φ_inv, h12, ↓reduceIte]; omega
  have hΦ_left : ∀ p ∈ orderedPairs n, Φ_inv (Φ p) = p := by
    intro p hp
    have hlt := (mem_orderedPairs p).mp hp
    have hnot : ¬ (p.2.val < p.1.val) := by omega
    by_cases h12 : (g.toFun p.1).val < (g.toFun p.2).val
    · simp [Φ, Φ_inv, h12, g.left_inv, hlt]
    · simp [Φ, Φ_inv, h12, g.left_inv, hnot]
  have hΦ_right : ∀ q ∈ orderedPairs n, Φ (Φ_inv q) = q := by
    intro q hq
    have hlt := (mem_orderedPairs q).mp hq
    have hnot : ¬ (q.2.val < q.1.val) := by omega
    by_cases h12 : (g.invFun q.1).val < (g.invFun q.2).val
    · simp [Φ, Φ_inv, h12, g.right_inv, hlt]
    · simp [Φ, Φ_inv, h12, g.right_inv, hnot]
  have hinv_f :
      sumList (orderedPairs n) (fun p => if decide ((f.toFun (Φ p).2).val < (f.toFun (Φ p).1).val) then 1 else 0) =
      invCount f.toFun := by
    have hb := sumList_bij (orderedPairs n) (nodup_orderedPairs n) Φ Φ_inv
      hΦ_mem hΦinv_mem hΦ_left hΦ_right
      (fun q => if (f.toFun q.2).val < (f.toFun q.1).val then 1 else 0)
    unfold invCount
    rw [← hb]
    apply sumList_congr; intro p _
    by_cases h : (f.toFun (Φ p).2).val < (f.toFun (Φ p).1).val <;> simp [h]
  have hinv_g :
      sumList (orderedPairs n) (fun p => if decide ((g.toFun p.2).val < (g.toFun p.1).val) then 1 else 0) =
      invCount g.toFun := by
    unfold invCount
    apply sumList_congr; intro p _
    by_cases h : (g.toFun p.2).val < (g.toFun p.1).val <;> simp [h]
  have hmod : invCount (Bij.comp f g).toFun % 2 = (invCount g.toFun + invCount f.toFun) % 2 := by
    have heq_comp : invCount (Bij.comp f g).toFun =
        sumList (orderedPairs n) (fun p => if (f.toFun (g.toFun p.2)).val < (f.toFun (g.toFun p.1)).val then 1 else 0) :=
      sumList_congr (fun _ _ => rfl)
    rw [heq_comp, sumList_congr hpt, sumList_xor_mod2, hinv_g, hinv_f]
  unfold isOddPerm
  rw [hmod]
  have h1 : invCount f.toFun % 2 = 0 ∨ invCount f.toFun % 2 = 1 := by omega
  have h2 : invCount g.toFun % 2 = 0 ∨ invCount g.toFun % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2, Nat.add_mod]

private theorem isOddPerm_id (n : Nat) : isOddPerm (Bij.id (Fin n)).toFun = false := by
  unfold isOddPerm
  have h0 : invCount (Bij.id (Fin n)).toFun = 0 := by
    unfold invCount
    rw [sumList_congr (g := fun _ => 0)]
    · exact sumList_zero _
    · intro p hp
      have hlt := (mem_orderedPairs p).mp hp
      have hnot : ¬ (p.2.val < p.1.val) := by omega
      simp [Bij.id, hnot]
  rw [h0]; rfl

private theorem isOddPerm_conj {n : Nat} (w t : Bij (Fin n)) :
    isOddPerm (Bij.conj w t).toFun = isOddPerm t.toFun := by
  have hwinv : isOddPerm (Bij.inv w).toFun = isOddPerm w.toFun := by
    have h := isOddPerm_comp (Bij.inv w) w
    have heq : (Bij.comp (Bij.inv w) w).toFun = (Bij.id (Fin n)).toFun := by
      funext x; exact w.left_inv x
    rw [heq, isOddPerm_id] at h
    cases h1 : isOddPerm (Bij.inv w).toFun <;> cases h2 : isOddPerm w.toFun <;> simp [h1, h2] at h ⊢
  simp only [Bij.conj, isOddPerm_comp, hwinv]
  cases isOddPerm w.toFun <;> cases isOddPerm t.toFun <;> rfl

/-- Double-sum formula for `invCount`. -/
private theorem invCount_eq_double_sum {n : Nat} (f : Fin n → Fin n) :
    invCount f = sumList (List.finRange n) (fun i =>
      sumList (List.finRange n) (fun j =>
        if i.val < j.val then (if (f j).val < (f i).val then 1 else 0) else 0)) := by
  unfold invCount orderedPairs
  rw [sumList_flatMap]
  apply sumList_congr; intro i _
  rw [sumList_map, sumList_filter]
  apply sumList_congr; intro j _
  by_cases h : i.val < j.val <;> simp [h]

/-- Recursive summation `∑_{k < m} f k` on `Nat`. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumNat f k + f k

private theorem sumNat_congr {m : Nat} {f g : Nat → Nat} (h : ∀ k < m, f k = g k) :
    sumNat f m = sumNat g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [sumNat]
      rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

private theorem sumNat_two_mul (m : Nat) (f : Nat → Nat) :
    sumNat f (2 * m) = sumNat (fun a => f (2 * a) + f (2 * a + 1)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2]
      simp only [sumNat, ih, Nat.add_assoc]

private theorem sumList_finRange_eq_sumNat :
    (n : Nat) → (h : Fin n → Nat) →
    sumList (List.finRange n) h = sumNat (fun k => if hk : k < n then h ⟨k, hk⟩ else 0) n
  | 0, _ => rfl
  | n + 1, h => by
      rw [List.finRange_succ_last, sumList_append, sumList_map]
      simp only [sumList, Nat.add_zero, Fin.last]
      rw [sumList_finRange_eq_sumNat n (fun i => h i.castSucc)]
      simp only [sumNat, Nat.lt_succ_self, ↓reduceDIte]
      congr 1
      apply sumNat_congr
      intro k hk
      have hk' : k < n + 1 := Nat.lt_succ_of_lt hk
      simp [hk, hk', Fin.castSucc]

/-- Exact split of a sum over `Fin (2 * m)` into even `2*a` and odd `2*a + 1` indices. -/
private theorem sumList_finRange_two_mul (m : Nat) (h : Fin (2 * m) → Nat) :
    sumList (List.finRange (2 * m)) h =
    sumList (List.finRange m) (fun a =>
      h ⟨2 * a.val, by omega⟩ + h ⟨2 * a.val + 1, by omega⟩) := by
  rw [sumList_finRange_eq_sumNat (2 * m) h, sumNat_two_mul,
      sumList_finRange_eq_sumNat m]
  apply sumNat_congr
  intro a ha
  have h1 : 2 * a < 2 * m := by omega
  have h2 : 2 * a + 1 < 2 * m := by omega
  simp [ha, h1, h2]

/-- Any map `f : Fin Qs → Fin Qs` lifted to `Fin (2 * Qs)` via `(a, b) ↦ (f a, b)`
    (`i ↦ 2 * (f (i / 2)) + i % 2`). -/
def liftFirst {Qs : Nat} (f : Fin Qs → Fin Qs) (i : Fin (2 * Qs)) : Fin (2 * Qs) :=
  ⟨2 * (f ⟨i.val / 2, by omega⟩).val + i.val % 2, by
    have hf := (f ⟨i.val / 2, by omega⟩).isLt
    omega⟩

/-- Every lifted injective first-coordinate permutation `(a, b) ↦ (f a, b)` on `Fin (2 * Qs)` is EVEN! -/
private theorem isOddPerm_liftFirst {Qs : Nat} (f : Fin Qs → Fin Qs)
    (hf_inj : ∀ u v : Fin Qs, f u = f v → u = v) :
    isOddPerm (liftFirst f) = false := by
  suffices hmod : invCount (liftFirst f) % 2 = 0 by
    simp [isOddPerm, hmod]
  rw [invCount_eq_double_sum]
  rw [sumList_finRange_two_mul Qs]
  have hpair : ∀ a : Fin Qs,
      (sumList (List.finRange (2 * Qs)) (fun j =>
        if 2 * a.val < j.val then (if (liftFirst f j).val < (liftFirst f ⟨2 * a.val, by have := a.isLt; omega⟩).val then 1 else 0) else 0) +
       sumList (List.finRange (2 * Qs)) (fun j =>
        if 2 * a.val + 1 < j.val then (if (liftFirst f j).val < (liftFirst f ⟨2 * a.val + 1, by have := a.isLt; omega⟩).val then 1 else 0) else 0)) % 2 = 0 := by
    intro a
    rw [sumList_finRange_two_mul Qs, sumList_finRange_two_mul Qs, ← sumList_add]
    have h4 : ∀ a' : Fin Qs,
        ((if 2 * a.val < 2 * a'.val then (if (liftFirst f ⟨2 * a'.val, by have := a'.isLt; omega⟩).val < (liftFirst f ⟨2 * a.val, by have := a.isLt; omega⟩).val then 1 else 0) else 0) +
         (if 2 * a.val < 2 * a'.val + 1 then (if (liftFirst f ⟨2 * a'.val + 1, by have := a'.isLt; omega⟩).val < (liftFirst f ⟨2 * a.val, by have := a.isLt; omega⟩).val then 1 else 0) else 0)) +
        ((if 2 * a.val + 1 < 2 * a'.val then (if (liftFirst f ⟨2 * a'.val, by have := a'.isLt; omega⟩).val < (liftFirst f ⟨2 * a.val + 1, by have := a.isLt; omega⟩).val then 1 else 0) else 0) +
         (if 2 * a.val + 1 < 2 * a'.val + 1 then (if (liftFirst f ⟨2 * a'.val + 1, by have := a'.isLt; omega⟩).val < (liftFirst f ⟨2 * a.val + 1, by have := a.isLt; omega⟩).val then 1 else 0) else 0)) =
        if a.val < a'.val ∧ (f a').val < (f a).val then 4 else 0 := by
      intro a'
      have hdiv0 : ∀ k : Nat, (2 * k) / 2 = k := fun k => by omega
      have hdiv1 : ∀ k : Nat, (2 * k + 1) / 2 = k := fun k => by omega
      have hmod0 : ∀ k : Nat, (2 * k) % 2 = 0 := fun k => by omega
      have hmod1 : ∀ k : Nat, (2 * k + 1) % 2 = 1 := fun k => by omega
      simp only [liftFirst, hdiv0, hdiv1, hmod0, hmod1, Nat.add_zero]
      by_cases hlt : a.val < a'.val
      · have hne : a ≠ a' := fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt
        have hfne : (f a').val ≠ (f a).val := fun h => hne (hf_inj _ _ (Fin.ext h)).symm
        have h1 : 2 * a.val < 2 * a'.val := by omega
        have h2 : 2 * a.val < 2 * a'.val + 1 := by omega
        have h3 : 2 * a.val + 1 < 2 * a'.val := by omega
        have h4' : 2 * a.val + 1 < 2 * a'.val + 1 := by omega
        by_cases hflt : (f a').val < (f a).val
        · have hf1 : 2 * (f a').val < 2 * (f a).val := by omega
          have hf2 : 2 * (f a').val + 1 < 2 * (f a).val := by omega
          have hf3 : 2 * (f a').val < 2 * (f a).val + 1 := by omega
          have hf4 : 2 * (f a').val + 1 < 2 * (f a).val + 1 := by omega
          simp [hlt, hflt, h1, h2, h3, h4', hf1, hf2, hf3, hf4]
        · have hf1 : ¬ (2 * (f a').val < 2 * (f a).val) := by omega
          have hf2 : ¬ (2 * (f a').val + 1 < 2 * (f a).val) := by omega
          have hf3 : ¬ (2 * (f a').val < 2 * (f a).val + 1) := by omega
          have hf4 : ¬ (2 * (f a').val + 1 < 2 * (f a).val + 1) := by omega
          simp [hlt, hflt, h1, h2, h3, h4', hf1, hf2, hf3, hf4]
      · by_cases heq : a.val = a'.val
        · have hfin : a = a' := Fin.ext heq
          subst hfin
          have h1 : ¬ (2 * a.val < 2 * a.val) := by omega
          have h2 : 2 * a.val < 2 * a.val + 1 := by omega
          have h3 : ¬ (2 * a.val + 1 < 2 * a.val) := by omega
          have h4' : ¬ (2 * a.val + 1 < 2 * a.val + 1) := by omega
          have hf2 : ¬ (2 * (f a).val + 1 < 2 * (f a).val) := by omega
          simp [hlt, h1, h2, h3, h4', hf2]
        · have h1 : ¬ (2 * a.val < 2 * a'.val) := by omega
          have h2 : ¬ (2 * a.val < 2 * a'.val + 1) := by omega
          have h3 : ¬ (2 * a.val + 1 < 2 * a'.val) := by omega
          have h4' : ¬ (2 * a.val + 1 < 2 * a'.val + 1) := by omega
          simp [hlt, h1, h2, h3, h4']
    rw [sumList_congr (fun a' _ => h4 a')]
    have hsum_even : ∀ l : List (Fin Qs),
        sumList l (fun a' => if a.val < a'.val ∧ (f a').val < (f a).val then 4 else 0) % 2 = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
          simp only [sumList]
          split <;> omega
    exact hsum_even (List.finRange Qs)
  have hall_even : ∀ (l : List (Fin Qs)) (g : Fin Qs → Nat),
      (∀ x ∈ l, g x % 2 = 0) → sumList l g % 2 = 0 := by
    intro l g hg
    induction l with
    | nil => rfl
    | cons x xs ih =>
        simp only [sumList]
        have hx := hg x (List.mem_cons_self ..)
        have hxs := ih (fun y hy => hg y (List.mem_cons_of_mem x hy))
        omega
  exact hall_even (List.finRange Qs) _ (fun a _ => hpair a)

/-- The `F_2`-slot shift `(a, b) ↦ (a, !b)` encoded on `Fin (2 * Qs)` as `2a ↔ 2a + 1`. -/
def tau2Encoded (Qs : Nat) : Bij (Fin (2 * Qs)) where
  toFun i := ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by
    have hi := i.isLt; split <;> omega⟩
  invFun i := ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by
    have hi := i.isLt; split <;> omega⟩
  left_inv i := by
    apply Fin.ext; dsimp only
    have hi := i.isLt
    by_cases h : i.val % 2 = 0
    · have h1 : (i.val + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (i.val - 1) % 2 = 0 := by omega
      simp [h, h1]; omega
  right_inv i := by
    apply Fin.ext; dsimp only
    have hi := i.isLt
    by_cases h : i.val % 2 = 0
    · have h1 : (i.val + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (i.val - 1) % 2 = 0 := by omega
      simp [h, h1]; omega

/-- Exact inversion count of `tau2Encoded Qs` is `Qs`! -/
private theorem invCount_tau2Encoded (Qs : Nat) :
    invCount (tau2Encoded Qs).toFun = Qs := by
  rw [invCount_eq_double_sum, sumList_finRange_two_mul Qs]
  have hrow : ∀ a : Fin Qs,
      (sumList (List.finRange (2 * Qs)) (fun j =>
        if 2 * a.val < j.val then
          (if ((tau2Encoded Qs).toFun j).val < ((tau2Encoded Qs).toFun ⟨2 * a.val, by have := a.isLt; omega⟩).val then 1 else 0)
        else 0) +
       sumList (List.finRange (2 * Qs)) (fun j =>
        if 2 * a.val + 1 < j.val then
          (if ((tau2Encoded Qs).toFun j).val < ((tau2Encoded Qs).toFun ⟨2 * a.val + 1, by have := a.isLt; omega⟩).val then 1 else 0)
        else 0)) = 1 := by
    intro a
    rw [sumList_finRange_two_mul Qs, sumList_finRange_two_mul Qs, ← sumList_add]
    have hpt : ∀ a' : Fin Qs,
        ((if 2 * a.val < 2 * a'.val then
            (if ((tau2Encoded Qs).toFun ⟨2 * a'.val, by have := a'.isLt; omega⟩).val < ((tau2Encoded Qs).toFun ⟨2 * a.val, by have := a.isLt; omega⟩).val then 1 else 0)
          else 0) +
         (if 2 * a.val < 2 * a'.val + 1 then
            (if ((tau2Encoded Qs).toFun ⟨2 * a'.val + 1, by have := a'.isLt; omega⟩).val < ((tau2Encoded Qs).toFun ⟨2 * a.val, by have := a.isLt; omega⟩).val then 1 else 0)
          else 0)) +
        ((if 2 * a.val + 1 < 2 * a'.val then
            (if ((tau2Encoded Qs).toFun ⟨2 * a'.val, by have := a'.isLt; omega⟩).val < ((tau2Encoded Qs).toFun ⟨2 * a.val + 1, by have := a.isLt; omega⟩).val then 1 else 0)
          else 0) +
         (if 2 * a.val + 1 < 2 * a'.val + 1 then
            (if ((tau2Encoded Qs).toFun ⟨2 * a'.val + 1, by have := a'.isLt; omega⟩).val < ((tau2Encoded Qs).toFun ⟨2 * a.val + 1, by have := a.isLt; omega⟩).val then 1 else 0)
          else 0)) =
        if a' = a then 1 else 0 := by
      intro a'
      have hm0 : ∀ k : Nat, (2 * k) % 2 = 0 := fun k => by omega
      have hm1 : ∀ k : Nat, (2 * k + 1) % 2 ≠ 0 := fun k => by omega
      simp only [tau2Encoded, hm0, hm1, ↓reduceIte, Nat.add_sub_cancel]
      by_cases heq : a' = a
      · subst heq
        have h1 : ¬ (2 * a'.val < 2 * a'.val) := by omega
        have h2 : 2 * a'.val < 2 * a'.val + 1 := by omega
        have h3 : ¬ (2 * a'.val + 1 < 2 * a'.val) := by omega
        have h4 : ¬ (2 * a'.val + 1 < 2 * a'.val + 1) := by omega
        simp [h1, h2, h3, h4]
      · have hne : a'.val ≠ a.val := fun h => heq (Fin.ext h)
        by_cases hlt : a.val < a'.val
        · have hf1 : ¬ (2 * a'.val + 1 < 2 * a.val + 1) := by omega
          have hf2 : ¬ (2 * a'.val < 2 * a.val + 1) := by omega
          have hf3 : ¬ (2 * a'.val + 1 < 2 * a.val) := by omega
          have hf4 : ¬ (2 * a'.val < 2 * a.val) := by omega
          simp [heq, hf1, hf2, hf3, hf4]
        · have h1 : ¬ (2 * a.val < 2 * a'.val) := by omega
          have h2 : ¬ (2 * a.val < 2 * a'.val + 1) := by omega
          have h3 : ¬ (2 * a.val + 1 < 2 * a'.val) := by omega
          have h4 : ¬ (2 * a.val + 1 < 2 * a'.val + 1) := by omega
          simp [heq, h1, h2, h3, h4]
    rw [sumList_congr (fun a' _ => hpt a')]
    exact sumList_ite_eq_of_nodup (List.finRange Qs) (List.nodup_finRange Qs) a (List.mem_finRange a) 1
  rw [sumList_congr (fun a _ => hrow a), sumList_const, List.length_finRange, Nat.mul_one]

/-- Block-wise unit shift on `Fin Qs` when `ps ∣ Qs` (`a ↦ (a / ps) * ps + (a % ps + 1) % ps`),
    representing `a ↦ a + 1` in `F_{Q_s}`. -/
def blockShiftFwd {Qs ps : Nat} (hps : 0 < ps) (hdiv : Qs % ps = 0) (a : Fin Qs) : Fin Qs :=
  ⟨(a.val / ps) * ps + (a.val % ps + 1) % ps, by
    have ha := a.isLt
    have hq_eq : Qs = (Qs / ps) * ps := by
      have := Nat.div_add_mod Qs ps; rw [hdiv, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
    have hdiv_lt : a.val / ps < Qs / ps := by
      by_cases hge : Qs / ps ≤ a.val / ps
      · exfalso
        have h1 : Qs ≤ (a.val / ps) * ps :=
          Nat.le_trans (Nat.le_of_eq hq_eq) (Nat.mul_le_mul_right ps hge)
        have h2 : (a.val / ps) * ps ≤ a.val := by
          have := Nat.div_add_mod a.val ps; rw [Nat.mul_comm] at this; omega
        omega
      · omega
    have hmod_lt : (a.val % ps + 1) % ps < ps := Nat.mod_lt _ hps
    have hmul_le : (a.val / ps + 1) * ps ≤ (Qs / ps) * ps :=
      Nat.mul_le_mul_right ps hdiv_lt
    rw [Nat.add_mul, Nat.one_mul] at hmul_le
    omega⟩

def blockShiftBwd {Qs ps : Nat} (hps : 0 < ps) (hdiv : Qs % ps = 0) (a : Fin Qs) : Fin Qs :=
  ⟨(a.val / ps) * ps + (a.val % ps + ps - 1) % ps, by
    have ha := a.isLt
    have hq_eq : Qs = (Qs / ps) * ps := by
      have := Nat.div_add_mod Qs ps; rw [hdiv, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
    have hdiv_lt : a.val / ps < Qs / ps := by
      by_cases hge : Qs / ps ≤ a.val / ps
      · exfalso
        have h1 : Qs ≤ (a.val / ps) * ps :=
          Nat.le_trans (Nat.le_of_eq hq_eq) (Nat.mul_le_mul_right ps hge)
        have h2 : (a.val / ps) * ps ≤ a.val := by
          have := Nat.div_add_mod a.val ps; rw [Nat.mul_comm] at this; omega
        omega
      · omega
    have hmod_lt : (a.val % ps + ps - 1) % ps < ps := Nat.mod_lt _ hps
    have hmul_le : (a.val / ps + 1) * ps ≤ (Qs / ps) * ps :=
      Nat.mul_le_mul_right ps hdiv_lt
    rw [Nat.add_mul, Nat.one_mul] at hmul_le
    omega⟩

/-- The `F_{Q_s}` unit shift `tau_s` encoded on `Fin (2 * Qs)` as a bundled bijection. -/
def tauSEncoded {Qs ps : Nat} (hps : 0 < ps) (hdiv : Qs % ps = 0) : Bij (Fin (2 * Qs)) where
  toFun := liftFirst (blockShiftFwd hps hdiv)
  invFun := liftFirst (blockShiftBwd hps hdiv)
  left_inv i := by
    apply Fin.ext
    have hi := i.isLt
    have hq : ∀ x y : Nat, y < ps → (x * ps + y) / ps = x := by
      intro x y hy
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hps, Nat.div_eq_of_lt hy, Nat.zero_add]
    have hr : ∀ x y : Nat, y < ps → (x * ps + y) % ps = y := by
      intro x y hy
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
    simp only [liftFirst, blockShiftFwd, blockShiftBwd]
    have hdiv2 : (2 * ((i.val / 2 / ps) * ps + (i.val / 2 % ps + 1) % ps) + i.val % 2) / 2 =
                 (i.val / 2 / ps) * ps + (i.val / 2 % ps + 1) % ps := by omega
    have hmod2 : (2 * ((i.val / 2 / ps) * ps + (i.val / 2 % ps + 1) % ps) + i.val % 2) % 2 = i.val % 2 := by omega
    rw [hdiv2, hmod2, hq _ _ (Nat.mod_lt _ hps), hr _ _ (Nat.mod_lt _ hps)]
    have hback : ((i.val / 2 % ps + 1) % ps + ps - 1) % ps = i.val / 2 % ps := by
      have hm := Nat.mod_lt (i.val / 2) hps
      by_cases hlast : i.val / 2 % ps + 1 = ps
      · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · have hlt : i.val / 2 % ps + 1 < ps := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have h1 : i.val / 2 % ps + 1 + ps - 1 = i.val / 2 % ps + ps := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    rw [hback]
    have hdm := Nat.div_add_mod (i.val / 2) ps
    rw [Nat.mul_comm] at hdm
    omega
  right_inv i := by
    apply Fin.ext
    have hi := i.isLt
    have hq : ∀ x y : Nat, y < ps → (x * ps + y) / ps = x := by
      intro x y hy
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hps, Nat.div_eq_of_lt hy, Nat.zero_add]
    have hr : ∀ x y : Nat, y < ps → (x * ps + y) % ps = y := by
      intro x y hy
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
    simp only [liftFirst, blockShiftFwd, blockShiftBwd]
    have hdiv2 : (2 * ((i.val / 2 / ps) * ps + (i.val / 2 % ps + ps - 1) % ps) + i.val % 2) / 2 =
                 (i.val / 2 / ps) * ps + (i.val / 2 % ps + ps - 1) % ps := by omega
    have hmod2 : (2 * ((i.val / 2 / ps) * ps + (i.val / 2 % ps + ps - 1) % ps) + i.val % 2) % 2 = i.val % 2 := by omega
    rw [hdiv2, hmod2, hq _ _ (Nat.mod_lt _ hps), hr _ _ (Nat.mod_lt _ hps)]
    have hfwd : ((i.val / 2 % ps + ps - 1) % ps + 1) % ps = i.val / 2 % ps := by
      have hm := Nat.mod_lt (i.val / 2) hps
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : i.val / 2 % ps + ps - 1 + 1 = i.val / 2 % ps + ps := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    rw [hfwd]
    have hdm := Nat.div_add_mod (i.val / 2) ps
    rw [Nat.mul_comm] at hdm
    omega

/-- Evaluate any finite `L`-call conjugate product `(W_L⁻¹ ∘ tau_s^{±1} ∘ W_L) ∘ ... ∘ (W_1⁻¹ ∘ tau_s^{±1} ∘ W_1)`. -/
def evalConjSteps {n : Nat} (tau : Bij (Fin n)) : List (Bij (Fin n) × Bool) → Bij (Fin n)
  | [] => Bij.id (Fin n)
  | (w, sgn) :: rest =>
      Bij.comp (Bij.conj w (if sgn then tau else Bij.inv tau)) (evalConjSteps tau rest)

/-- **Theorem 5 (`odd_to_F2_parity_obstruction` -- Parametric for ALL odd `Qs ≥ 1`, ALL odd `ps ≥ 3` dividing `Qs`, ALL finite `L`):**
    On `Fin Qs × Bool ≅ Fin (2 * Qs)`, `tau_s` has EVEN parity (`false`) and `tau_2` has ODD
    parity (`true`), so NO finite `L`-call product of conjugates of `tau_s^{±1}` can equal `tau_2`! -/
theorem odd_to_F2_parity_obstruction
    (Qs ps : Nat) (hQs_odd : Qs % 2 = 1) (hps : ps ≥ 3) (_hps_odd : ps % 2 = 1) (hdiv : Qs % ps = 0) :
    isOddPerm (tauSEncoded (Qs := Qs) (ps := ps) (by omega) hdiv).toFun = false ∧
    isOddPerm (tau2Encoded Qs).toFun = true ∧
    (∀ steps : List (Bij (Fin (2 * Qs)) × Bool),
      (evalConjSteps (tauSEncoded (Qs := Qs) (ps := ps) (by omega) hdiv) steps).toFun ≠
      (tau2Encoded Qs).toFun) := by
  have hps0 : 0 < ps := by omega
  have htauS_inj : ∀ u v : Fin Qs, blockShiftFwd hps0 hdiv u = blockShiftFwd hps0 hdiv v → u = v := by
    intro u v huv
    have h1 := (tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv).left_inv ⟨2 * u.val, by have := u.isLt; omega⟩
    have h2 := (tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv).left_inv ⟨2 * v.val, by have := v.isLt; omega⟩
    have hlift_eq :
        (tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv).toFun ⟨2 * u.val, by have := u.isLt; omega⟩ =
        (tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv).toFun ⟨2 * v.val, by have := v.isLt; omega⟩ := by
      apply Fin.ext
      simp only [tauSEncoded, liftFirst]
      have hdu : (2 * u.val) / 2 = u.val := by omega
      have hdv : (2 * v.val) / 2 = v.val := by omega
      have hmu : (2 * u.val) % 2 = 0 := by omega
      have hmv : (2 * v.val) % 2 = 0 := by omega
      have hu' : (⟨(2 * u.val) / 2, by have := u.isLt; omega⟩ : Fin Qs) = u := Fin.ext hdu
      have hv' : (⟨(2 * v.val) / 2, by have := v.isLt; omega⟩ : Fin Qs) = v := Fin.ext hdv
      rw [hu', hv', huv, hmu, hmv]
    have h3 : (⟨2 * v.val, by have := v.isLt; omega⟩ : Fin (2 * Qs)) =
              ⟨2 * u.val, by have := u.isLt; omega⟩ := by
      calc (⟨2 * v.val, by have := v.isLt; omega⟩ : Fin (2 * Qs))
          = (tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv).invFun
              ((tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv).toFun ⟨2 * v.val, by have := v.isLt; omega⟩) := h2.symm
        _ = (tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv).invFun
              ((tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv).toFun ⟨2 * u.val, by have := u.isLt; omega⟩) :=
              congrArg (tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv).invFun hlift_eq.symm
        _ = ⟨2 * u.val, by have := u.isLt; omega⟩ := h1
    have hval := congrArg Fin.val h3
    dsimp only at hval
    apply Fin.ext; omega
  have htauSinv_inj : ∀ u v : Fin Qs, blockShiftBwd hps0 hdiv u = blockShiftBwd hps0 hdiv v → u = v := by
    intro u v huv
    have h1 := (tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv).right_inv ⟨2 * u.val, by have := u.isLt; omega⟩
    have h2 := (tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv).right_inv ⟨2 * v.val, by have := v.isLt; omega⟩
    have hlift_eq :
        (tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv).invFun ⟨2 * u.val, by have := u.isLt; omega⟩ =
        (tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv).invFun ⟨2 * v.val, by have := v.isLt; omega⟩ := by
      apply Fin.ext
      simp only [tauSEncoded, liftFirst]
      have hdu : (2 * u.val) / 2 = u.val := by omega
      have hdv : (2 * v.val) / 2 = v.val := by omega
      have hmu : (2 * u.val) % 2 = 0 := by omega
      have hmv : (2 * v.val) % 2 = 0 := by omega
      have hu' : (⟨(2 * u.val) / 2, by have := u.isLt; omega⟩ : Fin Qs) = u := Fin.ext hdu
      have hv' : (⟨(2 * v.val) / 2, by have := v.isLt; omega⟩ : Fin Qs) = v := Fin.ext hdv
      rw [hu', hv', huv, hmu, hmv]
    have h3 : (⟨2 * v.val, by have := v.isLt; omega⟩ : Fin (2 * Qs)) =
              ⟨2 * u.val, by have := u.isLt; omega⟩ := by
      calc (⟨2 * v.val, by have := v.isLt; omega⟩ : Fin (2 * Qs))
          = (tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv).toFun
              ((tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv).invFun ⟨2 * v.val, by have := v.isLt; omega⟩) := h2.symm
        _ = (tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv).toFun
              ((tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv).invFun ⟨2 * u.val, by have := u.isLt; omega⟩) :=
              congrArg (tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv).toFun hlift_eq.symm
        _ = ⟨2 * u.val, by have := u.isLt; omega⟩ := h1
    have hval := congrArg Fin.val h3
    dsimp only at hval
    apply Fin.ext; omega
  have htauS_even : isOddPerm (tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv).toFun = false :=
    isOddPerm_liftFirst (blockShiftFwd hps0 hdiv) htauS_inj
  have htauSinv_even : isOddPerm (Bij.inv (tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv)).toFun = false :=
    isOddPerm_liftFirst (blockShiftBwd hps0 hdiv) htauSinv_inj
  have htau2_odd : isOddPerm (tau2Encoded Qs).toFun = true := by
    simp [isOddPerm, invCount_tau2Encoded, hQs_odd]
  refine ⟨htauS_even, htau2_odd, ?_⟩
  have hsteps_even : ∀ steps : List (Bij (Fin (2 * Qs)) × Bool),
      isOddPerm (evalConjSteps (tauSEncoded (Qs := Qs) (ps := ps) hps0 hdiv) steps).toFun = false := by
    intro steps
    induction steps with
    | nil => exact isOddPerm_id (2 * Qs)
    | cons hd tl ih =>
        rcases hd with ⟨w, sgn⟩
        simp only [evalConjSteps, isOddPerm_comp, isOddPerm_conj, ih]
        cases sgn
        · simp [htauSinv_even]
        · simp [htauS_even]
  intro steps heq
  have h1 := hsteps_even steps
  rw [heq, htau2_odd] at h1
  exact Bool.noConfusion h1


/-! ## Section 6: Theorem 6 -- Global Mixed-Radix Complement-Flip Safety Lemma (Paper 7 Thm 3.1) -/

/-- **Theorem 6 (`global_mixed_radix_complement_safe` -- ALL `B ≥ 2, Q ≥ 1` with `2 * Q ≤ B`):**
    Let `G := (B / Q) * Q`. For EVERY residue `z` in the top remainder zone `G ≤ z < B`,
    its global complement `B - 1 - z` lands strictly inside `[0, Q)` (hence strictly inside
    the legal zone `[0, G)`) and satisfies exact involution `B - 1 - (B - 1 - z) = z`! -/
theorem global_mixed_radix_complement_safe
    (B Q : Nat) (_hB : B ≥ 2) (hQ : Q ≥ 1) (h2Q : 2 * Q ≤ B)
    (z : Nat) (hlo : (B / Q) * Q ≤ z) (hhi : z < B) :
    B - 1 - z < Q ∧ B - 1 - z < (B / Q) * Q ∧ B - 1 - (B - 1 - z) = z := by
  have hQ0 : 0 < Q := by omega
  have hdm : Q * (B / Q) + B % Q = B := Nat.div_add_mod B Q
  have hmul_comm : Q * (B / Q) = (B / Q) * Q := Nat.mul_comm Q (B / Q)
  have hrem_lt : B % Q < Q := Nat.mod_lt B hQ0
  have hdiv_ge2 : 2 ≤ B / Q := by
    by_cases hlt : B / Q < 2
    · exfalso
      have hle1 : B / Q ≤ 1 := by omega
      have h1 : Q * (B / Q) ≤ Q * 1 := Nat.mul_le_mul_left Q hle1
      omega
    · omega
  have hG_ge : 2 * Q ≤ (B / Q) * Q := Nat.mul_le_mul_right Q hdiv_ge2
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · omega

end DirtyCrossCharLift

#print axioms DirtyCrossCharLift.case1_dihedral_L2_exact
#print axioms DirtyCrossCharLift.case2_a4_monodromy_L2_exact
#print axioms DirtyCrossCharLift.case3_agl1_monodromy_L2_exact
#print axioms DirtyCrossCharLift.agl1_uv_exists_all_odd_primes
#print axioms DirtyCrossCharLift.L1_order_obstruction
#print axioms DirtyCrossCharLift.odd_to_F2_parity_obstruction
#print axioms DirtyCrossCharLift.global_mixed_radix_complement_safe


