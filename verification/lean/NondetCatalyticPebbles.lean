/-
  NondetCatalyticPebbles.lean
  ===========================
  Pure Lean 4 (zero Mathlib, zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`,
  standard axioms only!) formal parametric mechanization of Wave A2 (`ag/39`)
  Flagship Theorems (Theorems N39-1 & N39-2):

    1. **`hypercube_complement_protocol_exact`** (ALL `N ≥ 2`, ALL `x y : Fin N`,
       ALL `tau : Fin (N - 1) → Bool`):
       Exact soundness & completeness (`out = decide (x = y)`) AND 100% exact YES-restoration
       (`x = y → rest = tau`) for the Hypercube Complement Protocol (`R = 2, s = 1, W = 0, c = N - 1`,
       Theorem N39-2 Part 2).
    2. **`nondet_catalytic_injectivity_and_cut_bound`** (ALL finite `F, T, M` and ANY witness type `W`):
       Non-Deterministic Catalytic Injectivity Lemma (`C_0 ↦ M_t(f, C_0, w)` is strictly injective
       on every fixed oracle `f` by cut-splicing + sound restoration) AND exact cut-reduction
       fiber-counting bound `countAcc2 E ≤ M * maxOracleAccept` (cancelling `T = 2^{S_cat}`
       identically when `M = S * T`, Theorem N39-1 Part 2(c)).
    3. **`r15_strong_sound_nondet_packing`** (ALL `X, Y, W_cnt, M, T, alpha_max, rho_num : Nat`,
       ALL `f : Fin X → Fin Y → Bool`, ALL strong-sound `R = 1.5` protocols with `τ`-aware Merlin):
       Exact integer packing inequality `rho_num * countOnes f ≤ W_cnt * M * alpha_max`
       (cancelling `T = 2^c` identically when `rho_num = T, M = S * T`, Theorem N39-2 Part 1(a)).
    4. **`r2_yes_only_nondet_cauchy_schwarz_packing`** (ALL `X, Y, W_cnt, M, T, alpha_max, rho_num : Nat`,
       ALL `f : Fin X → Fin Y → Bool`, ALL YES-only `τ`-aware `R = 2` non-deterministic protocols):
       Exact integer weighted Cauchy–Schwarz collapse
       `(rho_num * countOnes f) ^ 2 ≤ alpha_max * (W_cnt * M) ^ 2 * X * Y`
       (dividing by `(T * X * Y)^2` yields `(ρ · μ(f⁻¹(1)))^2 ≤ α_μ(f) · (2^{W + s})^2`,
       cancelling `T^2 = 2^{2c}` identically at `c = ∞`, Theorem N39-2 Part 3(a)).
    5. **`am_catbwpeb_exact_polynomial_identities`** (ALL `t0 t1 u u1 u2 v1 v2 : Int`):
       All FOUR exact formal algebraic identities of Theorem N39-1 Part 3 (3-MAC bilinear
       `CatBWPeb(1, 2)` squaring, 3-MAC `s=1, c=1` squaring, 3-MAC `AM-CatBWPeb(2, 1)` on
       `(x1*y1, x2*y2)`, and 4-MAC `AM-CatBWPeb(1, 2)` on `P_3 = x1*x2*x3`).
-/

namespace NondetCatalyticPebbles

/-! ## Section 0: Self-Contained Pure-`Nat` Summation, Counting, & Weighted Cauchy–Schwarz -/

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

private theorem sumList_const_mul {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    sumList l (fun x => c * f x) = c * sumList l f := by
  induction l with
  | nil => simp [sumList]
  | cons _ xs ih => simp only [sumList, ih, Nat.mul_add]

private theorem sumList_mul_const {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    sumList l (fun x => f x * c) = sumList l f * c := by
  induction l with
  | nil => simp [sumList]
  | cons _ xs ih => simp only [sumList, ih, Nat.add_mul]

private theorem sumList_le_sumList {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumList l f ≤ sumList l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      simp only [sumList]
      exact Nat.add_le_add (h x (List.mem_cons_self ..))
        (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem sumList_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [sumList]
      rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem sumList_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    sumList la (fun a => sumList lb (fun b => f a b)) =
    sumList lb (fun b => sumList la (fun a => f a b)) := by
  induction la with
  | nil => simp only [sumList, sumList_zero]
  | cons _ _ ih => simp only [sumList, ih, ← sumList_add]

private theorem sumList_mul_sumList {α : Type} (l : List α) (f g : α → Nat) :
    sumList l f * sumList l g = sumList l (fun x => sumList l (fun y => f x * g y)) := by
  rw [← sumList_mul_const]
  apply sumList_congr; intro x _
  exact (sumList_const_mul l (f x) g).symm

/-- Count elements of `Fin n` satisfying Boolean predicate `p`. -/
def countFin {n : Nat} (p : Fin n → Bool) : Nat :=
  sumList (List.finRange n) (fun x => if p x then 1 else 0)

/-- Count `1`-entries of a Boolean matrix `f : Fin X → Fin Y → Bool`. -/
def countOnes {X Y : Nat} (f : Fin X → Fin Y → Bool) : Nat :=
  sumList (List.finRange X) (fun x => countFin (fun y => f x y))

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

/-- Indicator sum over `Fin m` matching a single target `y : Fin m` equals `1`. -/
private theorem sum_indicator_eq_one {m : Nat} (y : Fin m) :
    sumList (List.finRange m) (fun z => if z = y then 1 else 0) = 1 :=
  sumList_ite_eq_of_nodup (List.finRange m) (List.nodup_finRange m) y (List.mem_finRange y) 1

/-- Indicator sum over `Fin m` matching `y = z` equals `1`. -/
private theorem sum_indicator_eq_one' {m : Nat} (y : Fin m) :
    sumList (List.finRange m) (fun z => if y = z then 1 else 0) = 1 := by
  have h : sumList (List.finRange m) (fun z => if y = z then 1 else 0) =
           sumList (List.finRange m) (fun z => if z = y then 1 else 0) := by
    apply sumList_congr; intro z _
    by_cases hzy : z = y
    · subst hzy; rfl
    · have hyz : y ≠ z := fun h => hzy h.symm
      rw [ite_eq_right_iff.mpr (fun h => absurd h hyz),
          ite_eq_right_iff.mpr (fun h => absurd h hzy)]
  rw [h]; exact sum_indicator_eq_one y

/-- Fiber partition identity: `∑_{y : Fin m} countFin (fun x => decide (f x = y)) = n`. -/
private theorem sum_count_unique {n m : Nat} (f : Fin n → Fin m) :
    sumList (List.finRange m) (fun y => countFin (fun x => decide (f x = y))) = n := by
  unfold countFin
  rw [sumList_swap]
  have hinner : ∀ x : Fin n,
      sumList (List.finRange m) (fun y => if decide (f x = y) then 1 else 0) = 1 := by
    intro x
    have hc : sumList (List.finRange m) (fun y => if decide (f x = y) then 1 else 0) =
              sumList (List.finRange m) (fun y => if f x = y then 1 else 0) := by
      apply sumList_congr; intro y _; simp
    rw [hc]; exact sum_indicator_eq_one' (f x)
  rw [sumList_congr (fun x _ => hinner x), sumList_const, List.length_finRange, Nat.mul_one]

/-- If at most one element of a `Nodup` list satisfies `p`, then `∑ (if p then 1 else 0) ≤ 1`. -/
private theorem sum_le_one_of_unique {α : Type} (l : List α) (hnd : l.Nodup)
    (p : α → Bool) (huniq : ∀ a b, p a = true → p b = true → a = b) :
    sumList l (fun x => if p x then 1 else 0) ≤ 1 := by
  induction l with
  | nil => exact Nat.zero_le 1
  | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd_xs⟩
      simp only [sumList]
      cases hpx : p x
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ih hnd_xs
      · simp only [↓reduceIte]
        have hrest : sumList xs (fun y => if p y then 1 else 0) = 0 := by
          rw [sumList_congr (g := fun _ => 0)]
          · exact sumList_zero xs
          · intro y hy
            cases hpy : p y
            · rfl
            · exfalso
              have heq : x = y := huniq x y hpx hpy
              exact hx_not (heq ▸ hy)
        rw [hrest]
        exact Nat.le_refl 1

/-- If `∃ a ∈ l, p a = true`, then `1 ≤ ∑_{a ∈ l} (if p a then 1 else 0)`. -/
private theorem one_le_sum_of_mem {α : Type} (l : List α) (p : α → Bool)
    {a : α} (ha : a ∈ l) (hpa : p a = true) :
    1 ≤ sumList l (fun x => if p x then 1 else 0) := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
      simp only [sumList]
      rcases List.mem_cons.mp ha with rfl | hmem
      · simp [hpa]
      · have := ih hmem; omega

/-- Pure-`Nat` AM–GM: `4 * (x * y) ≤ (x + y) * (x + y)`. -/
private theorem nat_four_mul_le_sq_add (x y : Nat) : 4 * (x * y) ≤ (x + y) * (x + y) := by
  have h : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hxy : y * x = x * y := Nat.mul_comm y x
    omega
  rw [h]
  by_cases hle : x ≤ y
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hd : (x + d) * (x + d) = x * x + 2 * (x * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : d * x = x * d := Nat.mul_comm d x
      omega
    have hxd : x * (x + d) = x * x + x * d := Nat.mul_add x x d
    rw [hd, hxd]; omega
  · have hge : y ≤ x := Nat.le_of_not_le hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hd : (y + d) * (y + d) = y * y + 2 * (y * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : d * y = y * d := Nat.mul_comm d y
      omega
    have hyd : (y + d) * y = y * y + d * y := Nat.add_mul y d y
    have hdy : d * y = y * d := Nat.mul_comm d y
    rw [hd, hyd, hdy]; omega

private theorem nat_le_of_sq_le_sq {x y : Nat} (h : x * x ≤ y * y) : x ≤ y := by
  by_cases hle : x ≤ y
  · exact hle
  · exfalso
    have hlt : y < x := Nat.lt_of_not_le hle
    have h1 : y * y ≤ y * x := Nat.mul_le_mul_left y (Nat.le_of_lt hlt)
    have h2 : y * x < x * x :=
      Nat.mul_lt_mul_of_pos_right hlt (Nat.lt_of_le_of_lt (Nat.zero_le y) hlt)
    exact Nat.not_lt_of_ge h (Nat.lt_of_le_of_lt h1 h2)

private theorem pairwise_cap_amgm (a1 b1 a2 b2 K : Nat)
    (h1 : a1 * b1 ≤ K) (h2 : a2 * b2 ≤ K) :
    2 * (a1 * b1) * (a2 * b2) ≤ K * (a1 * b2 + a2 * b1) := by
  apply nat_le_of_sq_le_sq
  have hprod : (a1 * b1) * (a2 * b2) ≤ K * K := Nat.mul_le_mul h1 h2
  have hlhs : (2 * (a1 * b1) * (a2 * b2)) * (2 * (a1 * b1) * (a2 * b2)) =
      4 * ((a1 * b1) * (a2 * b2)) * ((a1 * b1) * (a2 * b2)) := by ac_rfl
  have hstep1 : 4 * ((a1 * b1) * (a2 * b2)) * ((a1 * b1) * (a2 * b2)) ≤
      4 * (K * K) * ((a1 * b1) * (a2 * b2)) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hprod)
  have hrearr : (a1 * b1) * (a2 * b2) = (a1 * b2) * (a2 * b1) := by ac_rfl
  have hamgm := nat_four_mul_le_sq_add (a1 * b2) (a2 * b1)
  have hstep2 : 4 * (K * K) * ((a1 * b1) * (a2 * b2)) ≤
      (K * (a1 * b2 + a2 * b1)) * (K * (a1 * b2 + a2 * b1)) := by
    have heq1 : 4 * (K * K) * ((a1 * b1) * (a2 * b2)) =
        (K * K) * (4 * ((a1 * b2) * (a2 * b1))) := by rw [hrearr]; ac_rfl
    have heq2 : (K * (a1 * b2 + a2 * b1)) * (K * (a1 * b2 + a2 * b1)) =
        (K * K) * ((a1 * b2 + a2 * b1) * (a1 * b2 + a2 * b1)) := by ac_rfl
    rw [heq1, heq2]
    exact Nat.mul_le_mul_left (K * K) hamgm
  rw [hlhs]
  exact Nat.le_trans hstep1 hstep2

/-- Pure-`Nat` weighted Cauchy–Schwarz cap lemma:
    if `a x * b x ≤ K` for all `x ∈ l`, then `(∑ a x * b x)^2 ≤ K * (∑ a x) * (∑ b x)`. -/
private theorem nat_weighted_cs {α : Type} (l : List α) (a b : α → Nat) (K : Nat)
    (hcap : ∀ x ∈ l, a x * b x ≤ K) :
    sumList l (fun x => a x * b x) * sumList l (fun x => a x * b x) ≤
    K * sumList l a * sumList l b := by
  have h2 : 2 * (sumList l (fun x => a x * b x) * sumList l (fun x => a x * b x)) ≤
      2 * (K * sumList l a * sumList l b) := by
    rw [sumList_mul_sumList l (fun x => a x * b x) (fun x => a x * b x)]
    rw [← sumList_const_mul]
    have hpair : sumList l (fun x => 2 * sumList l (fun y => (a x * b x) * (a y * b y))) ≤
        sumList l (fun x => sumList l (fun y => K * (a x * b y + a y * b x))) := by
      apply sumList_le_sumList; intro x hx
      rw [← sumList_const_mul]
      apply sumList_le_sumList; intro y hy
      have hre : 2 * ((a x * b x) * (a y * b y)) = 2 * (a x * b x) * (a y * b y) := by ac_rfl
      rw [hre]
      exact pairwise_cap_amgm (a x) (b x) (a y) (b y) K (hcap x hx) (hcap y hy)
    have hrhs : sumList l (fun x => sumList l (fun y => K * (a x * b y + a y * b x))) =
        2 * (K * sumList l a * sumList l b) := by
      have hsplit : sumList l (fun x => sumList l (fun y => K * (a x * b y + a y * b x))) =
          K * sumList l (fun x => sumList l (fun y => a x * b y + a y * b x)) := by
        rw [← sumList_const_mul]
        congr 1; funext x; rw [← sumList_const_mul]
      rw [hsplit]
      have hadd : sumList l (fun x => sumList l (fun y => a x * b y + a y * b x)) =
          sumList l (fun x => sumList l (fun y => a x * b y)) +
          sumList l (fun x => sumList l (fun y => a y * b x)) := by
        rw [← sumList_add]; congr 1; funext x; exact sumList_add l _ _
      rw [hadd, sumList_swap l l (fun x y => a y * b x), ← sumList_mul_sumList]
      have hmul : sumList l a * sumList l b + sumList l a * sumList l b =
          2 * (sumList l a * sumList l b) := by omega
      rw [hmul]; ac_rfl
    rw [← hrhs]; exact hpair
  omega


/-! ## Section 1: Theorem 1 — The Exact Hypercube Complement Protocol (`ag/39` Thm N39-2 Part 2) -/

/-- Insert bit `true` at coordinate `x : Fin N` into an `(N - 1)`-bit catalytic tape `tau`. -/
def ins1 {N : Nat} (hN : N ≥ 2) (tau : Fin (N - 1) → Bool) (x : Fin N) (i : Fin N) : Bool :=
  if hlt : i.val < x.val then
    tau ⟨i.val, by have := x.isLt; omega⟩
  else if heq : i.val = x.val then
    true
  else
    tau ⟨i.val - 1, by have := i.isLt; omega⟩

/-- Delete coordinate `x : Fin N` from an `N`-bit tape `m`, recovering an `(N - 1)`-bit tape. -/
def delAt {N : Nat} (hN : N ≥ 2) (m : Fin N → Bool) (x : Fin N) (j : Fin (N - 1)) : Bool :=
  if hlt : j.val < x.val then
    m ⟨j.val, by have := j.isLt; omega⟩
  else
    m ⟨j.val + 1, by have := j.isLt; omega⟩

/-- Round 1 (Alice): `R1 x tau := ins1 tau x`. -/
def hcR1 {N : Nat} (hN : N ≥ 2) (x : Fin N) (tau : Fin (N - 1) → Bool) : Fin N → Bool :=
  ins1 hN tau x

/-- Round 2 (Bob): if `m1 y = true`, send `complement(m1) ∨ e_y`; else send `0^N`. -/
def hcR2 {N : Nat} (y : Fin N) (m1 : Fin N → Bool) : Fin N → Bool :=
  if m1 y then (fun i => if i = y then true else !(m1 i))
  else (fun _ => false)

/-- Final output (Alice): read coordinate `x` of `m2`. -/
def hcOut {N : Nat} (x : Fin N) (m2 : Fin N → Bool) : Bool :=
  m2 x

/-- Final YES-restoration (Alice): delete coordinate `x` from `complement(m2) ∨ e_x`. -/
def hcRest {N : Nat} (hN : N ≥ 2) (x : Fin N) (m2 : Fin N → Bool) : Fin (N - 1) → Bool :=
  delAt hN (fun i => if i = x then true else !(m2 i)) x

/-- **Theorem 1 (`hypercube_complement_protocol_exact` — Parametric for ALL `N ≥ 2`):**
    The Hypercube Complement Protocol (`R = 2, s = 1, W = 0, c = N - 1`) achieves BOTH:
      (1) 100% Soundness & Completeness: `hcOut x (hcR2 y (hcR1 hN x tau)) = decide (x = y)`, AND
      (2) 100% Exact YES-Restoration: `x = y → hcRest hN x (hcR2 y (hcR1 hN x tau)) = tau`! -/
theorem hypercube_complement_protocol_exact (N : Nat) (hN : N ≥ 2)
    (x y : Fin N) (tau : Fin (N - 1) → Bool) :
    hcOut x (hcR2 y (hcR1 hN x tau)) = decide (x = y) ∧
    (x = y → hcRest hN x (hcR2 y (hcR1 hN x tau)) = tau) := by
  have hins_x : ins1 hN tau x x = true := by
    unfold ins1
    have hnot : ¬ (x.val < x.val) := Nat.lt_irrefl _
    simp [hnot]
  constructor
  · -- Soundness & Completeness
    by_cases hxy : x = y
    · subst hxy
      simp [hcOut, hcR2, hcR1, hins_x]
    · simp only [hcOut, hcR2, hcR1, decide_eq_false hxy]
      by_cases hm : ins1 hN tau x y = true
      · simp [hm, hxy, hins_x]
      · simp [hm]
  · -- 100% Exact YES-Restoration
    intro hxy
    subst hxy
    funext j
    simp only [hcRest, hcR2, hcR1, hins_x, ↓reduceIte, delAt]
    by_cases hlt : j.val < x.val
    · have hne : (⟨j.val, by have := j.isLt; omega⟩ : Fin N) ≠ x := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      simp only [hlt, ↓reduceDIte, hne, ↓reduceIte, Bool.not_not]
      unfold ins1
      simp only [hlt, ↓reduceDIte]
    · have hne : (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin N) ≠ x := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hnotlt : ¬ (j.val + 1 < x.val) := by omega
      have hnoteq : ¬ (j.val + 1 = x.val) := by omega
      simp only [hlt, ↓reduceDIte, hne, ↓reduceIte, Bool.not_not]
      unfold ins1
      simp only [hnotlt, hnoteq, ↓reduceDIte, Nat.add_sub_cancel]


/-! ## Section 2: Theorem 2 — Non-Deterministic Catalytic Injectivity & Cut Bound (`ag/39` Thm N39-1 Part 2(c)) -/

/-- Total accepting pairs `(f, c0) ∈ Fin F × Fin T` in an event `E`. -/
def countAcc2 {F T : Nat} (E : Fin F → Fin T → Bool) : Nat :=
  sumList (List.finRange F) (fun f => countFin (fun c0 => E f c0))

/-- **Theorem 2 (`nondet_catalytic_injectivity_and_cut_bound` — Parametric for ALL finite `F, T, M`):**
    For ANY non-deterministic catalytic machine with sound restoration (`accepts → finalCat = c0`)
    and read-once cut-splicing at cut `t`:
      (1) For EVERY fixed oracle `f`, the snapshot map `c0 ↦ snap f c0 (selW f c0)` is
          **strictly injective** on accepting initial tapes `{c0 | E f c0 = true}`, AND
      (2) `countAcc2 E ≤ M * maxOracleAccept` (which at `M = S * T` cancels `T = 2^{S_cat}`
          identically upon dividing by `F * T`!). -/
theorem nondet_catalytic_injectivity_and_cut_bound
    {F T M : Nat} {W : Type}
    (accepts : Fin F → Fin T → W → Bool)
    (finalCat : Fin F → Fin T → W → Fin T)
    (snap : Fin F → Fin T → W → Fin M)
    (splice : W → W → W)
    (hsplice : ∀ f c0 c0' w w',
      accepts f c0 w = true → accepts f c0' w' = true →
      snap f c0 w = snap f c0' w' →
      accepts f c0 (splice w w') = true ∧ finalCat f c0 (splice w w') = finalCat f c0' w')
    (hrest : ∀ f c0 w, accepts f c0 w = true → finalCat f c0 w = c0)
    (E : Fin F → Fin T → Bool) (selW : Fin F → Fin T → W)
    (hE_acc : ∀ f c0, E f c0 = true → accepts f c0 (selW f c0) = true)
    (maxOracleAccept : Nat)
    (hcap : ∀ m : Fin M,
      countFin (fun f : Fin F =>
        (List.finRange T).any (fun c0 => E f c0 && decide (snap f c0 (selW f c0) = m))) ≤
      maxOracleAccept) :
    (∀ f c0 c0', E f c0 = true → E f c0' = true →
      snap f c0 (selW f c0) = snap f c0' (selW f c0') → c0 = c0') ∧
    countAcc2 E ≤ M * maxOracleAccept := by
  have hinj : ∀ f c0 c0', E f c0 = true → E f c0' = true →
      snap f c0 (selW f c0) = snap f c0' (selW f c0') → c0 = c0' := by
    intro f c0 c0' hE hE' hsnap
    have ha := hE_acc f c0 hE
    have ha' := hE_acc f c0' hE'
    obtain ⟨hs_acc, hs_fin⟩ := hsplice f c0 c0' (selW f c0) (selW f c0') ha ha' hsnap
    have h1 := hrest f c0 (splice (selW f c0) (selW f c0')) hs_acc
    have h2 := hrest f c0' (selW f c0') ha'
    rw [hs_fin, h2] at h1
    exact h1.symm
  refine ⟨hinj, ?_⟩
  -- Rewrite `countAcc2 E` by stratifying over the cut snapshot `m : Fin M`
  have hstrat : countAcc2 E =
      sumList (List.finRange M) (fun m =>
        sumList (List.finRange F) (fun f =>
          sumList (List.finRange T) (fun c0 =>
            if E f c0 && decide (snap f c0 (selW f c0) = m) then 1 else 0))) := by
    rw [sumList_swap]
    unfold countAcc2 countFin
    apply sumList_congr; intro f _
    rw [sumList_swap]
    apply sumList_congr; intro c0 _
    cases hEf : E f c0
    · simp only [hEf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sumList_zero]
    · simp only [hEf, Bool.true_and, ↓reduceIte]
      have h1 : sumList (List.finRange M) (fun m => if decide (snap f c0 (selW f c0) = m) then 1 else 0) =
                sumList (List.finRange M) (fun m => if snap f c0 (selW f c0) = m then 1 else 0) := by
        apply sumList_congr; intro m _; simp
      rw [h1, sum_indicator_eq_one']
  rw [hstrat]
  -- For each `m` and `f`, by injectivity `hinj`, the inner `c0`-sum is ≤ `if any ... then 1 else 0`!
  have hper_m : ∀ m : Fin M,
      sumList (List.finRange F) (fun f =>
        sumList (List.finRange T) (fun c0 =>
          if E f c0 && decide (snap f c0 (selW f c0) = m) then 1 else 0)) ≤
      maxOracleAccept := by
    intro m
    have hle : sumList (List.finRange F) (fun f =>
          sumList (List.finRange T) (fun c0 =>
            if E f c0 && decide (snap f c0 (selW f c0) = m) then 1 else 0)) ≤
        countFin (fun f : Fin F =>
          (List.finRange T).any (fun c0 => E f c0 && decide (snap f c0 (selW f c0) = m))) := by
      unfold countFin
      apply sumList_le_sumList; intro f _
      cases hany : (List.finRange T).any (fun c0 => E f c0 && decide (snap f c0 (selW f c0) = m))
      · simp only [hany, Bool.false_eq_true, ↓reduceIte]
        have hzero : sumList (List.finRange T) (fun c0 =>
            if E f c0 && decide (snap f c0 (selW f c0) = m) then 1 else 0) = 0 := by
          rw [sumList_congr (g := fun _ => 0)]
          · exact sumList_zero _
          · intro c0 hc0
            have hfalse : (E f c0 && decide (snap f c0 (selW f c0) = m)) = false := by
              cases hval : E f c0 && decide (snap f c0 (selW f c0) = m)
              · rfl
              · exfalso
                have htrue : (List.finRange T).any
                    (fun c => E f c && decide (snap f c (selW f c) = m)) = true :=
                  List.any_eq_true.mpr ⟨c0, hc0, hval⟩
                rw [hany] at htrue; exact Bool.noConfusion htrue
            simp [hfalse]
        rw [hzero]; exact Nat.le_refl 0
      · simp only [hany, ↓reduceIte]
        apply sum_le_one_of_unique (List.finRange T) (List.nodup_finRange T)
        intro c0 c0' h1 h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
        exact hinj f c0 c0' h1.1 h2.1 (h1.2.trans h2.2.symm)
    exact Nat.le_trans hle (hcap m)
  have htot := sumList_le_sumList (List.finRange M) _ (fun _ => maxOracleAccept) (fun m _ => hper_m m)
  rw [sumList_const, List.length_finRange] at htot
  exact htot


/-! ## Section 3: Theorem 3 — Exact `R = 1.5` Strong-Sound Non-Det Packing (`ag/39` Thm N39-2 Part 1(a)) -/

/-- Memoryless `R = 1.5` non-deterministic catalytic protocol (Bob decides at R1; R2 restores). -/
structure NondetCat15 (X Y W_cnt M T : Nat) where
  M1   : Fin W_cnt → Fin X → Fin T → Fin M
  acc  : Fin W_cnt → Fin Y → Fin M → Bool
  M2   : Fin W_cnt → Fin Y → Fin M → Fin M
  rest : Fin W_cnt → Fin X → Fin M → Fin T

def NondetCat15.acceptAndRestore {X Y W_cnt M T : Nat} (P : NondetCat15 X Y W_cnt M T)
    (w : Fin W_cnt) (x : Fin X) (y : Fin Y) (τ : Fin T) : Bool :=
  let m1 := P.M1 w x τ
  P.acc w y m1 && decide (P.rest w x (P.M2 w y m1) = τ)

def NondetCat15.A {X Y W_cnt M T : Nat} (P : NondetCat15 X Y W_cnt M T)
    (w : Fin W_cnt) (m1 : Fin M) (x : Fin X) : Bool :=
  (List.finRange T).any (fun τ => decide (P.M1 w x τ = m1))

def NondetCat15.B {X Y W_cnt M T : Nat} (P : NondetCat15 X Y W_cnt M T)
    (w : Fin W_cnt) (m1 : Fin M) (y : Fin Y) : Bool :=
  P.acc w y m1

/-- **Theorem 3 (`r15_strong_sound_nondet_packing` — Parametric for ALL `X, Y, W_cnt, M, T, alpha_max, rho_num`):**
    For EVERY strong-sound `R = 1.5` non-deterministic catalytic protocol (allowing YES-only
    restoration of density `rho_num / T` and `τ`-aware Merlin!):
      `rho_num * countOnes f ≤ W_cnt * M * alpha_max`
    (so at `rho_num = T` and `M = 2^s * T`, `T = 2^c` cancels identically: `countOnes f ≤ 2^{W + s} * alpha_max`!). -/
theorem r15_strong_sound_nondet_packing {X Y W_cnt M T : Nat}
    (P : NondetCat15 X Y W_cnt M T) (f : Fin X → Fin Y → Bool)
    (alpha_max rho_num : Nat)
    (hstrong_sound : ∀ w x y τ, P.acc w y (P.M1 w x τ) = true → f x y = true)
    (hcomplete : ∀ x y, f x y = true →
      rho_num ≤ countFin (fun τ : Fin T =>
        (List.finRange W_cnt).any (fun w => P.acceptAndRestore w x y τ)))
    (hrect_cap : ∀ (A : Fin X → Bool) (B : Fin Y → Bool),
      (∀ x y, A x = true → B y = true → f x y = true) →
      countFin A * countFin B ≤ alpha_max) :
    rho_num * countOnes f ≤ W_cnt * M * alpha_max := by
  -- Step 1: Lower bound `rho_num * countOnes f` by double sum of `countFin (fun τ => ∃ w, ...)`
  have hstep1 : rho_num * countOnes f ≤
      sumList (List.finRange X) (fun x =>
        sumList (List.finRange Y) (fun y =>
          countFin (fun τ : Fin T =>
            (List.finRange W_cnt).any (fun w => P.acceptAndRestore w x y τ)))) := by
    unfold countOnes countFin
    rw [← sumList_const_mul]
    apply sumList_le_sumList; intro x _
    rw [← sumList_const_mul]
    apply sumList_le_sumList; intro y _
    cases hf : f x y
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]; exact Nat.zero_le _
    · simp only [hf, ↓reduceIte, Nat.mul_one]
      exact hcomplete x y hf
  -- Step 2: For every `(x, y)`, bound `count_τ (∃ w, acceptAndRestore w x y τ)` by
  --         `∑_w ∑_{m1} (if A w m1 x && B w m1 y then 1 else 0)`!
  have hxy_le : ∀ (x : Fin X) (y : Fin Y),
      countFin (fun τ : Fin T =>
        (List.finRange W_cnt).any (fun w => P.acceptAndRestore w x y τ)) ≤
      sumList (List.finRange W_cnt) (fun w =>
        sumList (List.finRange M) (fun m1 =>
          if P.A w m1 x && P.B w m1 y then 1 else 0)) := by
    intro x y
    -- First bound each `τ` indicator by `∑_w ∑_{m1} (if M1 w x τ = m1 ∧ acceptAndRestore w x y τ then 1 else 0)`
    have h1 : countFin (fun τ : Fin T =>
          (List.finRange W_cnt).any (fun w => P.acceptAndRestore w x y τ)) ≤
        sumList (List.finRange T) (fun τ =>
          sumList (List.finRange W_cnt) (fun w =>
            sumList (List.finRange M) (fun m1 =>
              if decide (P.M1 w x τ = m1) && P.acceptAndRestore w x y τ then 1 else 0))) := by
      unfold countFin
      apply sumList_le_sumList; intro τ _
      cases hany : (List.finRange W_cnt).any (fun w => P.acceptAndRestore w x y τ)
      · simp only [hany, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
      · simp only [hany, ↓reduceIte]
        obtain ⟨w0, hw0, hacc0⟩ := List.any_eq_true.mp hany
        have hm1_ge1 : 1 ≤ sumList (List.finRange M) (fun m1 =>
            if decide (P.M1 w0 x τ = m1) && P.acceptAndRestore w0 x y τ then 1 else 0) :=
          one_le_sum_of_mem (List.finRange M)
            (fun m1 => decide (P.M1 w0 x τ = m1) && P.acceptAndRestore w0 x y τ)
            (List.mem_finRange (P.M1 w0 x τ)) (by simp [hacc0])
        have hw_ge1 : 1 ≤ sumList (List.finRange W_cnt) (fun w =>
            if w = w0 then 1 else 0) := by
          rw [sum_indicator_eq_one w0]; exact Nat.le_refl 1
        refine Nat.le_trans hw_ge1 ?_
        apply sumList_le_sumList; intro w _
        by_cases hww : w = w0
        · subst hww; simp only [↓reduceIte]; exact hm1_ge1
        · simp only [hww, ↓reduceIte]; exact Nat.zero_le _
    -- Swap `τ` inside `(w, m1)`
    have hswap :
        sumList (List.finRange T) (fun τ =>
          sumList (List.finRange W_cnt) (fun w =>
            sumList (List.finRange M) (fun m1 =>
              if decide (P.M1 w x τ = m1) && P.acceptAndRestore w x y τ then 1 else 0))) =
        sumList (List.finRange W_cnt) (fun w =>
          sumList (List.finRange M) (fun m1 =>
            sumList (List.finRange T) (fun τ =>
              if decide (P.M1 w x τ = m1) && P.acceptAndRestore w x y τ then 1 else 0))) := by
      rw [sumList_swap]
      apply sumList_congr; intro w _
      exact sumList_swap _ _ _
    rw [hswap] at h1
    refine Nat.le_trans h1 ?_
    apply sumList_le_sumList; intro w _
    apply sumList_le_sumList; intro m1 _
    -- For fixed `(w, m1)`, at most ONE `τ` (namely `P.rest w x (P.M2 w y m1)`) can match!
    cases hAB : P.A w m1 x && P.B w m1 y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : sumList (List.finRange T) (fun τ =>
          if decide (P.M1 w x τ = m1) && P.acceptAndRestore w x y τ then 1 else 0) = 0 := by
        rw [sumList_congr (g := fun _ => 0)]
        · exact sumList_zero _
        · intro τ _
          cases hcond : decide (P.M1 w x τ = m1) && P.acceptAndRestore w x y τ
          · rfl
          · exfalso
            simp only [Bool.and_eq_true, decide_eq_true_eq, NondetCat15.acceptAndRestore] at hcond
            rcases hcond with ⟨hm1, hacc, _⟩
            rw [hm1] at hacc
            have hA : P.A w m1 x = true := by
              unfold NondetCat15.A
              exact List.any_eq_true.mpr ⟨τ, List.mem_finRange τ, by simp [hm1]⟩
            have hB : P.B w m1 y = true := hacc
            rw [hA, hB] at hAB; exact Bool.noConfusion hAB
      rw [h0]; exact Nat.le_refl 0
    · simp only [↓reduceIte]
      apply sum_le_one_of_unique (List.finRange T) (List.nodup_finRange T)
      intro τ1 τ2 h1 h2
      simp only [Bool.and_eq_true, decide_eq_true_eq, NondetCat15.acceptAndRestore] at h1 h2
      rcases h1 with ⟨hm1, _, hr1⟩
      rcases h2 with ⟨hm2, _, hr2⟩
      rw [hm1] at hr1; rw [hm2] at hr2
      exact hr1.symm.trans hr2
  -- Step 3: Sum `hxy_le` over `(x, y)` and swap to `∑_{w, m1} |A w m1| * |B w m1|`
  have hstep2 :
      sumList (List.finRange X) (fun x =>
        sumList (List.finRange Y) (fun y =>
          countFin (fun τ : Fin T =>
            (List.finRange W_cnt).any (fun w => P.acceptAndRestore w x y τ)))) ≤
      sumList (List.finRange W_cnt) (fun w =>
        sumList (List.finRange M) (fun m1 =>
          countFin (P.A w m1) * countFin (P.B w m1))) := by
    have hle := sumList_le_sumList (List.finRange X) _ _ (fun x _ =>
      sumList_le_sumList (List.finRange Y) _ _ (fun y _ => hxy_le x y))
    have hswap :
        sumList (List.finRange X) (fun x =>
          sumList (List.finRange Y) (fun y =>
            sumList (List.finRange W_cnt) (fun w =>
              sumList (List.finRange M) (fun m1 =>
                if P.A w m1 x && P.B w m1 y then 1 else 0)))) =
        sumList (List.finRange W_cnt) (fun w =>
          sumList (List.finRange M) (fun m1 =>
            countFin (P.A w m1) * countFin (P.B w m1))) := by
      have s1 : ∀ x,
          sumList (List.finRange Y) (fun y =>
            sumList (List.finRange W_cnt) (fun w =>
              sumList (List.finRange M) (fun m1 => if P.A w m1 x && P.B w m1 y then 1 else 0))) =
          sumList (List.finRange W_cnt) (fun w =>
            sumList (List.finRange Y) (fun y =>
              sumList (List.finRange M) (fun m1 => if P.A w m1 x && P.B w m1 y then 1 else 0))) :=
        fun x => sumList_swap _ _ _
      rw [sumList_congr (fun x _ => s1 x), sumList_swap]
      apply sumList_congr; intro w _
      have s2 : ∀ x,
          sumList (List.finRange Y) (fun y =>
            sumList (List.finRange M) (fun m1 => if P.A w m1 x && P.B w m1 y then 1 else 0)) =
          sumList (List.finRange M) (fun m1 =>
            sumList (List.finRange Y) (fun y => if P.A w m1 x && P.B w m1 y then 1 else 0)) :=
        fun x => sumList_swap _ _ _
      rw [sumList_congr (fun x _ => s2 x), sumList_swap]
      apply sumList_congr; intro m1 _
      unfold countFin
      rw [← sumList_mul_const]
      apply sumList_congr; intro x _
      rw [← sumList_const_mul]
      apply sumList_congr; intro y _
      cases P.A w m1 x <;> cases P.B w m1 y <;> rfl
    rw [hswap] at hle
    exact hle
  -- Step 4: Each `(w, m1)` rectangle is 1-monochromatic by strong soundness, hence `≤ alpha_max`!
  have hstep3 :
      sumList (List.finRange W_cnt) (fun w =>
        sumList (List.finRange M) (fun m1 =>
          countFin (P.A w m1) * countFin (P.B w m1))) ≤
      W_cnt * M * alpha_max := by
    have hmono : ∀ w m1, countFin (P.A w m1) * countFin (P.B w m1) ≤ alpha_max := by
      intro w m1
      apply hrect_cap (P.A w m1) (P.B w m1)
      intro x y hA hB
      unfold NondetCat15.A at hA
      obtain ⟨τ, _, hτ⟩ := List.any_eq_true.mp hA
      have hm1 : P.M1 w x τ = m1 := of_decide_eq_true hτ
      rw [← hm1] at hB
      exact hstrong_sound w x y τ hB
    have h1 := sumList_le_sumList (List.finRange W_cnt) _ (fun _ => M * alpha_max) (fun w _ => by
      have h2 := sumList_le_sumList (List.finRange M) _ (fun _ => alpha_max) (fun m1 _ => hmono w m1)
      rw [sumList_const, List.length_finRange] at h2
      exact h2)
    rw [sumList_const, List.length_finRange, ← Nat.mul_assoc] at h1
    exact h1
  exact Nat.le_trans hstep1 (Nat.le_trans hstep2 hstep3)


/-! ## Section 4: Theorem 4 — Exact `R = 2` YES-Only `τ`-Aware Non-Det Cauchy–Schwarz Packing (`ag/39` Thm N39-2 Part 3(a)) -/

/-- Memoryless `R = 2` non-deterministic catalytic protocol (Alice decides & restores at R2). -/
structure NondetCat2 (X Y W_cnt M T : Nat) where
  M1   : Fin W_cnt → Fin X → Fin T → Fin M
  M2   : Fin W_cnt → Fin Y → Fin M → Fin M
  rest : Fin W_cnt → Fin X → Fin M → Fin T
  out  : Fin W_cnt → Fin X → Fin M → Bool

def NondetCat2.acceptAndRestore {X Y W_cnt M T : Nat} (P : NondetCat2 X Y W_cnt M T)
    (w : Fin W_cnt) (x : Fin X) (y : Fin Y) (τ : Fin T) : Bool :=
  let m1 := P.M1 w x τ
  let m2 := P.M2 w y m1
  P.out w x m2 && decide (P.rest w x m2 = τ)

def NondetCat2.A {X Y W_cnt M T : Nat} (P : NondetCat2 X Y W_cnt M T)
    (w : Fin W_cnt) (m1 m2 : Fin M) (x : Fin X) : Bool :=
  decide (P.M1 w x (P.rest w x m2) = m1) && P.out w x m2

def NondetCat2.B {X Y W_cnt M T : Nat} (P : NondetCat2 X Y W_cnt M T)
    (w : Fin W_cnt) (m1 m2 : Fin M) (y : Fin Y) : Bool :=
  decide (P.M2 w y m1 = m2)

/-- Flat list of all transcript triples `(w, m1, m2) ∈ Fin W_cnt × Fin M × Fin M`. -/
def allTriples (W_cnt M : Nat) : List (Fin W_cnt × Fin M × Fin M) :=
  (List.finRange W_cnt).flatMap (fun w =>
    (List.finRange M).flatMap (fun m1 =>
      (List.finRange M).map (fun m2 => (w, m1, m2))))

private theorem sumList_allTriples {W_cnt M : Nat} (g : Fin W_cnt → Fin M → Fin M → Nat) :
    sumList (allTriples W_cnt M) (fun t => g t.1 t.2.1 t.2.2) =
    sumList (List.finRange W_cnt) (fun w =>
      sumList (List.finRange M) (fun m1 =>
        sumList (List.finRange M) (fun m2 => g w m1 m2))) := by
  unfold allTriples
  rw [sumList_flatMap]
  apply sumList_congr; intro w _
  rw [sumList_flatMap]
  apply sumList_congr; intro m1 _
  exact sumList_map (List.finRange M) (fun m2 => (w, m1, m2)) (fun t => g t.1 t.2.1 t.2.2)

/-- **Theorem 4 (`r2_yes_only_nondet_cauchy_schwarz_packing` — Parametric for ALL `X, Y, W_cnt, M, T, alpha_max, rho_num`):**
    For EVERY `R = 2` non-deterministic catalytic protocol — EVEN under **YES-only restoration**
    (density `rho_num / T`) AND **`τ`-aware Merlin** `w = w(x, y, τ)` — if every monochromatic
    `1`-rectangle `A × B ⊆ f⁻¹(1)` satisfies `|A| * |B| ≤ alpha_max`, then:
      `(rho_num * countOnes f) ^ 2 ≤ alpha_max * (W_cnt * M) ^ 2 * X * Y`!
    Dividing by `(T * X * Y)^2` yields `((rho_num/T) · μ(f⁻¹(1)))^2 ≤ α_μ(f) · (2^{W + s})^2`
    when `M = 2^s * T`, cancelling `T^2 = 2^{2c}` identically at `c = ∞`! -/
theorem r2_yes_only_nondet_cauchy_schwarz_packing {X Y W_cnt M T : Nat}
    (P : NondetCat2 X Y W_cnt M T) (f : Fin X → Fin Y → Bool)
    (alpha_max rho_num : Nat)
    (hsound : ∀ w x y τ, P.acceptAndRestore w x y τ = true → f x y = true)
    (hcomplete : ∀ x y, f x y = true →
      rho_num ≤ countFin (fun τ : Fin T =>
        (List.finRange W_cnt).any (fun w => P.acceptAndRestore w x y τ)))
    (hrect_cap : ∀ (A : Fin X → Bool) (B : Fin Y → Bool),
      (∀ x y, A x = true → B y = true → f x y = true) →
      countFin A * countFin B ≤ alpha_max) :
    (rho_num * countOnes f) * (rho_num * countOnes f) ≤
    alpha_max * ((W_cnt * M) * (W_cnt * M)) * X * Y := by
  -- Step 1: Lower bound `rho_num * countOnes f ≤ ∑_{w, m1, m2} |A w m1 m2| * |B w m1 m2|`
  have hstep1 : rho_num * countOnes f ≤
      sumList (List.finRange W_cnt) (fun w =>
        sumList (List.finRange M) (fun m1 =>
          sumList (List.finRange M) (fun m2 =>
            countFin (P.A w m1 m2) * countFin (P.B w m1 m2)))) := by
    have hlow : rho_num * countOnes f ≤
        sumList (List.finRange X) (fun x =>
          sumList (List.finRange Y) (fun y =>
            countFin (fun τ : Fin T =>
              (List.finRange W_cnt).any (fun w => P.acceptAndRestore w x y τ)))) := by
      unfold countOnes countFin
      rw [← sumList_const_mul]
      apply sumList_le_sumList; intro x _
      rw [← sumList_const_mul]
      apply sumList_le_sumList; intro y _
      cases hf : f x y
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]; exact Nat.zero_le _
      · simp only [hf, ↓reduceIte, Nat.mul_one]; exact hcomplete x y hf
    -- Pointwise `(x, y)` bound via exact bijection `(M1=m1 ∧ M2=m2 ∧ accRest) ↔ (A ∧ B ∧ τ=rest)`
    have hxy_le : ∀ (x : Fin X) (y : Fin Y),
        countFin (fun τ : Fin T =>
          (List.finRange W_cnt).any (fun w => P.acceptAndRestore w x y τ)) ≤
        sumList (List.finRange W_cnt) (fun w =>
          sumList (List.finRange M) (fun m1 =>
            sumList (List.finRange M) (fun m2 =>
              if P.A w m1 m2 x && P.B w m1 m2 y then 1 else 0))) := by
      intro x y
      have h1 : countFin (fun τ : Fin T =>
            (List.finRange W_cnt).any (fun w => P.acceptAndRestore w x y τ)) ≤
          sumList (List.finRange T) (fun τ =>
            sumList (List.finRange W_cnt) (fun w =>
              sumList (List.finRange M) (fun m1 =>
                sumList (List.finRange M) (fun m2 =>
                  if P.A w m1 m2 x && P.B w m1 m2 y && decide (τ = P.rest w x m2) then 1 else 0)))) := by
        unfold countFin
        apply sumList_le_sumList; intro τ _
        cases hany : (List.finRange W_cnt).any (fun w => P.acceptAndRestore w x y τ)
        · simp only [hany, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
        · simp only [hany, ↓reduceIte]
          obtain ⟨w0, _, hacc0⟩ := List.any_eq_true.mp hany
          simp only [NondetCat2.acceptAndRestore, Bool.and_eq_true, decide_eq_true_eq] at hacc0
          rcases hacc0 with ⟨hout0, hrest0⟩
          let m1_0 := P.M1 w0 x τ
          let m2_0 := P.M2 w0 y m1_0
          have hAB_true : (P.A w0 m1_0 m2_0 x && P.B w0 m1_0 m2_0 y && decide (τ = P.rest w0 x m2_0)) = true := by
            simp [NondetCat2.A, NondetCat2.B, m1_0, m2_0, hrest0, hout0]
          have hm2_ge1 : 1 ≤ sumList (List.finRange M) (fun m2 =>
              if P.A w0 m1_0 m2 x && P.B w0 m1_0 m2 y && decide (τ = P.rest w0 x m2) then 1 else 0) :=
            one_le_sum_of_mem (List.finRange M) _ (List.mem_finRange m2_0) hAB_true
          have hm1_ge1 : 1 ≤ sumList (List.finRange M) (fun m1 =>
              sumList (List.finRange M) (fun m2 =>
                if P.A w0 m1 m2 x && P.B w0 m1 m2 y && decide (τ = P.rest w0 x m2) then 1 else 0)) := by
            have := sum_indicator_eq_one m1_0
            refine Nat.le_trans (Nat.le_of_eq this.symm) ?_
            apply sumList_le_sumList; intro m1 _
            by_cases hm : m1 = m1_0
            · rw [hm]; simp only [↓reduceIte]; exact hm2_ge1
            · simp only [hm, ↓reduceIte]; exact Nat.zero_le _
          have := sum_indicator_eq_one w0
          refine Nat.le_trans (Nat.le_of_eq this.symm) ?_
          apply sumList_le_sumList; intro w _
          by_cases hw : w = w0
          · subst hw; simp only [↓reduceIte]; exact hm1_ge1
          · simp only [hw, ↓reduceIte]; exact Nat.zero_le _
      -- Swap `τ` all the way inside `(w, m1, m2)` and evaluate the `τ`-sum identically!
      have hswap :
          sumList (List.finRange T) (fun τ =>
            sumList (List.finRange W_cnt) (fun w =>
              sumList (List.finRange M) (fun m1 =>
                sumList (List.finRange M) (fun m2 =>
                  if P.A w m1 m2 x && P.B w m1 m2 y && decide (τ = P.rest w x m2) then 1 else 0)))) =
          sumList (List.finRange W_cnt) (fun w =>
            sumList (List.finRange M) (fun m1 =>
              sumList (List.finRange M) (fun m2 =>
                if P.A w m1 m2 x && P.B w m1 m2 y then 1 else 0))) := by
        rw [sumList_swap]
        apply sumList_congr; intro w _
        rw [sumList_swap]
        apply sumList_congr; intro m1 _
        rw [sumList_swap]
        apply sumList_congr; intro m2 _
        cases hAB : P.A w m1 m2 x && P.B w m1 m2 y
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, sumList_zero]
        · simp only [Bool.true_and, ↓reduceIte]
          have hc : sumList (List.finRange T) (fun τ => if decide (τ = P.rest w x m2) then 1 else 0) =
                    sumList (List.finRange T) (fun τ => if τ = P.rest w x m2 then 1 else 0) := by
            apply sumList_congr; intro τ _; simp
          rw [hc, sum_indicator_eq_one]
      rw [hswap] at h1
      exact h1
    have hsum := sumList_le_sumList (List.finRange X) _ _ (fun x _ =>
      sumList_le_sumList (List.finRange Y) _ _ (fun y _ => hxy_le x y))
    -- Swap `(x, y)` inside `(w, m1, m2)`
    have hswap_xy :
        sumList (List.finRange X) (fun x =>
          sumList (List.finRange Y) (fun y =>
            sumList (List.finRange W_cnt) (fun w =>
              sumList (List.finRange M) (fun m1 =>
                sumList (List.finRange M) (fun m2 =>
                  if P.A w m1 m2 x && P.B w m1 m2 y then 1 else 0))))) =
        sumList (List.finRange W_cnt) (fun w =>
          sumList (List.finRange M) (fun m1 =>
            sumList (List.finRange M) (fun m2 =>
              countFin (P.A w m1 m2) * countFin (P.B w m1 m2)))) := by
      have s1 : ∀ x,
          sumList (List.finRange Y) (fun y =>
            sumList (List.finRange W_cnt) (fun w =>
              sumList (List.finRange M) (fun m1 =>
                sumList (List.finRange M) (fun m2 => if P.A w m1 m2 x && P.B w m1 m2 y then 1 else 0)))) =
          sumList (List.finRange W_cnt) (fun w =>
            sumList (List.finRange Y) (fun y =>
              sumList (List.finRange M) (fun m1 =>
                sumList (List.finRange M) (fun m2 => if P.A w m1 m2 x && P.B w m1 m2 y then 1 else 0)))) :=
        fun x => sumList_swap _ _ _
      rw [sumList_congr (fun x _ => s1 x), sumList_swap]
      apply sumList_congr; intro w _
      have s2 : ∀ x,
          sumList (List.finRange Y) (fun y =>
            sumList (List.finRange M) (fun m1 =>
              sumList (List.finRange M) (fun m2 => if P.A w m1 m2 x && P.B w m1 m2 y then 1 else 0))) =
          sumList (List.finRange M) (fun m1 =>
            sumList (List.finRange Y) (fun y =>
              sumList (List.finRange M) (fun m2 => if P.A w m1 m2 x && P.B w m1 m2 y then 1 else 0))) :=
        fun x => sumList_swap _ _ _
      rw [sumList_congr (fun x _ => s2 x), sumList_swap]
      apply sumList_congr; intro m1 _
      have s3 : ∀ x,
          sumList (List.finRange Y) (fun y =>
            sumList (List.finRange M) (fun m2 => if P.A w m1 m2 x && P.B w m1 m2 y then 1 else 0)) =
          sumList (List.finRange M) (fun m2 =>
            sumList (List.finRange Y) (fun y => if P.A w m1 m2 x && P.B w m1 m2 y then 1 else 0)) :=
        fun x => sumList_swap _ _ _
      rw [sumList_congr (fun x _ => s3 x), sumList_swap]
      apply sumList_congr; intro m2 _
      unfold countFin
      rw [← sumList_mul_const]
      apply sumList_congr; intro x _
      rw [← sumList_const_mul]
      apply sumList_congr; intro y _
      cases P.A w m1 m2 x <;> cases P.B w m1 m2 y <;> rfl
    rw [hswap_xy] at hsum
    exact Nat.le_trans hlow hsum
  -- Step 2: Apply weighted Cauchy–Schwarz over `allTriples W_cnt M`!
  have hsq_le :
      (rho_num * countOnes f) * (rho_num * countOnes f) ≤
      (sumList (allTriples W_cnt M) (fun t => countFin (P.A t.1 t.2.1 t.2.2) * countFin (P.B t.1 t.2.1 t.2.2))) *
      (sumList (allTriples W_cnt M) (fun t => countFin (P.A t.1 t.2.1 t.2.2) * countFin (P.B t.1 t.2.1 t.2.2))) := by
    rw [sumList_allTriples (fun w m1 m2 => countFin (P.A w m1 m2) * countFin (P.B w m1 m2))]
    exact Nat.mul_le_mul hstep1 hstep1
  have hcap : ∀ t ∈ allTriples W_cnt M,
      countFin (P.A t.1 t.2.1 t.2.2) * countFin (P.B t.1 t.2.1 t.2.2) ≤ alpha_max := by
    intro t _
    apply hrect_cap (P.A t.1 t.2.1 t.2.2) (P.B t.1 t.2.1 t.2.2)
    intro x y hA hB
    simp only [NondetCat2.A, NondetCat2.B, Bool.and_eq_true, decide_eq_true_eq] at hA hB
    rcases hA with ⟨hm1, hout⟩
    apply hsound t.1 x y (P.rest t.1 x t.2.2)
    simp [NondetCat2.acceptAndRestore, hm1, hB, hout]
  have hcs := nat_weighted_cs (allTriples W_cnt M)
    (fun t => countFin (P.A t.1 t.2.1 t.2.2))
    (fun t => countFin (P.B t.1 t.2.1 t.2.2)) alpha_max hcap
  rw [sumList_allTriples (fun w m1 m2 => countFin (P.A w m1 m2)),
      sumList_allTriples (fun w m1 m2 => countFin (P.B w m1 m2))] at hcs
  -- Step 3: Exact marginal bounds `∑ |A| ≤ W_cnt * M * X` and `∑ |B| = W_cnt * M * Y`!
  have hsumA :
      sumList (List.finRange W_cnt) (fun w =>
        sumList (List.finRange M) (fun m1 =>
          sumList (List.finRange M) (fun m2 => countFin (P.A w m1 m2)))) ≤
      W_cnt * M * X := by
    have hper_w : ∀ w : Fin W_cnt,
        sumList (List.finRange M) (fun m1 =>
          sumList (List.finRange M) (fun m2 => countFin (P.A w m1 m2))) ≤ M * X := by
      intro w
      rw [sumList_swap]
      have hper_m2 : ∀ m2 : Fin M,
          sumList (List.finRange M) (fun m1 => countFin (P.A w m1 m2)) ≤ X := by
        intro m2
        have hle : sumList (List.finRange M) (fun m1 => countFin (P.A w m1 m2)) ≤
            sumList (List.finRange M) (fun m1 => countFin (fun x => decide (P.M1 w x (P.rest w x m2) = m1))) := by
          apply sumList_le_sumList; intro m1 _
          unfold countFin
          apply sumList_le_sumList; intro x _
          unfold NondetCat2.A
          cases hd : decide (P.M1 w x (P.rest w x m2) = m1)
          · simp [hd]
          · cases P.out w x m2 <;> simp [hd]
        exact Nat.le_trans hle (Nat.le_of_eq (sum_count_unique (fun x => P.M1 w x (P.rest w x m2))))
      have h := sumList_le_sumList (List.finRange M) _ (fun _ => X) (fun m2 _ => hper_m2 m2)
      rw [sumList_const, List.length_finRange] at h; exact h
    have h := sumList_le_sumList (List.finRange W_cnt) _ (fun _ => M * X) (fun w _ => hper_w w)
    rw [sumList_const, List.length_finRange, ← Nat.mul_assoc] at h; exact h
  have hsumB :
      sumList (List.finRange W_cnt) (fun w =>
        sumList (List.finRange M) (fun m1 =>
          sumList (List.finRange M) (fun m2 => countFin (P.B w m1 m2)))) =
      W_cnt * M * Y := by
    have hper_w : ∀ w : Fin W_cnt,
        sumList (List.finRange M) (fun m1 =>
          sumList (List.finRange M) (fun m2 => countFin (P.B w m1 m2))) = M * Y := by
      intro w
      have hper_m1 : ∀ m1 : Fin M,
          sumList (List.finRange M) (fun m2 => countFin (P.B w m1 m2)) = Y :=
        fun m1 => sum_count_unique (fun y => P.M2 w y m1)
      rw [sumList_congr (fun m1 _ => hper_m1 m1), sumList_const, List.length_finRange]
    rw [sumList_congr (fun w _ => hper_w w), sumList_const, List.length_finRange, ← Nat.mul_assoc]
  rw [hsumB] at hcs
  have hfin :
      alpha_max *
        sumList (List.finRange W_cnt) (fun w =>
          sumList (List.finRange M) (fun m1 =>
            sumList (List.finRange M) (fun m2 => countFin (P.A w m1 m2)))) *
        (W_cnt * M * Y) ≤
      alpha_max * ((W_cnt * M) * (W_cnt * M)) * X * Y := by
    have h1 := Nat.mul_le_mul_right (W_cnt * M * Y) (Nat.mul_le_mul_left alpha_max hsumA)
    have hre : alpha_max * (W_cnt * M * X) * (W_cnt * M * Y) =
               alpha_max * ((W_cnt * M) * (W_cnt * M)) * X * Y := by ac_rfl
    rw [hre] at h1; exact h1
  exact Nat.le_trans hsq_le (Nat.le_trans hcs hfin)


/-! ## Section 5: Theorem 5 — Exact Algebraic `CatBWPeb` & `AM-CatBWPeb` Polynomial Identities (`ag/39` Thm N39-1 Part 3) -/

/-- **Theorem 5 (`am_catbwpeb_exact_polynomial_identities` — Parametric for ALL `Int`):**
    Simultaneously verifies ALL FOUR exact formal algebraic cancellation identities of
    Theorem N39-1 Part 3:
      (a) 3-MAC bilinear `CatBWPeb(1, 2)` squaring:
          `-2 * t0 * t1 + (t0 + u) * (t1 - u) + (t0 - u) * (t1 + u) = -2 * u * u`,
      (b) Repaired 3-MAC `s=1, c=1` squaring:
          `2 * t0 * t0 - (t0 + u) * (t0 + u) - (t0 - u) * (t0 - u) = -2 * u * u`,
      (c) 3-MAC `AM-CatBWPeb(2, 1)` on `(x1*y1, x2*y2)`:
          `-v1 * (t0 + u1) - v2 * (t0 + u2) + (v1 + v2) * t0 = -(u1 * v1 + u2 * v2)`,
      (d) 4-MAC `AM-CatBWPeb(1, 2)` on `P_3 = x1*x2*x3`:
          `-t0 * t1 + (t0 + u1) * (t1 + v2) - (t0 + u1 + u2) * (t1 + v2 + v1) + (t0 + u2) * (t1 + v1) = -(u1 * v1 + u2 * v2)`. -/
theorem am_catbwpeb_exact_polynomial_identities
    (t0 t1 u u1 u2 v1 v2 : Int) :
    (-2 * t0 * t1 + (t0 + u) * (t1 - u) + (t0 - u) * (t1 + u) = -2 * u * u) ∧
    (2 * t0 * t0 - (t0 + u) * (t0 + u) - (t0 - u) * (t0 - u) = -2 * u * u) ∧
    (-v1 * (t0 + u1) - v2 * (t0 + u2) + (v1 + v2) * t0 = -(u1 * v1 + u2 * v2)) ∧
    (-t0 * t1 + (t0 + u1) * (t1 + v2) - (t0 + u1 + u2) * (t1 + v2 + v1) + (t0 + u2) * (t1 + v1) =
      -(u1 * v1 + u2 * v2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (a) 3-MAC bilinear squaring
    have h1 : (t0 + u) * (t1 - u) = t0 * t1 - t0 * u + u * t1 - u * u := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
    have h2 : (t0 - u) * (t1 + u) = t0 * t1 + t0 * u - u * t1 - u * u := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
    have h3 : -2 * t0 * t1 = -(2 * (t0 * t1)) := by
      rw [Int.mul_assoc, Int.neg_mul]
    have h4 : -2 * u * u = -(2 * (u * u)) := by
      rw [Int.mul_assoc, Int.neg_mul]
    rw [h1, h2, h3, h4]; omega
  · -- (b) 3-MAC s=1, c=1 squaring
    have h1 : (t0 + u) * (t0 + u) = t0 * t0 + t0 * u + u * t0 + u * u := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have h2 : (t0 - u) * (t0 - u) = t0 * t0 - t0 * u - u * t0 + u * u := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have h3 : 2 * t0 * t0 = 2 * (t0 * t0) := Int.mul_assoc 2 t0 t0
    have h4 : -2 * u * u = -(2 * (u * u)) := by rw [Int.mul_assoc, Int.neg_mul]
    rw [h1, h2, h3, h4]; omega
  · -- (c) 3-MAC AM-CatBWPeb(2, 1)
    have h1 : -v1 * (t0 + u1) = -(v1 * t0 + v1 * u1) := by
      rw [Int.neg_mul, Int.mul_add]
    have h2 : v2 * (t0 + u2) = v2 * t0 + v2 * u2 := Int.mul_add v2 t0 u2
    have h3 : (v1 + v2) * t0 = v1 * t0 + v2 * t0 := Int.add_mul v1 v2 t0
    have hc1 : v1 * u1 = u1 * v1 := Int.mul_comm v1 u1
    have hc2 : v2 * u2 = u2 * v2 := Int.mul_comm v2 u2
    rw [h1, h2, h3, hc1, hc2]; omega
  · -- (d) 4-MAC AM-CatBWPeb(1, 2) on P_3
    have h1 : (t0 + u1) * (t1 + v2) = t0 * t1 + t0 * v2 + u1 * t1 + u1 * v2 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have h2 : (t0 + u1 + u2) * (t1 + v2 + v1) =
        t0 * t1 + t0 * v2 + t0 * v1 +
        u1 * t1 + u1 * v2 + u1 * v1 +
        u2 * t1 + u2 * v2 + u2 * v1 := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add, Int.mul_add]; omega
    have h3 : (t0 + u2) * (t1 + v1) = t0 * t1 + t0 * v1 + u2 * t1 + u2 * v1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have h4 : -t0 * t1 = -(t0 * t1) := Int.neg_mul t0 t1
    rw [h1, h2, h3, h4]; omega

end NondetCatalyticPebbles

#print axioms NondetCatalyticPebbles.hypercube_complement_protocol_exact
#print axioms NondetCatalyticPebbles.nondet_catalytic_injectivity_and_cut_bound
#print axioms NondetCatalyticPebbles.r15_strong_sound_nondet_packing
#print axioms NondetCatalyticPebbles.r2_yes_only_nondet_cauchy_schwarz_packing
#print axioms NondetCatalyticPebbles.am_catbwpeb_exact_polynomial_identities
