/-!
# ConditionalSurpriseLean.AvoidanceCount

Exact `(3/2)^S` linear-algebraic duality theorem for conditional surprise simulation
over finite `F_2`-vector spaces `Vec p := Fin p -> Bool`.

Main results:
1. `duality_perp_perp`: Finite-dimensional `F_2` duality `(S^perp)^perp = S`.
2. `spanCard_eq_pow_dim`, `perpCard_eq_pow`: Exact subspace and orthogonal complement counts.
3. `avoidance_count_le` (Lemma 1): Span-avoidance count is `0` if `F 0 = true` and `<= 2^(p - 1)`
   if `F 0 = false`, proved via explicit coordinate-elimination linear quotients `elimCoord`.
4. `covered_uT_bound` (Theorem 1): Exact per-`T` bound on `C(R_T, T)` directly from the
   mask-covering definition in `R_T`.
5. `BVec_card_le_dim`, `dual_closure_injection`, `dual_closure_sum_bound`,
   `dual_closure_sum_cor`, `dual_closure_weighted_bound` (Theorem 2):
   Inclusion-minimal spanning subsets `B(T) <= T^c`, injectivity on `T_+(R)`,
   and exact integer weighted sum bounds `(3/2)^S` and `(k + 1/2)^S`.
-/

namespace ConditionalSurprise

/-! ## Section 1: Finite `F_2`-vector spaces `Vec p` -/

abbrev Vec (p : Nat) := Fin p → Bool

def vecZero {p : Nat} : Vec p := fun _ => false

def vecAdd {p : Nat} (u v : Vec p) : Vec p := fun i => xor (u i) (v i)

def vecUnit {p : Nat} (k : Fin p) : Vec p := fun i => decide (i = k)

def vecCons {p : Nat} (b : Bool) (v : Vec p) : Vec (p + 1) := Fin.cases b v

def vecTail {p : Nat} (v : Vec (p + 1)) : Vec p := fun i => v i.succ

def vecEq {p : Nat} (u v : Vec p) : Bool :=
  (List.finRange p).all (fun i => u i == v i)

theorem vecEq_iff {p : Nat} (u v : Vec p) : vecEq u v = true ↔ u = v := by
  unfold vecEq
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    have hi := h i (List.mem_finRange i)
    exact beq_iff_eq.mp hi
  · intro h i _
    subst h
    exact beq_self_eq_true _

instance instDecidableEqVec {p : Nat} : DecidableEq (Vec p) :=
  fun u v => decidable_of_iff (vecEq u v = true) (vecEq_iff u v)

@[simp] theorem vecZero_apply {p : Nat} (i : Fin p) : vecZero i = false := rfl

@[simp] theorem vecAdd_apply {p : Nat} (u v : Vec p) (i : Fin p) :
    vecAdd u v i = xor (u i) (v i) := rfl

@[simp] theorem vecUnit_apply {p : Nat} (k i : Fin p) :
    vecUnit k i = decide (i = k) := rfl

@[simp] theorem vecCons_zero {p : Nat} (b : Bool) (v : Vec p) :
    vecCons b v 0 = b := rfl

@[simp] theorem vecCons_succ {p : Nat} (b : Bool) (v : Vec p) (i : Fin p) :
    vecCons b v i.succ = v i := rfl

@[simp] theorem vecTail_vecCons {p : Nat} (b : Bool) (v : Vec p) :
    vecTail (vecCons b v) = v := rfl

theorem vecCons_eta {p : Nat} (v : Vec (p + 1)) :
    vecCons (v 0) (vecTail v) = v := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl

theorem vecCons_inj {p : Nat} {b₁ b₂ : Bool} {v₁ v₂ : Vec p}
    (h : vecCons b₁ v₁ = vecCons b₂ v₂) : b₁ = b₂ ∧ v₁ = v₂ := by
  constructor
  · have := congrFun h 0
    simpa using this
  · funext i
    have := congrFun h i.succ
    simpa using this

theorem vecAdd_comm {p : Nat} (u v : Vec p) : vecAdd u v = vecAdd v u := by
  funext i; simp [vecAdd, Bool.xor_comm]

theorem vecAdd_assoc {p : Nat} (u v w : Vec p) :
    vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w) := by
  funext i; simp [vecAdd]

@[simp] theorem vecAdd_self {p : Nat} (u : Vec p) : vecAdd u u = vecZero := by
  funext i; simp [vecAdd]

@[simp] theorem vecAdd_zero {p : Nat} (u : Vec p) : vecAdd u vecZero = u := by
  funext i; simp [vecAdd]

@[simp] theorem zero_vecAdd {p : Nat} (u : Vec p) : vecAdd vecZero u = u := by
  funext i; simp [vecAdd]

theorem vecAdd_cancel_left {p : Nat} (u v : Vec p) : vecAdd u (vecAdd u v) = v := by
  rw [← vecAdd_assoc, vecAdd_self, zero_vecAdd]

theorem vecAdd_cancel_right {p : Nat} (u v : Vec p) : vecAdd (vecAdd u v) v = u := by
  rw [vecAdd_assoc, vecAdd_self, vecAdd_zero]

theorem vecAdd_eq_zero_iff {p : Nat} (u v : Vec p) : vecAdd u v = vecZero ↔ u = v := by
  constructor
  · intro h
    have h1 := congrArg (fun x => vecAdd x v) h
    simpa [vecAdd_cancel_right] using h1
  · intro h; subst h; exact vecAdd_self u

theorem vecZero_eq_of_zero {u : Vec 0} : u = vecZero := by
  funext i; exact Fin.elim0 i

theorem exists_coord_true_of_ne_zero {p : Nat} {v : Vec p} (hv : v ≠ vecZero) :
    ∃ k : Fin p, v k = true := by
  apply Classical.byContradiction
  intro h
  apply hv
  funext i
  cases hvi : v i with
  | false => rfl
  | true => exact False.elim (h ⟨i, hvi⟩)

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    exact ⟨fun ⟨b, hb, hEq⟩ => hl.1 ((hf b a hEq) ▸ hb), ih hl.2⟩

theorem mem_erase_iff_of_nodup {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup)
    {x y : α} : y ∈ l.erase x ↔ y ≠ x ∧ y ∈ l := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    by_cases hax : a == x
    · have hEq : a = x := beq_iff_eq.mp hax
      subst hEq
      simp only [List.erase_cons_head, List.mem_cons]
      constructor
      · intro hy; exact ⟨fun h => hl.1 (h ▸ hy), Or.inr hy⟩
      · rintro ⟨hne, rfl | hy⟩
        · exact False.elim (hne rfl)
        · exact hy
    · have hne : a ≠ x := fun h => hax (beq_iff_eq.mpr h)
      rw [List.erase_cons_tail (by simp [hax])]
      simp only [List.mem_cons, ih hl.2]
      constructor
      · rintro (rfl | ⟨hyx, hyas⟩)
        · exact ⟨hne, Or.inl rfl⟩
        · exact ⟨hyx, Or.inr hyas⟩
      · rintro ⟨hyx, rfl | hyas⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hyx, hyas⟩

/-! ### Complete enumeration `allVecs` -/

def allVecs : (p : Nat) → List (Vec p)
  | 0 => [vecZero]
  | p + 1 => (allVecs p).map (vecCons false) ++ (allVecs p).map (vecCons true)

theorem allVecs_length (p : Nat) : (allVecs p).length = 2 ^ p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp [allVecs, ih, Nat.pow_succ, Nat.mul_two]

theorem mem_allVecs {p : Nat} (v : Vec p) : v ∈ allVecs p := by
  induction p with
  | zero =>
    rw [vecZero_eq_of_zero (u := v)]
    simp [allVecs]
  | succ p ih =>
    rw [← vecCons_eta v]
    simp only [allVecs, List.mem_append, List.mem_map]
    cases hv0 : v 0 with
    | false =>
      left
      exact ⟨vecTail v, ih (vecTail v), rfl⟩
    | true =>
      right
      exact ⟨vecTail v, ih (vecTail v), rfl⟩

theorem allVecs_nodup (p : Nat) : (allVecs p).Nodup := by
  induction p with
  | zero => simp [allVecs]
  | succ p ih =>
    simp only [allVecs, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_of_inj (fun _ _ h => (vecCons_inj h).2) ih
    · exact nodup_map_of_inj (fun _ _ h => (vecCons_inj h).2) ih
    · intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨u, _, rfl⟩
      rcases hy with ⟨v, _, rfl⟩
      have hb := (vecCons_inj hxy).1
      cases hb

instance instDecidableForallVec {p : Nat} (P : Vec p → Prop) [DecidablePred P] :
    Decidable (∀ v : Vec p, P v) :=
  decidable_of_iff (∀ v ∈ allVecs p, P v)
    ⟨fun h v => h v (mem_allVecs v), fun h v _ => h v⟩

instance instDecidableExistsVec {p : Nat} (P : Vec p → Prop) [DecidablePred P] :
    Decidable (∃ v : Vec p, P v) :=
  decidable_of_iff (∃ v ∈ allVecs p, P v)
    ⟨fun ⟨v, _, hv⟩ => ⟨v, hv⟩, fun ⟨v, hv⟩ => ⟨v, mem_allVecs v, hv⟩⟩

/-! ### Reusable `List.Nodup` cardinality and XOR-sum helpers -/

theorem nodup_length_eq_of_same_mem {α : Type} [DecidableEq α]
    {l₁ l₂ : List α} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.length = l₂.length := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      have := (hmem y).mpr (by simp)
      simp at this
  | cons x xs ih =>
    rw [List.nodup_cons] at h₁
    have hx2 : x ∈ l₂ := (hmem x).mp (by simp)
    have h₂' : (l₂.erase x).Nodup := h₂.erase x
    have hmem' : ∀ y, y ∈ xs ↔ y ∈ l₂.erase x := by
      intro y
      rw [mem_erase_iff_of_nodup h₂]
      constructor
      · intro hy
        refine ⟨?_, (hmem y).mp (by simp [hy])⟩
        intro heq; subst heq; exact h₁.1 hy
      · intro ⟨hne, hy2⟩
        have hy1 := (hmem y).mpr hy2
        simp only [List.mem_cons] at hy1
        rcases hy1 with rfl | hy1
        · exact False.elim (hne rfl)
        · exact hy1
    have hlen := ih h₁.2 h₂' hmem'
    have herase : (l₂.erase x).length + 1 = l₂.length := by
      have := List.length_erase_of_mem hx2
      have hpos : 0 < l₂.length := List.length_pos_of_mem hx2
      omega
    simp [hlen, herase]

theorem nodup_filter_length_eq {α : Type} [DecidableEq α]
    {l₁ l₂ : List α} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) (P : α → Bool) :
    (l₁.filter P).length = (l₂.filter P).length := by
  apply nodup_length_eq_of_same_mem (h₁.filter P) (h₂.filter P)
  intro x
  simp [List.mem_filter, hmem x]

theorem sum_map_erase {α : Type} [DecidableEq α]
    {l : List α} {x : α} (hx : x ∈ l) (w : α → Nat) :
    (l.map w).sum = w x + ((l.erase x).map w).sum := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    by_cases hxy : y == x
    · have hEq : y = x := beq_iff_eq.mp hxy
      subst hEq
      simp [List.erase_cons_head]
    · have hne : y ≠ x := fun h => hxy (beq_iff_eq.mpr h)
      have hxs : x ∈ ys := by
        rcases hx with rfl | h
        · exact False.elim (hne rfl)
        · exact h
      rw [List.erase_cons_tail (by simp [hxy])]
      simp only [List.map_cons, List.sum_cons, ih hxs]
      omega

theorem sum_le_of_inj_on_nodup {α β : Type} [DecidableEq β]
    {l₁ : List α} {l₂ : List β} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (g : α → β) (w₁ : α → Nat) (w₂ : β → Nat)
    (himg : ∀ x ∈ l₁, g x ∈ l₂)
    (hinj : ∀ x ∈ l₁, ∀ y ∈ l₁, g x = g y → x = y)
    (hle : ∀ x ∈ l₁, w₁ x ≤ w₂ (g x)) :
    (l₁.map w₁).sum ≤ (l₂.map w₂).sum := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h₁
    have hgx : g x ∈ l₂ := himg x (by simp)
    have hle_x : w₁ x ≤ w₂ (g x) := hle x (by simp)
    have hih : (xs.map w₁).sum ≤ ((l₂.erase (g x)).map w₂).sum := by
      apply ih h₁.2 (h₂.erase (g x))
      · intro y hy
        rw [mem_erase_iff_of_nodup h₂]
        refine ⟨?_, himg y (by simp [hy])⟩
        intro heq
        have hxy := hinj y (by simp [hy]) x (by simp) heq
        subst hxy
        exact h₁.1 hy
      · intro a ha b hb hab
        exact hinj a (by simp [ha]) b (by simp [hb]) hab
      · intro y hy
        exact hle y (by simp [hy])
    rw [sum_map_erase hgx w₂]
    simp only [List.map_cons, List.sum_cons]
    omega

def xorList (l : List Bool) : Bool := l.foldr xor false

@[simp] theorem xorList_nil : xorList [] = false := rfl

@[simp] theorem xorList_cons (b : Bool) (bs : List Bool) :
    xorList (b :: bs) = xor b (xorList bs) := rfl

theorem xorList_append (l₁ l₂ : List Bool) :
    xorList (l₁ ++ l₂) = xor (xorList l₁) (xorList l₂) := by
  induction l₁ with
  | nil => simp
  | cons b bs ih =>
    simp [ih]

theorem xorList_map_xor {α : Type} (l : List α) (f g : α → Bool) :
    xorList (l.map (fun x => xor (f x) (g x))) =
      xor (xorList (l.map f)) (xorList (l.map g)) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, xorList_cons, ih]
    cases f a <;> cases g a <;> cases xorList (as.map f) <;> cases xorList (as.map g) <;> rfl

theorem xorList_map_false {α : Type} (l : List α) :
    xorList (l.map (fun _ => false)) = false := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem xorList_map_erase {α : Type} [DecidableEq α]
    {l : List α} {x : α} (hx : x ∈ l) (f : α → Bool) :
    xorList (l.map f) = xor (f x) (xorList ((l.erase x).map f)) := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    by_cases hxy : y == x
    · have hEq : y = x := beq_iff_eq.mp hxy
      subst hEq
      simp [List.erase_cons_head]
    · have hne : y ≠ x := fun h => hxy (beq_iff_eq.mpr h)
      have hxs : x ∈ ys := by
        rcases hx with rfl | h
        · exact False.elim (hne rfl)
        · exact h
      rw [List.erase_cons_tail (by simp [hxy])]
      simp only [List.map_cons, xorList_cons, ih hxs]
      cases f y <;> cases f x <;> cases xorList ((ys.erase x).map f) <;> rfl

theorem xorList_map_eq_of_nodup {α : Type} [DecidableEq α]
    {l₁ l₂ : List α} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) (f : α → Bool) :
    xorList (l₁.map f) = xorList (l₂.map f) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      have := (hmem y).mpr (by simp)
      simp at this
  | cons x xs ih =>
    rw [List.nodup_cons] at h₁
    have hx2 : x ∈ l₂ := (hmem x).mp (by simp)
    have hmem' : ∀ y, y ∈ xs ↔ y ∈ l₂.erase x := by
      intro y
      rw [mem_erase_iff_of_nodup h₂]
      constructor
      · intro hy
        refine ⟨?_, (hmem y).mp (by simp [hy])⟩
        intro heq; subst heq; exact h₁.1 hy
      · intro ⟨hne, hy2⟩
        have hy1 := (hmem y).mpr hy2
        simp only [List.mem_cons] at hy1
        rcases hy1 with rfl | hy1
        · exact False.elim (hne rfl)
        · exact hy1
    rw [xorList_map_erase hx2 f]
    simp only [List.map_cons, xorList_cons]
    rw [ih h₁.2 (h₂.erase x) hmem']

/-! ### Inner product `vecDot` -/

def vecDot {p : Nat} (u v : Vec p) : Bool :=
  xorList ((List.finRange p).map (fun i => u i && v i))

theorem vecDot_comm {p : Nat} (u v : Vec p) : vecDot u v = vecDot v u := by
  unfold vecDot
  congr 1
  apply List.map_congr_left
  intro i _
  exact Bool.and_comm (u i) (v i)

@[simp] theorem vecDot_zero_left {p : Nat} (v : Vec p) : vecDot vecZero v = false := by
  unfold vecDot
  simp [xorList_map_false]

@[simp] theorem vecDot_zero_right {p : Nat} (u : Vec p) : vecDot u vecZero = false := by
  rw [vecDot_comm, vecDot_zero_left]

theorem vecDot_add_left {p : Nat} (u v w : Vec p) :
    vecDot (vecAdd u v) w = xor (vecDot u w) (vecDot v w) := by
  unfold vecDot
  have hmap :
      (List.finRange p).map (fun i => vecAdd u v i && w i) =
        (List.finRange p).map (fun i => xor (u i && w i) (v i && w i)) := by
    apply List.map_congr_left
    intro i _
    simp only [vecAdd_apply]
    cases u i <;> cases v i <;> cases w i <;> rfl
  rw [hmap, xorList_map_xor]

theorem vecDot_add_right {p : Nat} (u v w : Vec p) :
    vecDot u (vecAdd v w) = xor (vecDot u v) (vecDot u w) := by
  rw [vecDot_comm, vecDot_add_left, vecDot_comm v u, vecDot_comm w u]

theorem vecDot_unit_left {p : Nat} (k : Fin p) (v : Vec p) :
    vecDot (vecUnit k) v = v k := by
  unfold vecDot
  rw [xorList_map_erase (List.mem_finRange k)]
  have hrest :
      xorList (((List.finRange p).erase k).map (fun i => vecUnit k i && v i)) = false := by
    have hmap :
        ((List.finRange p).erase k).map (fun i => vecUnit k i && v i) =
          ((List.finRange p).erase k).map (fun _ => false) := by
      apply List.map_congr_left
      intro i hi
      have hne : i ≠ k := (mem_erase_iff_of_nodup (List.nodup_finRange p)).mp hi |>.1
      simp [vecUnit, hne]
    rw [hmap, xorList_map_false]
  rw [hrest]
  simp [vecUnit]

theorem vecDot_unit_right {p : Nat} (u : Vec p) (k : Fin p) :
    vecDot u (vecUnit k) = u k := by
  rw [vecDot_comm, vecDot_unit_left]

/-! ## Section 2: Explicit Coordinate Elimination (`elimCoord`, `liftCoord`, `dualLift`) -/

def skipIdx {p : Nat} (k : Fin (p + 1)) (i : Fin p) : Fin (p + 1) :=
  if h : i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

def unskipIdx {p : Nat} (k : Fin (p + 1)) (j : Fin (p + 1)) (hj : j ≠ k) : Fin p :=
  if h : j.val < k.val then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩

theorem skipIdx_ne {p : Nat} (k : Fin (p + 1)) (i : Fin p) : skipIdx k i ≠ k := by
  unfold skipIdx
  by_cases hlt : i.val < k.val
  · simp only [hlt, dite_true]
    intro h
    have hv : i.val = k.val := congrArg Fin.val h
    omega
  · simp only [hlt, dite_false]
    intro h
    have hv : i.val + 1 = k.val := congrArg Fin.val h
    omega

theorem skipIdx_inj {p : Nat} (k : Fin (p + 1)) {i₁ i₂ : Fin p}
    (h : skipIdx k i₁ = skipIdx k i₂) : i₁ = i₂ := by
  unfold skipIdx at h
  by_cases h1 : i₁.val < k.val <;> by_cases h2 : i₂.val < k.val <;>
    simp only [h1, h2, dite_true, dite_false] at h
  · have hv : i₁.val = i₂.val := congrArg (Fin.val : Fin (p + 1) → Nat) h; exact Fin.ext hv
  · have hv : i₁.val = i₂.val + 1 := congrArg Fin.val h; omega
  · have hv : i₁.val + 1 = i₂.val := congrArg Fin.val h; omega
  · have hv : i₁.val + 1 = i₂.val + 1 := congrArg Fin.val h; exact Fin.ext (by omega)

theorem skipIdx_unskipIdx {p : Nat} (k j : Fin (p + 1)) (hj : j ≠ k) :
    skipIdx k (unskipIdx k j hj) = j := by
  have hjv : j.val ≠ k.val := fun h => hj (Fin.ext h)
  by_cases h : j.val < k.val
  · simp only [unskipIdx, h, dite_true, skipIdx]
  · simp only [unskipIdx, h, dite_false, skipIdx]
    have hge : ¬ (j.val - 1 < k.val) := by omega
    simp only [hge, dite_false]
    apply Fin.ext
    show j.val - 1 + 1 = j.val
    omega

theorem unskipIdx_skipIdx {p : Nat} (k : Fin (p + 1)) (i : Fin p) :
    unskipIdx k (skipIdx k i) (skipIdx_ne k i) = i := by
  by_cases h : i.val < k.val
  · simp only [skipIdx, h, dite_true, unskipIdx]
  · simp only [skipIdx, h, dite_false, unskipIdx]
    have hge : ¬ (i.val + 1 < k.val) := by omega
    simp only [hge, dite_false]
    apply Fin.ext
    show i.val + 1 - 1 = i.val
    omega

def dropCoord {p : Nat} (k : Fin (p + 1)) (u : Vec (p + 1)) : Vec p :=
  fun i => u (skipIdx k i)

def insertCoord {p : Nat} (k : Fin (p + 1)) (b : Bool) (w : Vec p) : Vec (p + 1) :=
  fun j => if h : j = k then b else w (unskipIdx k j h)

@[simp] theorem insertCoord_self {p : Nat} (k : Fin (p + 1)) (b : Bool) (w : Vec p) :
    insertCoord k b w k = b := by
  simp [insertCoord]

@[simp] theorem dropCoord_insertCoord {p : Nat} (k : Fin (p + 1)) (b : Bool) (w : Vec p) :
    dropCoord k (insertCoord k b w) = w := by
  funext i
  simp [dropCoord, insertCoord, skipIdx_ne k i, unskipIdx_skipIdx]

@[simp] theorem insertCoord_dropCoord {p : Nat} (k : Fin (p + 1)) (u : Vec (p + 1)) :
    insertCoord k (u k) (dropCoord k u) = u := by
  funext j
  by_cases h : j = k
  · subst h; simp [insertCoord]
  · simp [insertCoord, h, dropCoord, skipIdx_unskipIdx]

@[simp] theorem dropCoord_zero {p : Nat} (k : Fin (p + 1)) :
    dropCoord k (vecZero : Vec (p + 1)) = vecZero := rfl

theorem dropCoord_add {p : Nat} (k : Fin (p + 1)) (u v : Vec (p + 1)) :
    dropCoord k (vecAdd u v) = vecAdd (dropCoord k u) (dropCoord k v) := rfl

theorem vecDot_split {p : Nat} (k : Fin (p + 1)) (u v : Vec (p + 1)) :
    vecDot u v = xor (u k && v k) (vecDot (dropCoord k u) (dropCoord k v)) := by
  unfold vecDot
  have h1 : (List.finRange (p + 1)).Nodup := List.nodup_finRange (p + 1)
  have h2 : (k :: (List.finRange p).map (skipIdx k)).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj (fun _ _ h => skipIdx_inj k h) (List.nodup_finRange p)⟩
    intro hk
    rw [List.mem_map] at hk
    rcases hk with ⟨i, _, hi⟩
    exact skipIdx_ne k i hi
  have hmem : ∀ j : Fin (p + 1), j ∈ List.finRange (p + 1) ↔
      j ∈ k :: (List.finRange p).map (skipIdx k) := by
    intro j
    simp only [List.mem_finRange, List.mem_cons, List.mem_map, true_iff]
    by_cases hj : j = k
    · left; exact hj
    · right
      exact ⟨unskipIdx k j hj, trivial, skipIdx_unskipIdx k j hj⟩
  rw [xorList_map_eq_of_nodup h1 h2 hmem]
  simp [List.map_map, Function.comp_def, dropCoord]

/-- Explicit coordinate-elimination linear quotient `Vec (p + 1) -> Vec p` modulo `{0, v₁}`. -/
def elimCoord {p : Nat} (k : Fin (p + 1)) (v₁ : Vec (p + 1)) : Vec (p + 1) → Vec p :=
  fun u => dropCoord k (if u k then vecAdd u v₁ else u)

def liftCoord {p : Nat} (k : Fin (p + 1)) (w : Vec p) : Vec (p + 1) :=
  insertCoord k false w

def dualLift {p : Nat} (k : Fin (p + 1)) (v₁ : Vec (p + 1)) (r' : Vec p) : Vec (p + 1) :=
  insertCoord k (vecDot (dropCoord k v₁) r') r'

@[simp] theorem elimCoord_zero {p : Nat} (k : Fin (p + 1)) (v₁ : Vec (p + 1)) :
    elimCoord k v₁ vecZero = vecZero := by
  simp [elimCoord]

theorem elimCoord_add {p : Nat} (k : Fin (p + 1)) (v₁ : Vec (p + 1))
    (u w : Vec (p + 1)) :
    elimCoord k v₁ (vecAdd u w) = vecAdd (elimCoord k v₁ u) (elimCoord k v₁ w) := by
  funext i
  cases hu : u k <;> cases hw : w k <;>
    simp only [elimCoord, dropCoord, vecAdd_apply, hu, hw, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] <;>
    (try simp only [vecAdd_apply]) <;>
    cases u (skipIdx k i) <;> cases w (skipIdx k i) <;> cases v₁ (skipIdx k i) <;> rfl

theorem elimCoord_self {p : Nat} (k : Fin (p + 1)) (v₁ : Vec (p + 1)) (hv : v₁ k = true) :
    elimCoord k v₁ v₁ = vecZero := by
  simp [elimCoord, hv]

theorem elimCoord_eq_zero_iff {p : Nat} (k : Fin (p + 1)) (v₁ : Vec (p + 1))
    (hv : v₁ k = true) (u : Vec (p + 1)) :
    elimCoord k v₁ u = vecZero ↔ u = vecZero ∨ u = v₁ := by
  constructor
  · intro h
    cases huk : u k with
    | false =>
      left
      funext j
      by_cases hj : j = k
      · subst hj; simpa using huk
      · have := congrFun h (unskipIdx k j hj)
        simpa [elimCoord, huk, dropCoord, skipIdx_unskipIdx] using this
    | true =>
      right
      funext j
      by_cases hj : j = k
      · subst hj; rw [huk, hv]
      · have := congrFun h (unskipIdx k j hj)
        simp only [elimCoord, huk, ite_true, dropCoord, vecAdd_apply, vecZero_apply,
          skipIdx_unskipIdx] at this
        cases huj : u j <;> cases hvj : v₁ j <;> simp_all
  · intro h
    rcases h with h0 | h1
    · rw [h0]; exact elimCoord_zero k v₁
    · rw [h1]; exact elimCoord_self k v₁ hv

@[simp] theorem elimCoord_liftCoord {p : Nat} (k : Fin (p + 1)) (v₁ : Vec (p + 1)) (w : Vec p) :
    elimCoord k v₁ (liftCoord k w) = w := by
  simp [elimCoord, liftCoord]

theorem elimCoord_eq_iff {p : Nat} (k : Fin (p + 1)) (v₁ : Vec (p + 1))
    (hv : v₁ k = true) (u : Vec (p + 1)) (w : Vec p) :
    elimCoord k v₁ u = w ↔ u = liftCoord k w ∨ u = vecAdd (liftCoord k w) v₁ := by
  have h1 : elimCoord k v₁ (vecAdd u (liftCoord k w)) = vecZero ↔
      elimCoord k v₁ u = w := by
    rw [elimCoord_add, elimCoord_liftCoord, vecAdd_eq_zero_iff]
  rw [← h1, elimCoord_eq_zero_iff k v₁ hv]
  constructor
  · intro h
    rcases h with h0 | h1'
    · left; exact (vecAdd_eq_zero_iff u (liftCoord k w)).mp h0
    · right
      have := congrArg (fun x => vecAdd (liftCoord k w) x) h1'
      simpa [vecAdd_comm u (liftCoord k w), vecAdd_cancel_left] using this
  · intro h
    rcases h with rfl | rfl
    · left; exact vecAdd_self _
    · right; rw [vecAdd_comm (liftCoord k w) v₁, vecAdd_cancel_right]

theorem vecDot_dualLift_self {p : Nat} (k : Fin (p + 1)) (v₁ : Vec (p + 1))
    (hv : v₁ k = true) (r' : Vec p) :
    vecDot v₁ (dualLift k v₁ r') = false := by
  rw [vecDot_split k]
  simp [dualLift, hv]

theorem vecDot_dualLift {p : Nat} (k : Fin (p + 1)) (v₁ : Vec (p + 1))
    (hv : v₁ k = true) (u : Vec (p + 1)) (r' : Vec p) :
    vecDot u (dualLift k v₁ r') = vecDot (elimCoord k v₁ u) r' := by
  cases huk : u k with
  | false =>
    rw [vecDot_split k]
    simp [elimCoord, huk, dualLift]
  | true =>
    have hv0 := vecDot_dualLift_self k v₁ hv r'
    have hadd : vecDot (vecAdd u v₁) (dualLift k v₁ r') = vecDot u (dualLift k v₁ r') := by
      rw [vecDot_add_left, hv0, Bool.xor_false]
    rw [← hadd, vecDot_split k]
    simp [elimCoord, huk, hv, dualLift]

@[simp] theorem dropCoord_dualLift {p : Nat} (k : Fin (p + 1)) (v₁ : Vec (p + 1)) (r' : Vec p) :
    dropCoord k (dualLift k v₁ r') = r' := by
  simp [dualLift]

theorem dualLift_dropCoord_of_dot_false {p : Nat} (k : Fin (p + 1)) (v₁ : Vec (p + 1))
    (hv : v₁ k = true) (r : Vec (p + 1)) (hr : vecDot v₁ r = false) :
    dualLift k v₁ (dropCoord k r) = r := by
  rw [vecDot_split k, hv, Bool.true_and] at hr
  have hrk : r k = vecDot (dropCoord k v₁) (dropCoord k r) := by
    cases h1 : r k <;> cases h2 : vecDot (dropCoord k v₁) (dropCoord k r) <;> simp_all
  unfold dualLift
  rw [← hrk, insertCoord_dropCoord]

/-! ## Section 3: Linear Spans, Finite Duality `(S^perp)^perp = S`, and `dimSpan` -/

inductive InSpan {p : Nat} : List (Vec p) → Vec p → Prop where
  | nil : InSpan [] vecZero
  | cons_skip {g : Vec p} {gs : List (Vec p)} {x : Vec p} :
      InSpan gs x → InSpan (g :: gs) x
  | cons_add {g : Vec p} {gs : List (Vec p)} {x : Vec p} :
      InSpan gs x → InSpan (g :: gs) (vecAdd g x)

def inSpanB {p : Nat} : List (Vec p) → Vec p → Bool
  | [], x => decide (x = vecZero)
  | g :: gs, x => inSpanB gs x || inSpanB gs (vecAdd g x)

theorem inSpanB_iff {p : Nat} (gs : List (Vec p)) (x : Vec p) :
    inSpanB gs x = true ↔ InSpan gs x := by
  induction gs generalizing x with
  | nil =>
    simp only [inSpanB, decide_eq_true_eq]
    constructor
    · intro h; subst h; exact InSpan.nil
    · intro h; cases h; rfl
  | cons g gs ih =>
    simp only [inSpanB, Bool.or_eq_true, ih]
    constructor
    · intro h
      rcases h with hx | hxg
      · exact InSpan.cons_skip hx
      · have := InSpan.cons_add (g := g) hxg
        simpa [vecAdd_cancel_left] using this
    · intro h
      cases h with
      | cons_skip hx => left; exact hx
      | cons_add hx => right; simpa [vecAdd_cancel_left] using hx

instance instDecidableInSpan {p : Nat} (gs : List (Vec p)) (x : Vec p) :
    Decidable (InSpan gs x) :=
  decidable_of_iff (inSpanB gs x = true) (inSpanB_iff gs x)

theorem inSpan_zero {p : Nat} (gs : List (Vec p)) : InSpan gs vecZero := by
  induction gs with
  | nil => exact InSpan.nil
  | cons _ _ ih => exact InSpan.cons_skip ih

theorem inSpan_add {p : Nat} {gs : List (Vec p)} {x y : Vec p}
    (hx : InSpan gs x) (hy : InSpan gs y) : InSpan gs (vecAdd x y) := by
  induction gs generalizing x y with
  | nil =>
    cases hx; cases hy
    simpa using InSpan.nil
  | cons g gs ih =>
    cases hx with
    | cons_skip hx' =>
      cases hy with
      | cons_skip hy' => exact InSpan.cons_skip (ih hx' hy')
      | cons_add hy' =>
        rename_i y'
        have h := InSpan.cons_add (g := g) (ih hx' hy')
        have heq : vecAdd g (vecAdd x y') = vecAdd x (vecAdd g y') := by
          rw [← vecAdd_assoc, vecAdd_comm g x, vecAdd_assoc]
        rwa [heq] at h
    | cons_add hx' =>
      cases hy with
      | cons_skip hy' =>
        have h := InSpan.cons_add (g := g) (ih hx' hy')
        rwa [← vecAdd_assoc] at h
      | cons_add hy' =>
        rename_i x' y'
        have h := InSpan.cons_skip (g := g) (ih hx' hy')
        have heq : vecAdd (vecAdd g x') (vecAdd g y') = vecAdd x' y' := by
          rw [vecAdd_assoc, ← vecAdd_assoc x' g y', vecAdd_comm x' g,
            vecAdd_assoc g x' y', vecAdd_cancel_left]
        rwa [← heq] at h

theorem inSpan_mem {p : Nat} {gs : List (Vec p)} {g : Vec p} (hg : g ∈ gs) :
    InSpan gs g := by
  induction gs with
  | nil => simp at hg
  | cons a as ih =>
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hmem
    · simpa using InSpan.cons_add (g := g) (inSpan_zero as)
    · exact InSpan.cons_skip (ih hmem)

theorem inSpan_mono {p : Nat} {gs₁ gs₂ : List (Vec p)}
    (hsub : ∀ g ∈ gs₁, InSpan gs₂ g) {x : Vec p} (hx : InSpan gs₁ x) :
    InSpan gs₂ x := by
  induction hx with
  | nil => exact inSpan_zero gs₂
  | @cons_skip g gs x hx ih =>
    exact ih (fun a ha => hsub a (by simp [ha]))
  | @cons_add g gs x hx ih =>
    exact inSpan_add (hsub g (by simp)) (ih (fun a ha => hsub a (by simp [ha])))

theorem inSpan_of_subset {p : Nat} {gs₁ gs₂ : List (Vec p)}
    (hsub : ∀ g ∈ gs₁, g ∈ gs₂) {x : Vec p} (hx : InSpan gs₁ x) :
    InSpan gs₂ x :=
  inSpan_mono (fun g hg => inSpan_mem (hsub g hg)) hx

theorem inSpan_append {p : Nat} (gs₁ gs₂ : List (Vec p)) (x : Vec p) :
    InSpan (gs₁ ++ gs₂) x ↔ ∃ y z, InSpan gs₁ y ∧ InSpan gs₂ z ∧ x = vecAdd y z := by
  induction gs₁ generalizing x with
  | nil =>
    simp only [List.nil_append]
    constructor
    · intro hx; exact ⟨vecZero, x, InSpan.nil, hx, by simp⟩
    · rintro ⟨y, z, hy, hz, rfl⟩
      cases hy
      simpa using hz
  | cons g gs₁ ih =>
    simp only [List.cons_append]
    constructor
    · intro hx
      cases hx with
      | cons_skip hx' =>
        rcases (ih _).mp hx' with ⟨y, z, hy, hz, rfl⟩
        exact ⟨y, z, InSpan.cons_skip hy, hz, rfl⟩
      | cons_add hx' =>
        rcases (ih _).mp hx' with ⟨y, z, hy, hz, rfl⟩
        exact ⟨vecAdd g y, z, InSpan.cons_add hy, hz, by rw [vecAdd_assoc]⟩
    · rintro ⟨y, z, hy, hz, rfl⟩
      cases hy with
      | cons_skip hy' =>
        exact InSpan.cons_skip ((ih _).mpr ⟨y, z, hy', hz, rfl⟩)
      | cons_add hy' =>
        rw [vecAdd_assoc]
        exact InSpan.cons_add ((ih _).mpr ⟨_, z, hy', hz, rfl⟩)

theorem inSpan_map_linear {p q : Nat} (φ : Vec p → Vec q)
    (h0 : φ vecZero = vecZero) (hadd : ∀ u v, φ (vecAdd u v) = vecAdd (φ u) (φ v))
    (gs : List (Vec p)) (y : Vec q) :
    InSpan (gs.map φ) y ↔ ∃ x, InSpan gs x ∧ φ x = y := by
  induction gs generalizing y with
  | nil =>
    simp only [List.map_nil]
    constructor
    · intro hy; cases hy; exact ⟨vecZero, InSpan.nil, h0⟩
    · rintro ⟨x, hx, rfl⟩; cases hx; rw [h0]; exact InSpan.nil
  | cons g gs ih =>
    simp only [List.map_cons]
    constructor
    · intro hy
      cases hy with
      | cons_skip hy' =>
        rcases (ih _).mp hy' with ⟨x, hx, rfl⟩
        exact ⟨x, InSpan.cons_skip hx, rfl⟩
      | cons_add hy' =>
        rcases (ih _).mp hy' with ⟨x, hx, rfl⟩
        exact ⟨vecAdd g x, InSpan.cons_add hx, hadd g x⟩
    · rintro ⟨x, hx, rfl⟩
      cases hx with
      | cons_skip hx' =>
        exact InSpan.cons_skip ((ih _).mpr ⟨x, hx', rfl⟩)
      | cons_add hx' =>
        rw [hadd]
        exact InSpan.cons_add ((ih _).mpr ⟨_, hx', rfl⟩)

theorem inSpan_elimCoord_iff {p : Nat} (k : Fin (p + 1)) (v₁ : Vec (p + 1))
    (hv : v₁ k = true) {gs : List (Vec (p + 1))} (hv1_mem : InSpan gs v₁) (x : Vec (p + 1)) :
    InSpan gs x ↔ InSpan (gs.map (elimCoord k v₁)) (elimCoord k v₁ x) := by
  rw [inSpan_map_linear (elimCoord k v₁) (elimCoord_zero k v₁) (elimCoord_add k v₁)]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hxy⟩
    have hzero : elimCoord k v₁ (vecAdd x y) = vecZero := by
      rw [elimCoord_add, hxy, vecAdd_self]
    rcases (elimCoord_eq_zero_iff k v₁ hv (vecAdd x y)).mp hzero with h0 | h1
    · have : x = y := (vecAdd_eq_zero_iff x y).mp h0
      subst this; exact hy
    · have hx : x = vecAdd v₁ y := by
        have := congrArg (fun z => vecAdd z y) h1
        simpa [vecAdd_cancel_right] using this
      rw [hx]
      exact inSpan_add hv1_mem hy

theorem vecDot_eq_false_of_inSpan {p : Nat} {gs : List (Vec p)} {r : Vec p}
    (hr : ∀ g ∈ gs, vecDot g r = false) {x : Vec p} (hx : InSpan gs x) :
    vecDot x r = false := by
  induction hx with
  | nil => exact vecDot_zero_left r
  | cons_skip _ ih => exact ih (fun g hg => hr g (by simp [hg]))
  | @cons_add g gs x _ ih =>
    rw [vecDot_add_left, hr g (by simp), ih (fun a ha => hr a (by simp [ha]))]
    rfl

theorem inSpan_all_zero {p : Nat} {gs : List (Vec p)}
    (h0 : ∀ g ∈ gs, g = vecZero) {x : Vec p} :
    InSpan gs x ↔ x = vecZero := by
  constructor
  · intro hx
    induction hx with
    | nil => rfl
    | cons_skip _ ih => exact ih (fun g hg => h0 g (by simp [hg]))
    | @cons_add g gs x _ ih =>
      rw [h0 g (by simp), ih (fun a ha => h0 a (by simp [ha])), vecAdd_zero]
  · intro hx; subst hx; exact inSpan_zero gs

/-- Finite-dimensional `F_2` duality bridge: `(S^perp)^perp = S`. -/
theorem duality_perp_perp {p : Nat} (gs : List (Vec p)) (a : Vec p) :
    (∀ r : Vec p, (∀ g ∈ gs, vecDot g r = false) → vecDot a r = false) ↔ InSpan gs a := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hna
    suffices hex : ∃ r : Vec p, (∀ g ∈ gs, vecDot g r = false) ∧ vecDot a r = true by
      rcases hex with ⟨r, hr, har⟩
      have := h r hr
      rw [har] at this
      cases this
    clear h
    induction p with
    | zero =>
      exact False.elim (hna (by rw [vecZero_eq_of_zero (u := a)]; exact inSpan_zero gs))
    | succ p ih =>
      by_cases hall : ∀ g ∈ gs, g = vecZero
      · have ha0 : a ≠ vecZero := fun h0 => hna (by subst h0; exact inSpan_zero gs)
        rcases exists_coord_true_of_ne_zero ha0 with ⟨k, hk⟩
        refine ⟨vecUnit k, ?_, by rw [vecDot_unit_right, hk]⟩
        intro g hg
        rw [hall g hg, vecDot_zero_left]
      · have hexv : ∃ v₁ ∈ gs, v₁ ≠ vecZero := by
          apply Classical.byContradiction
          intro hno
          apply hall
          intro g hg
          apply Classical.byContradiction
          intro hne
          exact hno ⟨g, hg, hne⟩
        rcases hexv with ⟨v₁, hv1_mem, hv1_ne⟩
        rcases exists_coord_true_of_ne_zero hv1_ne with ⟨k, hk⟩
        have hna' : ¬ InSpan (gs.map (elimCoord k v₁)) (elimCoord k v₁ a) := by
          intro hin
          exact hna ((inSpan_elimCoord_iff k v₁ hk (inSpan_mem hv1_mem) a).mpr hin)
        rcases ih (gs.map (elimCoord k v₁)) (elimCoord k v₁ a) hna' with ⟨r', hr', har'⟩
        refine ⟨dualLift k v₁ r', ?_, ?_⟩
        · intro g hg
          rw [vecDot_dualLift k v₁ hk]
          exact hr' _ (List.mem_map_of_mem hg)
        · rw [vecDot_dualLift k v₁ hk]
          exact har'
  · intro ha r hr
    exact vecDot_eq_false_of_inSpan hr ha

/-! ### Computable dimension `dimSpan` and exact cardinality theorems -/

def findNonZero {p : Nat} : List (Vec p) → Option (Vec p)
  | [] => none
  | g :: gs => if g = vecZero then findNonZero gs else some g

theorem findNonZero_some {p : Nat} {gs : List (Vec p)} {v : Vec p}
    (h : findNonZero gs = some v) : v ∈ gs ∧ v ≠ vecZero := by
  induction gs with
  | nil => simp [findNonZero] at h
  | cons g gs ih =>
    unfold findNonZero at h
    split at h
    · rcases ih h with ⟨hm, hne⟩
      exact ⟨by simp [hm], hne⟩
    · rename_i hne
      injection h with hEq
      subst hEq
      exact ⟨by simp, hne⟩

theorem findNonZero_none {p : Nat} {gs : List (Vec p)}
    (h : findNonZero gs = none) : ∀ g ∈ gs, g = vecZero := by
  induction gs with
  | nil => intro g hg; simp at hg
  | cons g gs ih =>
    unfold findNonZero at h
    split at h
    · rename_i hg0
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxs
      · exact hg0
      · exact ih h x hxs
    · cases h

def findTrueCoord {p : Nat} (v : Vec p) : Option (Fin p) :=
  (List.finRange p).find? (fun k => v k)

theorem findTrueCoord_some {p : Nat} {v : Vec p} {k : Fin p}
    (h : findTrueCoord v = some k) : v k = true := by
  unfold findTrueCoord at h
  exact List.find?_some h

theorem findTrueCoord_ne_none {p : Nat} {v : Vec p} (hv : v ≠ vecZero) :
    ∃ k : Fin p, findTrueCoord v = some k := by
  cases h : findTrueCoord v with
  | some k => exact ⟨k, rfl⟩
  | none =>
    rcases exists_coord_true_of_ne_zero hv with ⟨k, hk⟩
    unfold findTrueCoord at h
    have := List.find?_eq_none.mp h k (List.mem_finRange k)
    simp [hk] at this

def dimSpan : {p : Nat} → List (Vec p) → Nat
  | 0, _ => 0
  | _ + 1, gs =>
    match findNonZero gs with
    | none => 0
    | some v₁ =>
      match findTrueCoord v₁ with
      | none => 0
      | some k => 1 + dimSpan (gs.map (elimCoord k v₁))

def spanCard {p : Nat} (gs : List (Vec p)) : Nat :=
  ((allVecs p).filter (inSpanB gs)).length

def perpCard {p : Nat} (gs : List (Vec p)) : Nat :=
  ((allVecs p).filter (fun r => gs.all (fun g => !vecDot g r))).length

theorem filter_elimCoord_length {p : Nat} (k : Fin (p + 1)) (v₁ : Vec (p + 1))
    (hv : v₁ k = true) (Q : Vec p → Bool) :
    ((allVecs (p + 1)).filter (fun u => Q (elimCoord k v₁ u))).length =
      2 * ((allVecs p).filter Q).length := by
  let f0 : Vec p → Vec (p + 1) := liftCoord k
  let f1 : Vec p → Vec (p + 1) := fun w => vecAdd (liftCoord k w) v₁
  let l₂ : List (Vec (p + 1)) := (allVecs p).map f0 ++ (allVecs p).map f1
  have hf0_inj : ∀ w₁ w₂, f0 w₁ = f0 w₂ → w₁ = w₂ := by
    intro w₁ w₂ h
    have := congrArg (elimCoord k v₁) h
    simpa [f0] using this
  have hf1_inj : ∀ w₁ w₂, f1 w₁ = f1 w₂ → w₁ = w₂ := by
    intro w₁ w₂ h
    have := congrArg (elimCoord k v₁) h
    simpa [f1, elimCoord_add, elimCoord_self k v₁ hv] using this
  have hl2_nodup : l₂.Nodup := by
    simp only [l₂, List.nodup_append]
    refine ⟨nodup_map_of_inj hf0_inj (allVecs_nodup p), nodup_map_of_inj hf1_inj (allVecs_nodup p), ?_⟩
    intro x hx y hy hxy
    rw [List.mem_map] at hx hy
    rcases hx with ⟨w₁, _, rfl⟩
    rcases hy with ⟨w₂, _, rfl⟩
    have hk := congrFun hxy k
    simp [f0, f1, liftCoord, hv] at hk
  have hmem : ∀ u : Vec (p + 1), u ∈ allVecs (p + 1) ↔ u ∈ l₂ := by
    intro u
    simp only [mem_allVecs, true_iff, l₂, List.mem_append, List.mem_map]
    rcases (elimCoord_eq_iff k v₁ hv u (elimCoord k v₁ u)).mp rfl with h0 | h1
    · left; exact ⟨elimCoord k v₁ u, trivial, h0.symm⟩
    · right; exact ⟨elimCoord k v₁ u, trivial, h1.symm⟩
  rw [nodup_filter_length_eq (allVecs_nodup (p + 1)) hl2_nodup hmem]
  simp only [l₂, List.filter_append, List.length_append, List.filter_map, List.length_map]
  have hcomp0 : (fun u => Q (elimCoord k v₁ u)) ∘ f0 = Q := by
    funext w; simp [f0]
  have hcomp1 : (fun u => Q (elimCoord k v₁ u)) ∘ f1 = Q := by
    funext w; simp [f1, elimCoord_add, elimCoord_self k v₁ hv]
  rw [hcomp0, hcomp1, Nat.two_mul]

theorem spanCard_eq_pow_dim {p : Nat} (gs : List (Vec p)) :
    spanCard gs = 2 ^ dimSpan gs := by
  induction p with
  | zero =>
    have h0 : inSpanB gs vecZero = true := (inSpanB_iff gs vecZero).mpr (inSpan_zero gs)
    simp [spanCard, allVecs, dimSpan, h0]
  | succ p ih =>
    unfold dimSpan
    cases hf : findNonZero gs with
    | none =>
      have hall := findNonZero_none hf
      have hfilt : (allVecs (p + 1)).filter (inSpanB gs) =
          (allVecs (p + 1)).filter (fun x => decide (x = vecZero)) := by
        apply List.filter_congr
        intro x _
        rw [Bool.eq_iff_iff, inSpanB_iff, decide_eq_true_eq]
        exact inSpan_all_zero hall
      have hlen : ((allVecs (p + 1)).filter (fun x => decide (x = vecZero))).length = 1 := by
        have hnodup := (allVecs_nodup (p + 1)).filter (fun x => decide (x = vecZero))
        have h1 : ([vecZero] : List (Vec (p + 1))).Nodup := by simp
        have hmem : ∀ x : Vec (p + 1),
            x ∈ (allVecs (p + 1)).filter (fun x => decide (x = vecZero)) ↔ x ∈ [vecZero] := by
          intro x; simp [mem_allVecs]
        simpa using nodup_length_eq_of_same_mem hnodup h1 hmem
      simp [spanCard, hfilt, hlen]
    | some v₁ =>
      rcases findNonZero_some hf with ⟨hv1_mem, hv1_ne⟩
      rcases findTrueCoord_ne_none hv1_ne with ⟨k, hk_eq⟩
      have hk : v₁ k = true := findTrueCoord_some hk_eq
      simp only [hk_eq]
      have hcongr : (allVecs (p + 1)).filter (inSpanB gs) =
          (allVecs (p + 1)).filter (fun u => inSpanB (gs.map (elimCoord k v₁)) (elimCoord k v₁ u)) := by
        apply List.filter_congr
        intro u _
        rw [Bool.eq_iff_iff, inSpanB_iff, inSpanB_iff]
        exact inSpan_elimCoord_iff k v₁ hk (inSpan_mem hv1_mem) u
      unfold spanCard
      rw [hcongr, filter_elimCoord_length k v₁ hk]
      have hih := ih (gs.map (elimCoord k v₁))
      unfold spanCard at hih
      rw [hih, Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]

theorem pow2_inj {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b =>
      have : 2 ^ (b + 1) ≥ 2 := by
        rw [Nat.pow_succ]
        have : 2 ^ b ≥ 1 := Nat.one_le_pow b 2 (by omega)
        omega
      omega
  | succ a ih =>
    cases b with
    | zero =>
      have : 2 ^ (a + 1) ≥ 2 := by
        rw [Nat.pow_succ]
        have : 2 ^ a ≥ 1 := Nat.one_le_pow a 2 (by omega)
        omega
      omega
    | succ b =>
      rw [Nat.pow_succ, Nat.pow_succ] at h
      exact congrArg Nat.succ (ih (by omega))

theorem pow2_le_iff {a b : Nat} : 2 ^ a ≤ 2 ^ b ↔ a ≤ b := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hlt
    have hba : b + 1 ≤ a := by omega
    have hpow : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hba
    rw [Nat.pow_succ] at hpow
    have hpos : 2 ^ b ≥ 1 := Nat.one_le_pow b 2 (by omega)
    omega
  · exact Nat.pow_le_pow_right (by omega)

theorem pow2_lt_iff {a b : Nat} : 2 ^ a < 2 ^ b ↔ a < b := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hge
    have hba : b ≤ a := by omega
    have hpow : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hba
    omega
  · intro h
    have h1 : a + 1 ≤ b := by omega
    have hpow : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h1
    rw [Nat.pow_succ] at hpow
    have hpos : 2 ^ a ≥ 1 := Nat.one_le_pow a 2 (by omega)
    omega

theorem dimSpan_le {p : Nat} (gs : List (Vec p)) : dimSpan gs ≤ p := by
  rw [← pow2_le_iff, ← spanCard_eq_pow_dim, ← allVecs_length p]
  exact List.length_filter_le _ _

theorem filter_length_le_of_imp {α : Type} (l : List α) (P Q : α → Bool)
    (h : ∀ x ∈ l, P x = true → Q x = true) :
    (l.filter P).length ≤ (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have hih := ih (fun x hx => h x (by simp [hx]))
    simp only [List.filter_cons]
    cases hPa : P a with
    | false =>
      cases Q a <;> simp <;> omega
    | true =>
      have hQa := h a (by simp) hPa
      simp [hQa]
      omega

theorem filter_length_lt_of_strict_imp {α : Type} (l : List α) (P Q : α → Bool)
    (h : ∀ x ∈ l, P x = true → Q x = true)
    (hw : ∃ w ∈ l, Q w = true ∧ P w = false) :
    (l.filter P).length < (l.filter Q).length := by
  induction l with
  | nil => rcases hw with ⟨_, hw, _⟩; simp at hw
  | cons a as ih =>
    rcases hw with ⟨w, hw_mem, hQw, hPw⟩
    simp only [List.mem_cons] at hw_mem
    have hle := filter_length_le_of_imp as P Q (fun x hx => h x (by simp [hx]))
    simp only [List.filter_cons]
    rcases hw_mem with rfl | hw_as
    · simp [hQw, hPw]; omega
    · have hih := ih (fun x hx => h x (by simp [hx])) ⟨w, hw_as, hQw, hPw⟩
      cases hPa : P a with
      | false => cases Q a <;> simp <;> omega
      | true =>
        have hQa := h a (by simp) hPa
        simp [hQa]; omega

theorem dimSpan_le_of_subspan {p : Nat} {gs₁ gs₂ : List (Vec p)}
    (h : ∀ x, InSpan gs₁ x → InSpan gs₂ x) :
    dimSpan gs₁ ≤ dimSpan gs₂ := by
  rw [← pow2_le_iff, ← spanCard_eq_pow_dim, ← spanCard_eq_pow_dim]
  apply filter_length_le_of_imp
  intro x _ hx
  exact (inSpanB_iff gs₂ x).mpr (h x ((inSpanB_iff gs₁ x).mp hx))

theorem dimSpan_eq_of_same_span {p : Nat} {gs₁ gs₂ : List (Vec p)}
    (h : ∀ x, InSpan gs₁ x ↔ InSpan gs₂ x) :
    dimSpan gs₁ = dimSpan gs₂ :=
  Nat.le_antisymm
    (dimSpan_le_of_subspan (fun x hx => (h x).mp hx))
    (dimSpan_le_of_subspan (fun x hx => (h x).mpr hx))

theorem dimSpan_lt_of_strict_subspan {p : Nat} {gs₁ gs₂ : List (Vec p)}
    (h : ∀ x, InSpan gs₁ x → InSpan gs₂ x)
    (hw : ∃ y, InSpan gs₂ y ∧ ¬ InSpan gs₁ y) :
    dimSpan gs₁ < dimSpan gs₂ := by
  rw [← pow2_lt_iff, ← spanCard_eq_pow_dim, ← spanCard_eq_pow_dim]
  apply filter_length_lt_of_strict_imp
  · intro x _ hx
    exact (inSpanB_iff gs₂ x).mpr (h x ((inSpanB_iff gs₁ x).mp hx))
  · rcases hw with ⟨y, hy2, hy1⟩
    refine ⟨y, mem_allVecs y, (inSpanB_iff gs₂ y).mpr hy2, ?_⟩
    cases hb : inSpanB gs₁ y with
    | false => rfl
    | true => exact False.elim (hy1 ((inSpanB_iff gs₁ y).mp hb))

theorem perpCard_eq_pow {p : Nat} (gs : List (Vec p)) :
    perpCard gs = 2 ^ (p - dimSpan gs) := by
  induction p with
  | zero =>
    simp [perpCard, allVecs, dimSpan]
  | succ p ih =>
    unfold dimSpan
    cases hf : findNonZero gs with
    | none =>
      have hall := findNonZero_none hf
      have hfilt : (allVecs (p + 1)).filter (fun r => gs.all (fun g => !vecDot g r)) =
          allVecs (p + 1) := by
        apply List.filter_eq_self.mpr
        intro r _
        rw [List.all_eq_true]
        intro g hg
        rw [hall g hg, vecDot_zero_left]
        rfl
      simp [perpCard, hfilt, allVecs_length]
    | some v₁ =>
      rcases findNonZero_some hf with ⟨hv1_mem, hv1_ne⟩
      rcases findTrueCoord_ne_none hv1_ne with ⟨k, hk_eq⟩
      have hk : v₁ k = true := findTrueCoord_some hk_eq
      simp only [hk_eq]
      let l₁ := (allVecs (p + 1)).filter (fun r => gs.all (fun g => !vecDot g r))
      let l' := (allVecs p).filter (fun r' => (gs.map (elimCoord k v₁)).all (fun g' => !vecDot g' r'))
      let l₂ := l'.map (dualLift k v₁)
      have hl1_nodup : l₁.Nodup := (allVecs_nodup (p + 1)).filter _
      have hl2_nodup : l₂.Nodup := by
        apply nodup_map_of_inj _ ((allVecs_nodup p).filter _)
        intro a b hab
        have := congrArg (dropCoord k) hab
        simpa using this
      have hmem : ∀ r : Vec (p + 1), r ∈ l₁ ↔ r ∈ l₂ := by
        intro r
        simp only [l₁, l₂, l', List.mem_filter, List.mem_map, mem_allVecs, true_and,
          List.all_eq_true, Bool.not_eq_true']
        constructor
        · intro hr
          have hv1_dot : vecDot v₁ r = false := hr v₁ hv1_mem
          refine ⟨dropCoord k r, ?_, dualLift_dropCoord_of_dot_false k v₁ hk r hv1_dot⟩
          intro g' hg'
          rcases hg' with ⟨g, hg, rfl⟩
          rw [← vecDot_dualLift k v₁ hk, dualLift_dropCoord_of_dot_false k v₁ hk r hv1_dot]
          exact hr g hg
        · rintro ⟨r', hr', rfl⟩ g hg
          rw [vecDot_dualLift k v₁ hk]
          exact hr' _ ⟨g, hg, rfl⟩
      have hlen : l₁.length = l'.length := by
        have := nodup_length_eq_of_same_mem hl1_nodup hl2_nodup hmem
        simpa [l₂] using this
      have hih := ih (gs.map (elimCoord k v₁))
      unfold perpCard at hih ⊢
      change l₁.length = _
      rw [hlen]
      change l'.length = _
      rw [hih]
      congr 1
      omega

/-! ## Section 4: Lemma 1 (`avoidance_count_le`) & Ambient Extension -/

def chosenVecs {p : Nat} : (pairs : List (Vec p × Vec p)) → Vec pairs.length → List (Vec p)
  | [], _ => []
  | (v, w) :: ps, x =>
      vecAdd v (if x 0 then vecAdd v w else vecZero) :: chosenVecs ps (vecTail x)

@[simp] theorem chosenVecs_head_false {p : Nat} (v w : Vec p) (ps : List (Vec p × Vec p))
    (x' : Vec ps.length) :
    chosenVecs ((v, w) :: ps) (vecCons false x') = v :: chosenVecs ps x' := by
  simp [chosenVecs]

@[simp] theorem chosenVecs_head_true {p : Nat} (v w : Vec p) (ps : List (Vec p × Vec p))
    (x' : Vec ps.length) :
    chosenVecs ((v, w) :: ps) (vecCons true x') = w :: chosenVecs ps x' := by
  simp [chosenVecs, vecAdd_cancel_left]

def avoidsFB {p : Nat} (F : Vec p → Bool) (gs : List (Vec p)) : Bool :=
  (allVecs p).all (fun f => !F f || !inSpanB gs f)

theorem avoidsFB_iff {p : Nat} (F : Vec p → Bool) (gs : List (Vec p)) :
    avoidsFB F gs = true ↔ ∀ f : Vec p, F f = true → ¬ InSpan gs f := by
  unfold avoidsFB
  rw [List.all_eq_true]
  constructor
  · intro h f hf hin
    have := h f (mem_allVecs f)
    have hb := (inSpanB_iff gs f).mpr hin
    simp [hf, hb] at this
  · intro h f _
    cases hf : F f with
    | false => rfl
    | true =>
      cases hb : inSpanB gs f with
      | false => rfl
      | true => exact False.elim (h f hf ((inSpanB_iff gs f).mp hb))

def avoidCount {p : Nat} (F : Vec p → Bool) (pairs : List (Vec p × Vec p)) : Nat :=
  ((allVecs pairs.length).filter (fun x => avoidsFB F (chosenVecs pairs x))).length

theorem avoidCount_zero_of_zero_mem {p : Nat} (F : Vec p → Bool) (pairs : List (Vec p × Vec p))
    (h0 : F vecZero = true) :
    avoidCount F pairs = 0 := by
  unfold avoidCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x _ h
  have hav := (avoidsFB_iff F (chosenVecs pairs x)).mp h
  exact hav vecZero h0 (inSpan_zero _)

/-- Image of predicate `F` under `elimCoord k v₁`. -/
def pushF {p : Nat} (k : Fin (p + 1)) (v₁ : Vec (p + 1)) (F : Vec (p + 1) → Bool) : Vec p → Bool :=
  fun y => F (liftCoord k y) || F (vecAdd (liftCoord k y) v₁)

theorem pushF_iff {p : Nat} (k : Fin (p + 1)) (v₁ : Vec (p + 1)) (hv : v₁ k = true)
    (F : Vec (p + 1) → Bool) (y : Vec p) :
    pushF k v₁ F y = true ↔ ∃ f : Vec (p + 1), elimCoord k v₁ f = y ∧ F f = true := by
  unfold pushF
  rw [Bool.or_eq_true]
  constructor
  · intro h
    rcases h with h0 | h1
    · exact ⟨liftCoord k y, elimCoord_liftCoord k v₁ y, h0⟩
    · exact ⟨vecAdd (liftCoord k y) v₁, by rw [elimCoord_add, elimCoord_liftCoord, elimCoord_self k v₁ hv, vecAdd_zero], h1⟩
  · rintro ⟨f, hfy, hFf⟩
    rcases (elimCoord_eq_iff k v₁ hv f y).mp hfy with rfl | rfl
    · left; exact hFf
    · right; exact hFf

theorem avoids_elimCoord_iff {p : Nat} (k : Fin (p + 1)) (v₁ : Vec (p + 1)) (hv : v₁ k = true)
    (F : Vec (p + 1) → Bool) (gs : List (Vec (p + 1))) (hv1 : InSpan gs v₁) :
    avoidsFB F gs = avoidsFB (pushF k v₁ F) (gs.map (elimCoord k v₁)) := by
  rw [Bool.eq_iff_iff, avoidsFB_iff, avoidsFB_iff]
  constructor
  · intro h y hy hin
    rcases (pushF_iff k v₁ hv F y).mp hy with ⟨f, rfl, hFf⟩
    exact h f hFf ((inSpan_elimCoord_iff k v₁ hv hv1 f).mpr hin)
  · intro h f hFf hin
    have hy : pushF k v₁ F (elimCoord k v₁ f) = true :=
      (pushF_iff k v₁ hv F _).mpr ⟨f, rfl, hFf⟩
    exact h _ hy ((inSpan_elimCoord_iff k v₁ hv hv1 f).mp hin)

theorem chosenVecs_map_linear {p q : Nat} (φ : Vec p → Vec q)
    (_h0 : φ vecZero = vecZero) (hadd : ∀ u v, φ (vecAdd u v) = vecAdd (φ u) (φ v))
    (pairs : List (Vec p × Vec p)) (x : Vec pairs.length) :
    (chosenVecs pairs x).map φ =
      chosenVecs (pairs.map (fun vw => (φ vw.1, φ vw.2)))
        (fun i => x ⟨i.val, by simpa using i.isLt⟩) := by
  induction pairs with
  | nil => rfl
  | cons vw ps ih =>
    rcases vw with ⟨v, w⟩
    simp only [List.map_cons, chosenVecs]
    congr 1
    · cases hx0 : x 0 <;> simp [hx0, hadd]
    · exact ih (vecTail x)

/-- Lemma 1: Exact span-avoidance counting bound in `F_2^p`. -/
theorem avoidance_count_le {p : Nat} (F : Vec p → Bool) (hF : ∃ f : Vec p, F f = true)
    (pairs : List (Vec p × Vec p))
    (hpairs : ∀ vw ∈ pairs, F (vecAdd vw.1 vw.2) = true) :
    (F vecZero = true → avoidCount F pairs = 0) ∧
    (F vecZero = false → avoidCount F pairs ≤ 2 ^ (p - 1)) := by
  refine ⟨avoidCount_zero_of_zero_mem F pairs, ?_⟩
  intro hF0
  induction p with
  | zero =>
    rcases hF with ⟨f, hf⟩
    rw [vecZero_eq_of_zero (u := f)] at hf
    rw [hf] at hF0
    cases hF0
  | succ p ih_p =>
    induction pairs with
    | nil =>
      have h1 : avoidCount F [] ≤ 1 := by
        unfold avoidCount
        have := List.length_filter_le (fun x => avoidsFB F (chosenVecs [] x)) (allVecs 0)
        simpa [allVecs] using this
      have hpow : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by omega)
      simpa using Nat.le_trans h1 hpow
    | cons vw ps ih_m =>
      rcases vw with ⟨v₁, w₁⟩
      have hvw_F : F (vecAdd v₁ w₁) = true := hpairs (v₁, w₁) (by simp)
      have hps_F : ∀ ab ∈ ps, F (vecAdd ab.1 ab.2) = true :=
        fun ab hab => hpairs ab (by simp [hab])
      have hsplit :
          avoidCount F ((v₁, w₁) :: ps) =
            ((allVecs ps.length).filter (fun x' => avoidsFB F (v₁ :: chosenVecs ps x'))).length +
            ((allVecs ps.length).filter (fun x' => avoidsFB F (w₁ :: chosenVecs ps x'))).length := by
        unfold avoidCount
        simp only [List.length_cons, allVecs, List.filter_append, List.length_append,
          List.filter_map, List.length_map]
        congr 1
        · congr 1; apply List.filter_congr; intro x' _; simp
        · congr 1; apply List.filter_congr; intro x' _; simp
      rw [hsplit]
      -- Case 1: v₁ = 0
      by_cases hv1 : v₁ = vecZero
      · subst hv1
        have hw1_F : F w₁ = true := by simpa using hvw_F
        have hright :
            ((allVecs ps.length).filter (fun x' => avoidsFB F (w₁ :: chosenVecs ps x'))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x' _ h
          have hav := (avoidsFB_iff F _).mp h
          exact hav w₁ hw1_F (inSpan_mem (by simp))
        have hleft :
            ((allVecs ps.length).filter (fun x' => avoidsFB F (vecZero :: chosenVecs ps x'))).length =
              avoidCount F ps := by
          unfold avoidCount
          congr 1; apply List.filter_congr; intro x' _
          rw [Bool.eq_iff_iff, avoidsFB_iff, avoidsFB_iff]
          constructor
          · intro h f hf hin
            exact h f hf (InSpan.cons_skip hin)
          · intro h f hf hin
            generalize hf_eq : f = f0 at hin
            cases hin with
            | cons_skip hin' => rw [← hf_eq] at hin'; exact h f hf hin'
            | cons_add hin' => rw [zero_vecAdd] at hf_eq; rw [← hf_eq] at hin'; exact h f hf hin'
        rw [hleft, hright, Nat.add_zero]
        exact ih_m hps_F
      -- Case 2: w₁ = 0
      · by_cases hw1 : w₁ = vecZero
        · subst hw1
          have hv1_F : F v₁ = true := by simpa using hvw_F
          have hleft :
              ((allVecs ps.length).filter (fun x' => avoidsFB F (v₁ :: chosenVecs ps x'))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro x' _ h
            have hav := (avoidsFB_iff F _).mp h
            exact hav v₁ hv1_F (inSpan_mem (by simp))
          have hright :
              ((allVecs ps.length).filter (fun x' => avoidsFB F (vecZero :: chosenVecs ps x'))).length =
                avoidCount F ps := by
            unfold avoidCount
            congr 1; apply List.filter_congr; intro x' _
            rw [Bool.eq_iff_iff, avoidsFB_iff, avoidsFB_iff]
            constructor
            · intro h f hf hin
              exact h f hf (InSpan.cons_skip hin)
            · intro h f hf hin
              generalize hf_eq : f = f0 at hin
              cases hin with
              | cons_skip hin' => rw [← hf_eq] at hin'; exact h f hf hin'
              | cons_add hin' => rw [zero_vecAdd] at hf_eq; rw [← hf_eq] at hin'; exact h f hf hin'
          rw [hleft, hright, Nat.zero_add]
          exact ih_m hps_F
        -- Case 3: v₁ ≠ 0 and w₁ ≠ 0 -> quotient by v₁ and w₁!
        · rcases exists_coord_true_of_ne_zero hv1 with ⟨k0, hk0⟩
          rcases exists_coord_true_of_ne_zero hw1 with ⟨k1, hk1⟩
          -- Helper to bound branch for any nonzero z with z k = true
          have hbranch : ∀ (z : Vec (p + 1)) (k : Fin (p + 1)) (hk : z k = true),
              ((allVecs ps.length).filter (fun x' => avoidsFB F (z :: chosenVecs ps x'))).length ≤
                if p = 0 then 0 else 2 ^ (p - 1) := by
            intro z k hk
            let φ := elimCoord k z
            let F' := pushF k z F
            let ps' := ps.map (fun ab => (φ ab.1, φ ab.2))
            have hlen_ps : ps'.length = ps.length := List.length_map _
            have hF'_nonempty : ∃ y : Vec p, F' y = true := by
              rcases hF with ⟨f, hf⟩
              exact ⟨φ f, (pushF_iff k z hk F _).mpr ⟨f, rfl, hf⟩⟩
            have hps'_F : ∀ ab ∈ ps', F' (vecAdd ab.1 ab.2) = true := by
              intro ab hab
              rw [List.mem_map] at hab
              rcases hab with ⟨⟨a, b⟩, hab_mem, rfl⟩
              rw [← elimCoord_add]
              exact (pushF_iff k z hk F _).mpr ⟨vecAdd a b, rfl, hps_F (a, b) hab_mem⟩
            have heq_cnt :
                ((allVecs ps.length).filter (fun x' => avoidsFB F (z :: chosenVecs ps x'))).length =
                  avoidCount F' ps' := by
              unfold avoidCount
              have hcast : ∀ (n m : Nat) (hnm : n = m) (P : Vec n → Bool) (Q : Vec m → Bool),
                  (∀ x : Vec n, P x = Q (fun i => x ⟨i.val, by omega⟩)) →
                  ((allVecs n).filter P).length = ((allVecs m).filter Q).length := by
                intro n m hnm P Q hPQ
                subst hnm
                congr 1; apply List.filter_congr; intro x _; exact hPQ x
              apply hcast ps.length ps'.length hlen_ps.symm
              intro x'
              rw [avoids_elimCoord_iff k z hk F (z :: chosenVecs ps x') (inSpan_mem (by simp))]
              simp only [List.map_cons, elimCoord_self k z hk]
              rw [chosenVecs_map_linear φ (elimCoord_zero k z) (elimCoord_add k z)]
              rw [Bool.eq_iff_iff, avoidsFB_iff, avoidsFB_iff]
              constructor
              · intro h y hy hin
                exact h y hy (InSpan.cons_skip hin)
              · intro h y hy hin
                generalize hy_eq : y = y0 at hin
                cases hin with
                | cons_skip hin' => rw [← hy_eq] at hin'; exact h y hy hin'
                | cons_add hin' => rw [zero_vecAdd] at hy_eq; rw [← hy_eq] at hin'; exact h y hy hin'
            rw [heq_cnt]
            by_cases hp0 : p = 0
            · subst hp0
              simp only [ite_true]
              rcases hF'_nonempty with ⟨y, hy⟩
              rw [vecZero_eq_of_zero (u := y)] at hy
              rw [avoidCount_zero_of_zero_mem F' ps' hy]
              exact Nat.le_refl 0
            · simp only [hp0, ite_false]
              cases hF'0 : F' vecZero with
              | true =>
                rw [avoidCount_zero_of_zero_mem F' ps' hF'0]
                exact Nat.zero_le _
              | false =>
                exact ih_p F' hF'_nonempty ps' hps'_F hF'0
          have hL := hbranch v₁ k0 hk0
          have hR := hbranch w₁ k1 hk1
          by_cases hp0 : p = 0
          · simp only [hp0, ite_true, Nat.add_sub_cancel] at hL hR ⊢
            omega
          · simp only [hp0, ite_false, Nat.add_sub_cancel] at hL hR ⊢
            have hp_eq : p = (p - 1) + 1 := by omega
            have hpow : 2 ^ (p - 1) + 2 ^ (p - 1) = 2 ^ p := by
              conv => rhs; rw [hp_eq]
              rw [Nat.pow_succ, Nat.mul_two]
            omega

/-! ### Ambient extension with extra generators `extra` (quotienting by `U(T^c)`) -/

def avoidCountWithExtra {r : Nat} (extra : List (Vec r)) (F : Vec r → Bool)
    (pairs : List (Vec r × Vec r)) : Nat :=
  ((allVecs pairs.length).filter (fun x => avoidsFB F (extra ++ chosenVecs pairs x))).length

theorem avoidCountWithExtra_zero_of_hit {r : Nat} (extra : List (Vec r))
    (F : Vec r → Bool) (pairs : List (Vec r × Vec r))
    (hhit : ∃ f : Vec r, F f = true ∧ InSpan extra f) :
    avoidCountWithExtra extra F pairs = 0 := by
  unfold avoidCountWithExtra
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x _ h
  rcases hhit with ⟨f, hFf, hf_in⟩
  have hav := (avoidsFB_iff F _).mp h
  exact hav f hFf (inSpan_of_subset (fun g hg => by simp [hg]) hf_in)

theorem avoidCountWithExtra_le {r : Nat} (extra : List (Vec r)) (F : Vec r → Bool)
    (hF : ∃ f : Vec r, F f = true)
    (pairs : List (Vec r × Vec r))
    (hpairs : ∀ vw ∈ pairs, F (vecAdd vw.1 vw.2) = true)
    (hnohit : ∀ f : Vec r, F f = true → ¬ InSpan extra f) :
    dimSpan extra < r ∧ avoidCountWithExtra extra F pairs ≤ 2 ^ (r - dimSpan extra - 1) := by
  induction r with
  | zero =>
    rcases hF with ⟨f, hf⟩
    rw [vecZero_eq_of_zero (u := f)] at hf
    exact False.elim (hnohit vecZero hf (inSpan_zero extra))
  | succ r ih =>
    unfold dimSpan
    cases hf : findNonZero extra with
    | none =>
      have hall := findNonZero_none hf
      have hF0 : F vecZero = false := by
        cases h0 : F vecZero with
        | false => rfl
        | true => exact False.elim (hnohit vecZero h0 (inSpan_zero extra))
      have heq : avoidCountWithExtra extra F pairs = avoidCount F pairs := by
        unfold avoidCountWithExtra avoidCount
        congr 1; apply List.filter_congr; intro x _
        rw [Bool.eq_iff_iff, avoidsFB_iff, avoidsFB_iff]
        have hsp : ∀ f, InSpan (extra ++ chosenVecs pairs x) f ↔ InSpan (chosenVecs pairs x) f := by
          intro f
          rw [inSpan_append]
          constructor
          · rintro ⟨y, z, hy, hz, rfl⟩
            rw [(inSpan_all_zero hall).mp hy, zero_vecAdd]; exact hz
          · intro hz
            exact ⟨vecZero, f, inSpan_zero extra, hz, by simp⟩
        simp [hsp]
      rw [heq]
      refine ⟨Nat.zero_lt_succ r, ?_⟩
      simpa using (avoidance_count_le F hF pairs hpairs).2 hF0
    | some v₁ =>
      rcases findNonZero_some hf with ⟨hv1_mem, hv1_ne⟩
      rcases findTrueCoord_ne_none hv1_ne with ⟨k, hk_eq⟩
      have hk : v₁ k = true := findTrueCoord_some hk_eq
      simp only [hk_eq]
      let φ := elimCoord k v₁
      let extra' := extra.map φ
      let F' := pushF k v₁ F
      let pairs' := pairs.map (fun ab => (φ ab.1, φ ab.2))
      have hlen_p : pairs'.length = pairs.length := List.length_map _
      have hF' : ∃ y : Vec r, F' y = true := by
        rcases hF with ⟨f, hf'⟩
        exact ⟨φ f, (pushF_iff k v₁ hk F _).mpr ⟨f, rfl, hf'⟩⟩
      have hpairs' : ∀ ab ∈ pairs', F' (vecAdd ab.1 ab.2) = true := by
        intro ab hab
        rw [List.mem_map] at hab
        rcases hab with ⟨⟨a, b⟩, hab_mem, rfl⟩
        rw [← elimCoord_add]
        exact (pushF_iff k v₁ hk F _).mpr ⟨vecAdd a b, rfl, hpairs (a, b) hab_mem⟩
      have hnohit' : ∀ y : Vec r, F' y = true → ¬ InSpan extra' y := by
        intro y hy hin
        rcases (pushF_iff k v₁ hk F y).mp hy with ⟨f, rfl, hFf⟩
        exact hnohit f hFf ((inSpan_elimCoord_iff k v₁ hk (inSpan_mem hv1_mem) f).mpr hin)
      have heq_cnt :
          avoidCountWithExtra extra F pairs = avoidCountWithExtra extra' F' pairs' := by
        unfold avoidCountWithExtra
        have hcast : ∀ (n m : Nat) (hnm : n = m) (P : Vec n → Bool) (Q : Vec m → Bool),
            (∀ x : Vec n, P x = Q (fun i => x ⟨i.val, by omega⟩)) →
            ((allVecs n).filter P).length = ((allVecs m).filter Q).length := by
          intro n m hnm P Q hPQ
          subst hnm
          congr 1; apply List.filter_congr; intro x _; exact hPQ x
        apply hcast pairs.length pairs'.length hlen_p.symm
        intro x
        have hv1_in : InSpan (extra ++ chosenVecs pairs x) v₁ :=
          inSpan_mem (by simp [hv1_mem])
        rw [avoids_elimCoord_iff k v₁ hk F (extra ++ chosenVecs pairs x) hv1_in]
        rw [List.map_append, chosenVecs_map_linear φ (elimCoord_zero k v₁) (elimCoord_add k v₁)]
      rcases ih extra' F' hF' pairs' hpairs' hnohit' with ⟨hdim_lt, hcnt_le⟩
      refine ⟨by change 1 + dimSpan extra' < r + 1; omega, ?_⟩
      rw [heq_cnt]
      have hsub : r + 1 - (1 + dimSpan extra') - 1 = r - dimSpan extra' - 1 := by omega
      rw [hsub]
      exact hcnt_le

/-! ## Section 5: Theorem 1 (`covered_uT_bound`) -- Direct Mask-Covering in `R_T` -/

def subsetElems {S : Nat} (T : Vec S) : List (Fin S) :=
  (List.finRange S).filter T

def subsetCard {S : Nat} (T : Vec S) : Nat :=
  (subsetElems T).length

theorem mem_subsetElems {S : Nat} (T : Vec S) (i : Fin S) :
    i ∈ subsetElems T ↔ T i = true := by
  simp [subsetElems, List.mem_filter, List.mem_finRange]

theorem subsetElems_nodup {S : Nat} (T : Vec S) : (subsetElems T).Nodup :=
  (List.nodup_finRange S).filter T

theorem subsetCard_le {S : Nat} (T : Vec S) : subsetCard T ≤ S := by
  unfold subsetCard subsetElems
  calc ((List.finRange S).filter T).length
      ≤ (List.finRange S).length := List.length_filter_le _ _
    _ = S := List.length_finRange

theorem subsetElems_zero {S : Nat} : subsetElems (vecZero : Vec S) = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro i hi
  have := (mem_subsetElems vecZero i).mp hi
  simp at this

theorem subsetCard_zero {S : Nat} : subsetCard (vecZero : Vec S) = 0 := by
  simp [subsetCard, subsetElems_zero]

theorem subsetCard_vecCons {S : Nat} (b : Bool) (T : Vec S) :
    subsetCard (vecCons b T) = (if b then 1 else 0) + subsetCard T := by
  unfold subsetCard subsetElems
  rw [List.finRange_succ]
  simp only [List.filter_cons, vecCons_zero, List.filter_map]
  have hcomp : vecCons b T ∘ Fin.succ = T := by funext i; rfl
  rw [hcomp]
  cases b <;> simp [Nat.add_comm]

/-- Coordinate index list `T × Fin a` for local assignments `u_T`. -/
def tCoords {S : Nat} (a : Nat) (T : Vec S) : List (Fin S × Fin a) :=
  (subsetElems T).flatMap (fun i => (List.finRange a).map (fun q => (i, q)))

theorem mem_tCoords {S : Nat} (a : Nat) (T : Vec S) (iq : Fin S × Fin a) :
    iq ∈ tCoords a T ↔ T iq.1 = true := by
  rcases iq with ⟨i, q⟩
  simp [tCoords, List.mem_flatMap, mem_subsetElems, List.mem_map, List.mem_finRange]

theorem tCoords_nodup {S : Nat} (a : Nat) (T : Vec S) : (tCoords a T).Nodup := by
  unfold tCoords
  have haux : ∀ (l : List (Fin S)), l.Nodup →
      (l.flatMap (fun i => (List.finRange a).map (fun q => (i, q)))).Nodup := by
    intro l hl
    induction l with
    | nil => simp
    | cons i is ih =>
      rw [List.nodup_cons] at hl
      simp only [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hl.2, ?_⟩
      · exact nodup_map_of_inj (fun _ _ h => by injection h) (List.nodup_finRange a)
      · intro x hx y hy hxy
        rw [List.mem_map] at hx
        rw [List.mem_flatMap] at hy
        rcases hx with ⟨q1, _, rfl⟩
        rcases hy with ⟨j, hj, hyj⟩
        rw [List.mem_map] at hyj
        rcases hyj with ⟨q2, _, rfl⟩
        injection hxy with hij _
        subst hij
        exact hl.1 hj
  exact haux (subsetElems T) (subsetElems_nodup T)

/-- Lookup a coordinate `(i, q)` in a local assignment `x : Vec (tCoords a T).length`. -/
def lookupCoord {α : Type} [DecidableEq α] : (l : List α) → Vec l.length → α → Bool
  | [], _, _ => false
  | a :: as, x, k => if k = a then x 0 else lookupCoord as (vecTail x) k

theorem lookupCoord_cons_self {α : Type} [DecidableEq α] (a : α) (as : List α)
    (x : Vec (a :: as).length) :
    lookupCoord (a :: as) x a = x 0 := by
  simp [lookupCoord]

theorem lookupCoord_cons_ne {α : Type} [DecidableEq α] {a k : α} (hne : k ≠ a)
    (as : List α) (x : Vec (a :: as).length) :
    lookupCoord (a :: as) x k = lookupCoord as (vecTail x) k := by
  simp [lookupCoord, hne]

def evalUT {S : Nat} (a : Nat) (T : Vec S) (x : Vec (tCoords a T).length)
    (i : Fin S) (q : Fin a) : Bool :=
  lookupCoord (tCoords a T) x (i, q)

/-- Mask condition in `R_T` (basis parameterized by `Vec p`, coordinate functionals `α, β`):
    `v ∈ R_T` is a valid `u`-mask on `T` iff for all `i ∈ T, q ∈ Fin a`,
    `⟨β_{i,q}, v⟩ = u_{i,q} ∧ ⟨α_i, v⟩`. -/
def isMaskOnRT {p S a : Nat} (α : Fin S → Vec p) (β : Fin S → Fin a → Vec p)
    (T : Vec S) (u : Fin S → Fin a → Bool) (v : Vec p) : Prop :=
  ∀ i : Fin S, T i = true → ∀ q : Fin a, vecDot (β i q) v = (u i q && vecDot (α i) v)

/-- Covering condition in `R_T`: every `j ∈ T` is covered by some `u`-mask `v ∈ R_T`. -/
def coversRT {p S a : Nat} (α : Fin S → Vec p) (β : Fin S → Fin a → Vec p)
    (T : Vec S) (u : Fin S → Fin a → Bool) : Prop :=
  ∀ j : Fin S, T j = true → ∃ v : Vec p, isMaskOnRT α β T u v ∧ vecDot (α j) v = true

instance instDecidableIsMaskOnRT {p S a : Nat} (α : Fin S → Vec p) (β : Fin S → Fin a → Vec p)
    (T : Vec S) (u : Fin S → Fin a → Bool) (v : Vec p) :
    Decidable (isMaskOnRT α β T u v) := by
  unfold isMaskOnRT
  infer_instance

instance instDecidableCoversRT {p S a : Nat} (α : Fin S → Vec p) (β : Fin S → Fin a → Vec p)
    (T : Vec S) (u : Fin S → Fin a → Bool) :
    Decidable (coversRT α β T u) := by
  unfold coversRT
  infer_instance

/-- Dual generator pairs `(β_{i,q}, β_{i,q} ⊕ α_i)` along `tCoords a T`. -/
def rtPairs {p S a : Nat} (α : Fin S → Vec p) (β : Fin S → Fin a → Vec p)
    (T : Vec S) : List (Vec p × Vec p) :=
  (tCoords a T).map (fun iq => (β iq.1 iq.2, vecAdd (β iq.1 iq.2) (α iq.1)))

theorem rtPairs_length {p S a : Nat} (α : Fin S → Vec p) (β : Fin S → Fin a → Vec p)
    (T : Vec S) : (rtPairs α β T).length = (tCoords a T).length :=
  List.length_map _

def castVec {m n : Nat} (h : m = n) (x : Vec m) : Vec n :=
  fun i => x ⟨i.val, by omega⟩

theorem mem_chosenVecs_rtPairs_iff {p S a : Nat}
    (α : Fin S → Vec p) (β : Fin S → Fin a → Vec p) (T : Vec S)
    (x : Vec (tCoords a T).length) (g : Vec p) :
    g ∈ chosenVecs (rtPairs α β T) (castVec (rtPairs_length α β T).symm x) ↔
      ∃ i : Fin S, ∃ q : Fin a, T i = true ∧
        g = vecAdd (β i q) (if evalUT a T x i q then α i else vecZero) := by
  let pairOf : Fin S × Fin a → Vec p × Vec p := fun iq => (β iq.1 iq.2, vecAdd (β iq.1 iq.2) (α iq.1))
  have haux : ∀ (l : List (Fin S × Fin a)) (hl : l.Nodup) (x : Vec l.length) (g : Vec p),
      g ∈ chosenVecs (l.map pairOf) (castVec (List.length_map pairOf).symm x) ↔
        ∃ iq ∈ l, g = vecAdd (β iq.1 iq.2) (if lookupCoord l x iq then α iq.1 else vecZero) := by
    intro l
    induction l with
    | nil =>
      intro _ _ g
      change g ∈ ([] : List (Vec p)) ↔ _
      simp
    | cons iq0 l ih =>
      intro hl x g
      rw [List.nodup_cons] at hl
      have hcast_eq :
          chosenVecs ((iq0 :: l).map pairOf) (castVec (List.length_map pairOf).symm x) =
            vecAdd (β iq0.1 iq0.2) (if x 0 then α iq0.1 else vecZero) ::
              chosenVecs (l.map pairOf) (castVec (List.length_map pairOf).symm (vecTail x)) := by
        change chosenVecs (pairOf iq0 :: l.map pairOf)
            (castVec (by simp : (iq0 :: l).length = (pairOf iq0 :: l.map pairOf).length) x) = _
        simp only [chosenVecs]
        congr 1
        have h0 : (castVec (by simp : (iq0 :: l).length = (pairOf iq0 :: l.map pairOf).length) x) 0 = x 0 := rfl
        rw [h0, vecAdd_cancel_left]
      rw [hcast_eq, List.mem_cons, ih hl.2 (vecTail x)]
      constructor
      · intro h
        rcases h with rfl | ⟨iq, hiq, rfl⟩
        · exact ⟨iq0, by simp, by rw [lookupCoord_cons_self]⟩
        · have hne : iq ≠ iq0 := fun hEq => hl.1 (hEq ▸ hiq)
          exact ⟨iq, by simp [hiq], by rw [lookupCoord_cons_ne hne]⟩
      · rintro ⟨iq, hiq, rfl⟩
        simp only [List.mem_cons] at hiq
        rcases hiq with rfl | hiq_l
        · left; rw [lookupCoord_cons_self]
        · right
          have hne : iq ≠ iq0 := fun hEq => hl.1 (hEq ▸ hiq_l)
          exact ⟨iq, hiq_l, by rw [lookupCoord_cons_ne hne]⟩
  change g ∈ chosenVecs ((tCoords a T).map pairOf) (castVec (List.length_map pairOf).symm x) ↔ _
  rw [haux (tCoords a T) (tCoords_nodup a T) x g]
  constructor
  · rintro ⟨⟨i, q⟩, hiq, rfl⟩
    exact ⟨i, q, (mem_tCoords a T (i, q)).mp hiq, rfl⟩
  · rintro ⟨i, q, hi, rfl⟩
    exact ⟨(i, q), (mem_tCoords a T (i, q)).mpr hi, rfl⟩

theorem isMaskOnRT_iff_orthog {p S a : Nat}
    (α : Fin S → Vec p) (β : Fin S → Fin a → Vec p) (T : Vec S)
    (x : Vec (tCoords a T).length) (v : Vec p) :
    isMaskOnRT α β T (evalUT a T x) v ↔
      ∀ g ∈ chosenVecs (rtPairs α β T) (castVec (rtPairs_length α β T).symm x),
        vecDot g v = false := by
  constructor
  · intro h g hg
    rcases (mem_chosenVecs_rtPairs_iff α β T x g).mp hg with ⟨i, q, hi, rfl⟩
    have hmask := h i hi q
    rw [vecDot_add_left, hmask]
    cases evalUT a T x i q <;> simp
  · intro h i hi q
    have hg : vecAdd (β i q) (if evalUT a T x i q then α i else vecZero) ∈
        chosenVecs (rtPairs α β T) (castVec (rtPairs_length α β T).symm x) :=
      (mem_chosenVecs_rtPairs_iff α β T x _).mpr ⟨i, q, hi, rfl⟩
    have hdot := h _ hg
    rw [vecDot_add_left] at hdot
    cases hu : evalUT a T x i q <;> simp [hu] at hdot ⊢
    · exact hdot
    · cases h1 : vecDot (β i q) v <;> cases h2 : vecDot (α i) v <;> simp_all

/-- Duality bridge for Theorem 1: actual mask-covering in `R_T` is equivalent to
    `∀ j ∈ T, α_j ∉ S(u_T)`. -/
theorem coversRT_iff_dual {p S a : Nat}
    (α : Fin S → Vec p) (β : Fin S → Fin a → Vec p) (T : Vec S)
    (x : Vec (tCoords a T).length) :
    coversRT α β T (evalUT a T x) ↔
      ∀ j : Fin S, T j = true →
        ¬ InSpan (chosenVecs (rtPairs α β T) (castVec (rtPairs_length α β T).symm x)) (α j) := by
  unfold coversRT
  constructor
  · intro h j hj hin
    rcases h j hj with ⟨v, hmask, hαj⟩
    have horth := (isMaskOnRT_iff_orthog α β T x v).mp hmask
    have hfalse := (duality_perp_perp _ _).mpr hin v horth
    rw [hαj] at hfalse
    cases hfalse
  · intro h j hj
    have hna := h j hj
    apply Classical.byContradiction
    intro hno
    apply hna
    rw [← duality_perp_perp]
    intro v hv
    cases hαj : vecDot (α j) v with
    | false => rfl
    | true =>
      exact False.elim (hno ⟨v, (isMaskOnRT_iff_orthog α β T x v).mpr hv, hαj⟩)

def countCoveredRT {p S a : Nat} (α : Fin S → Vec p) (β : Fin S → Fin a → Vec p)
    (T : Vec S) : Nat :=
  ((allVecs (tCoords a T).length).filter (fun x => decide (coversRT α β T (evalUT a T x)))).length

def alphaPred {p S : Nat} (α : Fin S → Vec p) (T : Vec S) : Vec p → Bool :=
  fun f => (subsetElems T).any (fun j => decide (α j = f))

theorem alphaPred_iff {p S : Nat} (α : Fin S → Vec p) (T : Vec S) (f : Vec p) :
    alphaPred α T f = true ↔ ∃ j : Fin S, T j = true ∧ α j = f := by
  unfold alphaPred
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j, hj, hEq⟩
    exact ⟨j, (mem_subsetElems T j).mp hj, decide_eq_true_eq.mp hEq⟩
  · rintro ⟨j, hj, hEq⟩
    exact ⟨j, (mem_subsetElems T j).mpr hj, decide_eq_true hEq⟩

/-- Theorem 1: Exact per-`T` bound on `C(R_T, T)` for a `p`-dimensional subspace `R_T`. -/
theorem covered_uT_bound {p S a : Nat}
    (α : Fin S → Vec p) (β : Fin S → Fin a → Vec p) (T : Vec S) :
    (T = vecZero → countCoveredRT α β T = 1) ∧
    (T ≠ vecZero → p = 0 → countCoveredRT α β T = 0) ∧
    (T ≠ vecZero → p ≥ 1 → countCoveredRT α β T ≤ 2 ^ (p - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hT
    subst hT
    have hcoords : tCoords a (vecZero : Vec S) = [] := by
      simp [tCoords, subsetElems_zero]
    have hcov : ∀ x : Vec (tCoords a (vecZero : Vec S)).length,
        coversRT α β vecZero (evalUT a vecZero x) := by
      intro x j hj; simp at hj
    unfold countCoveredRT
    have hlen0 : (tCoords a (vecZero : Vec S)).length = 0 := by simp [hcoords]
    have hfilt :
        (allVecs (tCoords a (vecZero : Vec S)).length).filter
          (fun x => decide (coversRT α β vecZero (evalUT a vecZero x))) =
        allVecs (tCoords a (vecZero : Vec S)).length := by
      apply List.filter_eq_self.mpr
      intro x _
      exact decide_eq_true (hcov x)
    rw [hfilt, allVecs_length, hlen0]
  · intro hT hp
    subst hp
    rcases exists_coord_true_of_ne_zero hT with ⟨j, hj⟩
    unfold countCoveredRT
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x _ hdec
    have hcov := of_decide_eq_true hdec
    rcases hcov j hj with ⟨v, _, hαj⟩
    have hv0 : v = vecZero := vecZero_eq_of_zero
    rw [hv0, vecDot_zero_right] at hαj
    cases hαj
  · intro hT _
    rcases exists_coord_true_of_ne_zero hT with ⟨j0, hj0⟩
    have hF_nonempty : ∃ f : Vec p, alphaPred α T f = true :=
      ⟨α j0, (alphaPred_iff α T _).mpr ⟨j0, hj0, rfl⟩⟩
    have hpairs : ∀ vw ∈ rtPairs α β T, alphaPred α T (vecAdd vw.1 vw.2) = true := by
      intro vw hvw
      unfold rtPairs at hvw
      rw [List.mem_map] at hvw
      rcases hvw with ⟨⟨i, q⟩, hiq, rfl⟩
      rw [vecAdd_cancel_left]
      exact (alphaPred_iff α T _).mpr ⟨i, (mem_tCoords a T (i, q)).mp hiq, rfl⟩
    have heq : countCoveredRT α β T = avoidCount (alphaPred α T) (rtPairs α β T) := by
      unfold countCoveredRT avoidCount
      have hcast : ∀ (n m : Nat) (hnm : n = m) (P : Vec n → Bool) (Q : Vec m → Bool),
          (∀ x : Vec n, P x = Q (castVec hnm x)) →
          ((allVecs n).filter P).length = ((allVecs m).filter Q).length := by
        intro n m hnm P Q hPQ
        subst hnm
        congr 1; apply List.filter_congr; intro x _; exact hPQ x
      apply hcast (tCoords a T).length (rtPairs α β T).length (rtPairs_length α β T).symm
      intro x
      rw [Bool.eq_iff_iff, decide_eq_true_eq, coversRT_iff_dual, avoidsFB_iff]
      constructor
      · intro h f hf
        rcases (alphaPred_iff α T f).mp hf with ⟨j, hj, rfl⟩
        exact h j hj
      · intro h j hj
        exact h (α j) ((alphaPred_iff α T _).mpr ⟨j, hj, rfl⟩)
    rw [heq]
    have hL1 := avoidance_count_le (alphaPred α T) hF_nonempty (rtPairs α β T) hpairs
    cases h0 : alphaPred α T vecZero with
    | true => rw [hL1.1 h0]; exact Nat.zero_le _
    | false => exact hL1.2 h0

/-! ## Section 6: Theorem 2 -- Dual Closure Injection & Exact `(3/2)^S` Sum Bounds -/

def blockGens {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r)
    (j : Fin S) : List (Vec r) :=
  α j :: (List.finRange a).map (β j)

def subsetBlockGens {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r)
    (B : Vec S) : List (Vec r) :=
  (subsetElems B).flatMap (blockGens α β)

def outsideGens {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r)
    (T : Vec S) : List (Vec r) :=
  ((List.finRange S).filter (fun j => !T j)).flatMap (blockGens α β)

def inRT {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r)
    (T : Vec S) (v : Vec r) : Prop :=
  ∀ j : Fin S, T j = false → vecDot (α j) v = false ∧ ∀ q : Fin a, vecDot (β j q) v = false

def coversInR {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r)
    (T : Vec S) (u : Fin S → Fin a → Bool) : Prop :=
  ∀ j : Fin S, T j = true →
    ∃ v : Vec r, inRT α β T v ∧ isMaskOnRT α β T u v ∧ vecDot (α j) v = true

instance instDecidableInRT {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r)
    (T : Vec S) (v : Vec r) : Decidable (inRT α β T v) := by
  unfold inRT; infer_instance

instance instDecidableCoversInR {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r)
    (T : Vec S) (u : Fin S → Fin a → Bool) : Decidable (coversInR α β T u) := by
  unfold coversInR; infer_instance

def countC {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r)
    (T : Vec S) : Nat :=
  ((allVecs (tCoords a T).length).filter (fun x => decide (coversInR α β T (evalUT a T x)))).length

theorem inRT_iff_orthog {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r)
    (T : Vec S) (v : Vec r) :
    inRT α β T v ↔ ∀ g ∈ outsideGens α β T, vecDot g v = false := by
  unfold inRT outsideGens blockGens
  simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    Bool.not_eq_true', List.mem_cons, List.mem_map]
  constructor
  · intro h g ⟨j, hj, hg⟩
    rcases hg with rfl | ⟨q, _, rfl⟩
    · exact (h j hj).1
    · exact (h j hj).2 q
  · intro h j hj
    refine ⟨h (α j) ⟨j, hj, Or.inl rfl⟩, ?_⟩
    intro q
    exact h (β j q) ⟨j, hj, Or.inr ⟨q, rfl⟩⟩

theorem coversInR_iff_dual {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r)
    (T : Vec S) (x : Vec (tCoords a T).length) :
    coversInR α β T (evalUT a T x) ↔
      ∀ j : Fin S, T j = true →
        ¬ InSpan (outsideGens α β T ++ chosenVecs (rtPairs α β T) (castVec (rtPairs_length α β T).symm x)) (α j) := by
  unfold coversInR
  have horth : ∀ v : Vec r,
      (inRT α β T v ∧ isMaskOnRT α β T (evalUT a T x) v) ↔
      (∀ g ∈ outsideGens α β T ++ chosenVecs (rtPairs α β T) (castVec (rtPairs_length α β T).symm x),
        vecDot g v = false) := by
    intro v
    rw [inRT_iff_orthog, isMaskOnRT_iff_orthog]
    simp [List.mem_append, or_imp, forall_and]
  constructor
  · intro h j hj hin
    rcases h j hj with ⟨v, hrt, hmask, hαj⟩
    have hfalse := (duality_perp_perp _ _).mpr hin v ((horth v).mp ⟨hrt, hmask⟩)
    rw [hαj] at hfalse
    cases hfalse
  · intro h j hj
    have hna := h j hj
    apply Classical.byContradiction
    intro hno
    apply hna
    rw [← duality_perp_perp]
    intro v hv
    cases hαj : vecDot (α j) v with
    | false => rfl
    | true =>
      rcases (horth v).mpr hv with ⟨hrt, hmask⟩
      exact False.elim (hno ⟨v, hrt, hmask, hαj⟩)

theorem countC_empty {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r) :
    countC α β vecZero = 1 := by
  have hcoords : tCoords a (vecZero : Vec S) = [] := by
    simp [tCoords, subsetElems_zero]
  have hcov : ∀ x : Vec (tCoords a (vecZero : Vec S)).length,
      coversInR α β vecZero (evalUT a vecZero x) := by
    intro x j hj; simp at hj
  unfold countC
  have hlen0 : (tCoords a (vecZero : Vec S)).length = 0 := by simp [hcoords]
  have hfilt :
      (allVecs (tCoords a (vecZero : Vec S)).length).filter
        (fun x => decide (coversInR α β vecZero (evalUT a vecZero x))) =
      allVecs (tCoords a (vecZero : Vec S)).length := by
    apply List.filter_eq_self.mpr
    intro x _
    exact decide_eq_true (hcov x)
  rw [hfilt, allVecs_length, hlen0]

theorem countC_eq_avoidCountWithExtra {r S a : Nat}
    (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r) (T : Vec S) :
    countC α β T = avoidCountWithExtra (outsideGens α β T) (alphaPred α T) (rtPairs α β T) := by
  unfold countC avoidCountWithExtra
  have hcast : ∀ (n m : Nat) (hnm : n = m) (P : Vec n → Bool) (Q : Vec m → Bool),
      (∀ x : Vec n, P x = Q (castVec hnm x)) →
      ((allVecs n).filter P).length = ((allVecs m).filter Q).length := by
    intro n m hnm P Q hPQ
    subst hnm
    congr 1; apply List.filter_congr; intro x _; exact hPQ x
  apply hcast (tCoords a T).length (rtPairs α β T).length (rtPairs_length α β T).symm
  intro x
  rw [Bool.eq_iff_iff, decide_eq_true_eq, coversInR_iff_dual, avoidsFB_iff]
  constructor
  · intro h f hf
    rcases (alphaPred_iff α T f).mp hf with ⟨j, hj, rfl⟩
    exact h j hj
  · intro h j hj
    exact h (α j) ((alphaPred_iff α T _).mpr ⟨j, hj, rfl⟩)

/-- Canonical characterization of `T ∈ T_+(R)`: `T = { j : α_j ∉ U(T^c) }`. -/
theorem posT_char {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r)
    {T : Vec S} (hpos : countC α β T > 0) (j : Fin S) :
    T j = true ↔ ¬ InSpan (outsideGens α β T) (α j) := by
  constructor
  · intro hj hin
    rw [countC_eq_avoidCountWithExtra] at hpos
    have h0 := avoidCountWithExtra_zero_of_hit (outsideGens α β T) (alphaPred α T) (rtPairs α β T)
      ⟨α j, (alphaPred_iff α T _).mpr ⟨j, hj, rfl⟩, hin⟩
    omega
  · intro hna
    cases hTj : T j with
    | true => rfl
    | false =>
      apply False.elim (hna (inSpan_mem _))
      unfold outsideGens blockGens
      rw [List.mem_flatMap]
      exact ⟨j, by simp [List.mem_filter, hTj], by simp⟩

theorem countC_nonempty_bound {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r)
    {T : Vec S} (hT : T ≠ vecZero) :
    2 * countC α β T ≤ 2 ^ (r - dimSpan (outsideGens α β T)) := by
  by_cases hpos : countC α β T = 0
  · rw [hpos]; simp
  · have hgt : countC α β T > 0 := by omega
    rcases exists_coord_true_of_ne_zero hT with ⟨j0, hj0⟩
    have hF : ∃ f : Vec r, alphaPred α T f = true :=
      ⟨α j0, (alphaPred_iff α T _).mpr ⟨j0, hj0, rfl⟩⟩
    have hpairs : ∀ vw ∈ rtPairs α β T, alphaPred α T (vecAdd vw.1 vw.2) = true := by
      intro vw hvw
      unfold rtPairs at hvw
      rw [List.mem_map] at hvw
      rcases hvw with ⟨⟨i, q⟩, hiq, rfl⟩
      rw [vecAdd_cancel_left]
      exact (alphaPred_iff α T _).mpr ⟨i, (mem_tCoords a T (i, q)).mp hiq, rfl⟩
    have hnohit : ∀ f : Vec r, alphaPred α T f = true → ¬ InSpan (outsideGens α β T) f := by
      intro f hf
      rcases (alphaPred_iff α T f).mp hf with ⟨j, hj, rfl⟩
      exact (posT_char α β hgt j).mp hj
    rcases avoidCountWithExtra_le (outsideGens α β T) (alphaPred α T) hF (rtPairs α β T) hpairs hnohit
      with ⟨hdim_lt, hcnt_le⟩
    rw [← countC_eq_avoidCountWithExtra] at hcnt_le
    have hexp : r - dimSpan (outsideGens α β T) = (r - dimSpan (outsideGens α β T) - 1) + 1 := by
      omega
    rw [hexp, Nat.pow_succ, Nat.mul_comm (2 ^ (r - dimSpan (outsideGens α β T) - 1)) 2]
    exact Nat.mul_le_mul_left 2 hcnt_le

theorem countC_le_pow {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r)
    (T : Vec S) :
    countC α β T ≤ 2 ^ (r - dimSpan (outsideGens α β T)) := by
  by_cases hT : T = vecZero
  · subst hT
    rw [countC_empty]
    exact Nat.one_le_pow _ 2 (by omega)
  · have h2 := countC_nonempty_bound α β hT
    omega

/-! ### Constructive inclusion-minimal spanning subset `B(T) ⊆ T^c` -/

def pruneSpan {r S : Nat} (E : Fin S → List (Vec r)) :
    List (Fin S) → List (Fin S) → List (Fin S)
  | kept, [] => kept
  | kept, j :: rest =>
      if (E j).all (inSpanB ((kept ++ rest).flatMap E)) then
        pruneSpan E kept rest
      else
        pruneSpan E (j :: kept) rest

theorem pruneSpan_spec {r S : Nat} (E : Fin S → List (Vec r)) :
    ∀ (rest kept : List (Fin S)),
      (kept ++ rest).Nodup →
      (∀ b ∈ kept, ∃ v ∈ E b, ¬ InSpan (((kept ++ rest).erase b).flatMap E) v) →
      let B := pruneSpan E kept rest
      B.Nodup ∧
      (∀ x ∈ B, x ∈ kept ++ rest) ∧
      (∀ v, InSpan (B.flatMap E) v ↔ InSpan ((kept ++ rest).flatMap E) v) ∧
      (∀ b ∈ B, ∃ v ∈ E b, ¬ InSpan ((B.erase b).flatMap E) v) := by
  intro rest
  induction rest with
  | nil =>
    intro kept hnd hmin
    simp only [pruneSpan, List.append_nil] at hnd hmin ⊢
    exact ⟨hnd, fun _ hx => hx, fun _ => trivial, hmin⟩
  | cons j rest ih =>
    intro kept hnd hmin
    unfold pruneSpan
    -- Basic nodup facts for kept ++ (j :: rest)
    have hnd_kr : (kept ++ rest).Nodup := by
      rw [List.nodup_append] at hnd ⊢
      rcases hnd with ⟨hk, hjr, hdisj⟩
      rw [List.nodup_cons] at hjr
      exact ⟨hk, hjr.2, fun a ha b hb => hdisj a ha b (by simp [hb])⟩
    have hj_not_kr : j ∉ kept ++ rest := by
      rw [List.nodup_append] at hnd
      rcases hnd with ⟨_, hjr, hdisj⟩
      rw [List.nodup_cons] at hjr
      simp only [List.mem_append, not_or]
      exact ⟨fun h => hdisj j h j (by simp) rfl, hjr.1⟩
    split
    · -- Branch 1: j is redundant (all of E j is in span of kept ++ rest)
      rename_i hred
      rw [List.all_eq_true] at hred
      have hmin_kr : ∀ b ∈ kept, ∃ v ∈ E b, ¬ InSpan (((kept ++ rest).erase b).flatMap E) v := by
        intro b hb
        rcases hmin b hb with ⟨v, hvE, hv_not⟩
        refine ⟨v, hvE, fun hin => hv_not ?_⟩
        apply inSpan_of_subset _ hin
        intro g hg
        rw [List.mem_flatMap] at hg ⊢
        rcases hg with ⟨x, hx, hgx⟩
        rw [mem_erase_iff_of_nodup hnd_kr] at hx
        refine ⟨x, (mem_erase_iff_of_nodup hnd).mpr ⟨hx.1, ?_⟩, hgx⟩
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        rcases hx.2 with h1 | h2
        · left; exact h1
        · right; right; exact h2
      rcases ih kept hnd_kr hmin_kr with ⟨hB_nd, hB_sub, hB_span, hB_min⟩
      refine ⟨hB_nd, ?_, ?_, hB_min⟩
      · intro x hx
        have h1 := hB_sub x hx
        simp only [List.mem_append, List.mem_cons] at h1 ⊢
        rcases h1 with h1 | h2
        · left; exact h1
        · right; right; exact h2
      · intro v
        rw [hB_span v]
        constructor
        · apply inSpan_of_subset
          intro g hg
          rw [List.mem_flatMap] at hg ⊢
          rcases hg with ⟨x, hx, hgx⟩
          refine ⟨x, ?_, hgx⟩
          simp only [List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with h1 | h2
          · left; exact h1
          · right; right; exact h2
        · apply inSpan_mono
          intro g hg
          rw [List.mem_flatMap] at hg
          rcases hg with ⟨x, hx, hgx⟩
          simp only [List.mem_append, List.mem_cons] at hx
          rcases hx with h1 | rfl | h2
          · exact inSpan_mem (List.mem_flatMap.mpr ⟨x, by simp [h1], hgx⟩)
          · exact (inSpanB_iff _ _).mp (hred g hgx)
          · exact inSpan_mem (List.mem_flatMap.mpr ⟨x, by simp [h2], hgx⟩)
    · -- Branch 2: j is kept!
      rename_i hnred
      have hj_witness : ∃ v ∈ E j, ¬ InSpan ((kept ++ rest).flatMap E) v := by
        apply Classical.byContradiction
        intro hno
        apply hnred
        rw [List.all_eq_true]
        intro v hv
        by_cases hin : InSpan ((kept ++ rest).flatMap E) v
        · exact (inSpanB_iff _ _).mpr hin
        · exact False.elim (hno ⟨v, hv, hin⟩)
      have hnd_jkr : ((j :: kept) ++ rest).Nodup := by
        simp only [List.cons_append, List.nodup_cons]
        exact ⟨hj_not_kr, hnd_kr⟩
      have hsame_mem : ∀ x, x ∈ (j :: kept) ++ rest ↔ x ∈ kept ++ (j :: rest) := by
        intro x; simp [or_left_comm]
      have hmin_jkr : ∀ b ∈ j :: kept,
          ∃ v ∈ E b, ¬ InSpan ((((j :: kept) ++ rest).erase b).flatMap E) v := by
        intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb_kept
        · rcases hj_witness with ⟨v, hvE, hv_not⟩
          refine ⟨v, hvE, ?_⟩
          simpa [List.cons_append, List.erase_cons_head] using hv_not
        · rcases hmin b hb_kept with ⟨v, hvE, hv_not⟩
          refine ⟨v, hvE, fun hin => hv_not ?_⟩
          apply inSpan_of_subset _ hin
          intro g hg
          rw [List.mem_flatMap] at hg ⊢
          rcases hg with ⟨x, hx, hgx⟩
          rw [mem_erase_iff_of_nodup hnd_jkr] at hx
          exact ⟨x, (mem_erase_iff_of_nodup hnd).mpr ⟨hx.1, (hsame_mem x).mp hx.2⟩, hgx⟩
      rcases ih (j :: kept) hnd_jkr hmin_jkr with ⟨hB_nd, hB_sub, hB_span, hB_min⟩
      refine ⟨hB_nd, ?_, ?_, hB_min⟩
      · intro x hx
        exact (hsame_mem x).mp (hB_sub x hx)
      · intro v
        rw [hB_span v]
        constructor
        · apply inSpan_of_subset
          intro g hg
          rw [List.mem_flatMap] at hg ⊢
          rcases hg with ⟨x, hx, hgx⟩
          exact ⟨x, (hsame_mem x).mp hx, hgx⟩
        · apply inSpan_of_subset
          intro g hg
          rw [List.mem_flatMap] at hg ⊢
          rcases hg with ⟨x, hx, hgx⟩
          exact ⟨x, (hsame_mem x).mpr hx, hgx⟩

theorem minimal_list_length_le_dim {r S : Nat} (E : Fin S → List (Vec r)) :
    ∀ (B : List (Fin S)), B.Nodup →
      (∀ b ∈ B, ∃ v ∈ E b, ¬ InSpan ((B.erase b).flatMap E) v) →
      B.length ≤ dimSpan (B.flatMap E) := by
  intro B
  induction B with
  | nil => intro _ _; simp
  | cons b bs ih =>
    intro hnd hmin
    rw [List.nodup_cons] at hnd
    have hmin_bs : ∀ b' ∈ bs, ∃ v ∈ E b', ¬ InSpan ((bs.erase b').flatMap E) v := by
      intro b' hb'
      rcases hmin b' (by simp [hb']) with ⟨v, hvE, hv_not⟩
      refine ⟨v, hvE, fun hin => hv_not ?_⟩
      apply inSpan_of_subset _ hin
      intro g hg
      rw [List.mem_flatMap] at hg ⊢
      rcases hg with ⟨x, hx, hgx⟩
      rw [mem_erase_iff_of_nodup hnd.2] at hx
      refine ⟨x, (mem_erase_iff_of_nodup (List.nodup_cons.mpr hnd)).mpr ⟨hx.1, by simp [hx.2]⟩, hgx⟩
    have hih := ih hnd.2 hmin_bs
    rcases hmin b (by simp) with ⟨v, hvE, hv_not⟩
    rw [List.erase_cons_head] at hv_not
    have hv_in : InSpan ((b :: bs).flatMap E) v :=
      inSpan_mem (List.mem_flatMap.mpr ⟨b, by simp, hvE⟩)
    have hlt : dimSpan (bs.flatMap E) < dimSpan ((b :: bs).flatMap E) := by
      apply dimSpan_lt_of_strict_subspan
      · intro x hx
        exact inSpan_of_subset (fun g hg => by simp [List.flatMap_cons, hg]) hx
      · exact ⟨v, hv_in, hv_not⟩
    simp only [List.length_cons]
    omega

def BList {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r) (T : Vec S) :
    List (Fin S) :=
  pruneSpan (blockGens α β) [] ((List.finRange S).filter (fun j => !T j))

def BVec {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r) (T : Vec S) : Vec S :=
  fun j => decide (j ∈ BList α β T)

theorem BList_spec {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r) (T : Vec S) :
    (BList α β T).Nodup ∧
    (∀ j ∈ BList α β T, T j = false) ∧
    (∀ v, InSpan ((BList α β T).flatMap (blockGens α β)) v ↔ InSpan (outsideGens α β T) v) ∧
    (BList α β T).length ≤ dimSpan (outsideGens α β T) := by
  have hrest_nd : ((List.finRange S).filter (fun j => !T j)).Nodup :=
    (List.nodup_finRange S).filter _
  have hspec := pruneSpan_spec (blockGens α β) ((List.finRange S).filter (fun j => !T j)) []
    (by simpa using hrest_nd) (by intro b hb; simp at hb)
  rcases hspec with ⟨hnd, hsub, hspan, hmin⟩
  refine ⟨hnd, ?_, ?_, ?_⟩
  · intro j hj
    have h1 := hsub j hj
    simp [List.mem_filter] at h1
    exact h1
  · intro v
    simpa [BList, outsideGens] using hspan v
  · have hlen := minimal_list_length_le_dim (blockGens α β) (BList α β T) hnd hmin
    have hdim_eq : dimSpan ((BList α β T).flatMap (blockGens α β)) =
        dimSpan (outsideGens α β T) :=
      dimSpan_eq_of_same_span (by intro v; simpa [BList, outsideGens] using hspan v)
    omega

theorem subsetCard_BVec_eq {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r)
    (T : Vec S) : subsetCard (BVec α β T) = (BList α β T).length := by
  unfold subsetCard
  apply nodup_length_eq_of_same_mem (subsetElems_nodup _) (BList_spec α β T).1
  intro j
  simp [mem_subsetElems, BVec]

/-- Dimension inequality: `|B(T)| ≤ dim U(T^c)`. -/
theorem BVec_card_le_dim {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r)
    (T : Vec S) : subsetCard (BVec α β T) ≤ dimSpan (outsideGens α β T) := by
  rw [subsetCard_BVec_eq]
  exact (BList_spec α β T).2.2.2

theorem BVec_disjoint {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r)
    (T : Vec S) (j : Fin S) (h : BVec α β T j = true) : T j = false :=
  (BList_spec α β T).2.1 j (of_decide_eq_true h)

theorem BVec_card_add_le {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r)
    (T : Vec S) : subsetCard T + subsetCard (BVec α β T) ≤ S := by
  have hdisj : ∀ j : Fin S, j ∈ subsetElems T → j ∉ subsetElems (BVec α β T) := by
    intro j hjT hjB
    have h1 := (mem_subsetElems T j).mp hjT
    have h2 := BVec_disjoint α β T j ((mem_subsetElems (BVec α β T) j).mp hjB)
    rw [h1] at h2; cases h2
  have hnd : (subsetElems T ++ subsetElems (BVec α β T)).Nodup := by
    rw [List.nodup_append]
    exact ⟨subsetElems_nodup T, subsetElems_nodup _,
      fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩
  have hsub_len : (subsetElems T ++ subsetElems (BVec α β T)).length ≤
      (List.finRange S).length := by
    have h := sum_le_of_inj_on_nodup hnd (List.nodup_finRange S) id (fun _ => 1) (fun _ => 1)
      (fun x _ => List.mem_finRange x)
      (fun _ _ _ _ hxy => hxy)
      (fun _ _ => Nat.le_refl 1)
    have hones : ∀ (l : List (Fin S)), (l.map (fun _ => 1)).sum = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons _ _ ih => simp [ih, Nat.add_comm]
    simpa [hones] using h
  simpa [subsetCard, List.length_append, List.length_finRange] using hsub_len

theorem BVec_same_span {r S a : Nat} (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r)
    (T : Vec S) (v : Vec r) :
    InSpan (subsetBlockGens α β (BVec α β T)) v ↔ InSpan (outsideGens α β T) v := by
  rw [← (BList_spec α β T).2.2.1 v]
  have hmem : ∀ g, g ∈ subsetBlockGens α β (BVec α β T) ↔
      g ∈ (BList α β T).flatMap (blockGens α β) := by
    intro g
    simp [subsetBlockGens, List.mem_flatMap, mem_subsetElems, BVec]
  exact ⟨inSpan_of_subset (fun g hg => (hmem g).mp hg),
         inSpan_of_subset (fun g hg => (hmem g).mpr hg)⟩

/-- Theorem 2 (Injectivity): `T ↦ B(T)` is injective on `T_+(R) = { T : C(R, T) > 0 }`. -/
theorem dual_closure_injection {r S a : Nat}
    (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r)
    {T T' : Vec S} (hT : countC α β T > 0) (hT' : countC α β T' > 0)
    (hB : BVec α β T = BVec α β T') : T = T' := by
  funext j
  have hspan : ∀ v, InSpan (outsideGens α β T) v ↔ InSpan (outsideGens α β T') v := by
    intro v
    rw [← BVec_same_span α β T v, hB, BVec_same_span α β T' v]
  have hiff : T j = true ↔ T' j = true := by
    rw [posT_char α β hT j, posT_char α β hT' j, hspan]
  cases h1 : T j <;> cases h2 : T' j <;> simp_all

/-! ### Binomial sum over `allVecs S` and exact integer sum bounds -/

theorem sum_map_const_mul {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp [ih, Nat.mul_add]

theorem sum_map_mul_const {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp [ih, Nat.add_mul]

theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sum_pow_card_allVecs (S a b : Nat) :
    ((allVecs S).map (fun B => a ^ (S - subsetCard B) * b ^ (subsetCard B))).sum =
      (a + b) ^ S := by
  induction S with
  | zero =>
    simp [allVecs, subsetCard_zero]
  | succ S ih =>
    simp only [allVecs, List.map_append, List.sum_append, List.map_map]
    have hfalse :
        ((allVecs S).map ((fun B => a ^ (S + 1 - subsetCard B) * b ^ subsetCard B) ∘ vecCons false)).sum =
          a * ((allVecs S).map (fun B => a ^ (S - subsetCard B) * b ^ subsetCard B)).sum := by
      rw [← sum_map_const_mul]
      congr 1; apply List.map_congr_left
      intro B _
      have hle : subsetCard B ≤ S := subsetCard_le B
      simp only [Function.comp_def, subsetCard_vecCons, Bool.false_eq_true, ite_false, Nat.zero_add]
      have hsub : S + 1 - subsetCard B = (S - subsetCard B) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      ac_rfl
    have htrue :
        ((allVecs S).map ((fun B => a ^ (S + 1 - subsetCard B) * b ^ subsetCard B) ∘ vecCons true)).sum =
          b * ((allVecs S).map (fun B => a ^ (S - subsetCard B) * b ^ subsetCard B)).sum := by
      rw [← sum_map_const_mul]
      congr 1; apply List.map_congr_left
      intro B _
      simp only [Function.comp_def, subsetCard_vecCons, ite_true]
      have hsub : S + 1 - (1 + subsetCard B) = S - subsetCard B := by omega
      rw [hsub, Nat.add_comm 1, Nat.pow_succ]
      ac_rfl
    rw [hfalse, htrue, ih, ← Nat.add_mul, Nat.pow_succ, Nat.mul_comm]

theorem sum_filter_pos {α : Type} (l : List α) (f : α → Nat) :
    (l.map f).sum = ((l.filter (fun x => decide (f x > 0))).map f).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases h : decide (f a > 0) with
    | true => simp [ih]
    | false =>
      have h0 : f a = 0 := by
        have := of_decide_eq_false h
        omega
      simp [h0, ih]

/-- Theorem 2 (Exact sharpened `(3/2)^S` integer bound):
    `4 * 2^S * (∑ T, C(R, T)) ≤ (2 * 3^S + 2^S) * 2^r` for all `S ≥ 1`. -/
theorem dual_closure_sum_bound {r S a : Nat} (hS : S ≥ 1)
    (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r) :
    4 * 2 ^ S * ((allVecs S).map (countC α β)).sum ≤ (2 * 3 ^ S + 2 ^ S) * 2 ^ r := by
  cases r with
  | zero =>
    have hsum : ((allVecs S).map (countC α β)).sum = 1 := by
      have hsplit : ∀ (l : List (Vec S)), l.Nodup → vecZero ∈ l →
          (∀ T ∈ l, T ≠ vecZero → countC α β T = 0) →
          (l.map (countC α β)).sum = countC α β vecZero := by
        intro l hnd hmem hzero
        rw [sum_map_erase hmem (countC α β)]
        have her : ((l.erase vecZero).map (countC α β)).sum = 0 := by
          have : ∀ x ∈ (l.erase vecZero).map (countC α β), x = 0 := by
            intro x hx
            rw [List.mem_map] at hx
            rcases hx with ⟨T, hT, rfl⟩
            have hT' := (mem_erase_iff_of_nodup hnd).mp hT
            exact hzero T hT'.2 hT'.1
          have hsum0 : ∀ (m : List Nat), (∀ x ∈ m, x = 0) → m.sum = 0 := by
            intro m hm
            induction m with
            | nil => rfl
            | cons y ys ih =>
              simp [hm y (by simp), ih (fun z hz => hm z (by simp [hz]))]
          exact hsum0 _ this
        omega
      rw [hsplit (allVecs S) (allVecs_nodup S) (mem_allVecs vecZero), countC_empty]
      intro T _ hT
      have h2 := countC_nonempty_bound α β hT
      have h0 : 0 - dimSpan (outsideGens α β T) = 0 := by omega
      simp [h0] at h2
      omega
    rw [hsum]
    simp only [Nat.pow_zero, Nat.mul_one]
    -- Need `4 * 2^S ≤ 2 * 3^S + 2^S`, i.e., `3 * 2^S ≤ 2 * 3^S` for `S ≥ 1`
    cases S with
    | zero => omega
    | succ S' =>
      have hle : 2 ^ S' ≤ 3 ^ S' := Nat.pow_le_pow_left (by omega) S'
      rw [Nat.pow_succ 2 S', Nat.pow_succ 3 S']
      omega
  | succ r' =>
    let Lpos := (allVecs S).filter (fun T => decide (countC α β T > 0))
    have hLpos_nd : Lpos.Nodup := (allVecs_nodup S).filter _
    have hzero_in : vecZero ∈ Lpos := by
      simp [Lpos, mem_allVecs, countC_empty]
    have hsum_eq :
        4 * 2 ^ S * ((allVecs S).map (countC α β)).sum =
          (Lpos.map (fun T => 4 * 2 ^ S * countC α β T)).sum := by
      rw [sum_filter_pos (allVecs S) (countC α β), ← sum_map_const_mul]
    rw [hsum_eq]
    -- Split off `T = vecZero` from `Lpos`
    rw [sum_map_erase hzero_in (fun T => 4 * 2 ^ S * countC α β T)]
    have hB0_le_S : subsetCard (BVec α β vecZero) ≤ S := subsetCard_le _
    have hB0_le_r : subsetCard (BVec α β vecZero) ≤ r' + 1 :=
      Nat.le_trans (BVec_card_le_dim α β vecZero) (dimSpan_le _)
    have hpow_B0 :
        2 ^ (S - subsetCard (BVec α β vecZero)) * 2 ^ (r' + 1) =
          2 ^ S * 2 ^ (r' + 1 - subsetCard (BVec α β vecZero)) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    have hterm0 :
        4 * 2 ^ S * countC α β vecZero ≤
          2 ^ S * 2 ^ (r' + 1) +
            2 * 2 ^ (S - subsetCard (BVec α β vecZero)) * 2 ^ (r' + 1) := by
      rw [countC_empty, Nat.mul_one, Nat.mul_assoc 2, hpow_B0]
      have hp1 : 1 ≤ 2 ^ (r' + 1 - subsetCard (BVec α β vecZero)) :=
        Nat.one_le_pow _ 2 (by omega)
      have hp2 : 2 ≤ 2 ^ (r' + 1) := by
        rw [Nat.pow_succ]
        have := Nat.one_le_pow r' 2 (by omega)
        omega
      have hA : 2 * 2 ^ S ≤ 2 ^ S * 2 ^ (r' + 1) := by
        calc 2 * 2 ^ S = 2 ^ S * 2 := Nat.mul_comm _ _
          _ ≤ 2 ^ S * 2 ^ (r' + 1) := Nat.mul_le_mul_left _ hp2
      have hB : 2 * 2 ^ S ≤ 2 * (2 ^ S * 2 ^ (r' + 1 - subsetCard (BVec α β vecZero))) := by
        have := Nat.mul_le_mul_left (2 ^ S) hp1
        omega
      omega
    -- Bound each `T ∈ Lpos.erase vecZero`
    have hrest_le :
        ((Lpos.erase vecZero).map (fun T => 4 * 2 ^ S * countC α β T)).sum ≤
          ((Lpos.erase vecZero).map
            (fun T => 2 * 2 ^ (S - subsetCard (BVec α β T)) * 2 ^ (r' + 1))).sum := by
      have hpt : ∀ (l : List (Vec S)) (f g : Vec S → Nat),
          (∀ T ∈ l, f T ≤ g T) → (l.map f).sum ≤ (l.map g).sum := by
        intro l f g hfg
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          have := hfg x (by simp)
          have := ih (fun y hy => hfg y (by simp [hy]))
          omega
      apply hpt
      intro T hT
      have hT' := (mem_erase_iff_of_nodup hLpos_nd).mp hT
      have hne : T ≠ vecZero := hT'.1
      have h2C := countC_nonempty_bound α β hne
      have hdim_B : subsetCard (BVec α β T) ≤ dimSpan (outsideGens α β T) :=
        BVec_card_le_dim α β T
      have hdim_r : dimSpan (outsideGens α β T) ≤ r' + 1 := dimSpan_le _
      have hB_S : subsetCard (BVec α β T) ≤ S := subsetCard_le _
      have hpow_mono :
          2 ^ (r' + 1 - dimSpan (outsideGens α β T)) ≤
            2 ^ (r' + 1 - subsetCard (BVec α β T)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_eq :
          2 ^ S * 2 ^ (r' + 1 - subsetCard (BVec α β T)) =
            2 ^ (S - subsetCard (BVec α β T)) * 2 ^ (r' + 1) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1; omega
      calc 4 * 2 ^ S * countC α β T
          = 2 * 2 ^ S * (2 * countC α β T) := by
              have h4 : (4 : Nat) = 2 * 2 := rfl
              rw [h4]; ac_rfl
        _ ≤ 2 * 2 ^ S * 2 ^ (r' + 1 - dimSpan (outsideGens α β T)) :=
            Nat.mul_le_mul_left _ h2C
        _ ≤ 2 * 2 ^ S * 2 ^ (r' + 1 - subsetCard (BVec α β T)) :=
            Nat.mul_le_mul_left _ hpow_mono
        _ = 2 * (2 ^ S * 2 ^ (r' + 1 - subsetCard (BVec α β T))) := Nat.mul_assoc _ _ _
        _ = 2 * (2 ^ (S - subsetCard (BVec α β T)) * 2 ^ (r' + 1)) := by rw [hpow_eq]
        _ = 2 * 2 ^ (S - subsetCard (BVec α β T)) * 2 ^ (r' + 1) := (Nat.mul_assoc _ _ _).symm
    -- Recombine `vecZero` with `Lpos.erase vecZero` and apply the injection `T ↦ B(T)`
    have hinj_sum :
        (Lpos.map (fun T => 2 * 2 ^ (S - subsetCard (BVec α β T)) * 2 ^ (r' + 1))).sum ≤
          ((allVecs S).map (fun B => 2 * 2 ^ (S - subsetCard B) * 2 ^ (r' + 1))).sum := by
      apply sum_le_of_inj_on_nodup hLpos_nd (allVecs_nodup S) (BVec α β)
      · intro T _; exact mem_allVecs _
      · intro T hT T' hT' hEq
        have hposT : countC α β T > 0 := by
          simp only [Lpos, List.mem_filter, decide_eq_true_eq] at hT; exact hT.2
        have hposT' : countC α β T' > 0 := by
          simp only [Lpos, List.mem_filter, decide_eq_true_eq] at hT'; exact hT'.2
        exact dual_closure_injection α β hposT hposT' hEq
      · intro T _; exact Nat.le_refl _
    have hbinom :
        ((allVecs S).map (fun B => 2 * 2 ^ (S - subsetCard B) * 2 ^ (r' + 1))).sum =
          2 * 3 ^ S * 2 ^ (r' + 1) := by
      have h1 :
          ((allVecs S).map (fun B => 2 * 2 ^ (S - subsetCard B) * 2 ^ (r' + 1))).sum =
            ((allVecs S).map (fun B => 2 * (2 ^ (S - subsetCard B) * 1 ^ subsetCard B))).sum *
              2 ^ (r' + 1) := by
        rw [← sum_map_mul_const]
        congr 1; apply List.map_congr_left
        intro B _; simp
      rw [h1, sum_map_const_mul, sum_pow_card_allVecs S 2 1]
    have hrecomb :
        2 * 2 ^ (S - subsetCard (BVec α β vecZero)) * 2 ^ (r' + 1) +
          ((Lpos.erase vecZero).map
            (fun T => 2 * 2 ^ (S - subsetCard (BVec α β T)) * 2 ^ (r' + 1))).sum =
          (Lpos.map (fun T => 2 * 2 ^ (S - subsetCard (BVec α β T)) * 2 ^ (r' + 1))).sum :=
      (sum_map_erase hzero_in
        (fun T => 2 * 2 ^ (S - subsetCard (BVec α β T)) * 2 ^ (r' + 1))).symm
    have hfinal :
        2 ^ S * 2 ^ (r' + 1) + 2 * 3 ^ S * 2 ^ (r' + 1) =
          (2 * 3 ^ S + 2 ^ S) * 2 ^ (r' + 1) := by
      rw [Nat.add_mul, Nat.add_comm]
    omega

/-- Theorem 2 Corollary: `2^S * (∑ T, C(R, T)) ≤ 3^S * 2^r`. -/
theorem dual_closure_sum_cor {r S a : Nat}
    (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r) :
    2 ^ S * ((allVecs S).map (countC α β)).sum ≤ 3 ^ S * 2 ^ r := by
  cases S with
  | zero =>
    simp only [allVecs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, Nat.pow_zero, Nat.one_mul, countC_empty]
    exact Nat.one_le_pow r 2 (by omega)
  | succ S' =>
    have h4 := dual_closure_sum_bound (Nat.succ_pos S') α β
    have h23 : 2 ^ (S' + 1) ≤ 2 * 3 ^ (S' + 1) := by
      have := Nat.pow_le_pow_left (by omega : 2 ≤ 3) (S' + 1)
      omega
    have hmul : (2 * 3 ^ (S' + 1) + 2 ^ (S' + 1)) * 2 ^ r ≤ (4 * 3 ^ (S' + 1)) * 2 ^ r :=
      Nat.mul_le_mul_right (2 ^ r) (by omega)
    have hle : 4 * (2 ^ (S' + 1) * ((allVecs (S' + 1)).map (countC α β)).sum) ≤
        4 * (3 ^ (S' + 1) * 2 ^ r) := by
      calc 4 * (2 ^ (S' + 1) * ((allVecs (S' + 1)).map (countC α β)).sum)
          = 4 * 2 ^ (S' + 1) * ((allVecs (S' + 1)).map (countC α β)).sum := (Nat.mul_assoc _ _ _).symm
        _ ≤ (2 * 3 ^ (S' + 1) + 2 ^ (S' + 1)) * 2 ^ r := h4
        _ ≤ (4 * 3 ^ (S' + 1)) * 2 ^ r := hmul
        _ = 4 * (3 ^ (S' + 1) * 2 ^ r) := Nat.mul_assoc _ _ _
    omega

/-- Theorem 2 (`k`-weighted version for all `k ≥ 1`):
    `2^S * (∑ T, k^|T| * C(R, T)) ≤ (2*k + 1)^S * 2^r`. -/
theorem dual_closure_weighted_bound {r S a k : Nat} (hk : k ≥ 1)
    (α : Fin S → Vec r) (β : Fin S → Fin a → Vec r) :
    2 ^ S * ((allVecs S).map (fun T => k ^ subsetCard T * countC α β T)).sum ≤
      (2 * k + 1) ^ S * 2 ^ r := by
  let Lpos := (allVecs S).filter (fun T => decide (countC α β T > 0))
  have hLpos_nd : Lpos.Nodup := (allVecs_nodup S).filter _
  have hsum_pos :
      ((allVecs S).map (fun T => k ^ subsetCard T * countC α β T)).sum =
        (Lpos.map (fun T => k ^ subsetCard T * countC α β T)).sum := by
    have haux : ∀ (l : List (Vec S)),
        (l.map (fun T => k ^ subsetCard T * countC α β T)).sum =
          ((l.filter (fun T => decide (countC α β T > 0))).map
            (fun T => k ^ subsetCard T * countC α β T)).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons T Ts ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases h : decide (countC α β T > 0) with
        | true => simp [ih]
        | false =>
          have h0 : countC α β T = 0 := by have := of_decide_eq_false h; omega
          simp [h0, ih]
    exact haux (allVecs S)
  rw [hsum_pos, ← sum_map_const_mul]
  have hinj :
      (Lpos.map (fun T => 2 ^ S * (k ^ subsetCard T * countC α β T))).sum ≤
        ((allVecs S).map (fun B => (2 * k) ^ (S - subsetCard B) * 1 ^ subsetCard B * 2 ^ r)).sum := by
    apply sum_le_of_inj_on_nodup hLpos_nd (allVecs_nodup S) (BVec α β)
    · intro T _; exact mem_allVecs _
    · intro T hT T' hT' hEq
      have hposT : countC α β T > 0 := by
        simp only [Lpos, List.mem_filter, decide_eq_true_eq] at hT; exact hT.2
      have hposT' : countC α β T' > 0 := by
        simp only [Lpos, List.mem_filter, decide_eq_true_eq] at hT'; exact hT'.2
      exact dual_closure_injection α β hposT hposT' hEq
    · intro T _
      have hC := countC_le_pow α β T
      have hdim_B : subsetCard (BVec α β T) ≤ dimSpan (outsideGens α β T) :=
        BVec_card_le_dim α β T
      have hdim_r : dimSpan (outsideGens α β T) ≤ r := dimSpan_le _
      have hTB : subsetCard T + subsetCard (BVec α β T) ≤ S := BVec_card_add_le α β T
      have hB_S : subsetCard (BVec α β T) ≤ S := by omega
      have hk_mono : k ^ subsetCard T ≤ k ^ (S - subsetCard (BVec α β T)) :=
        Nat.pow_le_pow_right hk (by omega)
      have h2_mono :
          2 ^ (r - dimSpan (outsideGens α β T)) ≤ 2 ^ (r - subsetCard (BVec α β T)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_eq :
          2 ^ S * 2 ^ (r - subsetCard (BVec α β T)) =
            2 ^ (S - subsetCard (BVec α β T)) * 2 ^ r := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1; omega
      calc 2 ^ S * (k ^ subsetCard T * countC α β T)
          ≤ 2 ^ S * (k ^ (S - subsetCard (BVec α β T)) * 2 ^ (r - dimSpan (outsideGens α β T))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hk_mono hC)
        _ ≤ 2 ^ S * (k ^ (S - subsetCard (BVec α β T)) * 2 ^ (r - subsetCard (BVec α β T))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2_mono)
        _ = k ^ (S - subsetCard (BVec α β T)) * (2 ^ S * 2 ^ (r - subsetCard (BVec α β T))) := by
            ac_rfl
        _ = k ^ (S - subsetCard (BVec α β T)) * (2 ^ (S - subsetCard (BVec α β T)) * 2 ^ r) := by
            rw [hpow_eq]
        _ = (2 ^ (S - subsetCard (BVec α β T)) * k ^ (S - subsetCard (BVec α β T))) * 2 ^ r := by
            ac_rfl
        _ = (2 * k) ^ (S - subsetCard (BVec α β T)) * 1 ^ subsetCard (BVec α β T) * 2 ^ r := by
            rw [Nat.mul_pow, Nat.one_pow, Nat.mul_one]
  calc (Lpos.map (fun T => 2 ^ S * (k ^ subsetCard T * countC α β T))).sum
      ≤ ((allVecs S).map (fun B => (2 * k) ^ (S - subsetCard B) * 1 ^ subsetCard B * 2 ^ r)).sum :=
        hinj
    _ = ((allVecs S).map (fun B => (2 * k) ^ (S - subsetCard B) * 1 ^ subsetCard B)).sum * 2 ^ r :=
        sum_map_mul_const _ _ _
    _ = (2 * k + 1) ^ S * 2 ^ r := by
        rw [sum_pow_card_allVecs S (2 * k) 1]

end ConditionalSurprise

#print axioms ConditionalSurprise.duality_perp_perp
#print axioms ConditionalSurprise.spanCard_eq_pow_dim
#print axioms ConditionalSurprise.perpCard_eq_pow
#print axioms ConditionalSurprise.avoidance_count_le
#print axioms ConditionalSurprise.covered_uT_bound
#print axioms ConditionalSurprise.BVec_card_le_dim
#print axioms ConditionalSurprise.dual_closure_injection
#print axioms ConditionalSurprise.dual_closure_sum_bound
#print axioms ConditionalSurprise.dual_closure_sum_cor
#print axioms ConditionalSurprise.dual_closure_weighted_bound
