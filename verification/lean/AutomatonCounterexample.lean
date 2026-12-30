/-!
# ConditionalSurpriseLean.AutomatonCounterexample

Formalization of the conditional-surprise counterexample core and finite refutation witness (Paper 2):
1. `canonical_filtration` (Lemma 1.1): Step-by-step queried set `T_s` of the simulator
   equals `⋃ { C ⊆ [S] : M_u(C) ∈ R_s }`, is independent of tie-breaking, and depends
   ONLY on `(R_0, ..., R_t, T_t, u_{T_t})` (independent of `u_{[S] \ T_t}`).
2. 4-bit symmetric gadget `g(a_0, a_1, b_0, b_1) = a_1 ⊕ b_1 ⊕ (a_0 ⊕ a_1)(b_0 ⊕ b_1)`:
   - `gadget_symm`
   - `gadget_balanced`
   - `gadget_bias_profile`
   - `gadget_two_3certs`
   - `stopping_time_violation_eighth`
3. `automaton_families_distinct` (Proposition 2.1(2)): For all `m ≥ 2` and any two
   distinct bijections `π, π' : Fin m → Fin m`, there exists an edge assignment
   `e : Fin m → Bool × Bool` that is a valid walk for `π` and not for `π'`.
4. `hamming7_all_5subsets_covered`, `hamming7_weight2_gt_pow4`, `hamming7_refutation_witness`:
   Explicit `[7, 4]` Hamming code finite refutation witness.
-/

namespace ConditionalSurprise.Automaton

/-! ## Section 0: Self-contained finite Boolean vectors `Vec p` -/

abbrev Vec (p : Nat) := Fin p → Bool

def vecZero {p : Nat} : Vec p := fun _ => false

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
    exact beq_iff_eq.mp (h i (List.mem_finRange i))
  · intro h i _
    subst h
    exact beq_self_eq_true _

instance instDecidableEqVec {p : Nat} : DecidableEq (Vec p) :=
  fun u v => decidable_of_iff (vecEq u v = true) (vecEq_iff u v)

theorem vecCons_eta {p : Nat} (v : Vec (p + 1)) : vecCons (v 0) (vecTail v) = v := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro _; rfl

def allVecs : (p : Nat) → List (Vec p)
  | 0 => [vecZero]
  | p + 1 => (allVecs p).map (vecCons false) ++ (allVecs p).map (vecCons true)

theorem allVecs_length (p : Nat) : (allVecs p).length = 2 ^ p := by
  induction p with
  | zero => rfl
  | succ p ih => simp [allVecs, ih, Nat.pow_succ, Nat.mul_two]

theorem mem_allVecs {p : Nat} (v : Vec p) : v ∈ allVecs p := by
  induction p with
  | zero =>
    have hv : v = vecZero := by funext i; exact Fin.elim0 i
    rw [hv]; simp [allVecs]
  | succ p ih =>
    rw [← vecCons_eta v]
    simp only [allVecs, List.mem_append, List.mem_map]
    cases hv0 : v 0 with
    | false => left; exact ⟨vecTail v, ih (vecTail v), rfl⟩
    | true => right; exact ⟨vecTail v, ih (vecTail v), rfl⟩

instance instDecidableForallVec {p : Nat} (P : Vec p → Prop) [DecidablePred P] :
    Decidable (∀ v : Vec p, P v) :=
  decidable_of_iff (∀ v ∈ allVecs p, P v)
    ⟨fun h v => h v (mem_allVecs v), fun h v _ => h v⟩

instance instDecidableExistsVec {p : Nat} (P : Vec p → Prop) [DecidablePred P] :
    Decidable (∃ v : Vec p, P v) :=
  decidable_of_iff (∃ v ∈ allVecs p, P v)
    ⟨fun ⟨v, _, hv⟩ => ⟨v, hv⟩, fun ⟨v, hv⟩ => ⟨v, mem_allVecs v, hv⟩⟩

def forallVecB : (p : Nat) → (Vec p → Bool) → Bool
  | 0, P => P vecZero
  | p + 1, P =>
      forallVecB p (fun v => P (vecCons false v)) &&
      forallVecB p (fun v => P (vecCons true v))

theorem forallVecB_iff {p : Nat} (P : Vec p → Bool) :
    forallVecB p P = true ↔ ∀ v : Vec p, P v = true := by
  induction p with
  | zero =>
    constructor
    · intro h v
      have hv : v = vecZero := by funext i; exact Fin.elim0 i
      rw [hv]; exact h
    · intro h; exact h vecZero
  | succ p ih =>
    simp only [forallVecB, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hf, ht⟩ v
      rw [← vecCons_eta v]
      cases v 0
      · exact hf (vecTail v)
      · exact ht (vecTail v)
    · intro h
      exact ⟨fun v => h (vecCons false v), fun v => h (vecCons true v)⟩

def sumVecs : (p : Nat) → (Vec p → Nat) → Nat
  | 0, f => f vecZero
  | p + 1, f =>
      sumVecs p (fun v => f (vecCons false v)) +
      sumVecs p (fun v => f (vecCons true v))

theorem sumVecs_eq_sum_map {p : Nat} (f : Vec p → Nat) :
    sumVecs p f = ((allVecs p).map f).sum := by
  induction p with
  | zero => simp [sumVecs, allVecs]
  | succ p ih =>
    simp [sumVecs, allVecs, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, ih]

def countVecs (p : Nat) (P : Vec p → Bool) : Nat :=
  sumVecs p (fun v => if P v then 1 else 0)

theorem filter_length_eq_sum_ite {α : Type} (l : List α) (P : α → Bool) :
    (l.filter P).length = (l.map (fun x => if P x then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases P x <;> simp [ih] <;> omega

theorem countVecs_eq_filter_length {p : Nat} (P : Vec p → Bool) :
    countVecs p P = ((allVecs p).filter P).length := by
  rw [countVecs, sumVecs_eq_sum_map, filter_length_eq_sum_ite]

def subsetCard {S : Nat} (T : Vec S) : Nat :=
  ((List.finRange S).filter T).length

def xorList (l : List Bool) : Bool := l.foldr xor false

/-! ## Section 1: Lemma 1.1 (`canonical_filtration`) -/

/-- A row vector in `F_2^{S(a+1)}` on coordinates `(c_i, V_{i,q})`. -/
structure RowVec (S a : Nat) where
  c : Fin S → Bool
  v : Fin S → Fin a → Bool

def rowZero {S a : Nat} : RowVec S a :=
  ⟨fun _ => false, fun _ _ => false⟩

def rowAdd {S a : Nat} (x y : RowVec S a) : RowVec S a :=
  ⟨fun i => xor (x.c i) (y.c i), fun i q => xor (x.v i q) (y.v i q)⟩

theorem rowVec_ext {S a : Nat} {x y : RowVec S a}
    (hc : x.c = y.c) (hv : x.v = y.v) : x = y := by
  cases x; cases y; cases hc; cases hv; rfl

theorem rowAdd_comm {S a : Nat} (x y : RowVec S a) : rowAdd x y = rowAdd y x := by
  apply rowVec_ext
  · funext i; exact Bool.xor_comm (x.c i) (y.c i)
  · funext i q; exact Bool.xor_comm (x.v i q) (y.v i q)

theorem rowAdd_assoc {S a : Nat} (x y z : RowVec S a) :
    rowAdd (rowAdd x y) z = rowAdd x (rowAdd y z) := by
  apply rowVec_ext
  · funext i; exact Bool.xor_assoc (x.c i) (y.c i) (z.c i)
  · funext i q; exact Bool.xor_assoc (x.v i q) (y.v i q) (z.v i q)

@[simp] theorem rowAdd_self {S a : Nat} (x : RowVec S a) : rowAdd x x = rowZero := by
  apply rowVec_ext
  · funext i; exact Bool.xor_self (x.c i)
  · funext i q; exact Bool.xor_self (x.v i q)

@[simp] theorem rowAdd_zero {S a : Nat} (x : RowVec S a) : rowAdd x rowZero = x := by
  apply rowVec_ext
  · funext i; exact Bool.xor_false (x.c i)
  · funext i q; exact Bool.xor_false (x.v i q)

@[simp] theorem zero_rowAdd {S a : Nat} (x : RowVec S a) : rowAdd rowZero x = x := by
  apply rowVec_ext
  · funext i; exact Bool.false_xor (x.c i)
  · funext i q; exact Bool.false_xor (x.v i q)

theorem rowAdd_cancel_left {S a : Nat} (x y : RowVec S a) :
    rowAdd x (rowAdd x y) = y := by
  rw [← rowAdd_assoc, rowAdd_self, zero_rowAdd]

/-- Mask vector `M_u(C)` in `F_2^{S(a+1)}`: `c_i = C_i`, `V_{i,q} = C_i ∧ u_{i,q}`. -/
def maskVec {S a : Nat} (u : Fin S → Fin a → Bool) (C : Vec S) : RowVec S a :=
  ⟨C, fun i q => C i && u i q⟩

theorem maskVec_eq_zero_iff {S a : Nat} (u : Fin S → Fin a → Bool) (C : Vec S) :
    maskVec u C = rowZero ↔ ∀ i : Fin S, C i = false := by
  constructor
  · intro h i
    have hc := congrArg RowVec.c h
    exact congrFun hc i
  · intro h
    apply rowVec_ext
    · funext i; exact h i
    · funext i q; simp [maskVec, rowZero, h i]

theorem maskVec_xor {S a : Nat} (u : Fin S → Fin a → Bool) (C₁ C₂ : Vec S) :
    rowAdd (maskVec u C₁) (maskVec u C₂) = maskVec u (fun i => xor (C₁ i) (C₂ i)) := by
  apply rowVec_ext
  · rfl
  · funext i q
    simp only [rowAdd, maskVec]
    cases C₁ i <;> cases C₂ i <;> cases u i q <;> rfl

theorem maskVec_congr_on_supp {S a : Nat} {u₁ u₂ : Fin S → Fin a → Bool} {T C : Vec S}
    (hCT : ∀ i : Fin S, C i = true → T i = true)
    (hu : ∀ i : Fin S, T i = true → u₁ i = u₂ i) :
    maskVec u₁ C = maskVec u₂ C := by
  apply rowVec_ext
  · rfl
  · funext i q
    simp only [maskVec]
    cases hCi : C i with
    | false => rfl
    | true =>
      have hTi := hCT i hCi
      rw [hu i hTi]

/-- Linear span over `F_2` in `RowVec S a`. -/
inductive RowSpan {S a : Nat} : List (RowVec S a) → RowVec S a → Prop where
  | nil : RowSpan [] rowZero
  | cons_skip {g : RowVec S a} {gs : List (RowVec S a)} {x : RowVec S a} :
      RowSpan gs x → RowSpan (g :: gs) x
  | cons_add {g : RowVec S a} {gs : List (RowVec S a)} {x : RowVec S a} :
      RowSpan gs x → RowSpan (g :: gs) (rowAdd g x)

theorem rowSpan_zero {S a : Nat} (gs : List (RowVec S a)) : RowSpan gs rowZero := by
  induction gs with
  | nil => exact RowSpan.nil
  | cons _ _ ih => exact RowSpan.cons_skip ih

theorem rowSpan_add {S a : Nat} {gs : List (RowVec S a)} {x y : RowVec S a}
    (hx : RowSpan gs x) (hy : RowSpan gs y) : RowSpan gs (rowAdd x y) := by
  induction gs generalizing x y with
  | nil =>
    cases hx; cases hy
    simpa using RowSpan.nil
  | cons g gs ih =>
    cases hx with
    | cons_skip hx' =>
      cases hy with
      | cons_skip hy' => exact RowSpan.cons_skip (ih hx' hy')
      | cons_add hy' =>
        rename_i y'
        have h := RowSpan.cons_add (g := g) (ih hx' hy')
        have heq : rowAdd g (rowAdd x y') = rowAdd x (rowAdd g y') := by
          rw [← rowAdd_assoc, rowAdd_comm g x, rowAdd_assoc]
        rwa [heq] at h
    | cons_add hx' =>
      cases hy with
      | cons_skip hy' =>
        have h := RowSpan.cons_add (g := g) (ih hx' hy')
        rwa [← rowAdd_assoc] at h
      | cons_add hy' =>
        rename_i x' y'
        have h := RowSpan.cons_skip (g := g) (ih hx' hy')
        have heq : rowAdd (rowAdd g x') (rowAdd g y') = rowAdd x' y' := by
          rw [rowAdd_assoc, ← rowAdd_assoc x' g y', rowAdd_comm x' g,
            rowAdd_assoc g x' y', rowAdd_cancel_left]
        rwa [← heq] at h

/-- Prefix generators `R_s = span{ℓ_0, ..., ℓ_{s-1}}` with `R_0 = {0}` and `R_{s+1} = R_s + span{ℓ_s}`. -/
def prefixRows {S a t : Nat} (ℓ : Fin t → RowVec S a) :
    (s : Nat) → s ≤ t → List (RowVec S a)
  | 0, _ => []
  | s + 1, hs => ℓ ⟨s, by omega⟩ :: prefixRows ℓ s (by omega)

theorem rowSpan_prefix_mono {S a t : Nat} (ℓ : Fin t → RowVec S a)
    {s₁ s₂ : Nat} (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ t) {x : RowVec S a}
    (hx : RowSpan (prefixRows ℓ s₁ (by omega)) x) :
    RowSpan (prefixRows ℓ s₂ h2) x := by
  induction s₂ with
  | zero =>
    have hs1 : s₁ = 0 := by omega
    subst hs1; exact hx
  | succ s₂ ih =>
    by_cases heq : s₁ = s₂ + 1
    · subst heq; exact hx
    · have hle : s₁ ≤ s₂ := by omega
      exact RowSpan.cons_skip (ih hle (by omega) hx)

/-- Any valid step-by-step simulator run `T_0 ⊆ T_1 ⊆ ... ⊆ T_t` for nested subspaces
    `R_s = R_{s-1} + span{ℓ_{s-1}}` (allowing arbitrary tie-breaking among dependent masks `A`). -/
def ValidSimRun {S a t : Nat} (ℓ : Fin t → RowVec S a) (u : Fin S → Fin a → Bool)
    (T : (s : Nat) → s ≤ t → Vec S) : Prop :=
  (∀ i : Fin S, T 0 (Nat.zero_le t) i = false) ∧
  ∀ (s : Nat) (hs : s < t),
    (∃ A : Vec S,
      (∃ w : RowVec S a,
        RowSpan (prefixRows ℓ s (by omega)) w ∧ ℓ ⟨s, hs⟩ = rowAdd w (maskVec u A)) ∧
      ∀ i : Fin S, T (s + 1) (by omega) i = (T s (by omega) i || A i)) ∨
    ((¬ ∃ A : Vec S, ∃ w : RowVec S a,
        RowSpan (prefixRows ℓ s (by omega)) w ∧ ℓ ⟨s, hs⟩ = rowAdd w (maskVec u A)) ∧
      ∀ i : Fin S, T (s + 1) (by omega) i = T s (by omega) i)

/-- Lemma 1.1 (Part 1): Every step `T_s` equals `⋃ { C ⊆ [S] : M_u(C) ∈ R_s }`. -/
theorem canonical_filtration_eq {S a t : Nat}
    {ℓ : Fin t → RowVec S a} {u : Fin S → Fin a → Bool}
    {T : (s : Nat) → s ≤ t → Vec S} (hrun : ValidSimRun ℓ u T) :
    ∀ (s : Nat) (hs : s ≤ t) (i : Fin S),
      T s hs i = true ↔ ∃ C : Vec S, C i = true ∧ RowSpan (prefixRows ℓ s hs) (maskVec u C) := by
  intro s
  induction s with
  | zero =>
    intro hs i
    rw [hrun.1 i]
    constructor
    · intro h; cases h
    · rintro ⟨C, hCi, hsp⟩
      generalize hM : maskVec u C = m at hsp
      cases hsp
      have h0 := (maskVec_eq_zero_iff u C).mp hM
      rw [h0 i] at hCi
      cases hCi
  | succ s ih =>
    intro hs i
    have hs_lt : s < t := by omega
    have hstep := hrun.2 s hs_lt
    constructor
    · intro hTi
      rcases hstep with ⟨A, ⟨w, hw_sp, hℓ_eq⟩, hT_upd⟩ | ⟨_, hT_eq⟩
      · rw [hT_upd i, Bool.or_eq_true] at hTi
        rcases hTi with hprev | hAi
        · rcases (ih (by omega) i).mp hprev with ⟨C, hCi, hC_sp⟩
          exact ⟨C, hCi, RowSpan.cons_skip hC_sp⟩
        · have hMA : maskVec u A = rowAdd (ℓ ⟨s, hs_lt⟩) w := by
            rw [hℓ_eq, rowAdd_comm w (maskVec u A), rowAdd_assoc, rowAdd_self, rowAdd_zero]
          exact ⟨A, hAi, hMA ▸ RowSpan.cons_add hw_sp⟩
      · rw [hT_eq i] at hTi
        rcases (ih (by omega) i).mp hTi with ⟨C, hCi, hC_sp⟩
        exact ⟨C, hCi, RowSpan.cons_skip hC_sp⟩
    · rintro ⟨C, hCi, hC_sp⟩
      generalize hM : maskVec u C = m at hC_sp
      cases hC_sp with
      | cons_skip hC_prev =>
        rw [← hM] at hC_prev
        have hprev := (ih (by omega) i).mpr ⟨C, hCi, hC_prev⟩
        rcases hstep with ⟨A, _, hT_upd⟩ | ⟨_, hT_eq⟩
        · rw [hT_upd i, hprev]; rfl
        · rw [hT_eq i, hprev]
      | @cons_add _ _ w hw_sp =>
        have hMC_eq : maskVec u C = rowAdd (ℓ ⟨s, hs_lt⟩) w := hM
        have hℓC : ℓ ⟨s, hs_lt⟩ = rowAdd w (maskVec u C) := by
          have h1 := congrArg (fun z => rowAdd z w) hMC_eq
          rw [rowAdd_assoc, rowAdd_self, rowAdd_zero, rowAdd_comm] at h1
          exact h1.symm
        rcases hstep with ⟨A, ⟨w', hw'_sp, hℓA⟩, hT_upd⟩ | ⟨hno, _⟩
        · -- Dependent branch with mask `A`: `M_u(C ⊕ A) = w + w' ∈ R_s`!
          have hCA_sp : RowSpan (prefixRows ℓ s (by omega))
              (maskVec u (fun j => xor (C j) (A j))) := by
            rw [← maskVec_xor]
            have heq : rowAdd (maskVec u C) (maskVec u A) = rowAdd w w' := by
              have hMA : maskVec u A = rowAdd (ℓ ⟨s, hs_lt⟩) w' := by
                rw [hℓA, rowAdd_comm w' (maskVec u A), rowAdd_assoc, rowAdd_self, rowAdd_zero]
              rw [hMC_eq, hMA, rowAdd_assoc, ← rowAdd_assoc w (ℓ ⟨s, hs_lt⟩) w',
                rowAdd_comm w (ℓ ⟨s, hs_lt⟩), rowAdd_assoc, rowAdd_cancel_left]
            rw [heq]
            exact rowSpan_add hw_sp hw'_sp
          rw [hT_upd i, Bool.or_eq_true]
          cases hAi : A i with
          | true => right; rfl
          | false =>
            left
            apply (ih (by omega) i).mpr
            exact ⟨fun j => xor (C j) (A j), by simp [hCi, hAi], hCA_sp⟩
        · exact False.elim (hno ⟨C, w, hw_sp, hℓC⟩)

/-- Lemma 1.1 (Part 2): Every mask in `R_s` is supported inside `T_t`, so `T_s` equals
    `⋃ { C ⊆ T_t : M_u(C) ∈ R_s }`. -/
theorem canonical_filtration_on_final {S a t : Nat}
    {ℓ : Fin t → RowVec S a} {u : Fin S → Fin a → Bool}
    {T : (s : Nat) → s ≤ t → Vec S} (hrun : ValidSimRun ℓ u T)
    (s : Nat) (hs : s ≤ t) (i : Fin S) :
    T s hs i = true ↔
      ∃ C : Vec S,
        (∀ j : Fin S, C j = true → T t (Nat.le_refl t) j = true) ∧
        C i = true ∧
        RowSpan (prefixRows ℓ s hs) (maskVec u C) := by
  rw [canonical_filtration_eq hrun s hs i]
  constructor
  · rintro ⟨C, hCi, hC_sp⟩
    refine ⟨C, ?_, hCi, hC_sp⟩
    intro j hCj
    exact (canonical_filtration_eq hrun t (Nat.le_refl t) j).mpr
      ⟨C, hCj, rowSpan_prefix_mono ℓ hs (Nat.le_refl t) hC_sp⟩
  · rintro ⟨C, _, hCi, hC_sp⟩
    exact ⟨C, hCi, hC_sp⟩

/-- Newly queried batch at step `s + 1`: `B_{s+1} = T_{s+1} \ T_s`. -/
def stepBatch {S t : Nat} (T : (s : Nat) → s ≤ t → Vec S) (s : Nat) (hs : s < t) : Vec S :=
  fun i => T (s + 1) (by omega) i && !(T s (by omega) i)

/-- Lemma 1.1 (Complete Canonical Filtration Theorem):
    (1) `T_s = ⋃ { C ⊆ [S] : M_u(C) ∈ R_s } = ⋃ { C ⊆ T_t : M_u(C) ∈ R_s }`;
    (2) `T_s` (and hence every step batch `T_{s+1} \ T_s`) depends ONLY on
        `(R_0, ..., R_t, T_t, u_{T_t})`, completely independent of `u_{[S] \ T_t}`
        and of tie-breaking among dependent masks. -/
theorem canonical_filtration {S a t : Nat}
    (ℓ : Fin t → RowVec S a) :
    (∀ (u : Fin S → Fin a → Bool) (T : (s : Nat) → s ≤ t → Vec S),
      ValidSimRun ℓ u T →
      ∀ (s : Nat) (hs : s ≤ t) (i : Fin S),
        T s hs i = true ↔ ∃ C : Vec S, C i = true ∧ RowSpan (prefixRows ℓ s hs) (maskVec u C)) ∧
    (∀ (u₁ u₂ : Fin S → Fin a → Bool)
       (T₁ T₂ : (s : Nat) → s ≤ t → Vec S),
      ValidSimRun ℓ u₁ T₁ →
      ValidSimRun ℓ u₂ T₂ →
      T₁ t (Nat.le_refl t) = T₂ t (Nat.le_refl t) →
      (∀ i : Fin S, T₁ t (Nat.le_refl t) i = true → u₁ i = u₂ i) →
      (∀ (s : Nat) (hs : s ≤ t), T₁ s hs = T₂ s hs) ∧
      (∀ (s : Nat) (hs : s < t), stepBatch T₁ s hs = stepBatch T₂ s hs)) := by
  refine ⟨fun u T hrun => canonical_filtration_eq hrun, ?_⟩
  intro u₁ u₂ T₁ T₂ hrun₁ hrun₂ hfinal hu_eq
  have hT_eq : ∀ (s : Nat) (hs : s ≤ t), T₁ s hs = T₂ s hs := by
    intro s hs
    funext i
    have hiff : T₁ s hs i = true ↔ T₂ s hs i = true := by
      rw [canonical_filtration_on_final hrun₁ s hs i,
          canonical_filtration_on_final hrun₂ s hs i]
      constructor
      · rintro ⟨C, hCT, hCi, hC_sp⟩
        refine ⟨C, fun j hCj => hfinal ▸ hCT j hCj, hCi, ?_⟩
        rwa [← maskVec_congr_on_supp hCT hu_eq]
      · rintro ⟨C, hCT, hCi, hC_sp⟩
        have hCT₁ : ∀ j : Fin S, C j = true → T₁ t (Nat.le_refl t) j = true :=
          fun j hCj => hfinal.symm ▸ hCT j hCj
        refine ⟨C, hCT₁, hCi, ?_⟩
        rwa [maskVec_congr_on_supp hCT₁ hu_eq]
    cases h1 : T₁ s hs i <;> cases h2 : T₂ s hs i <;> simp_all
  refine ⟨hT_eq, ?_⟩
  intro s hs
  funext i
  simp [stepBatch, hT_eq (s + 1) (by omega), hT_eq s (by omega)]

/-! ## Section 2: The 4-Bit Symmetric Gadget `g(a_0, a_1, b_0, b_1)` -/

/-- `g(a_0, a_1, b_0, b_1) = a_1 ⊕ b_1 ⊕ (a_0 ⊕ a_1)(b_0 ⊕ b_1)` on `Vec 4`
    with index `0 = a_0, 1 = a_1, 2 = b_0, 3 = b_1`. -/
def gadget (z : Vec 4) : Bool :=
  xor (xor (z 1) (z 3)) (xor (z 0) (z 1) && xor (z 2) (z 3))

def swapGadget (z : Vec 4) : Vec 4
  | ⟨0, _⟩ => z 2
  | ⟨1, _⟩ => z 3
  | ⟨2, _⟩ => z 0
  | ⟨3, _⟩ => z 1

theorem gadget_symm : ∀ z : Vec 4, gadget (swapGadget z) = gadget z := by
  decide

theorem gadget_balanced :
    ((allVecs 4).filter (fun z => gadget z)).length = 8 ∧ (allVecs 4).length = 16 := by
  decide

def agreeOn (L z z' : Vec 4) : Bool :=
  (List.finRange 4).all (fun i => !L i || (z' i == z i))

def trueExtCount (L z : Vec 4) : Nat :=
  ((allVecs 4).filter (fun z' => agreeOn L z z' && gadget z')).length

def isCert (L z : Vec 4) : Bool :=
  (allVecs 4).all (fun z' => !agreeOn L z z' || (gadget z' == gadget z))

/-- Exact conditional bias profile on ALL subsets `L ⊆ Fin 4` of sizes 0, 1, 2, 3:
    - `|L| = 0`: 8 of 16 (`trueExtCount = 8`, balanced)
    - `|L| = 1`: 4 of 8 (`trueExtCount = 4`, balanced)
    - `|L| = 2`: balanced (`trueExtCount = 2`) if `L = {a_0, a_1}` or `{b_0, b_1}`,
                 else exact 3:1 (`trueExtCount = 1` or `3`)
    - `|L| = 3`: constant (`trueExtCount = 0` or `2`) iff valid certificate (`isCert L z = true`),
                 else balanced (`trueExtCount = 1`)! -/
theorem gadget_bias_profile :
    ∀ L : Vec 4, ∀ z : Vec 4,
      (subsetCard L = 0 → trueExtCount L z = 8) ∧
      (subsetCard L = 1 → trueExtCount L z = 4) ∧
      (subsetCard L = 2 →
        if (L 0 && L 1) || (L 2 && L 3) then trueExtCount L z = 2
        else trueExtCount L z = 1 ∨ trueExtCount L z = 3) ∧
      (subsetCard L = 3 →
        if isCert L z then (trueExtCount L z = 0 ∨ trueExtCount L z = 2)
        else trueExtCount L z = 1) := by
  decide

/-- The four 3-element subsets indexed by automaton edge type `(inBit → outBit)`:
    - `(0 → 0)`: `{a_0, a_1, b_1}` (omits `b_0 = 2`)
    - `(0 → 1)`: `{a_0, a_1, b_0}` (omits `b_1 = 3`)
    - `(1 → 0)`: `{a_1, b_0, b_1}` (omits `a_0 = 0`)
    - `(1 → 1)`: `{a_0, b_0, b_1}` (omits `a_1 = 1`). -/
def certOfType (inBit outBit : Bool) : Vec 4 :=
  match inBit, outBit with
  | false, false => fun i => decide (i.val ≠ 2)
  | false, true  => fun i => decide (i.val ≠ 3)
  | true,  false => fun i => decide (i.val ≠ 0)
  | true,  true  => fun i => decide (i.val ≠ 1)

def certType (L : Vec 4) : Option (Bool × Bool) :=
  if L = certOfType false false then some (false, false)
  else if L = certOfType false true then some (false, true)
  else if L = certOfType true false then some (true, false)
  else if L = certOfType true true then some (true, true)
  else none

/-- Every `z ∈ {0, 1}^4` has exactly two 3-certificates:
    one of Type `(0 → a_0 ⊕ a_1)` and one of Type `(1 → b_0 ⊕ b_1)`. -/
theorem gadget_two_3certs :
    ∀ z : Vec 4,
      ((allVecs 4).filter (fun L => subsetCard L == 3 && isCert L z)).length = 2 ∧
      certOfType false (xor (z 0) (z 1)) ≠ certOfType true (xor (z 2) (z 3)) ∧
      (∀ L : Vec 4, subsetCard L = 3 →
        (isCert L z = true ↔
          L = certOfType false (xor (z 0) (z 1)) ∨ L = certOfType true (xor (z 2) (z 3)))) := by
  decide

/-- Semantic stopping-time violation predicate for a pair `(z_1, z_2)` and touched bit `x ∈ Fin 4`:
    there exists state `s ∈ Bool` such that BOTH 3-certificates of `z_1` have output bit `s`,
    while the unique Type-`(s → *)` 3-certificate of `z_2` omits `x`. -/
def violPair (x : Fin 4) (z₁ z₂ : Vec 4) : Prop :=
  ∃ s : Bool,
    (∀ L : Vec 4, subsetCard L = 3 → isCert L z₁ = true →
      ∃ inB : Bool, certType L = some (inB, s)) ∧
    (∃ L : Vec 4, subsetCard L = 3 ∧ isCert L z₂ = true ∧ L x = false ∧
      ∃ outB : Bool, certType L = some (s, outB)) ∧
    (∀ L : Vec 4, subsetCard L = 3 → isCert L z₂ = true →
      (∃ outB : Bool, certType L = some (s, outB)) → L x = false)

def violPairFast (x : Fin 4) (z₁ z₂ : Vec 4) : Bool :=
  let s1a := xor (z₁ 0) (z₁ 1)
  let s1b := xor (z₁ 2) (z₁ 3)
  (s1a == s1b) &&
    !(certOfType s1a (if s1a then xor (z₂ 2) (z₂ 3) else xor (z₂ 0) (z₂ 1)) x)

theorem certType_certOfType (inB outB : Bool) :
    certType (certOfType inB outB) = some (inB, outB) := by
  revert inB outB; decide

theorem isCert_certOfType_iff :
    ∀ (inB outB : Bool) (z : Vec 4),
      isCert (certOfType inB outB) z = true ↔
        (if inB then xor (z 2) (z 3) else xor (z 0) (z 1)) = outB := by
  decide

theorem certCard_certOfType :
    ∀ (inB outB : Bool), subsetCard (certOfType inB outB) = 3 := by
  decide

theorem violPair_iff_fast (x : Fin 4) (z₁ z₂ : Vec 4) :
    violPair x z₁ z₂ ↔ violPairFast x z₁ z₂ = true := by
  have h2c1 := (gadget_two_3certs z₁).2.2
  have h2c2 := (gadget_two_3certs z₂).2.2
  constructor
  · rintro ⟨s, h1, ⟨L₂, hL2_card, hL2_cert, hL2_x, outB, hL2_type⟩, _⟩
    have hc0 : isCert (certOfType false (xor (z₁ 0) (z₁ 1))) z₁ = true :=
      (isCert_certOfType_iff false _ z₁).mpr rfl
    have hc1 : isCert (certOfType true (xor (z₁ 2) (z₁ 3))) z₁ = true :=
      (isCert_certOfType_iff true _ z₁).mpr rfl
    rcases h1 _ (certCard_certOfType false _) hc0 with ⟨_, ht0⟩
    rcases h1 _ (certCard_certOfType true _) hc1 with ⟨_, ht1⟩
    rw [certType_certOfType] at ht0 ht1
    injection ht0 with ht0'
    injection ht1 with ht1'
    have hs0 : xor (z₁ 0) (z₁ 1) = s := congrArg Prod.snd ht0'
    have hs1 : xor (z₁ 2) (z₁ 3) = s := congrArg Prod.snd ht1'
    have hL2_cases := (h2c2 L₂ hL2_card).mp hL2_cert
    unfold violPairFast
    dsimp only
    rw [hs0, hs1]
    simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_true']
    rcases hL2_cases with rfl | rfl
    · rw [certType_certOfType] at hL2_type
      injection hL2_type with hpair
      have hsf : false = s := congrArg Prod.fst hpair
      subst hsf
      simpa using hL2_x
    · rw [certType_certOfType] at hL2_type
      injection hL2_type with hpair
      have hst : true = s := congrArg Prod.fst hpair
      subst hst
      simpa using hL2_x
  · intro hfast
    unfold violPairFast at hfast
    dsimp only at hfast
    rw [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hfast
    rcases hfast with ⟨hs_eq, homit⟩
    let s := xor (z₁ 0) (z₁ 1)
    have hs1 : xor (z₁ 2) (z₁ 3) = s := hs_eq.symm
    refine ⟨s, ?_, ?_, ?_⟩
    · intro L hcard hcert
      rcases (h2c1 L hcard).mp hcert with rfl | rfl
      · exact ⟨false, certType_certOfType false s⟩
      · exact ⟨true, by rw [hs1]; exact certType_certOfType true s⟩
    · let out2 := if s then xor (z₂ 2) (z₂ 3) else xor (z₂ 0) (z₂ 1)
      refine ⟨certOfType s out2, certCard_certOfType s out2, ?_, homit, out2,
        certType_certOfType s out2⟩
      exact (isCert_certOfType_iff s out2 z₂).mpr rfl
    · intro L hcard hcert ⟨outB, htype⟩
      rcases (h2c2 L hcard).mp hcert with rfl | rfl
      · rw [certType_certOfType] at htype
        injection htype with hpair
        have hsf : s = false := (congrArg Prod.fst hpair).symm
        simpa [s, hsf] using homit
      · rw [certType_certOfType] at htype
        injection htype with hpair
        have hst : s = true := (congrArg Prod.fst hpair).symm
        simpa [s, hst] using homit

instance instDecidableViolPair (x : Fin 4) (z₁ z₂ : Vec 4) : Decidable (violPair x z₁ z₂) :=
  decidable_of_iff (violPairFast x z₁ z₂ = true) (violPair_iff_fast x z₁ z₂).symm

def allPairs4 : List (Vec 4 × Vec 4) :=
  (allVecs 4).flatMap (fun z₁ => (allVecs 4).map (fun z₂ => (z₁, z₂)))

theorem allPairs4_length : allPairs4.length = 256 := by
  have h1 : ∀ (l₁ : List (Vec 4)) (l₂ : List (Vec 4)),
      (l₁.flatMap (fun z₁ => l₂.map (fun z₂ => (z₁, z₂)))).length = l₁.length * l₂.length := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  unfold allPairs4
  rw [h1, allVecs_length 4]

theorem allPairs4_filter_length (P : Vec 4 → Vec 4 → Bool) :
    (allPairs4.filter (fun p => P p.1 p.2)).length =
      sumVecs 4 (fun z₁ => countVecs 4 (fun z₂ => P z₁ z₂)) := by
  have hrow : ∀ (a : Vec 4) (l₂ : List (Vec 4)),
      ((l₂.map (fun z₂ => (a, z₂))).filter (fun p => P p.1 p.2)).length =
        (l₂.filter (fun z₂ => P a z₂)).length := by
    intro a l₂
    induction l₂ with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.filter_cons]
      cases P a b <;> simp [ih]
  have hflat : ∀ (l₁ : List (Vec 4)) (l₂ : List (Vec 4)),
      ((l₁.flatMap (fun z₁ => l₂.map (fun z₂ => (z₁, z₂)))).filter (fun p => P p.1 p.2)).length =
        (l₁.map (fun z₁ => (l₂.filter (fun z₂ => P z₁ z₂)).length)).sum := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
        List.sum_cons, ih, hrow]
  unfold allPairs4
  rw [hflat, sumVecs_eq_sum_map]
  congr 1
  apply List.map_congr_left
  intro z₁ _
  exact (countVecs_eq_filter_length (fun z₂ => P z₁ z₂)).symm

/-- Stopping-time violation count: for EVERY `x ∈ Fin 4`, out of all `2^8 = 256` pairs
    `(z₁, z₂)`, **exactly 32** (`= 256 / 8`) satisfy `violPair x z₁ z₂`! -/
theorem stopping_time_violation_eighth :
    allPairs4.length = 256 ∧
    ∀ x : Fin 4,
      (allPairs4.filter (fun p => decide (violPair x p.1 p.2))).length = 32 := by
  have hfast : ∀ x : Fin 4, sumVecs 4 (fun z₁ => countVecs 4 (fun z₂ => violPairFast x z₁ z₂)) = 32 := by
    decide
  refine ⟨allPairs4_length, ?_⟩
  intro x
  have hcongr :
      allPairs4.filter (fun p => decide (violPair x p.1 p.2)) =
        allPairs4.filter (fun p => violPairFast x p.1 p.2) := by
    apply List.filter_congr
    intro p _
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact violPair_iff_fast x p.1 p.2
  rw [hcongr, allPairs4_filter_length]
  exact hfast x

/-! ## Section 3: Proposition 2.1(2) (`automaton_families_distinct`) -/

def IsBijection {m : Nat} (π : Fin m → Fin m) : Prop :=
  (∀ i j : Fin m, π i = π j → i = j) ∧ (∀ y : Fin m, ∃ x : Fin m, π x = y)

/-- Edge assignment `e : Fin m → Bool × Bool` is a valid walk for `π` iff
    `(e (π 0)).1 = false` and `∀ r, r + 1 < m → (e (π (r + 1))).1 = (e (π r)).2`. -/
def ValidWalk {m : Nat} (hm : m ≥ 2) (π : Fin m → Fin m) (e : Fin m → Bool × Bool) : Prop :=
  (e (π ⟨0, by omega⟩)).1 = false ∧
  ∀ (r : Nat) (hr : r + 1 < m),
    (e (π ⟨r + 1, hr⟩)).1 = (e (π ⟨r, by omega⟩)).2

def firstDiffAux {m : Nat} (π π' : Fin m → Fin m) : (k : Nat) → k ≤ m → Option (Fin m)
  | 0, _ => none
  | k + 1, hk =>
    match firstDiffAux π π' k (by omega) with
    | some r => some r
    | none => if π ⟨k, by omega⟩ = π' ⟨k, by omega⟩ then none else some ⟨k, by omega⟩

theorem firstDiffAux_some {m : Nat} (π π' : Fin m → Fin m) :
    ∀ (k : Nat) (hk : k ≤ m) (r : Fin m),
      firstDiffAux π π' k hk = some r →
      r.val < k ∧ π r ≠ π' r ∧ ∀ j : Fin m, j.val < r.val → π j = π' j := by
  intro k
  induction k with
  | zero => intro _ _ h; simp [firstDiffAux] at h
  | succ k ih =>
    intro hk r h
    unfold firstDiffAux at h
    cases hprev : firstDiffAux π π' k (by omega) with
    | some r₀ =>
      rw [hprev] at h
      dsimp only at h
      injection h with hEq
      subst hEq
      rcases ih (by omega) r₀ hprev with ⟨hlt, hne, hmin⟩
      exact ⟨by omega, hne, hmin⟩
    | none =>
      rw [hprev] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hne
        injection h with hEq
        subst hEq
        refine ⟨by simp, hne, ?_⟩
        -- Need: `firstDiffAux π π' k _ = none` implies `∀ j, j.val < k → π j = π' j`.
        have hnone : ∀ (n : Nat) (hn : n ≤ m),
            firstDiffAux π π' n hn = none → ∀ j : Fin m, j.val < n → π j = π' j := by
          intro n
          induction n with
          | zero => intro _ _ j hj; omega
          | succ n ihn =>
            intro hn h0 j hj
            unfold firstDiffAux at h0
            cases hp : firstDiffAux π π' n (by omega) with
            | some _ => rw [hp] at h0; cases h0
            | none =>
              rw [hp] at h0; dsimp only at h0
              split at h0
              · rename_i heqn
                by_cases hjn : j.val < n
                · exact ihn (by omega) hp j hjn
                · have hjeq : j = ⟨n, by omega⟩ := by
                    apply Fin.ext
                    show j.val = n
                    omega
                  rw [hjeq]; exact heqn
              · cases h0
        intro j hj
        exact hnone k (by omega) hprev j hj

theorem exists_first_diff {m : Nat} {π π' : Fin m → Fin m} (hne : π ≠ π') :
    ∃ r : Fin m, π r ≠ π' r ∧ ∀ j : Fin m, j.val < r.val → π j = π' j := by
  cases h : firstDiffAux π π' m (Nat.le_refl m) with
  | some r =>
    rcases firstDiffAux_some π π' m (Nat.le_refl m) r h with ⟨_, hne_r, hmin⟩
    exact ⟨r, hne_r, hmin⟩
  | none =>
    have hnone : ∀ (n : Nat) (hn : n ≤ m),
        firstDiffAux π π' n hn = none → ∀ j : Fin m, j.val < n → π j = π' j := by
      intro n
      induction n with
      | zero => intro _ _ j hj; omega
      | succ n ihn =>
        intro hn h0 j hj
        unfold firstDiffAux at h0
        cases hp : firstDiffAux π π' n (by omega) with
        | some _ => rw [hp] at h0; cases h0
        | none =>
          rw [hp] at h0; dsimp only at h0
          split at h0
          · rename_i heqn
            by_cases hjn : j.val < n
            · exact ihn (by omega) hp j hjn
            · have hjeq : j = ⟨n, by omega⟩ := by
                apply Fin.ext
                show j.val = n
                omega
              rw [hjeq]; exact heqn
          · cases h0
    apply False.elim (hne _)
    funext j
    exact hnone m (Nat.le_refl m) h j j.isLt

/-- Proposition 2.1(2) (Injective form): For all `m ≥ 2` and any distinct `π, π'` with `π`
    injective, there exists an edge assignment valid for `π` and invalid for `π'`. -/
theorem automaton_families_distinct_of_inj {m : Nat} (hm : m ≥ 2)
    {π π' : Fin m → Fin m} (hπ : ∀ i j : Fin m, π i = π j → i = j) (hne : π ≠ π') :
    ∃ e : Fin m → Bool × Bool, ValidWalk hm π e ∧ ¬ ValidWalk hm π' e := by
  rcases exists_first_diff hne with ⟨r, hr_ne, hr_min⟩
  cases hr_val : r.val with
  | zero =>
    have hr0 : r = ⟨0, by omega⟩ := Fin.ext hr_val
    have hr_ne0 : π ⟨0, by omega⟩ ≠ π' ⟨0, by omega⟩ := hr0 ▸ hr_ne
    let e : Fin m → Bool × Bool :=
      fun x => if x = π ⟨0, by omega⟩ then (false, true) else (true, true)
    refine ⟨e, ⟨?_, ?_⟩, ?_⟩
    · simp [e]
    · intro j hj
      have hne0 : π ⟨j + 1, hj⟩ ≠ π ⟨0, by omega⟩ := by
        intro heq
        have hval : j + 1 = 0 := congrArg Fin.val (hπ _ _ heq)
        omega
      have he1 : (e (π ⟨j + 1, hj⟩)).1 = true := by simp [e, hne0]
      have he2 : (e (π ⟨j, by omega⟩)).2 = true := by
        simp only [e]; split <;> rfl
      rw [he1, he2]
    · intro hwalk'
      have h0' := hwalk'.1
      have hne' : π' ⟨0, by omega⟩ ≠ π ⟨0, by omega⟩ := fun h => hr_ne0 h.symm
      simp [e, hne'] at h0'
  | succ r' =>
    have hr_lt : r' + 1 < m := hr_val ▸ r.isLt
    have hr_eq : r = ⟨r' + 1, hr_lt⟩ := Fin.ext hr_val
    have hprev_eq : π ⟨r', by omega⟩ = π' ⟨r', by omega⟩ :=
      hr_min ⟨r', by omega⟩ (by simp [hr_val])
    have hr_ne' : π ⟨r' + 1, hr_lt⟩ ≠ π' ⟨r' + 1, hr_lt⟩ := hr_eq ▸ hr_ne
    let e : Fin m → Bool × Bool := fun x =>
      if x = π ⟨r', by omega⟩ then (false, true)
      else if x = π ⟨r' + 1, hr_lt⟩ then (true, false)
      else (false, false)
    refine ⟨e, ⟨?_, ?_⟩, ?_⟩
    · -- `(e (π 0)).1 = false`
      have hne_r : π ⟨0, by omega⟩ ≠ π ⟨r' + 1, hr_lt⟩ := by
        intro heq
        have hval : 0 = r' + 1 := congrArg Fin.val (hπ _ _ heq)
        omega
      simp only [e, hne_r, ite_false]
      split <;> rfl
    · -- `∀ j, j + 1 < m → (e (π (j + 1))).1 = (e (π j)).2`
      intro j hj
      by_cases hjr : j = r'
      · subst hjr
        have hne_step : π ⟨j + 1, hj⟩ ≠ π ⟨j, by omega⟩ := by
          intro heq
          have hval : j + 1 = j := congrArg Fin.val (hπ _ _ heq)
          omega
        simp [e, hne_step]
      · have hne_j : π ⟨j, by omega⟩ ≠ π ⟨r', by omega⟩ := by
          intro heq
          have hval : j = r' := congrArg Fin.val (hπ _ _ heq)
          omega
        have hne_j1 : π ⟨j + 1, hj⟩ ≠ π ⟨r' + 1, hr_lt⟩ := by
          intro heq
          have hval : j + 1 = r' + 1 := congrArg Fin.val (hπ _ _ heq)
          omega
        have hlhs : (e (π ⟨j + 1, hj⟩)).1 = false := by
          simp only [e, hne_j1, ite_false]
          split <;> rfl
        have hrhs : (e (π ⟨j, by omega⟩)).2 = false := by
          simp only [e, hne_j, ite_false]
          split <;> rfl
        rw [hlhs, hrhs]
    · -- Not a valid walk for `π'`: at step `r'`, `(e (π' (r' + 1))).1 = false ≠ true = (e (π' r')).2`
      intro hwalk'
      have hstep := hwalk'.2 r' hr_lt
      have hrhs : (e (π' ⟨r', by omega⟩)).2 = true := by
        rw [← hprev_eq]; simp [e]
      have hne_r' : π' ⟨r' + 1, hr_lt⟩ ≠ π ⟨r' + 1, hr_lt⟩ := fun h => hr_ne' h.symm
      have hlhs : (e (π' ⟨r' + 1, hr_lt⟩)).1 = false := by
        simp only [e, hne_r', ite_false]
        split <;> rfl
      rw [hlhs, hrhs] at hstep
      cases hstep

/-- Proposition 2.1(2): For ALL `m ≥ 2` and ANY two distinct bijections `π, π' : Fin m → Fin m`,
    their automaton walk families are distinct. -/
theorem automaton_families_distinct {m : Nat} (hm : m ≥ 2)
    (π π' : Fin m → Fin m) (hπ : IsBijection π) (_hπ' : IsBijection π') (hne : π ≠ π') :
    ∃ e : Fin m → Bool × Bool, ValidWalk hm π e ∧ ¬ ValidWalk hm π' e :=
  automaton_families_distinct_of_inj hm hπ.1 hne

/-! ## Section 4: Finite Refutation Witness -- `[7, 4]` Hamming Code -/

/-- Explicit `3 × 7` parity-check matrix of the `[7, 4]` Hamming code:
    column `j` is the 3-bit binary representation of `j + 1 ∈ {1, ..., 7}`. -/
def hamming7H (row : Fin 3) (col : Fin 7) : Bool :=
  match row.val with
  | 0 => ((col.val + 1) / 4) % 2 == 1
  | 1 => ((col.val + 1) / 2) % 2 == 1
  | _ => (col.val + 1) % 2 == 1

def isHamming7Codeword (c : Vec 7) : Bool :=
  (List.finRange 3).all (fun r =>
    xorList ((List.finRange 7).map (fun j => hamming7H r j && c j)) == false)

/-- Explicit 4 generator rows of the `[7, 4]` Hamming code. -/
def hamming7Gen (k : Fin 4) (j : Fin 7) : Bool :=
  match k.val, j.val with
  | 0, 0 | 0, 1 | 0, 2 => true
  | 1, 0 | 1, 3 | 1, 4 => true
  | 2, 1 | 2, 3 | 2, 5 => true
  | 3, 0 | 3, 1 | 3, 3 | 3, 6 => true
  | _, _ => false

def hamming7Encode (m : Vec 4) : Vec 7 :=
  fun j => xorList ((List.finRange 4).map (fun k => m k && hamming7Gen k j))

def hamming7Codewords : List (Vec 7) :=
  (allVecs 4).map hamming7Encode

theorem hamming7_codewords_iff :
    ∀ c : Vec 7, isHamming7Codeword c = true ↔ c ∈ hamming7Codewords := by
  have h : forallVecB 7 (fun c => decide (isHamming7Codeword c = true ↔ c ∈ hamming7Codewords)) = true := by
    decide
  intro c
  exact decide_eq_true_eq.mp ((forallVecB_iff _).mp h c)

theorem hamming7_codeword_count :
    ((allVecs 7).filter isHamming7Codeword).length = 16 := by
  rw [← countVecs_eq_filter_length]
  decide

theorem hamming7_all_5subsets_covered_aux :
    ∀ T : Vec 7, subsetCard T = 5 → ∀ i : Fin 7, T i = true →
      ∃ c ∈ hamming7Codewords, (∀ j : Fin 7, c j = true → T j = true) ∧ c i = true := by
  have h : forallVecB 7 (fun T =>
      !(subsetCard T == 5) ||
        (List.finRange 7).all (fun i =>
          !(T i) || hamming7Codewords.any (fun c =>
            (List.finRange 7).all (fun j => !(c j) || T j) && c i))) = true := by
    decide
  intro T hT i hi
  have hT' := (forallVecB_iff _).mp h T
  simp only [Bool.or_eq_true, Bool.not_eq_true', hT, beq_self_eq_true, Bool.true_eq_false,
    false_or, List.all_eq_true, List.any_eq_true, Bool.and_eq_true] at hT'
  have hi' := hT' i (List.mem_finRange i)
  rcases hi' with hfalse | ⟨c, hc_mem, hsupp, hci⟩
  · rw [hi] at hfalse; cases hfalse
  · refine ⟨c, hc_mem, ?_, hci⟩
    intro j hcj
    rcases hsupp j (List.mem_finRange j) with hcjf | hTj
    · rw [hcj] at hcjf; cases hcjf
    · exact hTj

/-- Every 5-element subset `T ⊆ Fin 7` is covered by codewords of the `[7, 4]` Hamming code
    supported inside `T`. -/
theorem hamming7_all_5subsets_covered :
    ∀ T : Vec 7, subsetCard T = 5 → ∀ i : Fin 7, T i = true →
      ∃ c : Vec 7, isHamming7Codeword c = true ∧
        (∀ j : Fin 7, c j = true → T j = true) ∧ c i = true := by
  intro T hT i hi
  rcases hamming7_all_5subsets_covered_aux T hT i hi with ⟨c, hc_mem, hsupp, hci⟩
  exact ⟨c, (hamming7_codewords_iff c).mpr hc_mem, hsupp, hci⟩

/-- There are `21 > 16 = 2^4` weight-2 strings in `Fin 7 → Bool`. -/
theorem hamming7_weight2_gt_pow4 :
    ((allVecs 7).filter (fun u => subsetCard u == 2)).length = 21 ∧
    ((allVecs 7).filter (fun u => subsetCard u == 2)).length > 2 ^ 4 := by
  have hcnt : ((allVecs 7).filter (fun u => subsetCard u == 2)).length = 21 := by
    rw [← countVecs_eq_filter_length]
    decide
  exact ⟨hcnt, by omega⟩

def weight2Strings7 : List (Vec 7) :=
  (allVecs 7).filter (fun u => subsetCard u == 2)

theorem subsetCard_compl_of_eq2 (u : Vec 7) (hu : subsetCard u = 2) :
    subsetCard (fun i => !u i) = 5 := by
  have h : forallVecB 7 (fun v => !(subsetCard v == 2) || (subsetCard (fun i => !v i) == 5)) = true := by
    decide
  have hv := (forallVecB_iff _).mp h u
  simp [hu] at hv
  exact hv

theorem hamming7_weight2_unique (u u' : Vec 7) (hu : subsetCard u = 2) (hu' : subsetCard u' = 2)
    (hagree : ∀ i : Fin 7, u i = false → u' i = false) : u' = u := by
  have hsub : ∀ i : Fin 7, u' i = true → u i = true := by
    intro i hu'i
    cases hui : u i with
    | true => rfl
    | false =>
      have := hagree i hui
      rw [hu'i] at this
      cases this
  have hle_filter : ∀ (l : List (Fin 7)),
      (l.filter u').length ≤ (l.filter u).length ∧
      ((l.filter u').length = (l.filter u).length → ∀ i ∈ l, u' i = u i) := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      cases hua : u a with
      | false =>
        have hu'a : u' a = false := hagree a hua
        simp only [List.filter_cons, hua, hu'a, Bool.false_eq_true, ite_false]
        refine ⟨ih.1, ?_⟩
        intro heq i hi
        simp only [List.mem_cons] at hi
        rcases hi with rfl | hmem
        · rw [hu'a, hua]
        · exact ih.2 heq i hmem
      | true =>
        cases hu'a : u' a with
        | true =>
          simp only [List.filter_cons, hua, hu'a, ite_true, List.length_cons]
          refine ⟨Nat.succ_le_succ ih.1, ?_⟩
          intro heq i hi
          simp only [List.mem_cons] at hi
          rcases hi with rfl | hmem
          · rw [hu'a, hua]
          · exact ih.2 (by omega) i hmem
        | false =>
          simp only [List.filter_cons, hua, hu'a, ite_true, Bool.false_eq_true, ite_false,
            List.length_cons]
          refine ⟨Nat.le_succ_of_le ih.1, ?_⟩
          intro heq
          omega
  have hfin := hle_filter (List.finRange 7)
  have heq : ((List.finRange 7).filter u').length = ((List.finRange 7).filter u).length := by
    show subsetCard u' = subsetCard u
    rw [hu, hu']
  funext i
  exact hfin.2 heq i (List.mem_finRange i)

/-- Complete finite refutation witness (`S = 7, a = 1, t = 4`):
    every weight-2 string `u ∈ Vec 7` has zero-set `T(u)` of size 5, `T(u)` is covered by
    `[7, 4]` Hamming codewords supported on `T(u)`, and `u` is uniquely determined among the
    `21 > 2^4` weight-2 strings by its zero-set `u_{T(u)} = 0^5` (giving `J_1(u, T) = log_2 21 > 4`). -/
theorem hamming7_refutation_witness :
    weight2Strings7.length = 21 ∧
    weight2Strings7.length > 2 ^ 4 ∧
    (∀ u : Vec 7, subsetCard u = 2 →
      let T : Vec 7 := fun i => !u i
      subsetCard T = 5 ∧
      (∀ i : Fin 7, T i = true →
        ∃ c : Vec 7, isHamming7Codeword c = true ∧
          (∀ j : Fin 7, c j = true → T j = true) ∧ c i = true) ∧
      (∀ u' : Vec 7, subsetCard u' = 2 →
        (∀ i : Fin 7, T i = true → u' i = u i) → u' = u)) := by
  refine ⟨hamming7_weight2_gt_pow4.1, hamming7_weight2_gt_pow4.2, ?_⟩
  intro u hu
  dsimp only
  have hT5 : subsetCard (fun i => !u i) = 5 := subsetCard_compl_of_eq2 u hu
  refine ⟨hT5, hamming7_all_5subsets_covered (fun i => !u i) hT5, ?_⟩
  intro u' hu' hagree
  apply hamming7_weight2_unique u u' hu hu'
  intro i hui
  have hTi : (!u i) = true := by simp [hui]
  rw [hagree i hTi, hui]

end ConditionalSurprise.Automaton

#print axioms ConditionalSurprise.Automaton.canonical_filtration
#print axioms ConditionalSurprise.Automaton.gadget_symm
#print axioms ConditionalSurprise.Automaton.gadget_balanced
#print axioms ConditionalSurprise.Automaton.gadget_bias_profile
#print axioms ConditionalSurprise.Automaton.gadget_two_3certs
#print axioms ConditionalSurprise.Automaton.stopping_time_violation_eighth
#print axioms ConditionalSurprise.Automaton.automaton_families_distinct
#print axioms ConditionalSurprise.Automaton.hamming7_all_5subsets_covered
#print axioms ConditionalSurprise.Automaton.hamming7_weight2_gt_pow4
#print axioms ConditionalSurprise.Automaton.hamming7_refutation_witness
