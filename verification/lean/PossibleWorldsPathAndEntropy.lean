/-
  PossibleWorldsPathAndEntropy.lean — Pure Zero-Mathlib Lean 4.37.1 Mechanization (Module 20)
  ===========================================================================================
  Formal foundation for Paper 12:
    "Compositional Possible-Worlds Path Calculus, Bayesian Cylinder Concentration,
     Williams-Board Trees, Forward Meetings, and Motion-Entropy Blocker Conservation."

  Strict Standards:
    * Zero imports, zero Mathlib, zero `sorry`/`admit`/`axiom`/`unsafe`/`partial`/`opaque`.
    * Zero `native_decide`/`ofReduceBool`/`implemented_by`/`extern`/`set_option`.
    * Strictly standard Lean 4 core axioms (`propext`, `Classical.choice`, `Quot.sound` or fewer).

  Six Flagship Theorems (`#print axioms` on all 6 at end of file):
    1. `thm_triangular_rectangle_three_halves`         (`partners/entropy.md` §3)
    2. `thm_doubled_graph_thinning_and_tightness`      (`discharge/directed.md` §2 + `ag/66J`)
    3. `thm_path_calculus_monoid_and_lambda`           (`path-calculus/` + `ag/66F`)
    4. `thm_bayesian_cylinder_and_total_correlation`   (`multi-world/bayes.md`, `discharge/bayes.md`)
    5. `thm_distance_weighted_tree_reconciliation`     (`nested-worlds/tree.md`, `discharge/reach.md`)
    6. `thm_williams_board_composition_and_wide_message` (`board-paths/theorem.md` + `ag/66H`)
-/

namespace PossibleWorldsPathAndEntropy

/-! ==========================================================================
    SECTION 1: PURE-`Nat` AM-GM, BINARY ENTROPY, UNIFORM JENSEN, AND THE
    TWO-CHAIN TRIANGULAR RECTANGLE ENTROPY THEOREM (`|S|^2 ≤ 8^l`)
    ========================================================================== -/

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

theorem listSum_append (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

theorem listProd_append (xs ys : List Nat) :
    listProd (xs ++ ys) = listProd xs * listProd ys := by
  induction xs with
  | nil => simp [listProd]
  | cons x xs ih => simp [listProd, ih, Nat.mul_assoc]

theorem listSum_replicate (n a : Nat) :
    listSum (List.replicate n a) = n * a := by
  induction n with
  | zero => simp [listSum]
  | succ n ih => simp [List.replicate, listSum, ih, Nat.succ_mul, Nat.add_comm]

theorem listProd_replicate (n a : Nat) :
    listProd (List.replicate n a) = a ^ n := by
  induction n with
  | zero => simp [listProd]
  | succ n ih => simp [List.replicate, listProd, ih, Nat.pow_succ, Nat.mul_comm]

theorem listSum_map_mul (c : Nat) (xs : List Nat) :
    listSum (xs.map (c * ·)) = c * listSum xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.mul_add]

theorem listProd_map_mul (c : Nat) (xs : List Nat) :
    listProd (xs.map (c * ·)) = c ^ xs.length * listProd xs := by
  induction xs with
  | nil => simp [listProd]
  | cons x xs ih =>
    simp only [List.map, List.length, listProd, ih, Nat.pow_succ]
    ac_rfl

theorem four_mul_le_add_sq (a b : Nat) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  have h1 : (a + b) ^ 2 = a * a + 2 * (a * b) + b * b := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]
    omega
  rw [h1]
  have h2 : 2 * (a * b) ≤ a * a + b * b := by
    by_cases hle : a ≤ b
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      have : (a + d) * (a + d) = a * a + 2 * (a * d) + d * d := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d a]; omega
      rw [this, Nat.mul_add]; omega
    · have hlt : b ≤ a := Nat.le_of_not_ge hle
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt
      have : (b + d) * (b + d) = b * b + 2 * (b * d) + d * d := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d b]; omega
      rw [this, Nat.add_mul, Nat.mul_comm d b]; omega
  omega

theorem pow_le_pow_of_le_left_nat {a b : Nat} (h : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

theorem le_of_pow_le_pow_nat {a b n : Nat} (hn : 0 < n) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := Nat.lt_of_not_ge hab
    have hpow : ∀ k, 0 < k → b ^ k < a ^ k := by
      intro k
      induction k with
      | zero => intro hk; omega
      | succ m ih =>
        intro _
        cases m with
        | zero => simpa using hlt
        | succ r =>
          have ih' := ih (Nat.succ_pos r)
          rw [Nat.pow_succ, Nat.pow_succ]
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hlt))
            (Nat.mul_lt_mul_of_pos_right ih' (Nat.lt_of_le_of_lt (Nat.zero_le b) hlt))
    have := hpow n hn
    omega

theorem amgm_pow2 : ∀ k (xs : List Nat), xs.length = 2 ^ k →
    (2 ^ k) ^ (2 ^ k) * listProd xs ≤ (listSum xs) ^ (2 ^ k) := by
  intro k
  induction k with
  | zero =>
    intro xs hlen
    cases xs with
    | nil => simp at hlen
    | cons x rest =>
      cases rest with
      | nil => simp [listProd, listSum]
      | cons _ _ => simp at hlen
  | succ k ih =>
    intro xs hlen
    let n := 2 ^ k
    have hn2 : 2 ^ (k + 1) = n + n := by rw [Nat.pow_succ]; omega
    let xs1 := xs.take n
    let xs2 := xs.drop n
    have hsplit : xs = xs1 ++ xs2 := (List.take_append_drop n xs).symm
    have hlen1 : xs1.length = n := by
      simp only [xs1, List.length_take]; omega
    have hlen2 : xs2.length = n := by
      simp only [xs2, List.length_drop]; omega
    have h1 := ih xs1 hlen1
    have h2 := ih xs2 hlen2
    have hmul : (n ^ n * listProd xs1) * (n ^ n * listProd xs2) ≤
                (listSum xs1) ^ n * (listSum xs2) ^ n := Nat.mul_le_mul h1 h2
    have hprod : listProd xs = listProd xs1 * listProd xs2 := by
      conv => lhs; rw [hsplit]
      exact listProd_append xs1 xs2
    have hsum : listSum xs = listSum xs1 + listSum xs2 := by
      conv => lhs; rw [hsplit]
      exact listSum_append xs1 xs2
    have h2n : 2 ^ (k + 1) = 2 * n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hLHS : (2 * n) ^ (2 * n) * (listProd xs1 * listProd xs2) =
        4 ^ n * ((n ^ n * listProd xs1) * (n ^ n * listProd xs2)) := by
      have h4 : (2 * n) ^ (2 * n) = 4 ^ n * (n ^ n * n ^ n) := by
        calc
          (2 * n) ^ (2 * n) = ((2 * n) ^ 2) ^ n := by rw [Nat.pow_mul]
          _ = (4 * (n * n)) ^ n := by
            have : (2 * n) ^ 2 = 4 * (n * n) := by
              rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm n 2 n, ← Nat.mul_assoc]
            rw [this]
          _ = 4 ^ n * (n * n) ^ n := Nat.mul_pow 4 (n * n) n
          _ = 4 ^ n * (n ^ n * n ^ n) := by rw [Nat.mul_pow]
      rw [h4]
      ac_rfl
    have hStep : 4 ^ n * ((listSum xs1) ^ n * (listSum xs2) ^ n) ≤
                 (listSum xs1 + listSum xs2) ^ (2 * n) := by
      calc
        4 ^ n * ((listSum xs1) ^ n * (listSum xs2) ^ n)
            = 4 ^ n * (listSum xs1 * listSum xs2) ^ n := by rw [Nat.mul_pow]
        _ = (4 * (listSum xs1 * listSum xs2)) ^ n := (Nat.mul_pow 4 _ n).symm
        _ ≤ ((listSum xs1 + listSum xs2) ^ 2) ^ n :=
              pow_le_pow_of_le_left_nat (four_mul_le_add_sq _ _) n
        _ = (listSum xs1 + listSum xs2) ^ (2 * n) := (Nat.pow_mul _ 2 n).symm
    rw [h2n, hprod, hsum, hLHS]
    exact Nat.le_trans (Nat.mul_le_mul_left (4 ^ n) hmul) hStep

theorem amgm_step_down {m : Nat} (hm : 0 < m)
    (hnext : ∀ ys : List Nat, ys.length = m + 1 →
      (m + 1) ^ (m + 1) * listProd ys ≤ (listSum ys) ^ (m + 1))
    (xs : List Nat) (hlen : xs.length = m) :
    m ^ m * listProd xs ≤ (listSum xs) ^ m := by
  by_cases hS : listSum xs = 0
  · have hP : listProd xs = 0 := by
      cases xs with
      | nil => simp at hlen; omega
      | cons x rest =>
        simp [listSum] at hS
        simp [listProd, hS.1]
    simp [hP]
  · have hSpos : 0 < listSum xs := Nat.pos_of_ne_zero hS
    let ys := listSum xs :: xs.map (m * ·)
    have hylen : ys.length = m + 1 := by simp [ys, hlen]
    have hy := hnext ys hylen
    have hysum : listSum ys = (m + 1) * listSum xs := by
      simp only [ys, listSum, listSum_map_mul]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hyprod : listProd ys = listSum xs * (m ^ m * listProd xs) := by
      simp only [ys, listProd, listProd_map_mul, hlen]
    rw [hysum, hyprod, Nat.mul_pow] at hy
    rw [Nat.pow_succ (listSum xs) m] at hy
    have hfactor : 0 < (m + 1) ^ (m + 1) * listSum xs :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos m)) hSpos
    have hre : (m + 1) ^ (m + 1) * (listSum xs * (m ^ m * listProd xs)) =
               ((m + 1) ^ (m + 1) * listSum xs) * (m ^ m * listProd xs) := by ac_rfl
    have hre2 : (m + 1) ^ (m + 1) * ((listSum xs) ^ m * listSum xs) =
                ((m + 1) ^ (m + 1) * listSum xs) * (listSum xs) ^ m := by ac_rfl
    rw [hre, hre2] at hy
    exact Nat.le_of_mul_le_mul_left hy hfactor

theorem amgm_down : ∀ d m, 0 < m →
    (∀ ys : List Nat, ys.length = m + d →
      (m + d) ^ (m + d) * listProd ys ≤ (listSum ys) ^ (m + d)) →
    ∀ xs : List Nat, xs.length = m →
      m ^ m * listProd xs ≤ (listSum xs) ^ m := by
  intro d
  induction d with
  | zero =>
    intro m _ h xs hlen
    simpa using h xs hlen
  | succ d ih =>
    intro m hm h xs hlen
    apply ih m hm
    · intro ys hylen
      have h' : ∀ zs : List Nat, zs.length = (m + d) + 1 →
          ((m + d) + 1) ^ ((m + d) + 1) * listProd zs ≤ (listSum zs) ^ ((m + d) + 1) := by
        simpa [Nat.add_assoc] using h
      exact amgm_step_down (Nat.lt_of_lt_of_le hm (Nat.le_add_right m d)) h' ys hylen
    · exact hlen

theorem lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

theorem amgm_nat (xs : List Nat) :
    xs.length ^ xs.length * listProd xs ≤ (listSum xs) ^ xs.length := by
  cases hlen : xs.length with
  | zero =>
    cases xs with
    | nil => simp [listProd, listSum]
    | cons _ _ => simp at hlen
  | succ m =>
    have hlt : m + 1 ≤ 2 ^ (m + 1) := Nat.le_of_lt (lt_two_pow (m + 1))
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt
    apply amgm_down d (m + 1) (Nat.succ_pos m)
    · intro ys hylen
      rw [← hd] at hylen ⊢
      exact amgm_pow2 (m + 1) ys hylen
    · exact hlen

theorem binary_entropy_nat (a b : Nat) :
    (a + b) ^ (a + b) ≤ 2 ^ (a + b) * a ^ a * b ^ b := by
  by_cases ha : a = 0
  · subst ha
    simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))
  · by_cases hb : b = 0
    · subst hb
      simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))
    · have hap : 0 < a := Nat.pos_of_ne_zero ha
      have hbp : 0 < b := Nat.pos_of_ne_zero hb
      let xs := List.replicate a b ++ List.replicate b a
      have hlen : xs.length = a + b := by simp [xs]
      have hsum : listSum xs = 2 * a * b := by
        simp only [xs, listSum_append, listSum_replicate]
        rw [Nat.mul_comm b a, Nat.mul_assoc 2 a b]
        omega
      have hprod : listProd xs = b ^ a * a ^ b := by
        simp only [xs, listProd_append, listProd_replicate]
      have h := amgm_nat xs
      rw [hlen, hsum, hprod] at h
      have hRHS : (2 * a * b) ^ (a + b) = (2 ^ (a + b) * a ^ a * b ^ b) * (b ^ a * a ^ b) := by
        rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_add a a b, Nat.pow_add b a b]
        ac_rfl
      rw [hRHS] at h
      have hpos : 0 < b ^ a * a ^ b := Nat.mul_pos (Nat.pow_pos hbp) (Nat.pow_pos hap)
      exact Nat.le_of_mul_le_mul_right h hpos

theorem prod_except_step : ∀ (xs : List Nat), (∀ r ∈ xs, 0 < r) →
    ∃ zs : List Nat,
      zs.length = listSum xs ∧
      listSum zs = xs.length * listProd xs ∧
      listProd zs * listProd (xs.map fun r => r ^ r) = (listProd xs) ^ (listSum xs) ∧
      0 < listProd zs := by
  intro xs
  induction xs with
  | nil =>
    intro _
    exact ⟨[], rfl, rfl, by simp [listSum, listProd], by decide⟩
  | cons x xs ih =>
    intro hpos
    have hx : 0 < x := hpos x (by simp)
    have hxs : ∀ r ∈ xs, 0 < r := fun r hr => hpos r (List.mem_cons_of_mem x hr)
    obtain ⟨zs, hlen, hsum, hprod, hzpos⟩ := ih hxs
    let M := listProd xs
    have hMpos : 0 < M := by
      clear hlen hsum hprod hzpos zs ih hpos hx
      induction xs with
      | nil => decide
      | cons a rest ihr =>
        exact Nat.mul_pos (hxs a (by simp)) (ihr (fun r hr => hxs r (List.mem_cons_of_mem a hr)))
    let zs' := List.replicate x M ++ zs.map (x * ·)
    refine ⟨zs', ?_, ?_, ?_, ?_⟩
    · simp only [zs', List.length_append, List.length_replicate, List.length_map, hlen, listSum]
    · simp only [zs', listSum_append, listSum_replicate, listSum_map_mul, hsum, List.length_cons, listProd]
      rw [Nat.succ_mul]
      have h1 : x * (xs.length * M) = xs.length * (x * M) := by ac_rfl
      rw [h1, Nat.add_comm]
    · simp only [zs', listProd_append, listProd_replicate, listProd_map_mul, hlen,
                 List.map_cons, listProd, listSum]
      calc
        M ^ x * (x ^ listSum xs * listProd zs) * (x ^ x * listProd (xs.map fun r => r ^ r))
            = (x ^ x * M ^ x) * (x ^ listSum xs * (listProd zs * listProd (xs.map fun r => r ^ r))) := by ac_rfl
        _ = (x * M) ^ x * (x ^ listSum xs * M ^ listSum xs) := by
            rw [← Nat.mul_pow x M x, hprod]
        _ = (x * M) ^ x * (x * M) ^ listSum xs := by rw [← Nat.mul_pow x M (listSum xs)]
        _ = (x * M) ^ (x + listSum xs) := (Nat.pow_add (x * M) x (listSum xs)).symm
    · simp only [zs', listProd_append, listProd_replicate, listProd_map_mul]
      exact Nat.mul_pos (Nat.pow_pos hMpos) (Nat.mul_pos (Nat.pow_pos hx) hzpos)

theorem uniform_jensen_nat (xs : List Nat) :
    (listSum xs) ^ (listSum xs) ≤
      xs.length ^ (listSum xs) * listProd (xs.map fun r => r ^ r) := by
  let ys := xs.filter (fun r => decide (0 < r))
  have hys_pos : ∀ r ∈ ys, 0 < r := fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2
  have hys_len : ys.length ≤ xs.length := List.length_filter_le _ _
  have hys_sum : ∀ ls : List Nat, listSum (ls.filter fun r => decide (0 < r)) = listSum ls := by
    intro ls
    induction ls with
    | nil => rfl
    | cons x rest ih =>
      by_cases hx : 0 < x
      · simp only [List.filter, decide_eq_true hx, listSum, ih]
      · have hx0 : x = 0 := by omega
        subst hx0
        simp only [List.filter, Nat.lt_irrefl, decide_false, listSum, Nat.zero_add, ih]
  have hys_prod : ∀ ls : List Nat,
      listProd ((ls.filter fun r => decide (0 < r)).map fun r => r ^ r) =
      listProd (ls.map fun r => r ^ r) := by
    intro ls
    induction ls with
    | nil => rfl
    | cons x rest ih =>
      by_cases hx : 0 < x
      · simp only [List.filter, decide_eq_true hx, List.map, listProd, ih]
      · have hx0 : x = 0 := by omega
        subst hx0
        simp only [List.filter, Nat.lt_irrefl, decide_false, List.map, listProd, Nat.pow_zero, Nat.one_mul, ih]
  obtain ⟨zs, hlen, hsum, hprod, hzpos⟩ := prod_except_step ys hys_pos
  have ham := amgm_nat zs
  rw [hlen, hsum] at ham
  have hstep : (listSum ys) ^ (listSum ys) * listProd zs ≤
      (xs.length ^ (listSum ys) * listProd (ys.map fun r => r ^ r)) * listProd zs := by
    calc
      (listSum ys) ^ (listSum ys) * listProd zs
          ≤ (ys.length * listProd ys) ^ (listSum ys) := ham
      _ ≤ (xs.length * listProd ys) ^ (listSum ys) :=
          pow_le_pow_of_le_left_nat (Nat.mul_le_mul_right _ hys_len) _
      _ = xs.length ^ (listSum ys) * (listProd ys) ^ (listSum ys) := Nat.mul_pow _ _ _
      _ = xs.length ^ (listSum ys) * (listProd zs * listProd (ys.map fun r => r ^ r)) := by rw [← hprod]
      _ = (xs.length ^ (listSum ys) * listProd (ys.map fun r => r ^ r)) * listProd zs := by ac_rfl
  rw [← hys_sum xs, ← hys_prod xs]
  exact Nat.le_of_mul_le_mul_right hstep hzpos

theorem listProd_map_mul_fn {α : Type} (xs : List α) (f g : α → Nat) :
    listProd (xs.map fun a => f a * g a) = listProd (xs.map f) * listProd (xs.map g) := by
  induction xs with
  | nil => simp [listProd]
  | cons a xs ih =>
    simp only [List.map, listProd, ih]
    ac_rfl

theorem listProd_map_const {α : Type} (xs : List α) (c : Nat) :
    listProd (xs.map fun _ => c) = c ^ xs.length := by
  induction xs with
  | nil => simp [listProd]
  | cons _ xs ih => simp [listProd, ih, Nat.pow_succ, Nat.mul_comm]

theorem listProd_map_pow {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    listProd (xs.map fun a => (f a) ^ k) = (listProd (xs.map f)) ^ k := by
  induction xs with
  | nil => simp [listProd]
  | cons a xs ih => simp [listProd, ih, Nat.mul_pow]

theorem listProd_pos_of_forall {xs : List Nat} (h : ∀ x ∈ xs, 0 < x) : 0 < listProd xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [listProd]
    exact Nat.mul_pos (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem listProd_flatMap {α β : Type} (xs : List α) (f : α → List β) (g : β → Nat) :
    listProd ((xs.flatMap f).map g) = listProd (xs.map fun a => listProd ((f a).map g)) := by
  induction xs with
  | nil => simp [listProd]
  | cons a xs ih => simp [List.flatMap_cons, List.map_append, listProd_append, listProd, ih]

theorem listSum_flatMap_len {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = listSum (xs.map fun a => (f a).length) := by
  induction xs with
  | nil => simp [listSum]
  | cons a xs ih => simp [List.flatMap_cons, listSum, ih]

theorem listSum_filter_add_neg {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter fun a => !p a).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a <;> simp [List.filter, hp] <;> omega

theorem listProd_filter_mul_neg {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    listProd ((xs.filter p).map f) * listProd ((xs.filter fun a => !p a).map f) =
      listProd (xs.map f) := by
  induction xs with
  | nil => simp [listProd]
  | cons a xs ih =>
    cases hp : p a <;> simp only [List.filter, hp, Bool.not_true, Bool.not_false,
      List.map, listProd]
    · rw [← ih]; ac_rfl
    · rw [← ih]; ac_rfl

theorem listProd_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    listProd (xs.map fun a => listProd (ys.map fun b => f a b)) =
      listProd (ys.map fun b => listProd (xs.map fun a => f a b)) := by
  induction xs with
  | nil =>
    simp only [List.map, listProd]
    have : ∀ (zs : List β), listProd (zs.map fun _ => (1 : Nat)) = 1 := by
      intro zs; rw [listProd_map_const, Nat.one_pow]
    exact (this ys).symm
  | cons a xs ih =>
    simp only [List.map, listProd, ih]
    rw [← listProd_map_mul_fn ys (fun b => f a b) (fun b => listProd (xs.map fun a' => f a' b))]

theorem listProd_telescope (l : Nat) (g : Nat → Nat) :
    g 0 * listProd ((List.range l).map fun t => g (t + 1)) =
      g l * listProd ((List.range l).map fun t => g t) := by
  induction l with
  | zero => simp [listProd]
  | succ l ih =>
    rw [List.range_succ, List.map_append, List.map_append,
        listProd_append, listProd_append]
    simp only [List.map, listProd, Nat.mul_one]
    calc
      g 0 * (listProd ((List.range l).map fun t => g (t + 1)) * g (l + 1))
          = (g 0 * listProd ((List.range l).map fun t => g (t + 1))) * g (l + 1) := by ac_rfl
      _ = (g l * listProd ((List.range l).map fun t => g t)) * g (l + 1) := by rw [ih]
      _ = g (l + 1) * (listProd ((List.range l).map fun t => g t) * g l) := by ac_rfl

theorem listSum_partition {α κ : Type} [BEq κ] [LawfulBEq κ]
    (keys : List κ) (hnodup : keys.Nodup) (xs : List α) (keyOf : α → κ)
    (hcov : ∀ a ∈ xs, keyOf a ∈ keys) :
    listSum (keys.map fun k => (xs.filter fun a => keyOf a == k).length) = xs.length := by
  induction keys generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [listSum]
    | cons a _ => exact False.elim (List.not_mem_nil (hcov a (by simp)))
  | cons k ks ih =>
    have hnot : k ∉ ks := (List.nodup_cons.mp hnodup).1
    have hnd : ks.Nodup := (List.nodup_cons.mp hnodup).2
    let rest := xs.filter fun a => !(keyOf a == k)
    have hcov' : ∀ a ∈ rest, keyOf a ∈ ks := by
      intro a ha
      have h1 := List.mem_filter.mp ha
      have hmem := hcov a h1.1
      cases List.mem_cons.mp hmem with
      | inl heq =>
        have : (keyOf a == k) = true := beq_iff_eq.mpr heq
        simp [this] at h1
      | inr hks => exact hks
    have hfilt : ∀ k' ∈ ks,
        xs.filter (fun a => keyOf a == k') = rest.filter (fun a => keyOf a == k') := by
      intro k' hk'
      rw [List.filter_filter]
      apply List.filter_congr
      intro a _
      by_cases heq : keyOf a = k'
      · have hne : keyOf a ≠ k := fun h => hnot (h ▸ heq ▸ hk')
        simp [beq_iff_eq.mpr heq, beq_false_of_ne hne]
      · simp [beq_false_of_ne heq]
    have hmap : ks.map (fun k' => (xs.filter fun a => keyOf a == k').length) =
                ks.map (fun k' => (rest.filter fun a => keyOf a == k').length) := by
      apply List.map_congr_left
      intro k' hk'
      rw [hfilt k' hk']
    simp only [List.map, listSum, hmap]
    rw [ih hnd rest hcov']
    exact listSum_filter_add_neg xs (fun a => keyOf a == k)

theorem listProd_partition {α κ : Type} [BEq κ] [LawfulBEq κ]
    (keys : List κ) (hnodup : keys.Nodup) (xs : List α) (keyOf : α → κ) (f : α → Nat)
    (hcov : ∀ a ∈ xs, keyOf a ∈ keys) :
    listProd (keys.map fun k => listProd ((xs.filter fun a => keyOf a == k).map f)) =
      listProd (xs.map f) := by
  induction keys generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [listProd]
    | cons a _ => exact False.elim (List.not_mem_nil (hcov a (by simp)))
  | cons k ks ih =>
    have hnot : k ∉ ks := (List.nodup_cons.mp hnodup).1
    have hnd : ks.Nodup := (List.nodup_cons.mp hnodup).2
    let rest := xs.filter fun a => !(keyOf a == k)
    have hcov' : ∀ a ∈ rest, keyOf a ∈ ks := by
      intro a ha
      have h1 := List.mem_filter.mp ha
      have hmem := hcov a h1.1
      cases List.mem_cons.mp hmem with
      | inl heq =>
        have : (keyOf a == k) = true := beq_iff_eq.mpr heq
        simp [this] at h1
      | inr hks => exact hks
    have hfilt : ∀ k' ∈ ks,
        xs.filter (fun a => keyOf a == k') = rest.filter (fun a => keyOf a == k') := by
      intro k' hk'
      rw [List.filter_filter]
      apply List.filter_congr
      intro a _
      by_cases heq : keyOf a = k'
      · have hne : keyOf a ≠ k := fun h => hnot (h ▸ heq ▸ hk')
        simp [beq_iff_eq.mpr heq, beq_false_of_ne hne]
      · simp [beq_false_of_ne heq]
    have hmap : ks.map (fun k' => listProd ((xs.filter fun a => keyOf a == k').map f)) =
                ks.map (fun k' => listProd ((rest.filter fun a => keyOf a == k').map f)) := by
      apply List.map_congr_left
      intro k' hk'
      rw [hfilt k' hk']
    simp only [List.map, listProd, hmap]
    rw [ih hnd rest hcov']
    exact listProd_filter_mul_neg xs (fun a => keyOf a == k) f

theorem listProd_le_of_forall_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ a ∈ xs, f a ≤ g a) :
    listProd (xs.map f) ≤ listProd (xs.map g) := by
  induction xs with
  | nil => exact Nat.le_refl 1
  | cons a xs ih =>
    simp only [List.map, listProd]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem listProd_map_pow_two {α : Type} (xs : List α) (f : α → Nat) :
    listProd (xs.map fun a => 2 ^ f a) = 2 ^ listSum (xs.map f) := by
  induction xs with
  | nil => simp [listProd, listSum]
  | cons a xs ih => simp [listProd, listSum, ih, Nat.pow_add]

def allWords : Nat → List (List Bool)
  | 0 => [[]]
  | l + 1 => (allWords l).map (false :: ·) ++ (allWords l).map (true :: ·)

theorem allWords_length (l : Nat) : (allWords l).length = 2 ^ l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [allWords, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem mem_allWords {l : Nat} {w : List Bool} : w ∈ allWords l ↔ w.length = l := by
  induction l generalizing w with
  | zero =>
    simp only [allWords, List.mem_singleton]
    cases w <;> simp
  | succ l ih =>
    simp only [allWords, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [ih.mp hu]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons b u =>
        have hu : u ∈ allWords l := ih.mpr (by simpa using hlen)
        cases b
        · exact Or.inl ⟨u, hu, rfl⟩
        · exact Or.inr ⟨u, hu, rfl⟩

theorem nodup_map_inj {α β : Type} {f : α → β} {xs : List α}
    (hinj : ∀ a b, f a = f b → a = b) (hnd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    exact h.1 (hinj b a hfb ▸ hb)

theorem allWords_nodup (l : Nat) : (allWords l).Nodup := by
  induction l with
  | zero => simp [allWords]
  | succ l ih =>
    simp only [allWords]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_inj (fun _ _ h => (List.cons.inj h).2) ih
    · exact nodup_map_inj (fun _ _ h => (List.cons.inj h).2) ih
    · intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨u, _, rfl⟩
      rcases hy with ⟨v, _, rfl⟩
      exact Bool.false_ne_true (List.cons.inj hxy).1

def allPairs (l : Nat) : List (List Bool × List Bool) :=
  (allWords l).flatMap fun x => (allWords l).map fun y => (x, y)

theorem mem_allPairs {l : Nat} {p : List Bool × List Bool} :
    p ∈ allPairs l ↔ p.1.length = l ∧ p.2.length = l := by
  simp only [allPairs, List.mem_flatMap, List.mem_map, mem_allWords]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨hx, hy⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, p.2, h2, rfl⟩

theorem prod_nodup {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap fun x => ys.map fun y => (x, y)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx' := List.nodup_cons.mp hx
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_map_inj (fun _ _ h => (Prod.mk.inj h).2) hy, ih hx'.2, ?_⟩
    intro p hp q hq hpq
    rw [List.mem_map] at hp
    rw [List.mem_flatMap] at hq
    rcases hp with ⟨y1, _, rfl⟩
    rcases hq with ⟨x2, hx2, hq2⟩
    rw [List.mem_map] at hq2
    rcases hq2 with ⟨y2, _, rfl⟩
    exact hx'.1 ((Prod.mk.inj hpq).1 ▸ hx2)

theorem allPairs_nodup (l : Nat) : (allPairs l).Nodup :=
  prod_nodup (allWords_nodup l) (allWords_nodup l)

def pairsOf (l : Nat) (S : List Bool → List Bool → Bool) : List (List Bool × List Bool) :=
  (allPairs l).filter fun p => S p.1 p.2

theorem pairsOf_nodup (l : Nat) (S : List Bool → List Bool → Bool) : (pairsOf l S).Nodup :=
  (allPairs_nodup l).filter _

theorem mem_pairsOf {l : Nat} {S : List Bool → List Bool → Bool} {p : List Bool × List Bool} :
    p ∈ pairsOf l S ↔ p.1.length = l ∧ p.2.length = l ∧ S p.1 p.2 = true := by
  simp only [pairsOf, List.mem_filter, mem_allPairs, and_assoc]

def ip : List Bool → List Bool → Bool
  | x :: xs, y :: ys => xor (x && y) (ip xs ys)
  | _, _ => false

def ip4 (x x' y y' : List Bool) : Bool :=
  xor (xor (ip x y) (ip x' y)) (xor (ip x y') (ip x' y'))

theorem ip4_cons (a a' b b' : Bool) (xs xs' ys ys' : List Bool) :
    ip4 (a :: xs) (a' :: xs') (b :: ys) (b' :: ys') =
      xor ((xor a a') && (xor b b')) (ip4 xs xs' ys ys') := by
  simp only [ip4, ip]
  cases a <;> cases a' <;> cases b <;> cases b' <;>
    cases (ip xs ys) <;> cases (ip xs' ys) <;> cases (ip xs ys') <;> cases (ip xs' ys') <;> rfl

theorem ip4_self_left (x y y' : List Bool) : ip4 x x y y' = false := by
  simp only [ip4]
  cases (ip x y) <;> cases (ip x y') <;> rfl

theorem ip4_self_right (x x' y : List Bool) : ip4 x x' y y = false := by
  simp only [ip4]
  cases (ip x y) <;> cases (ip x' y) <;> rfl

def bitAt (t : Nat) (w : List Bool) : Bool := w.getD t false

theorem ip4_four_corner : ∀ (t : Nat) (x x' y y' : List Bool),
    t < x.length → x'.length = x.length → y.length = x.length → y'.length = x.length →
    x.take t = x'.take t → y.drop (t + 1) = y'.drop (t + 1) →
    ip4 x x' y y' = ((xor (bitAt t x) (bitAt t x')) && (xor (bitAt t y) (bitAt t y'))) := by
  intro t
  induction t with
  | zero =>
    intro x x' y y' ht hx' hy hy' _ hdrop
    cases x with
    | nil => simp at ht
    | cons a xs =>
      cases x' with
      | nil => simp at hx'
      | cons a' xs' =>
        cases y with
        | nil => simp at hy
        | cons b ys =>
          cases y' with
          | nil => simp at hy'
          | cons b' ys' =>
            simp only [List.drop_succ_cons, List.drop_zero] at hdrop
            subst hdrop
            rw [ip4_cons, ip4_self_right]
            simp only [bitAt, List.getD_cons_zero]
            cases a <;> cases a' <;> cases b <;> cases b' <;> rfl
  | succ t ih =>
    intro x x' y y' ht hx' hy hy' htake hdrop
    cases x with
    | nil => simp at ht
    | cons a xs =>
      cases x' with
      | nil => simp at hx'
      | cons a' xs' =>
        cases y with
        | nil => simp at hy
        | cons b ys =>
          cases y' with
          | nil => simp at hy'
          | cons b' ys' =>
            simp only [List.take_succ_cons] at htake
            have ha : a = a' := (List.cons.inj htake).1
            have htk : xs.take t = xs'.take t := (List.cons.inj htake).2
            simp only [List.drop_succ_cons] at hdrop
            subst ha
            rw [ip4_cons]
            have hxx : xor a a = false := by cases a <;> rfl
            rw [hxx, Bool.false_and, Bool.false_xor]
            have hrec := ih xs xs' ys ys' (by simp at ht; omega)
              (by simp at hx'; omega) (by simp at hy; omega) (by simp at hy'; omega) htk hdrop
            simpa [bitAt] using hrec

theorem take_succ_eq_bitAt : ∀ (t : Nat) (w : List Bool), t < w.length →
    w.take (t + 1) = w.take t ++ [bitAt t w] := by
  intro t
  induction t with
  | zero =>
    intro w ht
    cases w with
    | nil => simp at ht
    | cons a xs => simp [bitAt]
  | succ t ih =>
    intro w ht
    cases w with
    | nil => simp at ht
    | cons a xs =>
      simp only [List.take_succ_cons, List.cons_append]
      congr 1
      exact ih xs (by simp at ht; omega)

theorem drop_eq_bitAt : ∀ (t : Nat) (w : List Bool), t < w.length →
    w.drop t = bitAt t w :: w.drop (t + 1) := by
  intro t
  induction t with
  | zero =>
    intro w ht
    cases w with
    | nil => simp at ht
    | cons a xs => simp [bitAt]
  | succ t ih =>
    intro w ht
    cases w with
    | nil => simp at ht
    | cons a xs =>
      simp only [List.drop_succ_cons]
      exact ih xs (by simp at ht; omega)

theorem filter_eq_singleton_of_nodup {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {a : α} (hnd : xs.Nodup) (hmem : a ∈ xs) :
    xs.filter (· == a) = [a] := by
  induction xs with
  | nil => simp at hmem
  | cons x xs ih =>
    have h := List.nodup_cons.mp hnd
    cases List.mem_cons.mp hmem with
    | inl heq =>
      subst heq
      have hnone : xs.filter (· == a) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp only [beq_iff_eq]
        intro hya
        exact h.1 (hya ▸ hy)
      simp [List.filter, hnone]
    | inr hxs =>
      have hne : x ≠ a := fun hx => h.1 (hx ▸ hxs)
      simp [List.filter, beq_false_of_ne hne, ih h.2 hxs]

theorem filter_flatMap_prod {α β : Type} (xs : List α) (ys : List β)
    (P : α → Bool) (Q : β → Bool) :
    ((xs.flatMap fun x => ys.map fun y => (x, y)).filter fun p => P p.1 && Q p.2) =
      (xs.filter P).flatMap fun x => (ys.filter Q).map fun y => (x, y) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filter_append, ih]
    cases hP : P x
    · have hnil : ((ys.map fun y => (x, y)).filter fun p => P p.1 && Q p.2) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        rw [List.mem_map] at hp
        rcases hp with ⟨y, _, rfl⟩
        simp [hP]
      simp [List.filter, hP, hnil]
    · have hrow : ∀ (zs : List β),
          ((zs.map fun y => (x, y)).filter fun p => P p.1 && Q p.2) =
          (zs.filter Q).map fun y => (x, y) := by
        intro zs
        induction zs with
        | nil => simp
        | cons y zs ihy =>
          cases hQ : Q y <;> simp [List.filter, hP, hQ, ihy]
      simp [List.filter, hP, hrow ys, List.flatMap_cons]

theorem listProd_flatMap_prod {α β : Type} (xs : List α) (ys : List β)
    (f : α → Nat) (g : β → Nat) :
    listProd ((xs.flatMap fun x => ys.map fun y => (x, y)).map fun p => f p.1 * g p.2) =
      (listProd (xs.map f)) ^ ys.length * (listProd (ys.map g)) ^ xs.length := by
  induction xs with
  | nil => simp [listProd]
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, listProd_append, ih]
    have hrow : listProd ((ys.map fun y => (x, y)).map fun p => f p.1 * g p.2) =
        (f x) ^ ys.length * listProd (ys.map g) := by
      rw [List.map_map]
      have : (fun y => f x * g y) = (fun y => (fun _ => f x) y * g y) := rfl
      rw [show ((fun p : α × β => f p.1 * g p.2) ∘ fun y => (x, y)) = (fun y => f x * g y) from rfl]
      rw [listProd_map_mul_fn ys (fun _ => f x) g, listProd_map_const]
    rw [hrow]
    simp only [List.map, List.length, listProd, Nat.mul_pow, Nat.pow_succ]
    ac_rfl

theorem listProd_bit_counts (xs : List (List Bool)) (t : Nat) :
    listProd (xs.map fun x => (xs.filter fun x' => bitAt t x' == bitAt t x).length) =
      (xs.filter fun x => !bitAt t x).length ^ (xs.filter fun x => !bitAt t x).length *
      (xs.filter fun x => bitAt t x).length ^ (xs.filter fun x => bitAt t x).length := by
  let a0 := (xs.filter fun x => !bitAt t x).length
  let a1 := (xs.filter fun x => bitAt t x).length
  rw [← listProd_filter_mul_neg xs (fun x => bitAt t x)]
  have h1 : (xs.filter fun x => bitAt t x).map
      (fun x => (xs.filter fun x' => bitAt t x' == bitAt t x).length) =
      (xs.filter fun x => bitAt t x).map fun _ => a1 := by
    apply List.map_congr_left
    intro x hx
    have hbx : bitAt t x = true := (List.mem_filter.mp hx).2
    have hcongr : xs.filter (fun x' => bitAt t x' == bitAt t x) =
        xs.filter (fun x' => bitAt t x') := by
      apply List.filter_congr; intro x' _; simp [hbx]
    rw [hcongr]
  have h0 : (xs.filter fun x => !bitAt t x).map
      (fun x => (xs.filter fun x' => bitAt t x' == bitAt t x).length) =
      (xs.filter fun x => !bitAt t x).map fun _ => a0 := by
    apply List.map_congr_left
    intro x hx
    have hbx : bitAt t x = false := by
      have := (List.mem_filter.mp hx).2
      cases hb : bitAt t x <;> simp [hb] at this ⊢
    have hcongr : xs.filter (fun x' => bitAt t x' == bitAt t x) =
        xs.filter (fun x' => !bitAt t x') := by
      apply List.filter_congr; intro x' _; cases bitAt t x' <;> simp [hbx]
    rw [hcongr]
  rw [h1, h0, listProd_map_const, listProd_map_const, Nat.mul_comm]

def IsTriangularRect (l : Nat) (S : List Bool → List Bool → Bool) : Prop :=
  ∀ (t : Nat), t < l →
    ∀ (x x' y y' : List Bool),
      x.length = l → x'.length = l → y.length = l → y'.length = l →
      S x y = true → S x' y' = true →
      x.take t = x'.take t → y.drop (t + 1) = y'.drop (t + 1) →
      S x' y = true ∧ S x y' = true

def IsMonoIP (l : Nat) (S : List Bool → List Bool → Bool) : Prop :=
  ∀ (x x' y y' : List Bool),
    x.length = l → x'.length = l → y.length = l → y'.length = l →
    S x y = true → S x' y' = true →
    ip x y = ip x' y'

def countA (l : Nat) (S : List Bool → List Bool → Bool) (t : Nat) (x y : List Bool) : Nat :=
  ((pairsOf l S).filter fun p => p.1.take t == x.take t && p.2 == y).length

def countB (l : Nat) (S : List Bool → List Bool → Bool) (t : Nat) (x y : List Bool) : Nat :=
  ((pairsOf l S).filter fun p => p.1 == x && p.2.drop t == y.drop t).length

def rowCount (l : Nat) (S : List Bool → List Bool → Bool) (x : List Bool) : Nat :=
  ((pairsOf l S).filter fun p => p.1 == x).length

def colCount (l : Nat) (S : List Bool → List Bool → Bool) (y : List Bool) : Nat :=
  ((pairsOf l S).filter fun p => p.2 == y).length

theorem slice_entropy_step
    (l : Nat) (S : List Bool → List Bool → Bool)
    (hRect : IsTriangularRect l S) (hMono : IsMonoIP l S)
    (t : Nat) (ht : t < l) (u v : List Bool) :
    let sl := (pairsOf l S).filter fun p => p.1.take t == u && p.2.drop (t + 1) == v
    listProd (sl.map fun p => countA l S t p.1 p.2 * countB l S (t + 1) p.1 p.2) ≤
      2 ^ sl.length *
      listProd (sl.map fun p => countA l S (t + 1) p.1 p.2 * countB l S t p.1 p.2) := by
  intro sl
  let P : List Bool → Bool := fun x =>
    x.take t == u && (allWords l).any fun y => y.drop (t + 1) == v && S x y
  let Q : List Bool → Bool := fun y =>
    y.drop (t + 1) == v && (allWords l).any fun x => x.take t == u && S x y
  let Xs := (allWords l).filter P
  let Ys := (allWords l).filter Q
  have hPQ : ∀ p ∈ allPairs l,
      (S p.1 p.2 && (p.1.take t == u && p.2.drop (t + 1) == v)) = (P p.1 && Q p.2) := by
    intro p hp
    rcases mem_allPairs.mp hp with ⟨hx, hy⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq, P, Q, List.any_eq_true, mem_allWords]
    constructor
    · rintro ⟨hS, hxt, hyd⟩
      exact ⟨⟨hxt, p.2, hy, hyd, hS⟩, ⟨hyd, p.1, hx, hxt, hS⟩⟩
    · rintro ⟨⟨hxt, y', hy', hy'd, hS1⟩, ⟨hyd, x', hx', hx't, hS2⟩⟩
      have hcr := hRect t ht p.1 x' y' p.2 hx hx' hy' hy hS1 hS2
        (hxt.trans hx't.symm) (hy'd.trans hyd.symm)
      exact ⟨hcr.2, hxt, hyd⟩
  have hsl_eq : sl = Xs.flatMap fun x => Ys.map fun y => (x, y) := by
    simp only [sl, pairsOf, List.filter_filter]
    have hcongr : (allPairs l).filter (fun p => (p.1.take t == u && p.2.drop (t + 1) == v) && S p.1 p.2) =
        (allPairs l).filter (fun p => P p.1 && Q p.2) := by
      apply List.filter_congr
      intro p hp
      rw [Bool.and_comm]
      exact hPQ p hp
    rw [hcongr]
    exact filter_flatMap_prod (allWords l) (allWords l) P Q
  have hlen_sl : sl.length = Xs.length * Ys.length := by
    rw [hsl_eq, listSum_flatMap_len]
    have : (Xs.map fun x => (Ys.map fun y => (x, y)).length) = Xs.map fun _ => Ys.length := by
      apply List.map_congr_left; intro _ _; simp
    rw [this]
    have hsc : ∀ (zs : List (List Bool)) (c : Nat), listSum (zs.map fun _ => c) = zs.length * c := by
      intro zs c
      induction zs with
      | nil => simp [listSum]
      | cons _ zs ih => simp [listSum, ih, Nat.succ_mul, Nat.add_comm]
    exact hsc Xs Ys.length
  have hmem_sl : ∀ x y, x ∈ Xs → y ∈ Ys →
      x.length = l ∧ y.length = l ∧ S x y = true ∧ x.take t = u ∧ y.drop (t + 1) = v := by
    intro x y hx hy
    have hxy : (x, y) ∈ sl := by
      rw [hsl_eq, List.mem_flatMap]
      exact ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩
    have h1 := List.mem_filter.mp hxy
    have h2 := mem_pairsOf.mp h1.1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨h2.1, h2.2.1, h2.2.2, h1.2.1, h1.2.2⟩
  have hcountA_t : ∀ x ∈ Xs, ∀ y ∈ Ys, countA l S t x y = Xs.length := by
    intro x hx y hy
    rcases hmem_sl x y hx hy with ⟨_, hylen, _, hxt, hyd⟩
    simp only [countA, pairsOf, List.filter_filter]
    have hcongr : (allPairs l).filter (fun p => (p.1.take t == x.take t && p.2 == y) && S p.1 p.2) =
        (allPairs l).filter (fun p => P p.1 && (p.2 == y)) := by
      apply List.filter_congr
      intro p hp
      rcases mem_allPairs.mp hp with ⟨hp1, hp2⟩
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨⟨hpt, hpy⟩, hS⟩
        subst hpy
        have hP := hPQ (p.1, p.2) hp
        have hL : (S p.1 p.2 && (p.1.take t == u && p.2.drop (t + 1) == v)) = true := by
          simp [hS, hpt, hxt, hyd]
        rw [hL] at hP
        have hPQ' := Bool.and_eq_true _ _ |>.mp hP.symm
        exact ⟨hPQ'.1, rfl⟩
      · rintro ⟨hPp, hpy⟩
        subst hpy
        have hpx : p.1 ∈ Xs := List.mem_filter.mpr ⟨mem_allWords.mpr hp1, hPp⟩
        rcases hmem_sl p.1 p.2 hpx hy with ⟨_, _, hS, hpt, _⟩
        exact ⟨⟨hpt.trans hxt.symm, rfl⟩, hS⟩
    rw [hcongr]
    unfold allPairs
    rw [filter_flatMap_prod (allWords l) (allWords l) P (· == y)]
    have hfy : (allWords l).filter (· == y) = [y] :=
      filter_eq_singleton_of_nodup (allWords_nodup l) (mem_allWords.mpr hylen)
    rw [hfy]
    have : (Xs.flatMap fun x' => [(x', y)]).length = Xs.length := by
      induction Xs with
      | nil => simp
      | cons _ xs ih => simp [List.flatMap_cons, ih]
    exact this
  have hcountA_succ : ∀ x ∈ Xs, ∀ y ∈ Ys,
      countA l S (t + 1) x y = (Xs.filter fun x' => bitAt t x' == bitAt t x).length := by
    intro x hx y hy
    rcases hmem_sl x y hx hy with ⟨hxlen, hylen, _, hxt, hyd⟩
    simp only [countA, pairsOf, List.filter_filter]
    have hcongr : (allPairs l).filter (fun p => (p.1.take (t + 1) == x.take (t + 1) && p.2 == y) && S p.1 p.2) =
        (allPairs l).filter (fun p => ((bitAt t p.1 == bitAt t x) && P p.1) && (p.2 == y)) := by
      apply List.filter_congr
      intro p hp
      rcases mem_allPairs.mp hp with ⟨hp1, hp2⟩
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨⟨hpt1, hpy⟩, hS⟩
        subst hpy
        have h1 : p.1.take t ++ [bitAt t p.1] = x.take t ++ [bitAt t x] := by
          rw [← take_succ_eq_bitAt t p.1 (by omega), ← take_succ_eq_bitAt t x (by omega)]
          exact hpt1
        have hlen_tk : (p.1.take t).length = (x.take t).length := by simp [hp1, hxlen]
        have hsplit := List.append_inj h1 hlen_tk
        have hpt : p.1.take t = u := hsplit.1.trans hxt
        have hbit : bitAt t p.1 = bitAt t x := (List.cons.inj hsplit.2).1
        have hP := hPQ (p.1, p.2) hp
        have hL : (S p.1 p.2 && (p.1.take t == u && p.2.drop (t + 1) == v)) = true := by
          simp [hS, hpt, hyd]
        rw [hL] at hP
        have hPQ' := Bool.and_eq_true _ _ |>.mp hP.symm
        exact ⟨⟨hbit, hPQ'.1⟩, rfl⟩
      · rintro ⟨⟨hbit, hPp⟩, hpy⟩
        subst hpy
        have hpx : p.1 ∈ Xs := List.mem_filter.mpr ⟨mem_allWords.mpr hp1, hPp⟩
        rcases hmem_sl p.1 p.2 hpx hy with ⟨_, _, hS, hpt, _⟩
        refine ⟨⟨?_, rfl⟩, hS⟩
        rw [take_succ_eq_bitAt t p.1 (by omega), take_succ_eq_bitAt t x (by omega),
            hpt, hxt, hbit]
    rw [hcongr]
    unfold allPairs
    rw [filter_flatMap_prod (allWords l) (allWords l) (fun x' => bitAt t x' == bitAt t x && P x') (· == y)]
    have hfy : (allWords l).filter (· == y) = [y] :=
      filter_eq_singleton_of_nodup (allWords_nodup l) (mem_allWords.mpr hylen)
    rw [hfy, ← List.filter_filter]
    have : ((Xs.filter fun x' => bitAt t x' == bitAt t x).flatMap fun x' => [(x', y)]).length =
        (Xs.filter fun x' => bitAt t x' == bitAt t x).length := by
      generalize Xs.filter (fun x' => bitAt t x' == bitAt t x) = zs
      induction zs with
      | nil => simp
      | cons _ zs ih => simp [List.flatMap_cons, ih]
    exact this
  have hcountB_succ : ∀ x ∈ Xs, ∀ y ∈ Ys, countB l S (t + 1) x y = Ys.length := by
    intro x hx y hy
    rcases hmem_sl x y hx hy with ⟨hxlen, _, _, hxt, hyd⟩
    simp only [countB, pairsOf, List.filter_filter]
    have hcongr : (allPairs l).filter (fun p => (p.1 == x && p.2.drop (t + 1) == y.drop (t + 1)) && S p.1 p.2) =
        (allPairs l).filter (fun p => (p.1 == x) && Q p.2) := by
      apply List.filter_congr
      intro p hp
      rcases mem_allPairs.mp hp with ⟨hp1, hp2⟩
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨⟨hpx, hpd⟩, hS⟩
        subst hpx
        have hP := hPQ (p.1, p.2) hp
        have hL : (S p.1 p.2 && (p.1.take t == u && p.2.drop (t + 1) == v)) = true := by
          simp [hS, hxt, hpd, hyd]
        rw [hL] at hP
        have hPQ' := Bool.and_eq_true _ _ |>.mp hP.symm
        exact ⟨rfl, hPQ'.2⟩
      · rintro ⟨hpx, hQp⟩
        subst hpx
        have hpy : p.2 ∈ Ys := List.mem_filter.mpr ⟨mem_allWords.mpr hp2, hQp⟩
        rcases hmem_sl p.1 p.2 hx hpy with ⟨_, _, hS, _, hpd⟩
        exact ⟨⟨rfl, hpd.trans hyd.symm⟩, hS⟩
    rw [hcongr]
    unfold allPairs
    rw [filter_flatMap_prod (allWords l) (allWords l) (· == x) Q]
    have hfx : (allWords l).filter (· == x) = [x] :=
      filter_eq_singleton_of_nodup (allWords_nodup l) (mem_allWords.mpr hxlen)
    rw [hfx]
    simp [Ys]
  have hcountB_t : ∀ x ∈ Xs, ∀ y ∈ Ys,
      countB l S t x y = (Ys.filter fun y' => bitAt t y' == bitAt t y).length := by
    intro x hx y hy
    rcases hmem_sl x y hx hy with ⟨hxlen, hylen, _, hxt, hyd⟩
    simp only [countB, pairsOf, List.filter_filter]
    have hcongr : (allPairs l).filter (fun p => (p.1 == x && p.2.drop t == y.drop t) && S p.1 p.2) =
        (allPairs l).filter (fun p => (p.1 == x) && ((bitAt t p.2 == bitAt t y) && Q p.2)) := by
      apply List.filter_congr
      intro p hp
      rcases mem_allPairs.mp hp with ⟨hp1, hp2⟩
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨⟨hpx, hpd⟩, hS⟩
        subst hpx
        rw [drop_eq_bitAt t p.2 (by omega), drop_eq_bitAt t y (by omega)] at hpd
        have hbit : bitAt t p.2 = bitAt t y := (List.cons.inj hpd).1
        have hpd1 : p.2.drop (t + 1) = v := (List.cons.inj hpd).2.trans hyd
        have hP := hPQ (p.1, p.2) hp
        have hL : (S p.1 p.2 && (p.1.take t == u && p.2.drop (t + 1) == v)) = true := by
          simp [hS, hxt, hpd1]
        rw [hL] at hP
        have hPQ' := Bool.and_eq_true _ _ |>.mp hP.symm
        exact ⟨rfl, hbit, hPQ'.2⟩
      · rintro ⟨hpx, hbit, hQp⟩
        subst hpx
        have hpy : p.2 ∈ Ys := List.mem_filter.mpr ⟨mem_allWords.mpr hp2, hQp⟩
        rcases hmem_sl p.1 p.2 hx hpy with ⟨_, _, hS, _, hpd1⟩
        refine ⟨⟨rfl, ?_⟩, hS⟩
        rw [drop_eq_bitAt t p.2 (by omega), drop_eq_bitAt t y (by omega),
            hpd1, hyd, hbit]
    rw [hcongr]
    unfold allPairs
    rw [filter_flatMap_prod (allWords l) (allWords l) (· == x) (fun y' => bitAt t y' == bitAt t y && Q y')]
    have hfx : (allWords l).filter (· == x) = [x] :=
      filter_eq_singleton_of_nodup (allWords_nodup l) (mem_allWords.mpr hxlen)
    rw [hfx, ← List.filter_filter]
    simp [Ys]
  have hLHS : listProd (sl.map fun p => countA l S t p.1 p.2 * countB l S (t + 1) p.1 p.2) =
      (Xs.length ^ Xs.length) ^ Ys.length * (Ys.length ^ Ys.length) ^ Xs.length := by
    have hmap : sl.map (fun p => countA l S t p.1 p.2 * countB l S (t + 1) p.1 p.2) =
        (Xs.flatMap fun x => Ys.map fun y => (x, y)).map (fun _ => Xs.length * Ys.length) := by
      rw [hsl_eq]
      apply List.map_congr_left
      intro p hp
      rw [List.mem_flatMap] at hp
      rcases hp with ⟨x, hx, hp2⟩
      rw [List.mem_map] at hp2
      rcases hp2 with ⟨y, hy, rfl⟩
      rw [hcountA_t x hx y hy, hcountB_succ x hx y hy]
    rw [hmap, listProd_flatMap_prod Xs Ys (fun _ => Xs.length) (fun _ => Ys.length),
        listProd_map_const, listProd_map_const]
  let a0 := (Xs.filter fun x => !bitAt t x).length
  let a1 := (Xs.filter fun x => bitAt t x).length
  let b0 := (Ys.filter fun y => !bitAt t y).length
  let b1 := (Ys.filter fun y => bitAt t y).length
  have ha : a0 + a1 = Xs.length := by
    rw [Nat.add_comm]; exact listSum_filter_add_neg Xs (fun x => bitAt t x)
  have hb : b0 + b1 = Ys.length := by
    rw [Nat.add_comm]; exact listSum_filter_add_neg Ys (fun y => bitAt t y)
  have hRHS : listProd (sl.map fun p => countA l S (t + 1) p.1 p.2 * countB l S t p.1 p.2) =
      (a0 ^ a0 * a1 ^ a1) ^ Ys.length * (b0 ^ b0 * b1 ^ b1) ^ Xs.length := by
    have hmap : sl.map (fun p => countA l S (t + 1) p.1 p.2 * countB l S t p.1 p.2) =
        (Xs.flatMap fun x => Ys.map fun y => (x, y)).map
          (fun p => (Xs.filter fun x' => bitAt t x' == bitAt t p.1).length *
                    (Ys.filter fun y' => bitAt t y' == bitAt t p.2).length) := by
      rw [hsl_eq]
      apply List.map_congr_left
      intro p hp
      rw [List.mem_flatMap] at hp
      rcases hp with ⟨x, hx, hp2⟩
      rw [List.mem_map] at hp2
      rcases hp2 with ⟨y, hy, rfl⟩
      rw [hcountA_succ x hx y hy, hcountB_t x hx y hy]
    rw [hmap, listProd_flatMap_prod Xs Ys
      (fun x => (Xs.filter fun x' => bitAt t x' == bitAt t x).length)
      (fun y => (Ys.filter fun y' => bitAt t y' == bitAt t y).length),
      listProd_bit_counts Xs t, listProd_bit_counts Ys t]
  have hconst : (a0 = 0 ∨ a1 = 0) ∨ (b0 = 0 ∨ b1 = 0) := by
    by_cases hA : a0 = 0 ∨ a1 = 0
    · exact Or.inl hA
    · right
      by_cases hB : b0 = 0 ∨ b1 = 0
      · exact hB
      · exfalso
        have ha0 : 0 < a0 := Nat.pos_of_ne_zero (fun h => hA (Or.inl h))
        have ha1 : 0 < a1 := Nat.pos_of_ne_zero (fun h => hA (Or.inr h))
        have hb0 : 0 < b0 := Nat.pos_of_ne_zero (fun h => hB (Or.inl h))
        have hb1 : 0 < b1 := Nat.pos_of_ne_zero (fun h => hB (Or.inr h))
        have hne_list : ∀ {zs : List (List Bool)}, 0 < zs.length → ∃ z, z ∈ zs := by
          intro zs hpos; cases zs with
          | nil => simp at hpos
          | cons z _ => exact ⟨z, by simp⟩
        obtain ⟨x0, hx0⟩ := hne_list ha0
        obtain ⟨x1, hx1⟩ := hne_list ha1
        obtain ⟨y0, hy0⟩ := hne_list hb0
        obtain ⟨y1, hy1⟩ := hne_list hb1
        have hx0' := List.mem_filter.mp hx0
        have hx1' := List.mem_filter.mp hx1
        have hy0' := List.mem_filter.mp hy0
        have hy1' := List.mem_filter.mp hy1
        have bx0 : bitAt t x0 = false := by cases h : bitAt t x0 <;> simp [h] at hx0' ⊢
        have bx1 : bitAt t x1 = true := hx1'.2
        have by0 : bitAt t y0 = false := by cases h : bitAt t y0 <;> simp [h] at hy0' ⊢
        have by1 : bitAt t y1 = true := hy1'.2
        rcases hmem_sl x0 y0 hx0'.1 hy0'.1 with ⟨lx0, ly0, hS00, tx0, dy0⟩
        rcases hmem_sl x1 y0 hx1'.1 hy0'.1 with ⟨lx1, _, hS10, tx1, _⟩
        rcases hmem_sl x0 y1 hx0'.1 hy1'.1 with ⟨_, ly1, hS01, _, dy1⟩
        rcases hmem_sl x1 y1 hx1'.1 hy1'.1 with ⟨_, _, hS11, _, _⟩
        have h4 := ip4_four_corner t x0 x1 y0 y1 (by omega) (by omega) (by omega) (by omega)
          (tx0.trans tx1.symm) (dy0.trans dy1.symm)
        rw [bx0, bx1, by0, by1] at h4
        have hm1 := hMono x0 x1 y0 y0 lx0 lx1 ly0 ly0 hS00 hS10
        have hm2 := hMono x0 x0 y0 y1 lx0 lx0 ly0 ly1 hS00 hS01
        have hm3 := hMono x0 x1 y0 y1 lx0 lx1 ly0 ly1 hS00 hS11
        have hip4_false : ip4 x0 x1 y0 y1 = false := by
          simp only [ip4, ← hm1, ← hm2, ← hm3]
          cases ip x0 y0 <;> rfl
        rw [hip4_false] at h4
        exact Bool.false_ne_true h4
  rw [hLHS, hRHS, hlen_sl]
  cases hconst with
  | inl hA =>
    have hXeq : Xs.length ^ Xs.length = a0 ^ a0 * a1 ^ a1 := by
      cases hA with
      | inl h0 => rw [← ha, h0]; simp
      | inr h1 => rw [← ha, h1]; simp
    have hYle : Ys.length ^ Ys.length ≤ 2 ^ Ys.length * (b0 ^ b0 * b1 ^ b1) := by
      rw [← hb]; simpa [Nat.mul_assoc] using binary_entropy_nat b0 b1
    have hYp : (Ys.length ^ Ys.length) ^ Xs.length ≤
        2 ^ (Xs.length * Ys.length) * (b0 ^ b0 * b1 ^ b1) ^ Xs.length := by
      calc
        (Ys.length ^ Ys.length) ^ Xs.length
            ≤ (2 ^ Ys.length * (b0 ^ b0 * b1 ^ b1)) ^ Xs.length :=
              pow_le_pow_of_le_left_nat hYle Xs.length
        _ = (2 ^ Ys.length) ^ Xs.length * (b0 ^ b0 * b1 ^ b1) ^ Xs.length := Nat.mul_pow _ _ _
        _ = 2 ^ (Xs.length * Ys.length) * (b0 ^ b0 * b1 ^ b1) ^ Xs.length := by
              rw [← Nat.pow_mul, Nat.mul_comm Ys.length Xs.length]
    rw [hXeq]
    calc
      (a0 ^ a0 * a1 ^ a1) ^ Ys.length * (Ys.length ^ Ys.length) ^ Xs.length
          ≤ (a0 ^ a0 * a1 ^ a1) ^ Ys.length *
              (2 ^ (Xs.length * Ys.length) * (b0 ^ b0 * b1 ^ b1) ^ Xs.length) :=
            Nat.mul_le_mul_left _ hYp
      _ = 2 ^ (Xs.length * Ys.length) *
            ((a0 ^ a0 * a1 ^ a1) ^ Ys.length * (b0 ^ b0 * b1 ^ b1) ^ Xs.length) := by ac_rfl
  | inr hB =>
    have hYeq : Ys.length ^ Ys.length = b0 ^ b0 * b1 ^ b1 := by
      cases hB with
      | inl h0 => rw [← hb, h0]; simp
      | inr h1 => rw [← hb, h1]; simp
    have hXle : Xs.length ^ Xs.length ≤ 2 ^ Xs.length * (a0 ^ a0 * a1 ^ a1) := by
      rw [← ha]; simpa [Nat.mul_assoc] using binary_entropy_nat a0 a1
    have hXp : (Xs.length ^ Xs.length) ^ Ys.length ≤
        2 ^ (Xs.length * Ys.length) * (a0 ^ a0 * a1 ^ a1) ^ Ys.length := by
      calc
        (Xs.length ^ Xs.length) ^ Ys.length
            ≤ (2 ^ Xs.length * (a0 ^ a0 * a1 ^ a1)) ^ Ys.length :=
              pow_le_pow_of_le_left_nat hXle Ys.length
        _ = (2 ^ Xs.length) ^ Ys.length * (a0 ^ a0 * a1 ^ a1) ^ Ys.length := Nat.mul_pow _ _ _
        _ = 2 ^ (Xs.length * Ys.length) * (a0 ^ a0 * a1 ^ a1) ^ Ys.length := by
              rw [← Nat.pow_mul]
    rw [hYeq]
    calc
      (Xs.length ^ Xs.length) ^ Ys.length * (b0 ^ b0 * b1 ^ b1) ^ Xs.length
          ≤ (2 ^ (Xs.length * Ys.length) * (a0 ^ a0 * a1 ^ a1) ^ Ys.length) *
              (b0 ^ b0 * b1 ^ b1) ^ Xs.length :=
            Nat.mul_le_mul_right _ hXp
      _ = 2 ^ (Xs.length * Ys.length) *
            ((a0 ^ a0 * a1 ^ a1) ^ Ys.length * (b0 ^ b0 * b1 ^ b1) ^ Xs.length) := by ac_rfl

theorem pivot_entropy_step
    (l : Nat) (S : List Bool → List Bool → Bool)
    (hRect : IsTriangularRect l S) (hMono : IsMonoIP l S)
    (t : Nat) (ht : t < l) :
    listProd ((pairsOf l S).map fun p => countA l S t p.1 p.2 * countB l S (t + 1) p.1 p.2) ≤
      2 ^ (pairsOf l S).length *
      listProd ((pairsOf l S).map fun p => countA l S (t + 1) p.1 p.2 * countB l S t p.1 p.2) := by
  let keys := (allWords t).flatMap fun u => (allWords (l - (t + 1))).map fun v => (u, v)
  have hnd : keys.Nodup := prod_nodup (allWords_nodup t) (allWords_nodup (l - (t + 1)))
  let keyOf : List Bool × List Bool → List Bool × List Bool :=
    fun p => (p.1.take t, p.2.drop (t + 1))
  have hcov : ∀ p ∈ pairsOf l S, keyOf p ∈ keys := by
    intro p hp
    rcases mem_pairsOf.mp hp with ⟨hx, hy, _⟩
    simp only [keys, keyOf, List.mem_flatMap, List.mem_map, mem_allWords]
    refine ⟨p.1.take t, ?_, p.2.drop (t + 1), ?_, rfl⟩
    · simp [hx]; omega
    · simp [hy]
  have hfilt_eq : ∀ uv : List Bool × List Bool,
      ((pairsOf l S).filter fun p => keyOf p == uv) =
      ((pairsOf l S).filter fun p => p.1.take t == uv.1 && p.2.drop (t + 1) == uv.2) := by
    intro uv
    apply List.filter_congr
    intro p _
    simp only [keyOf]
    cases uv with | mk u v => rfl
  have hsum : listSum (keys.map fun uv => ((pairsOf l S).filter fun p => keyOf p == uv).length) =
      (pairsOf l S).length := listSum_partition keys hnd (pairsOf l S) keyOf hcov
  have hLHS : listProd ((pairsOf l S).map fun p => countA l S t p.1 p.2 * countB l S (t + 1) p.1 p.2) =
      listProd (keys.map fun uv =>
        listProd (((pairsOf l S).filter fun p => keyOf p == uv).map
          fun p => countA l S t p.1 p.2 * countB l S (t + 1) p.1 p.2)) :=
    (listProd_partition keys hnd (pairsOf l S) keyOf _ hcov).symm
  have hRHS : listProd ((pairsOf l S).map fun p => countA l S (t + 1) p.1 p.2 * countB l S t p.1 p.2) =
      listProd (keys.map fun uv =>
        listProd (((pairsOf l S).filter fun p => keyOf p == uv).map
          fun p => countA l S (t + 1) p.1 p.2 * countB l S t p.1 p.2)) :=
    (listProd_partition keys hnd (pairsOf l S) keyOf _ hcov).symm
  rw [hLHS, hRHS, ← hsum, ← listProd_map_pow_two]
  rw [← listProd_map_mul_fn keys]
  apply listProd_le_of_forall_le
  intro uv _
  rw [hfilt_eq uv]
  exact slice_entropy_step l S hRect hMono t ht uv.1 uv.2

theorem two_chain_prod_le
    (l : Nat) (S : List Bool → List Bool → Bool)
    (hRect : IsTriangularRect l S) (hMono : IsMonoIP l S) :
    listProd ((pairsOf l S).map fun p => rowCount l S p.1 * colCount l S p.2) ≤
      2 ^ (l * (pairsOf l S).length) := by
  let ps := pairsOf l S
  have hstep : listProd ((List.range l).map fun t =>
        listProd (ps.map fun p => countA l S t p.1 p.2 * countB l S (t + 1) p.1 p.2)) ≤
      listProd ((List.range l).map fun t =>
        2 ^ ps.length *
        listProd (ps.map fun p => countA l S (t + 1) p.1 p.2 * countB l S t p.1 p.2)) := by
    apply listProd_le_of_forall_le
    intro t ht
    exact pivot_entropy_step l S hRect hMono t (List.mem_range.mp ht)
  rw [listProd_map_mul_fn (List.range l), listProd_map_const, List.length_range,
      ← Nat.pow_mul, Nat.mul_comm ps.length l] at hstep
  rw [listProd_swap (List.range l) ps, listProd_swap (List.range l) ps] at hstep
  let K := listProd (ps.map fun p =>
    listProd ((List.range l).map fun t => countA l S (t + 1) p.1 p.2 * countB l S t p.1 p.2))
  have hLHS_eq : listProd (ps.map fun p =>
      listProd ((List.range l).map fun t => countA l S t p.1 p.2 * countB l S (t + 1) p.1 p.2)) =
      listProd (ps.map fun p => rowCount l S p.1 * colCount l S p.2) * K := by
    rw [← listProd_map_mul_fn ps]
    congr 1
    apply List.map_congr_left
    intro p hp
    rcases mem_pairsOf.mp hp with ⟨hx, hy, _⟩
    have hA0 : countA l S 0 p.1 p.2 = colCount l S p.2 := by
      simp [countA, colCount]
    have hAl : countA l S l p.1 p.2 = 1 := by
      simp only [countA]
      have hcongr : (pairsOf l S).filter (fun q => q.1.take l == p.1.take l && q.2 == p.2) =
          (pairsOf l S).filter (· == p) := by
        apply List.filter_congr
        intro q hq
        rcases mem_pairsOf.mp hq with ⟨hq1, _, _⟩
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        cases q; cases p; rfl
      rw [hcongr, filter_eq_singleton_of_nodup (pairsOf_nodup l S) hp]; rfl
    have hB0 : countB l S 0 p.1 p.2 = 1 := by
      simp only [countB]
      have hcongr : (pairsOf l S).filter (fun q => q.1 == p.1 && q.2.drop 0 == p.2.drop 0) =
          (pairsOf l S).filter (· == p) := by
        apply List.filter_congr
        intro q _
        cases q; cases p; rfl
      rw [hcongr, filter_eq_singleton_of_nodup (pairsOf_nodup l S) hp]; rfl
    have hBl : countB l S l p.1 p.2 = rowCount l S p.1 := by
      simp only [countB, rowCount]
      congr 1; apply List.filter_congr
      intro q hq
      rcases mem_pairsOf.mp hq with ⟨_, hq2, _⟩
      rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
      simp
    have htelA := listProd_telescope l (fun t => countA l S t p.1 p.2)
    rw [hA0, hAl, Nat.one_mul] at htelA
    have htelB := listProd_telescope l (fun t => countB l S t p.1 p.2)
    rw [hB0, hBl, Nat.one_mul] at htelB
    rw [listProd_map_mul_fn (List.range l), listProd_map_mul_fn (List.range l)]
    rw [← htelA, htelB]
    ac_rfl
  have hKpos : 0 < K := by
    apply listProd_pos_of_forall
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    apply listProd_pos_of_forall
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨t, _, rfl⟩
    have hposA : 0 < countA l S (t + 1) p.1 p.2 := by
      simp only [countA]
      have hmem : p ∈ (pairsOf l S).filter (fun q => q.1.take (t + 1) == p.1.take (t + 1) && q.2 == p.2) := by
        rw [List.mem_filter]; exact ⟨hp, by simp⟩
      exact List.length_pos_of_mem hmem
    have hposB : 0 < countB l S t p.1 p.2 := by
      simp only [countB]
      have hmem : p ∈ (pairsOf l S).filter (fun q => q.1 == p.1 && q.2.drop t == p.2.drop t) := by
        rw [List.mem_filter]; exact ⟨hp, by simp⟩
      exact List.length_pos_of_mem hmem
    exact Nat.mul_pos hposA hposB
  rw [hLHS_eq] at hstep
  rw [Nat.mul_comm (2 ^ (l * ps.length)) K] at hstep
  exact Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_comm] using hstep) hKpos

def witnessTriRect2 : List Bool → List Bool → Bool
  | [false, _], [_, false] => true
  | [true, false], [false, true] => true
  | _, _ => false

theorem thm_triangular_rectangle_three_halves :
    (∀ (l : Nat) (S : List Bool → List Bool → Bool),
      IsTriangularRect l S → IsMonoIP l S →
      (pairsOf l S).length * (pairsOf l S).length ≤ 8 ^ l) ∧
    (IsTriangularRect 2 witnessTriRect2 ∧ IsMonoIP 2 witnessTriRect2 ∧
      (pairsOf 2 witnessTriRect2).length = 5 ∧ 2 ^ 2 < (pairsOf 2 witnessTriRect2).length ∧
      witnessTriRect2 [false, false] [false, false] = true ∧
      witnessTriRect2 [true, false] [false, true] = true ∧
      witnessTriRect2 [true, false] [false, false] = false) := by
  refine ⟨?_, ?_⟩
  · intro l S hRect hMono
    let ps := pairsOf l S
    let M := ps.length
    by_cases hM : M = 0
    · simp [M, ps] at hM; simp [hM]
    · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
      have hcovX : ∀ p ∈ ps, p.1 ∈ allWords l := fun p hp =>
        mem_allWords.mpr (mem_pairsOf.mp hp).1
      have hcovY : ∀ p ∈ ps, p.2 ∈ allWords l := fun p hp =>
        mem_allWords.mpr (mem_pairsOf.mp hp).2.1
      have hsumX : listSum ((allWords l).map (rowCount l S)) = M :=
        listSum_partition (allWords l) (allWords_nodup l) ps Prod.fst hcovX
      have hsumY : listSum ((allWords l).map (colCount l S)) = M :=
        listSum_partition (allWords l) (allWords_nodup l) ps Prod.snd hcovY
      have hprodX : listProd (ps.map fun p => rowCount l S p.1) =
          listProd (((allWords l).map (rowCount l S)).map fun r => r ^ r) := by
        rw [← listProd_partition (allWords l) (allWords_nodup l) ps Prod.fst
          (fun p => rowCount l S p.1) hcovX, List.map_map]
        congr 1
        apply List.map_congr_left
        intro x _
        have hmap : (ps.filter fun p => p.1 == x).map (fun p => rowCount l S p.1) =
            (ps.filter fun p => p.1 == x).map (fun _ => rowCount l S x) := by
          apply List.map_congr_left
          intro p hp
          have heq : p.1 = x := beq_iff_eq.mp (List.mem_filter.mp hp).2
          rw [heq]
        rw [hmap, listProd_map_const]
        rfl
      have hprodY : listProd (ps.map fun p => colCount l S p.2) =
          listProd (((allWords l).map (colCount l S)).map fun c => c ^ c) := by
        rw [← listProd_partition (allWords l) (allWords_nodup l) ps Prod.snd
          (fun p => colCount l S p.2) hcovY, List.map_map]
        congr 1
        apply List.map_congr_left
        intro y _
        have hmap : (ps.filter fun p => p.2 == y).map (fun p => colCount l S p.2) =
            (ps.filter fun p => p.2 == y).map (fun _ => colCount l S y) := by
          apply List.map_congr_left
          intro p hp
          have heq : p.2 = y := beq_iff_eq.mp (List.mem_filter.mp hp).2
          rw [heq]
        rw [hmap, listProd_map_const]
        rfl
      have hJX := uniform_jensen_nat ((allWords l).map (rowCount l S))
      have hJY := uniform_jensen_nat ((allWords l).map (colCount l S))
      rw [List.length_map, allWords_length, hsumX, ← hprodX] at hJX
      rw [List.length_map, allWords_length, hsumY, ← hprodY] at hJY
      have hmul := Nat.mul_le_mul hJX hJY
      have hchain := two_chain_prod_le l S hRect hMono
      rw [listProd_map_mul_fn ps] at hchain
      have hstep : (M * M) ^ M ≤ (8 ^ l) ^ M := by
        calc
          (M * M) ^ M = M ^ M * M ^ M := Nat.mul_pow M M M
          _ ≤ ((2 ^ l) ^ M * listProd (ps.map fun p => rowCount l S p.1)) *
              ((2 ^ l) ^ M * listProd (ps.map fun p => colCount l S p.2)) := hmul
          _ = ((2 ^ l) ^ M * (2 ^ l) ^ M) *
              (listProd (ps.map fun p => rowCount l S p.1) *
               listProd (ps.map fun p => colCount l S p.2)) := by ac_rfl
          _ ≤ ((2 ^ l) ^ M * (2 ^ l) ^ M) * 2 ^ (l * M) :=
              Nat.mul_le_mul_left _ hchain
          _ = (8 ^ l) ^ M := by
              rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
              rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_mul]
              congr 1
              omega
      exact le_of_pow_le_pow_nat hMpos hstep
  · refine ⟨?_, ?_, by decide, by decide, rfl, rfl, rfl⟩
    · intro t ht x x' y y' hx hx' hy hy' hS1 hS2 htk hdr
      cases x with | nil => simp at hx | cons x0 xr =>
      cases xr with | nil => simp at hx | cons x1 xr2 =>
      cases xr2 with | cons _ _ => simp at hx | nil =>
      cases x' with | nil => simp at hx' | cons x0' xr' =>
      cases xr' with | nil => simp at hx' | cons x1' xr2' =>
      cases xr2' with | cons _ _ => simp at hx' | nil =>
      cases y with | nil => simp at hy | cons y0 yr =>
      cases yr with | nil => simp at hy | cons y1 yr2 =>
      cases yr2 with | cons _ _ => simp at hy | nil =>
      cases y' with | nil => simp at hy' | cons y0' yr' =>
      cases yr' with | nil => simp at hy' | cons y1' yr2' =>
      cases yr2' with | cons _ _ => simp at hy' | nil =>
      cases t with
      | zero =>
        cases x0 <;> cases x1 <;> cases x0' <;> cases x1' <;>
          cases y0 <;> cases y1 <;> cases y0' <;> cases y1' <;>
          simp [witnessTriRect2] at hS1 hS2 hdr ⊢
      | succ t' =>
        cases t' with
        | zero =>
          cases x0 <;> cases x1 <;> cases x0' <;> cases x1' <;>
            cases y0 <;> cases y1 <;> cases y0' <;> cases y1' <;>
            simp [witnessTriRect2] at hS1 hS2 htk ⊢
        | succ _ => omega
    · intro x x' y y' hx hx' hy hy' hS1 hS2
      cases x with | nil => simp at hx | cons x0 xr =>
      cases xr with | nil => simp at hx | cons x1 xr2 =>
      cases xr2 with | cons _ _ => simp at hx | nil =>
      cases x' with | nil => simp at hx' | cons x0' xr' =>
      cases xr' with | nil => simp at hx' | cons x1' xr2' =>
      cases xr2' with | cons _ _ => simp at hx' | nil =>
      cases y with | nil => simp at hy | cons y0 yr =>
      cases yr with | nil => simp at hy | cons y1 yr2 =>
      cases yr2 with | cons _ _ => simp at hy | nil =>
      cases y' with | nil => simp at hy' | cons y0' yr' =>
      cases yr' with | nil => simp at hy' | cons y1' yr2' =>
      cases yr2' with | cons _ _ => simp at hy' | nil =>
      cases x0 <;> cases x1 <;> cases x0' <;> cases x1' <;>
        cases y0 <;> cases y1 <;> cases y0' <;> cases y1' <;>
        simp [witnessTriRect2, ip] at hS1 hS2 ⊢

/-! ==========================================================================
    SECTION 2: DOUBLED-GRAPH EARLIEST-INTERSECTION THINNING (`k ≤ 2p`)
    AND SHARP 5-TICK DAG TIGHTNESS WITNESS (`k = 2, p = 1`)
    ========================================================================== -/

inductive StrictlyInc : List Nat → Prop where
  | nil : StrictlyInc []
  | single (x : Nat) : StrictlyInc [x]
  | cons {x y : Nat} {xs : List Nat} (hlt : x < y) (hrest : StrictlyInc (y :: xs)) :
      StrictlyInc (x :: y :: xs)

theorem strictlyInc_head_lt {x : Nat} {xs : List Nat} (h : StrictlyInc (x :: xs)) :
    ∀ y ∈ xs, x < y := by
  induction xs generalizing x with
  | nil => intro _ hy; simp at hy
  | cons z zs ih =>
    cases h with
    | cons hlt hrest =>
      intro y hy
      cases List.mem_cons.mp hy with
      | inl heq => exact heq ▸ hlt
      | inr hzs => exact Nat.lt_trans hlt (ih hrest y hzs)

theorem mem_takeWhile_le_of_strictlyInc {xs : List Nat} (hinc : StrictlyInc xs)
    {t : Nat} (ht : t ∈ xs) : t ∈ xs.takeWhile (· ≤ t) := by
  induction hinc with
  | nil => simp at ht
  | single x =>
    have hx : t = x := List.mem_singleton.mp ht
    subst hx; simp [List.takeWhile]
  | cons hlt hrest ih =>
    rename_i x y rest
    cases List.mem_cons.mp ht with
    | inl htx =>
      subst htx
      simp [List.takeWhile]
    | inr hmem =>
      have hxt : x < t := strictlyInc_head_lt (StrictlyInc.cons hlt hrest) t hmem
      have hle : decide (x ≤ t) = true := decide_eq_true (Nat.le_of_lt hxt)
      simp only [List.takeWhile, hle]
      exact List.mem_cons_of_mem x (ih hmem)

theorem takeWhile_le_bound {xs : List Nat} {t s : Nat} (hs : s ∈ xs.takeWhile (· ≤ t)) :
    s ∈ xs ∧ s ≤ t := by
  induction xs with
  | nil => simp [List.takeWhile] at hs
  | cons x xs ih =>
    by_cases hx : x ≤ t
    · have hdec : decide (x ≤ t) = true := decide_eq_true hx
      simp only [List.takeWhile, hdec] at hs
      cases List.mem_cons.mp hs with
      | inl heq => exact ⟨by simp [heq], heq ▸ hx⟩
      | inr hrest =>
        have hr := ih hrest
        exact ⟨List.mem_cons_of_mem x hr.1, hr.2⟩
    · have hdec : decide (x ≤ t) = false := decide_eq_false hx
      simp only [List.takeWhile, hdec] at hs
      simp at hs

theorem takeWhile_isPrefix {α : Type} (p : α → Bool) (xs : List α) :
    xs.takeWhile p <+: xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    cases hp : p x
    · exact ⟨x :: xs, by simp [List.takeWhile, hp]⟩
    · obtain ⟨suf, hsuf⟩ := ih
      exact ⟨suf, by simp [List.takeWhile, hp, hsuf]⟩

abbrev ArmPair := List Nat × List Nat

def ArmsDisjoint (getArm : ArmPair → List Nat) (ps : List ArmPair) : Prop :=
  ∀ (i j : Nat) (hi : i < ps.length) (hj : j < ps.length),
    i ≠ j → ∀ t, t ∈ getArm ps[i] → t ∉ getArm ps[j]

def EachMeets (ps : List ArmPair) : Prop :=
  ∀ p ∈ ps, ∃ t, t ∈ p.1 ∧ t ∈ p.2

def AllStrictlyInc (ps : List ArmPair) : Prop :=
  ∀ p ∈ ps, StrictlyInc p.1 ∧ StrictlyInc p.2

def allCrossTicks (ps : List ArmPair) : List Nat :=
  ps.flatMap fun p => p.1.filter fun t => ps.any fun q => q.2.contains t

theorem mem_allCrossTicks {ps : List ArmPair} {t : Nat} :
    t ∈ allCrossTicks ps ↔ (∃ p ∈ ps, t ∈ p.1) ∧ (∃ q ∈ ps, t ∈ q.2) := by
  simp only [allCrossTicks, List.mem_flatMap, List.mem_filter, List.any_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨p, hp, ht, q, hq, htq⟩; exact ⟨⟨p, hp, ht⟩, ⟨q, hq, htq⟩⟩
  · rintro ⟨⟨p, hp, ht⟩, ⟨q, hq, htq⟩⟩; exact ⟨p, hp, ht, q, hq, htq⟩

def listMin : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: xs => min x (listMin (y :: xs))

theorem listMin_mem : ∀ {xs : List Nat}, xs ≠ [] → listMin xs ∈ xs := by
  intro xs
  induction xs with
  | nil => intro h; exact False.elim (h rfl)
  | cons x rest ih =>
    cases rest with
    | nil => intro _; simp [listMin]
    | cons y ys =>
      intro _
      simp only [listMin]
      have hmem := ih (by simp)
      by_cases hle : x ≤ listMin (y :: ys)
      · rw [Nat.min_eq_left hle]; simp
      · rw [Nat.min_eq_right (Nat.le_of_not_ge hle)]
        exact List.mem_cons_of_mem x hmem

theorem listMin_le : ∀ {xs : List Nat} {a : Nat}, a ∈ xs → listMin xs ≤ a := by
  intro xs
  induction xs with
  | nil => intro _ ha; simp at ha
  | cons x rest ih =>
    cases rest with
    | nil =>
      intro a ha
      have : a = x := List.mem_singleton.mp ha
      simp [listMin, this]
    | cons y ys =>
      intro a ha
      simp only [listMin]
      cases List.mem_cons.mp ha with
      | inl heq => subst heq; exact Nat.min_le_left _ _
      | inr hrest => exact Nat.le_trans (Nat.min_le_right _ _) (ih hrest)

structure ThinMeeting where
  redArm : List Nat
  blueArm : List Nat
  meetTick : Nat

def meetingTicks (m : ThinMeeting) : List Nat := m.redArm ++ m.blueArm

def MeetingsDisjoint (ms : List ThinMeeting) : Prop :=
  ∀ (i j : Nat) (hi : i < ms.length) (hj : j < ms.length),
    i ≠ j → ∀ t, t ∈ meetingTicks ms[i] → t ∉ meetingTicks ms[j]

theorem armsDisjoint_cons_inv {getArm : ArmPair → List Nat} {p : ArmPair} {ps : List ArmPair}
    (h : ArmsDisjoint getArm (p :: ps)) :
    (∀ q ∈ ps, ∀ t, t ∈ getArm p → t ∉ getArm q) ∧ ArmsDisjoint getArm ps := by
  constructor
  · intro q hq t htp htq
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq
    exact h 0 (idx + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hidx) (by omega) t htp htq
  · intro i j hi hj hne t hti htj
    exact h (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega) t hti htj

theorem armsDisjoint_cons {getArm : ArmPair → List Nat} {p : ArmPair} {ps : List ArmPair}
    (hhead : ∀ q ∈ ps, ∀ t, t ∈ getArm p → t ∉ getArm q)
    (hrest : ArmsDisjoint getArm ps) : ArmsDisjoint getArm (p :: ps) := by
  intro i j hi hj hne t hti htj
  cases i with
  | zero =>
    cases j with
    | zero => exact hne rfl
    | succ j' =>
      have hj' : j' < ps.length := Nat.lt_of_succ_lt_succ hj
      exact hhead ps[j'] (List.getElem_mem hj') t hti htj
  | succ i' =>
    cases j with
    | zero =>
      have hi' : i' < ps.length := Nat.lt_of_succ_lt_succ hi
      exact hhead ps[i'] (List.getElem_mem hi') t htj hti
    | succ j' =>
      exact hrest i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega) t hti htj

theorem armsDisjoint_filter {getArm : ArmPair → List Nat} (keep : ArmPair → Bool) :
    ∀ {ps : List ArmPair}, ArmsDisjoint getArm ps → ArmsDisjoint getArm (ps.filter keep) := by
  intro ps h
  induction ps with
  | nil => intro i _ hi; simp at hi
  | cons p ps ih =>
    have ⟨hhead, hrest⟩ := armsDisjoint_cons_inv h
    cases hk : keep p <;> simp only [List.filter, hk]
    · exact ih hrest
    · exact armsDisjoint_cons
        (fun q hq => hhead q (List.mem_filter.mp hq).1) (ih hrest)

theorem filter_contains_le_one {getArm : ArmPair → List Nat} {t : Nat} :
    ∀ {ps : List ArmPair}, ArmsDisjoint getArm ps →
      (ps.filter fun p => (getArm p).contains t).length ≤ 1 := by
  intro ps h
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have ⟨hhead, hrest⟩ := armsDisjoint_cons_inv h
    cases hc : (getArm p).contains t <;> simp only [List.filter, hc]
    · exact ih hrest
    · have htp : t ∈ getArm p := List.contains_iff_mem.mp hc
      have hnil : ps.filter (fun q => (getArm q).contains t) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        simp only [List.contains_iff_mem]
        exact hhead q hq t htp
      rw [hnil]; simp

theorem filter_or_len_le {α : Type} (xs : List α) (p q : α → Bool) :
    (xs.filter fun a => p a || q a).length ≤ (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a <;> cases hq : q a <;> simp [List.filter, hp, hq] <;> omega

def thinStep (ps : List ArmPair) : Option (ThinMeeting × List ArmPair) :=
  match allCrossTicks ps with
  | [] => none
  | c :: cs =>
    let t := listMin (c :: cs)
    let rArm := match ps.find? fun p => p.1.contains t with
      | some p => p.1
      | none => []
    let bArm := match ps.find? fun p => p.2.contains t with
      | some p => p.2
      | none => []
    let m : ThinMeeting :=
      { redArm := rArm.takeWhile (· ≤ t)
        blueArm := bArm.takeWhile (· ≤ t)
        meetTick := t }
    let ps' := ps.filter fun p => !(p.1.contains t) && !(p.2.contains t)
    some (m, ps')

def thinMeetingsAux : Nat → List ArmPair → List ThinMeeting
  | 0, _ => []
  | fuel + 1, ps =>
    match thinStep ps with
    | none => []
    | some (m, ps') => m :: thinMeetingsAux fuel ps'

def thinMeetings (ps : List ArmPair) : List ThinMeeting :=
  thinMeetingsAux ps.length ps

theorem find_some_of_exists {α : Type} {xs : List α} {p : α → Bool}
    (hex : ∃ a ∈ xs, p a = true) :
    ∃ a, xs.find? p = some a ∧ a ∈ xs ∧ p a = true := by
  induction xs with
  | nil => rcases hex with ⟨_, h, _⟩; simp at h
  | cons x xs ih =>
    cases hp : p x
    · simp only [List.find?, hp]
      rcases hex with ⟨a, ha, hpa⟩
      cases List.mem_cons.mp ha with
      | inl hax => subst hax; rw [hp] at hpa; exact False.elim (Bool.false_ne_true hpa)
      | inr haxs =>
        obtain ⟨b, hfb, hbm, hpb⟩ := ih ⟨a, haxs, hpa⟩
        exact ⟨b, hfb, List.mem_cons_of_mem x hbm, hpb⟩
    · exact ⟨x, by simp [List.find?, hp], by simp, hp⟩

def ValidMeetingFrom (ps : List ArmPair) (m : ThinMeeting) : Prop :=
  (∃ p ∈ ps, m.redArm <+: p.1) ∧
  (∃ q ∈ ps, m.blueArm <+: q.2) ∧
  m.meetTick ∈ m.redArm ∧ m.meetTick ∈ m.blueArm ∧
  (∀ s ∈ meetingTicks m, s ≤ m.meetTick)

theorem thinStep_spec {ps : List ArmPair}
    (hne : ps ≠ [])
    (hRed : ArmsDisjoint Prod.fst ps)
    (hBlue : ArmsDisjoint Prod.snd ps)
    (hMeet : EachMeets ps)
    (hInc : AllStrictlyInc ps) :
    ∃ m ps', thinStep ps = some (m, ps') ∧
      ValidMeetingFrom ps m ∧
      ps'.length < ps.length ∧
      ps.length ≤ ps'.length + 2 ∧
      (∀ q ∈ ps', q ∈ ps) ∧
      (∀ s ∈ meetingTicks m, ∀ q ∈ ps', s ∉ q.1 ∧ s ∉ q.2) := by
  have hcross_ne : allCrossTicks ps ≠ [] := by
    cases ps with
    | nil => exact False.elim (hne rfl)
    | cons p rest =>
      obtain ⟨t, htr, htb⟩ := hMeet p (by simp)
      have hmem : t ∈ allCrossTicks (p :: rest) :=
        mem_allCrossTicks.mpr ⟨⟨p, by simp, htr⟩, ⟨p, by simp, htb⟩⟩
      intro hnil; rw [hnil] at hmem; simp at hmem
  cases hct : allCrossTicks ps with
  | nil => exact False.elim (hcross_ne hct)
  | cons c cs =>
    let t := listMin (c :: cs)
    have ht_mem : t ∈ allCrossTicks ps := by
      rw [hct]; exact listMin_mem (by simp)
    have ht_min : ∀ s, s ∈ allCrossTicks ps → t ≤ s := by
      intro s hs; rw [hct] at hs; exact listMin_le hs
    rcases mem_allCrossTicks.mp ht_mem with ⟨⟨pR, hpR_mem, htR⟩, ⟨pB, hpB_mem, htB⟩⟩
    obtain ⟨pR', hfindR, hpR'_mem, htR'⟩ :=
      find_some_of_exists (p := fun p : ArmPair => p.1.contains t)
        ⟨pR, hpR_mem, List.contains_iff_mem.mpr htR⟩
    obtain ⟨pB', hfindB, hpB'_mem, htB'⟩ :=
      find_some_of_exists (p := fun p : ArmPair => p.2.contains t)
        ⟨pB, hpB_mem, List.contains_iff_mem.mpr htB⟩
    have htR'_mem : t ∈ pR'.1 := List.contains_iff_mem.mp htR'
    have htB'_mem : t ∈ pB'.2 := List.contains_iff_mem.mp htB'
    let m : ThinMeeting :=
      { redArm := pR'.1.takeWhile (· ≤ t)
        blueArm := pB'.2.takeWhile (· ≤ t)
        meetTick := t }
    let ps' := ps.filter fun p => !(p.1.contains t) && !(p.2.contains t)
    refine ⟨m, ps', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [thinStep, hct]
      change some ({ redArm := (match ps.find? fun (p : ArmPair) => p.1.contains t with | some p => p.1 | none => []).takeWhile (· ≤ t),
                     blueArm := (match ps.find? fun (p : ArmPair) => p.2.contains t with | some p => p.2 | none => []).takeWhile (· ≤ t),
                     meetTick := t }, ps') = some (m, ps')
      rw [hfindR, hfindB]
    · refine ⟨⟨pR', hpR'_mem, takeWhile_isPrefix _ _⟩,
              ⟨pB', hpB'_mem, takeWhile_isPrefix _ _⟩,
              mem_takeWhile_le_of_strictlyInc (hInc pR' hpR'_mem).1 htR'_mem,
              mem_takeWhile_le_of_strictlyInc (hInc pB' hpB'_mem).2 htB'_mem, ?_⟩
      intro s hs
      cases List.mem_append.mp hs with
      | inl hsr => exact (takeWhile_le_bound hsr).2
      | inr hsb => exact (takeWhile_le_bound hsb).2
    · have hsum := listSum_filter_add_neg ps (fun p => !(p.1.contains t) && !(p.2.contains t))
      have hdrop_pos : 0 < (ps.filter fun p => !(!(p.1.contains t) && !(p.2.contains t))).length := by
        apply List.length_pos_of_mem
        rw [List.mem_filter]
        exact ⟨hpR'_mem, by simp [htR'_mem]⟩
      dsimp only [ps']
      omega
    · have hsum := listSum_filter_add_neg ps (fun p => !(p.1.contains t) && !(p.2.contains t))
      have hneg_eq : (ps.filter fun p => !(!(p.1.contains t) && !(p.2.contains t))) =
          ps.filter fun p => p.1.contains t || p.2.contains t := by
        apply List.filter_congr; intro p _
        cases p.1.contains t <;> cases p.2.contains t <;> rfl
      have hor := filter_or_len_le ps (fun p => p.1.contains t) (fun p => p.2.contains t)
      have h1 := filter_contains_le_one (getArm := Prod.fst) (t := t) hRed
      have h2 := filter_contains_le_one (getArm := Prod.snd) (t := t) hBlue
      rw [hneg_eq] at hsum
      dsimp only [ps']
      omega
    · intro q hq; exact (List.mem_filter.mp hq).1
    · intro s hs q hq
      have hq_filt := List.mem_filter.mp hq
      have hq_mem : q ∈ ps := hq_filt.1
      have hq_noR : t ∉ q.1 := by
        intro hmem
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq_filt
        have htrue : q.1.contains t = true := List.contains_iff_mem.mpr hmem
        rw [htrue] at hq_filt
        exact Bool.false_ne_true hq_filt.2.1.symm
      have hq_noB : t ∉ q.2 := by
        intro hmem
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq_filt
        have htrue : q.2.contains t = true := List.contains_iff_mem.mpr hmem
        rw [htrue] at hq_filt
        exact Bool.false_ne_true hq_filt.2.2.symm
      cases List.mem_append.mp hs with
      | inl hsr =>
        have ⟨hsR, hst⟩ := takeWhile_le_bound hsr
        constructor
        · intro hsq1
          obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hpR'_mem
          obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem hq_mem
          have hij : i ≠ j := by
            intro heq; subst heq; rw [hpi] at hqj; exact hq_noR (hqj ▸ htR'_mem)
          exact hRed i j hi hj hij s (hpi ▸ hsR) (hqj ▸ hsq1)
        · intro hsq2
          by_cases heq : s = t
          · exact hq_noB (heq ▸ hsq2)
          · have hlt : s < t := Nat.lt_of_le_of_ne hst heq
            have hcross : s ∈ allCrossTicks ps :=
              mem_allCrossTicks.mpr ⟨⟨pR', hpR'_mem, hsR⟩, ⟨q, hq_mem, hsq2⟩⟩
            have hle := ht_min s hcross
            omega
      | inr hsb =>
        have ⟨hsB, hst⟩ := takeWhile_le_bound hsb
        constructor
        · intro hsq1
          by_cases heq : s = t
          · exact hq_noR (heq ▸ hsq1)
          · have hlt : s < t := Nat.lt_of_le_of_ne hst heq
            have hcross : s ∈ allCrossTicks ps :=
              mem_allCrossTicks.mpr ⟨⟨q, hq_mem, hsq1⟩, ⟨pB', hpB'_mem, hsB⟩⟩
            have hle := ht_min s hcross
            omega
        · intro hsq2
          obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hpB'_mem
          obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem hq_mem
          have hij : i ≠ j := by
            intro heq; subst heq; rw [hpi] at hqj; exact hq_noB (hqj ▸ htB'_mem)
          exact hBlue i j hi hj hij s (hpi ▸ hsB) (hqj ▸ hsq2)

theorem thinMeetingsAux_spec : ∀ fuel (ps : List ArmPair),
    ps.length ≤ fuel →
    ArmsDisjoint Prod.fst ps →
    ArmsDisjoint Prod.snd ps →
    EachMeets ps →
    AllStrictlyInc ps →
    (∀ m ∈ thinMeetingsAux fuel ps, ValidMeetingFrom ps m) ∧
    MeetingsDisjoint (thinMeetingsAux fuel ps) ∧
    ps.length ≤ 2 * (thinMeetingsAux fuel ps).length := by
  intro fuel
  induction fuel with
  | zero =>
    intro ps hlen _ _ _ _
    cases ps with
    | nil =>
      refine ⟨by simp [thinMeetingsAux], ?_, by simp [thinMeetingsAux]⟩
      intro i _ hi; simp [thinMeetingsAux] at hi
    | cons _ _ => simp at hlen
  | succ fuel ih =>
    intro ps hlen hRed hBlue hMeet hInc
    cases ps with
    | nil =>
      refine ⟨?_, ?_, ?_⟩
      · intro m hm; simp [thinMeetingsAux, thinStep, allCrossTicks] at hm
      · intro i _ hi; simp [thinMeetingsAux, thinStep, allCrossTicks] at hi
      · simp [thinMeetingsAux, thinStep, allCrossTicks]
    | cons p rest =>
      let ps0 := p :: rest
      obtain ⟨m, ps', hstep, hval, hlt, hlen2, hsub, hdisj⟩ :=
        thinStep_spec (by simp) hRed hBlue hMeet hInc
      have hRed' : ArmsDisjoint Prod.fst ps' := by
        have hps' : ∃ keep, ps' = ps0.filter keep := by
          unfold thinStep at hstep
          cases hct : allCrossTicks ps0 with
          | nil => rw [hct] at hstep; simp at hstep
          | cons c cs =>
            rw [hct] at hstep; simp at hstep
            exact ⟨_, hstep.2.symm⟩
        rcases hps' with ⟨keep, rfl⟩
        exact armsDisjoint_filter keep hRed
      have hBlue' : ArmsDisjoint Prod.snd ps' := by
        have hps' : ∃ keep, ps' = ps0.filter keep := by
          unfold thinStep at hstep
          cases hct : allCrossTicks ps0 with
          | nil => rw [hct] at hstep; simp at hstep
          | cons c cs =>
            rw [hct] at hstep; simp at hstep
            exact ⟨_, hstep.2.symm⟩
        rcases hps' with ⟨keep, rfl⟩
        exact armsDisjoint_filter keep hBlue
      have hMeet' : EachMeets ps' := fun q hq => hMeet q (hsub q hq)
      have hInc' : AllStrictlyInc ps' := fun q hq => hInc q (hsub q hq)
      have hlen' : ps'.length ≤ fuel := by omega
      obtain ⟨hval_rest, hdisj_rest, hcount_rest⟩ := ih ps' hlen' hRed' hBlue' hMeet' hInc'
      have heq_res : thinMeetingsAux (fuel + 1) ps0 = m :: thinMeetingsAux fuel ps' := by
        simp only [ps0, thinMeetingsAux, hstep]
      rw [heq_res]
      refine ⟨?_, ?_, ?_⟩
      · intro m' hm'
        cases List.mem_cons.mp hm' with
        | inl heq => subst heq; exact hval
        | inr hmr =>
          rcases hval_rest m' hmr with ⟨⟨p1, hp1, hpr1⟩, ⟨p2, hp2, hpr2⟩, hm1, hm2, hm3⟩
          exact ⟨⟨p1, hsub p1 hp1, hpr1⟩, ⟨p2, hsub p2 hp2, hpr2⟩, hm1, hm2, hm3⟩
      · intro i j hi hj hne t hti htj
        have hhead_disj : ∀ m' ∈ thinMeetingsAux fuel ps',
            ∀ s, s ∈ meetingTicks m → s ∉ meetingTicks m' := by
          intro m' hm' s hsm hsm'
          rcases hval_rest m' hm' with ⟨⟨q1, hq1, hpr1⟩, ⟨q2, hq2, hpr2⟩, _, _, _⟩
          cases List.mem_append.mp hsm' with
          | inl hs1 =>
            have hq1_mem : s ∈ q1.1 := List.IsPrefix.subset hpr1 hs1
            exact (hdisj s hsm q1 hq1).1 hq1_mem
          | inr hs2 =>
            have hq2_mem : s ∈ q2.2 := List.IsPrefix.subset hpr2 hs2
            exact (hdisj s hsm q2 hq2).2 hq2_mem
        cases i with
        | zero =>
          cases j with
          | zero => exact hne rfl
          | succ j' =>
            have hj' : j' < (thinMeetingsAux fuel ps').length := Nat.lt_of_succ_lt_succ hj
            have hmj : (thinMeetingsAux fuel ps')[j'] ∈ thinMeetingsAux fuel ps' :=
              List.getElem_mem hj'
            exact hhead_disj _ hmj t hti htj
        | succ i' =>
          cases j with
          | zero =>
            have hi' : i' < (thinMeetingsAux fuel ps').length := Nat.lt_of_succ_lt_succ hi
            have hmi : (thinMeetingsAux fuel ps')[i'] ∈ thinMeetingsAux fuel ps' :=
              List.getElem_mem hi'
            exact hhead_disj _ hmi t htj hti
          | succ j' =>
            exact hdisj_rest i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
              (by omega) t hti htj
      · simp only [List.length_cons] at hlen2 ⊢
        omega

theorem disjoint_meetings_le_blocker :
    ∀ (ms : List ThinMeeting) (X : List Nat),
      MeetingsDisjoint ms →
      (∀ m ∈ ms, ∃ t ∈ X, t ∈ meetingTicks m) →
      ms.length ≤ X.length := by
  intro ms
  induction ms with
  | nil => intro X _ _; simp
  | cons m ms ih =>
    intro X hdisj hhit
    obtain ⟨t, htX, htm⟩ := hhit m (by simp)
    let X' := X.filter (· != t)
    have hX'_lt : X'.length < X.length := by
      have hsum := listSum_filter_add_neg X (· != t)
      have hpos : 0 < (X.filter fun a => !(a != t)).length := by
        apply List.length_pos_of_mem
        rw [List.mem_filter]
        exact ⟨htX, by simp⟩
      dsimp only [X']
      omega
    have hdisj' : MeetingsDisjoint ms := fun i j hi hj hne =>
      hdisj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega)
    have hhit' : ∀ m' ∈ ms, ∃ s ∈ X', s ∈ meetingTicks m' := by
      intro m' hm'
      obtain ⟨s, hsX, hsm'⟩ := hhit m' (List.mem_cons_of_mem m hm')
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hm'
      have hne : s ≠ t := by
        intro heq; subst heq
        exact hdisj 0 (idx + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hidx) (by omega) s htm hsm'
      refine ⟨s, List.mem_filter.mpr ⟨hsX, ?_⟩, hsm'⟩
      simp [bne_iff_ne, hne]
    have hrec := ih X' hdisj' hhit'
    simp only [List.length_cons]
    omega

/-! Explicit 5-tick DAG `pred = [{-1}, {0, -2}, {0, 1}, {2, -2}, {2, -1}]` certifying `k = 2p` tight -/

def dag5Preds : Fin 5 → List (Fin 5)
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [⟨0, by decide⟩]
  | ⟨2, _⟩ => [⟨0, by decide⟩, ⟨1, by decide⟩]
  | ⟨3, _⟩ => [⟨2, by decide⟩]
  | ⟨4, _⟩ => [⟨2, by decide⟩]

def dag5RedAnchor (v : Fin 5) : Bool := v.val == 0 || v.val == 4
def dag5BlueAnchor (v : Fin 5) : Bool := v.val == 1 || v.val == 3

inductive IsDag5Path : List (Fin 5) → Prop where
  | single (v : Fin 5) : IsDag5Path [v]
  | cons {u v : Fin 5} {rest : List (Fin 5)}
      (hedge : u ∈ dag5Preds v) (hrest : IsDag5Path (v :: rest)) :
      IsDag5Path (u :: v :: rest)

def dag5First : List (Fin 5) → Fin 5
  | [] => ⟨0, by decide⟩
  | v :: _ => v

def dag5Last : List (Fin 5) → Fin 5
  | [] => ⟨0, by decide⟩
  | [v] => v
  | _ :: v :: rest => dag5Last (v :: rest)

def IsDag5Meeting (r b : List (Fin 5)) : Prop :=
  IsDag5Path r ∧ IsDag5Path b ∧
  dag5RedAnchor (dag5First r) = true ∧
  dag5BlueAnchor (dag5First b) = true ∧
  dag5Last r = dag5Last b

theorem dag5_path_from_4 {p : List (Fin 5)} (hp : IsDag5Path p)
    (hstart : dag5First p = ⟨4, by decide⟩) : p = [⟨4, by decide⟩] := by
  cases hp with
  | single v => simp [dag5First] at hstart; subst hstart; rfl
  | @cons u v rest hedge _ =>
    simp [dag5First] at hstart
    subst hstart
    rcases v with ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 => simp [dag5Preds] at hedge

theorem dag5_path_from_3 {p : List (Fin 5)} (hp : IsDag5Path p)
    (hstart : dag5First p = ⟨3, by decide⟩) : p = [⟨3, by decide⟩] := by
  cases hp with
  | single v => simp [dag5First] at hstart; subst hstart; rfl
  | @cons u v rest hedge _ =>
    simp [dag5First] at hstart
    subst hstart
    rcases v with ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 => simp [dag5Preds] at hedge

theorem dag5_path_to_3_has_2 {p : List (Fin 5)} (hp : IsDag5Path p)
    (hstart : dag5First p = ⟨0, by decide⟩) (hend : dag5Last p = ⟨3, by decide⟩) :
    (⟨2, by decide⟩ : Fin 5) ∈ p := by
  cases hp with
  | single v =>
    simp [dag5First] at hstart; simp [dag5Last] at hend; omega
  | @cons u v rest hedge hrest =>
    simp [dag5First] at hstart
    subst hstart
    have hrest_end : dag5Last (v :: rest) = ⟨3, by decide⟩ := by simpa [dag5Last] using hend
    rcases v with ⟨k, hk⟩
    match k with
    | 0 => simp [dag5Preds] at hedge
    | 1 =>
      cases hrest with
      | single _ => simp [dag5Last] at hrest_end
      | @cons _ w rest2 hedge2 _ =>
        rcases w with ⟨m, hm⟩
        match m with
        | 0 | 1 | 3 | 4 => simp [dag5Preds] at hedge2
        | 2 => simp
    | 2 => simp
    | 3 => simp [dag5Preds] at hedge
    | 4 => simp [dag5Preds] at hedge

theorem dag5_path_from_1_to_4 {p : List (Fin 5)} (hp : IsDag5Path p)
    (hstart : dag5First p = ⟨1, by decide⟩) (hend : dag5Last p = ⟨4, by decide⟩) :
    (⟨2, by decide⟩ : Fin 5) ∈ p := by
  cases hp with
  | single v => simp [dag5First] at hstart; simp [dag5Last] at hend; omega
  | @cons u v rest hedge _ =>
    simp [dag5First] at hstart
    subst hstart
    rcases v with ⟨k, hk⟩
    match k with
    | 0 | 1 | 3 | 4 => simp [dag5Preds] at hedge
    | 2 => simp

theorem dag5_meeting_contains_core {r b : List (Fin 5)} (hm : IsDag5Meeting r b) :
    ((⟨0, by decide⟩ ∈ r ∨ ⟨0, by decide⟩ ∈ b) ∧ (⟨1, by decide⟩ ∈ r ∨ ⟨1, by decide⟩ ∈ b)) ∨
    ((⟨0, by decide⟩ ∈ r ∨ ⟨0, by decide⟩ ∈ b) ∧ (⟨2, by decide⟩ ∈ r ∨ ⟨2, by decide⟩ ∈ b)) ∨
    ((⟨1, by decide⟩ ∈ r ∨ ⟨1, by decide⟩ ∈ b) ∧ (⟨2, by decide⟩ ∈ r ∨ ⟨2, by decide⟩ ∈ b)) := by
  rcases hm with ⟨hr, hb, hred, hblue, hlast⟩
  have hr_cases : dag5First r = ⟨0, by decide⟩ ∨ dag5First r = ⟨4, by decide⟩ := by
    rcases (Bool.or_eq_true _ _).mp hred with h0 | h4
    · exact Or.inl (Fin.ext (beq_iff_eq.mp h0))
    · exact Or.inr (Fin.ext (beq_iff_eq.mp h4))
  have hb_cases : dag5First b = ⟨1, by decide⟩ ∨ dag5First b = ⟨3, by decide⟩ := by
    rcases (Bool.or_eq_true _ _).mp hblue with h1 | h3
    · exact Or.inl (Fin.ext (beq_iff_eq.mp h1))
    · exact Or.inr (Fin.ext (beq_iff_eq.mp h3))
  have hmem_first : ∀ {p : List (Fin 5)}, IsDag5Path p → dag5First p ∈ p := by
    intro p hp; cases hp <;> simp [dag5First]
  rcases hr_cases with hr0 | hr4
  · rcases hb_cases with hb1 | hb3
    · left
      exact ⟨Or.inl (hr0 ▸ hmem_first hr), Or.inr (hb1 ▸ hmem_first hb)⟩
    · right; left
      have hb_eq := dag5_path_from_3 hb hb3
      have hrlast : dag5Last r = ⟨3, by decide⟩ := by rw [hlast, hb_eq]; rfl
      exact ⟨Or.inl (hr0 ▸ hmem_first hr), Or.inl (dag5_path_to_3_has_2 hr hr0 hrlast)⟩
  · have hr_eq := dag5_path_from_4 hr hr4
    have hblast : dag5Last b = ⟨4, by decide⟩ := by rw [← hlast, hr_eq]; rfl
    rcases hb_cases with hb1 | hb3
    · right; right
      exact ⟨Or.inr (hb1 ▸ hmem_first hb), Or.inr (dag5_path_from_1_to_4 hb hb1 hblast)⟩
    · have hb_eq := dag5_path_from_3 hb hb3
      rw [hb_eq] at hblast
      simp [dag5Last] at hblast

theorem thm_doubled_graph_thinning_and_tightness :
    (∀ (ps : List ArmPair),
      ArmsDisjoint Prod.fst ps →
      ArmsDisjoint Prod.snd ps →
      EachMeets ps →
      AllStrictlyInc ps →
      let ms := thinMeetings ps
      (∀ m ∈ ms, ValidMeetingFrom ps m) ∧
      MeetingsDisjoint ms ∧
      ps.length ≤ 2 * ms.length ∧
      (∀ X : List Nat, (∀ m ∈ ms, ∃ t ∈ X, t ∈ meetingTicks m) → ms.length ≤ X.length)) ∧
    ((∀ v : Fin 5, ∃ r b, IsDag5Meeting r b ∧ v ∉ r ∧ v ∉ b) ∧
     (∀ r b, IsDag5Meeting r b →
       (⟨0, by decide⟩ ∈ r ∨ ⟨0, by decide⟩ ∈ b ∨ ⟨2, by decide⟩ ∈ r ∨ ⟨2, by decide⟩ ∈ b)) ∧
     (∃ r b, IsDag5Meeting r b) ∧
     (∀ r1 b1 r2 b2, IsDag5Meeting r1 b1 → IsDag5Meeting r2 b2 →
       ∃ t : Fin 5, (t ∈ r1 ∨ t ∈ b1) ∧ (t ∈ r2 ∨ t ∈ b2))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ps hR hB hM hI
    obtain ⟨hv, hd, hc⟩ := thinMeetingsAux_spec ps.length ps (Nat.le_refl _) hR hB hM hI
    exact ⟨hv, hd, hc, fun X hX => disjoint_meetings_le_blocker (thinMeetings ps) X hd hX⟩
  · intro v
    have hM1 : IsDag5Meeting [⟨0, by decide⟩, ⟨1, by decide⟩] [⟨1, by decide⟩] :=
      ⟨IsDag5Path.cons (by decide) (IsDag5Path.single _), IsDag5Path.single _, rfl, rfl, rfl⟩
    have hM2 : IsDag5Meeting [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] [⟨3, by decide⟩] :=
      ⟨IsDag5Path.cons (by decide) (IsDag5Path.cons (by decide) (IsDag5Path.single _)),
       IsDag5Path.single _, rfl, rfl, rfl⟩
    have hM3 : IsDag5Meeting [⟨4, by decide⟩] [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩] :=
      ⟨IsDag5Path.single _,
       IsDag5Path.cons (by decide) (IsDag5Path.cons (by decide) (IsDag5Path.single _)),
       rfl, rfl, rfl⟩
    rcases v with ⟨k, hk⟩
    match k with
    | 0 =>
      have : (⟨0, hk⟩ : Fin 5) = ⟨0, by decide⟩ := rfl
      rw [this]; exact ⟨_, _, hM3, by decide, by decide⟩
    | 1 =>
      have : (⟨1, hk⟩ : Fin 5) = ⟨1, by decide⟩ := rfl
      rw [this]; exact ⟨_, _, hM2, by decide, by decide⟩
    | 2 =>
      have : (⟨2, hk⟩ : Fin 5) = ⟨2, by decide⟩ := rfl
      rw [this]; exact ⟨_, _, hM1, by decide, by decide⟩
    | 3 =>
      have : (⟨3, hk⟩ : Fin 5) = ⟨3, by decide⟩ := rfl
      rw [this]; exact ⟨_, _, hM1, by decide, by decide⟩
    | 4 =>
      have : (⟨4, hk⟩ : Fin 5) = ⟨4, by decide⟩ := rfl
      rw [this]; exact ⟨_, _, hM1, by decide, by decide⟩
  · intro r b hm
    rcases dag5_meeting_contains_core hm with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h2⟩
    · rcases h0 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    · rcases h0 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    · rcases h2 with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
  · exact ⟨[⟨0, by decide⟩, ⟨1, by decide⟩], [⟨1, by decide⟩],
      IsDag5Path.cons (by decide) (IsDag5Path.single _), IsDag5Path.single _, rfl, rfl, rfl⟩
  · intro r1 b1 r2 b2 hm1 hm2
    rcases dag5_meeting_contains_core hm1 with ⟨h10, h11⟩ | ⟨h10, h12⟩ | ⟨h11, h12⟩ <;>
    rcases dag5_meeting_contains_core hm2 with ⟨h20, h21⟩ | ⟨h20, h22⟩ | ⟨h21, h22⟩
    · exact ⟨⟨0, by decide⟩, h10, h20⟩
    · exact ⟨⟨0, by decide⟩, h10, h20⟩
    · exact ⟨⟨1, by decide⟩, h11, h21⟩
    · exact ⟨⟨0, by decide⟩, h10, h20⟩
    · exact ⟨⟨0, by decide⟩, h10, h20⟩
    · exact ⟨⟨2, by decide⟩, h12, h22⟩
    · exact ⟨⟨1, by decide⟩, h11, h21⟩
    · exact ⟨⟨2, by decide⟩, h12, h22⟩
    · exact ⟨⟨1, by decide⟩, h11, h21⟩

/-! ==========================================================================
    SECTION 3: COMPOSITIONAL TM PATH-FRAGMENT MONOID, 1-FREE-RETURN `F_r`,
    AND GEOMETRIC COST `Lambda` (`path-calculus/` + `ag/66F`)
    ========================================================================== -/

def ceilLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + ceilLog2Aux fuel ((n + 1) / 2)

def ceilLog2 (n : Nat) : Nat := ceilLog2Aux n n

theorem ceilLog2Aux_eq_of_le : ∀ f1 f2 n, n ≤ f1 → n ≤ f2 →
    ceilLog2Aux f1 n = ceilLog2Aux f2 n := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 n h1 _
    have hn : n = 0 := by omega
    subst hn
    cases f2 <;> simp [ceilLog2Aux]
  | succ f1 ih =>
    intro f2 n h1 h2
    cases f2 with
    | zero =>
      have hn : n = 0 := by omega
      subst hn; simp [ceilLog2Aux]
    | succ f2 =>
      simp only [ceilLog2Aux]
      by_cases hle : n ≤ 1
      · simp [hle]
      · simp only [hle, ite_false]
        congr 1
        exact ih f2 ((n + 1) / 2) (by omega) (by omega)

theorem ceilLog2_le_pow2 : ∀ fuel n, n ≤ fuel → n ≤ 2 ^ ceilLog2Aux fuel n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    rw [h0]; decide
  | succ fuel ih =>
    intro n hn
    simp only [ceilLog2Aux]
    by_cases hle : n ≤ 1
    · simp only [hle, ite_true, Nat.pow_zero]
    · simp only [hle, ite_false, Nat.pow_add, Nat.pow_one]
      have hsub := ih ((n + 1) / 2) (by omega)
      omega

theorem ceilLog2_spec (n : Nat) : n ≤ 2 ^ ceilLog2 n :=
  ceilLog2_le_pow2 n n (Nat.le_refl n)

theorem ceilLog2Aux_mono : ∀ fuel m n, m ≤ n → n ≤ fuel →
    ceilLog2Aux fuel m ≤ ceilLog2Aux fuel n := by
  intro fuel
  induction fuel with
  | zero => intro m n _ _; simp [ceilLog2Aux]
  | succ fuel ih =>
    intro m n hmn hnf
    simp only [ceilLog2Aux]
    by_cases hm : m ≤ 1
    · simp [hm]
    · have hn : ¬(n ≤ 1) := by omega
      simp only [hm, hn, ite_false]
      have hsub := ih ((m + 1) / 2) ((n + 1) / 2) (by omega) (by omega)
      omega

theorem ceilLog2_mono {m n : Nat} (h : m ≤ n) : ceilLog2 m ≤ ceilLog2 n := by
  unfold ceilLog2
  rw [ceilLog2Aux_eq_of_le m n m (Nat.le_refl m) h]
  exact ceilLog2Aux_mono n m n h (Nat.le_refl n)

theorem ceilLog2_pos {n : Nat} (h : 2 ≤ n) : 1 ≤ ceilLog2 n := by
  cases n with
  | zero => omega
  | succ n =>
    unfold ceilLog2
    simp only [ceilLog2Aux]
    have : ¬(n + 1 ≤ 1) := by omega
    simp [this]

theorem ceilLog2_double_le (n : Nat) : ceilLog2 (2 * n) ≤ ceilLog2 n + 1 := by
  by_cases hn : n ≤ 1
  · cases n with
    | zero => decide
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; decide
  · unfold ceilLog2
    cases h2n : 2 * n with
    | zero => omega
    | succ m =>
      simp only [ceilLog2Aux]
      have hnot : ¬(m + 1 ≤ 1) := by omega
      simp only [hnot, ite_false]
      have hdiv : (m + 1 + 1) / 2 = n := by omega
      rw [hdiv, ceilLog2Aux_eq_of_le m n n (by omega) (Nat.le_refl n)]
      omega

theorem ceilLog2_add_two_le (t : Nat) (ht : 1 ≤ t) : ceilLog2 (t + 2) ≤ t + 1 := by
  have h1 : ∀ k, k ≤ 2 ^ k := fun k => Nat.le_of_lt (lt_two_pow k)
  -- Stronger clean induction on t
  have hgen : ∀ fuel n, n ≤ fuel → 2 ≤ n → ceilLog2Aux fuel n + 1 ≤ n := by
    intro fuel
    induction fuel with
    | zero => intro n hn h2; omega
    | succ fuel ih =>
      intro n hn h2
      simp only [ceilLog2Aux]
      have hnot : ¬(n ≤ 1) := by omega
      simp only [hnot, ite_false]
      by_cases h3 : n ≤ 3
      · cases fuel with
        | zero => simp [ceilLog2Aux]; omega
        | succ f =>
          by_cases hn2 : n = 2
          · subst hn2; simp [ceilLog2Aux]
          · have hn3 : n = 3 := by omega
            subst hn3
            have h1z : ceilLog2Aux f 1 = 0 := by cases f <;> simp [ceilLog2Aux]
            simp [ceilLog2Aux, h1z]
      · have hsub := ih ((n + 1) / 2) (by omega) (by omega)
        omega
  have := hgen (t + 2) (t + 2) (Nat.le_refl _) (by omega)
  unfold ceilLog2; omega

def ceilSqrtAux : Nat → Nat → Nat → Nat
  | 0, k, _ => k
  | fuel + 1, k, n => if n ≤ k * k then k else ceilSqrtAux fuel (k + 1) n

def ceilSqrt (n : Nat) : Nat := ceilSqrtAux n 0 n

theorem ceilSqrtAux_ge : ∀ fuel k n, n ≤ (k + fuel) * (k + fuel) →
    n ≤ ceilSqrtAux fuel k n * ceilSqrtAux fuel k n := by
  intro fuel
  induction fuel with
  | zero => intro k n h; simpa [ceilSqrtAux] using h
  | succ fuel ih =>
    intro k n h
    simp only [ceilSqrtAux]
    by_cases hle : n ≤ k * k
    · simp [hle]
    · simp only [hle, ite_false]
      exact ih (k + 1) n (by simpa [Nat.add_assoc, Nat.add_comm 1 fuel] using h)

theorem ceilSqrt_sq_ge (n : Nat) : n ≤ ceilSqrt n * ceilSqrt n := by
  apply ceilSqrtAux_ge n 0 n
  simp only [Nat.zero_add]
  cases n with
  | zero => decide
  | succ m => exact Nat.le_mul_of_pos_right (m + 1) (Nat.succ_pos m)

theorem ceilSqrtAux_le_of_sq_ge : ∀ fuel k n s, k ≤ s → n ≤ s * s →
    ceilSqrtAux fuel k n ≤ s := by
  intro fuel
  induction fuel with
  | zero => intro k n s hks _; simpa [ceilSqrtAux] using hks
  | succ fuel ih =>
    intro k n s hks hns
    simp only [ceilSqrtAux]
    by_cases hle : n ≤ k * k
    · simp [hle, hks]
    · simp only [hle, ite_false]
      have hlt : k < s := by
        by_cases heq : k = s
        · subst heq; exact False.elim (hle hns)
        · omega
      exact ih (k + 1) n s (by omega) hns

theorem ceilSqrt_le_iff {n s : Nat} : ceilSqrt n ≤ s ↔ n ≤ s * s := by
  constructor
  · intro h
    exact Nat.le_trans (ceilSqrt_sq_ge n) (Nat.mul_le_mul h h)
  · intro h
    exact ceilSqrtAux_le_of_sq_ge n 0 n s (Nat.zero_le s) h

theorem ceilSqrt_mono {m n : Nat} (h : m ≤ n) : ceilSqrt m ≤ ceilSqrt n :=
  ceilSqrt_le_iff.mpr (Nat.le_trans h (ceilSqrt_sq_ge n))

theorem ceilSqrt_zero : ceilSqrt 0 = 0 := rfl

theorem ceilSqrt_sq_le_four_mul {n : Nat} (hn : 1 ≤ n) :
    ceilSqrt n * ceilSqrt n ≤ 4 * n := by
  by_cases h1 : ceilSqrt n ≤ 1
  · have : ceilSqrt n * ceilSqrt n ≤ 1 * 1 := Nat.mul_le_mul h1 h1
    omega
  · have hge2 : 2 ≤ ceilSqrt n := by omega
    have hprev : ¬(n ≤ (ceilSqrt n - 1) * (ceilSqrt n - 1)) := by
      intro hle
      have := ceilSqrt_le_iff.mpr hle
      omega
    have hlt : (ceilSqrt n - 1) * (ceilSqrt n - 1) < n := Nat.lt_of_not_ge hprev
    have h2 : ceilSqrt n ≤ 2 * (ceilSqrt n - 1) := by omega
    have hsq : ceilSqrt n * ceilSqrt n ≤ (2 * (ceilSqrt n - 1)) * (2 * (ceilSqrt n - 1)) :=
      Nat.mul_le_mul h2 h2
    have h4 : (2 * (ceilSqrt n - 1)) * (2 * (ceilSqrt n - 1)) =
        4 * ((ceilSqrt n - 1) * (ceilSqrt n - 1)) := by
      calc
        (2 * (ceilSqrt n - 1)) * (2 * (ceilSqrt n - 1))
            = (2 * 2) * ((ceilSqrt n - 1) * (ceilSqrt n - 1)) := by ac_rfl
        _ = 4 * ((ceilSqrt n - 1) * (ceilSqrt n - 1)) := rfl
    omega

structure StepEvent (Q Γ : Type) where
  qFrom : Q
  pos : Int
  readSym : Γ
  writeSym : Γ
  move : Int
  qTo : Q
  deriving DecidableEq

def shiftEvent {Q Γ : Type} (d : Int) (e : StepEvent Q Γ) : StepEvent Q Γ :=
  { e with pos := e.pos + d }

theorem shiftEvent_zero {Q Γ : Type} (e : StepEvent Q Γ) : shiftEvent 0 e = e := by
  cases e; simp [shiftEvent]

theorem shiftEvent_add {Q Γ : Type} (d1 d2 : Int) (e : StepEvent Q Γ) :
    shiftEvent d1 (shiftEvent d2 e) = shiftEvent (d1 + d2) e := by
  cases e; simp only [shiftEvent]; congr 1; omega

def execEvents {Q Γ : Type} [BEq Q] [BEq Γ] (base : Int) :
    List (StepEvent Q Γ) → Q → (Int → Γ) → Int → Option (Q × (Int → Γ) × Int)
  | [], q, tape, rel => some (q, tape, rel)
  | e :: es, q, tape, rel =>
    if (q == e.qFrom) && (rel == e.pos) && (tape (base + e.pos) == e.readSym) then
      let tape' := fun y => if y == base + e.pos then e.writeSym else tape y
      execEvents base es e.qTo tape' (e.pos + e.move)
    else none

theorem execEvents_append {Q Γ : Type} [BEq Q] [BEq Γ] (base : Int)
    (es1 es2 : List (StepEvent Q Γ)) (q : Q) (tape : Int → Γ) (rel : Int) :
    execEvents base (es1 ++ es2) q tape rel =
      (execEvents base es1 q tape rel).bind fun st =>
        execEvents base es2 st.1 st.2.1 st.2.2 := by
  induction es1 generalizing q tape rel with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append, execEvents]
    cases ((q == e.qFrom) && (rel == e.pos) && (tape (base + e.pos) == e.readSym))
    · rfl
    · exact ih e.qTo _ (e.pos + e.move)

theorem execEvents_shift {Q Γ : Type} [BEq Q] [LawfulBEq Q] [BEq Γ] [LawfulBEq Γ]
    (base d : Int) (es : List (StepEvent Q Γ)) (q : Q) (tape : Int → Γ) (rel : Int) :
    execEvents base (es.map (shiftEvent d)) q tape (rel + d) =
      (execEvents (base + d) es q tape rel).map fun st => (st.1, st.2.1, st.2.2 + d) := by
  induction es generalizing q tape rel with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, execEvents, shiftEvent]
    have hrel : (rel + d == e.pos + d) = (rel == e.pos) := by
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
    have haddr : base + (e.pos + d) = base + d + e.pos := by omega
    rw [hrel, haddr]
    cases ((q == e.qFrom) && (rel == e.pos) && (tape (base + d + e.pos) == e.readSym))
    · rfl
    · have hmv : e.pos + d + e.move = (e.pos + e.move) + d := by omega
      rw [hmv]
      exact ih e.qTo _ (e.pos + e.move)

structure Fragment (Q Γ : Type) where
  qStart : Q
  qEnd : Q
  dur : Nat
  disp : Int
  dom : List Int
  pre : Int → Option Γ
  post : Int → Option Γ
  events : List (StepEvent Q Γ)

def FragMatches {Q Γ : Type} (f : Fragment Q Γ) (q : Q) (tape : Int → Γ) (hpos : Int) : Prop :=
  q = f.qStart ∧ ∀ x a, f.pre x = some a → tape (hpos + x) = a

def applyFragTape {Q Γ : Type} (f : Fragment Q Γ) (tape : Int → Γ) (hpos : Int) : Int → Γ :=
  fun y => match f.post (y - hpos) with | some b => b | none => tape y

def execFrag {Q Γ : Type} [BEq Q] [BEq Γ] (base : Int) (f : Fragment Q Γ)
    (q : Q) (tape : Int → Γ) : Option (Q × (Int → Γ) × Int) :=
  if q == f.qStart then execEvents base f.events q tape 0 else none

def ValidFrag {Q Γ : Type} [BEq Q] [BEq Γ] (f : Fragment Q Γ) : Prop :=
  (∀ x, (f.pre x).isSome = (f.post x).isSome) ∧
  (∀ x, (f.pre x).isSome = true → x ∈ f.dom) ∧
  f.dur = f.events.length ∧
  (∀ (base : Int) (q : Q) (tape : Int → Γ),
    (FragMatches f q tape base →
      execFrag base f q tape = some (f.qEnd, applyFragTape f tape base, f.disp)) ∧
    (∀ q' t' r', execFrag base f q tape = some (q', t', r') →
      FragMatches f q tape base ∧ q' = f.qEnd ∧ t' = applyFragTape f tape base ∧ r' = f.disp))

def idFrag {Q Γ : Type} (q : Q) : Fragment Q Γ :=
  { qStart := q, qEnd := q, dur := 0, disp := 0, dom := [],
    pre := fun _ => none, post := fun _ => none, events := [] }

theorem idFrag_valid {Q Γ : Type} [BEq Q] [LawfulBEq Q] [BEq Γ] (q : Q) :
    ValidFrag (idFrag (Γ := Γ) q) := by
  refine ⟨fun _ => rfl, fun _ h => by simp [idFrag] at h, rfl, ?_⟩
  intro base q0 tape
  have htape : applyFragTape (idFrag (Γ := Γ) q) tape base = tape := by funext y; rfl
  constructor
  · intro hmf
    have hq : q0 = q := hmf.1
    rw [htape, hq]
    simp only [execFrag, idFrag, beq_self_eq_true, ite_true, execEvents]
  · intro q' t' r' hex
    simp only [execFrag, idFrag] at hex
    cases hq : (q0 == q)
    · simp only [hq, Bool.false_eq_true, ite_false] at hex; cases hex
    · simp only [hq, ite_true, execEvents] at hex
      have hqeq : q0 = q := beq_iff_eq.mp hq
      have h := Option.some.inj hex
      have h1 : q0 = q' := (Prod.mk.inj h).1
      have h2 : tape = t' := (Prod.mk.inj (Prod.mk.inj h).2).1
      have h3 : (0 : Int) = r' := (Prod.mk.inj (Prod.mk.inj h).2).2
      refine ⟨⟨hqeq, fun _ _ hp => by simp [idFrag] at hp⟩, ?_, ?_, ?_⟩
      · exact h1.symm.trans hqeq
      · rw [htape]; exact h2.symm
      · exact h3.symm

def stepFrag {Q Γ : Type} (q1 q2 : Q) (r w : Γ) (m : Int) : Fragment Q Γ :=
  { qStart := q1, qEnd := q2, dur := 1, disp := m, dom := [0],
    pre := fun x => if x == 0 then some r else none,
    post := fun x => if x == 0 then some w else none,
    events := [⟨q1, 0, r, w, m, q2⟩] }

theorem stepFrag_valid {Q Γ : Type} [BEq Q] [LawfulBEq Q] [BEq Γ] [LawfulBEq Γ]
    (q1 q2 : Q) (r w : Γ) (m : Int) :
    ValidFrag (stepFrag q1 q2 r w m) := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro x; by_cases h : x = 0 <;> simp [stepFrag, h]
  · intro x h
    by_cases hx : x = 0
    · simp [stepFrag, hx]
    · simp [stepFrag, hx] at h
  · intro base q0 tape
    have htape_eq : (fun y => if y == base + 0 then w else tape y) =
        applyFragTape (stepFrag q1 q2 r w m) tape base := by
      funext y
      simp only [applyFragTape, stepFrag]
      have hb : (y == base + 0) = (y - base == 0) := by
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
      rw [hb]
      cases (y - base == 0) <;> rfl
    constructor
    · intro hmf
      have hq : q0 = q1 := hmf.1
      have hread : tape (base + 0) = r := hmf.2 0 r (by simp [stepFrag])
      subst hq
      simp only [execFrag, stepFrag, beq_self_eq_true, ite_true, execEvents, hread,
                 Bool.and_self, Int.zero_add, htape_eq]
    · intro q' t' r' hex
      simp only [execFrag, stepFrag] at hex
      cases hq : (q0 == q1)
      · simp only [hq, Bool.false_eq_true, ite_false] at hex; cases hex
      · simp only [hq, ite_true, execEvents] at hex
        have hqeq : q0 = q1 := beq_iff_eq.mp hq
        simp only [beq_self_eq_true, Bool.true_and] at hex
        cases hr : (tape (base + 0) == r)
        · simp only [hr, Bool.false_eq_true, ite_false] at hex; cases hex
        · simp only [hr, ite_true, Int.zero_add] at hex
          have hreq : tape (base + 0) = r := beq_iff_eq.mp hr
          have h := Option.some.inj hex
          have h1 : q2 = q' := (Prod.mk.inj h).1
          have h2 : (fun y => if y == base + 0 then w else tape y) = t' :=
            (Prod.mk.inj (Prod.mk.inj h).2).1
          have h3 : m = r' := (Prod.mk.inj (Prod.mk.inj h).2).2
          refine ⟨⟨hqeq, ?_⟩, h1.symm, h2.symm.trans htape_eq, h3.symm⟩
          intro x a hpre
          simp only [stepFrag] at hpre
          cases hx : (x == 0)
          · rw [hx] at hpre; simp at hpre
          · rw [hx] at hpre
            have hx0 : x = 0 := beq_iff_eq.mp hx
            have ha : r = a := Option.some.inj hpre
            rw [hx0, ← ha]; exact hreq

def fragCompatBool {Q Γ : Type} [BEq Q] [BEq Γ] (f g : Fragment Q Γ) : Bool :=
  (f.qEnd == g.qStart) &&
  f.dom.all fun x =>
    match f.post x, g.pre (x - f.disp) with
    | some a, some b => a == b
    | _, _ => true

def FragCompat {Q Γ : Type} (f g : Fragment Q Γ) : Prop :=
  f.qEnd = g.qStart ∧
  ∀ x a b, f.post x = some a → g.pre (x - f.disp) = some b → a = b

theorem fragCompatBool_iff {Q Γ : Type} [BEq Q] [LawfulBEq Q] [BEq Γ] [LawfulBEq Γ]
    {f g : Fragment Q Γ} (hf : ValidFrag f) :
    fragCompatBool f g = true ↔ FragCompat f g := by
  simp only [fragCompatBool, FragCompat, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨hq, hall⟩
    refine ⟨hq, ?_⟩
    intro x a b hfa hgb
    have hdom : x ∈ f.dom := by
      apply hf.2.1 x
      rw [hf.1 x, hfa]; rfl
    have hchk := hall x hdom
    rw [hfa, hgb] at hchk
    exact beq_iff_eq.mp hchk
  · rintro ⟨hq, hall⟩
    refine ⟨hq, ?_⟩
    intro x _
    cases hfa : f.post x with
    | none => rfl
    | some a =>
      cases hgb : g.pre (x - f.disp) with
      | none => rfl
      | some b => exact beq_iff_eq.mpr (hall x a b hfa hgb)

def fragMerge {Q Γ : Type} (f g : Fragment Q Γ) : Fragment Q Γ :=
  { qStart := f.qStart
    qEnd := g.qEnd
    dur := f.dur + g.dur
    disp := f.disp + g.disp
    dom := f.dom ++ g.dom.map (· + f.disp)
    pre := fun x => match f.pre x with | some a => some a | none => g.pre (x - f.disp)
    post := fun x => match g.post (x - f.disp) with | some b => some b | none => f.post x
    events := f.events ++ g.events.map (shiftEvent f.disp) }

def fragComp {Q Γ : Type} [BEq Q] [BEq Γ] (f g : Fragment Q Γ) : Option (Fragment Q Γ) :=
  if fragCompatBool f g then some (fragMerge f g) else none

theorem fragMerge_operational_iff {Q Γ : Type}
    {f g : Fragment Q Γ}
    (hf_sd : ∀ x, (f.pre x).isSome = (f.post x).isSome)
    (hcompat : FragCompat f g)
    (q : Q) (tape : Int → Γ) (hpos : Int) :
    (FragMatches (fragMerge f g) q tape hpos ↔
      FragMatches f q tape hpos ∧
      FragMatches g f.qEnd (applyFragTape f tape hpos) (hpos + f.disp)) ∧
    applyFragTape (fragMerge f g) tape hpos =
      applyFragTape g (applyFragTape f tape hpos) (hpos + f.disp) := by
  have htape : applyFragTape (fragMerge f g) tape hpos =
      applyFragTape g (applyFragTape f tape hpos) (hpos + f.disp) := by
    funext y
    simp only [applyFragTape, fragMerge]
    have hsub : y - (hpos + f.disp) = y - hpos - f.disp := by omega
    rw [hsub]
    cases g.post (y - hpos - f.disp) <;> rfl
  refine ⟨⟨?_, ?_⟩, htape⟩
  · rintro ⟨hq, hall⟩
    refine ⟨⟨hq, fun x a hfp => hall x a (by simp [fragMerge, hfp])⟩, ⟨hcompat.1, ?_⟩⟩
    intro y b hgp
    let x : Int := y + f.disp
    have hsub : x - f.disp = y := by omega
    have haddr : hpos + f.disp + y = hpos + x := by omega
    have hsub2 : hpos + x - hpos = x := by omega
    simp only [applyFragTape, haddr, hsub2]
    cases hfpo : f.post x with
    | some a => exact hcompat.2 x a b hfpo (by simpa [hsub] using hgp)
    | none =>
      have hfpre : f.pre x = none := by
        have hsd := hf_sd x; rw [hfpo] at hsd
        cases hpr : f.pre x with
        | none => rfl
        | some _ => rw [hpr] at hsd; simp at hsd
      exact hall x b (by simp [fragMerge, hfpre, hsub, hgp])
  · rintro ⟨hmf, hmg⟩
    refine ⟨hmf.1, ?_⟩
    intro x a hpre
    simp only [fragMerge] at hpre
    cases hfp : f.pre x with
    | some c =>
      rw [hfp] at hpre
      exact Option.some.inj hpre ▸ hmf.2 x c hfp
    | none =>
      rw [hfp] at hpre
      have hfpost : f.post x = none := by
        have hsd := hf_sd x; rw [hfp] at hsd
        cases hpo : f.post x with
        | none => rfl
        | some _ => rw [hpo] at hsd; simp at hsd
      have hgm := hmg.2 (x - f.disp) a hpre
      simp only [applyFragTape] at hgm
      have haddr : hpos + f.disp + (x - f.disp) = hpos + x := by omega
      have hsub : hpos + x - hpos = x := by omega
      rw [haddr, hsub, hfpost] at hgm
      exact hgm

theorem fragMerge_valid {Q Γ : Type} [BEq Q] [LawfulBEq Q] [BEq Γ] [LawfulBEq Γ]
    {f g : Fragment Q Γ} (hf : ValidFrag f) (hg : ValidFrag g) (hcompat : FragCompat f g) :
    ValidFrag (fragMerge f g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simp only [fragMerge]
    have hfx := hf.1 x
    have hgx := hg.1 (x - f.disp)
    cases h1 : f.pre x <;> cases h2 : f.post x <;>
      cases h3 : g.pre (x - f.disp) <;> cases h4 : g.post (x - f.disp) <;>
      simp_all
  · intro x hx
    simp only [fragMerge, List.mem_append, List.mem_map] at hx ⊢
    cases h1 : f.pre x with
    | some a => exact Or.inl (hf.2.1 x (by simp [h1]))
    | none =>
      rw [h1] at hx
      right
      refine ⟨x - f.disp, hg.2.1 (x - f.disp) hx, by omega⟩
  · simp only [fragMerge, List.length_append, List.length_map, hf.2.2.1, hg.2.2.1]
  · intro base q tape
    have hop := fragMerge_operational_iff hf.1 hcompat q tape base
    constructor
    · intro hmfg
      obtain ⟨hmf, hmg⟩ := hop.1.mp hmfg
      have hex1 := (hf.2.2.2 base q tape).1 hmf
      have hex2 := (hg.2.2.2 (base + f.disp) f.qEnd (applyFragTape f tape base)).1 hmg
      have hq1eq : (q == f.qStart) = true := beq_iff_eq.mpr hmf.1
      have hq2eq : (f.qEnd == g.qStart) = true := beq_iff_eq.mpr hcompat.1
      simp only [execFrag, hq1eq, ite_true] at hex1
      simp only [execFrag, hq2eq, ite_true] at hex2
      have hsh := execEvents_shift base f.disp g.events f.qEnd (applyFragTape f tape base) 0
      simp only [Int.zero_add] at hsh
      rw [hop.2]
      simp only [execFrag, fragMerge, hq1eq, ite_true, execEvents_append, hex1, Option.bind_some,
                 hsh, hex2, Option.map_some]
      have hcomm : g.disp + f.disp = f.disp + g.disp := Int.add_comm g.disp f.disp
      rw [hcomm]
    · intro q' t' r' hex
      simp only [execFrag, fragMerge] at hex
      cases hq : (q == f.qStart)
      · simp only [hq, Bool.false_eq_true, ite_false] at hex; cases hex
      · simp only [hq, ite_true, execEvents_append] at hex
        cases hex1 : execEvents base f.events q tape 0 with
        | none => rw [hex1] at hex; simp at hex
        | some st1 =>
          rw [hex1] at hex; simp only [Option.bind_some] at hex
          have hxf1 : execFrag base f q tape = some st1 := by
            simp only [execFrag, hq, ite_true, hex1]
          obtain ⟨hmf, hq1, ht1, hr1⟩ := (hf.2.2.2 base q tape).2 st1.1 st1.2.1 st1.2.2 hxf1
          have hsh := execEvents_shift base f.disp g.events f.qEnd (applyFragTape f tape base) 0
          simp only [Int.zero_add] at hsh
          rw [hq1, ht1, hr1, hsh] at hex
          cases hex2 : execEvents (base + f.disp) g.events f.qEnd (applyFragTape f tape base) 0 with
          | none => rw [hex2] at hex; simp at hex
          | some st2 =>
            rw [hex2] at hex; simp only [Option.map_some] at hex
            have hq2eq : (f.qEnd == g.qStart) = true := beq_iff_eq.mpr hcompat.1
            have hxf2 : execFrag (base + f.disp) g f.qEnd (applyFragTape f tape base) = some st2 := by
              simp only [execFrag, hq2eq, ite_true, hex2]
            obtain ⟨hmg, hq2, ht2, hr2⟩ :=
              (hg.2.2.2 (base + f.disp) f.qEnd (applyFragTape f tape base)).2 st2.1 st2.2.1 st2.2.2 hxf2
            have hinj := Option.some.inj hex
            have h1 : st2.1 = q' := (Prod.mk.inj hinj).1
            have h2 : st2.2.1 = t' := (Prod.mk.inj (Prod.mk.inj hinj).2).1
            have h3 : st2.2.2 + f.disp = r' := (Prod.mk.inj (Prod.mk.inj hinj).2).2
            refine ⟨hop.1.mpr ⟨hmf, hmg⟩, ?_, ?_, ?_⟩
            · exact h1.symm.trans hq2
            · exact h2.symm.trans (ht2.trans hop.2.symm)
            · rw [← h3, hr2, Int.add_comm]; rfl

theorem fragComp_id_left {Q Γ : Type} [BEq Q] [LawfulBEq Q] [BEq Γ] [LawfulBEq Γ]
    (f : Fragment Q Γ) : fragComp (idFrag f.qStart) f = some f := by
  have hc : fragCompatBool (idFrag f.qStart) f = true := by
    simp [fragCompatBool, idFrag]
  unfold fragComp
  rw [hc]
  simp only [ite_true]
  cases f with
  | mk qs qe dur disp dom pre post evs =>
    simp only [fragMerge, idFrag, Nat.zero_add, Int.zero_add, List.nil_append, Int.sub_zero]
    congr 1; congr 1
    · have hdom_id : ∀ (xs : List Int), List.map (fun x => x + (0 : Int)) xs = xs := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs _ => simp
      exact hdom_id dom
    · funext x; cases post x <;> rfl
    · have hevs_id : ∀ (xs : List (StepEvent Q Γ)), List.map (shiftEvent 0) xs = xs := by
        intro xs
        induction xs with
        | nil => rfl
        | cons e es ih => simp [shiftEvent_zero, ih]
      exact hevs_id evs

theorem fragComp_id_right {Q Γ : Type} [BEq Q] [LawfulBEq Q] [BEq Γ] [LawfulBEq Γ]
    (f : Fragment Q Γ) : fragComp f (idFrag f.qEnd) = some f := by
  have hc : fragCompatBool f (idFrag f.qEnd) = true := by
    simp only [fragCompatBool, idFrag, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    refine ⟨trivial, fun x _ => ?_⟩
    cases f.post x <;> rfl
  unfold fragComp
  rw [hc]
  simp only [ite_true]
  cases f with
  | mk qs qe dur disp dom pre post evs =>
    simp only [fragMerge, idFrag, Nat.add_zero, Int.add_zero, List.map_nil, List.append_nil]
    congr 1; congr 1
    funext x; cases pre x <;> rfl

theorem fragMerge_assoc {Q Γ : Type} (f g h : Fragment Q Γ) :
    fragMerge (fragMerge f g) h = fragMerge f (fragMerge g h) := by
  cases f with | mk qs1 qe1 du1 di1 do1 pr1 po1 ev1 =>
  cases g with | mk qs2 qe2 du2 di2 do2 pr2 po2 ev2 =>
  cases h with | mk qs3 qe3 du3 di3 do3 pr3 po3 ev3 =>
  simp only [fragMerge]
  congr 1
  · exact Nat.add_assoc du1 du2 du3
  · exact Int.add_assoc di1 di2 di3
  · rw [List.map_append, List.map_map, List.append_assoc]
    congr 1; congr 1
    apply List.map_congr_left
    intro x _; simp only [Function.comp_apply]; omega
  · funext x
    cases pr1 x with
    | some a => rfl
    | none =>
      cases pr2 (x - di1) with
      | some b => rfl
      | none =>
        have hsub : x - (di1 + di2) = x - di1 - di2 := by omega
        rw [hsub]
  · funext x
    have hsub : x - (di1 + di2) = x - di1 - di2 := by omega
    rw [hsub]
    cases po3 (x - di1 - di2) with
    | some c => rfl
    | none =>
      cases po2 (x - di1) <;> rfl
  · rw [List.map_append, List.map_map, List.append_assoc]
    congr 1; congr 1
    apply List.map_congr_left
    intro e _; simp only [Function.comp_apply]; exact (shiftEvent_add di1 di2 e).symm

theorem fragComp_assoc {Q Γ : Type} [BEq Q] [LawfulBEq Q] [BEq Γ] [LawfulBEq Γ]
    {f g h : Fragment Q Γ} (hf : ValidFrag f) (hg : ValidFrag g) (_hh : ValidFrag h) :
    (fragComp f g).bind (fun fg => fragComp fg h) =
    (fragComp g h).bind (fun gh => fragComp f gh) := by
  have hcompat_iff :
      (FragCompat f g ∧ FragCompat (fragMerge f g) h) ↔
      (FragCompat g h ∧ FragCompat f (fragMerge g h)) := by
    constructor
    · rintro ⟨⟨hq1, h1⟩, ⟨hq2, h2⟩⟩
      refine ⟨⟨hq2, ?_⟩, ⟨hq1, ?_⟩⟩
      · intro y a b hga hhb
        have hsub : (y + f.disp) - f.disp = y := by omega
        have hsub2 : (y + f.disp) - (f.disp + g.disp) = y - g.disp := by omega
        have hpost : (fragMerge f g).post (y + f.disp) = some a := by
          simp [fragMerge, hsub, hga]
        exact h2 (y + f.disp) a b hpost (by simpa [fragMerge, hsub2] using hhb)
      · intro x a b hfa hghb
        simp only [fragMerge] at hghb
        cases hgp : g.pre (x - f.disp) with
        | some c =>
          rw [hgp] at hghb
          have hcb : c = b := Option.some.inj hghb
          exact hcb ▸ h1 x a c hfa hgp
        | none =>
          rw [hgp] at hghb
          have hgpost : g.post (x - f.disp) = none := by
            have := hg.1 (x - f.disp)
            rw [hgp] at this
            cases hgp2 : g.post (x - f.disp) with
            | none => rfl
            | some _ => rw [hgp2] at this; simp at this
          have hpost : (fragMerge f g).post x = some a := by
            simp [fragMerge, hgpost, hfa]
          have hsub : x - (f.disp + g.disp) = x - f.disp - g.disp := by omega
          exact h2 x a b hpost (by simpa [fragMerge, hsub] using hghb)
    · rintro ⟨⟨hq2, h2⟩, ⟨hq1, h1⟩⟩
      refine ⟨⟨hq1, ?_⟩, ⟨hq2, ?_⟩⟩
      · intro x a b hfa hgb
        have hpre : (fragMerge g h).pre (x - f.disp) = some b := by
          simp [fragMerge, hgb]
        exact h1 x a b hfa hpre
      · intro x a b hfg hhb
        simp only [fragMerge] at hfg hhb
        have hsub : x - (f.disp + g.disp) = x - f.disp - g.disp := by omega
        cases hgpost : g.post (x - f.disp) with
        | some c =>
          rw [hgpost] at hfg
          have hca : c = a := Option.some.inj hfg
          exact hca ▸ h2 (x - f.disp) c b hgpost (by simpa [hsub] using hhb)
        | none =>
          rw [hgpost] at hfg
          have hgpre : g.pre (x - f.disp) = none := by
            have := hg.1 (x - f.disp)
            rw [hgpost] at this
            cases hgp2 : g.pre (x - f.disp) with
            | none => rfl
            | some _ => rw [hgp2] at this; simp at this
          have hpre : (fragMerge g h).pre (x - f.disp) = some b := by
            simp [fragMerge, hgpre, ← hsub, hhb]
          exact h1 x a b hfg hpre
  by_cases hL : FragCompat f g ∧ FragCompat (fragMerge f g) h
  · have hR := hcompat_iff.mp hL
    have hb1 : fragCompatBool f g = true := (fragCompatBool_iff hf).mpr hL.1
    have hb2 : fragCompatBool (fragMerge f g) h = true :=
      (fragCompatBool_iff (fragMerge_valid hf hg hL.1)).mpr hL.2
    have hb3 : fragCompatBool g h = true := (fragCompatBool_iff hg).mpr hR.1
    have hb4 : fragCompatBool f (fragMerge g h) = true := (fragCompatBool_iff hf).mpr hR.2
    simp only [fragComp, hb1, hb2, hb3, hb4, ite_true, Option.bind_some]
    rw [fragMerge_assoc]
  · have hR : ¬(FragCompat g h ∧ FragCompat f (fragMerge g h)) :=
      fun hr => hL (hcompat_iff.mpr hr)
    have hLnone : (fragComp f g).bind (fun fg => fragComp fg h) = none := by
      cases hb1 : fragCompatBool f g with
      | false => simp [fragComp, hb1]
      | true =>
        have hc1 : FragCompat f g := (fragCompatBool_iff hf).mp hb1
        have hnot2 : ¬FragCompat (fragMerge f g) h := fun hc2 => hL ⟨hc1, hc2⟩
        have hb2 : fragCompatBool (fragMerge f g) h = false := by
          cases h' : fragCompatBool (fragMerge f g) h with
          | false => rfl
          | true => exact False.elim (hnot2 ((fragCompatBool_iff (fragMerge_valid hf hg hc1)).mp h'))
        simp [fragComp, hb1, hb2]
    have hRnone : (fragComp g h).bind (fun gh => fragComp f gh) = none := by
      cases hb3 : fragCompatBool g h with
      | false => simp [fragComp, hb3]
      | true =>
        have hc3 : FragCompat g h := (fragCompatBool_iff hg).mp hb3
        have hnot4 : ¬FragCompat f (fragMerge g h) := fun hc4 => hR ⟨hc3, hc4⟩
        have hb4 : fragCompatBool f (fragMerge g h) = false := by
          cases h' : fragCompatBool f (fragMerge g h) with
          | false => rfl
          | true => exact False.elim (hnot4 ((fragCompatBool_iff hf).mp h'))
        simp [fragComp, hb3, hb4]
    rw [hLnone, hRnone]

theorem stepFrag_operational {Q Γ : Type} [BEq Q] [LawfulBEq Q] [BEq Γ] [LawfulBEq Γ]
    (q1 q2 : Q) (r w : Γ) (m : Int) (base : Int) (q0 : Q) (tape : Int → Γ) :
    (FragMatches (stepFrag q1 q2 r w m) q0 tape base ↔ q0 = q1 ∧ tape base = r) ∧
    (execFrag base (stepFrag q1 q2 r w m) q0 tape =
      some (q2, (fun y => if y == base then w else tape y), m) ↔ q0 = q1 ∧ tape base = r) := by
  have htape_eq : applyFragTape (stepFrag q1 q2 r w m) tape base =
      (fun y => if y == base then w else tape y) := by
    funext y
    simp only [applyFragTape, stepFrag]
    have hb : (y - base == 0) = (y == base) := by
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
    rw [hb]
    cases (y == base) <;> rfl
  have hm_iff : FragMatches (stepFrag q1 q2 r w m) q0 tape base ↔ q0 = q1 ∧ tape base = r := by
    constructor
    · intro hm
      refine ⟨hm.1, ?_⟩
      have h0 := hm.2 0 r (by simp [stepFrag])
      simpa [Int.add_zero] using h0
    · rintro ⟨hq, hr⟩
      refine ⟨hq, ?_⟩
      intro x a hpre
      simp only [stepFrag] at hpre
      cases hx : (x == 0)
      · rw [hx] at hpre; simp at hpre
      · rw [hx] at hpre
        have hx0 : x = 0 := beq_iff_eq.mp hx
        have ha : r = a := Option.some.inj hpre
        rw [hx0, Int.add_zero, ← ha]; exact hr
  refine ⟨hm_iff, ?_⟩
  have hv := (stepFrag_valid q1 q2 r w m).2.2.2 base q0 tape
  constructor
  · intro hex; exact hm_iff.mp (hv.2 _ _ _ hex).1
  · intro hqr
    have hex := hv.1 (hm_iff.mpr hqr)
    rw [htape_eq] at hex
    exact hex

theorem fragComp_operational_iff {Q Γ : Type} [BEq Q] [LawfulBEq Q] [BEq Γ] [LawfulBEq Γ]
    {f g fg : Fragment Q Γ} (hf : ValidFrag f) (hg : ValidFrag g)
    (hcomp : fragComp f g = some fg) (q : Q) (tape : Int → Γ) (hpos : Int) :
    (FragMatches fg q tape hpos ↔
      FragMatches f q tape hpos ∧
      FragMatches g f.qEnd (applyFragTape f tape hpos) (hpos + f.disp)) ∧
    applyFragTape fg tape hpos =
      applyFragTape g (applyFragTape f tape hpos) (hpos + f.disp) ∧
    hpos + fg.disp = (hpos + f.disp) + g.disp ∧
    (execFrag hpos fg q tape = some (fg.qEnd, applyFragTape fg tape hpos, fg.disp) ↔
      FragMatches fg q tape hpos) := by
  have hb : fragCompatBool f g = true := by
    unfold fragComp at hcomp
    cases h : fragCompatBool f g with
    | false => rw [h] at hcomp; simp at hcomp
    | true => rfl
  have hc : FragCompat f g := (fragCompatBool_iff hf).mp hb
  have hfg : fg = fragMerge f g := by
    unfold fragComp at hcomp; rw [hb] at hcomp; exact (Option.some.inj hcomp).symm
  subst hfg
  have hv := fragMerge_valid hf hg hc
  have hop := fragMerge_operational_iff hf.1 hc q tape hpos
  refine ⟨hop.1, hop.2, by simp only [fragMerge]; omega, ?_⟩
  constructor
  · intro hex; exact ((hv.2.2.2 hpos q tape).2 _ _ _ hex).1
  · intro hm; exact (hv.2.2.2 hpos q tape).1 hm

theorem fragComp_realizable {Q Γ : Type} [BEq Q] [LawfulBEq Q] [BEq Γ] [LawfulBEq Γ]
    {f g : Fragment Q Γ} (hf : ValidFrag f) (hg : ValidFrag g) (hq : f.qEnd = g.qStart)
    {q : Q} {tape : Int → Γ} {hpos : Int}
    (hmf : FragMatches f q tape hpos)
    (hmg : FragMatches g f.qEnd (applyFragTape f tape hpos) (hpos + f.disp)) :
    (fragComp f g).isSome = true ∧
    ∃ fg, fragComp f g = some fg ∧ FragMatches fg q tape hpos ∧
      execFrag hpos fg q tape = some (fg.qEnd, applyFragTape fg tape hpos, fg.disp) := by
  have hc : FragCompat f g := by
    refine ⟨hq, ?_⟩
    intro x a b hfa hgb
    have hm := hmg.2 (x - f.disp) b hgb
    simp only [applyFragTape] at hm
    have haddr : hpos + f.disp + (x - f.disp) = hpos + x := by omega
    have hsub : hpos + x - hpos = x := by omega
    rw [haddr, hsub, hfa] at hm
    exact hm
  have hb : fragCompatBool f g = true := (fragCompatBool_iff hf).mpr hc
  have hcomp : fragComp f g = some (fragMerge f g) := by simp only [fragComp, hb, ite_true]
  have hop := fragComp_operational_iff hf hg hcomp q tape hpos
  have hmfg : FragMatches (fragMerge f g) q tape hpos := hop.1.mpr ⟨hmf, hmg⟩
  refine ⟨by rw [hcomp]; rfl, fragMerge f g, hcomp, hmfg, hop.2.2.2.mpr hmfg⟩

def scanCell (r : Nat) (c : Int) : Bool → Nat → Nat → List Int → (Bool × Nat × Nat)
  | seen, maxD, acc, [] => (seen, maxD, acc)
  | seen, maxD, acc, x :: xs =>
    if x == c then
      let acc' := if seen && decide (r ≤ maxD) then acc + 1 else acc
      scanCell r c true 0 acc' xs
    else
      let maxD' := if seen then max maxD (Int.natAbs (x - c)) else maxD
      scanCell r c seen maxD' acc xs

def cellReturns (r : Nat) (walk : List Int) (c : Int) : Nat :=
  (scanCell r c false 0 0 walk).2.2

theorem scanCell_append (r : Nat) (c : Int) (seen : Bool) (maxD acc : Nat) (w1 w2 : List Int) :
    scanCell r c seen maxD acc (w1 ++ w2) =
      let st := scanCell r c seen maxD acc w1
      scanCell r c st.1 st.2.1 st.2.2 w2 := by
  induction w1 generalizing seen maxD acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, scanCell]
    cases (x == c)
    · simp only [Bool.false_eq_true, ite_false]; exact ih seen _ acc
    · simp only [ite_true]; exact ih true 0 _

theorem scanCell_acc_shift (r : Nat) (c : Int) (seen : Bool) (maxD acc k : Nat) (w : List Int) :
    scanCell r c seen maxD (acc + k) w =
      let st := scanCell r c seen maxD acc w
      (st.1, st.2.1, st.2.2 + k) := by
  induction w generalizing seen maxD acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [scanCell]
    cases (x == c)
    · simp only [Bool.false_eq_true, ite_false]; exact ih seen _ acc
    · simp only [ite_true]
      cases (seen && decide (r ≤ maxD))
      · simp only [Bool.false_eq_true, ite_false]; exact ih true 0 acc
      · simp only [ite_true]
        have h1 : acc + k + 1 = (acc + 1) + k := by omega
        rw [h1]; exact ih true 0 (acc + 1)

theorem scanCell_not_mem (r : Nat) (c : Int) (seen : Bool) (maxD acc : Nat) {w : List Int}
    (hnot : c ∉ w) :
    (scanCell r c seen maxD acc w).1 = seen ∧ (scanCell r c seen maxD acc w).2.2 = acc := by
  induction w generalizing maxD with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have hne : x ≠ c := fun h => hnot (by simp [h])
    have hnot' : c ∉ xs := fun h => hnot (List.mem_cons_of_mem x h)
    have hbf : (x == c) = false := beq_false_of_ne hne
    simp only [scanCell, hbf, Bool.false_eq_true, ite_false]
    exact ih _ hnot'

theorem scanCell_start_bounds (r : Nat) (c : Int) (w : List Int) (seen : Bool) (maxD : Nat) :
    (scanCell r c false 0 0 w).2.2 ≤ (scanCell r c seen maxD 0 w).2.2 ∧
    (scanCell r c seen maxD 0 w).2.2 ≤ (scanCell r c false 0 0 w).2.2 + 1 := by
  induction w generalizing seen maxD with
  | nil => simp [scanCell]
  | cons x xs ih =>
    simp only [scanCell]
    cases (x == c)
    · simp only [Bool.false_eq_true, ite_false]
      exact ih seen (if seen then max maxD (Int.natAbs (x - c)) else maxD)
    · simp only [ite_true, Bool.false_and, Bool.false_eq_true, ite_false]
      cases (seen && decide (r ≤ maxD))
      · simp only [Bool.false_eq_true, ite_false]; exact ⟨Nat.le_refl _, Nat.le_succ _⟩
      · simp only [ite_true]
        have hsh := scanCell_acc_shift r c true 0 0 1 xs
        rw [Nat.zero_add] at hsh
        rw [hsh]; exact ⟨Nat.le_succ _, Nat.le_refl _⟩

theorem cellReturns_append_bounds (r : Nat) (w1 w2 : List Int) (c : Int) :
    cellReturns r w1 c + cellReturns r w2 c ≤ cellReturns r (w1 ++ w2) c ∧
    cellReturns r (w1 ++ w2) c ≤
      cellReturns r w1 c + cellReturns r w2 c + (if c ∈ w1 ∧ c ∈ w2 then 1 else 0) := by
  simp only [cellReturns, scanCell_append]
  let st := scanCell r c false 0 0 w1
  have hsh := scanCell_acc_shift r c st.1 st.2.1 0 st.2.2 w2
  rw [Nat.zero_add] at hsh
  have hval : (scanCell r c st.1 st.2.1 st.2.2 w2).2.2 =
      (scanCell r c st.1 st.2.1 0 w2).2.2 + st.2.2 := by
    rw [hsh]
  change st.2.2 + (scanCell r c false 0 0 w2).2.2 ≤ (scanCell r c st.1 st.2.1 st.2.2 w2).2.2 ∧
         (scanCell r c st.1 st.2.1 st.2.2 w2).2.2 ≤
           st.2.2 + (scanCell r c false 0 0 w2).2.2 + (if c ∈ w1 ∧ c ∈ w2 then 1 else 0)
  rw [hval]
  have hb := scanCell_start_bounds r c w2 st.1 st.2.1
  constructor
  · omega
  · by_cases h1 : c ∈ w1
    · by_cases h2 : c ∈ w2
      · simp only [h1, h2, and_self, ite_true]; omega
      · have hn2 := scanCell_not_mem r c st.1 st.2.1 0 h2
        have hn2' := scanCell_not_mem r c false 0 0 h2
        rw [hn2.2, hn2'.2]; omega
    · have hn1 := scanCell_not_mem r c false 0 0 h1
      have hst1 : st.1 = false := hn1.1
      have hst2 : st.2.2 = 0 := hn1.2
      rw [hst1, hst2]
      have hzero : ∀ (zs : List Int) (m : Nat),
          (scanCell r c false m 0 zs).2.2 = (scanCell r c false 0 0 zs).2.2 := by
        intro zs
        induction zs with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro m
          simp only [scanCell]
          cases (x == c)
          · simp only [Bool.false_eq_true, ite_false]; exact ih m
          · simp only [ite_true, Bool.false_and]
      rw [hzero w2 st.2.1]; omega

theorem scanCell_antitone_r : ∀ {r1 r2 : Nat}, r1 ≤ r2 → ∀ (c : Int)
    (seen : Bool) (maxD acc1 acc2 : Nat) (w : List Int),
    acc1 ≤ acc2 →
    (scanCell r2 c seen maxD acc1 w).2.2 ≤ (scanCell r1 c seen maxD acc2 w).2.2 := by
  intro r1 r2 hr c seen maxD acc1 acc2 w hacc
  induction w generalizing seen maxD acc1 acc2 with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [scanCell]
    cases (x == c)
    · simp only [Bool.false_eq_true, ite_false]
      exact ih _ _ _ _ hacc
    · simp only [ite_true]
      apply ih
      by_cases hs : seen = true
      · subst hs
        by_cases h2 : r2 ≤ maxD
        · have h1 : r1 ≤ maxD := Nat.le_trans hr h2
          simp [h1, h2]; omega
        · by_cases h1 : r1 ≤ maxD <;> simp [h1, h2] <;> omega
      · have hsf : seen = false := by cases seen <;> simp_all
        subst hsf; simp [hacc]

theorem cellReturns_antitone {r1 r2 : Nat} (h : r1 ≤ r2) (w : List Int) (c : Int) :
    cellReturns r2 w c ≤ cellReturns r1 w c :=
  scanCell_antitone_r h c false 0 0 0 w (Nat.le_refl 0)

def dedupInt : List Int → List Int
  | [] => []
  | x :: xs => if xs.contains x then dedupInt xs else x :: dedupInt xs

theorem mem_dedupInt {x : Int} {xs : List Int} : x ∈ dedupInt xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupInt]
  | cons y ys ih =>
    simp only [dedupInt]
    cases h : ys.contains y
    · simp only [Bool.false_eq_true, ite_false, List.mem_cons, ih]
    · simp only [ite_true, ih]
      have hy : y ∈ ys := List.contains_iff_mem.mp h
      constructor
      · intro hx; exact List.mem_cons_of_mem y hx
      · intro hx
        cases List.mem_cons.mp hx with
        | inl hxy => exact hxy ▸ hy
        | inr hys => exact hys

theorem dedupInt_nodup (xs : List Int) : (dedupInt xs).Nodup := by
  induction xs with
  | nil => simp [dedupInt]
  | cons y ys ih =>
    simp only [dedupInt]
    cases h : ys.contains y
    · simp only [Bool.false_eq_true, ite_false, List.nodup_cons]
      refine ⟨?_, ih⟩
      intro hmem
      have hy : y ∈ ys := mem_dedupInt.mp hmem
      have ht : ys.contains y = true := List.contains_iff_mem.mpr hy
      rw [ht] at h; exact Bool.false_ne_true h.symm
    · simp only [ite_true]; exact ih

def freeReturn1 (r : Nat) (w : List Int) : Nat :=
  listSum ((dedupInt w).map fun c => cellReturns r w c - 1)

theorem listSum_map_congr_support {f : Int → Nat} {xs ys : List Int}
    (hx : xs.Nodup) (hy : ys.Nodup)
    (h1 : ∀ c, f c ≠ 0 → c ∈ xs → c ∈ ys)
    (h2 : ∀ c, f c ≠ 0 → c ∈ ys → c ∈ xs) :
    listSum (xs.map f) = listSum (ys.map f) := by
  induction xs generalizing ys with
  | nil =>
    have hzero : ∀ c ∈ ys, f c = 0 := by
      intro c hc
      by_cases hfc : f c = 0
      · exact hfc
      · exact False.elim (List.not_mem_nil (h2 c hfc hc))
    have hys0 : ∀ zs : List Int, (∀ c ∈ zs, f c = 0) → listSum (zs.map f) = 0 := by
      intro zs hz
      induction zs with
      | nil => rfl
      | cons z zs ihz =>
        simp only [List.map, listSum, hz z (by simp), ihz (fun c hc => hz c (by simp [hc]))]
    exact (hys0 ys hzero).symm
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp hx
    by_cases hfx : f x = 0
    · simp only [List.map, listSum, hfx, Nat.zero_add]
      apply ih hnd.2 hy
      · intro c hfc hcx; exact h1 c hfc (List.mem_cons_of_mem x hcx)
      · intro c hfc hcy
        cases List.mem_cons.mp (h2 c hfc hcy) with
        | inl heq => exact False.elim (hfc (heq ▸ hfx))
        | inr hxs => exact hxs
    · have hx_in_y : x ∈ ys := h1 x hfx (by simp)
      let ys' := ys.filter (· != x)
      have hys'_nd : ys'.Nodup := hy.filter _
      have hsplit_y : listSum (ys.map f) = f x + listSum (ys'.map f) := by
        have hgen : ∀ (zs : List Int), zs.Nodup → x ∈ zs →
            listSum (zs.map f) = f x + listSum ((zs.filter (· != x)).map f) := by
          intro zs hzs hxz
          induction zs with
          | nil => simp at hxz
          | cons z zs ihz =>
            have hzn := List.nodup_cons.mp hzs
            cases List.mem_cons.mp hxz with
            | inl hzx =>
              subst hzx
              have hfilt : zs.filter (· != x) = zs := by
                rw [List.filter_eq_self]
                intro c hc
                simp only [bne_iff_ne]
                intro hcx; exact hzn.1 (hcx ▸ hc)
              simp [List.filter, hfilt, listSum]
            | inr hxzs =>
              have hne : z ≠ x := fun h => hzn.1 (h ▸ hxzs)
              have hbn : (z != x) = true := bne_iff_ne.mpr hne
              simp only [List.filter, hbn, List.map, listSum, ihz hzn.2 hxzs]
              omega
        exact hgen ys hy hx_in_y
      simp only [List.map, listSum, hsplit_y]
      congr 1
      apply ih hnd.2 hys'_nd
      · intro c hfc hcx
        have hne : c ≠ x := fun h => hnd.1 (h ▸ hcx)
        exact List.mem_filter.mpr ⟨h1 c hfc (List.mem_cons_of_mem x hcx), bne_iff_ne.mpr hne⟩
      · intro c hfc hcy'
        have hf := List.mem_filter.mp hcy'
        have hne : c ≠ x := bne_iff_ne.mp hf.2
        cases List.mem_cons.mp (h2 c hfc hf.1) with
        | inl heq => exact False.elim (hne heq)
        | inr hxs => exact hxs

theorem listSum_map_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ a ∈ xs, f a ≤ g a) : listSum (xs.map f) ≤ listSum (xs.map g) := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    simp only [List.map, listSum]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem listSum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    listSum (xs.map fun a => f a + g a) = listSum (xs.map f) + listSum (xs.map g) := by
  induction xs with
  | nil => simp [listSum]
  | cons a xs ih => simp [listSum, ih]; omega

theorem freeReturn1_antitone {r1 r2 : Nat} (h : r1 ≤ r2) (w : List Int) :
    freeReturn1 r2 w ≤ freeReturn1 r1 w := by
  unfold freeReturn1
  apply listSum_map_le
  intro c _
  have := cellReturns_antitone h w c
  omega

theorem freeReturn1_eq_sum_superset (r : Nat) (w U : List Int)
    (hU : U.Nodup) (hsub : ∀ c ∈ w, c ∈ U) :
    freeReturn1 r w = listSum (U.map fun c => cellReturns r w c - 1) := by
  unfold freeReturn1
  apply listSum_map_congr_support (dedupInt_nodup w) hU
  · intro c _ hc; exact hsub c (mem_dedupInt.mp hc)
  · intro c hne _
    apply mem_dedupInt.mpr
    by_cases hcw : c ∈ w
    · exact hcw
    · exfalso
      have h0 := (scanCell_not_mem r c false 0 0 hcw).2
      simp [cellReturns, h0] at hne

theorem freeReturn1_append_bounds (r : Nat) (w1 w2 : List Int) :
    freeReturn1 r w1 + freeReturn1 r w2 ≤ freeReturn1 r (w1 ++ w2) ∧
    freeReturn1 r (w1 ++ w2) ≤
      freeReturn1 r w1 + freeReturn1 r w2 +
      2 * ((dedupInt w1).filter fun c => w2.contains c).length := by
  let U := dedupInt (w1 ++ w2)
  have hUnd : U.Nodup := dedupInt_nodup (w1 ++ w2)
  have h1 : freeReturn1 r w1 = listSum (U.map fun c => cellReturns r w1 c - 1) :=
    freeReturn1_eq_sum_superset r w1 U hUnd (fun c hc => mem_dedupInt.mpr (List.mem_append_left w2 hc))
  have h2 : freeReturn1 r w2 = listSum (U.map fun c => cellReturns r w2 c - 1) :=
    freeReturn1_eq_sum_superset r w2 U hUnd (fun c hc => mem_dedupInt.mpr (List.mem_append_right w1 hc))
  rw [h1, h2]
  constructor
  · rw [← listSum_map_add]
    unfold freeReturn1
    apply listSum_map_le
    intro c _
    have hb := (cellReturns_append_bounds r w1 w2 c).1
    omega
  · let ind : Int → Nat := fun c => if w1.contains c && w2.contains c then 2 else 0
    have hind_eq : listSum (U.map ind) =
        2 * ((dedupInt w1).filter fun c => w2.contains c).length := by
      have hstep : listSum (U.map ind) = listSum ((dedupInt w1).map ind) := by
        apply listSum_map_congr_support hUnd (dedupInt_nodup w1)
        · intro c hne _
          apply mem_dedupInt.mpr
          cases hc : (w1.contains c && w2.contains c)
          · simp only [ind, hc, Bool.false_eq_true, ite_false] at hne; exact False.elim (hne rfl)
          · exact List.contains_iff_mem.mp (Bool.and_eq_true _ _ |>.mp hc).1
        · intro c _ hc
          exact mem_dedupInt.mpr (List.mem_append_left w2 (mem_dedupInt.mp hc))
      rw [hstep]
      have hgen : ∀ (zs : List Int), (∀ c ∈ zs, c ∈ w1) →
          listSum (zs.map ind) = 2 * (zs.filter fun c => w2.contains c).length := by
        intro zs hzs
        induction zs with
        | nil => simp [listSum]
        | cons z zs ih =>
          have hz1 : w1.contains z = true := List.contains_iff_mem.mpr (hzs z (by simp))
          have hih := ih (fun c hc => hzs c (List.mem_cons_of_mem z hc))
          cases hz2 : w2.contains z
          · simp only [List.map, listSum, List.filter, hz2, hih]
            have hind0 : ind z = 0 := by simp only [ind, hz1, hz2, Bool.and_false, Bool.false_eq_true, ite_false]
            rw [hind0, Nat.zero_add]
          · simp only [List.map, listSum, List.filter, hz2, List.length_cons, hih]
            have hind2 : ind z = 2 := by simp only [ind, hz1, hz2, Bool.and_self, ite_true]
            rw [hind2]; omega
      exact hgen (dedupInt w1) (fun c hc => mem_dedupInt.mp hc)
    rw [← hind_eq, ← listSum_map_add, ← listSum_map_add]
    unfold freeReturn1
    apply listSum_map_le
    intro c _
    have hb := (cellReturns_append_bounds r w1 w2 c).2
    by_cases h1c : c ∈ w1
    · by_cases h2c : c ∈ w2
      · have hb1 : w1.contains c = true := List.contains_iff_mem.mpr h1c
        have hb2 : w2.contains c = true := List.contains_iff_mem.mpr h2c
        simp only [h1c, h2c, and_self, ite_true] at hb
        simp only [ind, hb1, hb2, Bool.and_self, ite_true]
        omega
      · have h0 := (scanCell_not_mem r c false 0 0 h2c).2
        have hcr2 : cellReturns r w2 c = 0 := h0
        simp only [h1c, h2c, and_false, ite_false] at hb
        omega
    · have h0 := (scanCell_not_mem r c false 0 0 h1c).2
      have hcr1 : cellReturns r w1 c = 0 := h0
      simp only [h1c, false_and, ite_false] at hb
      omega

theorem freeReturn1_append_disjoint (r : Nat) (w1 w2 : List Int)
    (hdisj : ∀ c, c ∈ w1 → c ∉ w2) :
    freeReturn1 r (w1 ++ w2) = freeReturn1 r w1 + freeReturn1 r w2 := by
  have hb := freeReturn1_append_bounds r w1 w2
  have hnil : (dedupInt w1).filter (fun c => w2.contains c) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    simp only [List.contains_iff_mem]
    exact hdisj c (mem_dedupInt.mp hc)
  rw [hnil] at hb
  simp at hb
  omega

def walkSpan : List Int → Nat
  | [] => 0
  | x :: xs => Int.natAbs (xs.foldl max x - xs.foldl min x)

theorem foldl_min_le : ∀ (xs : List Int) (a : Int),
    xs.foldl min a ≤ a ∧ ∀ y ∈ xs, xs.foldl min a ≤ y := by
  intro xs
  induction xs with
  | nil => intro a; exact ⟨Int.le_refl a, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x xs ih =>
    intro a
    have ⟨h1, h2⟩ := ih (min a x)
    refine ⟨Int.le_trans h1 (Int.min_le_left a x), ?_⟩
    intro y hy
    cases List.mem_cons.mp hy with
    | inl hyx => subst hyx; exact Int.le_trans h1 (Int.min_le_right a y)
    | inr hxs => exact h2 y hxs

theorem le_foldl_max : ∀ (xs : List Int) (a : Int),
    a ≤ xs.foldl max a ∧ ∀ y ∈ xs, y ≤ xs.foldl max a := by
  intro xs
  induction xs with
  | nil => intro a; exact ⟨Int.le_refl a, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x xs ih =>
    intro a
    have ⟨h1, h2⟩ := ih (max a x)
    refine ⟨Int.le_trans (Int.le_max_left a x) h1, ?_⟩
    intro y hy
    cases List.mem_cons.mp hy with
    | inl hyx => subst hyx; exact Int.le_trans (Int.le_max_right a y) h1
    | inr hxs => exact h2 y hxs

theorem dist_le_walkSpan {w : List Int} {x y : Int} (hx : x ∈ w) (hy : y ∈ w) :
    Int.natAbs (x - y) ≤ walkSpan w := by
  cases w with
  | nil => simp at hx
  | cons a xs =>
    simp only [walkSpan]
    have hlo := foldl_min_le xs a
    have hhi := le_foldl_max xs a
    have hx_lo : xs.foldl min a ≤ x := by
      cases List.mem_cons.mp hx with | inl h => exact h ▸ hlo.1 | inr h => exact hlo.2 x h
    have hx_hi : x ≤ xs.foldl max a := by
      cases List.mem_cons.mp hx with | inl h => exact h ▸ hhi.1 | inr h => exact hhi.2 x h
    have hy_lo : xs.foldl min a ≤ y := by
      cases List.mem_cons.mp hy with | inl h => exact h ▸ hlo.1 | inr h => exact hlo.2 y h
    have hy_hi : y ≤ xs.foldl max a := by
      cases List.mem_cons.mp hy with | inl h => exact h ▸ hhi.1 | inr h => exact hhi.2 y h
    omega

theorem freeReturn1_eq_zero_of_gt_span {w : List Int} {r : Nat} (hr : walkSpan w < r) :
    freeReturn1 r w = 0 := by
  have hcell : ∀ c ∈ w, cellReturns r w c = 0 := by
    intro c hc
    have hgen : ∀ (xs : List Int) (seen : Bool) (maxD : Nat),
        (∀ x ∈ xs, x ∈ w) → maxD < r → (scanCell r c seen maxD 0 xs).2.2 = 0 := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _; rfl
      | cons x xs ih =>
        intro seen maxD hsub hmax
        simp only [scanCell]
        cases (x == c)
        · simp only [Bool.false_eq_true, ite_false]
          apply ih seen _ (fun y hy => hsub y (List.mem_cons_of_mem x hy))
          by_cases hs : seen = true
          · subst hs
            have hdist : Int.natAbs (x - c) ≤ walkSpan w :=
              dist_le_walkSpan (hsub x (by simp)) hc
            simp only [ite_true]
            omega
          · have hsf : seen = false := by cases seen <;> simp_all
            subst hsf; simpa using hmax
        · simp only [ite_true]
          have hnot : ¬(r ≤ maxD) := by omega
          simp only [decide_eq_false hnot, Bool.and_false, Bool.false_eq_true, ite_false]
          exact ih true 0 (fun y hy => hsub y (List.mem_cons_of_mem x hy)) (by omega)
    exact hgen w false 0 (fun _ h => h) (by omega)
  unfold freeReturn1
  have hzero : ∀ zs : List Int, (∀ c ∈ zs, cellReturns r w c = 0) →
      listSum (zs.map fun c => cellReturns r w c - 1) = 0 := by
    intro zs hzs
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      simp [listSum, hzs z (by simp), ih (fun c hc => hzs c (List.mem_cons_of_mem z hc))]
  exact hzero (dedupInt w) (fun c hc => hcell c (mem_dedupInt.mp hc))

def lambdaAt (w : List Int) (r : Nat) : Nat :=
  let f := freeReturn1 r w
  r + ceilSqrt (f * ceilLog2 (f + 2))

def lambdaCost (w : List Int) : Nat :=
  listMin ((List.range (walkSpan w + 1)).map fun i => lambdaAt w (i + 1))

theorem lambdaCost_le_all (w : List Int) (r : Nat) (hr : 1 ≤ r) :
    lambdaCost w ≤ lambdaAt w r := by
  by_cases hle : r ≤ walkSpan w + 1
  · unfold lambdaCost
    apply listMin_le
    rw [List.mem_map]
    exact ⟨r - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩
  · have hgt : walkSpan w < r := by omega
    have hsp : lambdaCost w ≤ lambdaAt w (walkSpan w + 1) := by
      unfold lambdaCost
      apply listMin_le
      rw [List.mem_map]
      exact ⟨walkSpan w, List.mem_range.mpr (by omega), rfl⟩
    have hzero : freeReturn1 (walkSpan w + 1) w = 0 :=
      freeReturn1_eq_zero_of_gt_span (by omega)
    have hlat : lambdaAt w (walkSpan w + 1) = walkSpan w + 1 := by
      simp [lambdaAt, hzero, ceilSqrt_zero]
    have hlat_r : r ≤ lambdaAt w r := Nat.le_add_right r _
    omega

theorem lambdaCost_attained (w : List Int) :
    ∃ r, 1 ≤ r ∧ lambdaCost w = lambdaAt w r := by
  have hne : ((List.range (walkSpan w + 1)).map fun i => lambdaAt w (i + 1)) ≠ [] := by
    rw [List.range_succ]; simp
  have hmem := listMin_mem hne
  rw [List.mem_map] at hmem
  rcases hmem with ⟨i, _, hi⟩
  exact ⟨i + 1, Nat.succ_pos i, hi.symm⟩

theorem lambdaCost_le_span_succ (w : List Int) : lambdaCost w ≤ walkSpan w + 1 := by
  have h1 := lambdaCost_le_all w (walkSpan w + 1) (Nat.succ_pos _)
  have h0 : freeReturn1 (walkSpan w + 1) w = 0 := freeReturn1_eq_zero_of_gt_span (by omega)
  simp only [lambdaAt, h0, Nat.zero_mul, ceilSqrt_zero, Nat.add_zero] at h1
  exact h1

theorem lambdaCost_mono_append (w1 w2 : List Int) :
    lambdaCost w1 ≤ lambdaCost (w1 ++ w2) ∧ lambdaCost w2 ≤ lambdaCost (w1 ++ w2) := by
  obtain ⟨r, hr, hreq⟩ := lambdaCost_attained (w1 ++ w2)
  have hle1 : freeReturn1 r w1 ≤ freeReturn1 r (w1 ++ w2) := by
    have := (freeReturn1_append_bounds r w1 w2).1; omega
  have hle2 : freeReturn1 r w2 ≤ freeReturn1 r (w1 ++ w2) := by
    have := (freeReturn1_append_bounds r w1 w2).1; omega
  have hmono : ∀ a b, a ≤ b → ceilSqrt (a * ceilLog2 (a + 2)) ≤ ceilSqrt (b * ceilLog2 (b + 2)) := by
    intro a b hab
    exact ceilSqrt_mono (Nat.mul_le_mul hab (ceilLog2_mono (by omega)))
  constructor
  · rw [hreq]
    exact Nat.le_trans (lambdaCost_le_all w1 r hr)
      (Nat.add_le_add_left (hmono _ _ hle1) r)
  · rw [hreq]
    exact Nat.le_trans (lambdaCost_le_all w2 r hr)
      (Nat.add_le_add_left (hmono _ _ hle2) r)

theorem ceilSqrt_flog_add_le (a b : Nat) :
    ceilSqrt ((a + b) * ceilLog2 (a + b + 2)) ≤
      2 * (ceilSqrt (a * ceilLog2 (a + 2)) + ceilSqrt (b * ceilLog2 (b + 2))) := by
  have haux : ∀ x y, x ≤ y →
      ceilSqrt ((x + y) * ceilLog2 (x + y + 2)) ≤ 2 * ceilSqrt (y * ceilLog2 (y + 2)) := by
    intro x y hxy
    rw [ceilSqrt_le_iff]
    have hlog : ceilLog2 (x + y + 2) ≤ 2 * ceilLog2 (y + 2) := by
      have h1 : ceilLog2 (x + y + 2) ≤ ceilLog2 (2 * (y + 2)) := ceilLog2_mono (by omega)
      have h2 := ceilLog2_double_le (y + 2)
      have h3 : 1 ≤ ceilLog2 (y + 2) := ceilLog2_pos (by omega)
      omega
    have hmul : (x + y) * ceilLog2 (x + y + 2) ≤ (2 * y) * (2 * ceilLog2 (y + 2)) :=
      Nat.mul_le_mul (by omega) hlog
    have hsq := ceilSqrt_sq_ge (y * ceilLog2 (y + 2))
    have h4 : (2 * y) * (2 * ceilLog2 (y + 2)) = 4 * (y * ceilLog2 (y + 2)) := by ac_rfl
    have h4s : 2 * ceilSqrt (y * ceilLog2 (y + 2)) * (2 * ceilSqrt (y * ceilLog2 (y + 2))) =
        4 * (ceilSqrt (y * ceilLog2 (y + 2)) * ceilSqrt (y * ceilLog2 (y + 2))) := by ac_rfl
    rw [h4] at hmul
    rw [h4s]
    exact Nat.le_trans hmul (Nat.mul_le_mul_left 4 hsq)
  by_cases hab : a ≤ b
  · have := haux a b hab; omega
  · have hba : b ≤ a := Nat.le_of_not_ge hab
    have := haux b a hba
    rw [Nat.add_comm b a] at this
    omega

theorem lambdaCost_subadd_disjoint (w1 w2 : List Int) (hdisj : ∀ c, c ∈ w1 → c ∉ w2) :
    lambdaCost (w1 ++ w2) ≤ 2 * (lambdaCost w1 + lambdaCost w2) := by
  obtain ⟨r1, hr1, heq1⟩ := lambdaCost_attained w1
  obtain ⟨r2, hr2, heq2⟩ := lambdaCost_attained w2
  let r := max r1 r2
  have hr : 1 ≤ r := Nat.le_trans hr1 (Nat.le_max_left r1 r2)
  have h1 := lambdaCost_le_all (w1 ++ w2) r hr
  have hf1 : freeReturn1 r w1 ≤ freeReturn1 r1 w1 := freeReturn1_antitone (Nat.le_max_left r1 r2) w1
  have hf2 : freeReturn1 r w2 ≤ freeReturn1 r2 w2 := freeReturn1_antitone (Nat.le_max_right r1 r2) w2
  have hf_sum : freeReturn1 r (w1 ++ w2) ≤ freeReturn1 r1 w1 + freeReturn1 r2 w2 := by
    rw [freeReturn1_append_disjoint r w1 w2 hdisj]; omega
  have hcs : ceilSqrt (freeReturn1 r (w1 ++ w2) * ceilLog2 (freeReturn1 r (w1 ++ w2) + 2)) ≤
      2 * (ceilSqrt (freeReturn1 r1 w1 * ceilLog2 (freeReturn1 r1 w1 + 2)) +
           ceilSqrt (freeReturn1 r2 w2 * ceilLog2 (freeReturn1 r2 w2 + 2))) := by
    exact Nat.le_trans
      (ceilSqrt_mono (Nat.mul_le_mul hf_sum (ceilLog2_mono (by omega))))
      (ceilSqrt_flog_add_le _ _)
  simp only [lambdaAt] at h1 heq1 heq2
  rw [heq1, heq2]
  have hrle : r ≤ r1 + r2 := by
    simp only [r]
    by_cases h : r1 ≤ r2
    · rw [Nat.max_eq_right h]; omega
    · rw [Nat.max_eq_left (Nat.le_of_not_ge h)]; omega
  omega

def fragWalk {Q Γ : Type} (f : Fragment Q Γ) : List Int :=
  f.events.map fun e => e.pos

theorem fragWalk_merge {Q Γ : Type} (f g : Fragment Q Γ) :
    fragWalk (fragMerge f g) = fragWalk f ++ (fragWalk g).map (· + f.disp) := by
  simp only [fragWalk, fragMerge, List.map_append, List.map_map]
  congr 1

theorem scanCell_shift (r : Nat) (c d : Int) (seen : Bool) (maxD acc : Nat) (w : List Int) :
    scanCell r (c + d) seen maxD acc (w.map (· + d)) = scanCell r c seen maxD acc w := by
  induction w generalizing seen maxD acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, scanCell]
    have hbeq : (x + d == c + d) = (x == c) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]; omega
    rw [hbeq]
    cases (x == c)
    · simp only [Bool.false_eq_true, ite_false]
      have hsub : x + d - (c + d) = x - c := by omega
      rw [hsub]; exact ih seen _ acc
    · simp only [ite_true]; exact ih true 0 _

theorem cellReturns_shift (r : Nat) (w : List Int) (c d : Int) :
    cellReturns r (w.map (· + d)) (c + d) = cellReturns r w c := by
  simp only [cellReturns, scanCell_shift]

theorem freeReturn1_shift (r : Nat) (w : List Int) (d : Int) :
    freeReturn1 r (w.map (· + d)) = freeReturn1 r w := by
  let U := (dedupInt w).map (· + d)
  have hUnd : U.Nodup := nodup_map_inj (fun a b hab => by omega) (dedupInt_nodup w)
  have hsub : ∀ y ∈ w.map (· + d), y ∈ U := by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact List.mem_map.mpr ⟨x, mem_dedupInt.mpr hx, rfl⟩
  rw [freeReturn1_eq_sum_superset r (w.map (· + d)) U hUnd hsub]
  simp only [U, List.map_map]
  have hcongr : ((fun c => cellReturns r (w.map (· + d)) c - 1) ∘ (· + d)) =
      (fun c => cellReturns r w c - 1) := by
    funext c; simp only [Function.comp_apply, cellReturns_shift]
  rw [hcongr]
  rfl

theorem walkSpan_shift (w : List Int) (d : Int) : walkSpan (w.map (· + d)) = walkSpan w := by
  cases w with
  | nil => rfl
  | cons x xs =>
    have hmax : ∀ (ys : List Int) (a : Int),
        (ys.map (· + d)).foldl max (a + d) = ys.foldl max a + d := by
      intro ys
      induction ys with
      | nil => intro _; rfl
      | cons y ys ih =>
        intro a
        simp only [List.map_cons, List.foldl_cons]
        have hm : max (a + d) (y + d) = max a y + d := by omega
        rw [hm]; exact ih (max a y)
    have hmin : ∀ (ys : List Int) (a : Int),
        (ys.map (· + d)).foldl min (a + d) = ys.foldl min a + d := by
      intro ys
      induction ys with
      | nil => intro _; rfl
      | cons y ys ih =>
        intro a
        simp only [List.map_cons, List.foldl_cons]
        have hm : min (a + d) (y + d) = min a y + d := by omega
        rw [hm]; exact ih (min a y)
    simp only [List.map_cons, walkSpan, hmax, hmin]
    have hsub : xs.foldl max x + d - (xs.foldl min x + d) = xs.foldl max x - xs.foldl min x := by omega
    rw [hsub]

theorem lambdaCost_shift (w : List Int) (d : Int) : lambdaCost (w.map (· + d)) = lambdaCost w := by
  unfold lambdaCost
  rw [walkSpan_shift]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [lambdaAt, freeReturn1_shift]

theorem thm_path_calculus_monoid_and_lambda :
    (∀ {Q Γ : Type} [BEq Q] [LawfulBEq Q] [BEq Γ] [LawfulBEq Γ]
       (f g h : Fragment Q Γ),
       ValidFrag f → ValidFrag g → ValidFrag h →
       fragComp (idFrag f.qStart) f = some f ∧
       fragComp f (idFrag f.qEnd) = some f ∧
       (fragComp f g).bind (fun fg => fragComp fg h) =
       (fragComp g h).bind (fun gh => fragComp f gh) ∧
       (∀ fg, fragComp f g = some fg →
         ValidFrag fg ∧ fg.dur = f.dur + g.dur ∧ fg.disp = f.disp + g.disp ∧
         fg.events = f.events ++ g.events.map (shiftEvent f.disp) ∧
         (∀ r, freeReturn1 r (fragWalk f) + freeReturn1 r (fragWalk g) ≤ freeReturn1 r (fragWalk fg)) ∧
         lambdaCost (fragWalk f) ≤ lambdaCost (fragWalk fg) ∧
         lambdaCost (fragWalk g) ≤ lambdaCost (fragWalk fg) ∧
         ((∀ c, c ∈ fragWalk f → c ∉ (fragWalk g).map (· + f.disp)) →
           lambdaCost (fragWalk fg) ≤ 2 * (lambdaCost (fragWalk f) + lambdaCost (fragWalk g))))) ∧
    (∀ {Q Γ : Type} [BEq Q] [LawfulBEq Q] [BEq Γ] [LawfulBEq Γ]
       (q : Q) (q1 q2 : Q) (r w : Γ) (m : Int),
       ValidFrag (idFrag (Γ := Γ) q) ∧
       ValidFrag (stepFrag q1 q2 r w m) ∧
       (∀ (base : Int) (q0 : Q) (tape : Int → Γ),
         (FragMatches (stepFrag q1 q2 r w m) q0 tape base ↔ q0 = q1 ∧ tape base = r) ∧
         (execFrag base (stepFrag q1 q2 r w m) q0 tape =
           some (q2, (fun y => if y == base then w else tape y), m) ↔
           q0 = q1 ∧ tape base = r))) ∧
    (∀ {Q Γ : Type} [BEq Q] [LawfulBEq Q] [BEq Γ] [LawfulBEq Γ]
       (f g : Fragment Q Γ) (q : Q) (tape : Int → Γ) (hpos : Int),
       ValidFrag f → ValidFrag g →
       (∀ fg, fragComp f g = some fg →
         (FragMatches fg q tape hpos ↔
           FragMatches f q tape hpos ∧
           FragMatches g f.qEnd (applyFragTape f tape hpos) (hpos + f.disp)) ∧
         applyFragTape fg tape hpos =
           applyFragTape g (applyFragTape f tape hpos) (hpos + f.disp) ∧
         hpos + fg.disp = (hpos + f.disp) + g.disp ∧
         (execFrag hpos fg q tape = some (fg.qEnd, applyFragTape fg tape hpos, fg.disp) ↔
           FragMatches fg q tape hpos)) ∧
       (f.qEnd = g.qStart →
        FragMatches f q tape hpos →
        FragMatches g f.qEnd (applyFragTape f tape hpos) (hpos + f.disp) →
        (fragComp f g).isSome = true ∧
        ∃ fg, fragComp f g = some fg ∧ FragMatches fg q tape hpos ∧
          execFrag hpos fg q tape = some (fg.qEnd, applyFragTape fg tape hpos, fg.disp))) ∧
    (∀ (r1 r2 : Nat) (w1 w2 : List Int),
       (r1 ≤ r2 → freeReturn1 r2 w1 ≤ freeReturn1 r1 w1) ∧
       (walkSpan w1 < r1 → freeReturn1 r1 w1 = 0) ∧
       freeReturn1 r1 w1 + freeReturn1 r1 w2 ≤ freeReturn1 r1 (w1 ++ w2) ∧
       freeReturn1 r1 (w1 ++ w2) ≤
         freeReturn1 r1 w1 + freeReturn1 r1 w2 +
         2 * ((dedupInt w1).filter fun c => w2.contains c).length ∧
       lambdaCost w1 ≤ walkSpan w1 + 1 ∧
       lambdaCost w1 ≤ lambdaCost (w1 ++ w2) ∧
       lambdaCost w2 ≤ lambdaCost (w1 ++ w2) ∧
       ((∀ c, c ∈ w1 → c ∉ w2) → lambdaCost (w1 ++ w2) ≤ 2 * (lambdaCost w1 + lambdaCost w2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q Γ _ _ _ _ f g h hf hg hh
    refine ⟨fragComp_id_left f, fragComp_id_right f, fragComp_assoc hf hg hh, ?_⟩
    intro fg hfg
    have hb : fragCompatBool f g = true := by
      unfold fragComp at hfg
      cases hc : fragCompatBool f g with
      | false => rw [hc] at hfg; simp at hfg
      | true => rfl
    have heq : fg = fragMerge f g := by
      unfold fragComp at hfg; rw [hb] at hfg; exact (Option.some.inj hfg).symm
    subst heq
    refine ⟨fragMerge_valid hf hg ((fragCompatBool_iff hf).mp hb), rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro r
      rw [fragWalk_merge, ← freeReturn1_shift r (fragWalk g) f.disp]
      exact (freeReturn1_append_bounds r (fragWalk f) ((fragWalk g).map (· + f.disp))).1
    · rw [fragWalk_merge]
      exact (lambdaCost_mono_append (fragWalk f) ((fragWalk g).map (· + f.disp))).1
    · rw [fragWalk_merge, ← lambdaCost_shift (fragWalk g) f.disp]
      exact (lambdaCost_mono_append (fragWalk f) ((fragWalk g).map (· + f.disp))).2
    · intro hdisj
      rw [fragWalk_merge, ← lambdaCost_shift (fragWalk g) f.disp]
      exact lambdaCost_subadd_disjoint (fragWalk f) ((fragWalk g).map (· + f.disp)) hdisj
  · intro Q Γ _ _ _ _ q q1 q2 r w m
    exact ⟨idFrag_valid q, stepFrag_valid q1 q2 r w m,
           fun base q0 tape => stepFrag_operational q1 q2 r w m base q0 tape⟩
  · intro Q Γ _ _ _ _ f g q tape hpos hf hg
    exact ⟨fun fg hfg => fragComp_operational_iff hf hg hfg q tape hpos,
           fun hq hmf hmg => fragComp_realizable hf hg hq hmf hmg⟩
  · intro r1 r2 w1 w2
    exact ⟨fun h => freeReturn1_antitone h w1,
           fun h => freeReturn1_eq_zero_of_gt_span h,
           (freeReturn1_append_bounds r1 w1 w2).1,
           (freeReturn1_append_bounds r1 w1 w2).2,
           lambdaCost_le_span_succ w1,
           (lambdaCost_mono_append w1 w2).1,
           (lambdaCost_mono_append w1 w2).2,
           fun hd => lambdaCost_subadd_disjoint w1 w2 hd⟩

/-! ==========================================================================
    SECTION 4: EXACT ZERO-FLOAT RATIONALS `RatQ`, BAYESIAN CYLINDER
    CONCENTRATION, LAW OF TOTAL VARIANCE, BRANCH COVARIANCE, AND WATANABE TC
    ========================================================================== -/

structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace RatQ

def ofInt (z : Int) : RatQ := ⟨z, 1, Nat.zero_lt_one⟩
def zero : RatQ := ofInt 0
def one : RatQ := ofInt 1

def eq (a b : RatQ) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def le (a b : RatQ) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : RatQ) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

def add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : RatQ) : RatQ := ⟨-a.num, a.den, a.den_pos⟩
def sub (a b : RatQ) : RatQ := add a (neg b)

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sq (a : RatQ) : RatQ := mul a a
def absQ (a : RatQ) : RatQ := ⟨Int.ofNat a.num.natAbs, a.den, a.den_pos⟩

theorem den_int_pos (a : RatQ) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

theorem num_pos_of_lt_zero {a : RatQ} (h : lt zero a) : (0 : Int) < a.num := by
  simp only [lt, zero, ofInt] at h
  omega

theorem num_nonneg_of_le_zero {a : RatQ} (h : le zero a) : (0 : Int) ≤ a.num := by
  simp only [le, zero, ofInt] at h
  omega

def divPos (a b : RatQ) (hb : lt zero b) : RatQ :=
  ⟨a.num * (b.den : Int), a.den * b.num.toNat,
   Nat.mul_pos a.den_pos (by
     have hpos := num_pos_of_lt_zero hb
     omega)⟩

def sum : List RatQ → RatQ
  | [] => zero
  | x :: xs => add x (sum xs)

def prod : List RatQ → RatQ
  | [] => one
  | x :: xs => mul x (prod xs)

theorem eq_refl (a : RatQ) : eq a a := rfl
theorem eq_symm {a b : RatQ} (h : eq a b) : eq b a := h.symm

theorem eq_trans {a b c : RatQ} (h1 : eq a b) (h2 : eq b c) : eq a c := by
  unfold eq at *
  have hb : (0 : Int) < (b.den : Int) := den_int_pos b
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hb) hmul

theorem le_refl (a : RatQ) : le a a := Int.le_refl _

theorem le_of_eq {a b : RatQ} (h : eq a b) : le a b := Int.le_of_eq h

theorem le_trans {a b c : RatQ} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  have ha : (0 : Int) ≤ (a.den : Int) := Int.le_of_lt (den_int_pos a)
  have hb : (0 : Int) < (b.den : Int) := den_int_pos b
  have hc : (0 : Int) ≤ (c.den : Int) := Int.le_of_lt (den_int_pos c)
  have m1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 hc
  have m2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 ha
  have hcomb : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
    have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
    have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
    rw [e1]; rw [e2] at m1; rw [e3] at m2
    exact Int.le_trans m1 m2
  exact Int.le_of_mul_le_mul_right hcomb hb

theorem add_comm (a b : RatQ) : eq (add a b) (add b a) := by
  unfold eq add
  simp only [Int.natCast_mul]
  rw [Int.add_comm (a.num * (b.den : Int)) (b.num * (a.den : Int)), Int.mul_comm (a.den : Int) (b.den : Int)]

theorem add_assoc (a b c : RatQ) : eq (add (add a b) c) (add a (add b c)) := by
  unfold eq add
  simp only [Int.natCast_mul, Int.add_mul]
  have e1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  have e3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  rw [e1, e2, e3, Int.add_assoc]

theorem add_zero (a : RatQ) : eq (add a zero) a := by
  unfold eq add zero ofInt; simp

theorem zero_add (a : RatQ) : eq (add zero a) a := by
  unfold eq add zero ofInt; simp

theorem mul_comm (a b : RatQ) : eq (mul a b) (mul b a) := by
  unfold eq mul; simp only [Int.natCast_mul]; ac_rfl

theorem mul_assoc (a b c : RatQ) : eq (mul (mul a b) c) (mul a (mul b c)) := by
  unfold eq mul; simp only [Int.natCast_mul]; ac_rfl

theorem mul_one (a : RatQ) : eq (mul a one) a := by
  unfold eq mul one ofInt; simp

theorem one_mul (a : RatQ) : eq (mul one a) a := by
  unfold eq mul one ofInt; simp

theorem mul_zero (a : RatQ) : eq (mul a zero) zero := by
  unfold eq mul zero ofInt; simp

theorem add_eq_congr {a b c d : RatQ} (h1 : eq a c) (h2 : eq b d) : eq (add a b) (add c d) := by
  unfold eq add at *
  simp only [Int.natCast_mul, Int.add_mul]
  have e1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) =
            (a.num * (c.den : Int)) * ((b.den : Int) * (d.den : Int)) := by ac_rfl
  have e2 : b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) =
            (b.num * (d.den : Int)) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  have e3 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) =
            (c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) := by ac_rfl
  have e4 : d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) =
            (d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  rw [e1, e2, e3, e4, h1, h2]

theorem mul_eq_congr {a b c d : RatQ} (h1 : eq a c) (h2 : eq b d) : eq (mul a b) (mul c d) := by
  unfold eq mul at *
  simp only [Int.natCast_mul]
  calc
    a.num * b.num * ((c.den : Int) * (d.den : Int))
        = (a.num * (c.den : Int)) * (b.num * (d.den : Int)) := by ac_rfl
    _ = (c.num * (a.den : Int)) * (d.num * (b.den : Int)) := by rw [h1, h2]
    _ = c.num * d.num * ((a.den : Int) * (b.den : Int)) := by ac_rfl

theorem sub_eq_congr {a b c d : RatQ} (h1 : eq a c) (h2 : eq b d) : eq (sub a b) (sub c d) := by
  apply add_eq_congr h1
  unfold eq neg at *
  rw [Int.neg_mul, Int.neg_mul, h2]

theorem mul_add (a b c : RatQ) : eq (mul a (add b c)) (add (mul a b) (mul a c)) := by
  unfold eq mul add
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  have e1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
  have e2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
  rw [e1, e2]

theorem add_mul (a b c : RatQ) : eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
  eq_trans (mul_comm (add a b) c)
    (eq_trans (mul_add c a b) (add_eq_congr (mul_comm c a) (mul_comm c b)))

theorem sub_self (a : RatQ) : eq (sub a a) zero := by
  unfold eq sub add neg zero ofInt
  simp only [Int.natCast_mul]
  have : a.num * (a.den : Int) + -a.num * (a.den : Int) = 0 := by
    rw [Int.neg_mul]; omega
  rw [this]; simp

theorem add_sub_cancel (a b : RatQ) : eq (add (sub a b) b) a := by
  unfold eq sub add neg
  simp only [Int.natCast_mul, Int.add_mul, Int.neg_mul]
  have hc : -(b.num * (a.den : Int) * (b.den : Int) * (a.den : Int)) +
            b.num * ((a.den : Int) * (b.den : Int)) * (a.den : Int) = 0 := by
    have heq : b.num * (a.den : Int) * (b.den : Int) * (a.den : Int) =
               b.num * ((a.den : Int) * (b.den : Int)) * (a.den : Int) := by ac_rfl
    rw [heq]; omega
  rw [Int.add_assoc, hc, Int.add_zero]
  ac_rfl

theorem add_le_add {a b c d : RatQ} (h1 : le a c) (h2 : le b d) : le (add a b) (add c d) := by
  unfold le add at *
  simp only [Int.natCast_mul, Int.add_mul]
  have hb : (0 : Int) ≤ (b.den : Int) := Int.le_of_lt (den_int_pos b)
  have hd : (0 : Int) ≤ (d.den : Int) := Int.le_of_lt (den_int_pos d)
  have ha : (0 : Int) ≤ (a.den : Int) := Int.le_of_lt (den_int_pos a)
  have hc : (0 : Int) ≤ (c.den : Int) := Int.le_of_lt (den_int_pos c)
  have m1 : (a.num * (c.den : Int)) * ((b.den : Int) * (d.den : Int)) ≤
            (c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg hb hd)
  have m2 : (b.num * (d.den : Int)) * ((a.den : Int) * (c.den : Int)) ≤
            (d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg ha hc)
  have e1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) =
            (a.num * (c.den : Int)) * ((b.den : Int) * (d.den : Int)) := by ac_rfl
  have e2 : b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) =
            (b.num * (d.den : Int)) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  have e3 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) =
            (c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) := by ac_rfl
  have e4 : d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) =
            (d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  rw [e1, e2, e3, e4]
  exact Int.add_le_add m1 m2

theorem mul_nonneg {a b : RatQ} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := by
  have h1 := num_nonneg_of_le_zero ha
  have h2 := num_nonneg_of_le_zero hb
  unfold le mul zero ofInt
  simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one]
  exact Int.mul_nonneg h1 h2

theorem int_mul_self_nonneg (z : Int) : (0 : Int) ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -z := by omega
    have := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul_neg] at this

theorem sq_nonneg (a : RatQ) : le zero (sq a) := by
  unfold le sq mul zero ofInt
  simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one]
  exact int_mul_self_nonneg a.num

theorem mul_le_mul_of_nonneg_left {a b c : RatQ} (ha : le zero a) (hbc : le b c) :
    le (mul a b) (mul a c) := by
  have h1 := num_nonneg_of_le_zero ha
  unfold le mul at *
  simp only [Int.natCast_mul]
  have e1 : a.num * b.num * ((a.den : Int) * (c.den : Int)) =
            (b.num * (c.den : Int)) * (a.num * (a.den : Int)) := by ac_rfl
  have e2 : a.num * c.num * ((a.den : Int) * (b.den : Int)) =
            (c.num * (b.den : Int)) * (a.num * (a.den : Int)) := by ac_rfl
  rw [e1, e2]
  exact Int.mul_le_mul_of_nonneg_right hbc (Int.mul_nonneg h1 (Int.le_of_lt (den_int_pos a)))

theorem divPos_mul_cancel (a b : RatQ) (hb : lt zero b) : eq (mul (divPos a b hb) b) a := by
  unfold eq mul divPos
  have hpos := num_pos_of_lt_zero hb
  have htoNat : (b.num.toNat : Int) = b.num := by omega
  simp only [Int.natCast_mul, htoNat]
  ac_rfl

theorem le_divPos_iff {a b c : RatQ} (hc : lt zero c) :
    le a (divPos b c hc) ↔ le (mul a c) b := by
  unfold le divPos mul
  have hpos := num_pos_of_lt_zero hc
  have htoNat : (c.num.toNat : Int) = c.num := by omega
  simp only [Int.natCast_mul, htoNat]
  have e1 : a.num * ((b.den : Int) * c.num) = a.num * c.num * (b.den : Int) := by ac_rfl
  have e2 : b.num * (c.den : Int) * (a.den : Int) = b.num * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  rw [e1, e2]

theorem divPos_le_iff {a b c : RatQ} (hb : lt zero b) :
    le (divPos a b hb) c ↔ le a (mul c b) := by
  unfold le divPos mul
  have hpos := num_pos_of_lt_zero hb
  have htoNat : (b.num.toNat : Int) = b.num := by omega
  simp only [Int.natCast_mul, htoNat]
  have e1 : a.num * (b.den : Int) * (c.den : Int) = a.num * ((c.den : Int) * (b.den : Int)) := by ac_rfl
  have e2 : c.num * ((a.den : Int) * b.num) = c.num * b.num * (a.den : Int) := by ac_rfl
  rw [e1, e2]

theorem sum_append (xs ys : List RatQ) : eq (sum (xs ++ ys)) (add (sum xs) (sum ys)) := by
  induction xs with
  | nil => exact eq_symm (zero_add _)
  | cons x xs ih =>
    simp only [List.cons_append, sum]
    exact eq_trans (add_eq_congr (eq_refl x) ih) (eq_symm (add_assoc x (sum xs) (sum ys)))

theorem sum_map_add {α : Type} (xs : List α) (f g : α → RatQ) :
    eq (sum (xs.map fun a => add (f a) (g a))) (add (sum (xs.map f)) (sum (xs.map g))) := by
  induction xs with
  | nil => exact eq_symm (add_zero zero)
  | cons a xs ih =>
    simp only [List.map, sum]
    have h1 := add_eq_congr (eq_refl (add (f a) (g a))) ih
    have h2 : eq (add (add (f a) (g a)) (add (sum (xs.map f)) (sum (xs.map g))))
                 (add (add (f a) (sum (xs.map f))) (add (g a) (sum (xs.map g)))) := by
      have p1 := add_assoc (f a) (g a) (add (sum (xs.map f)) (sum (xs.map g)))
      have p2 := add_eq_congr (eq_refl (f a)) (eq_symm (add_assoc (g a) (sum (xs.map f)) (sum (xs.map g))))
      have p3 := add_eq_congr (eq_refl (f a))
        (add_eq_congr (add_comm (g a) (sum (xs.map f))) (eq_refl (sum (xs.map g))))
      have p4 := add_eq_congr (eq_refl (f a)) (add_assoc (sum (xs.map f)) (g a) (sum (xs.map g)))
      have p5 := eq_symm (add_assoc (f a) (sum (xs.map f)) (add (g a) (sum (xs.map g))))
      exact eq_trans p1 (eq_trans p2 (eq_trans p3 (eq_trans p4 p5)))
    exact eq_trans h1 h2

theorem sum_map_mul_left {α : Type} (c : RatQ) (xs : List α) (f : α → RatQ) :
    eq (sum (xs.map fun a => mul c (f a))) (mul c (sum (xs.map f))) := by
  induction xs with
  | nil => exact eq_symm (mul_zero c)
  | cons a xs ih =>
    simp only [List.map, sum]
    exact eq_trans (add_eq_congr (eq_refl _) ih) (eq_symm (mul_add c (f a) (sum (xs.map f))))

theorem sum_map_congr {α : Type} (xs : List α) (f g : α → RatQ)
    (h : ∀ a ∈ xs, eq (f a) (g a)) : eq (sum (xs.map f)) (sum (xs.map g)) := by
  induction xs with
  | nil => exact eq_refl zero
  | cons a xs ih =>
    simp only [List.map, sum]
    exact add_eq_congr (h a (by simp)) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

theorem sum_nonneg {α : Type} (xs : List α) (f : α → RatQ)
    (h : ∀ a ∈ xs, le zero (f a)) : le zero (sum (xs.map f)) := by
  induction xs with
  | nil => exact le_refl zero
  | cons a xs ih =>
    simp only [List.map, sum]
    exact le_trans (le_of_eq (eq_symm (add_zero zero)))
      (add_le_add (h a (by simp)) (ih fun b hb => h b (List.mem_cons_of_mem a hb)))

theorem sum_le_sum {α : Type} (xs : List α) (f g : α → RatQ)
    (h : ∀ a ∈ xs, le (f a) (g a)) : le (sum (xs.map f)) (sum (xs.map g)) := by
  induction xs with
  | nil => exact le_refl zero
  | cons a xs ih =>
    simp only [List.map, sum]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

theorem sum_map_const {α : Type} (xs : List α) (c : RatQ) :
    eq (sum (xs.map fun _ => c)) (mul (ofInt xs.length) c) := by
  induction xs with
  | nil => exact eq_symm (eq_trans (mul_comm (ofInt 0) c) (mul_zero c))
  | cons _ xs ih =>
    simp only [List.map, List.length_cons, sum]
    have hstep : eq (add c (mul (ofInt xs.length) c)) (mul (ofInt (xs.length + 1)) c) := by
      unfold eq add mul ofInt
      simp only [Int.natCast_mul, Int.ofNat_one, Int.one_mul]
      have hdist : (c.num * (c.den : Int) + (xs.length : Int) * c.num * (c.den : Int)) =
                   ((xs.length : Int) + 1) * c.num * (c.den : Int) := by
        rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.add_comm]
      rw [hdist]; ac_rfl
    exact eq_trans (add_eq_congr (eq_refl c) ih) hstep

theorem sum_filter_add_neg {α : Type} (xs : List α) (p : α → Bool) (f : α → RatQ) :
    eq (add (sum ((xs.filter p).map f)) (sum ((xs.filter fun a => !p a).map f)))
       (sum (xs.map f)) := by
  induction xs with
  | nil => exact add_zero zero
  | cons a xs ih =>
    cases hp : p a
    · simp only [List.filter, hp, Bool.not_false, List.map, sum]
      have h1 := add_comm (sum ((xs.filter p).map f)) (add (f a) (sum ((xs.filter fun b => !p b).map f)))
      have h2 := add_assoc (f a) (sum ((xs.filter fun b => !p b).map f)) (sum ((xs.filter p).map f))
      have h3 := add_eq_congr (eq_refl (f a))
        (eq_trans (add_comm (sum ((xs.filter fun b => !p b).map f)) (sum ((xs.filter p).map f))) ih)
      exact eq_trans h1 (eq_trans h2 h3)
    · simp only [List.filter, hp, Bool.not_true, List.map, sum]
      exact eq_trans (add_assoc (f a) _ _) (add_eq_congr (eq_refl (f a)) ih)

end RatQ

theorem RatQ.add_four_swap (a b c d : RatQ) :
    RatQ.eq (RatQ.add (RatQ.add a b) (RatQ.add c d)) (RatQ.add (RatQ.add a c) (RatQ.add b d)) := by
  have p1 := RatQ.add_assoc a b (RatQ.add c d)
  have p2 := RatQ.add_eq_congr (RatQ.eq_refl a) (RatQ.eq_symm (RatQ.add_assoc b c d))
  have p3 := RatQ.add_eq_congr (RatQ.eq_refl a) (RatQ.add_eq_congr (RatQ.add_comm b c) (RatQ.eq_refl d))
  have p4 := RatQ.add_eq_congr (RatQ.eq_refl a) (RatQ.add_assoc c b d)
  have p5 := RatQ.eq_symm (RatQ.add_assoc a c (RatQ.add b d))
  exact RatQ.eq_trans p1 (RatQ.eq_trans p2 (RatQ.eq_trans p3 (RatQ.eq_trans p4 p5)))

theorem RatQ.le_of_eq_left {a b c : RatQ} (heq : RatQ.eq a b) (hle : RatQ.le b c) : RatQ.le a c :=
  RatQ.le_trans (RatQ.le_of_eq heq) hle

theorem RatQ.le_of_eq_right {a b c : RatQ} (hle : RatQ.le a b) (heq : RatQ.eq b c) : RatQ.le a c :=
  RatQ.le_trans hle (RatQ.le_of_eq heq)

theorem int_natAbs_eq_of_nonneg (z : Int) (h : 0 ≤ z) : (z.natAbs : Int) = z := by
  cases z with
  | ofNat n => rfl
  | negSucc n => omega

theorem int_natAbs_eq_of_neg (z : Int) (h : ¬(0 ≤ z)) : (z.natAbs : Int) = -z := by
  cases z with
  | ofNat n => omega
  | negSucc n => rfl

theorem RatQ.absQ_le_iff {a b : RatQ} :
    RatQ.le (RatQ.absQ a) b ↔ RatQ.le a b ∧ RatQ.le (RatQ.neg a) b := by
  unfold RatQ.le RatQ.absQ RatQ.neg
  have hb : (0 : Int) < (b.den : Int) := RatQ.den_int_pos b
  have h1 : a.num ≤ (a.num.natAbs : Int) := by
    by_cases ha : 0 ≤ a.num
    · rw [int_natAbs_eq_of_nonneg a.num ha]; exact Int.le_refl _
    · rw [int_natAbs_eq_of_neg a.num ha]; omega
  have h2 : -a.num ≤ (a.num.natAbs : Int) := by
    by_cases ha : 0 ≤ a.num
    · rw [int_natAbs_eq_of_nonneg a.num ha]; omega
    · rw [int_natAbs_eq_of_neg a.num ha]; exact Int.le_refl _
  constructor
  · intro h
    exact ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hb)) h,
           Int.le_trans (Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hb)) h⟩
  · rintro ⟨hl1, hl2⟩
    by_cases ha : 0 ≤ a.num
    · change (a.num.natAbs : Int) * (b.den : Int) ≤ b.num * (a.den : Int)
      rw [int_natAbs_eq_of_nonneg a.num ha]; exact hl1
    · change (a.num.natAbs : Int) * (b.den : Int) ≤ b.num * (a.den : Int)
      rw [int_natAbs_eq_of_neg a.num ha]; exact hl2

theorem RatQ.sq_le_sq_of_abs_le {a b : RatQ} (hb : RatQ.le RatQ.zero b)
    (h : RatQ.le (RatQ.absQ a) b) : RatQ.le (RatQ.sq a) (RatQ.sq b) := by
  have hbnum : (0 : Int) ≤ b.num := RatQ.num_nonneg_of_le_zero hb
  have habs_nonneg : (0 : Int) ≤ (a.num.natAbs : Int) := Int.natCast_nonneg _
  have hle : (a.num.natAbs : Int) * (b.den : Int) ≤ b.num * (a.den : Int) := h
  have hmul : ((a.num.natAbs : Int) * (b.den : Int)) * ((a.num.natAbs : Int) * (b.den : Int)) ≤
      (b.num * (a.den : Int)) * (b.num * (a.den : Int)) := by
    have hnn1 : (0 : Int) ≤ (a.num.natAbs : Int) * (b.den : Int) :=
      Int.mul_nonneg habs_nonneg (Int.le_of_lt (RatQ.den_int_pos b))
    have hnn2 : (0 : Int) ≤ b.num * (a.den : Int) :=
      Int.mul_nonneg hbnum (Int.le_of_lt (RatQ.den_int_pos a))
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hle hnn1)
      (Int.mul_le_mul_of_nonneg_right hle hnn2)
  have hsq_eq : (a.num.natAbs : Int) * (a.num.natAbs : Int) = a.num * a.num := by
    by_cases ha : 0 ≤ a.num
    · rw [int_natAbs_eq_of_nonneg a.num ha]
    · rw [int_natAbs_eq_of_neg a.num ha, Int.neg_mul_neg]
  unfold RatQ.le RatQ.sq RatQ.mul
  simp only [Int.natCast_mul]
  have e1 : a.num * a.num * ((b.den : Int) * (b.den : Int)) =
            ((a.num.natAbs : Int) * (b.den : Int)) * ((a.num.natAbs : Int) * (b.den : Int)) := by
    rw [← hsq_eq]; ac_rfl
  have e2 : b.num * b.num * ((a.den : Int) * (a.den : Int)) =
            (b.num * (a.den : Int)) * (b.num * (a.den : Int)) := by ac_rfl
  rw [e1, e2]
  exact hmul

theorem RatQ.sq_sub_expand (x m1 m2 : RatQ) :
    RatQ.eq (RatQ.sq (RatQ.sub x m2))
      (RatQ.add (RatQ.add (RatQ.sq (RatQ.sub x m1))
        (RatQ.mul (RatQ.mul (RatQ.ofInt 2) (RatQ.sub m1 m2)) (RatQ.sub x m1)))
        (RatQ.sq (RatQ.sub m1 m2))) := by
  have hdecomp : RatQ.eq (RatQ.sub x m2) (RatQ.add (RatQ.sub x m1) (RatQ.sub m1 m2)) := by
    have h1 := RatQ.add_assoc (RatQ.sub x m1) m1 (RatQ.neg m2)
    have h2 := RatQ.add_eq_congr (RatQ.add_sub_cancel x m1) (RatQ.eq_refl (RatQ.neg m2))
    exact RatQ.eq_symm (RatQ.eq_trans (RatQ.eq_symm h1) h2)
  have hsq := RatQ.mul_eq_congr hdecomp hdecomp
  let a := RatQ.sub x m1
  let b := RatQ.sub m1 m2
  have hexp : RatQ.eq (RatQ.sq (RatQ.add a b))
      (RatQ.add (RatQ.add (RatQ.sq a) (RatQ.mul (RatQ.mul (RatQ.ofInt 2) b) a)) (RatQ.sq b)) := by
    have h1 := RatQ.add_mul a b (RatQ.add a b)
    have h2 := RatQ.add_eq_congr (RatQ.mul_add a a b) (RatQ.mul_add b a b)
    have hba : RatQ.eq (RatQ.add (RatQ.mul a b) (RatQ.mul b a))
        (RatQ.mul (RatQ.mul (RatQ.ofInt 2) b) a) := by
      have hcomm := RatQ.add_eq_congr (RatQ.mul_comm a b) (RatQ.eq_refl (RatQ.mul b a))
      have htwo : RatQ.eq (RatQ.add (RatQ.mul b a) (RatQ.mul b a))
          (RatQ.mul (RatQ.mul (RatQ.ofInt 2) b) a) := by
        unfold RatQ.eq RatQ.add RatQ.mul RatQ.ofInt
        simp only [Int.natCast_mul, Int.ofNat_one, Int.one_mul]
        have : b.num * a.num * ((b.den : Int) * (a.den : Int)) +
               b.num * a.num * ((b.den : Int) * (a.den : Int)) =
               2 * b.num * a.num * ((b.den : Int) * (a.den : Int)) := by
          rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul]
        rw [this]; ac_rfl
      exact RatQ.eq_trans hcomm htwo
    have hrearr : RatQ.eq (RatQ.add (RatQ.add (RatQ.sq a) (RatQ.mul a b)) (RatQ.add (RatQ.mul b a) (RatQ.sq b)))
        (RatQ.add (RatQ.add (RatQ.sq a) (RatQ.add (RatQ.mul a b) (RatQ.mul b a))) (RatQ.sq b)) := by
      have p1 := RatQ.eq_symm (RatQ.add_assoc (RatQ.add (RatQ.sq a) (RatQ.mul a b)) (RatQ.mul b a) (RatQ.sq b))
      have p2 := RatQ.add_eq_congr (RatQ.add_assoc (RatQ.sq a) (RatQ.mul a b) (RatQ.mul b a)) (RatQ.eq_refl (RatQ.sq b))
      exact RatQ.eq_trans p1 p2
    exact RatQ.eq_trans h1 (RatQ.eq_trans h2
      (RatQ.eq_trans hrearr (RatQ.add_eq_congr (RatQ.add_eq_congr (RatQ.eq_refl _) hba) (RatQ.eq_refl _))))
  exact RatQ.eq_trans hsq hexp

def ProbSpace {α : Type} (Ω : List α) (π : α → RatQ) : Prop :=
  (∀ w ∈ Ω, RatQ.le RatQ.zero (π w)) ∧ RatQ.eq (RatQ.sum (Ω.map π)) RatQ.one

def IsPartition {α : Type} (Ω : List α) (Cs : List (α → Bool)) : Prop :=
  ∀ w ∈ Ω, (Cs.filter fun C => C w).length = 1

theorem sum_partition_rat {α : Type} (Ω : List α) (Cs : List (α → Bool))
    (hpart : IsPartition Ω Cs) (g : α → RatQ) :
    RatQ.eq (RatQ.sum (Cs.map fun C => RatQ.sum ((Ω.filter C).map g))) (RatQ.sum (Ω.map g)) := by
  induction Ω with
  | nil =>
    have hz : ∀ (Ds : List (α → Bool)), RatQ.eq (RatQ.sum (Ds.map fun _ => RatQ.zero)) RatQ.zero := by
      intro Ds
      induction Ds with
      | nil => exact RatQ.eq_refl _
      | cons _ ds ih => exact RatQ.eq_trans (RatQ.add_eq_congr (RatQ.eq_refl _) ih) (RatQ.add_zero _)
    exact hz Cs
  | cons w ws ih =>
    have hw : (Cs.filter fun C => C w).length = 1 := hpart w (by simp)
    have hws : IsPartition ws Cs := fun u hu => hpart u (List.mem_cons_of_mem w hu)
    have hstep : RatQ.eq
        (RatQ.sum (Cs.map fun C => RatQ.sum (((w :: ws).filter C).map g)))
        (RatQ.sum (Cs.map fun C =>
          RatQ.add (if C w then g w else RatQ.zero) (RatQ.sum ((ws.filter C).map g)))) := by
      apply RatQ.sum_map_congr
      intro C _
      cases hCw : C w
      · simp only [List.filter, hCw, Bool.false_eq_true, ite_false]
        exact RatQ.eq_symm (RatQ.zero_add _)
      · simp only [List.filter, hCw, ite_true, List.map, RatQ.sum]
        exact RatQ.eq_refl _
    have h1 : ∀ (Ds : List (α → Bool)), (Ds.filter fun C => C w).length = 1 →
        RatQ.eq (RatQ.sum (Ds.map fun C => if C w then g w else RatQ.zero)) (g w) := by
      intro Ds
      induction Ds with
      | nil => intro h; simp at h
      | cons D ds ihd =>
        intro hlen
        cases hDw : D w
        · simp only [List.filter, hDw] at hlen
          simp only [List.map, RatQ.sum, hDw, Bool.false_eq_true, ite_false]
          exact RatQ.eq_trans (RatQ.zero_add _) (ihd hlen)
        · simp only [List.filter, hDw, List.length_cons] at hlen
          have h0 : (ds.filter fun C => C w).length = 0 := by omega
          have hnil : ds.filter (fun C => C w) = [] := List.eq_nil_of_length_eq_zero h0
          have hall : ∀ C ∈ ds, C w = false := by
            intro C hC
            cases hC' : C w
            · rfl
            · exfalso
              have hmem : C ∈ ds.filter (fun C => C w) := List.mem_filter.mpr ⟨hC, hC'⟩
              rw [hnil] at hmem; simp at hmem
          have hds0 : RatQ.eq (RatQ.sum (ds.map fun C => if C w then g w else RatQ.zero)) RatQ.zero := by
            clear hlen h0 hnil ihd
            induction ds with
            | nil => exact RatQ.eq_refl _
            | cons E es ihe =>
              have hEw := hall E (by simp)
              simp only [List.map, RatQ.sum, hEw, Bool.false_eq_true, ite_false]
              exact RatQ.eq_trans (RatQ.zero_add _) (ihe fun C hC => hall C (List.mem_cons_of_mem E hC))
          simp only [List.map, RatQ.sum, hDw, ite_true]
          exact RatQ.eq_trans (RatQ.add_eq_congr (RatQ.eq_refl _) hds0) (RatQ.add_zero _)
    exact RatQ.eq_trans hstep
      (RatQ.eq_trans (RatQ.sum_map_add Cs _ _) (RatQ.add_eq_congr (h1 Cs hw) (ih hws)))

def cylMass {α : Type} (Ω : List α) (π : α → RatQ) (C : α → Bool) : RatQ :=
  RatQ.sum ((Ω.filter C).map π)

def cylSigned {α : Type} (Ω : List α) (π : α → RatQ) (Y : α → Int) (C : α → Bool) : RatQ :=
  RatQ.sum ((Ω.filter C).map fun w => RatQ.mul (π w) (RatQ.ofInt (Y w)))

def cylErrMass {α : Type} (Ω : List α) (π : α → RatQ) (Y : α → Int) (pred : Int) (C : α → Bool) : RatQ :=
  RatQ.sum ((Ω.filter fun w => C w && decide (Y w ≠ pred)).map π)

theorem cyl_error_bias_identity {α : Type} (Ω : List α) (π : α → RatQ) (Y : α → Int)
    (hSign : ∀ w ∈ Ω, Y w = 1 ∨ Y w = -1)
    (pred : Int) (hPred : pred = 1 ∨ pred = -1) (C : α → Bool) :
    RatQ.eq (RatQ.mul (RatQ.ofInt pred) (cylSigned Ω π Y C))
      (RatQ.sub (cylMass Ω π C) (RatQ.mul (RatQ.ofInt 2) (cylErrMass Ω π Y pred C))) := by
  have hL := RatQ.eq_symm (RatQ.sum_map_mul_left (RatQ.ofInt pred) (Ω.filter C)
    (fun w => RatQ.mul (π w) (RatQ.ofInt (Y w))))
  have herr_eq : (Ω.filter fun w => C w && decide (Y w ≠ pred)) =
      (Ω.filter C).filter (fun w => decide (Y w ≠ pred)) := by
    rw [List.filter_filter]
    apply List.filter_congr; intro w _; rw [Bool.and_comm]
  have hsplit := RatQ.sum_filter_add_neg (Ω.filter C) (fun w => decide (Y w ≠ pred)) π
  have hterm : RatQ.eq
      (RatQ.sum ((Ω.filter C).map fun w => RatQ.mul (RatQ.ofInt pred) (RatQ.mul (π w) (RatQ.ofInt (Y w)))))
      (RatQ.sum ((Ω.filter C).map fun w =>
        RatQ.sub (π w) (if decide (Y w ≠ pred) then RatQ.mul (RatQ.ofInt 2) (π w) else RatQ.zero))) := by
    apply RatQ.sum_map_congr
    intro w hw
    have hwΩ : w ∈ Ω := (List.mem_filter.mp hw).1
    rcases hSign w hwΩ with hY | hY <;> rcases hPred with hP | hP <;>
      rw [hY, hP]
    · unfold RatQ.eq RatQ.mul RatQ.sub RatQ.add RatQ.neg RatQ.zero RatQ.ofInt
      simp
    · have hne : decide ((1 : Int) ≠ -1) = true := rfl
      rw [hne]
      simp only [ite_true]
      unfold RatQ.eq RatQ.mul RatQ.sub RatQ.add RatQ.neg RatQ.ofInt
      simp only [Int.natCast_mul, Int.ofNat_one, Int.mul_one, Int.one_mul]
      have h1 : (π w).num * ((π w).den : Int) + -(2 * (π w).num) * ((π w).den : Int) =
                -1 * (π w).num * ((π w).den : Int) := by
        rw [← Int.add_mul]
        have : (π w).num + -(2 * (π w).num) = -1 * (π w).num := by omega
        rw [this]
      calc
        -1 * (π w).num * (((π w).den : Int) * ((π w).den : Int))
            = (-1 * (π w).num * ((π w).den : Int)) * ((π w).den : Int) := by ac_rfl
        _ = ((π w).num * ((π w).den : Int) + -(2 * (π w).num) * ((π w).den : Int)) * ((π w).den : Int) := by rw [← h1]
    · have hne : decide ((-1 : Int) ≠ 1) = true := rfl
      rw [hne]
      simp only [ite_true]
      unfold RatQ.eq RatQ.mul RatQ.sub RatQ.add RatQ.neg RatQ.ofInt
      simp only [Int.natCast_mul, Int.ofNat_one, Int.mul_one, Int.one_mul]
      have h1 : (π w).num * ((π w).den : Int) + -(2 * (π w).num) * ((π w).den : Int) =
                -(π w).num * ((π w).den : Int) := by
        rw [← Int.add_mul]
        have : (π w).num + -(2 * (π w).num) = -(π w).num := by omega
        rw [this]
      calc
        (π w).num * -1 * (((π w).den : Int) * ((π w).den : Int))
            = (-(π w).num * ((π w).den : Int)) * ((π w).den : Int) := by
              rw [Int.mul_neg, Int.mul_one]; ac_rfl
        _ = ((π w).num * ((π w).den : Int) + -(2 * (π w).num) * ((π w).den : Int)) * ((π w).den : Int) := by rw [← h1]
    · have heq : decide ((-1 : Int) ≠ -1) = false := rfl
      rw [heq]
      simp only [Bool.false_eq_true, ite_false]
      unfold RatQ.eq RatQ.mul RatQ.sub RatQ.add RatQ.neg RatQ.zero RatQ.ofInt
      simp only [Int.natCast_mul, Int.ofNat_one, Int.mul_one, Int.one_mul, Int.neg_zero, Int.zero_mul, Int.add_zero]
      have : -1 * ((π w).num * -1) = (π w).num := by omega
      rw [this]
  have herr_sum : RatQ.eq
      (RatQ.sum ((Ω.filter C).map fun w =>
        if decide (Y w ≠ pred) then RatQ.mul (RatQ.ofInt 2) (π w) else RatQ.zero))
      (RatQ.mul (RatQ.ofInt 2) (cylErrMass Ω π Y pred C)) := by
    unfold cylErrMass
    rw [herr_eq]
    have hgen : ∀ (xs : List α),
        RatQ.eq (RatQ.sum (xs.map fun w =>
          if decide (Y w ≠ pred) then RatQ.mul (RatQ.ofInt 2) (π w) else RatQ.zero))
        (RatQ.mul (RatQ.ofInt 2) (RatQ.sum ((xs.filter fun w => decide (Y w ≠ pred)).map π))) := by
      intro xs
      induction xs with
      | nil => exact RatQ.eq_symm (RatQ.mul_zero _)
      | cons x xs ih =>
        cases hd : decide (Y x ≠ pred)
        · simp only [List.map, RatQ.sum, List.filter, hd, Bool.false_eq_true, ite_false]
          exact RatQ.eq_trans (RatQ.zero_add _) ih
        · simp only [List.map, RatQ.sum, List.filter, hd, ite_true]
          exact RatQ.eq_trans (RatQ.add_eq_congr (RatQ.eq_refl _) ih) (RatQ.eq_symm (RatQ.mul_add _ _ _))
    exact hgen (Ω.filter C)
  have hsub_sum : ∀ (xs : List α) (f g : α → RatQ),
      RatQ.eq (RatQ.sum (xs.map fun w => RatQ.sub (f w) (g w)))
              (RatQ.sub (RatQ.sum (xs.map f)) (RatQ.sum (xs.map g))) := by
    intro xs f g
    induction xs with
    | nil => exact RatQ.eq_symm (RatQ.sub_self RatQ.zero)
    | cons x xs ih =>
      simp only [List.map, RatQ.sum]
      have hneg : ∀ a b, RatQ.eq (RatQ.neg (RatQ.add a b)) (RatQ.add (RatQ.neg a) (RatQ.neg b)) := by
        intro a b; unfold RatQ.eq RatQ.neg RatQ.add; simp only [Int.natCast_mul]
        have : -(a.num * (b.den : Int) + b.num * (a.den : Int)) =
               -a.num * (b.den : Int) + -b.num * (a.den : Int) := by
          rw [Int.neg_mul, Int.neg_mul]; omega
        rw [this]
      have h1 := RatQ.add_eq_congr (RatQ.eq_refl (RatQ.sub (f x) (g x))) ih
      have hre := RatQ.add_four_swap (f x) (RatQ.neg (g x))
        (RatQ.sum (xs.map f)) (RatQ.neg (RatQ.sum (xs.map g)))
      exact RatQ.eq_trans h1 (RatQ.eq_trans hre
        (RatQ.add_eq_congr (RatQ.eq_refl _) (RatQ.eq_symm (hneg _ _))))
  exact RatQ.eq_trans hL
    (RatQ.eq_trans hterm
      (RatQ.eq_trans (hsub_sum _ _ _) (RatQ.sub_eq_congr (RatQ.eq_refl _) herr_sum)))

theorem cylSigned_abs_le_mass {α : Type} (Ω : List α) (π : α → RatQ) (Y : α → Int)
    (hNonneg : ∀ w ∈ Ω, RatQ.le RatQ.zero (π w))
    (hSign : ∀ w ∈ Ω, Y w = 1 ∨ Y w = -1) (C : α → Bool) :
    RatQ.le (RatQ.absQ (cylSigned Ω π Y C)) (cylMass Ω π C) := by
  rw [RatQ.absQ_le_iff]
  constructor
  · apply RatQ.sum_le_sum
    intro w hw
    have hwΩ := (List.mem_filter.mp hw).1
    have hnn := RatQ.num_nonneg_of_le_zero (hNonneg w hwΩ)
    rcases hSign w hwΩ with hY | hY <;> rw [hY]
    · unfold RatQ.le RatQ.mul RatQ.ofInt
      simp only [Int.natCast_mul, Int.ofNat_one, Int.mul_one]
      exact Int.le_refl _
    · unfold RatQ.le RatQ.mul RatQ.ofInt
      simp only [Int.natCast_mul, Int.ofNat_one, Int.mul_one]
      have hpd : (0 : Int) ≤ (π w).num * ((π w).den : Int) :=
        Int.mul_nonneg hnn (Int.le_of_lt (RatQ.den_int_pos (π w)))
      rw [Int.mul_neg, Int.mul_one, Int.neg_mul]; omega
  · have hneg : RatQ.eq (RatQ.neg (cylSigned Ω π Y C))
        (RatQ.mul (RatQ.ofInt (-1)) (cylSigned Ω π Y C)) := by
      unfold RatQ.eq RatQ.neg RatQ.mul RatQ.ofInt
      simp only [Int.natCast_mul, Int.ofNat_one, Int.one_mul, Int.neg_mul]
    have hid := cyl_error_bias_identity Ω π Y hSign (-1) (Or.inr rfl) C
    have herr_nn : RatQ.le RatQ.zero (RatQ.mul (RatQ.ofInt 2) (cylErrMass Ω π Y (-1) C)) := by
      apply RatQ.mul_nonneg (by unfold RatQ.le RatQ.zero RatQ.ofInt; decide)
      apply RatQ.sum_nonneg
      intro w hw; exact hNonneg w (List.mem_filter.mp hw).1
    have hsub_le : RatQ.le (RatQ.sub (cylMass Ω π C) (RatQ.mul (RatQ.ofInt 2) (cylErrMass Ω π Y (-1) C)))
        (cylMass Ω π C) := by
      have h0 : RatQ.le (RatQ.neg (RatQ.mul (RatQ.ofInt 2) (cylErrMass Ω π Y (-1) C))) RatQ.zero := by
        have hnn := RatQ.num_nonneg_of_le_zero herr_nn
        unfold RatQ.le RatQ.neg RatQ.zero RatQ.ofInt
        unfold RatQ.ofInt at hnn
        simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one]
        omega
      exact RatQ.le_of_eq_right (RatQ.add_le_add (RatQ.le_refl _) h0) (RatQ.add_zero _)
    exact RatQ.le_of_eq_left (RatQ.eq_trans hneg hid) hsub_le

def condBiasSq {α : Type} (Ω : List α) (π : α → RatQ) (Y : α → Int) (C : α → Bool) : RatQ :=
  let p := cylMass Ω π C
  if h : decide (0 < p.num) = true then
    RatQ.divPos (RatQ.sq (cylSigned Ω π Y C)) p (by
      have hp : 0 < p.num := of_decide_eq_true h
      unfold RatQ.lt RatQ.zero RatQ.ofInt; simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one]; exact hp)
  else RatQ.zero

theorem condBiasSq_le_mass_and_eta {α : Type} (Ω : List α) (π : α → RatQ) (Y : α → Int)
    (hNonneg : ∀ w ∈ Ω, RatQ.le RatQ.zero (π w))
    (hSign : ∀ w ∈ Ω, Y w = 1 ∨ Y w = -1)
    (C : α → Bool) (η : RatQ) (hη : RatQ.le RatQ.zero η)
    (hdisc : RatQ.le (RatQ.absQ (cylSigned Ω π Y C)) η) :
    RatQ.le RatQ.zero (condBiasSq Ω π Y C) ∧
    RatQ.le (condBiasSq Ω π Y C) (cylMass Ω π C) ∧
    RatQ.le (condBiasSq Ω π Y C) η := by
  unfold condBiasSq
  dsimp only
  by_cases hpos : decide (0 < (cylMass Ω π C).num) = true
  · simp only [hpos, dite_true]
    have hp_lt : RatQ.lt RatQ.zero (cylMass Ω π C) := by
      have hp : 0 < (cylMass Ω π C).num := of_decide_eq_true hpos
      unfold RatQ.lt RatQ.zero RatQ.ofInt; simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one]; exact hp
    have hp_nn : RatQ.le RatQ.zero (cylMass Ω π C) :=
      RatQ.sum_nonneg (Ω.filter C) π (fun w hw => hNonneg w (List.mem_filter.mp hw).1)
    have habs_p := cylSigned_abs_le_mass Ω π Y hNonneg hSign C
    refine ⟨?_, ?_, ?_⟩
    · rw [RatQ.le_divPos_iff hp_lt]
      exact RatQ.le_of_eq_left (RatQ.eq_trans (RatQ.mul_comm RatQ.zero _) (RatQ.mul_zero _)) (RatQ.sq_nonneg _)
    · rw [RatQ.divPos_le_iff hp_lt]
      exact RatQ.sq_le_sq_of_abs_le hp_nn habs_p
    · by_cases hcmp : RatQ.le (cylMass Ω π C) η
      · exact RatQ.le_trans ((RatQ.divPos_le_iff hp_lt).mpr (RatQ.sq_le_sq_of_abs_le hp_nn habs_p)) hcmp
      · have hη_le_p : RatQ.le η (cylMass Ω π C) := by
          unfold RatQ.le at hcmp ⊢; omega
        rw [RatQ.divPos_le_iff hp_lt]
        exact RatQ.le_trans (RatQ.sq_le_sq_of_abs_le hη hdisc)
          (RatQ.mul_le_mul_of_nonneg_left hη hη_le_p)
  · simp only [hpos]
    exact ⟨RatQ.le_refl _, RatQ.sum_nonneg (Ω.filter C) π (fun w hw => hNonneg w (List.mem_filter.mp hw).1), hη⟩

def meanQ {α : Type} (Ω : List α) (π : α → RatQ) (f : α → RatQ) : RatQ :=
  RatQ.sum (Ω.map fun w => RatQ.mul (π w) (f w))

def varQ {α : Type} (Ω : List α) (π : α → RatQ) (f : α → RatQ) : RatQ :=
  let μ := meanQ Ω π f
  RatQ.sum (Ω.map fun w => RatQ.mul (π w) (RatQ.sq (RatQ.sub (f w) μ)))

def condMeanQ {α : Type} (Ω : List α) (π : α → RatQ) (f : α → RatQ) (C : α → Bool) : RatQ :=
  let p := cylMass Ω π C
  if h : decide (0 < p.num) = true then
    RatQ.divPos (RatQ.sum ((Ω.filter C).map fun w => RatQ.mul (π w) (f w))) p (by
      have hp : 0 < p.num := of_decide_eq_true h
      unfold RatQ.lt RatQ.zero RatQ.ofInt; simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one]; exact hp)
  else RatQ.zero

def withinVarQ {α : Type} (Ω : List α) (π : α → RatQ) (f : α → RatQ) (Cs : List (α → Bool)) : RatQ :=
  RatQ.sum (Cs.map fun C =>
    let μC := condMeanQ Ω π f C
    RatQ.sum ((Ω.filter C).map fun w => RatQ.mul (π w) (RatQ.sq (RatQ.sub (f w) μC))))

def betweenVarQ {α : Type} (Ω : List α) (π : α → RatQ) (f : α → RatQ) (Cs : List (α → Bool)) : RatQ :=
  let μ := meanQ Ω π f
  RatQ.sum (Cs.map fun C =>
    RatQ.mul (cylMass Ω π C) (RatQ.sq (RatQ.sub (condMeanQ Ω π f C) μ)))

theorem sum_nonneg_eq_zero_forall {α : Type} (xs : List α) (f : α → RatQ)
    (hnn : ∀ x ∈ xs, RatQ.le RatQ.zero (f x))
    (hzero : RatQ.eq (RatQ.sum (xs.map f)) RatQ.zero) :
    ∀ x ∈ xs, RatQ.eq (f x) RatQ.zero := by
  induction xs with
  | nil => intro _ h; simp at h
  | cons x xs ih =>
    simp only [List.map, RatQ.sum] at hzero
    have hx_nn : RatQ.le RatQ.zero (f x) := hnn x (by simp)
    have hxs_nn : RatQ.le RatQ.zero (RatQ.sum (xs.map f)) :=
      RatQ.sum_nonneg xs f (fun y hy => hnn y (List.mem_cons_of_mem x hy))
    have h1 : (0 : Int) ≤ (f x).num := RatQ.num_nonneg_of_le_zero hx_nn
    have h2 : (0 : Int) ≤ (RatQ.sum (xs.map f)).num := RatQ.num_nonneg_of_le_zero hxs_nn
    have hadd0 : (f x).num * ((RatQ.sum (xs.map f)).den : Int) +
        (RatQ.sum (xs.map f)).num * ((f x).den : Int) = 0 := by
      unfold RatQ.eq RatQ.add RatQ.zero RatQ.ofInt at hzero
      simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul] at hzero
      exact hzero
    have hd1 : (0 : Int) < ((f x).den : Int) := RatQ.den_int_pos _
    have hd2 : (0 : Int) < ((RatQ.sum (xs.map f)).den : Int) := RatQ.den_int_pos _
    have ht1 : (0 : Int) ≤ (f x).num * ((RatQ.sum (xs.map f)).den : Int) :=
      Int.mul_nonneg h1 (Int.le_of_lt hd2)
    have ht2 : (0 : Int) ≤ (RatQ.sum (xs.map f)).num * ((f x).den : Int) :=
      Int.mul_nonneg h2 (Int.le_of_lt hd1)
    have hfx0 : (f x).num = 0 := by
      have : (f x).num * ((RatQ.sum (xs.map f)).den : Int) = 0 := by omega
      rcases Int.mul_eq_zero.mp this with h | h
      · exact h
      · omega
    have hxs0 : (RatQ.sum (xs.map f)).num = 0 := by
      have : (RatQ.sum (xs.map f)).num * ((f x).den : Int) = 0 := by omega
      rcases Int.mul_eq_zero.mp this with h | h
      · exact h
      · omega
    intro y hy
    cases List.mem_cons.mp hy with
    | inl hyx =>
      subst hyx
      unfold RatQ.eq RatQ.zero RatQ.ofInt; simp [hfx0]
    | inr hys =>
      apply ih (fun z hz => hnn z (List.mem_cons_of_mem x hz))
      · unfold RatQ.eq RatQ.zero RatQ.ofInt; simp [hxs0]
      · exact hys

theorem law_of_total_variance_cyl {α : Type} (Ω : List α) (π : α → RatQ) (f : α → RatQ)
    (hNonneg : ∀ w ∈ Ω, RatQ.le RatQ.zero (π w)) (C : α → Bool) :
    let μ := meanQ Ω π f
    let μC := condMeanQ Ω π f C
    RatQ.eq
      (RatQ.sum ((Ω.filter C).map fun w => RatQ.mul (π w) (RatQ.sq (RatQ.sub (f w) μ))))
      (RatQ.add
        (RatQ.sum ((Ω.filter C).map fun w => RatQ.mul (π w) (RatQ.sq (RatQ.sub (f w) μC))))
        (RatQ.mul (cylMass Ω π C) (RatQ.sq (RatQ.sub μC μ)))) := by
  intro μ μC
  have hexp : RatQ.eq
      (RatQ.sum ((Ω.filter C).map fun w => RatQ.mul (π w) (RatQ.sq (RatQ.sub (f w) μ))))
      (RatQ.add
        (RatQ.add
          (RatQ.sum ((Ω.filter C).map fun w => RatQ.mul (π w) (RatQ.sq (RatQ.sub (f w) μC))))
          (RatQ.mul (RatQ.mul (RatQ.ofInt 2) (RatQ.sub μC μ))
            (RatQ.sum ((Ω.filter C).map fun w => RatQ.mul (π w) (RatQ.sub (f w) μC)))))
        (RatQ.mul (cylMass Ω π C) (RatQ.sq (RatQ.sub μC μ)))) := by
    have h1 : RatQ.eq
        (RatQ.sum ((Ω.filter C).map fun w => RatQ.mul (π w) (RatQ.sq (RatQ.sub (f w) μ))))
        (RatQ.sum ((Ω.filter C).map fun w =>
          RatQ.add
            (RatQ.add
              (RatQ.mul (π w) (RatQ.sq (RatQ.sub (f w) μC)))
              (RatQ.mul (RatQ.mul (RatQ.ofInt 2) (RatQ.sub μC μ)) (RatQ.mul (π w) (RatQ.sub (f w) μC))))
            (RatQ.mul (RatQ.sq (RatQ.sub μC μ)) (π w)))) := by
      apply RatQ.sum_map_congr
      intro w _
      have hs := RatQ.mul_eq_congr (RatQ.eq_refl (π w)) (RatQ.sq_sub_expand (f w) μC μ)
      have hd1 := RatQ.mul_add (π w)
        (RatQ.add (RatQ.sq (RatQ.sub (f w) μC))
          (RatQ.mul (RatQ.mul (RatQ.ofInt 2) (RatQ.sub μC μ)) (RatQ.sub (f w) μC)))
        (RatQ.sq (RatQ.sub μC μ))
      have hd2 := RatQ.mul_add (π w) (RatQ.sq (RatQ.sub (f w) μC))
        (RatQ.mul (RatQ.mul (RatQ.ofInt 2) (RatQ.sub μC μ)) (RatQ.sub (f w) μC))
      have hm1 : RatQ.eq
          (RatQ.mul (π w) (RatQ.mul (RatQ.mul (RatQ.ofInt 2) (RatQ.sub μC μ)) (RatQ.sub (f w) μC)))
          (RatQ.mul (RatQ.mul (RatQ.ofInt 2) (RatQ.sub μC μ)) (RatQ.mul (π w) (RatQ.sub (f w) μC))) := by
        exact RatQ.eq_trans (RatQ.eq_symm (RatQ.mul_assoc _ _ _))
          (RatQ.eq_trans (RatQ.mul_eq_congr (RatQ.mul_comm _ _) (RatQ.eq_refl _)) (RatQ.mul_assoc _ _ _))
      have hm2 := RatQ.mul_comm (π w) (RatQ.sq (RatQ.sub μC μ))
      exact RatQ.eq_trans hs (RatQ.eq_trans hd1
        (RatQ.add_eq_congr (RatQ.eq_trans hd2 (RatQ.add_eq_congr (RatQ.eq_refl _) hm1)) hm2))
    have h2 := RatQ.sum_map_add (Ω.filter C)
      (fun w => RatQ.add (RatQ.mul (π w) (RatQ.sq (RatQ.sub (f w) μC)))
        (RatQ.mul (RatQ.mul (RatQ.ofInt 2) (RatQ.sub μC μ)) (RatQ.mul (π w) (RatQ.sub (f w) μC))))
      (fun w => RatQ.mul (RatQ.sq (RatQ.sub μC μ)) (π w))
    have h3 := RatQ.sum_map_add (Ω.filter C)
      (fun w => RatQ.mul (π w) (RatQ.sq (RatQ.sub (f w) μC)))
      (fun w => RatQ.mul (RatQ.mul (RatQ.ofInt 2) (RatQ.sub μC μ)) (RatQ.mul (π w) (RatQ.sub (f w) μC)))
    have h4 := RatQ.sum_map_mul_left (RatQ.mul (RatQ.ofInt 2) (RatQ.sub μC μ))
      (Ω.filter C) (fun w => RatQ.mul (π w) (RatQ.sub (f w) μC))
    have h5 := RatQ.eq_trans (RatQ.sum_map_mul_left (RatQ.sq (RatQ.sub μC μ)) (Ω.filter C) π)
      (RatQ.mul_comm _ _)
    exact RatQ.eq_trans h1 (RatQ.eq_trans h2
      (RatQ.add_eq_congr (RatQ.eq_trans h3 (RatQ.add_eq_congr (RatQ.eq_refl _) h4)) h5))
  have hcross0 : RatQ.eq (RatQ.sum ((Ω.filter C).map fun w => RatQ.mul (π w) (RatQ.sub (f w) μC))) RatQ.zero := by
    have hsplit : RatQ.eq
        (RatQ.sum ((Ω.filter C).map fun w => RatQ.mul (π w) (RatQ.sub (f w) μC)))
        (RatQ.add
          (RatQ.sum ((Ω.filter C).map fun w => RatQ.mul (π w) (f w)))
          (RatQ.neg (RatQ.mul μC (cylMass Ω π C)))) := by
      have hterm : RatQ.eq
          (RatQ.sum ((Ω.filter C).map fun w => RatQ.mul (π w) (RatQ.sub (f w) μC)))
          (RatQ.sum ((Ω.filter C).map fun w => RatQ.add (RatQ.mul (π w) (f w)) (RatQ.mul (RatQ.neg μC) (π w)))) := by
        apply RatQ.sum_map_congr
        intro w _
        exact RatQ.eq_trans (RatQ.mul_add (π w) (f w) (RatQ.neg μC))
          (RatQ.add_eq_congr (RatQ.eq_refl _) (RatQ.mul_comm (π w) (RatQ.neg μC)))
      have hsum := RatQ.sum_map_add (Ω.filter C) (fun w => RatQ.mul (π w) (f w))
        (fun w => RatQ.mul (RatQ.neg μC) (π w))
      have hmul := RatQ.sum_map_mul_left (RatQ.neg μC) (Ω.filter C) π
      have hneg : RatQ.eq (RatQ.mul (RatQ.neg μC) (cylMass Ω π C)) (RatQ.neg (RatQ.mul μC (cylMass Ω π C))) := by
        unfold RatQ.eq RatQ.mul RatQ.neg; simp only [Int.natCast_mul, Int.neg_mul]
      exact RatQ.eq_trans hterm (RatQ.eq_trans hsum
        (RatQ.add_eq_congr (RatQ.eq_refl _) (RatQ.eq_trans hmul hneg)))
    by_cases hpos : decide (0 < (cylMass Ω π C).num) = true
    · have hp_lt : RatQ.lt RatQ.zero (cylMass Ω π C) := by
        have hp : 0 < (cylMass Ω π C).num := of_decide_eq_true hpos
        unfold RatQ.lt RatQ.zero RatQ.ofInt; simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one]; exact hp
      have hmc : RatQ.eq (RatQ.mul μC (cylMass Ω π C))
          (RatQ.sum ((Ω.filter C).map fun w => RatQ.mul (π w) (f w))) := by
        simp only [μC, condMeanQ, hpos, dite_true]
        exact RatQ.divPos_mul_cancel _ _ hp_lt
      have hsub := RatQ.sub_eq_congr (RatQ.eq_refl (RatQ.sum ((Ω.filter C).map fun w => RatQ.mul (π w) (f w)))) hmc
      exact RatQ.eq_trans hsplit (RatQ.eq_trans hsub (RatQ.sub_self _))
    · have hp_nn : RatQ.le RatQ.zero (cylMass Ω π C) :=
        RatQ.sum_nonneg (Ω.filter C) π (fun w hw => hNonneg w (List.mem_filter.mp hw).1)
      have hp_num : (cylMass Ω π C).num = 0 := by
        have h1 := RatQ.num_nonneg_of_le_zero hp_nn
        have h2 : ¬(0 < (cylMass Ω π C).num) := fun h => hpos (decide_eq_true h)
        omega
      have hp0 : RatQ.eq (cylMass Ω π C) RatQ.zero := by
        unfold RatQ.eq RatQ.zero RatQ.ofInt; simp [hp_num]
      have hall0 := sum_nonneg_eq_zero_forall (Ω.filter C) π
        (fun w hw => hNonneg w (List.mem_filter.mp hw).1) hp0
      have hzero_list : ∀ (xs : List α) (g : α → RatQ), (∀ w ∈ xs, RatQ.eq (g w) RatQ.zero) →
          RatQ.eq (RatQ.sum (xs.map g)) RatQ.zero := by
        intro xs g hg
        induction xs with
        | nil => exact RatQ.eq_refl _
        | cons x xs ih =>
          exact RatQ.eq_trans (RatQ.add_eq_congr (hg x (by simp)) (ih fun y hy => hg y (List.mem_cons_of_mem x hy)))
            (RatQ.add_zero _)
      exact hzero_list (Ω.filter C) (fun w => RatQ.mul (π w) (RatQ.sub (f w) μC)) (fun w hw =>
        RatQ.eq_trans (RatQ.mul_eq_congr (hall0 w hw) (RatQ.eq_refl _))
          (RatQ.eq_trans (RatQ.mul_comm RatQ.zero _) (RatQ.mul_zero _)))
  have hmid0 : RatQ.eq (RatQ.mul (RatQ.mul (RatQ.ofInt 2) (RatQ.sub μC μ))
      (RatQ.sum ((Ω.filter C).map fun w => RatQ.mul (π w) (RatQ.sub (f w) μC)))) RatQ.zero :=
    RatQ.eq_trans (RatQ.mul_eq_congr (RatQ.eq_refl _) hcross0) (RatQ.mul_zero _)
  exact RatQ.eq_trans hexp
    (RatQ.add_eq_congr (RatQ.eq_trans (RatQ.add_eq_congr (RatQ.eq_refl _) hmid0) (RatQ.add_zero _)) (RatQ.eq_refl _))

theorem law_of_total_variance {α : Type} (Ω : List α) (π : α → RatQ) (f : α → RatQ)
    (Cs : List (α → Bool))
    (hNonneg : ∀ w ∈ Ω, RatQ.le RatQ.zero (π w))
    (hPart : IsPartition Ω Cs) :
    RatQ.eq (varQ Ω π f) (RatQ.add (withinVarQ Ω π f Cs) (betweenVarQ Ω π f Cs)) ∧
    RatQ.le RatQ.zero (withinVarQ Ω π f Cs) ∧
    RatQ.le RatQ.zero (betweenVarQ Ω π f Cs) ∧
    RatQ.le (betweenVarQ Ω π f Cs) (varQ Ω π f) := by
  have h1 := RatQ.eq_symm (sum_partition_rat Ω Cs hPart
    (fun w => RatQ.mul (π w) (RatQ.sq (RatQ.sub (f w) (meanQ Ω π f)))))
  have h2 : RatQ.eq
      (RatQ.sum (Cs.map fun C => RatQ.sum ((Ω.filter C).map fun w => RatQ.mul (π w) (RatQ.sq (RatQ.sub (f w) (meanQ Ω π f))))))
      (RatQ.sum (Cs.map fun C => RatQ.add
        (RatQ.sum ((Ω.filter C).map fun w => RatQ.mul (π w) (RatQ.sq (RatQ.sub (f w) (condMeanQ Ω π f C)))))
        (RatQ.mul (cylMass Ω π C) (RatQ.sq (RatQ.sub (condMeanQ Ω π f C) (meanQ Ω π f)))))) := by
    apply RatQ.sum_map_congr
    intro C _
    exact law_of_total_variance_cyl Ω π f hNonneg C
  have htot : RatQ.eq (varQ Ω π f) (RatQ.add (withinVarQ Ω π f Cs) (betweenVarQ Ω π f Cs)) :=
    RatQ.eq_trans h1 (RatQ.eq_trans h2 (RatQ.sum_map_add Cs _ _))
  have hW : RatQ.le RatQ.zero (withinVarQ Ω π f Cs) := by
    apply RatQ.sum_nonneg
    intro C _
    apply RatQ.sum_nonneg
    intro w hw
    exact RatQ.mul_nonneg (hNonneg w (List.mem_filter.mp hw).1) (RatQ.sq_nonneg _)
  have hB : RatQ.le RatQ.zero (betweenVarQ Ω π f Cs) := by
    apply RatQ.sum_nonneg
    intro C _
    exact RatQ.mul_nonneg (RatQ.sum_nonneg (Ω.filter C) π (fun w hw => hNonneg w (List.mem_filter.mp hw).1))
      (RatQ.sq_nonneg _)
  have hBle : RatQ.le (betweenVarQ Ω π f Cs) (varQ Ω π f) := by
    have hadd := RatQ.add_le_add hW (RatQ.le_refl (betweenVarQ Ω π f Cs))
    exact RatQ.le_of_eq_left (RatQ.eq_symm (RatQ.zero_add _))
      (RatQ.le_of_eq_right hadd (RatQ.eq_symm htot))
  exact ⟨htot, hW, hB, hBle⟩

def finSumQ {d : Nat} (g : Fin d → RatQ) : RatQ :=
  RatQ.sum ((List.finRange d).map g)

def dotQ {d : Nat} (u v : Fin d → RatQ) : RatQ :=
  finSumQ fun i => RatQ.mul (u i) (v i)

def linCombQ {α : Type} {d : Nat} (Y : Fin d → α → RatQ) (v : Fin d → RatQ) (w : α) : RatQ :=
  finSumQ fun i => RatQ.mul (v i) (Y i w)

theorem sum_swap_rat {α β : Type} (xs : List α) (ys : List β) (g : α → β → RatQ) :
    RatQ.eq (RatQ.sum (xs.map fun a => RatQ.sum (ys.map fun b => g a b)))
            (RatQ.sum (ys.map fun b => RatQ.sum (xs.map fun a => g a b))) := by
  induction xs with
  | nil =>
    have hz : ∀ (zs : List β), RatQ.eq (RatQ.sum (zs.map fun _ => RatQ.zero)) RatQ.zero := by
      intro zs
      induction zs with
      | nil => exact RatQ.eq_refl _
      | cons _ zs ih => exact RatQ.eq_trans (RatQ.add_eq_congr (RatQ.eq_refl _) ih) (RatQ.add_zero _)
    exact RatQ.eq_symm (hz ys)
  | cons a xs ih =>
    simp only [List.map, RatQ.sum]
    have h1 := RatQ.add_eq_congr (RatQ.eq_refl (RatQ.sum (ys.map fun b => g a b))) ih
    have h2 := RatQ.eq_symm (RatQ.sum_map_add ys (fun b => g a b) (fun b => RatQ.sum (xs.map fun a' => g a' b)))
    exact RatQ.eq_trans h1 h2

theorem meanQ_linComb {α : Type} {d : Nat} (Ω : List α) (π : α → RatQ)
    (Y : Fin d → α → RatQ) (v : Fin d → RatQ) :
    RatQ.eq (meanQ Ω π (linCombQ Y v)) (dotQ (fun i => meanQ Ω π (Y i)) v) := by
  unfold meanQ linCombQ dotQ finSumQ
  have h1 : RatQ.eq
      (RatQ.sum (Ω.map fun w => RatQ.mul (π w) (RatQ.sum ((List.finRange d).map fun i => RatQ.mul (v i) (Y i w)))))
      (RatQ.sum (Ω.map fun w => RatQ.sum ((List.finRange d).map fun i => RatQ.mul (π w) (RatQ.mul (v i) (Y i w))))) := by
    apply RatQ.sum_map_congr
    intro w _
    exact RatQ.eq_symm (RatQ.sum_map_mul_left (π w) (List.finRange d) (fun i => RatQ.mul (v i) (Y i w)))
  have h2 := sum_swap_rat Ω (List.finRange d) (fun w i => RatQ.mul (π w) (RatQ.mul (v i) (Y i w)))
  have h3 : RatQ.eq
      (RatQ.sum ((List.finRange d).map fun i => RatQ.sum (Ω.map fun w => RatQ.mul (π w) (RatQ.mul (v i) (Y i w)))))
      (RatQ.sum ((List.finRange d).map fun i => RatQ.mul (RatQ.sum (Ω.map fun w => RatQ.mul (π w) (Y i w))) (v i))) := by
    apply RatQ.sum_map_congr
    intro i _
    have hre : RatQ.eq
        (RatQ.sum (Ω.map fun w => RatQ.mul (π w) (RatQ.mul (v i) (Y i w))))
        (RatQ.sum (Ω.map fun w => RatQ.mul (v i) (RatQ.mul (π w) (Y i w)))) := by
      apply RatQ.sum_map_congr
      intro w _
      exact RatQ.eq_trans (RatQ.eq_symm (RatQ.mul_assoc _ _ _))
        (RatQ.eq_trans (RatQ.mul_eq_congr (RatQ.mul_comm _ _) (RatQ.eq_refl _)) (RatQ.mul_assoc _ _ _))
    exact RatQ.eq_trans hre
      (RatQ.eq_trans (RatQ.sum_map_mul_left (v i) Ω (fun w => RatQ.mul (π w) (Y i w))) (RatQ.mul_comm _ _))
  exact RatQ.eq_trans h1 (RatQ.eq_trans h2 h3)

theorem condMeanQ_linComb {α : Type} {d : Nat} (Ω : List α) (π : α → RatQ)
    (Y : Fin d → α → RatQ) (v : Fin d → RatQ) (E : α → Bool) :
    RatQ.eq (condMeanQ Ω π (linCombQ Y v) E) (dotQ (fun i => condMeanQ Ω π (Y i) E) v) := by
  unfold condMeanQ
  by_cases hpos : decide (0 < (cylMass Ω π E).num) = true
  · simp only [hpos, dite_true]
    have hp_lt : RatQ.lt RatQ.zero (cylMass Ω π E) := by
      have hp : 0 < (cylMass Ω π E).num := of_decide_eq_true hpos
      unfold RatQ.lt RatQ.zero RatQ.ofInt; simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one]; exact hp
    have hnum := meanQ_linComb (Ω.filter E) π Y v
    have hmul : RatQ.eq
        (RatQ.mul (dotQ (fun i => RatQ.divPos (RatQ.sum ((Ω.filter E).map fun w => RatQ.mul (π w) (Y i w))) (cylMass Ω π E) hp_lt) v)
                  (cylMass Ω π E))
        (RatQ.sum ((Ω.filter E).map fun w => RatQ.mul (π w) (linCombQ Y v w))) := by
      have hcomm := RatQ.mul_comm
        (dotQ (fun i => RatQ.divPos (RatQ.sum ((Ω.filter E).map fun w => RatQ.mul (π w) (Y i w))) (cylMass Ω π E) hp_lt) v)
        (cylMass Ω π E)
      have hdist := RatQ.eq_symm (RatQ.sum_map_mul_left (cylMass Ω π E) (List.finRange d)
        (fun i => RatQ.mul (RatQ.divPos (RatQ.sum ((Ω.filter E).map fun w => RatQ.mul (π w) (Y i w))) (cylMass Ω π E) hp_lt) (v i)))
      have hterm : RatQ.eq
          (RatQ.sum ((List.finRange d).map fun i => RatQ.mul (cylMass Ω π E)
            (RatQ.mul (RatQ.divPos (RatQ.sum ((Ω.filter E).map fun w => RatQ.mul (π w) (Y i w))) (cylMass Ω π E) hp_lt) (v i))))
          (dotQ (fun i => meanQ (Ω.filter E) π (Y i)) v) := by
        apply RatQ.sum_map_congr
        intro i _
        let ti := RatQ.divPos (RatQ.sum ((Ω.filter E).map fun w => RatQ.mul (π w) (Y i w))) (cylMass Ω π E) hp_lt
        have ha := RatQ.eq_symm (RatQ.mul_assoc (cylMass Ω π E) ti (v i))
        have hc := RatQ.mul_eq_congr
          (RatQ.eq_trans (RatQ.mul_comm (cylMass Ω π E) ti) (RatQ.divPos_mul_cancel _ _ hp_lt))
          (RatQ.eq_refl (v i))
        exact RatQ.eq_trans ha hc
      exact RatQ.eq_trans hcomm (RatQ.eq_trans hdist (RatQ.eq_trans hterm (RatQ.eq_symm hnum)))
    have hcancel := RatQ.divPos_mul_cancel
      (RatQ.sum ((Ω.filter E).map fun w => RatQ.mul (π w) (linCombQ Y v w))) (cylMass Ω π E) hp_lt
    have heq_mul := RatQ.eq_trans hcancel (RatQ.eq_symm hmul)
    unfold RatQ.eq RatQ.mul at heq_mul ⊢
    simp only [Int.natCast_mul] at heq_mul
    have hpnum : (0 : Int) < (cylMass Ω π E).num := RatQ.num_pos_of_lt_zero hp_lt
    have hpden : (0 : Int) < ((cylMass Ω π E).den : Int) := RatQ.den_int_pos _
    have hfac : (0 : Int) < (cylMass Ω π E).num * ((cylMass Ω π E).den : Int) :=
      Int.mul_pos hpnum hpden
    have heq2 :
        ((RatQ.divPos (RatQ.sum ((Ω.filter E).map fun w => RatQ.mul (π w) (linCombQ Y v w))) (cylMass Ω π E) hp_lt).num *
         ((dotQ (fun i => RatQ.divPos (RatQ.sum ((Ω.filter E).map fun w => RatQ.mul (π w) (Y i w))) (cylMass Ω π E) hp_lt) v).den : Int)) *
         ((cylMass Ω π E).num * ((cylMass Ω π E).den : Int)) =
        ((dotQ (fun i => RatQ.divPos (RatQ.sum ((Ω.filter E).map fun w => RatQ.mul (π w) (Y i w))) (cylMass Ω π E) hp_lt) v).num *
         ((RatQ.divPos (RatQ.sum ((Ω.filter E).map fun w => RatQ.mul (π w) (linCombQ Y v w))) (cylMass Ω π E) hp_lt).den : Int)) *
         ((cylMass Ω π E).num * ((cylMass Ω π E).den : Int)) := by
      calc
        _ = (RatQ.divPos (RatQ.sum ((Ω.filter E).map fun w => RatQ.mul (π w) (linCombQ Y v w))) (cylMass Ω π E) hp_lt).num *
            (cylMass Ω π E).num *
            (((dotQ (fun i => RatQ.divPos (RatQ.sum ((Ω.filter E).map fun w => RatQ.mul (π w) (Y i w))) (cylMass Ω π E) hp_lt) v).den : Int) *
             ((cylMass Ω π E).den : Int)) := by ac_rfl
        _ = (dotQ (fun i => RatQ.divPos (RatQ.sum ((Ω.filter E).map fun w => RatQ.mul (π w) (Y i w))) (cylMass Ω π E) hp_lt) v).num *
            (cylMass Ω π E).num *
            (((RatQ.divPos (RatQ.sum ((Ω.filter E).map fun w => RatQ.mul (π w) (linCombQ Y v w))) (cylMass Ω π E) hp_lt).den : Int) *
             ((cylMass Ω π E).den : Int)) := heq_mul
        _ = _ := by ac_rfl
    exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hfac) heq2
  · simp only [hpos]
    have hz : ∀ (is : List (Fin d)),
        RatQ.eq (RatQ.sum (is.map fun i => RatQ.mul RatQ.zero (v i))) RatQ.zero := by
      intro is
      induction is with
      | nil => exact RatQ.eq_refl _
      | cons i is ih =>
        exact RatQ.eq_trans
          (RatQ.add_eq_congr (RatQ.eq_trans (RatQ.mul_comm RatQ.zero (v i)) (RatQ.mul_zero (v i))) ih)
          (RatQ.add_zero RatQ.zero)
    exact RatQ.eq_symm (hz (List.finRange d))

theorem branch_covariance_matrix_bound {α : Type} {d : Nat}
    (Ω : List α) (π : α → RatQ) (hProb : ProbSpace Ω π)
    (Y : Fin d → α → RatQ) (E : α → Bool) (v : Fin d → RatQ)
    (hp : RatQ.lt RatQ.zero (cylMass Ω π E))
    (hq : RatQ.lt RatQ.zero (RatQ.sub RatQ.one (cylMass Ω π E))) :
    let p := cylMass Ω π E
    let delta : Fin d → RatQ := fun i => RatQ.sub (condMeanQ Ω π (Y i) E) (meanQ Ω π (Y i))
    RatQ.le
      (RatQ.mul (RatQ.divPos p (RatQ.sub RatQ.one p) hq) (RatQ.sq (dotQ delta v)))
      (varQ Ω π (linCombQ Y v)) := by
  intro p delta
  let f := linCombQ Y v
  let Cs : List (α → Bool) := [E, fun w => !E w]
  have hPart : IsPartition Ω Cs := by
    intro w _
    cases hEw : E w <;> simp [Cs, List.filter, hEw]
  have hltv := (law_of_total_variance Ω π f Cs hProb.1 hPart).2.2.2
  let q := cylMass Ω π (fun w => !E w)
  have hpq : RatQ.eq (RatQ.add p q) RatQ.one :=
    RatQ.eq_trans (RatQ.sum_filter_add_neg Ω E π) hProb.2
  have hq_eq : RatQ.eq q (RatQ.sub RatQ.one p) := by
    have h1 := RatQ.add_eq_congr hpq (RatQ.eq_refl (RatQ.neg p))
    have h2 : RatQ.eq (RatQ.add (RatQ.add p q) (RatQ.neg p)) q := by
      have a1 := RatQ.add_eq_congr (RatQ.add_comm p q) (RatQ.eq_refl (RatQ.neg p))
      have a2 := RatQ.add_assoc q p (RatQ.neg p)
      have a3 := RatQ.add_eq_congr (RatQ.eq_refl q) (RatQ.sub_self p)
      exact RatQ.eq_trans a1 (RatQ.eq_trans a2 (RatQ.eq_trans a3 (RatQ.add_zero q)))
    exact RatQ.eq_trans (RatQ.eq_symm h2) h1
  have hq_pos : RatQ.lt RatQ.zero q := by
    have h1 := RatQ.num_pos_of_lt_zero hq
    unfold RatQ.eq at hq_eq
    unfold RatQ.lt RatQ.zero RatQ.ofInt
    simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one]
    have hd1 : (0 : Int) < ((RatQ.sub RatQ.one p).den : Int) := RatQ.den_int_pos _
    have hd2 : (0 : Int) < (q.den : Int) := RatQ.den_int_pos _
    have hmul : (0 : Int) < q.num * ((RatQ.sub RatQ.one p).den : Int) := by
      rw [hq_eq]; exact Int.mul_pos h1 hd2
    by_cases hqn : 0 < q.num
    · exact hqn
    · have : q.num * ((RatQ.sub RatQ.one p).den : Int) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hd1)
      omega
  let μ := meanQ Ω π f
  let μE := condMeanQ Ω π f E
  let μN := condMeanQ Ω π f (fun w => !E w)
  let δ := RatQ.sub μE μ
  let δN := RatQ.sub μN μ
  have hp_dec : decide (0 < p.num) = true := decide_eq_true (RatQ.num_pos_of_lt_zero hp)
  have hq_dec : decide (0 < q.num) = true := decide_eq_true (RatQ.num_pos_of_lt_zero hq_pos)
  have hpμE : RatQ.eq (RatQ.mul p μE) (RatQ.sum ((Ω.filter E).map fun w => RatQ.mul (π w) (f w))) := by
    simp only [μE, condMeanQ, p, hp_dec, dite_true]
    exact RatQ.eq_trans (RatQ.mul_comm _ _) (RatQ.divPos_mul_cancel _ _ hp)
  have hqμN : RatQ.eq (RatQ.mul q μN) (RatQ.sum ((Ω.filter fun w => !E w).map fun w => RatQ.mul (π w) (f w))) := by
    simp only [μN, condMeanQ, q, hq_dec, dite_true]
    exact RatQ.eq_trans (RatQ.mul_comm _ _) (RatQ.divPos_mul_cancel _ _ hq_pos)
  have hzero_bal : RatQ.eq (RatQ.add (RatQ.mul p δ) (RatQ.mul q δN)) RatQ.zero := by
    have h1 := RatQ.mul_add p μE (RatQ.neg μ)
    have h2 := RatQ.mul_add q μN (RatQ.neg μ)
    have h3 : RatQ.eq (RatQ.add (RatQ.mul p μE) (RatQ.mul q μN)) μ :=
      RatQ.eq_trans (RatQ.add_eq_congr hpμE hqμN)
        (RatQ.sum_filter_add_neg Ω E (fun w => RatQ.mul (π w) (f w)))
    have h4 : RatQ.eq (RatQ.add (RatQ.mul p (RatQ.neg μ)) (RatQ.mul q (RatQ.neg μ))) (RatQ.neg μ) :=
      RatQ.eq_trans (RatQ.eq_symm (RatQ.add_mul p q (RatQ.neg μ)))
        (RatQ.eq_trans (RatQ.mul_eq_congr hpq (RatQ.eq_refl _)) (RatQ.one_mul _))
    have hrearr : RatQ.eq
        (RatQ.add (RatQ.add (RatQ.mul p μE) (RatQ.mul p (RatQ.neg μ)))
                  (RatQ.add (RatQ.mul q μN) (RatQ.mul q (RatQ.neg μ))))
        (RatQ.add (RatQ.add (RatQ.mul p μE) (RatQ.mul q μN))
                  (RatQ.add (RatQ.mul p (RatQ.neg μ)) (RatQ.mul q (RatQ.neg μ)))) := by
      have p1 := RatQ.add_assoc (RatQ.mul p μE) (RatQ.mul p (RatQ.neg μ)) (RatQ.add (RatQ.mul q μN) (RatQ.mul q (RatQ.neg μ)))
      have p2 := RatQ.add_eq_congr (RatQ.eq_refl (RatQ.mul p μE))
        (RatQ.eq_symm (RatQ.add_assoc (RatQ.mul p (RatQ.neg μ)) (RatQ.mul q μN) (RatQ.mul q (RatQ.neg μ))))
      have p3 := RatQ.add_eq_congr (RatQ.eq_refl (RatQ.mul p μE))
        (RatQ.add_eq_congr (RatQ.add_comm (RatQ.mul p (RatQ.neg μ)) (RatQ.mul q μN)) (RatQ.eq_refl (RatQ.mul q (RatQ.neg μ))))
      have p4 := RatQ.add_eq_congr (RatQ.eq_refl (RatQ.mul p μE))
        (RatQ.add_assoc (RatQ.mul q μN) (RatQ.mul p (RatQ.neg μ)) (RatQ.mul q (RatQ.neg μ)))
      have p5 := RatQ.eq_symm (RatQ.add_assoc (RatQ.mul p μE) (RatQ.mul q μN) (RatQ.add (RatQ.mul p (RatQ.neg μ)) (RatQ.mul q (RatQ.neg μ))))
      exact RatQ.eq_trans p1 (RatQ.eq_trans p2 (RatQ.eq_trans p3 (RatQ.eq_trans p4 p5)))
    exact RatQ.eq_trans (RatQ.add_eq_congr h1 h2)
      (RatQ.eq_trans hrearr (RatQ.eq_trans (RatQ.add_eq_congr h3 h4) (RatQ.sub_self μ)))
  have hqδN_eq : RatQ.eq (RatQ.mul q δN) (RatQ.neg (RatQ.mul p δ)) := by
    have h1 := RatQ.add_eq_congr hzero_bal (RatQ.eq_refl (RatQ.neg (RatQ.mul p δ)))
    have h2 : RatQ.eq (RatQ.add (RatQ.add (RatQ.mul p δ) (RatQ.mul q δN)) (RatQ.neg (RatQ.mul p δ))) (RatQ.mul q δN) := by
      have a1 := RatQ.add_eq_congr (RatQ.add_comm (RatQ.mul p δ) (RatQ.mul q δN)) (RatQ.eq_refl (RatQ.neg (RatQ.mul p δ)))
      have a2 := RatQ.add_assoc (RatQ.mul q δN) (RatQ.mul p δ) (RatQ.neg (RatQ.mul p δ))
      have a3 := RatQ.add_eq_congr (RatQ.eq_refl (RatQ.mul q δN)) (RatQ.sub_self (RatQ.mul p δ))
      exact RatQ.eq_trans a1 (RatQ.eq_trans a2 (RatQ.eq_trans a3 (RatQ.add_zero (RatQ.mul q δN))))
    exact RatQ.eq_trans (RatQ.eq_symm h2) (RatQ.eq_trans h1 (RatQ.zero_add _))
  have hsq_bal : RatQ.eq (RatQ.sq (RatQ.mul q δN)) (RatQ.sq (RatQ.mul p δ)) := by
    have h1 := RatQ.mul_eq_congr hqδN_eq hqδN_eq
    have hneg_sq : ∀ x : RatQ, RatQ.eq (RatQ.sq (RatQ.neg x)) (RatQ.sq x) := by
      intro x; unfold RatQ.eq RatQ.sq RatQ.mul RatQ.neg
      simp only [Int.natCast_mul, Int.neg_mul_neg]
    exact RatQ.eq_trans h1 (hneg_sq _)
  have hbet_eq : RatQ.eq (betweenVarQ Ω π f Cs) (RatQ.add (RatQ.mul p (RatQ.sq δ)) (RatQ.mul q (RatQ.sq δN))) := by
    simp only [betweenVarQ, Cs, List.map, RatQ.sum]
    exact RatQ.add_eq_congr (RatQ.eq_refl _) (RatQ.add_zero _)
  have hmul_q : RatQ.eq
      (RatQ.mul q (RatQ.add (RatQ.mul p (RatQ.sq δ)) (RatQ.mul q (RatQ.sq δN))))
      (RatQ.mul p (RatQ.sq δ)) := by
    have h1 := RatQ.mul_add q (RatQ.mul p (RatQ.sq δ)) (RatQ.mul q (RatQ.sq δN))
    have h2 : RatQ.eq (RatQ.mul q (RatQ.mul q (RatQ.sq δN))) (RatQ.sq (RatQ.mul q δN)) := by
      unfold RatQ.eq RatQ.sq RatQ.mul; simp only [Int.natCast_mul]; ac_rfl
    have h3 : RatQ.eq (RatQ.sq (RatQ.mul p δ)) (RatQ.mul p (RatQ.mul p (RatQ.sq δ))) := by
      unfold RatQ.eq RatQ.sq RatQ.mul; simp only [Int.natCast_mul]; ac_rfl
    have h4 : RatQ.eq
        (RatQ.add (RatQ.mul q (RatQ.mul p (RatQ.sq δ))) (RatQ.mul p (RatQ.mul p (RatQ.sq δ))))
        (RatQ.mul (RatQ.add q p) (RatQ.mul p (RatQ.sq δ))) :=
      RatQ.eq_symm (RatQ.add_mul q p (RatQ.mul p (RatQ.sq δ)))
    have h5 := RatQ.mul_eq_congr (RatQ.eq_trans (RatQ.add_comm q p) hpq) (RatQ.eq_refl (RatQ.mul p (RatQ.sq δ)))
    exact RatQ.eq_trans h1
      (RatQ.eq_trans (RatQ.add_eq_congr (RatQ.eq_refl _) (RatQ.eq_trans h2 (RatQ.eq_trans hsq_bal h3)))
        (RatQ.eq_trans h4 (RatQ.eq_trans h5 (RatQ.one_mul _))))
  have hδ_eq : RatQ.eq δ (dotQ delta v) := by
    have hsub_lin : RatQ.eq (RatQ.sub (dotQ (fun i => condMeanQ Ω π (Y i) E) v) (dotQ (fun i => meanQ Ω π (Y i)) v))
        (dotQ delta v) := by
      unfold dotQ finSumQ
      have hgen : ∀ (is : List (Fin d)),
          RatQ.eq
            (RatQ.sub (RatQ.sum (is.map fun i => RatQ.mul (condMeanQ Ω π (Y i) E) (v i)))
                      (RatQ.sum (is.map fun i => RatQ.mul (meanQ Ω π (Y i)) (v i))))
            (RatQ.sum (is.map fun i => RatQ.mul (delta i) (v i))) := by
        intro is
        induction is with
        | nil => exact RatQ.sub_self RatQ.zero
        | cons i is ih =>
          simp only [List.map, RatQ.sum]
          have hneg : ∀ a b, RatQ.eq (RatQ.neg (RatQ.add a b)) (RatQ.add (RatQ.neg a) (RatQ.neg b)) := by
            intro a b; unfold RatQ.eq RatQ.neg RatQ.add; simp only [Int.natCast_mul]
            have : -(a.num * (b.den : Int) + b.num * (a.den : Int)) =
                   -a.num * (b.den : Int) + -b.num * (a.den : Int) := by
              rw [Int.neg_mul, Int.neg_mul]; omega
            rw [this]
          have hre := RatQ.add_four_swap
            (RatQ.mul (condMeanQ Ω π (Y i) E) (v i))
            (RatQ.sum (is.map fun j => RatQ.mul (condMeanQ Ω π (Y j) E) (v j)))
            (RatQ.neg (RatQ.mul (meanQ Ω π (Y i)) (v i)))
            (RatQ.neg (RatQ.sum (is.map fun j => RatQ.mul (meanQ Ω π (Y j)) (v j))))
          have hdist : RatQ.eq
              (RatQ.sub (RatQ.mul (condMeanQ Ω π (Y i) E) (v i)) (RatQ.mul (meanQ Ω π (Y i)) (v i)))
              (RatQ.mul (delta i) (v i)) := by
            have hn : RatQ.eq (RatQ.neg (RatQ.mul (meanQ Ω π (Y i)) (v i)))
                (RatQ.mul (RatQ.neg (meanQ Ω π (Y i))) (v i)) := by
              unfold RatQ.eq RatQ.neg RatQ.mul; simp only [Int.natCast_mul, Int.neg_mul]
            exact RatQ.eq_trans (RatQ.add_eq_congr (RatQ.eq_refl _) hn) (RatQ.eq_symm (RatQ.add_mul _ _ _))
          exact RatQ.eq_trans (RatQ.add_eq_congr (RatQ.eq_refl _) (hneg _ _))
            (RatQ.eq_trans hre (RatQ.add_eq_congr hdist ih))
      exact hgen (List.finRange d)
    exact RatQ.eq_trans (RatQ.sub_eq_congr (condMeanQ_linComb Ω π Y v E) (meanQ_linComb Ω π Y v)) hsub_lin
  have hLHS_eq : RatQ.eq
      (RatQ.mul (RatQ.divPos p (RatQ.sub RatQ.one p) hq) (RatQ.sq (dotQ delta v)))
      (betweenVarQ Ω π f Cs) := by
    have hmul_eq : RatQ.eq
        (RatQ.mul (RatQ.mul (RatQ.divPos p (RatQ.sub RatQ.one p) hq) (RatQ.sq (dotQ delta v))) (RatQ.sub RatQ.one p))
        (RatQ.mul (betweenVarQ Ω π f Cs) (RatQ.sub RatQ.one p)) := by
      have h1 : RatQ.eq
          (RatQ.mul (RatQ.mul (RatQ.divPos p (RatQ.sub RatQ.one p) hq) (RatQ.sq (dotQ delta v))) (RatQ.sub RatQ.one p))
          (RatQ.mul p (RatQ.sq δ)) := by
        have a1 := RatQ.mul_assoc (RatQ.divPos p (RatQ.sub RatQ.one p) hq) (RatQ.sq (dotQ delta v)) (RatQ.sub RatQ.one p)
        have a2 := RatQ.mul_eq_congr (RatQ.eq_refl (RatQ.divPos p (RatQ.sub RatQ.one p) hq))
          (RatQ.mul_comm (RatQ.sq (dotQ delta v)) (RatQ.sub RatQ.one p))
        have a3 := RatQ.eq_symm (RatQ.mul_assoc (RatQ.divPos p (RatQ.sub RatQ.one p) hq) (RatQ.sub RatQ.one p) (RatQ.sq (dotQ delta v)))
        have a4 := RatQ.mul_eq_congr (RatQ.divPos_mul_cancel p (RatQ.sub RatQ.one p) hq)
          (RatQ.mul_eq_congr (RatQ.eq_symm hδ_eq) (RatQ.eq_symm hδ_eq))
        exact RatQ.eq_trans a1 (RatQ.eq_trans a2 (RatQ.eq_trans a3 a4))
      have h2 : RatQ.eq (RatQ.mul (betweenVarQ Ω π f Cs) (RatQ.sub RatQ.one p)) (RatQ.mul p (RatQ.sq δ)) := by
        exact RatQ.eq_trans (RatQ.mul_eq_congr hbet_eq (RatQ.eq_symm hq_eq))
          (RatQ.eq_trans (RatQ.mul_comm _ q) hmul_q)
      exact RatQ.eq_trans h1 (RatQ.eq_symm h2)
    unfold RatQ.eq RatQ.mul at hmul_eq ⊢
    simp only [Int.natCast_mul] at hmul_eq
    have hfac : (0 : Int) < (RatQ.sub RatQ.one p).num * ((RatQ.sub RatQ.one p).den : Int) :=
      Int.mul_pos (RatQ.num_pos_of_lt_zero hq) (RatQ.den_int_pos _)
    have hre :
        ((RatQ.mul (RatQ.divPos p (RatQ.sub RatQ.one p) hq) (RatQ.sq (dotQ delta v))).num * ((betweenVarQ Ω π f Cs).den : Int)) *
        ((RatQ.sub RatQ.one p).num * ((RatQ.sub RatQ.one p).den : Int)) =
        ((betweenVarQ Ω π f Cs).num * ((RatQ.mul (RatQ.divPos p (RatQ.sub RatQ.one p) hq) (RatQ.sq (dotQ delta v))).den : Int)) *
        ((RatQ.sub RatQ.one p).num * ((RatQ.sub RatQ.one p).den : Int)) := by
      calc
        _ = (RatQ.mul (RatQ.divPos p (RatQ.sub RatQ.one p) hq) (RatQ.sq (dotQ delta v))).num * (RatQ.sub RatQ.one p).num *
            (((betweenVarQ Ω π f Cs).den : Int) * ((RatQ.sub RatQ.one p).den : Int)) := by ac_rfl
        _ = (betweenVarQ Ω π f Cs).num * (RatQ.sub RatQ.one p).num *
            (((RatQ.mul (RatQ.divPos p (RatQ.sub RatQ.one p) hq) (RatQ.sq (dotQ delta v))).den : Int) * ((RatQ.sub RatQ.one p).den : Int)) := hmul_eq
        _ = _ := by ac_rfl
    exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hfac) hre
  exact RatQ.le_of_eq_left hLHS_eq hltv

theorem pointwise_watanabe_tc_identity
    (P_joint P_joint_A prodMarg prodCondMarg : RatQ)
    (hJ : RatQ.lt RatQ.zero P_joint)
    (hJA : RatQ.lt RatQ.zero P_joint_A)
    (hM : RatQ.lt RatQ.zero prodMarg) :
    RatQ.eq
      (RatQ.divPos prodCondMarg prodMarg hM)
      (RatQ.mul
        (RatQ.divPos P_joint_A P_joint hJ)
        (RatQ.mul (RatQ.divPos P_joint prodMarg hM) (RatQ.divPos prodCondMarg P_joint_A hJA))) := by
  unfold RatQ.eq RatQ.mul RatQ.divPos
  have h1 : (P_joint.num.toNat : Int) = P_joint.num := by have := RatQ.num_pos_of_lt_zero hJ; omega
  have h2 : (P_joint_A.num.toNat : Int) = P_joint_A.num := by have := RatQ.num_pos_of_lt_zero hJA; omega
  have h3 : (prodMarg.num.toNat : Int) = prodMarg.num := by have := RatQ.num_pos_of_lt_zero hM; omega
  simp only [Int.natCast_mul, h1, h2, h3]
  ac_rfl

theorem pointwise_fixed_branch_dependence {α : Type}
    (Ω : List α) (π : α → RatQ) (hNonneg : ∀ w ∈ Ω, RatQ.le RatQ.zero (π w))
    (A : α → Bool) (jointEv : α → Bool) (prodMarg : RatQ)
    (hFix : ∀ w ∈ Ω, A w = true → jointEv w = true)
    (hA : RatQ.lt RatQ.zero (cylMass Ω π A))
    (hM : RatQ.lt RatQ.zero prodMarg) :
    RatQ.le (cylMass Ω π A) (cylMass Ω π jointEv) ∧
    RatQ.le
      (RatQ.divPos RatQ.one prodMarg hM)
      (RatQ.mul (RatQ.divPos RatQ.one (cylMass Ω π A) hA)
                (RatQ.divPos (cylMass Ω π jointEv) prodMarg hM)) := by
  have hle_mass : RatQ.le (cylMass Ω π A) (cylMass Ω π jointEv) := by
    have hgen : ∀ (xs : List α), (∀ w ∈ xs, RatQ.le RatQ.zero (π w)) →
        (∀ w ∈ xs, A w = true → jointEv w = true) →
        RatQ.le (RatQ.sum ((xs.filter A).map π)) (RatQ.sum ((xs.filter jointEv).map π)) := by
      intro xs
      induction xs with
      | nil => intro _ _; exact RatQ.le_refl _
      | cons x xs ih =>
        intro hnn hf
        have hih := ih (fun w hw => hnn w (List.mem_cons_of_mem x hw))
          (fun w hw => hf w (List.mem_cons_of_mem x hw))
        cases hAx : A x
        · cases hJx : jointEv x
          · simp only [List.filter, hAx, hJx]; exact hih
          · simp only [List.filter, hAx, hJx, List.map, RatQ.sum]
            exact RatQ.le_of_eq_left (RatQ.eq_symm (RatQ.zero_add _))
              (RatQ.add_le_add (hnn x (by simp)) hih)
        · have hJx : jointEv x = true := hf x (by simp) hAx
          simp only [List.filter, hAx, hJx, List.map, RatQ.sum]
          exact RatQ.add_le_add (RatQ.le_refl _) hih
    exact hgen Ω hNonneg hFix
  refine ⟨hle_mass, ?_⟩
  have hmul : RatQ.le
      (RatQ.mul (RatQ.divPos RatQ.one prodMarg hM) (cylMass Ω π A))
      (RatQ.mul (RatQ.mul (RatQ.divPos RatQ.one (cylMass Ω π A) hA)
                          (RatQ.divPos (cylMass Ω π jointEv) prodMarg hM)) (cylMass Ω π A)) := by
    have hR : RatQ.eq
        (RatQ.mul (RatQ.mul (RatQ.divPos RatQ.one (cylMass Ω π A) hA)
                            (RatQ.divPos (cylMass Ω π jointEv) prodMarg hM)) (cylMass Ω π A))
        (RatQ.divPos (cylMass Ω π jointEv) prodMarg hM) := by
      have a1 := RatQ.mul_assoc (RatQ.divPos RatQ.one (cylMass Ω π A) hA)
        (RatQ.divPos (cylMass Ω π jointEv) prodMarg hM) (cylMass Ω π A)
      have a2 := RatQ.mul_eq_congr (RatQ.eq_refl (RatQ.divPos RatQ.one (cylMass Ω π A) hA))
        (RatQ.mul_comm (RatQ.divPos (cylMass Ω π jointEv) prodMarg hM) (cylMass Ω π A))
      have a3 := RatQ.eq_symm (RatQ.mul_assoc (RatQ.divPos RatQ.one (cylMass Ω π A) hA) (cylMass Ω π A)
        (RatQ.divPos (cylMass Ω π jointEv) prodMarg hM))
      have a4 := RatQ.mul_eq_congr (RatQ.divPos_mul_cancel RatQ.one (cylMass Ω π A) hA)
        (RatQ.eq_refl (RatQ.divPos (cylMass Ω π jointEv) prodMarg hM))
      exact RatQ.eq_trans a1 (RatQ.eq_trans a2 (RatQ.eq_trans a3 (RatQ.eq_trans a4 (RatQ.one_mul _))))
    have hL : RatQ.eq
        (RatQ.mul (RatQ.divPos RatQ.one prodMarg hM) (cylMass Ω π A))
        (RatQ.divPos (cylMass Ω π A) prodMarg hM) := by
      unfold RatQ.eq RatQ.mul RatQ.divPos RatQ.one RatQ.ofInt
      have hm : (prodMarg.num.toNat : Int) = prodMarg.num := by have := RatQ.num_pos_of_lt_zero hM; omega
      simp only [Int.natCast_mul, Int.ofNat_one, Int.one_mul, hm]; ac_rfl
    have hdiv_le : RatQ.le (RatQ.divPos (cylMass Ω π A) prodMarg hM)
                           (RatQ.divPos (cylMass Ω π jointEv) prodMarg hM) := by
      rw [RatQ.divPos_le_iff hM]
      exact RatQ.le_of_eq_right hle_mass (RatQ.eq_symm (RatQ.divPos_mul_cancel _ _ hM))
    exact RatQ.le_of_eq_left hL (RatQ.le_of_eq_right hdiv_le (RatQ.eq_symm hR))
  unfold RatQ.le RatQ.mul at hmul ⊢
  simp only [Int.natCast_mul] at hmul
  have hfac : (0 : Int) < (cylMass Ω π A).num * ((cylMass Ω π A).den : Int) :=
    Int.mul_pos (RatQ.num_pos_of_lt_zero hA) (RatQ.den_int_pos _)
  have hre :
      ((RatQ.divPos RatQ.one prodMarg hM).num *
       ((RatQ.mul (RatQ.divPos RatQ.one (cylMass Ω π A) hA) (RatQ.divPos (cylMass Ω π jointEv) prodMarg hM)).den : Int)) *
      ((cylMass Ω π A).num * ((cylMass Ω π A).den : Int)) ≤
      ((RatQ.mul (RatQ.divPos RatQ.one (cylMass Ω π A) hA) (RatQ.divPos (cylMass Ω π jointEv) prodMarg hM)).num *
       ((RatQ.divPos RatQ.one prodMarg hM).den : Int)) *
      ((cylMass Ω π A).num * ((cylMass Ω π A).den : Int)) := by
    have e1 :
        ((RatQ.divPos RatQ.one prodMarg hM).num *
         ((RatQ.mul (RatQ.divPos RatQ.one (cylMass Ω π A) hA) (RatQ.divPos (cylMass Ω π jointEv) prodMarg hM)).den : Int)) *
        ((cylMass Ω π A).num * ((cylMass Ω π A).den : Int)) =
        (RatQ.divPos RatQ.one prodMarg hM).num * (cylMass Ω π A).num *
        (((RatQ.mul (RatQ.divPos RatQ.one (cylMass Ω π A) hA) (RatQ.divPos (cylMass Ω π jointEv) prodMarg hM)).den : Int) *
         ((cylMass Ω π A).den : Int)) := by ac_rfl
    have e2 :
        ((RatQ.mul (RatQ.divPos RatQ.one (cylMass Ω π A) hA) (RatQ.divPos (cylMass Ω π jointEv) prodMarg hM)).num *
         ((RatQ.divPos RatQ.one prodMarg hM).den : Int)) *
        ((cylMass Ω π A).num * ((cylMass Ω π A).den : Int)) =
        (RatQ.mul (RatQ.divPos RatQ.one (cylMass Ω π A) hA) (RatQ.divPos (cylMass Ω π jointEv) prodMarg hM)).num * (cylMass Ω π A).num *
        (((RatQ.divPos RatQ.one prodMarg hM).den : Int) * ((cylMass Ω π A).den : Int)) := by ac_rfl
    rw [e1, e2]; exact hmul
  exact Int.le_of_mul_le_mul_right hre hfac

def jointMatch {α : Type} (Ys : List (α → Bool)) (ys : List Bool) (w : α) : Bool :=
  (Ys.zip ys).all fun p => p.1 w == p.2

def condProbQ {α : Type} (Ω : List α) (π : α → RatQ) (A E : α → Bool)
    (hA : RatQ.lt RatQ.zero (cylMass Ω π A)) : RatQ :=
  RatQ.divPos (cylMass Ω π fun w => A w && E w) (cylMass Ω π A) hA

def prodMarginalsQ {α : Type} (Ω : List α) (π : α → RatQ) (Ys : List (α → Bool)) (ys : List Bool) : RatQ :=
  RatQ.prod ((Ys.zip ys).map fun p => cylMass Ω π fun w => p.1 w == p.2)

def prodCondMarginalsQ {α : Type} (Ω : List α) (π : α → RatQ) (A : α → Bool)
    (hA : RatQ.lt RatQ.zero (cylMass Ω π A)) (Ys : List (α → Bool)) (ys : List Bool) : RatQ :=
  RatQ.prod ((Ys.zip ys).map fun p => condProbQ Ω π A (fun w => p.1 w == p.2) hA)

theorem betweenVarQ_linComb_eq_gram {α : Type} {d : Nat}
    (Ω : List α) (π : α → RatQ) (Y : Fin d → α → RatQ)
    (Cs : List (α → Bool)) (v : Fin d → RatQ) :
    RatQ.eq (betweenVarQ Ω π (linCombQ Y v) Cs)
      (RatQ.sum (Cs.map fun C =>
        let deltaC : Fin d → RatQ := fun i => RatQ.sub (condMeanQ Ω π (Y i) C) (meanQ Ω π (Y i))
        RatQ.mul (cylMass Ω π C) (RatQ.sq (dotQ deltaC v)))) := by
  unfold betweenVarQ
  apply RatQ.sum_map_congr
  intro C _
  have hsub_lin : ∀ (u1 u2 : Fin d → RatQ),
      RatQ.eq (RatQ.sub (dotQ u1 v) (dotQ u2 v)) (dotQ (fun i => RatQ.sub (u1 i) (u2 i)) v) := by
    intro u1 u2
    unfold dotQ finSumQ
    have hgen : ∀ (is : List (Fin d)),
        RatQ.eq
          (RatQ.sub (RatQ.sum (is.map fun i => RatQ.mul (u1 i) (v i)))
                    (RatQ.sum (is.map fun i => RatQ.mul (u2 i) (v i))))
          (RatQ.sum (is.map fun i => RatQ.mul (RatQ.sub (u1 i) (u2 i)) (v i))) := by
      intro is
      induction is with
      | nil => exact RatQ.sub_self RatQ.zero
      | cons i is ih =>
        simp only [List.map, RatQ.sum]
        have hneg : ∀ a b, RatQ.eq (RatQ.neg (RatQ.add a b)) (RatQ.add (RatQ.neg a) (RatQ.neg b)) := by
          intro a b; unfold RatQ.eq RatQ.neg RatQ.add; simp only [Int.natCast_mul]
          have : -(a.num * (b.den : Int) + b.num * (a.den : Int)) =
                 -a.num * (b.den : Int) + -b.num * (a.den : Int) := by
            rw [Int.neg_mul, Int.neg_mul]; omega
          rw [this]
        have hre := RatQ.add_four_swap
          (RatQ.mul (u1 i) (v i)) (RatQ.sum (is.map fun j => RatQ.mul (u1 j) (v j)))
          (RatQ.neg (RatQ.mul (u2 i) (v i))) (RatQ.neg (RatQ.sum (is.map fun j => RatQ.mul (u2 j) (v j))))
        have hdist : RatQ.eq
            (RatQ.sub (RatQ.mul (u1 i) (v i)) (RatQ.mul (u2 i) (v i)))
            (RatQ.mul (RatQ.sub (u1 i) (u2 i)) (v i)) := by
          have hn : RatQ.eq (RatQ.neg (RatQ.mul (u2 i) (v i))) (RatQ.mul (RatQ.neg (u2 i)) (v i)) := by
            unfold RatQ.eq RatQ.neg RatQ.mul; simp only [Int.natCast_mul, Int.neg_mul]
          exact RatQ.eq_trans (RatQ.add_eq_congr (RatQ.eq_refl _) hn) (RatQ.eq_symm (RatQ.add_mul _ _ _))
        exact RatQ.eq_trans (RatQ.add_eq_congr (RatQ.eq_refl _) (hneg _ _))
          (RatQ.eq_trans hre (RatQ.add_eq_congr hdist ih))
    exact hgen (List.finRange d)
  have hδ : RatQ.eq (RatQ.sub (condMeanQ Ω π (linCombQ Y v) C) (meanQ Ω π (linCombQ Y v)))
      (dotQ (fun i => RatQ.sub (condMeanQ Ω π (Y i) C) (meanQ Ω π (Y i))) v) :=
    RatQ.eq_trans (RatQ.sub_eq_congr (condMeanQ_linComb Ω π Y v C) (meanQ_linComb Ω π Y v))
      (hsub_lin _ _)
  exact RatQ.mul_eq_congr (RatQ.eq_refl _) (RatQ.mul_eq_congr hδ hδ)

theorem thm_bayesian_cylinder_and_total_correlation :
    (∀ {α : Type} (Ω : List α) (π : α → RatQ) (Y : α → Int) (Cs : List (α → Bool)) (η : RatQ),
      ProbSpace Ω π →
      (∀ w ∈ Ω, Y w = 1 ∨ Y w = -1) →
      IsPartition Ω Cs →
      RatQ.le RatQ.zero η →
      (∀ C ∈ Cs, RatQ.le (RatQ.absQ (cylSigned Ω π Y C)) η) →
      (∀ C pred, (pred = 1 ∨ pred = -1) →
        RatQ.eq (RatQ.mul (RatQ.ofInt pred) (cylSigned Ω π Y C))
          (RatQ.sub (cylMass Ω π C) (RatQ.mul (RatQ.ofInt 2) (cylErrMass Ω π Y pred C)))) ∧
      RatQ.le RatQ.zero (RatQ.sum (Cs.map (condBiasSq Ω π Y))) ∧
      RatQ.le (RatQ.sum (Cs.map (condBiasSq Ω π Y))) RatQ.one ∧
      RatQ.le (RatQ.sum (Cs.map (condBiasSq Ω π Y))) (RatQ.mul (RatQ.ofInt Cs.length) η)) ∧
    (∀ {α : Type} {d : Nat} (Ω : List α) (π : α → RatQ) (Y : Fin d → α → RatQ)
       (Cs : List (α → Bool)) (v : Fin d → RatQ),
      ProbSpace Ω π → IsPartition Ω Cs →
      let gramQuad := RatQ.sum (Cs.map fun C =>
        let deltaC : Fin d → RatQ := fun i => RatQ.sub (condMeanQ Ω π (Y i) C) (meanQ Ω π (Y i))
        RatQ.mul (cylMass Ω π C) (RatQ.sq (dotQ deltaC v)))
      RatQ.eq (betweenVarQ Ω π (linCombQ Y v) Cs) gramQuad ∧
      RatQ.eq (varQ Ω π (linCombQ Y v))
        (RatQ.add (withinVarQ Ω π (linCombQ Y v) Cs) (betweenVarQ Ω π (linCombQ Y v) Cs)) ∧
      RatQ.le RatQ.zero gramQuad ∧
      RatQ.le gramQuad (varQ Ω π (linCombQ Y v))) ∧
    (∀ {α : Type} {d : Nat} (Ω : List α) (π : α → RatQ) (Y : Fin d → α → RatQ)
       (E : α → Bool) (v : Fin d → RatQ)
       (hq : RatQ.lt RatQ.zero (RatQ.sub RatQ.one (cylMass Ω π E))),
      RatQ.lt RatQ.zero (cylMass Ω π E) →
      ProbSpace Ω π →
      let p := cylMass Ω π E
      let delta : Fin d → RatQ := fun i => RatQ.sub (condMeanQ Ω π (Y i) E) (meanQ Ω π (Y i))
      RatQ.le (RatQ.mul (RatQ.divPos p (RatQ.sub RatQ.one p) hq) (RatQ.sq (dotQ delta v)))
              (varQ Ω π (linCombQ Y v))) ∧
    (∀ {α : Type} (Ω : List α) (π : α → RatQ) (A : α → Bool)
       (Ys : List (α → Bool)) (ys : List Bool)
       (hA : RatQ.lt RatQ.zero (cylMass Ω π A))
       (hM : RatQ.lt RatQ.zero (prodMarginalsQ Ω π Ys ys)),
      ProbSpace Ω π →
      (∀ w ∈ Ω, A w = true → jointMatch Ys ys w = true) →
      let P_joint := cylMass Ω π (jointMatch Ys ys)
      let prodMarg := prodMarginalsQ Ω π Ys ys
      RatQ.le (cylMass Ω π A) P_joint ∧
      RatQ.le (RatQ.divPos RatQ.one prodMarg hM)
        (RatQ.mul (RatQ.divPos RatQ.one (cylMass Ω π A) hA) (RatQ.divPos P_joint prodMarg hM))) ∧
    (∀ {α : Type} (Ω : List α) (π : α → RatQ) (A : α → Bool)
       (Ys : List (α → Bool)) (ys : List Bool)
       (hA : RatQ.lt RatQ.zero (cylMass Ω π A))
       (hJ : RatQ.lt RatQ.zero (cylMass Ω π (jointMatch Ys ys)))
       (hJA : RatQ.lt RatQ.zero (condProbQ Ω π A (jointMatch Ys ys) hA))
       (hM : RatQ.lt RatQ.zero (prodMarginalsQ Ω π Ys ys)),
      let P_joint := cylMass Ω π (jointMatch Ys ys)
      let P_joint_A := condProbQ Ω π A (jointMatch Ys ys) hA
      let prodMarg := prodMarginalsQ Ω π Ys ys
      let prodCondMarg := prodCondMarginalsQ Ω π A hA Ys ys
      RatQ.eq (RatQ.divPos prodCondMarg prodMarg hM)
        (RatQ.mul (RatQ.divPos P_joint_A P_joint hJ)
          (RatQ.mul (RatQ.divPos P_joint prodMarg hM) (RatQ.divPos prodCondMarg P_joint_A hJA)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α Ω π Y Cs η hProb hSign hPart hη hdisc
    refine ⟨fun C pred hP => cyl_error_bias_identity Ω π Y hSign pred hP C, ?_, ?_, ?_⟩
    · apply RatQ.sum_nonneg
      intro C hC
      exact (condBiasSq_le_mass_and_eta Ω π Y hProb.1 hSign C η hη (hdisc C hC)).1
    · have hle : RatQ.le (RatQ.sum (Cs.map (condBiasSq Ω π Y))) (RatQ.sum (Cs.map (cylMass Ω π))) := by
        apply RatQ.sum_le_sum
        intro C hC
        exact (condBiasSq_le_mass_and_eta Ω π Y hProb.1 hSign C η hη (hdisc C hC)).2.1
      have htot : RatQ.eq (RatQ.sum (Cs.map (cylMass Ω π))) RatQ.one :=
        RatQ.eq_trans (sum_partition_rat Ω Cs hPart π) hProb.2
      exact RatQ.le_of_eq_right hle htot
    · have hle : RatQ.le (RatQ.sum (Cs.map (condBiasSq Ω π Y))) (RatQ.sum (Cs.map fun _ => η)) := by
        apply RatQ.sum_le_sum
        intro C hC
        exact (condBiasSq_le_mass_and_eta Ω π Y hProb.1 hSign C η hη (hdisc C hC)).2.2
      exact RatQ.le_of_eq_right hle (RatQ.sum_map_const Cs η)
  · intro α d Ω π Y Cs v hProb hPart
    have h := law_of_total_variance Ω π (linCombQ Y v) Cs hProb.1 hPart
    have hg := betweenVarQ_linComb_eq_gram Ω π Y Cs v
    exact ⟨hg, h.1, RatQ.le_of_eq_right h.2.2.1 hg, RatQ.le_of_eq_left (RatQ.eq_symm hg) h.2.2.2⟩
  · intro α d Ω π Y E v hq hp hProb
    exact branch_covariance_matrix_bound Ω π hProb Y E v hp hq
  · intro α Ω π A Ys ys hA hM hProb hFix
    exact pointwise_fixed_branch_dependence Ω π hProb.1 A (jointMatch Ys ys)
      (prodMarginalsQ Ω π Ys ys) hFix hA hM
  · intro α Ω π A Ys ys hA hJ hJA hM
    exact pointwise_watanabe_tc_identity _ _ _ _ hJ hJA hM

/-! ==========================================================================
    SECTION 5: DISTANCE-WEIGHTED TREE RECONCILIATION, EDGE-CROSSING
    CONSERVATION (`∑ z_e ≤ ∑ (d_t + 2)`), AND COMPLETE BINARY TREE `H * 2^H`
    ========================================================================== -/

abbrev TreeNode := List Bool

def inSubtree (u e : TreeNode) : Bool :=
  decide (e.length ≤ u.length) && (u.drop (u.length - e.length) == e)

theorem inSubtree_iff {u e : TreeNode} :
    inSubtree u e = true ↔ ∃ pref, u = pref ++ e := by
  simp only [inSubtree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hle, hdrop⟩
    refine ⟨u.take (u.length - e.length), ?_⟩
    have h := List.take_append_drop (u.length - e.length) u
    rw [hdrop] at h
    exact h.symm
  · rintro ⟨pref, rfl⟩
    simp only [List.length_append]
    refine ⟨by omega, ?_⟩
    have hsub : pref.length + e.length - e.length = pref.length := by omega
    rw [hsub, List.drop_left]

theorem inSubtree_cons_iff {b : Bool} {u e : TreeNode} :
    inSubtree (b :: u) e = true ↔ e = b :: u ∨ inSubtree u e = true := by
  rw [inSubtree_iff, inSubtree_iff]
  constructor
  · rintro ⟨pref, hp⟩
    cases pref with
    | nil => exact Or.inl hp.symm
    | cons c rest =>
      simp only [List.cons_append] at hp
      exact Or.inr ⟨rest, (List.cons.inj hp).2⟩
  · rintro (rfl | ⟨pref, rfl⟩)
    · exact ⟨[], rfl⟩
    · exact ⟨b :: pref, rfl⟩

theorem inSubtree_self_cons_false (b : Bool) (u : TreeNode) :
    inSubtree u (b :: u) = false := by
  cases h : inSubtree u (b :: u)
  · rfl
  · exfalso
    obtain ⟨pref, hp⟩ := inSubtree_iff.mp h
    have hlen := congrArg List.length hp
    simp at hlen
    omega

theorem inSubtree_cons_xor_iff (b : Bool) (u e : TreeNode) :
    (inSubtree (b :: u) e != inSubtree u e) = true ↔ e = b :: u := by
  constructor
  · intro hne
    by_cases he : e = b :: u
    · exact he
    · exfalso
      have hiff : inSubtree (b :: u) e = true ↔ inSubtree u e = true := by
        rw [inSubtree_cons_iff]
        exact ⟨fun h => h.resolve_left he, Or.inr⟩
      have heq : inSubtree (b :: u) e = inSubtree u e := Bool.eq_iff_iff.mpr hiff
      rw [heq] at hne
      simp at hne
  · rintro rfl
    have h1 : inSubtree (b :: u) (b :: u) = true := inSubtree_iff.mpr ⟨[], rfl⟩
    have h2 : inSubtree u (b :: u) = false := inSubtree_self_cons_false b u
    rw [h1, h2]; rfl

def commonPrefLen : List Bool → List Bool → Nat
  | a :: xs, b :: ys => if a == b then 1 + commonPrefLen xs ys else 0
  | _, _ => 0

theorem commonPrefLen_le_left (xs ys : List Bool) : commonPrefLen xs ys ≤ xs.length := by
  induction xs generalizing ys with
  | nil => simp [commonPrefLen]
  | cons a xs ih =>
    cases ys with
    | nil => simp [commonPrefLen]
    | cons b ys =>
      simp only [commonPrefLen, List.length_cons]
      cases (a == b)
      · simp
      · simp only [ite_true]; have := ih ys; omega

theorem commonPrefLen_le_right (xs ys : List Bool) : commonPrefLen xs ys ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp [commonPrefLen]
  | cons a xs ih =>
    cases ys with
    | nil => simp [commonPrefLen]
    | cons b ys =>
      simp only [commonPrefLen, List.length_cons]
      cases (a == b)
      · simp
      · simp only [ite_true]; have := ih ys; omega

theorem take_eq_of_le_commonPrefLen : ∀ (k : Nat) (xs ys : List Bool),
    k ≤ commonPrefLen xs ys → xs.take k = ys.take k := by
  intro k
  induction k with
  | zero => intro _ _ _; simp
  | succ k ih =>
    intro xs ys hk
    cases xs with
    | nil => simp [commonPrefLen] at hk
    | cons a xs =>
      cases ys with
      | nil => simp [commonPrefLen] at hk
      | cons b ys =>
        simp only [commonPrefLen] at hk
        cases hab : (a == b)
        · rw [hab] at hk; simp at hk
        · rw [hab] at hk; simp only [ite_true] at hk
          have heq : a = b := beq_iff_eq.mp hab
          subst heq
          simp only [List.take_succ_cons]
          congr 1
          exact ih xs ys (by omega)

theorem commonPrefLen_ge_of_take_eq : ∀ (k : Nat) (xs ys : List Bool),
    k ≤ xs.length → k ≤ ys.length → xs.take k = ys.take k → k ≤ commonPrefLen xs ys := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _; exact Nat.zero_le _
  | succ k ih =>
    intro xs ys hx hy htk
    cases xs with
    | nil => simp at hx
    | cons a xs =>
      cases ys with
      | nil => simp at hy
      | cons b ys =>
        simp only [List.take_succ_cons] at htk
        have hab : a = b := (List.cons.inj htk).1
        have hrest := (List.cons.inj htk).2
        subst hab
        simp only [commonPrefLen, beq_self_eq_true, ite_true]
        have := ih xs ys (by simp at hx; omega) (by simp at hy; omega) hrest
        omega

def treeDist (u v : TreeNode) : Nat :=
  u.length + v.length - 2 * commonPrefLen u.reverse v.reverse

theorem treeDist_root (u : TreeNode) : treeDist [] u = u.length := by
  simp [treeDist, commonPrefLen]

def suffixesAbove : Nat → TreeNode → List TreeNode
  | _, [] => []
  | k, b :: rest => if k < (b :: rest).length then (b :: rest) :: suffixesAbove k rest else []

theorem suffixesAbove_length (k : Nat) (u : TreeNode) :
    (suffixesAbove k u).length = u.length - k := by
  induction u with
  | nil => simp [suffixesAbove]
  | cons b rest ih =>
    simp only [suffixesAbove, List.length_cons]
    by_cases h : k < rest.length + 1
    · simp only [h, ite_true, List.length_cons, ih]; omega
    · simp only [h, ite_false, List.length_nil]; omega

theorem mem_suffixesAbove_iff (k : Nat) (u e : TreeNode) :
    e ∈ suffixesAbove k u ↔ inSubtree u e = true ∧ k < e.length := by
  induction u with
  | nil =>
    simp only [suffixesAbove, List.not_mem_nil, false_iff, not_and]
    intro hsub
    obtain ⟨pref, hp⟩ := inSubtree_iff.mp hsub
    have hlen := congrArg List.length hp
    simp at hlen
    omega
  | cons b rest ih =>
    simp only [suffixesAbove]
    by_cases h : k < (b :: rest).length
    · simp only [h, ite_true, List.mem_cons, ih, inSubtree_cons_iff]
      constructor
      · rintro (rfl | ⟨hsub, hk⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr hsub, hk⟩
      · rintro ⟨(rfl | hsub), hk⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hsub, hk⟩
    · simp only [h, ite_false, List.not_mem_nil, false_iff, not_and]
      intro hsub hk
      obtain ⟨pref, hp⟩ := inSubtree_iff.mp hsub
      have hlen := congrArg List.length hp
      simp at hlen h
      omega

theorem suffixesAbove_nodup (k : Nat) (u : TreeNode) : (suffixesAbove k u).Nodup := by
  induction u with
  | nil => simp [suffixesAbove]
  | cons b rest ih =>
    simp only [suffixesAbove]
    by_cases h : k < (b :: rest).length
    · simp only [h, ite_true, List.nodup_cons]
      refine ⟨?_, ih⟩
      intro hmem
      have hsub := (mem_suffixesAbove_iff k rest (b :: rest)).mp hmem
      rw [inSubtree_self_cons_false] at hsub
      exact Bool.false_ne_true hsub.1
    · simp only [h, ite_false]; exact List.nodup_nil

theorem inSubtree_iff_reverse_take {u e : TreeNode} :
    inSubtree u e = true ↔ e.length ≤ u.length ∧ u.reverse.take e.length = e.reverse := by
  rw [inSubtree_iff]
  constructor
  · rintro ⟨pref, rfl⟩
    refine ⟨by simp, ?_⟩
    rw [List.reverse_append, List.take_left' (by simp)]
  · rintro ⟨hle, htk⟩
    refine ⟨(u.reverse.drop e.length).reverse, ?_⟩
    have hrev : (u.reverse.drop e.length).reverse ++ e =
        (e.reverse ++ u.reverse.drop e.length).reverse := by
      rw [List.reverse_append, List.reverse_reverse]
    rw [hrev, ← htk, List.take_append_drop, List.reverse_reverse]

def sepEdges (u v : TreeNode) : List TreeNode :=
  let k := commonPrefLen u.reverse v.reverse
  suffixesAbove k u ++ suffixesAbove k v

theorem sepEdges_length (u v : TreeNode) : (sepEdges u v).length = treeDist u v := by
  simp only [sepEdges, List.length_append, suffixesAbove_length, treeDist]
  have h1 : commonPrefLen u.reverse v.reverse ≤ u.length := by
    have := commonPrefLen_le_left u.reverse v.reverse; simpa using this
  have h2 : commonPrefLen u.reverse v.reverse ≤ v.length := by
    have := commonPrefLen_le_right u.reverse v.reverse; simpa using this
  omega

theorem mem_sepEdges_iff (u v e : TreeNode) :
    e ∈ sepEdges u v ↔ (inSubtree u e != inSubtree v e) = true := by
  let k := commonPrefLen u.reverse v.reverse
  simp only [sepEdges, List.mem_append, mem_suffixesAbove_iff]
  constructor
  · rintro (⟨hu, hgt⟩ | ⟨hv, hgt⟩)
    · have hnv : inSubtree v e = false := by
        cases h : inSubtree v e
        · rfl
        · exfalso
          have hu' := inSubtree_iff_reverse_take.mp hu
          have hv' := inSubtree_iff_reverse_take.mp h
          have hge := commonPrefLen_ge_of_take_eq e.length u.reverse v.reverse
            (by simpa using hu'.1) (by simpa using hv'.1) (hu'.2.trans hv'.2.symm)
          omega
      rw [hu, hnv]; rfl
    · have hnu : inSubtree u e = false := by
        cases h : inSubtree u e
        · rfl
        · exfalso
          have hu' := inSubtree_iff_reverse_take.mp h
          have hv' := inSubtree_iff_reverse_take.mp hv
          have hge := commonPrefLen_ge_of_take_eq e.length u.reverse v.reverse
            (by simpa using hu'.1) (by simpa using hv'.1) (hu'.2.trans hv'.2.symm)
          omega
      rw [hnu, hv]; rfl
  · intro hne
    cases hu : inSubtree u e <;> cases hv : inSubtree v e <;>
      rw [hu, hv] at hne
    · simp at hne
    · right
      refine ⟨rfl, ?_⟩
      by_cases hgt : k < e.length
      · exact hgt
      · exfalso
        have hle : e.length ≤ k := by omega
        have hk_u : k ≤ u.length := by
          have := commonPrefLen_le_left u.reverse v.reverse; simpa using this
        have htk_k := take_eq_of_le_commonPrefLen k u.reverse v.reverse (Nat.le_refl k)
        have hv' := inSubtree_iff_reverse_take.mp hv
        have htk_e : u.reverse.take e.length = v.reverse.take e.length := by
          have h1 : (u.reverse.take k).take e.length = u.reverse.take e.length := by
            rw [List.take_take, Nat.min_eq_left hle]
          have h2 : (v.reverse.take k).take e.length = v.reverse.take e.length := by
            rw [List.take_take, Nat.min_eq_left hle]
          rw [← h1, ← h2, htk_k]
        have hu_t : inSubtree u e = true :=
          inSubtree_iff_reverse_take.mpr ⟨by omega, htk_e.trans hv'.2⟩
        rw [hu] at hu_t; exact Bool.false_ne_true hu_t
    · left
      refine ⟨rfl, ?_⟩
      by_cases hgt : k < e.length
      · exact hgt
      · exfalso
        have hle : e.length ≤ k := by omega
        have hk_v : k ≤ v.length := by
          have := commonPrefLen_le_right u.reverse v.reverse; simpa using this
        have htk_k := take_eq_of_le_commonPrefLen k u.reverse v.reverse (Nat.le_refl k)
        have hu' := inSubtree_iff_reverse_take.mp hu
        have htk_e : v.reverse.take e.length = u.reverse.take e.length := by
          have h1 : (u.reverse.take k).take e.length = u.reverse.take e.length := by
            rw [List.take_take, Nat.min_eq_left hle]
          have h2 : (v.reverse.take k).take e.length = v.reverse.take e.length := by
            rw [List.take_take, Nat.min_eq_left hle]
          rw [← h1, ← h2, htk_k]
        have hv_t : inSubtree v e = true :=
          inSubtree_iff_reverse_take.mpr ⟨by omega, htk_e.trans hu'.2⟩
        rw [hv] at hv_t; exact Bool.false_ne_true hv_t
    · simp at hne

theorem nodup_length_le_of_subset {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ a ∈ xs, a ∈ ys) → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons x xs ih =>
    intro ys hnd hsub
    have hx := List.nodup_cons.mp hnd
    have hx_in : x ∈ ys := hsub x (by simp)
    let ys' := ys.filter (· != x)
    have hlt : ys'.length < ys.length := by
      have hsum := listSum_filter_add_neg ys (· != x)
      have hpos : 0 < (ys.filter fun a => !(a != x)).length := by
        apply List.length_pos_of_mem
        rw [List.mem_filter]; exact ⟨hx_in, by simp⟩
      dsimp only [ys']; omega
    have hsub' : ∀ a ∈ xs, a ∈ ys' := by
      intro a ha
      have hne : a ≠ x := fun h => hx.1 (h ▸ ha)
      exact List.mem_filter.mpr ⟨hsub a (List.mem_cons_of_mem x ha), bne_iff_ne.mpr hne⟩
    have hrec := ih hx.2 hsub'
    simp only [List.length_cons]
    omega

theorem sep_count_le_treeDist {edges : List TreeNode} (hnd : edges.Nodup) (u v : TreeNode) :
    (edges.filter fun e => inSubtree u e != inSubtree v e).length ≤ treeDist u v := by
  rw [← sepEdges_length u v]
  apply nodup_length_le_of_subset (hnd.filter _)
  intro e he
  exact (mem_sepEdges_iff u v e).mpr (List.mem_filter.mp he).2

def LegalTreeStep (u u' : TreeNode) : Prop :=
  u' = u ∨ (∃ b, u' = b :: u) ∨ (∃ b, u = b :: u')

theorem crossed_edges_le_one {edges : List TreeNode} (hnd : edges.Nodup)
    {u u' : TreeNode} (hstep : LegalTreeStep u u') :
    (edges.filter fun e => inSubtree u e != inSubtree u' e).length ≤ 1 := by
  rcases hstep with hst | ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [hst]
    have hnil : edges.filter (fun e => inSubtree u e != inSubtree u e) = [] := by
      rw [List.filter_eq_nil_iff]; intro e _; simp
    rw [hnil]; simp
  · have hsub : ∀ e ∈ edges.filter (fun e => inSubtree u e != inSubtree (b :: u) e), e ∈ [b :: u] := by
      intro e he
      have hne := (List.mem_filter.mp he).2
      have hne' : (inSubtree (b :: u) e != inSubtree u e) = true := by
        cases h1 : inSubtree u e <;> cases h2 : inSubtree (b :: u) e <;> simp_all
      rw [List.mem_singleton]
      exact (inSubtree_cons_xor_iff b u e).mp hne'
    exact nodup_length_le_of_subset (hnd.filter _) hsub
  · have hsub : ∀ e ∈ edges.filter (fun e => inSubtree (b :: u') e != inSubtree u' e), e ∈ [b :: u'] := by
      intro e he
      rw [List.mem_singleton]
      exact (inSubtree_cons_xor_iff b u' e).mp (List.mem_filter.mp he).2
    exact nodup_length_le_of_subset (hnd.filter _) hsub

abbrev Tick2 := (TreeNode × TreeNode) × (TreeNode × TreeNode)

def LegalTick2 (τ : Tick2) : Prop :=
  LegalTreeStep τ.1.1 τ.2.1 ∧ LegalTreeStep τ.1.2 τ.2.2

def edgeCharged (e : TreeNode) (τ : Tick2) : Bool :=
  (inSubtree τ.1.1 e != inSubtree τ.1.2 e) ||
  (inSubtree τ.1.1 e != inSubtree τ.2.1 e) ||
  (inSubtree τ.1.2 e != inSubtree τ.2.2 e)

def edgeChargeCount (e : TreeNode) (trace : List Tick2) : Nat :=
  (trace.filter (edgeCharged e)).length

theorem listSum_double_count {α β : Type} (xs : List α) (ys : List β) (p : α → β → Bool) :
    listSum (xs.map fun a => (ys.filter (p a)).length) =
    listSum (ys.map fun b => (xs.filter fun a => p a b).length) := by
  induction xs with
  | nil =>
    have h0 : ∀ (zs : List β), listSum (zs.map fun _ => (0 : Nat)) = 0 := by
      intro zs; induction zs with | nil => rfl | cons _ zs ih => simp [listSum, ih]
    simp [listSum, h0]
  | cons a xs ih =>
    simp only [List.map, listSum, ih]
    have hstep : ∀ (zs : List β),
        (zs.filter (p a)).length + listSum (zs.map fun b => (xs.filter fun a' => p a' b).length) =
        listSum (zs.map fun b => ((a :: xs).filter fun a' => p a' b).length) := by
      intro zs
      induction zs with
      | nil => simp [listSum]
      | cons b zs ihz =>
        rw [List.filter_cons, List.map_cons, List.map_cons]
        simp only [listSum]
        rw [List.filter_cons]
        cases h : p a b
        · simp only [Bool.false_eq_true, ite_false]; omega
        · simp only [ite_true, List.length_cons]; omega
    exact hstep ys

theorem edge_crossing_conservation_law {edges : List TreeNode} (hnd : edges.Nodup)
    (trace : List Tick2) (hlegal : ∀ τ ∈ trace, LegalTick2 τ) :
    listSum (edges.map fun e => edgeChargeCount e trace) ≤
      listSum (trace.map fun τ => treeDist τ.1.1 τ.1.2 + 2) := by
  unfold edgeChargeCount
  rw [listSum_double_count edges trace edgeCharged]
  apply listSum_map_le
  intro τ hτ
  have h1 := filter_or_len_le edges
    (fun e => (inSubtree τ.1.1 e != inSubtree τ.1.2 e) || (inSubtree τ.1.1 e != inSubtree τ.2.1 e))
    (fun e => inSubtree τ.1.2 e != inSubtree τ.2.2 e)
  have h2 := filter_or_len_le edges
    (fun e => inSubtree τ.1.1 e != inSubtree τ.1.2 e)
    (fun e => inSubtree τ.1.1 e != inSubtree τ.2.1 e)
  have hd := sep_count_le_treeDist hnd τ.1.1 τ.1.2
  have hc1 := crossed_edges_le_one hnd (hlegal τ hτ).1
  have hc2 := crossed_edges_le_one hnd (hlegal τ hτ).2
  unfold edgeCharged
  omega

theorem distance_weighted_moves_syncs_law {edges : List TreeNode} (hnd : edges.Nodup)
    (moves syncs : List (TreeNode × TreeNode))
    (hlegal : ∀ m ∈ moves, LegalTreeStep m.1 m.2) :
    listSum (edges.map fun e =>
      (moves.filter fun m => inSubtree m.1 e != inSubtree m.2 e).length +
      (syncs.filter fun s => inSubtree s.1 e != inSubtree s.2 e).length) ≤
    moves.length + listSum (syncs.map fun s => treeDist s.1 s.2) := by
  rw [listSum_map_add]
  rw [listSum_double_count edges moves (fun e m => inSubtree m.1 e != inSubtree m.2 e)]
  rw [listSum_double_count edges syncs (fun e s => inSubtree s.1 e != inSubtree s.2 e)]
  apply Nat.add_le_add
  · have h1 : listSum (moves.map fun m => (edges.filter fun e => inSubtree m.1 e != inSubtree m.2 e).length) ≤
        listSum (moves.map fun _ => 1) := by
      apply listSum_map_le
      intro m hm; exact crossed_edges_le_one hnd (hlegal m hm)
    have hones : ∀ (xs : List (TreeNode × TreeNode)), listSum (xs.map fun _ => 1) = xs.length := by
      intro xs; induction xs with | nil => rfl | cons _ xs ih => simp [listSum, ih]; omega
    rw [hones] at h1; exact h1
  · apply listSum_map_le
    intro s _; exact sep_count_le_treeDist hnd s.1 s.2

def allTreeEdges : Nat → List TreeNode
  | 0 => []
  | H + 1 => allTreeEdges H ++ allWords (H + 1)

theorem mem_allTreeEdges {H : Nat} {e : TreeNode} :
    e ∈ allTreeEdges H ↔ 1 ≤ e.length ∧ e.length ≤ H := by
  induction H with
  | zero =>
    simp only [allTreeEdges, List.not_mem_nil, false_iff]; omega
  | succ H ih =>
    simp only [allTreeEdges, List.mem_append, ih, mem_allWords]
    omega

theorem allTreeEdges_nodup (H : Nat) : (allTreeEdges H).Nodup := by
  induction H with
  | zero => simp [allTreeEdges]
  | succ H ih =>
    simp only [allTreeEdges]
    rw [List.nodup_append]
    refine ⟨ih, allWords_nodup (H + 1), ?_⟩
    intro x hx y hy hxy
    subst hxy
    have h1 := mem_allTreeEdges.mp hx
    have h2 := mem_allWords.mp hy
    omega

def leafCount (H : Nat) (e : TreeNode) : Nat :=
  ((allWords H).filter fun u => inSubtree u e).length

theorem leafCount_eq_pow2 {H : Nat} {e : TreeNode} (hle : e.length ≤ H) :
    leafCount H e = 2 ^ (H - e.length) := by
  unfold leafCount
  let prefs := allWords (H - e.length)
  let image := prefs.map (· ++ e)
  have himg_nd : image.Nodup :=
    nodup_map_inj (fun a b hab => (List.append_inj hab (by
      have := congrArg List.length hab; simp at this; exact this)).1)
      (allWords_nodup (H - e.length))
  have hsub1 : ∀ u ∈ (allWords H).filter (fun u => inSubtree u e), u ∈ image := by
    intro u hu
    have hf := List.mem_filter.mp hu
    have hlen : u.length = H := mem_allWords.mp hf.1
    obtain ⟨pref, rfl⟩ := inSubtree_iff.mp hf.2
    rw [List.mem_map]
    exact ⟨pref, mem_allWords.mpr (by simp at hlen; omega), rfl⟩
  have hsub2 : ∀ u ∈ image, u ∈ (allWords H).filter (fun u => inSubtree u e) := by
    intro u hu
    rw [List.mem_map] at hu
    rcases hu with ⟨pref, hpref, rfl⟩
    have hplen : pref.length = H - e.length := mem_allWords.mp hpref
    exact List.mem_filter.mpr
      ⟨mem_allWords.mpr (by simp [hplen]; omega), inSubtree_iff.mpr ⟨pref, rfl⟩⟩
  have hle1 := nodup_length_le_of_subset ((allWords_nodup H).filter _) hsub1
  have hle2 := nodup_length_le_of_subset himg_nd hsub2
  have hlen_img : image.length = 2 ^ (H - e.length) := by
    simp [image, prefs, allWords_length]
  omega

theorem complete_tree_centroid_identity (H : Nat) :
    listSum ((allTreeEdges H).map (leafCount H)) = H * 2 ^ H ∧
    listSum ((allWords H).map (treeDist [])) = H * 2 ^ H := by
  have h1 : listSum ((allTreeEdges H).map (leafCount H)) = H * 2 ^ H := by
    have hstep : ∀ k, k ≤ H → listSum ((allTreeEdges k).map (leafCount H)) = k * 2 ^ H := by
      intro k
      induction k with
      | zero => intro _; simp [allTreeEdges, listSum]
      | succ k ih =>
        intro hle
        simp only [allTreeEdges, List.map_append, listSum_append]
        rw [ih (by omega)]
        have hmap : (allWords (k + 1)).map (leafCount H) =
            (allWords (k + 1)).map (fun _ => 2 ^ (H - (k + 1))) := by
          apply List.map_congr_left
          intro e he
          have hel : e.length = k + 1 := mem_allWords.mp he
          rw [leafCount_eq_pow2 (by omega), hel]
        rw [hmap]
        have hconst : ∀ (zs : List TreeNode) (c : Nat), listSum (zs.map fun _ => c) = zs.length * c := by
          intro zs c; induction zs with | nil => simp [listSum] | cons _ zs ihz => simp [listSum, ihz, Nat.succ_mul, Nat.add_comm]
        rw [hconst, allWords_length, ← Nat.pow_add]
        have hexp : k + 1 + (H - (k + 1)) = H := by omega
        rw [hexp, Nat.succ_mul]
    exact hstep H (Nat.le_refl H)
  have h2 : listSum ((allWords H).map (treeDist [])) = H * 2 ^ H := by
    have hmap : (allWords H).map (treeDist []) = (allWords H).map (fun _ => H) := by
      apply List.map_congr_left
      intro u hu
      rw [treeDist_root, mem_allWords.mp hu]
    rw [hmap]
    have hconst : ∀ (zs : List TreeNode) (c : Nat), listSum (zs.map fun _ => c) = zs.length * c := by
      intro zs c; induction zs with | nil => simp [listSum] | cons _ zs ihz => simp [listSum, ihz, Nat.succ_mul, Nat.add_comm]
    rw [hconst, allWords_length, Nat.mul_comm]
  exact ⟨h1, h2⟩

theorem thm_distance_weighted_tree_reconciliation :
    (∀ (edges : List TreeNode) (trace : List Tick2),
      edges.Nodup → (∀ τ ∈ trace, LegalTick2 τ) →
      listSum (edges.map fun e => edgeChargeCount e trace) ≤
        listSum (trace.map fun τ => treeDist τ.1.1 τ.1.2 + 2)) ∧
    (∀ (edges : List TreeNode) (moves syncs : List (TreeNode × TreeNode)),
      edges.Nodup → (∀ m ∈ moves, LegalTreeStep m.1 m.2) →
      listSum (edges.map fun e =>
        (moves.filter fun m => inSubtree m.1 e != inSubtree m.2 e).length +
        (syncs.filter fun s => inSubtree s.1 e != inSubtree s.2 e).length) ≤
      moves.length + listSum (syncs.map fun s => treeDist s.1 s.2)) ∧
    (∀ (H : Nat),
      listSum ((allTreeEdges H).map (leafCount H)) = H * 2 ^ H ∧
      listSum ((allWords H).map (treeDist [])) = H * 2 ^ H ∧
      (∀ e ∈ allTreeEdges H, leafCount H e = 2 ^ (H - e.length) ∧ 2 * leafCount H e ≤ 2 ^ H)) ∧
    (∀ (H R c : Nat) (trace : List Tick2),
      (∀ τ ∈ trace, LegalTick2 τ) →
      (∀ τ ∈ trace, treeDist τ.1.1 τ.1.2 ≤ R) →
      (∀ e ∈ allTreeEdges H, leafCount H e ≤ c * edgeChargeCount e trace) →
      H * 2 ^ H ≤ c * (trace.length * (R + 2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro edges trace hnd hleg
    exact edge_crossing_conservation_law hnd trace hleg
  · intro edges moves syncs hnd hleg
    exact distance_weighted_moves_syncs_law hnd moves syncs hleg
  · intro H
    have h := complete_tree_centroid_identity H
    refine ⟨h.1, h.2, fun e he => ?_⟩
    have hmem := mem_allTreeEdges.mp he
    have hlc := leafCount_eq_pow2 hmem.2
    refine ⟨hlc, ?_⟩
    rw [hlc, show 2 * 2 ^ (H - e.length) = 2 ^ (H - e.length + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  · intro H R c trace hleg hreach hcut
    have hcent := (complete_tree_centroid_identity H).1
    have hsum_cut : listSum ((allTreeEdges H).map (leafCount H)) ≤
        c * listSum ((allTreeEdges H).map fun e => edgeChargeCount e trace) := by
      rw [← listSum_map_mul, List.map_map]
      exact listSum_map_le (allTreeEdges H) (leafCount H) (fun e => c * edgeChargeCount e trace) hcut
    have hcons := edge_crossing_conservation_law (allTreeEdges_nodup H) trace hleg
    have hcap : listSum (trace.map fun τ => treeDist τ.1.1 τ.1.2 + 2) ≤ trace.length * (R + 2) := by
      have h1 : listSum (trace.map fun τ => treeDist τ.1.1 τ.1.2 + 2) ≤
          listSum (trace.map fun _ => R + 2) :=
        listSum_map_le trace _ _ (fun τ hτ => Nat.add_le_add_right (hreach τ hτ) 2)
      have hconst : ∀ (zs : List Tick2) (k : Nat), listSum (zs.map fun _ => k) = zs.length * k := by
        intro zs k; induction zs with | nil => simp [listSum] | cons _ zs ih => simp [listSum, ih, Nat.succ_mul, Nat.add_comm]
      rw [hconst] at h1; exact h1
    rw [hcent] at hsum_cut
    exact Nat.le_trans hsum_cut (Nat.mul_le_mul_left c (Nat.le_trans hcons hcap))

/-! ==========================================================================
    SECTION 6: WILLIAMS-BOARD TREE COMPOSITION, GLOBAL REFUNDABLE ALLOWANCE
    SIMULATION, AND WIDE-MESSAGE / SMALL-INTERFACE EXPONENT LAWS (`ag/66H`)
    ========================================================================== -/

mutual
  inductive BoardAct where
    | mk (progId : Nat) (inQuery : List Bool) (localTime : Nat)
         (maxOutBuf : Nat) (calls : BoardCalls) : BoardAct

  inductive BoardCalls where
    | nil : BoardCalls
    | cons (sentQuery : List Bool) (child : BoardAct) (rest : BoardCalls) : BoardCalls
end

def BoardAct.inQuery : BoardAct → List Bool
  | .mk _ inQ _ _ _ => inQ

def boardBasePrice (n t : Nat) : Nat :=
  1 + ceilLog2 (n + 2) + ceilSqrt (t * ceilLog2 (t + 2))

def boardLocalPrice (n t q : Nat) : Nat :=
  boardBasePrice n t + q

mutual
  def evalBoard (evalNode : Nat → List Bool → List Bool → Bool) : BoardAct → Bool
    | .mk pid inQ _ _ calls => evalNode pid inQ (evalCalls evalNode calls)

  def evalCalls (evalNode : Nat → List Bool → List Bool → Bool) : BoardCalls → List Bool
    | .nil => []
    | .cons _ ch rest => evalBoard evalNode ch :: evalCalls evalNode rest
end

mutual
  def ValidBoardAct : BoardAct → Prop
    | .mk _ _ t maxOut calls =>
      1 ≤ t ∧ maxOut + 1 ≤ t ∧ ValidBoardCalls maxOut calls

  def ValidBoardCalls (parentMaxOut : Nat) : BoardCalls → Prop
    | .nil => True
    | .cons q ch rest =>
      q.length ≤ parentMaxOut ∧ ch.inQuery = q ∧ ValidBoardAct ch ∧ ValidBoardCalls parentMaxOut rest
end

mutual
  def boardPathPrice (n : Nat) : BoardAct → Nat
    | .mk _ inQ t maxOut calls =>
      boardLocalPrice n t (max inQ.length maxOut) + boardCallsPathPrice n calls

  def boardCallsPathPrice (n : Nat) : BoardCalls → Nat
    | .nil => 0
    | .cons _ ch rest => max (boardPathPrice n ch) (boardCallsPathPrice n rest)
end

mutual
  def boardBasePathPrice (n : Nat) : BoardAct → Nat
    | .mk _ _ t _ calls =>
      boardBasePrice n t + boardCallsBasePathPrice n calls

  def boardCallsBasePathPrice (n : Nat) : BoardCalls → Nat
    | .nil => 0
    | .cons _ ch rest => max (boardBasePathPrice n ch) (boardCallsBasePathPrice n rest)
end

mutual
  def boardDepth : BoardAct → Nat
    | .mk _ _ _ _ calls => 1 + boardCallsDepth calls

  def boardCallsDepth : BoardCalls → Nat
    | .nil => 0
    | .cons _ ch rest => max (boardDepth ch) (boardCallsDepth rest)
end

mutual
  def boardTotalTime : BoardAct → Nat
    | .mk _ _ t _ calls => t + boardCallsTotalTime calls

  def boardCallsTotalTime : BoardCalls → Nat
    | .nil => 0
    | .cons _ ch rest => boardTotalTime ch + boardCallsTotalTime rest
end

mutual
  def boardMaxTime : BoardAct → Nat
    | .mk _ _ t _ calls => max t (boardCallsMaxTime calls)

  def boardCallsMaxTime : BoardCalls → Nat
    | .nil => 0
    | .cons _ ch rest => max (boardMaxTime ch) (boardCallsMaxTime rest)
end

mutual
  def boardMaxInterface : BoardAct → Nat
    | .mk _ inQ _ maxOut calls => max (max inQ.length maxOut) (boardCallsMaxInterface calls)

  def boardCallsMaxInterface : BoardCalls → Nat
    | .nil => 0
    | .cons _ ch rest => max (boardMaxInterface ch) (boardCallsMaxInterface rest)
end

mutual
  def simBoard (evalNode : Nat → List Bool → List Bool → Bool) (n : Nat) :
      BoardAct → Nat → Option (Bool × Nat × Nat)
    | .mk pid inQ t maxOut calls, rem =>
      let c := boardLocalPrice n t (max inQ.length maxOut)
      if rem < c then none
      else
        match simCalls evalNode n maxOut calls (rem - c) 0 with
        | none => none
        | some (childBits, remAfter, childPeak) =>
          some (evalNode pid inQ childBits, remAfter + c, c + childPeak)

  def simCalls (evalNode : Nat → List Bool → List Bool → Bool) (n parentMaxOut : Nat) :
      BoardCalls → Nat → Nat → Option (List Bool × Nat × Nat)
    | .nil, rem, peak => some ([], rem, peak)
    | .cons q ch rest, rem, peak =>
      if decide (q.length ≤ parentMaxOut) && (ch.inQuery == q) then
        match simBoard evalNode n ch rem with
        | none => none
        | some (b, remAfter, chPeak) =>
          match simCalls evalNode n parentMaxOut rest remAfter (max peak chPeak) with
          | none => none
          | some (bs, remFinal, peakFinal) => some (b :: bs, remFinal, peakFinal)
      else none
end

mutual
  theorem simBoard_spec (evalNode : Nat → List Bool → List Bool → Bool) (n : Nat) :
      ∀ (v : BoardAct) (rem : Nat), ValidBoardAct v →
      (boardPathPrice n v ≤ rem →
        simBoard evalNode n v rem = some (evalBoard evalNode v, rem, boardPathPrice n v)) ∧
      (rem < boardPathPrice n v → simBoard evalNode n v rem = none)
    | .mk pid inQ t maxOut calls, rem, ⟨_, _, hcalls⟩ => by
      let c := boardLocalPrice n t (max inQ.length maxOut)
      have hc_spec := simCalls_spec evalNode n maxOut calls
      constructor
      · intro hle
        simp only [boardPathPrice] at hle
        have hnc : ¬(rem < boardLocalPrice n t (max inQ.length maxOut)) := by omega
        have hsub : boardCallsPathPrice n calls ≤ rem - c := by omega
        have hcall := (hc_spec (rem - c) 0 hcalls).1 hsub
        simp only [simBoard, boardPathPrice, evalBoard, hnc, ite_false]
        change (match simCalls evalNode n maxOut calls (rem - c) 0 with
                | none => none
                | some (childBits, remAfter, childPeak) =>
                  some (evalNode pid inQ childBits, remAfter + c, c + childPeak)) =
               some (evalNode pid inQ (evalCalls evalNode calls), rem, c + boardCallsPathPrice n calls)
        rw [hcall]
        have hmax0 : max 0 (boardCallsPathPrice n calls) = boardCallsPathPrice n calls := by omega
        rw [hmax0]
        dsimp only
        have href : rem - c + c = rem := by omega
        rw [href]
      · intro hlt
        simp only [boardPathPrice] at hlt
        by_cases hrc : rem < boardLocalPrice n t (max inQ.length maxOut)
        · simp only [simBoard, hrc, ite_true]
        · have hsub : rem - c < boardCallsPathPrice n calls := by omega
          have hcall := (hc_spec (rem - c) 0 hcalls).2 hsub
          simp only [simBoard, hrc, ite_false]
          change (match simCalls evalNode n maxOut calls (rem - c) 0 with
                  | none => none
                  | some (childBits, remAfter, childPeak) =>
                    some (evalNode pid inQ childBits, remAfter + c, c + childPeak)) = none
          rw [hcall]

  theorem simCalls_spec (evalNode : Nat → List Bool → List Bool → Bool) (n parentMaxOut : Nat) :
      ∀ (cs : BoardCalls) (rem peak : Nat), ValidBoardCalls parentMaxOut cs →
      (boardCallsPathPrice n cs ≤ rem →
        simCalls evalNode n parentMaxOut cs rem peak =
          some (evalCalls evalNode cs, rem, max peak (boardCallsPathPrice n cs))) ∧
      (rem < boardCallsPathPrice n cs → simCalls evalNode n parentMaxOut cs rem peak = none)
    | .nil, rem, peak, _ => by
      constructor
      · intro _; simp [simCalls, evalCalls, boardCallsPathPrice]
      · intro h; simp [boardCallsPathPrice] at h
    | .cons q ch rest, rem, peak, ⟨hqlen, hinq, hchv, hrestv⟩ => by
      have hch := simBoard_spec evalNode n ch rem hchv
      have hrest := simCalls_spec evalNode n parentMaxOut rest rem
      have hguard : (decide (q.length ≤ parentMaxOut) && (ch.inQuery == q)) = true := by
        simp [hqlen, hinq]
      constructor
      · intro hle
        simp only [boardCallsPathPrice] at hle
        have h1 : boardPathPrice n ch ≤ rem := Nat.le_trans (Nat.le_max_left _ _) hle
        have h2 : boardCallsPathPrice n rest ≤ rem := Nat.le_trans (Nat.le_max_right _ _) hle
        simp only [simCalls, hguard, ite_true, hch.1 h1,
          (hrest (max peak (boardPathPrice n ch)) hrestv).1 h2, evalCalls, boardCallsPathPrice]
        congr 1; congr 1; congr 1
        exact Nat.max_assoc peak (boardPathPrice n ch) (boardCallsPathPrice n rest)
      · intro hlt
        simp only [boardCallsPathPrice] at hlt
        by_cases h1 : rem < boardPathPrice n ch
        · simp only [simCalls, hguard, ite_true, hch.2 h1]
        · have h1' : boardPathPrice n ch ≤ rem := by omega
          have h2 : rem < boardCallsPathPrice n rest := by
            by_cases hm : boardPathPrice n ch ≤ boardCallsPathPrice n rest
            · rw [Nat.max_eq_right hm] at hlt; exact hlt
            · rw [Nat.max_eq_left (Nat.le_of_not_ge hm)] at hlt; omega
          simp only [simCalls, hguard, ite_true, hch.1 h1',
            (hrest (max peak (boardPathPrice n ch)) hrestv).2 h2]
end

mutual
  theorem boardPathPrice_le_base_add_depth_msg (n : Nat) : ∀ (v : BoardAct),
      boardPathPrice n v ≤ boardBasePathPrice n v + boardDepth v * boardMaxInterface v
    | .mk _ inQ t maxOut calls => by
      have ih := boardCallsPathPrice_le_base_add_depth_msg n calls
      simp only [boardPathPrice, boardBasePathPrice, boardDepth, boardMaxInterface, boardLocalPrice]
      have hq : max inQ.length maxOut ≤ max (max inQ.length maxOut) (boardCallsMaxInterface calls) :=
        Nat.le_max_left _ _
      have hcm : boardCallsMaxInterface calls ≤ max (max inQ.length maxOut) (boardCallsMaxInterface calls) :=
        Nat.le_max_right _ _
      have hmul : boardCallsDepth calls * boardCallsMaxInterface calls ≤
          boardCallsDepth calls * max (max inQ.length maxOut) (boardCallsMaxInterface calls) :=
        Nat.mul_le_mul_left _ hcm
      have hstep : (1 + boardCallsDepth calls) * max (max inQ.length maxOut) (boardCallsMaxInterface calls) =
          max (max inQ.length maxOut) (boardCallsMaxInterface calls) +
          boardCallsDepth calls * max (max inQ.length maxOut) (boardCallsMaxInterface calls) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hstep]; omega

  theorem boardCallsPathPrice_le_base_add_depth_msg (n : Nat) : ∀ (cs : BoardCalls),
      boardCallsPathPrice n cs ≤
        boardCallsBasePathPrice n cs + boardCallsDepth cs * boardCallsMaxInterface cs
    | .nil => by simp [boardCallsPathPrice, boardCallsBasePathPrice, boardCallsDepth]
    | .cons _ ch rest => by
      have h1 := boardPathPrice_le_base_add_depth_msg n ch
      have h2 := boardCallsPathPrice_le_base_add_depth_msg n rest
      simp only [boardCallsPathPrice, boardCallsBasePathPrice, boardCallsDepth, boardCallsMaxInterface]
      have hb1 : boardBasePathPrice n ch ≤ max (boardBasePathPrice n ch) (boardCallsBasePathPrice n rest) :=
        Nat.le_max_left _ _
      have hb2 : boardCallsBasePathPrice n rest ≤ max (boardBasePathPrice n ch) (boardCallsBasePathPrice n rest) :=
        Nat.le_max_right _ _
      have hd1 : boardDepth ch ≤ max (boardDepth ch) (boardCallsDepth rest) := Nat.le_max_left _ _
      have hd2 : boardCallsDepth rest ≤ max (boardDepth ch) (boardCallsDepth rest) := Nat.le_max_right _ _
      have hm1 : boardMaxInterface ch ≤ max (boardMaxInterface ch) (boardCallsMaxInterface rest) :=
        Nat.le_max_left _ _
      have hm2 : boardCallsMaxInterface rest ≤ max (boardMaxInterface ch) (boardCallsMaxInterface rest) :=
        Nat.le_max_right _ _
      have hch_le : boardPathPrice n ch ≤
          max (boardBasePathPrice n ch) (boardCallsBasePathPrice n rest) +
          max (boardDepth ch) (boardCallsDepth rest) * max (boardMaxInterface ch) (boardCallsMaxInterface rest) :=
        Nat.le_trans h1 (Nat.add_le_add hb1 (Nat.mul_le_mul hd1 hm1))
      have hrest_le : boardCallsPathPrice n rest ≤
          max (boardBasePathPrice n ch) (boardCallsBasePathPrice n rest) +
          max (boardDepth ch) (boardCallsDepth rest) * max (boardMaxInterface ch) (boardCallsMaxInterface rest) :=
        Nat.le_trans h2 (Nat.add_le_add hb2 (Nat.mul_le_mul hd2 hm2))
      exact Nat.max_le.mpr ⟨hch_le, hrest_le⟩
end

mutual
  theorem valid_maxInterface_lt_maxTime : ∀ (v : BoardAct) (parentTime : Nat),
      ValidBoardAct v → v.inQuery.length + 1 ≤ parentTime →
      boardMaxInterface v + 1 ≤ max parentTime (boardMaxTime v)
    | .mk _ inQ t maxOut calls, parentTime, ⟨_, hmo, hcalls⟩, hin => by
      simp only [BoardAct.inQuery] at hin
      have h1 : max inQ.length maxOut + 1 ≤ max parentTime t := by omega
      have h2 := validCalls_maxInterface_lt_maxTime calls maxOut t hcalls hmo
      simp only [boardMaxInterface, boardMaxTime]
      omega

  theorem validCalls_maxInterface_lt_maxTime : ∀ (cs : BoardCalls) (parentMaxOut parentTime : Nat),
      ValidBoardCalls parentMaxOut cs → parentMaxOut + 1 ≤ parentTime →
      boardCallsMaxInterface cs + 1 ≤ max parentTime (boardCallsMaxTime cs)
    | .nil, _, parentTime, _, hpt => by
      simp only [boardCallsMaxInterface, boardCallsMaxTime]; omega
    | .cons q ch rest, parentMaxOut, parentTime, ⟨hqlen, hinq, hch, hrest⟩, hpt => by
      have h1 := valid_maxInterface_lt_maxTime ch parentTime hch (by rw [hinq]; omega)
      have h2 := validCalls_maxInterface_lt_maxTime rest parentMaxOut parentTime hrest hpt
      simp only [boardCallsMaxInterface, boardCallsMaxTime]
      omega
end

theorem valid_root_maxInterface_lt_maxTime (v : BoardAct)
    (hval : ValidBoardAct v) (hroot : v.inQuery = []) :
    boardMaxInterface v + 1 ≤ boardMaxTime v := by
  cases v with
  | mk pid inQ t maxOut calls =>
    simp only [BoardAct.inQuery] at hroot
    subst hroot
    rcases hval with ⟨ht, hmo, hcalls⟩
    have h2 := validCalls_maxInterface_lt_maxTime calls maxOut t hcalls hmo
    simp only [boardMaxInterface, boardMaxTime, List.length_nil]
    omega

mutual
  theorem boardBasePathPrice_le_depth_mul (n : Nat) : ∀ (v : BoardAct),
      boardBasePathPrice n v ≤ boardDepth v * boardBasePrice n (boardMaxTime v)
    | .mk _ _ t _ calls => by
      have ih := boardCallsBasePathPrice_le_depth_mul n calls
      simp only [boardBasePathPrice, boardDepth, boardMaxTime]
      have hmono : ∀ a b, a ≤ b → boardBasePrice n a ≤ boardBasePrice n b := by
        intro a b hab
        unfold boardBasePrice
        apply Nat.add_le_add_left
        exact ceilSqrt_mono (Nat.mul_le_mul hab (ceilLog2_mono (by omega)))
      have h1 : boardBasePrice n t ≤ boardBasePrice n (max t (boardCallsMaxTime calls)) :=
        hmono _ _ (Nat.le_max_left _ _)
      have h2 : boardBasePrice n (boardCallsMaxTime calls) ≤
          boardBasePrice n (max t (boardCallsMaxTime calls)) :=
        hmono _ _ (Nat.le_max_right _ _)
      have hmul : boardCallsDepth calls * boardBasePrice n (boardCallsMaxTime calls) ≤
          boardCallsDepth calls * boardBasePrice n (max t (boardCallsMaxTime calls)) :=
        Nat.mul_le_mul_left _ h2
      have hstep : (1 + boardCallsDepth calls) * boardBasePrice n (max t (boardCallsMaxTime calls)) =
          boardBasePrice n (max t (boardCallsMaxTime calls)) +
          boardCallsDepth calls * boardBasePrice n (max t (boardCallsMaxTime calls)) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hstep]; omega

  theorem boardCallsBasePathPrice_le_depth_mul (n : Nat) : ∀ (cs : BoardCalls),
      boardCallsBasePathPrice n cs ≤ boardCallsDepth cs * boardBasePrice n (boardCallsMaxTime cs)
    | .nil => by simp [boardCallsBasePathPrice, boardCallsDepth]
    | .cons _ ch rest => by
      have h1 := boardBasePathPrice_le_depth_mul n ch
      have h2 := boardCallsBasePathPrice_le_depth_mul n rest
      have hmono : ∀ a b, a ≤ b → boardBasePrice n a ≤ boardBasePrice n b := by
        intro a b hab
        unfold boardBasePrice
        apply Nat.add_le_add_left
        exact ceilSqrt_mono (Nat.mul_le_mul hab (ceilLog2_mono (by omega)))
      simp only [boardCallsBasePathPrice, boardCallsDepth, boardCallsMaxTime]
      have hl : boardBasePathPrice n ch ≤
          max (boardDepth ch) (boardCallsDepth rest) *
          boardBasePrice n (max (boardMaxTime ch) (boardCallsMaxTime rest)) :=
        Nat.le_trans h1 (Nat.mul_le_mul (Nat.le_max_left _ _) (hmono _ _ (Nat.le_max_left _ _)))
      have hr : boardCallsBasePathPrice n rest ≤
          max (boardDepth ch) (boardCallsDepth rest) *
          boardBasePrice n (max (boardMaxTime ch) (boardCallsMaxTime rest)) :=
        Nat.le_trans h2 (Nat.mul_le_mul (Nat.le_max_right _ _) (hmono _ _ (Nat.le_max_right _ _)))
      exact Nat.max_le.mpr ⟨hl, hr⟩
end

theorem boardMaxTime_pos_of_valid {v : BoardAct} (hval : ValidBoardAct v) : 1 ≤ boardMaxTime v := by
  cases v with
  | mk _ _ t _ calls =>
    rcases hval with ⟨ht, _, _⟩
    simp only [boardMaxTime]
    exact Nat.le_trans ht (Nat.le_max_left _ _)

theorem ceilSqrt_t_log_le_succ {t : Nat} (ht : 1 ≤ t) :
    ceilSqrt (t * ceilLog2 (t + 2)) ≤ t + 1 := by
  rw [ceilSqrt_le_iff]
  have hlog := ceilLog2_add_two_le t ht
  exact Nat.le_trans (Nat.mul_le_mul_left t hlog) (Nat.mul_le_mul_right (t + 1) (Nat.le_succ t))

theorem thm_williams_board_composition_and_wide_message :
    (∀ (evalNode : Nat → List Bool → List Bool → Bool) (n : Nat) (v : BoardAct) (rem : Nat),
      ValidBoardAct v →
      (boardPathPrice n v ≤ rem →
        simBoard evalNode n v rem = some (evalBoard evalNode v, rem, boardPathPrice n v)) ∧
      (rem < boardPathPrice n v → simBoard evalNode n v rem = none) ∧
      boardPathPrice n v ≤ boardBasePathPrice n v + boardDepth v * boardMaxInterface v) ∧
    (∀ (n k c0 a C : Nat) (v : BoardAct),
      ValidBoardAct v → v.inQuery = [] →
      boardDepth v ≤ k →
      (boardMaxTime v) ^ k ≤ C ^ k * boardTotalTime v →
      c0 * n ^ a ≤ boardPathPrice n v →
      2 * k * (1 + ceilLog2 (n + 2)) ≤ c0 * n ^ a →
      boardMaxInterface v + 1 ≤ boardMaxTime v ∧
      c0 ^ k * n ^ (a * k) ≤ (4 * k * C) ^ k * boardTotalTime v ∧
      (∀ K, K < a * k → boardTotalTime v ≤ n ^ K →
        c0 ^ k * n ^ (a * k - K) ≤ (4 * k * C) ^ k)) ∧
    (∀ (n k c0 a C : Nat) (v : BoardAct),
      ValidBoardAct v →
      boardDepth v ≤ k →
      (boardMaxTime v) ^ k ≤ C ^ k * boardTotalTime v →
      c0 * n ^ a ≤ boardPathPrice n v →
      2 * k * (1 + ceilLog2 (n + 2) + boardMaxInterface v) ≤ c0 * n ^ a →
      c0 ^ (2 * k) * n ^ (2 * a * k) ≤
        (16 * k * k * ceilLog2 (boardMaxTime v + 2) * C) ^ k * boardTotalTime v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro evalNode n v rem hval
    have hs := simBoard_spec evalNode n v rem hval
    exact ⟨hs.1, hs.2, boardPathPrice_le_base_add_depth_msg n v⟩
  · intro n k c0 a C v hval hroot hdep hbal hR hdom
    have hq_lt := valid_root_maxInterface_lt_maxTime v hval hroot
    have htpos := boardMaxTime_pos_of_valid hval
    have hcs := ceilSqrt_t_log_le_succ htpos
    have hpp1 := boardPathPrice_le_base_add_depth_msg n v
    have hpp2 := boardBasePathPrice_le_depth_mul n v
    have hpp : boardPathPrice n v ≤
        k * (1 + ceilLog2 (n + 2) + 2 * boardMaxTime v) := by
      have h1 : boardPathPrice n v ≤
          boardDepth v * (boardBasePrice n (boardMaxTime v) + boardMaxInterface v) := by
        rw [Nat.mul_add]; exact Nat.le_trans hpp1 (Nat.add_le_add_right hpp2 _)
      have h2 : boardBasePrice n (boardMaxTime v) + boardMaxInterface v ≤
          1 + ceilLog2 (n + 2) + 2 * boardMaxTime v := by
        unfold boardBasePrice; omega
      exact Nat.le_trans h1 (Nat.mul_le_mul hdep h2)
    have hlin : c0 * n ^ a ≤ 4 * k * boardMaxTime v := by
      have h1 : c0 * n ^ a ≤ k * (1 + ceilLog2 (n + 2)) + k * (2 * boardMaxTime v) := by
        have := Nat.le_trans hR hpp
        rw [Nat.mul_add] at this
        exact this
      have h2 : 2 * (c0 * n ^ a) ≤ 2 * k * (1 + ceilLog2 (n + 2)) + 4 * k * boardMaxTime v := by
        have heq : 2 * (k * (1 + ceilLog2 (n + 2)) + k * (2 * boardMaxTime v)) =
            2 * k * (1 + ceilLog2 (n + 2)) + 4 * k * boardMaxTime v := by
          rw [Nat.mul_add, ← Nat.mul_assoc 2 k, ← Nat.mul_assoc 2 k]
          congr 1
          calc
            2 * k * (2 * boardMaxTime v) = (2 * 2) * k * boardMaxTime v := by ac_rfl
            _ = 4 * k * boardMaxTime v := rfl
        rw [← heq]
        exact Nat.mul_le_mul_left 2 h1
      omega
    have hpow : c0 ^ k * n ^ (a * k) ≤ (4 * k * C) ^ k * boardTotalTime v := by
      calc
        c0 ^ k * n ^ (a * k) = (c0 * n ^ a) ^ k := by rw [Nat.mul_pow, Nat.pow_mul]
        _ ≤ (4 * k * boardMaxTime v) ^ k := pow_le_pow_of_le_left_nat hlin k
        _ = (4 * k) ^ k * (boardMaxTime v) ^ k := Nat.mul_pow (4 * k) (boardMaxTime v) k
        _ ≤ (4 * k) ^ k * (C ^ k * boardTotalTime v) := Nat.mul_le_mul_left _ hbal
        _ = (4 * k * C) ^ k * boardTotalTime v := by rw [Nat.mul_pow (4 * k) C k, Nat.mul_assoc]
    refine ⟨hq_lt, hpow, ?_⟩
    intro K hK hT
    by_cases hn0 : n = 0
    · subst hn0
      have hsub : 0 < a * k - K := by omega
      have hz : 0 ^ (a * k - K) = 0 := Nat.zero_pow hsub
      rw [hz, Nat.mul_zero]; exact Nat.zero_le _
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hpowK : 0 < n ^ K := Nat.pow_pos hnpos
      have hcomb : c0 ^ k * n ^ (a * k - K) * n ^ K ≤ (4 * k * C) ^ k * n ^ K := by
        have hsplit : n ^ (a * k - K) * n ^ K = n ^ (a * k) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [Nat.mul_assoc, hsplit]
        exact Nat.le_trans hpow (Nat.mul_le_mul_left _ hT)
      exact Nat.le_of_mul_le_mul_right hcomb hpowK
  · intro n k c0 a C v hval hdep hbal hR hdom
    have htpos := boardMaxTime_pos_of_valid hval
    have hlogpos : 1 ≤ ceilLog2 (boardMaxTime v + 2) := ceilLog2_pos (by omega)
    have hprodpos : 1 ≤ boardMaxTime v * ceilLog2 (boardMaxTime v + 2) :=
      Nat.mul_pos htpos hlogpos
    have hpp1 := boardPathPrice_le_base_add_depth_msg n v
    have hpp2 := boardBasePathPrice_le_depth_mul n v
    have hpp : boardPathPrice n v ≤
        k * (1 + ceilLog2 (n + 2) + boardMaxInterface v) +
        k * ceilSqrt (boardMaxTime v * ceilLog2 (boardMaxTime v + 2)) := by
      have h1 : boardPathPrice n v ≤
          boardDepth v * (boardBasePrice n (boardMaxTime v) + boardMaxInterface v) := by
        rw [Nat.mul_add]; exact Nat.le_trans hpp1 (Nat.add_le_add_right hpp2 _)
      have h2 : boardBasePrice n (boardMaxTime v) + boardMaxInterface v =
          (1 + ceilLog2 (n + 2) + boardMaxInterface v) +
          ceilSqrt (boardMaxTime v * ceilLog2 (boardMaxTime v + 2)) := by
        unfold boardBasePrice; omega
      rw [h2] at h1
      have h3 := Nat.le_trans h1 (Nat.mul_le_mul_right _ hdep)
      rw [Nat.mul_add] at h3
      exact h3
    have hlin : c0 * n ^ a ≤ 2 * k * ceilSqrt (boardMaxTime v * ceilLog2 (boardMaxTime v + 2)) := by
      have h1 := Nat.le_trans hR hpp
      have h2 : 2 * (c0 * n ^ a) ≤
          2 * k * (1 + ceilLog2 (n + 2) + boardMaxInterface v) +
          2 * k * ceilSqrt (boardMaxTime v * ceilLog2 (boardMaxTime v + 2)) := by
        have heq : 2 * (k * (1 + ceilLog2 (n + 2) + boardMaxInterface v) +
            k * ceilSqrt (boardMaxTime v * ceilLog2 (boardMaxTime v + 2))) =
            2 * k * (1 + ceilLog2 (n + 2) + boardMaxInterface v) +
            2 * k * ceilSqrt (boardMaxTime v * ceilLog2 (boardMaxTime v + 2)) := by
          rw [Nat.mul_add, Nat.mul_assoc 2 k, Nat.mul_assoc 2 k]
        rw [← heq]
        exact Nat.mul_le_mul_left 2 h1
      omega
    let L := ceilLog2 (boardMaxTime v + 2)
    have hsq : (c0 * n ^ a) ^ 2 ≤ 16 * k * k * L * boardMaxTime v := by
      have hs1 : (c0 * n ^ a) ^ 2 ≤ (2 * k * ceilSqrt (boardMaxTime v * L)) ^ 2 :=
        pow_le_pow_of_le_left_nat hlin 2
      have hcs4 := ceilSqrt_sq_le_four_mul hprodpos
      have hs2 : (2 * k * ceilSqrt (boardMaxTime v * L)) ^ 2 =
          (4 * k * k) * (ceilSqrt (boardMaxTime v * L) * ceilSqrt (boardMaxTime v * L)) := by
        rw [Nat.pow_two]
        calc
          2 * k * ceilSqrt (boardMaxTime v * L) * (2 * k * ceilSqrt (boardMaxTime v * L))
              = (2 * 2) * k * k * (ceilSqrt (boardMaxTime v * L) * ceilSqrt (boardMaxTime v * L)) := by ac_rfl
          _ = (4 * k * k) * (ceilSqrt (boardMaxTime v * L) * ceilSqrt (boardMaxTime v * L)) := rfl
      have hs3 : (4 * k * k) * (4 * (boardMaxTime v * L)) = 16 * k * k * L * boardMaxTime v := by
        calc
          (4 * k * k) * (4 * (boardMaxTime v * L)) = (4 * 4) * k * k * L * boardMaxTime v := by ac_rfl
          _ = 16 * k * k * L * boardMaxTime v := rfl
      rw [hs2] at hs1
      exact Nat.le_trans hs1 (by rw [← hs3]; exact Nat.mul_le_mul_left _ hcs4)
    calc
      c0 ^ (2 * k) * n ^ (2 * a * k)
          = ((c0 * n ^ a) ^ 2) ^ k := by
            rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
            congr 1; congr 1; ac_rfl
      _ ≤ (16 * k * k * L * boardMaxTime v) ^ k := pow_le_pow_of_le_left_nat hsq k
      _ = (16 * k * k * L) ^ k * (boardMaxTime v) ^ k := Nat.mul_pow _ _ k
      _ ≤ (16 * k * k * L) ^ k * (C ^ k * boardTotalTime v) := Nat.mul_le_mul_left _ hbal
      _ = (16 * k * k * L * C) ^ k * boardTotalTime v := by rw [Nat.mul_pow _ C k, ← Nat.mul_assoc]

end PossibleWorldsPathAndEntropy

#print axioms PossibleWorldsPathAndEntropy.thm_triangular_rectangle_three_halves
#print axioms PossibleWorldsPathAndEntropy.thm_doubled_graph_thinning_and_tightness
#print axioms PossibleWorldsPathAndEntropy.thm_path_calculus_monoid_and_lambda
#print axioms PossibleWorldsPathAndEntropy.thm_bayesian_cylinder_and_total_correlation
#print axioms PossibleWorldsPathAndEntropy.thm_distance_weighted_tree_reconciliation
#print axioms PossibleWorldsPathAndEntropy.thm_williams_board_composition_and_wide_message
