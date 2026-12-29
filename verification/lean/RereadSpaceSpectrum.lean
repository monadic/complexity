/-
  RereadSpaceSpectrum.lean
  ========================
  Pure Lean 4.37.1 (zero Mathlib, zero `import`s, zero `sorry`, zero `admit`,
  zero `axiom`, zero `unsafe`, zero `partial`, zero `opaque`, zero `native_decide`,
  standard axioms only!) formal parametric mechanization of Breakthrough Strike 3
  (`ag/65C`: Contiguous-Frontier Online Zero-Tape Simulator, 2-Pass Canonical
  Mistake-List Uniqueness, & Multi-Frontier First-Blank Conservation Law):

    1. **`contiguous_frontier_exact`** (`ag/65C` Lemma 1.1):
       For ANY 1D head-move sequence `d : Nat → Int` with `|d t| ≤ 1` starting at
       `headPos d 0 = 0`, with running interval endpoints
       `L(t) = min_{u ≤ t} pos(u)` and `R(t) = max_{u ≤ t} pos(u)`:
       - Exact interval-visit equivalence for ALL `t : Nat` and ALL `c : Int`:
           `(L(t) ≤ c ∧ c ≤ R(t)) ↔ ∃ u, u ≤ t ∧ headPos d u = c`
       - Plus exact fresh-vs-old arrival characterizations (`fresh_arrival_iff_unvisited`,
         `old_arrival_iff_strictly_earlier`).

    2. **`first_blank_conservation_exact`** (`ag/65C` Theorem Z3-2B Conservation Law):
       For ANY unit-step 1D head trajectory `d : Nat → Int` and ALL `t : Nat`:
       - Exact equality between direct history-based unvisited count `firstVisitCount d t`
         (`∀ s ≤ u, pos s ≠ pos (u+1)`) and frontier-based `firstBlankCount d t`,
       - Exact non-renewable first-blank identity:
           `firstBlankCount d t = (rightFrontier d t - leftFrontier d t).toNat`
         and `firstBlankCount d t + 1 = physicalSpan d t` (`E_f(t) + 1 = S_phys(t)`),
         plus multi-tape conservation summing across all `p` work tapes.

    3. **`zero_tape_watch_cell_exact`** (`ag/65C` Theorem Z3-1 Watch-Cell Primitive):
       For ANY tape alphabet `Γ` with blank `b : Γ`, ANY `(pos, writeSym)` update
       stream, ALL `t : Nat`, and ALL `c : Int`:
       - The 1-register zero-tape forward watch-cell scan `watchCell b pos writeSym c t`
         equals the exact full-tape array value `fullTape b pos writeSym t c`.

    4. **`online_zero_tape_sim_exact`** (`ag/65C` Flagship Theorem Z3-1 Kernel Proof):
       For ANY deterministic `p`-tape machine `(Q, Γ, blank, δ)` with unit head moves
       and ANY deterministic causal observer `(S_obs, init_obs, pred_obs, upd_obs)`:
       - `onlineZeroTapeRun M O t` (storing ZERO tape functions `Int → Γ`, recovering
         every old arrival via the non-recursive watch-cell scan over `0 .. t - 1`)
         has the EXACT SAME `(q, pos, L, R, cur, s_obs)`, exact cumulative `Eo`, and
         exact chronological mistake list `L*` as `fullRun M O t`, AND every cell's
         watch-cell reconstruction matches `(fullRun M O t).tape i c` for ALL `t, i, c`.

    5. **`canonical_mistake_list_unique`** (`ag/65C` Theorem Z3-1 2-Pass Verifier):
       Formalizes the purely zero-tape 2-pass verifier predicate `ValidMistakeList M O T L`
       and bundles completeness (`ValidMistakeList M O T (fullRun M O T).mistakes`),
       exact characterization (`ValidMistakeList M O T L → L = (fullRun M O T).mistakes`),
       and pairwise uniqueness (`ValidMistakeList M O T L1 → ValidMistakeList M O T L2 → L1 = L2`).

    6. **`multi_frontier_stars_and_bars_exact`** (`ag/65C` Theorem Z3-2B Combinatorics):
       For ALL `p : Nat` and ALL `E : Nat` via grounded duplicate-free enumerations
       `enumShiftInv p E` / `enumCoordAware p E` and a pure-`Nat` stars-and-bars convolution:
       - `NoDup (enumShiftInv p E)`, exact membership `ValidShiftInvConfig p E`, and
           `(enumShiftInv p E).length = shiftInvCount p E = natChoose (E + 2 * p) (2 * p)`,
       - `NoDup (enumCoordAware p E)`, exact membership `ValidCoordAwareConfig p E`, and
           `(enumCoordAware p E).length = coordAwareCount p E ≤ 2 ^ p * natChoose (E + 3 * p) (3 * p)`,
       - Exact trajectory-to-configuration bridge from Section 2 (`sumFin (firstBlankCount) ≤ E`).
-/

namespace RereadSpaceSpectrum

-- ============================================================================
-- Section 1: Contiguous-Frontier Invariant (`contiguous_frontier_exact`)
-- ============================================================================

def UnitMoves (d : Nat → Int) : Prop :=
  ∀ t : Nat, -1 ≤ d t ∧ d t ≤ 1

def headPos (d : Nat → Int) : Nat → Int
  | 0 => 0
  | t + 1 => headPos d t + d t

def leftFrontier (d : Nat → Int) : Nat → Int
  | 0 => 0
  | t + 1 => min (leftFrontier d t) (headPos d (t + 1))

def rightFrontier (d : Nat → Int) : Nat → Int
  | 0 => 0
  | t + 1 => max (rightFrontier d t) (headPos d (t + 1))

theorem headPos_in_frontier (d : Nat → Int) (t : Nat) :
    leftFrontier d t ≤ headPos d t ∧ headPos d t ≤ rightFrontier d t := by
  cases t with
  | zero =>
    simp [headPos, leftFrontier, rightFrontier]
  | succ t =>
    simp only [leftFrontier, rightFrontier]
    omega

theorem zero_in_frontier (d : Nat → Int) (t : Nat) :
    leftFrontier d t ≤ 0 ∧ 0 ≤ rightFrontier d t := by
  induction t with
  | zero =>
    simp [leftFrontier, rightFrontier]
  | succ t ih =>
    simp only [leftFrontier, rightFrontier]
    omega

theorem leftFrontier_antitone (d : Nat → Int) (t : Nat) :
    leftFrontier d (t + 1) ≤ leftFrontier d t := by
  simp only [leftFrontier]
  omega

theorem rightFrontier_monotone (d : Nat → Int) (t : Nat) :
    rightFrontier d t ≤ rightFrontier d (t + 1) := by
  simp only [rightFrontier]
  omega

/-- Flagship Theorem 1 (`ag/65C` Lemma 1.1): For ANY unit-step 1D head trajectory
    starting at `0`, the visited cell set `{pos(0), ..., pos(t)}` is ALWAYS the
    exact contiguous integer interval `[L(t), R(t)]`. -/
theorem contiguous_frontier_exact (d : Nat → Int) (hd : UnitMoves d) (t : Nat) (c : Int) :
    (leftFrontier d t ≤ c ∧ c ≤ rightFrontier d t) ↔
      ∃ u : Nat, u ≤ t ∧ headPos d u = c := by
  induction t with
  | zero =>
    constructor
    · intro h
      refine ⟨0, Nat.le_refl 0, ?_⟩
      simp only [leftFrontier, rightFrontier] at h
      simp only [headPos]
      omega
    · rintro ⟨u, hu, hpos⟩
      have hu0 : u = 0 := Nat.le_zero.mp hu
      subst hu0
      simp only [headPos] at hpos
      simp only [leftFrontier, rightFrontier]
      omega
  | succ t ih =>
    have hcur := headPos_in_frontier d t
    have hstep := hd t
    constructor
    · intro h
      simp only [leftFrontier, rightFrontier, headPos] at h
      by_cases hEq : headPos d t + d t = c
      · exact ⟨t + 1, Nat.le_refl (t + 1), by simp [headPos, hEq]⟩
      · have hInPrev : leftFrontier d t ≤ c ∧ c ≤ rightFrontier d t := by omega
        rcases ih.mp hInPrev with ⟨u, hu, hpos⟩
        exact ⟨u, Nat.le_trans hu (Nat.le_succ t), hpos⟩
    · rintro ⟨u, hu, hpos⟩
      simp only [leftFrontier, rightFrontier]
      by_cases hLast : u = t + 1
      · subst hLast
        omega
      · have huLe : u ≤ t := by omega
        have hInPrev := ih.mpr ⟨u, huLe, hpos⟩
        omega

theorem fresh_arrival_iff_unvisited (d : Nat → Int) (hd : UnitMoves d) (t : Nat) :
    (headPos d (t + 1) < leftFrontier d t ∨ rightFrontier d t < headPos d (t + 1)) ↔
      ∀ u : Nat, u ≤ t → headPos d u ≠ headPos d (t + 1) := by
  have hcf := contiguous_frontier_exact d hd t (headPos d (t + 1))
  constructor
  · intro hfresh u hu heq
    have hin : leftFrontier d t ≤ headPos d (t + 1) ∧ headPos d (t + 1) ≤ rightFrontier d t :=
      hcf.mpr ⟨u, hu, heq⟩
    omega
  · intro hunvis
    by_cases hin : leftFrontier d t ≤ headPos d (t + 1) ∧ headPos d (t + 1) ≤ rightFrontier d t
    · rcases hcf.mp hin with ⟨u, hu, hpos⟩
      exact False.elim (hunvis u hu hpos)
    · omega

theorem old_arrival_iff_strictly_earlier (d : Nat → Int) (hd : UnitMoves d) (t : Nat)
    (hmove : d t ≠ 0) :
    (leftFrontier d t ≤ headPos d (t + 1) ∧ headPos d (t + 1) ≤ rightFrontier d t) ↔
      ∃ u : Nat, u < t ∧ headPos d u = headPos d (t + 1) := by
  have hcf := contiguous_frontier_exact d hd t (headPos d (t + 1))
  constructor
  · intro hin
    rcases hcf.mp hin with ⟨u, hu, hpos⟩
    have hne : u ≠ t := by
      intro heq
      subst heq
      simp only [headPos] at hpos
      omega
    exact ⟨u, by omega, hpos⟩
  · rintro ⟨u, hu, hpos⟩
    exact hcf.mpr ⟨u, Nat.le_of_lt hu, hpos⟩

-- ============================================================================
-- Section 2: First-Blank Non-Renewability & Conservation (`first_blank_conservation_exact`)
-- ============================================================================

def isFreshStep (d : Nat → Int) (u : Nat) : Bool :=
  decide (headPos d (u + 1) < leftFrontier d u ∨ rightFrontier d u < headPos d (u + 1))

def firstBlankCount (d : Nat → Int) : Nat → Nat
  | 0 => 0
  | t + 1 => firstBlankCount d t + if isFreshStep d t then 1 else 0

/-- Direct history-scan visit test over `0 .. u` (makes zero use of `L`/`R`). -/
def hasVisitedUpTo (d : Nat → Int) : Nat → Int → Bool
  | 0, c => decide (headPos d 0 = c)
  | u + 1, c => hasVisitedUpTo d u c || decide (headPos d (u + 1) = c)

/-- Direct history-based first-visit predicate (`∀ s ≤ u, headPos d s ≠ headPos d (u + 1)`). -/
def isFirstVisitStep (d : Nat → Int) (u : Nat) : Bool :=
  !(hasVisitedUpTo d u (headPos d (u + 1)))

def firstVisitCount (d : Nat → Int) : Nat → Nat
  | 0 => 0
  | t + 1 => firstVisitCount d t + if isFirstVisitStep d t then 1 else 0

theorem hasVisitedUpTo_eq_true_iff (d : Nat → Int) (u : Nat) (c : Int) :
    hasVisitedUpTo d u c = true ↔ ∃ s : Nat, s ≤ u ∧ headPos d s = c := by
  induction u with
  | zero =>
    simp only [hasVisitedUpTo, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨0, Nat.le_refl 0, h⟩
    · rintro ⟨s, hs, heq⟩
      have hs0 : s = 0 := Nat.le_zero.mp hs
      subst hs0; exact heq
  | succ u ih =>
    simp only [hasVisitedUpTo, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨s, hs, heq⟩ | heq)
      · exact ⟨s, Nat.le_trans hs (Nat.le_succ u), heq⟩
      · exact ⟨u + 1, Nat.le_refl (u + 1), heq⟩
    · rintro ⟨s, hs, heq⟩
      by_cases hlast : s = u + 1
      · subst hlast; exact Or.inr heq
      · exact Or.inl ⟨s, by omega, heq⟩

theorem isFirstVisitStep_eq_true_iff (d : Nat → Int) (u : Nat) :
    isFirstVisitStep d u = true ↔
      ∀ s : Nat, s ≤ u → headPos d s ≠ headPos d (u + 1) := by
  simp only [isFirstVisitStep, Bool.not_eq_true']
  constructor
  · intro hf s hs heq
    have ht : hasVisitedUpTo d u (headPos d (u + 1)) = true :=
      (hasVisitedUpTo_eq_true_iff d u (headPos d (u + 1))).mpr ⟨s, hs, heq⟩
    rw [hf] at ht
    cases ht
  · intro hunvis
    cases h : hasVisitedUpTo d u (headPos d (u + 1)) with
    | false => rfl
    | true =>
      rcases (hasVisitedUpTo_eq_true_iff d u (headPos d (u + 1))).mp h with ⟨s, hs, heq⟩
      exact False.elim (hunvis s hs heq)

theorem isFirstVisitStep_eq_isFreshStep (d : Nat → Int) (hd : UnitMoves d) (u : Nat) :
    isFirstVisitStep d u = isFreshStep d u := by
  have h1 := isFirstVisitStep_eq_true_iff d u
  have h2 := fresh_arrival_iff_unvisited d hd u
  cases hv : isFirstVisitStep d u with
  | true =>
    have hunvis : ∀ s : Nat, s ≤ u → headPos d s ≠ headPos d (u + 1) := h1.mp hv
    have hfr := h2.mpr hunvis
    simp only [isFreshStep]
    exact (decide_eq_true hfr).symm
  | false =>
    cases hf : isFreshStep d u with
    | false => rfl
    | true =>
      simp only [isFreshStep, decide_eq_true_eq] at hf
      have hv' : isFirstVisitStep d u = true := h1.mpr (h2.mp hf)
      rw [hv] at hv'
      cases hv'

def physicalSpan (d : Nat → Int) (t : Nat) : Nat :=
  (rightFrontier d t - leftFrontier d t + 1).toNat

/-- Flagship Theorem 2 (`ag/65C` Theorem Z3-2B Exact First-Blank Conservation):
    For ANY unit-step 1D head trajectory `d` and ALL `t : Nat`, the direct
    history-based virgin-visit count `firstVisitCount d t` equals the frontier-based
    `firstBlankCount d t`, which equals `(R(t) - L(t)).toNat`, equivalently
    `E_f(t) + 1 = S_phys(t)` and `E_f(t) ≤ t`. -/
theorem first_blank_conservation_exact (d : Nat → Int) (hd : UnitMoves d) (t : Nat) :
    firstBlankCount d t = (rightFrontier d t - leftFrontier d t).toNat ∧
    firstBlankCount d t + 1 = physicalSpan d t ∧
    firstBlankCount d t ≤ t ∧
    firstVisitCount d t = firstBlankCount d t := by
  have hmain : firstBlankCount d t = (rightFrontier d t - leftFrontier d t).toNat := by
    induction t with
    | zero =>
      simp [firstBlankCount, leftFrontier, rightFrontier]
    | succ t ih =>
      have hcur := headPos_in_frontier d t
      have hstep := hd t
      simp only [firstBlankCount, isFreshStep, leftFrontier, rightFrontier, headPos]
      rw [ih]
      by_cases hf : headPos d t + d t < leftFrontier d t ∨ rightFrontier d t < headPos d t + d t
      · simp [hf]
        omega
      · simp [hf]
        omega
  have hle : ∀ n : Nat, firstBlankCount d n ≤ n := by
    intro n
    induction n with
    | zero => simp [firstBlankCount]
    | succ n ih =>
      simp only [firstBlankCount]
      cases isFreshStep d n <;> simp <;> omega
  have hhist : ∀ n : Nat, firstVisitCount d n = firstBlankCount d n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [firstVisitCount, firstBlankCount, ih, isFirstVisitStep_eq_isFreshStep d hd n]
  have hord := headPos_in_frontier d t
  refine ⟨hmain, ?_, hle t, hhist t⟩
  simp only [physicalSpan]
  omega

def sumFin {p : Nat} (f : Fin p → Nat) : Nat :=
  match p with
  | 0 => 0
  | p' + 1 => sumFin (fun i : Fin p' => f i.castSucc) + f ⟨p', Nat.lt_succ_self p'⟩

theorem multi_tape_first_blank_conservation {p : Nat} (D : Fin p → Nat → Int)
    (hD : ∀ i, UnitMoves (D i)) (t : Nat) :
    sumFin (fun i => firstBlankCount (D i) t) + p =
      sumFin (fun i => physicalSpan (D i) t) := by
  induction p with
  | zero =>
    simp [sumFin]
  | succ p' ih =>
    simp only [sumFin]
    have hprev := ih (fun i => D i.castSucc) (fun i => hD i.castSucc)
    have hlast := (first_blank_conservation_exact (D ⟨p', Nat.lt_succ_self p'⟩)
      (hD ⟨p', Nat.lt_succ_self p'⟩) t).2.1
    omega

-- ============================================================================
-- Section 3: Zero-Tape 1-Register Watch-Cell Scan (`zero_tape_watch_cell_exact`)
-- ============================================================================

def fullTape {Γ : Type u} (blank : Γ) (pos : Nat → Int) (writeSym : Nat → Γ) :
    Nat → Int → Γ
  | 0, _ => blank
  | t + 1, c => if pos t = c then writeSym t else fullTape blank pos writeSym t c

/-- Forward iterative 1-register watch-cell scan over steps `u, u+1, ..., u+n-1`:
    maintains ONLY a single symbol `w : Γ` (zero tape array `Int → Γ`). -/
def watchCellAux {Γ : Type u} (pos : Nat → Int) (writeSym : Nat → Γ) (c : Int) :
    Nat → Nat → Γ → Γ
  | _, 0, w => w
  | u, n + 1, w =>
      let w' := if pos u = c then writeSym u else w
      watchCellAux pos writeSym c (u + 1) n w'

def watchCell {Γ : Type u} (blank : Γ) (pos : Nat → Int) (writeSym : Nat → Γ)
    (c : Int) (t : Nat) : Γ :=
  watchCellAux pos writeSym c 0 t blank

theorem watchCellAux_add {Γ : Type u} (pos : Nat → Int) (writeSym : Nat → Γ)
    (c : Int) (u m n : Nat) (w : Γ) :
    watchCellAux pos writeSym c u (m + n) w =
      watchCellAux pos writeSym c (u + m) n (watchCellAux pos writeSym c u m w) := by
  induction m generalizing u w with
  | zero =>
    simp [watchCellAux]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [watchCellAux]
    rw [ih (u + 1) (if pos u = c then writeSym u else w)]
    rw [Nat.succ_add, ← Nat.add_succ]

/-- Flagship Theorem 3 (`ag/65C` Theorem Z3-1 Watch-Cell Equivalence):
    For ANY alphabet `Γ`, blank `b : Γ`, write stream `(pos, writeSym)`,
    time `t`, and cell `c : Int`, the 1-register zero-tape watch-cell scan
    equals the full-tape array value `fullTape b pos writeSym t c`. -/
theorem zero_tape_watch_cell_exact {Γ : Type u} (blank : Γ)
    (pos : Nat → Int) (writeSym : Nat → Γ) (t : Nat) (c : Int) :
    watchCell blank pos writeSym c t = fullTape blank pos writeSym t c := by
  induction t with
  | zero =>
    simp [watchCell, watchCellAux, fullTape]
  | succ t ih =>
    simp only [watchCell, fullTape]
    rw [watchCellAux_add pos writeSym c 0 t 1 blank]
    simp only [Nat.zero_add, watchCellAux]
    rw [← ih]
    rfl

theorem fullTape_unvisited_eq_blank {Γ : Type u} (blank : Γ)
    (pos : Nat → Int) (writeSym : Nat → Γ) (t : Nat) (c : Int)
    (hunvis : ∀ u : Nat, u < t → pos u ≠ c) :
    fullTape blank pos writeSym t c = blank := by
  induction t with
  | zero =>
    rfl
  | succ t ih =>
    simp only [fullTape]
    have hne : pos t ≠ c := hunvis t (Nat.lt_succ_self t)
    simp only [hne, ↓reduceIte]
    exact ih (fun u hu => hunvis u (Nat.lt_trans hu (Nat.lt_succ_self t)))

-- ============================================================================
-- Section 4: Online Zero-Tape Simulator (`online_zero_tape_sim_exact`, Thm Z3-1)
-- ============================================================================

structure Mistake (p : Nat) (Γ : Type) where
  step : Nat
  tape : Fin p
  sym : Γ

def keyLt {p : Nat} (t1 : Nat) (i1 : Fin p) (t2 : Nat) (i2 : Fin p) : Prop :=
  t1 < t2 ∨ (t1 = t2 ∧ i1.val < i2.val)

def mistakeLt {p : Nat} {Γ : Type} (e1 e2 : Mistake p Γ) : Prop :=
  keyLt e1.step e1.tape e2.step e2.tape

def StrictSorted {p : Nat} {Γ : Type} : List (Mistake p Γ) → Prop
  | [] => True
  | e :: rest => (∀ x ∈ rest, mistakeLt e x) ∧ StrictSorted rest

def lookupMistake {p : Nat} {Γ : Type} : List (Mistake p Γ) → Nat → Fin p → Option Γ
  | [], _, _ => none
  | e :: rest, t, i =>
      if e.step = t ∧ e.tape = i then some e.sym else lookupMistake rest t i

theorem keyLt_asymm {p : Nat} {t1 t2 : Nat} {i1 i2 : Fin p}
    (h1 : keyLt t1 i1 t2 i2) (h2 : keyLt t2 i2 t1 i1) : False := by
  unfold keyLt at h1 h2
  omega

theorem strictSorted_append_singleton {p : Nat} {Γ : Type} (L : List (Mistake p Γ))
    (e : Mistake p Γ) (hS : StrictSorted L) (hLt : ∀ x ∈ L, mistakeLt x e) :
    StrictSorted (L ++ [e]) := by
  induction L with
  | nil =>
    simp [StrictSorted]
  | cons a rest ih =>
    rcases hS with ⟨hHead, hRest⟩
    refine ⟨?_, ih hRest (fun x hx => hLt x (List.mem_cons_of_mem a hx))⟩
    intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact hHead x hx1
    · have hxe : x = e := by simpa using hx2
      subst hxe
      exact hLt a (List.mem_cons_self ..)

theorem lookupMistake_eq_some_mem {p : Nat} {Γ : Type} (L : List (Mistake p Γ))
    (t : Nat) (i : Fin p) (a : Γ) (h : lookupMistake L t i = some a) :
    Mistake.mk t i a ∈ L := by
  induction L with
  | nil =>
    simp [lookupMistake] at h
  | cons e rest ih =>
    simp only [lookupMistake] at h
    by_cases hk : e.step = t ∧ e.tape = i
    · simp only [hk] at h
      have hsym : e.sym = a := Option.some.inj h
      cases e with
      | mk s tp sy =>
        simp only at hk hsym
        rcases hk with ⟨rfl, rfl⟩
        subst hsym
        exact List.mem_cons_self ..
    · simp only [hk] at h
      exact List.mem_cons_of_mem e (ih h)

theorem lookupMistake_none_of_forall_ne {p : Nat} {Γ : Type} (L : List (Mistake p Γ))
    (t : Nat) (i : Fin p) (h : ∀ x ∈ L, ¬(x.step = t ∧ x.tape = i)) :
    lookupMistake L t i = none := by
  induction L with
  | nil => rfl
  | cons e rest ih =>
    simp only [lookupMistake]
    have hne := h e (List.mem_cons_self ..)
    simp only [hne, ↓reduceIte]
    exact ih (fun x hx => h x (List.mem_cons_of_mem e hx))

theorem lookupMistake_append_of_lt {p : Nat} {Γ : Type} (L : List (Mistake p Γ))
    (e : Mistake p Γ) (t : Nat) (i : Fin p)
    (hne : ¬(e.step = t ∧ e.tape = i)) :
    lookupMistake (L ++ [e]) t i = lookupMistake L t i := by
  induction L with
  | nil =>
    simp [lookupMistake, hne]
  | cons a rest ih =>
    simp only [List.cons_append, lookupMistake]
    by_cases hk : a.step = t ∧ a.tape = i
    · simp [hk]
    · simp [hk, ih]

theorem lookupMistake_append_self {p : Nat} {Γ : Type} (L : List (Mistake p Γ))
    (e : Mistake p Γ) (habs : ∀ x ∈ L, ¬(x.step = e.step ∧ x.tape = e.tape)) :
    lookupMistake (L ++ [e]) e.step e.tape = some e.sym := by
  induction L with
  | nil =>
    simp [lookupMistake]
  | cons a rest ih =>
    simp only [List.cons_append, lookupMistake]
    have hne := habs a (List.mem_cons_self ..)
    simp only [hne, ↓reduceIte]
    exact ih (fun x hx => habs x (List.mem_cons_of_mem a hx))

theorem strictSorted_eq_of_lookup_eq {p : Nat} {Γ : Type}
    (L1 L2 : List (Mistake p Γ))
    (hS1 : StrictSorted L1) (hS2 : StrictSorted L2)
    (hEq : ∀ t i, lookupMistake L1 t i = lookupMistake L2 t i) :
    L1 = L2 := by
  induction L1 generalizing L2 with
  | nil =>
    cases L2 with
    | nil => rfl
    | cons e2 r2 =>
      have h := hEq e2.step e2.tape
      simp [lookupMistake] at h
  | cons e1 r1 ih =>
    cases L2 with
    | nil =>
      have h := hEq e1.step e1.tape
      simp [lookupMistake] at h
    | cons e2 r2 =>
      rcases hS1 with ⟨hLt1, hSr1⟩
      rcases hS2 with ⟨hLt2, hSr2⟩
      have h12 : lookupMistake (e2 :: r2) e1.step e1.tape = some e1.sym := by
        rw [← hEq e1.step e1.tape]
        simp [lookupMistake]
      have h21 : lookupMistake (e1 :: r1) e2.step e2.tape = some e2.sym := by
        rw [hEq e2.step e2.tape]
        simp [lookupMistake]
      have hmem1 := lookupMistake_eq_some_mem (e2 :: r2) e1.step e1.tape e1.sym h12
      have hmem2 := lookupMistake_eq_some_mem (e1 :: r1) e2.step e2.tape e2.sym h21
      have hkey : e1.step = e2.step ∧ e1.tape = e2.tape := by
        rcases List.mem_cons.mp hmem1 with h1 | h1
        · cases h1; exact ⟨rfl, rfl⟩
        · rcases List.mem_cons.mp hmem2 with h2 | h2
          · cases h2; exact ⟨rfl, rfl⟩
          · exact False.elim (keyLt_asymm (hLt2 _ h1) (hLt1 _ h2))
      have hsym : e1.sym = e2.sym := by
        simp only [lookupMistake, hkey.1.symm, hkey.2.symm, and_self, ↓reduceIte] at h12
        exact (Option.some.inj h12).symm
      have heeq : e1 = e2 := by
        cases e1; cases e2
        simp only at hkey hsym
        rcases hkey with ⟨rfl, rfl⟩
        subst hsym
        rfl
      subst heeq
      congr 1
      apply ih r2 hSr1 hSr2
      intro t i
      by_cases hk : e1.step = t ∧ e1.tape = i
      · have hn1 : lookupMistake r1 t i = none := by
          apply lookupMistake_none_of_forall_ne
          intro x hx hxk
          have hlt := hLt1 x hx
          unfold mistakeLt keyLt at hlt
          rcases hk with ⟨rfl, rfl⟩
          rcases hxk with ⟨hxs, hxt⟩
          rw [hxs, hxt] at hlt
          omega
        have hn2 : lookupMistake r2 t i = none := by
          apply lookupMistake_none_of_forall_ne
          intro x hx hxk
          have hlt := hLt2 x hx
          unfold mistakeLt keyLt at hlt
          rcases hk with ⟨rfl, rfl⟩
          rcases hxk with ⟨hxs, hxt⟩
          rw [hxs, hxt] at hlt
          omega
        rw [hn1, hn2]
      · have h := hEq t i
        simp only [lookupMistake, hk, ↓reduceIte] at h
        exact h

structure Machine (p : Nat) (Q Γ : Type) where
  q0 : Q
  blank : Γ
  delta : Q → (Fin p → Γ) → Q × (Fin p → Γ) × (Fin p → Int)
  unit_move : ∀ q cur i, -1 ≤ (delta q cur).2.2 i ∧ (delta q cur).2.2 i ≤ 1

structure Observer (p : Nat) (Q Γ S_obs : Type) where
  init_obs : S_obs
  pred_obs : S_obs → Q → (Fin p → Γ) → (Fin p → Int) → Fin p → Γ
  upd_obs : S_obs → Q → (Fin p → Γ) → (Fin p → Int) → Fin p → Γ → S_obs

def setFin {p : Nat} {α : Type u} (f : Fin p → α) (i : Fin p) (v : α) : Fin p → α :=
  fun j => if j = i then v else f j

structure ZeroTapeState (p : Nat) (Q Γ S_obs : Type) where
  q : Q
  pos : Fin p → Int
  L : Fin p → Int
  R : Fin p → Int
  cur : Fin p → Γ
  s_obs : S_obs

structure FullState (p : Nat) (Q Γ S_obs : Type) where
  q : Q
  pos : Fin p → Int
  L : Fin p → Int
  R : Fin p → Int
  cur : Fin p → Γ
  tape : Fin p → Int → Γ
  s_obs : S_obs
  Eo : Nat
  mistakes : List (Mistake p Γ)

def FullState.toZeroTape {p : Nat} {Q Γ S_obs : Type}
    (st : FullState p Q Γ S_obs) : ZeroTapeState p Q Γ S_obs :=
  ⟨st.q, st.pos, st.L, st.R, st.cur, st.s_obs⟩

structure OnlineState (p : Nat) (Q Γ S_obs : Type) where
  zt : ZeroTapeState p Q Γ S_obs
  Eo : Nat
  mistakes : List (Mistake p Γ)

def initZeroTape {p : Nat} {Q Γ S_obs : Type}
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs) : ZeroTapeState p Q Γ S_obs :=
  ⟨M.q0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => M.blank, O.init_obs⟩

def initFullState {p : Nat} {Q Γ S_obs : Type}
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs) : FullState p Q Γ S_obs :=
  ⟨M.q0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => M.blank,
   fun _ _ => M.blank, O.init_obs, 0, []⟩

def initOnlineState {p : Nat} {Q Γ S_obs : Type}
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs) : OnlineState p Q Γ S_obs :=
  ⟨initZeroTape M O, 0, []⟩

def fullTapesLoop {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (O : Observer p Q Γ S_obs) (t : Nat) (q : Q)
    (w : Fin p → Γ) (d pos' L R : Fin p → Int) (tape' : Fin p → Int → Γ) :
    (k : Nat) → k ≤ p → S_obs → Nat → List (Mistake p Γ) →
      S_obs × Nat × List (Mistake p Γ)
  | 0, _, s_obs, Eo, L_star => (s_obs, Eo, L_star)
  | k + 1, hk, s_obs, Eo, L_star =>
      let (s1, Eo1, L1) :=
        fullTapesLoop O t q w d pos' L R tape' k (Nat.le_of_succ_le hk) s_obs Eo L_star
      let i : Fin p := ⟨k, hk⟩
      let a := tape' i (pos' i)
      if d i = 0 then
        (s1, Eo1, L1)
      else if pos' i < L i ∨ R i < pos' i then
        (O.upd_obs s1 q w d i a, Eo1, L1)
      else
        let pred := O.pred_obs s1 q w d i
        let s2 := O.upd_obs s1 q w d i a
        if a = pred then
          (s2, Eo1, L1)
        else
          (s2, Eo1 + 1, L1 ++ [⟨t, i, a⟩])

def fullStep {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs) (t : Nat)
    (st : FullState p Q Γ S_obs) : FullState p Q Γ S_obs :=
  let (q', w, d) := M.delta st.q st.cur
  let tape' : Fin p → Int → Γ := fun i c => if st.pos i = c then w i else st.tape i c
  let pos' : Fin p → Int := fun i => st.pos i + d i
  let L' : Fin p → Int := fun i => min (st.L i) (pos' i)
  let R' : Fin p → Int := fun i => max (st.R i) (pos' i)
  let cur' : Fin p → Γ := fun i => tape' i (pos' i)
  let (s', Eo', L_star') :=
    fullTapesLoop O t st.q w d pos' st.L st.R tape' p (Nat.le_refl p)
      st.s_obs st.Eo st.mistakes
  ⟨q', pos', L', R', cur', tape', s', Eo', L_star'⟩

def fullRun {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs) : Nat → FullState p Q Γ S_obs
  | 0 => initFullState M O
  | t + 1 => fullStep M O t (fullRun M O t)

def blindTapesLoop {p : Nat} {Q Γ S_obs : Type}
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs)
    (L_cand : List (Mistake p Γ)) (t : Nat) (q : Q)
    (w : Fin p → Γ) (d pos' L R : Fin p → Int) :
    (k : Nat) → k ≤ p → (Fin p → Γ) → S_obs → (Fin p → Γ) × S_obs
  | 0, _, cur_acc, s_obs => (cur_acc, s_obs)
  | k + 1, hk, cur_acc, s_obs =>
      let (c1, s1) :=
        blindTapesLoop M O L_cand t q w d pos' L R k (Nat.le_of_succ_le hk) cur_acc s_obs
      let i : Fin p := ⟨k, hk⟩
      if d i = 0 then
        (setFin c1 i (w i), s1)
      else if pos' i < L i ∨ R i < pos' i then
        (setFin c1 i M.blank, O.upd_obs s1 q w d i M.blank)
      else
        let pred := O.pred_obs s1 q w d i
        let a := match lookupMistake L_cand t i with
          | some a_ov => a_ov
          | none => pred
        (setFin c1 i a, O.upd_obs s1 q w d i a)

def blindStep {p : Nat} {Q Γ S_obs : Type}
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs)
    (L_cand : List (Mistake p Γ)) (t : Nat)
    (st : ZeroTapeState p Q Γ S_obs) : ZeroTapeState p Q Γ S_obs :=
  let (q', w, d) := M.delta st.q st.cur
  let pos' : Fin p → Int := fun i => st.pos i + d i
  let L' : Fin p → Int := fun i => min (st.L i) (pos' i)
  let R' : Fin p → Int := fun i => max (st.R i) (pos' i)
  let (cur', s') :=
    blindTapesLoop M O L_cand t st.q w d pos' st.L st.R p (Nat.le_refl p)
      (fun _ => M.blank) st.s_obs
  ⟨q', pos', L', R', cur', s'⟩

def blindReplay {p : Nat} {Q Γ S_obs : Type}
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs)
    (L_cand : List (Mistake p Γ)) : Nat → ZeroTapeState p Q Γ S_obs
  | 0 => initZeroTape M O
  | t + 1 => blindStep M O L_cand t (blindReplay M O L_cand t)

/-- Non-recursive zero-tape watch-cell replay over steps `0 .. t - 1`:
    stores ONLY one `ZeroTapeState` and one symbol register `w_reg : Γ`! -/
def replayWatchCellAux {p : Nat} {Q Γ S_obs : Type}
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs)
    (L_cand : List (Mistake p Γ)) (watchTape : Fin p) (watchCell : Int) :
    Nat → Nat → ZeroTapeState p Q Γ S_obs → Γ → ZeroTapeState p Q Γ S_obs × Γ
  | _, 0, st, w_reg => (st, w_reg)
  | u, n + 1, st, w_reg =>
      let (_, w, _) := M.delta st.q st.cur
      let w_reg' := if st.pos watchTape = watchCell then w watchTape else w_reg
      let st' := blindStep M O L_cand u st
      replayWatchCellAux M O L_cand watchTape watchCell (u + 1) n st' w_reg'

def replayWatchCell {p : Nat} {Q Γ S_obs : Type}
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs)
    (L_cand : List (Mistake p Γ)) (watchTape : Fin p) (watchCell : Int) (t : Nat) :
    ZeroTapeState p Q Γ S_obs × Γ :=
  replayWatchCellAux M O L_cand watchTape watchCell 0 t (initZeroTape M O) M.blank

def onlineTapesLoop {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs) (t : Nat) (q : Q)
    (w : Fin p → Γ) (d pos' L R : Fin p → Int) :
    (k : Nat) → k ≤ p → (Fin p → Γ) → S_obs → Nat → List (Mistake p Γ) →
      (Fin p → Γ) × S_obs × Nat × List (Mistake p Γ)
  | 0, _, cur_acc, s_obs, Eo, L_acc => (cur_acc, s_obs, Eo, L_acc)
  | k + 1, hk, cur_acc, s_obs, Eo, L_acc =>
      let (c1, s1, Eo1, L1) :=
        onlineTapesLoop M O t q w d pos' L R k (Nat.le_of_succ_le hk) cur_acc s_obs Eo L_acc
      let i : Fin p := ⟨k, hk⟩
      if d i = 0 then
        (setFin c1 i (w i), s1, Eo1, L1)
      else if pos' i < L i ∨ R i < pos' i then
        (setFin c1 i M.blank, O.upd_obs s1 q w d i M.blank, Eo1, L1)
      else
        let pred := O.pred_obs s1 q w d i
        let a := (replayWatchCell M O L1 i (pos' i) t).2
        let s2 := O.upd_obs s1 q w d i a
        if a = pred then
          (setFin c1 i a, s2, Eo1, L1)
        else
          (setFin c1 i a, s2, Eo1 + 1, L1 ++ [⟨t, i, a⟩])

def onlineStep {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs) (t : Nat)
    (ost : OnlineState p Q Γ S_obs) : OnlineState p Q Γ S_obs :=
  let st := ost.zt
  let (q', w, d) := M.delta st.q st.cur
  let pos' : Fin p → Int := fun i => st.pos i + d i
  let L' : Fin p → Int := fun i => min (st.L i) (pos' i)
  let R' : Fin p → Int := fun i => max (st.R i) (pos' i)
  let (cur', s', Eo', L_acc') :=
    onlineTapesLoop M O t st.q w d pos' st.L st.R p (Nat.le_refl p)
      (fun _ => M.blank) st.s_obs ost.Eo ost.mistakes
  ⟨⟨q', pos', L', R', cur', s'⟩, Eo', L_acc'⟩

def onlineZeroTapeRun {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs) : Nat → OnlineState p Q Γ S_obs
  | 0 => initOnlineState M O
  | t + 1 => onlineStep M O t (onlineZeroTapeRun M O t)

-- Helpers connecting `fullRun` directly to Sections 1 and 3

def fullDir {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs) (i : Fin p) (t : Nat) : Int :=
  (M.delta (fullRun M O t).q (fullRun M O t).cur).2.2 i

def fullWrite {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs) (i : Fin p) (t : Nat) : Γ :=
  (M.delta (fullRun M O t).q (fullRun M O t).cur).2.1 i

theorem fullDir_unit {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs) (i : Fin p) :
    UnitMoves (fullDir M O i) := by
  intro t
  exact M.unit_move (fullRun M O t).q (fullRun M O t).cur i

theorem fullRun_geom_and_tape {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs) (t : Nat) (i : Fin p) :
    (fullRun M O t).pos i = headPos (fullDir M O i) t ∧
    (fullRun M O t).L i = leftFrontier (fullDir M O i) t ∧
    (fullRun M O t).R i = rightFrontier (fullDir M O i) t ∧
    ∀ c : Int, (fullRun M O t).tape i c =
      fullTape M.blank (headPos (fullDir M O i)) (fullWrite M O i) t c := by
  induction t with
  | zero =>
    refine ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | succ t ih =>
    rcases ih with ⟨hpos, hL, hR, htape⟩
    have hpos' : (fullRun M O (t + 1)).pos i = headPos (fullDir M O i) (t + 1) := by
      simp only [fullRun, fullStep, headPos, fullDir]
      rw [hpos]
    have hL' : (fullRun M O (t + 1)).L i = leftFrontier (fullDir M O i) (t + 1) := by
      simp only [fullRun, fullStep, leftFrontier]
      rw [hL, ← hpos']
      rfl
    have hR' : (fullRun M O (t + 1)).R i = rightFrontier (fullDir M O i) (t + 1) := by
      simp only [fullRun, fullStep, rightFrontier]
      rw [hR, ← hpos']
      rfl
    refine ⟨hpos', hL', hR', ?_⟩
    intro c
    simp only [fullRun, fullStep, fullTape, fullWrite]
    rw [hpos, htape c]

theorem fullRun_fresh_is_blank {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs) (t : Nat) (i : Fin p)
    (hfresh : (fullRun M O (t + 1)).pos i < (fullRun M O t).L i ∨
              (fullRun M O t).R i < (fullRun M O (t + 1)).pos i) :
    (fullRun M O (t + 1)).tape i ((fullRun M O (t + 1)).pos i) = M.blank := by
  have hg := fullRun_geom_and_tape M O t i
  have hg' := fullRun_geom_and_tape M O (t + 1) i
  rw [hg'.2.2.2, hg'.1]
  rw [hg'.1, hg.2.1, hg.2.2.1] at hfresh
  have hunvis := (fresh_arrival_iff_unvisited (fullDir M O i) (fullDir_unit M O i) t).mp hfresh
  exact fullTape_unvisited_eq_blank M.blank (headPos (fullDir M O i)) (fullWrite M O i)
    (t + 1) (headPos (fullDir M O i) (t + 1)) (fun u hu => hunvis u (Nat.lt_succ_iff.mp hu))

theorem fullTapesLoop_props {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (O : Observer p Q Γ S_obs) (t : Nat) (q : Q)
    (w : Fin p → Γ) (d pos' L R : Fin p → Int) (tape' : Fin p → Int → Γ)
    (k : Nat) (hk : k ≤ p) (s0 : S_obs) (Eo0 : Nat) (L0 : List (Mistake p Γ))
    (hS0 : StrictSorted L0)
    (hB0 : ∀ x ∈ L0, x.step < t)
    (hLen0 : Eo0 = L0.length) :
    let res := fullTapesLoop O t q w d pos' L R tape' k hk s0 Eo0 L0
    StrictSorted res.2.2 ∧
    (∀ x ∈ res.2.2, x.step < t ∨ (x.step = t ∧ x.tape.val < k)) ∧
    res.2.1 = res.2.2.length ∧
    (∀ u : Nat, u < t → ∀ j : Fin p,
      lookupMistake res.2.2 u j = lookupMistake L0 u j) ∧
    (∀ j : Fin p, k ≤ j.val → lookupMistake res.2.2 t j = none) := by
  induction k with
  | zero =>
    refine ⟨hS0, fun x hx => Or.inl (hB0 x hx), hLen0, fun _ _ _ => rfl, ?_⟩
    intro j _
    exact lookupMistake_none_of_forall_ne L0 t j (fun x hx hxk => by
      have := hB0 x hx; omega)
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨hS1, hB1, hLen1, hPrev1, hGe1⟩
    simp only [fullTapesLoop]
    have hB1_succ : ∀ x ∈ (fullTapesLoop O t q w d pos' L R tape' k (Nat.le_of_succ_le hk) s0 Eo0 L0).2.2,
        x.step < t ∨ (x.step = t ∧ x.tape.val < k + 1) := by
      intro x hx
      rcases hB1 x hx with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, Nat.lt_succ_of_lt h2⟩
    by_cases hd0 : d ⟨k, hk⟩ = 0
    · simp only [hd0, ↓reduceIte]
      exact ⟨hS1, hB1_succ, hLen1, hPrev1, fun j hj => hGe1 j (by omega)⟩
    · simp only [hd0, ↓reduceIte]
      by_cases hf : pos' ⟨k, hk⟩ < L ⟨k, hk⟩ ∨ R ⟨k, hk⟩ < pos' ⟨k, hk⟩
      · simp only [hf, ↓reduceIte]
        exact ⟨hS1, hB1_succ, hLen1, hPrev1, fun j hj => hGe1 j (by omega)⟩
      · simp only [hf, ↓reduceIte]
        by_cases heq : tape' ⟨k, hk⟩ (pos' ⟨k, hk⟩) =
            O.pred_obs (fullTapesLoop O t q w d pos' L R tape' k (Nat.le_of_succ_le hk) s0 Eo0 L0).1
              q w d ⟨k, hk⟩
        · simp only [heq, ↓reduceIte]
          exact ⟨hS1, hB1_succ, hLen1, hPrev1, fun j hj => hGe1 j (by omega)⟩
        · simp only [heq, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · exact strictSorted_append_singleton _ ⟨t, ⟨k, hk⟩, tape' ⟨k, hk⟩ (pos' ⟨k, hk⟩)⟩ hS1
              (fun x hx => by
                unfold mistakeLt keyLt
                exact hB1 x hx)
          · intro x hx
            rcases List.mem_append.mp hx with hx1 | hx2
            · exact hB1_succ x hx1
            · have hxe : x = ⟨t, ⟨k, hk⟩, tape' ⟨k, hk⟩ (pos' ⟨k, hk⟩)⟩ := by simpa using hx2
              subst hxe
              exact Or.inr ⟨rfl, Nat.lt_succ_self k⟩
          · simp only [List.length_append, List.length_singleton, hLen1]
          · intro u hu j
            rw [lookupMistake_append_of_lt _ _ u j (by intro h; have hs := h.1; simp only at hs; omega)]
            exact hPrev1 u hu j
          · intro j hj
            rw [lookupMistake_append_of_lt _ _ t j (by
              intro h
              have hval : (⟨k, hk⟩ : Fin p).val = j.val := congrArg Fin.val h.2
              simp only at hval
              omega)]
            exact hGe1 j (by omega)

theorem fullRun_mistakes_props {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs) (t : Nat) :
    StrictSorted (fullRun M O t).mistakes ∧
    (∀ x ∈ (fullRun M O t).mistakes, x.step < t) ∧
    (fullRun M O t).Eo = (fullRun M O t).mistakes.length := by
  induction t with
  | zero =>
    exact ⟨trivial, (fun _ hx => by cases hx), rfl⟩
  | succ t ih =>
    rcases ih with ⟨hS, hB, hLen⟩
    have hp := fullTapesLoop_props O t (fullRun M O t).q
      (M.delta (fullRun M O t).q (fullRun M O t).cur).2.1
      (M.delta (fullRun M O t).q (fullRun M O t).cur).2.2
      (fun i => (fullRun M O t).pos i + (M.delta (fullRun M O t).q (fullRun M O t).cur).2.2 i)
      (fullRun M O t).L (fullRun M O t).R
      (fun i c => if (fullRun M O t).pos i = c
                  then (M.delta (fullRun M O t).q (fullRun M O t).cur).2.1 i
                  else (fullRun M O t).tape i c)
      p (Nat.le_refl p) (fullRun M O t).s_obs (fullRun M O t).Eo (fullRun M O t).mistakes
      hS hB hLen
    rcases hp with ⟨hS', hB', hLen', _, _⟩
    refine ⟨hS', ?_, hLen'⟩
    intro x hx
    rcases hB' x hx with h1 | ⟨h1, _⟩
    · exact Nat.lt_succ_of_lt h1
    · omega

theorem fullRun_mistakes_prefix_stable {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs) (u t : Nat) (hut : u ≤ t)
    (s : Nat) (hsu : s < u) (j : Fin p) :
    lookupMistake (fullRun M O t).mistakes s j =
      lookupMistake (fullRun M O u).mistakes s j := by
  induction t with
  | zero =>
    omega
  | succ t ih =>
    by_cases hEq : u = t + 1
    · subst hEq; rfl
    · have hut' : u ≤ t := by omega
      have hprops := fullRun_mistakes_props M O t
      have hp := fullTapesLoop_props O t (fullRun M O t).q
        (M.delta (fullRun M O t).q (fullRun M O t).cur).2.1
        (M.delta (fullRun M O t).q (fullRun M O t).cur).2.2
        (fun i => (fullRun M O t).pos i + (M.delta (fullRun M O t).q (fullRun M O t).cur).2.2 i)
        (fullRun M O t).L (fullRun M O t).R
        (fun i c => if (fullRun M O t).pos i = c
                    then (M.delta (fullRun M O t).q (fullRun M O t).cur).2.1 i
                    else (fullRun M O t).tape i c)
        p (Nat.le_refl p) (fullRun M O t).s_obs (fullRun M O t).Eo (fullRun M O t).mistakes
        hprops.1 hprops.2.1 hprops.2.2
      have hstep : lookupMistake (fullRun M O (t + 1)).mistakes s j =
          lookupMistake (fullRun M O t).mistakes s j :=
        hp.2.2.2.1 s (by omega) j
      rw [hstep, ih hut']

theorem fullTapesLoop_lookup_at_step {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (O : Observer p Q Γ S_obs) (t : Nat) (q : Q)
    (w : Fin p → Γ) (d pos' L R : Fin p → Int) (tape' : Fin p → Int → Γ)
    (k : Nat) (hk : k ≤ p) (s0 : S_obs) (Eo0 : Nat) (L0 : List (Mistake p Γ))
    (hS0 : StrictSorted L0) (hB0 : ∀ x ∈ L0, x.step < t) (hLen0 : Eo0 = L0.length)
    (j : Fin p) (hj : j.val < k) :
    let resK := fullTapesLoop O t q w d pos' L R tape' k hk s0 Eo0 L0
    let sBefore := (fullTapesLoop O t q w d pos' L R tape' j.val (Nat.le_of_lt j.isLt) s0 Eo0 L0).1
    lookupMistake resK.2.2 t j =
      if d j = 0 then none
      else if pos' j < L j ∨ R j < pos' j then none
      else if tape' j (pos' j) = O.pred_obs sBefore q w d j then none
      else some (tape' j (pos' j)) := by
  induction k with
  | zero =>
    omega
  | succ k ih =>
    have hpropsK := fullTapesLoop_props O t q w d pos' L R tape' k (Nat.le_of_succ_le hk)
      s0 Eo0 L0 hS0 hB0 hLen0
    simp only [fullTapesLoop]
    by_cases hjk : j.val = k
    · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
      subst hjeq
      have hnone : lookupMistake
          (fullTapesLoop O t q w d pos' L R tape' k (Nat.le_of_succ_le hk) s0 Eo0 L0).2.2
          t ⟨k, hk⟩ = none := hpropsK.2.2.2.2 ⟨k, hk⟩ (Nat.le_refl k)
      by_cases hd0 : d ⟨k, hk⟩ = 0
      · simp only [hd0, ↓reduceIte]; exact hnone
      · simp only [hd0, ↓reduceIte]
        by_cases hf : pos' ⟨k, hk⟩ < L ⟨k, hk⟩ ∨ R ⟨k, hk⟩ < pos' ⟨k, hk⟩
        · simp only [hf, ↓reduceIte]; exact hnone
        · simp only [hf, ↓reduceIte]
          by_cases heq : tape' ⟨k, hk⟩ (pos' ⟨k, hk⟩) =
              O.pred_obs (fullTapesLoop O t q w d pos' L R tape' k (Nat.le_of_succ_le hk) s0 Eo0 L0).1
                q w d ⟨k, hk⟩
          · simp only [heq, ↓reduceIte]; exact hnone
          · simp only [heq, ↓reduceIte]
            apply lookupMistake_append_self
            intro x hx hxk
            have hb := hpropsK.2.1 x hx
            rcases hxk with ⟨hxs, hxt⟩
            have hxv : x.tape.val = k := by
              have := congrArg Fin.val hxt
              simpa using this
            simp only at hxs
            omega
    · have hjlt : j.val < k := by omega
      have ih' := ih (Nat.le_of_succ_le hk) hjlt
      by_cases hd0 : d ⟨k, hk⟩ = 0
      · simp only [hd0, ↓reduceIte]; exact ih'
      · simp only [hd0, ↓reduceIte]
        by_cases hf : pos' ⟨k, hk⟩ < L ⟨k, hk⟩ ∨ R ⟨k, hk⟩ < pos' ⟨k, hk⟩
        · simp only [hf, ↓reduceIte]; exact ih'
        · simp only [hf, ↓reduceIte]
          by_cases heq : tape' ⟨k, hk⟩ (pos' ⟨k, hk⟩) =
              O.pred_obs (fullTapesLoop O t q w d pos' L R tape' k (Nat.le_of_succ_le hk) s0 Eo0 L0).1
                q w d ⟨k, hk⟩
          · simp only [heq, ↓reduceIte]; exact ih'
          · simp only [heq, ↓reduceIte]
            rw [lookupMistake_append_of_lt _ _ t j (by
              intro h
              have hval : (⟨k, hk⟩ : Fin p).val = j.val := congrArg Fin.val h.2
              simp only at hval
              omega)]
            exact ih'

theorem blindStep_eq_fullStep {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs)
    (L_cand : List (Mistake p Γ)) (t : Nat)
    (hAgree : ∀ j : Fin p,
      lookupMistake L_cand t j = lookupMistake (fullRun M O (t + 1)).mistakes t j) :
    blindStep M O L_cand t (fullRun M O t).toZeroTape =
      (fullRun M O (t + 1)).toZeroTape := by
  have hprops := fullRun_mistakes_props M O t
  let st := fullRun M O t
  let w := (M.delta st.q st.cur).2.1
  let d := (M.delta st.q st.cur).2.2
  let pos' : Fin p → Int := fun i => st.pos i + d i
  let tape' : Fin p → Int → Γ := fun i c => if st.pos i = c then w i else st.tape i c
  have hloop : ∀ (k : Nat) (hk : k ≤ p),
      let bres := blindTapesLoop M O L_cand t st.q w d pos' st.L st.R k hk (fun _ => M.blank) st.s_obs
      let fres := fullTapesLoop O t st.q w d pos' st.L st.R tape' k hk st.s_obs st.Eo st.mistakes
      (∀ j : Fin p, j.val < k → bres.1 j = tape' j (pos' j)) ∧ bres.2 = fres.1 := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fun _ hj => by omega, rfl⟩
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨hcur, hobs⟩
      simp only [blindTapesLoop, fullTapesLoop]
      let i : Fin p := ⟨k, hk⟩
      have hLookup := fullTapesLoop_lookup_at_step O t st.q w d pos' st.L st.R tape'
        p (Nat.le_refl p) st.s_obs st.Eo st.mistakes hprops.1 hprops.2.1 hprops.2.2 i hk
      have hLcand : lookupMistake L_cand t i =
          (if d i = 0 then none
           else if pos' i < st.L i ∨ st.R i < pos' i then none
           else if tape' i (pos' i) = O.pred_obs
              (fullTapesLoop O t st.q w d pos' st.L st.R tape' k (Nat.le_of_succ_le hk)
                st.s_obs st.Eo st.mistakes).1 st.q w d i
           then none else some (tape' i (pos' i))) := by
        rw [hAgree i]
        exact hLookup
      by_cases hd0 : d ⟨k, hk⟩ = 0
      · simp only [hd0, ↓reduceIte]
        refine ⟨?_, hobs⟩
        intro j hj
        by_cases hjeq : j = ⟨k, hk⟩
        · subst hjeq
          simp only [setFin, ↓reduceIte, tape', pos', hd0, Int.add_zero]
        · simp only [setFin, hjeq, ↓reduceIte]
          exact hcur j (by
            have hne : j.val ≠ k := fun hv => hjeq (Fin.ext hv)
            omega)
      · simp only [hd0, ↓reduceIte]
        by_cases hf : pos' ⟨k, hk⟩ < st.L ⟨k, hk⟩ ∨ st.R ⟨k, hk⟩ < pos' ⟨k, hk⟩
        · simp only [hf, ↓reduceIte]
          have hblank : tape' ⟨k, hk⟩ (pos' ⟨k, hk⟩) = M.blank :=
            fullRun_fresh_is_blank M O t ⟨k, hk⟩ hf
          refine ⟨?_, by rw [hobs, hblank]⟩
          intro j hj
          by_cases hjeq : j = ⟨k, hk⟩
          · subst hjeq
            simp only [setFin, ↓reduceIte, hblank]
          · simp only [setFin, hjeq, ↓reduceIte]
            exact hcur j (by
              have hne : j.val ≠ k := fun hv => hjeq (Fin.ext hv)
              omega)
        · simp only [hf, ↓reduceIte]
          simp only [i, hd0, hf, ↓reduceIte] at hLcand
          have ha : (match lookupMistake L_cand t ⟨k, hk⟩ with
              | some a_ov => a_ov
              | none => O.pred_obs
                  (blindTapesLoop M O L_cand t st.q w d pos' st.L st.R k (Nat.le_of_succ_le hk)
                    (fun _ => M.blank) st.s_obs).2 st.q w d ⟨k, hk⟩) =
              tape' ⟨k, hk⟩ (pos' ⟨k, hk⟩) := by
            rw [hLcand, hobs]
            by_cases heq : tape' ⟨k, hk⟩ (pos' ⟨k, hk⟩) =
                O.pred_obs (fullTapesLoop O t st.q w d pos' st.L st.R tape' k (Nat.le_of_succ_le hk)
                  st.s_obs st.Eo st.mistakes).1 st.q w d ⟨k, hk⟩
            · simp only [heq, ↓reduceIte]
            · simp only [heq, ↓reduceIte]
          refine ⟨?_, by rw [ha, hobs]; split <;> rfl⟩
          intro j hj
          by_cases hjeq : j = ⟨k, hk⟩
          · subst hjeq
            simp only [setFin, ↓reduceIte, ha]
          · simp only [setFin, hjeq, ↓reduceIte]
            exact hcur j (by
              have hne : j.val ≠ k := fun hv => hjeq (Fin.ext hv)
              omega)
  rcases hloop p (Nat.le_refl p) with ⟨hcurP, hobsP⟩
  simp only [blindStep, fullRun, fullStep, FullState.toZeroTape]
  have hcurEq : (blindTapesLoop M O L_cand t st.q w d pos' st.L st.R p (Nat.le_refl p)
      (fun _ => M.blank) st.s_obs).1 = fun i => tape' i (pos' i) := by
    funext j
    exact hcurP j j.isLt
  rw [hcurEq, hobsP]

theorem watchCellAux_congr {Γ : Type u}
    (pos1 pos2 : Nat → Int) (w1 w2 : Nat → Γ) (c : Int) (u n : Nat) (wreg : Γ)
    (hp : ∀ s, u ≤ s → s < u + n → pos1 s = pos2 s)
    (hw : ∀ s, u ≤ s → s < u + n → w1 s = w2 s) :
    watchCellAux pos1 w1 c u n wreg = watchCellAux pos2 w2 c u n wreg := by
  induction n generalizing u wreg with
  | zero => rfl
  | succ n ih =>
    simp only [watchCellAux]
    have hp0 := hp u (Nat.le_refl u) (by omega)
    have hw0 := hw u (Nat.le_refl u) (by omega)
    rw [hp0, hw0]
    exact ih (u + 1) _ (fun s hs1 hs2 => hp s (by omega) (by omega))
      (fun s hs1 hs2 => hw s (by omega) (by omega))

theorem replayWatchCellAux_eq {p : Nat} {Q Γ S_obs : Type}
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs)
    (L_cand : List (Mistake p Γ)) (watchTape : Fin p) (watchCellPos : Int)
    (u n : Nat) (w_reg : Γ) :
    replayWatchCellAux M O L_cand watchTape watchCellPos u n
      (blindReplay M O L_cand u) w_reg =
    (blindReplay M O L_cand (u + n),
     watchCellAux
       (fun s => (blindReplay M O L_cand s).pos watchTape)
       (fun s => (M.delta (blindReplay M O L_cand s).q (blindReplay M O L_cand s).cur).2.1 watchTape)
       watchCellPos u n w_reg) := by
  induction n generalizing u w_reg with
  | zero =>
    simp [replayWatchCellAux, watchCellAux]
  | succ n ih =>
    simp only [replayWatchCellAux, watchCellAux]
    have hstep : blindStep M O L_cand u (blindReplay M O L_cand u) =
        blindReplay M O L_cand (u + 1) := rfl
    rw [hstep]
    have hrec := ih (u + 1)
      (if (blindReplay M O L_cand u).pos watchTape = watchCellPos
       then (M.delta (blindReplay M O L_cand u).q (blindReplay M O L_cand u).cur).2.1 watchTape
       else w_reg)
    have hadd : u + 1 + n = u + (n + 1) := by omega
    rw [hadd] at hrec
    exact hrec

theorem replayWatchCell_agrees_with_fullRun {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs)
    (L_cand : List (Mistake p Γ)) (t : Nat)
    (hAgree : ∀ s : Nat, s < t → ∀ j : Fin p,
      lookupMistake L_cand s j = lookupMistake (fullRun M O t).mistakes s j) :
    (∀ u : Nat, u ≤ t → blindReplay M O L_cand u = (fullRun M O u).toZeroTape) ∧
    (∀ (i : Fin p) (c : Int),
      (replayWatchCell M O L_cand i c t).2 = (fullRun M O t).tape i c) := by
  have hbr : ∀ u : Nat, u ≤ t → blindReplay M O L_cand u = (fullRun M O u).toZeroTape := by
    intro u hu
    induction u with
    | zero => rfl
    | succ u ih =>
      simp only [blindReplay]
      rw [ih (Nat.le_of_succ_le hu)]
      apply blindStep_eq_fullStep
      intro j
      rw [hAgree u (by omega) j]
      exact fullRun_mistakes_prefix_stable M O (u + 1) t hu u (Nat.lt_succ_self u) j
  refine ⟨hbr, ?_⟩
  intro i c
  simp only [replayWatchCell]
  have haux := replayWatchCellAux_eq M O L_cand i c 0 t M.blank
  simp only [blindReplay] at haux
  rw [haux]
  have hcongr : watchCellAux
      (fun s => (blindReplay M O L_cand s).pos i)
      (fun s => (M.delta (blindReplay M O L_cand s).q (blindReplay M O L_cand s).cur).2.1 i)
      c 0 t M.blank =
      watchCell M.blank (headPos (fullDir M O i)) (fullWrite M O i) c t := by
    simp only [watchCell]
    apply watchCellAux_congr
    · intro s _ hs
      have hbu := hbr s (Nat.le_of_lt (by omega))
      have hpos := congrArg ZeroTapeState.pos hbu
      have hpos_i := congrFun hpos i
      simp only [FullState.toZeroTape] at hpos_i
      rw [hpos_i]
      exact (fullRun_geom_and_tape M O s i).1
    · intro s _ hs
      have hbu := hbr s (Nat.le_of_lt (by omega))
      have hq := congrArg ZeroTapeState.q hbu
      have hcur := congrArg ZeroTapeState.cur hbu
      simp only [FullState.toZeroTape] at hq hcur
      simp only [fullWrite, hq, hcur]
  rw [hcongr]
  rw [zero_tape_watch_cell_exact M.blank (headPos (fullDir M O i)) (fullWrite M O i) t c]
  exact ((fullRun_geom_and_tape M O t i).2.2.2 c).symm

/-- Flagship Theorem 4 (`ag/65C` Theorem Z3-1 Kernel Proof — Online Zero-Tape Simulator):
    For EVERY deterministic `p`-tape machine `M` with unit head moves, EVERY causal
    observer `O`, and EVERY step `t : Nat`, `onlineZeroTapeRun M O t` (storing ZERO
    tape functions `Int → Γ`) has the EXACT SAME `(q, pos, L, R, cur, s_obs)`, exact
    reread-surprise count `Eo`, and exact mistake list `L*` as `fullRun M O t`, AND
    its zero-tape watch-cell scan recovers every cell `(i, c)` of `fullRun M O t`. -/
theorem online_zero_tape_sim_exact {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs) (t : Nat) :
    (onlineZeroTapeRun M O t).zt = (fullRun M O t).toZeroTape ∧
    (onlineZeroTapeRun M O t).Eo = (fullRun M O t).Eo ∧
    (onlineZeroTapeRun M O t).mistakes = (fullRun M O t).mistakes ∧
    ∀ (i : Fin p) (c : Int),
      (replayWatchCell M O (onlineZeroTapeRun M O t).mistakes i c t).2 =
        (fullRun M O t).tape i c := by
  have hmain : ∀ n : Nat,
      (onlineZeroTapeRun M O n).zt = (fullRun M O n).toZeroTape ∧
      (onlineZeroTapeRun M O n).Eo = (fullRun M O n).Eo ∧
      (onlineZeroTapeRun M O n).mistakes = (fullRun M O n).mistakes := by
    intro n
    induction n with
    | zero =>
      exact ⟨rfl, rfl, rfl⟩
    | succ n ih =>
      rcases ih with ⟨hzt, hEo, hL⟩
      let st := fullRun M O n
      let w := (M.delta st.q st.cur).2.1
      let d := (M.delta st.q st.cur).2.2
      let pos' : Fin p → Int := fun i => st.pos i + d i
      let tape' : Fin p → Int → Γ := fun i c => if st.pos i = c then w i else st.tape i c
      have hprops := fullRun_mistakes_props M O n
      have hloop : ∀ (k : Nat) (hk : k ≤ p),
          let ores := onlineTapesLoop M O n st.q w d pos' st.L st.R k hk
            (fun _ => M.blank) st.s_obs st.Eo st.mistakes
          let fres := fullTapesLoop O n st.q w d pos' st.L st.R tape' k hk
            st.s_obs st.Eo st.mistakes
          (∀ j : Fin p, j.val < k → ores.1 j = tape' j (pos' j)) ∧
          ores.2.1 = fres.1 ∧
          ores.2.2.1 = fres.2.1 ∧
          ores.2.2.2 = fres.2.2 := by
        intro k hk
        induction k with
        | zero =>
          exact ⟨fun _ hj => by omega, rfl, rfl, rfl⟩
        | succ k ihk =>
          rcases ihk (Nat.le_of_succ_le hk) with ⟨hcur, hobs, hEo1, hL1⟩
          have hfprops := fullTapesLoop_props O n st.q w d pos' st.L st.R tape'
            k (Nat.le_of_succ_le hk) st.s_obs st.Eo st.mistakes hprops.1 hprops.2.1 hprops.2.2
          simp only [onlineTapesLoop, fullTapesLoop]
          by_cases hd0 : d ⟨k, hk⟩ = 0
          · simp only [hd0, ↓reduceIte]
            refine ⟨?_, hobs, hEo1, hL1⟩
            intro j hj
            by_cases hjeq : j = ⟨k, hk⟩
            · subst hjeq
              simp only [setFin, ↓reduceIte, tape', pos', hd0, Int.add_zero]
            · simp only [setFin, hjeq, ↓reduceIte]
              exact hcur j (by have hne : j.val ≠ k := fun hv => hjeq (Fin.ext hv); omega)
          · simp only [hd0, ↓reduceIte]
            by_cases hf : pos' ⟨k, hk⟩ < st.L ⟨k, hk⟩ ∨ st.R ⟨k, hk⟩ < pos' ⟨k, hk⟩
            · simp only [hf, ↓reduceIte]
              have hblank : tape' ⟨k, hk⟩ (pos' ⟨k, hk⟩) = M.blank :=
                fullRun_fresh_is_blank M O n ⟨k, hk⟩ hf
              refine ⟨?_, by rw [hobs, hblank], hEo1, hL1⟩
              intro j hj
              by_cases hjeq : j = ⟨k, hk⟩
              · subst hjeq; simp only [setFin, ↓reduceIte, hblank]
              · simp only [setFin, hjeq, ↓reduceIte]
                exact hcur j (by have hne : j.val ≠ k := fun hv => hjeq (Fin.ext hv); omega)
            · simp only [hf, ↓reduceIte]
              have hWatch : (replayWatchCell M O
                  (onlineTapesLoop M O n st.q w d pos' st.L st.R k (Nat.le_of_succ_le hk)
                    (fun _ => M.blank) st.s_obs st.Eo st.mistakes).2.2.2
                  ⟨k, hk⟩ (pos' ⟨k, hk⟩) n).2 =
                  tape' ⟨k, hk⟩ (pos' ⟨k, hk⟩) := by
                rw [hL1]
                have hrep := (replayWatchCell_agrees_with_fullRun M O
                  (fullTapesLoop O n st.q w d pos' st.L st.R tape' k (Nat.le_of_succ_le hk)
                    st.s_obs st.Eo st.mistakes).2.2 n hfprops.2.2.2.1).2 ⟨k, hk⟩ (pos' ⟨k, hk⟩)
                rw [hrep]
                have hne : st.pos ⟨k, hk⟩ ≠ pos' ⟨k, hk⟩ := by
                  simp only [pos']; omega
                simp only [tape', hne, ↓reduceIte]
                rfl
              rw [hWatch, hobs, hEo1, hL1]
              by_cases heq : tape' ⟨k, hk⟩ (pos' ⟨k, hk⟩) =
                  O.pred_obs (fullTapesLoop O n st.q w d pos' st.L st.R tape' k
                    (Nat.le_of_succ_le hk) st.s_obs st.Eo st.mistakes).1 st.q w d ⟨k, hk⟩
              · rw [ite_eq_left_of_eq_true _ _ (eq_true heq), ite_eq_left_of_eq_true _ _ (eq_true heq)]
                refine ⟨?_, rfl, rfl, rfl⟩
                intro j hj
                by_cases hjeq : j = ⟨k, hk⟩
                · subst hjeq; simp only [setFin, ↓reduceIte]
                · simp only [setFin, hjeq, ↓reduceIte]
                  exact hcur j (by have hne : j.val ≠ k := fun hv => hjeq (Fin.ext hv); omega)
              · rw [ite_eq_right_of_eq_false _ _ (eq_false heq), ite_eq_right_of_eq_false _ _ (eq_false heq)]
                refine ⟨?_, rfl, rfl, rfl⟩
                intro j hj
                by_cases hjeq : j = ⟨k, hk⟩
                · subst hjeq; simp only [setFin, ↓reduceIte]
                · simp only [setFin, hjeq, ↓reduceIte]
                  exact hcur j (by have hne : j.val ≠ k := fun hv => hjeq (Fin.ext hv); omega)
      rcases hloop p (Nat.le_refl p) with ⟨hcurP, hobsP, hEoP, hLP⟩
      simp only [onlineZeroTapeRun, onlineStep, hzt, hEo, hL,
        fullRun, fullStep, FullState.toZeroTape]
      refine ⟨?_, hEoP, hLP⟩
      have hcurEq : (onlineTapesLoop M O n st.q w d pos' st.L st.R p (Nat.le_refl p)
          (fun _ => M.blank) st.s_obs st.Eo st.mistakes).1 = fun i => tape' i (pos' i) := by
        funext j; exact hcurP j j.isLt
      rw [hcurEq, hobsP]
  rcases hmain t with ⟨hzt, hEo, hL⟩
  refine ⟨hzt, hEo, hL, ?_⟩
  intro i c
  rw [hL]
  exact (replayWatchCell_agrees_with_fullRun M O (fullRun M O t).mistakes t
    (fun _ _ _ => rfl)).2 i c

-- ============================================================================
-- Section 5: 2-Pass Verifier & Canonical Mistake-List Uniqueness
--            (`canonical_mistake_list_unique`, Theorem Z3-1 Part C)
-- ============================================================================

def blindObsBefore {p : Nat} {Q Γ S_obs : Type}
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs)
    (L_cand : List (Mistake p Γ)) (t : Nat) (i : Fin p) : S_obs :=
  let st := blindReplay M O L_cand t
  let (_, w, d) := M.delta st.q st.cur
  let pos' : Fin p → Int := fun j => st.pos j + d j
  (blindTapesLoop M O L_cand t st.q w d pos' st.L st.R i.val (Nat.le_of_lt i.isLt)
    (fun _ => M.blank) st.s_obs).2

def blindPredAt {p : Nat} {Q Γ S_obs : Type}
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs)
    (L_cand : List (Mistake p Γ)) (t : Nat) (i : Fin p) : Γ :=
  let st := blindReplay M O L_cand t
  let (_, w, d) := M.delta st.q st.cur
  O.pred_obs (blindObsBefore M O L_cand t i) st.q w d i

def isBlindOldArrival {p : Nat} {Q Γ S_obs : Type}
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs)
    (L_cand : List (Mistake p Γ)) (t : Nat) (i : Fin p) : Prop :=
  let st := blindReplay M O L_cand t
  let d := (M.delta st.q st.cur).2.2
  let pos' := st.pos i + d i
  d i ≠ 0 ∧ st.L i ≤ pos' ∧ pos' ≤ st.R i

def blindClaimedAt {p : Nat} {Q Γ S_obs : Type}
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs)
    (L_cand : List (Mistake p Γ)) (t : Nat) (i : Fin p) : Γ :=
  match lookupMistake L_cand t i with
  | some a_ov => a_ov
  | none => blindPredAt M O L_cand t i

/-- 2-Pass Zero-Tape Verifier Predicate (`ag/65C` Theorem Z3-1 Part C):
    Depends ONLY on zero-tape primitives (`blindReplay`, `replayWatchCell`) —
    zero tape arrays anywhere! -/
def ValidMistakeList {p : Nat} {Q Γ S_obs : Type}
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs) (T : Nat)
    (L_cand : List (Mistake p Γ)) : Prop :=
  StrictSorted L_cand ∧
  (∀ e ∈ L_cand, e.step < T) ∧
  (∀ e ∈ L_cand,
    isBlindOldArrival M O L_cand e.step e.tape ∧
    e.sym ≠ blindPredAt M O L_cand e.step e.tape) ∧
  (∀ (t : Nat) (i : Fin p), t < T → isBlindOldArrival M O L_cand t i →
    let st := blindReplay M O L_cand t
    let pos' := st.pos i + (M.delta st.q st.cur).2.2 i
    blindClaimedAt M O L_cand t i = (replayWatchCell M O L_cand i pos' t).2)

theorem lookupMistake_mem_eq_some {p : Nat} {Γ : Type} (L : List (Mistake p Γ))
    (hS : StrictSorted L) (e : Mistake p Γ) (he : e ∈ L) :
    lookupMistake L e.step e.tape = some e.sym := by
  induction L with
  | nil => cases he
  | cons a rest ih =>
    rcases hS with ⟨hLt, hSr⟩
    simp only [lookupMistake]
    rcases List.mem_cons.mp he with rfl | hrest
    · simp
    · have hne : ¬(a.step = e.step ∧ a.tape = e.tape) := by
        intro hk
        have hlt := hLt e hrest
        unfold mistakeLt keyLt at hlt
        rcases hk with ⟨hs, ht⟩
        have hv : a.tape.val = e.tape.val := congrArg Fin.val ht
        omega
      simp only [hne, ↓reduceIte]
      exact ih hSr hrest

theorem blindTapesLoop_obs_eq_full {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs)
    (L_cand : List (Mistake p Γ)) (t : Nat) (k : Nat) (hk : k ≤ p)
    (hAgree : ∀ j : Fin p, j.val < k →
      lookupMistake L_cand t j = lookupMistake (fullRun M O (t + 1)).mistakes t j) :
    let st := fullRun M O t
    let w := (M.delta st.q st.cur).2.1
    let d := (M.delta st.q st.cur).2.2
    let pos' : Fin p → Int := fun i => st.pos i + d i
    let tape' : Fin p → Int → Γ := fun i c => if st.pos i = c then w i else st.tape i c
    (blindTapesLoop M O L_cand t st.q w d pos' st.L st.R k hk (fun _ => M.blank) st.s_obs).2 =
      (fullTapesLoop O t st.q w d pos' st.L st.R tape' k hk st.s_obs st.Eo st.mistakes).1 := by
  have hprops := fullRun_mistakes_props M O t
  let st := fullRun M O t
  let w := (M.delta st.q st.cur).2.1
  let d := (M.delta st.q st.cur).2.2
  let pos' : Fin p → Int := fun i => st.pos i + d i
  let tape' : Fin p → Int → Γ := fun i c => if st.pos i = c then w i else st.tape i c
  change (blindTapesLoop M O L_cand t st.q w d pos' st.L st.R k hk (fun _ => M.blank) st.s_obs).2 =
    (fullTapesLoop O t st.q w d pos' st.L st.R tape' k hk st.s_obs st.Eo st.mistakes).1
  induction k with
  | zero => rfl
  | succ k ih =>
    have hobs := ih (Nat.le_of_succ_le hk) (fun j hj => hAgree j (Nat.lt_succ_of_lt hj))
    simp only [blindTapesLoop, fullTapesLoop]
    have hLcand : lookupMistake L_cand t ⟨k, hk⟩ =
        (if d ⟨k, hk⟩ = 0 then none
         else if pos' ⟨k, hk⟩ < st.L ⟨k, hk⟩ ∨ st.R ⟨k, hk⟩ < pos' ⟨k, hk⟩ then none
         else if tape' ⟨k, hk⟩ (pos' ⟨k, hk⟩) = O.pred_obs
            (fullTapesLoop O t st.q w d pos' st.L st.R tape' k (Nat.le_of_succ_le hk)
              st.s_obs st.Eo st.mistakes).1 st.q w d ⟨k, hk⟩
         then none else some (tape' ⟨k, hk⟩ (pos' ⟨k, hk⟩))) := by
      rw [hAgree ⟨k, hk⟩ (Nat.lt_succ_self k)]
      exact fullTapesLoop_lookup_at_step O t st.q w d pos' st.L st.R tape'
        p (Nat.le_refl p) st.s_obs st.Eo st.mistakes hprops.1 hprops.2.1 hprops.2.2 ⟨k, hk⟩ hk
    by_cases hd0 : d ⟨k, hk⟩ = 0
    · simp only [hd0, ↓reduceIte]; exact hobs
    · simp only [hd0, ↓reduceIte]
      by_cases hf : pos' ⟨k, hk⟩ < st.L ⟨k, hk⟩ ∨ st.R ⟨k, hk⟩ < pos' ⟨k, hk⟩
      · simp only [hf, ↓reduceIte]
        have hblank : tape' ⟨k, hk⟩ (pos' ⟨k, hk⟩) = M.blank :=
          fullRun_fresh_is_blank M O t ⟨k, hk⟩ hf
        rw [hobs, hblank]
      · simp only [hf, ↓reduceIte]
        simp only [hd0, hf, ↓reduceIte] at hLcand
        have ha : (match lookupMistake L_cand t ⟨k, hk⟩ with
            | some a_ov => a_ov
            | none => O.pred_obs
                (blindTapesLoop M O L_cand t st.q w d pos' st.L st.R k (Nat.le_of_succ_le hk)
                  (fun _ => M.blank) st.s_obs).2 st.q w d ⟨k, hk⟩) =
            tape' ⟨k, hk⟩ (pos' ⟨k, hk⟩) := by
          rw [hLcand, hobs]
          by_cases heq : tape' ⟨k, hk⟩ (pos' ⟨k, hk⟩) =
              O.pred_obs (fullTapesLoop O t st.q w d pos' st.L st.R tape' k (Nat.le_of_succ_le hk)
                st.s_obs st.Eo st.mistakes).1 st.q w d ⟨k, hk⟩
          · simp [heq]
          · simp [heq]
        rw [ha, hobs]
        split <;> rfl

theorem fullRun_mistakes_valid {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs) (T : Nat) :
    ValidMistakeList M O T (fullRun M O T).mistakes := by
  let Lstar := (fullRun M O T).mistakes
  change ValidMistakeList M O T Lstar
  have hpropsT := fullRun_mistakes_props M O T
  have hrepT := replayWatchCell_agrees_with_fullRun M O Lstar T (fun _ _ _ => rfl)
  have hbrT : ∀ u : Nat, u ≤ T → blindReplay M O Lstar u = (fullRun M O u).toZeroTape := hrepT.1
  have hobsEq : ∀ (t : Nat) (ht : t < T) (i : Fin p),
      let st := fullRun M O t
      let w := (M.delta st.q st.cur).2.1
      let d := (M.delta st.q st.cur).2.2
      let pos' : Fin p → Int := fun j => st.pos j + d j
      let tape' : Fin p → Int → Γ := fun j c => if st.pos j = c then w j else st.tape j c
      blindObsBefore M O Lstar t i =
        (fullTapesLoop O t st.q w d pos' st.L st.R tape' i.val (Nat.le_of_lt i.isLt)
          st.s_obs st.Eo st.mistakes).1 := by
    intro t ht i
    simp only [blindObsBefore, hbrT t (Nat.le_of_lt ht), FullState.toZeroTape]
    apply blindTapesLoop_obs_eq_full M O Lstar t i.val (Nat.le_of_lt i.isLt)
    intro j _
    exact fullRun_mistakes_prefix_stable M O (t + 1) T ht t (Nat.lt_succ_self t) j
  refine ⟨hpropsT.1, hpropsT.2.1, ?_, ?_⟩
  · intro e he
    have ht : e.step < T := hpropsT.2.1 e he
    have hprops := fullRun_mistakes_props M O e.step
    let st := fullRun M O e.step
    let w := (M.delta st.q st.cur).2.1
    let d := (M.delta st.q st.cur).2.2
    let pos' : Fin p → Int := fun j => st.pos j + d j
    let tape' : Fin p → Int → Γ := fun j c => if st.pos j = c then w j else st.tape j c
    have hlk : lookupMistake Lstar e.step e.tape = some e.sym :=
      lookupMistake_mem_eq_some Lstar hpropsT.1 e he
    have hstab : lookupMistake Lstar e.step e.tape =
        lookupMistake (fullRun M O (e.step + 1)).mistakes e.step e.tape :=
      fullRun_mistakes_prefix_stable M O (e.step + 1) T ht e.step (Nat.lt_succ_self e.step) e.tape
    have hfull := fullTapesLoop_lookup_at_step O e.step st.q w d pos' st.L st.R tape'
      p (Nat.le_refl p) st.s_obs st.Eo st.mistakes hprops.1 hprops.2.1 hprops.2.2 e.tape e.tape.isLt
    rw [hstab] at hlk
    have hfull' : (if d e.tape = 0 then none
        else if pos' e.tape < st.L e.tape ∨ st.R e.tape < pos' e.tape then none
        else if tape' e.tape (pos' e.tape) =
            O.pred_obs (fullTapesLoop O e.step st.q w d pos' st.L st.R tape' e.tape.val
              (Nat.le_of_lt e.tape.isLt) st.s_obs st.Eo st.mistakes).1 st.q w d e.tape
        then none else some (tape' e.tape (pos' e.tape))) = some e.sym := by
      rw [← hfull]; exact hlk
    by_cases hd0 : d e.tape = 0
    · simp only [hd0, ↓reduceIte] at hfull'; cases hfull'
    · simp only [hd0, ↓reduceIte] at hfull'
      by_cases hf : pos' e.tape < st.L e.tape ∨ st.R e.tape < pos' e.tape
      · simp only [hf, ↓reduceIte] at hfull'; cases hfull'
      · simp only [hf, ↓reduceIte] at hfull'
        by_cases heq : tape' e.tape (pos' e.tape) =
            O.pred_obs (fullTapesLoop O e.step st.q w d pos' st.L st.R tape' e.tape.val
              (Nat.le_of_lt e.tape.isLt) st.s_obs st.Eo st.mistakes).1 st.q w d e.tape
        · simp only [heq, ↓reduceIte] at hfull'; cases hfull'
        · simp only [heq, ↓reduceIte] at hfull'
          have hsym : tape' e.tape (pos' e.tape) = e.sym := Option.some.inj hfull'
          constructor
          · simp only [isBlindOldArrival, hbrT e.step (Nat.le_of_lt ht), FullState.toZeroTape]
            refine ⟨hd0, ?_, ?_⟩ <;> (simp only [st, d, pos'] at hf; omega)
          · simp only [blindPredAt, hbrT e.step (Nat.le_of_lt ht), FullState.toZeroTape,
              hobsEq e.step ht e.tape, ← hsym]
            exact heq
  · intro t i ht hold
    have hprops := fullRun_mistakes_props M O t
    let st := fullRun M O t
    let w := (M.delta st.q st.cur).2.1
    let d := (M.delta st.q st.cur).2.2
    let pos' : Fin p → Int := fun j => st.pos j + d j
    let tape' : Fin p → Int → Γ := fun j c => if st.pos j = c then w j else st.tape j c
    simp only [isBlindOldArrival, hbrT t (Nat.le_of_lt ht), FullState.toZeroTape] at hold
    rcases hold with ⟨hd0, hLle, hRle⟩
    have hd0' : d i ≠ 0 := hd0
    have hf : ¬(pos' i < st.L i ∨ st.R i < pos' i) := by
      simp only [pos', st, d]; omega
    have hrep_t := (replayWatchCell_agrees_with_fullRun M O Lstar t (fun s hs j =>
      fullRun_mistakes_prefix_stable M O t T (Nat.le_of_lt ht) s hs j)).2 i (pos' i)
    simp only [hbrT t (Nat.le_of_lt ht), FullState.toZeroTape]
    rw [show (fullRun M O t).pos i + (M.delta (fullRun M O t).q (fullRun M O t).cur).2.2 i = pos' i from rfl]
    rw [hrep_t]
    have hne : st.pos i ≠ pos' i := by simp only [pos', st, d]; omega
    have htape_eq : (fullRun M O t).tape i (pos' i) = tape' i (pos' i) := by
      simp only [tape', hne, ↓reduceIte]; rfl
    rw [htape_eq]
    simp only [blindClaimedAt, blindPredAt, hbrT t (Nat.le_of_lt ht), FullState.toZeroTape,
      hobsEq t ht i]
    rw [fullRun_mistakes_prefix_stable M O (t + 1) T ht t (Nat.lt_succ_self t) i]
    have hfull := fullTapesLoop_lookup_at_step O t st.q w d pos' st.L st.R tape'
      p (Nat.le_refl p) st.s_obs st.Eo st.mistakes hprops.1 hprops.2.1 hprops.2.2 i i.isLt
    change (match lookupMistake
        (fullTapesLoop O t st.q w d pos' st.L st.R tape' p (Nat.le_refl p)
          st.s_obs st.Eo st.mistakes).2.2 t i with
      | some a_ov => a_ov
      | none => O.pred_obs
          (fullTapesLoop O t st.q w d pos' st.L st.R tape' i.val (Nat.le_of_lt i.isLt)
            st.s_obs st.Eo st.mistakes).1 st.q w d i) = tape' i (pos' i)
    simp only [hfull, hd0', hf, ↓reduceIte]
    by_cases heq : tape' i (pos' i) =
        O.pred_obs (fullTapesLoop O t st.q w d pos' st.L st.R tape' i.val
          (Nat.le_of_lt i.isLt) st.s_obs st.Eo st.mistakes).1 st.q w d i
    · simp [heq]
    · simp [heq]

theorem validMistakeList_eq_fullRun {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs) (T : Nat)
    (L_cand : List (Mistake p Γ)) (hV : ValidMistakeList M O T L_cand) :
    L_cand = (fullRun M O T).mistakes := by
  rcases hV with ⟨hSorted, hBound, hGen, hWatch⟩
  have hPrefix : ∀ n : Nat, n ≤ T →
      ∀ s : Nat, s < n → ∀ j : Fin p,
        lookupMistake L_cand s j = lookupMistake (fullRun M O n).mistakes s j := by
    intro n
    induction n with
    | zero =>
      intro _ s hs; omega
    | succ n ih =>
      intro hnT
      have hPrev : ∀ s : Nat, s < n → ∀ j : Fin p,
          lookupMistake L_cand s j = lookupMistake (fullRun M O n).mistakes s j :=
        ih (Nat.le_of_succ_le hnT)
      have hrep := replayWatchCell_agrees_with_fullRun M O L_cand n hPrev
      have hbr_n : blindReplay M O L_cand n = (fullRun M O n).toZeroTape :=
        hrep.1 n (Nat.le_refl n)
      have hprops := fullRun_mistakes_props M O n
      let st := fullRun M O n
      let w := (M.delta st.q st.cur).2.1
      let d := (M.delta st.q st.cur).2.2
      let pos' : Fin p → Int := fun i => st.pos i + d i
      let tape' : Fin p → Int → Γ := fun i c => if st.pos i = c then w i else st.tape i c
      have hStepN : ∀ (k : Nat) (hk : k ≤ p),
          ∀ j : Fin p, j.val < k →
            lookupMistake L_cand n j = lookupMistake (fullRun M O (n + 1)).mistakes n j := by
        intro k hk
        induction k with
        | zero =>
          intro _ hj; omega
        | succ k ihk =>
          have hPrevK := ihk (Nat.le_of_succ_le hk)
          intro j hj
          by_cases hjk : j.val < k
          · exact hPrevK j hjk
          · have hjeq : j = ⟨k, hk⟩ := Fin.ext (show j.val = k by omega)
            subst hjeq
            have hobs_k : blindObsBefore M O L_cand n ⟨k, hk⟩ =
                (fullTapesLoop O n st.q w d pos' st.L st.R tape' k (Nat.le_of_succ_le hk)
                  st.s_obs st.Eo st.mistakes).1 := by
              simp only [blindObsBefore, hbr_n, FullState.toZeroTape]
              exact blindTapesLoop_obs_eq_full M O L_cand n k (Nat.le_of_succ_le hk) hPrevK
            have hpred_k : blindPredAt M O L_cand n ⟨k, hk⟩ =
                O.pred_obs (fullTapesLoop O n st.q w d pos' st.L st.R tape' k
                  (Nat.le_of_succ_le hk) st.s_obs st.Eo st.mistakes).1 st.q w d ⟨k, hk⟩ := by
              simp only [blindPredAt, hbr_n, FullState.toZeroTape, hobs_k]
              rfl
            have hfull := fullTapesLoop_lookup_at_step O n st.q w d pos' st.L st.R tape'
              p (Nat.le_refl p) st.s_obs st.Eo st.mistakes hprops.1 hprops.2.1 hprops.2.2
              ⟨k, hk⟩ hk
            have hfull_eq : lookupMistake (fullRun M O (n + 1)).mistakes n ⟨k, hk⟩ =
                (if d ⟨k, hk⟩ = 0 then none
                 else if pos' ⟨k, hk⟩ < st.L ⟨k, hk⟩ ∨ st.R ⟨k, hk⟩ < pos' ⟨k, hk⟩ then none
                 else if tape' ⟨k, hk⟩ (pos' ⟨k, hk⟩) = blindPredAt M O L_cand n ⟨k, hk⟩
                 then none else some (tape' ⟨k, hk⟩ (pos' ⟨k, hk⟩))) := by
              rw [hpred_k]; exact hfull
            rw [hfull_eq]
            by_cases hold : isBlindOldArrival M O L_cand n ⟨k, hk⟩
            · have hold' := hold
              simp only [isBlindOldArrival, hbr_n, FullState.toZeroTape] at hold'
              rcases hold' with ⟨hd0, hLle, hRle⟩
              have hd0' : d ⟨k, hk⟩ ≠ 0 := hd0
              have hf : ¬(pos' ⟨k, hk⟩ < st.L ⟨k, hk⟩ ∨ st.R ⟨k, hk⟩ < pos' ⟨k, hk⟩) := by
                change ¬((fullRun M O n).pos ⟨k, hk⟩ +
                  (M.delta (fullRun M O n).q (fullRun M O n).cur).2.2 ⟨k, hk⟩ < (fullRun M O n).L ⟨k, hk⟩ ∨
                  (fullRun M O n).R ⟨k, hk⟩ < (fullRun M O n).pos ⟨k, hk⟩ +
                  (M.delta (fullRun M O n).q (fullRun M O n).cur).2.2 ⟨k, hk⟩)
                omega
              simp only [hd0', hf, ↓reduceIte]
              have hcl := hWatch n ⟨k, hk⟩ hnT hold
              simp only [hbr_n, FullState.toZeroTape] at hcl
              rw [hrep.2 ⟨k, hk⟩ (pos' ⟨k, hk⟩)] at hcl
              have hne : st.pos ⟨k, hk⟩ ≠ pos' ⟨k, hk⟩ := by simp only [pos']; omega
              have htape_eq : (fullRun M O n).tape ⟨k, hk⟩ (pos' ⟨k, hk⟩) =
                  tape' ⟨k, hk⟩ (pos' ⟨k, hk⟩) := by
                simp only [tape', hne, ↓reduceIte]; rfl
              rw [htape_eq] at hcl
              cases hlk : lookupMistake L_cand n ⟨k, hk⟩ with
              | none =>
                simp only [blindClaimedAt, hlk] at hcl
                simp only [hcl.symm, ↓reduceIte]
              | some a_ov =>
                simp only [blindClaimedAt, hlk] at hcl
                have hmem := lookupMistake_eq_some_mem L_cand n ⟨k, hk⟩ a_ov hlk
                have hnePred : a_ov ≠ blindPredAt M O L_cand n ⟨k, hk⟩ := (hGen _ hmem).2
                rw [hcl] at hnePred
                simp only [hnePred, ↓reduceIte, hcl]
            · have hnone : lookupMistake L_cand n ⟨k, hk⟩ = none := by
                cases hlk : lookupMistake L_cand n ⟨k, hk⟩ with
                | none => rfl
                | some a_ov =>
                  have hmem := lookupMistake_eq_some_mem L_cand n ⟨k, hk⟩ a_ov hlk
                  exact False.elim (hold (hGen _ hmem).1)
              rw [hnone]
              simp only [isBlindOldArrival, hbr_n, FullState.toZeroTape] at hold
              by_cases hd0 : d ⟨k, hk⟩ = 0
              · simp only [hd0, ↓reduceIte]
              · have hf : pos' ⟨k, hk⟩ < st.L ⟨k, hk⟩ ∨ st.R ⟨k, hk⟩ < pos' ⟨k, hk⟩ := by
                  change (fullRun M O n).pos ⟨k, hk⟩ +
                    (M.delta (fullRun M O n).q (fullRun M O n).cur).2.2 ⟨k, hk⟩ < (fullRun M O n).L ⟨k, hk⟩ ∨
                    (fullRun M O n).R ⟨k, hk⟩ < (fullRun M O n).pos ⟨k, hk⟩ +
                    (M.delta (fullRun M O n).q (fullRun M O n).cur).2.2 ⟨k, hk⟩
                  have hd0' : (M.delta (fullRun M O n).q (fullRun M O n).cur).2.2 ⟨k, hk⟩ ≠ 0 := hd0
                  by_cases hL : (fullRun M O n).L ⟨k, hk⟩ ≤ (fullRun M O n).pos ⟨k, hk⟩ +
                    (M.delta (fullRun M O n).q (fullRun M O n).cur).2.2 ⟨k, hk⟩
                  · by_cases hR : (fullRun M O n).pos ⟨k, hk⟩ +
                      (M.delta (fullRun M O n).q (fullRun M O n).cur).2.2 ⟨k, hk⟩ ≤ (fullRun M O n).R ⟨k, hk⟩
                    · exact False.elim (hold ⟨hd0', hL, hR⟩)
                    · omega
                  · omega
                simp only [hd0, hf, ↓reduceIte]
      intro s hs j
      by_cases hsn : s < n
      · rw [hPrev s hsn j]
        exact (fullRun_mistakes_prefix_stable M O n (n + 1) (Nat.le_succ n) s hsn j).symm
      · have hseq : s = n := by omega
        subst hseq
        exact hStepN p (Nat.le_refl p) j j.isLt
  have hpropsT := fullRun_mistakes_props M O T
  apply strictSorted_eq_of_lookup_eq L_cand (fullRun M O T).mistakes hSorted hpropsT.1
  intro t i
  by_cases ht : t < T
  · exact hPrefix T (Nat.le_refl T) t ht i
  · have hn1 : lookupMistake L_cand t i = none :=
      lookupMistake_none_of_forall_ne L_cand t i (fun x hx hxk => by
        have := hBound x hx; omega)
    have hn2 : lookupMistake (fullRun M O T).mistakes t i = none :=
      lookupMistake_none_of_forall_ne (fullRun M O T).mistakes t i (fun x hx hxk => by
        have := hpropsT.2.1 x hx; omega)
    rw [hn1, hn2]

/-- Flagship Theorem 5 (`ag/65C` Theorem Z3-1 Part C — 2-Pass Verifier Completeness
    & Exact Uniqueness): `(fullRun M O T).mistakes` ALWAYS satisfies `ValidMistakeList M O T`,
    every valid list `L` equals `(fullRun M O T).mistakes`, and any two valid lists `L1, L2`
    satisfy `L1 = L2`. -/
theorem canonical_mistake_list_unique {p : Nat} {Q Γ S_obs : Type} [DecidableEq Γ]
    (M : Machine p Q Γ) (O : Observer p Q Γ S_obs) (T : Nat) :
    ValidMistakeList M O T (fullRun M O T).mistakes ∧
    (∀ L : List (Mistake p Γ), ValidMistakeList M O T L → L = (fullRun M O T).mistakes) ∧
    (∀ L1 L2 : List (Mistake p Γ),
      ValidMistakeList M O T L1 → ValidMistakeList M O T L2 → L1 = L2) := by
  refine ⟨fullRun_mistakes_valid M O T,
          fun L hL => validMistakeList_eq_fullRun M O T L hL,
          fun L1 L2 h1 h2 => ?_⟩
  rw [validMistakeList_eq_fullRun M O T L1 h1, validMistakeList_eq_fullRun M O T L2 h2]

-- ============================================================================
-- Section 6: Multi-Frontier Stars-and-Bars Conservation
--            (`multi_frontier_stars_and_bars_exact`, Theorem Z3-2B Core)
-- ============================================================================

def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

def sumUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n + 1 => sumUpTo f n + f (n + 1)

def shiftInvCount : Nat → Nat → Nat
  | 0, _ => 1
  | p + 1, E => sumUpTo (fun m => (m + 1) * shiftInvCount p (E - m)) E

def coordAwareCount : Nat → Nat → Nat
  | 0, _ => 1
  | p + 1, E => sumUpTo (fun m => (m + 1) * (m + 1) * coordAwareCount p (E - m)) E

theorem natChoose_lt_zero (n k : Nat) (h : n < k) : natChoose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [natChoose]
      rw [ih k' (by omega), ih (k' + 1) (by omega)]

theorem natChoose_self (k : Nat) : natChoose k k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [natChoose, ih, natChoose_lt_zero k (k + 1) (Nat.lt_succ_self k)]

theorem natChoose_succ_one (m : Nat) : natChoose (m + 1) 1 = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep : natChoose (m + 1 + 1) 1 = natChoose (m + 1) 0 + natChoose (m + 1) 1 := rfl
    rw [hstep, ih]
    change 1 + (m + 1) = m + 1 + 1
    omega

theorem natChoose_succ_two (m : Nat) : 2 * natChoose (m + 2) 2 = (m + 2) * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep : natChoose (m + 1 + 2) 2 = natChoose (m + 2) 1 + natChoose (m + 2) 2 := rfl
    rw [hstep, natChoose_succ_one (m + 1), Nat.mul_add, ih]
    calc
      2 * (m + 1 + 1) + (m + 2) * (m + 1)
          = (m + 2) * 2 + (m + 2) * (m + 1) := by rw [Nat.mul_comm 2 (m + 2)]
      _ = (m + 2) * (2 + (m + 1)) := by rw [← Nat.mul_add]
      _ = (m + 1 + 2) * (m + 1 + 1) := by
          rw [Nat.mul_comm]
          have h1 : 2 + (m + 1) = m + 1 + 2 := by omega
          rw [h1]

theorem coordAware_base_bound (m : Nat) :
    (m + 1) * (m + 1) ≤ 2 * natChoose (m + 2) 2 := by
  rw [natChoose_succ_two]
  exact Nat.mul_le_mul_right (m + 1) (Nat.le_succ (m + 1))

theorem sumUpTo_congr (f g : Nat → Nat) (E : Nat) (h : ∀ m, m ≤ E → f m = g m) :
    sumUpTo f E = sumUpTo g E := by
  induction E with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ E ih =>
    simp only [sumUpTo]
    rw [ih (fun m hm => h m (Nat.le_trans hm (Nat.le_succ E))), h (E + 1) (Nat.le_refl _)]

theorem sumUpTo_le (f g : Nat → Nat) (E : Nat) (h : ∀ m, m ≤ E → f m ≤ g m) :
    sumUpTo f E ≤ sumUpTo g E := by
  induction E with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ E ih =>
    simp only [sumUpTo]
    exact Nat.add_le_add (ih (fun m hm => h m (Nat.le_trans hm (Nat.le_succ E))))
      (h (E + 1) (Nat.le_refl _))

theorem sumUpTo_add (f g : Nat → Nat) (E : Nat) :
    sumUpTo (fun m => f m + g m) E = sumUpTo f E + sumUpTo g E := by
  induction E with
  | zero => rfl
  | succ E ih =>
    simp only [sumUpTo, ih]
    omega

theorem sumUpTo_mul_left (c : Nat) (f : Nat → Nat) (E : Nat) :
    sumUpTo (fun m => c * f m) E = c * sumUpTo f E := by
  induction E with
  | zero => rfl
  | succ E ih =>
    simp only [sumUpTo, ih, Nat.mul_add]

theorem hockey_stick (k E : Nat) :
    sumUpTo (fun m => natChoose (m + k) k) E = natChoose (E + k + 1) (k + 1) := by
  induction E with
  | zero =>
    simp only [sumUpTo, Nat.zero_add, natChoose_self]
  | succ E ih =>
    simp only [sumUpTo, ih]
    have h1 : E + 1 + k + 1 = (E + k + 1) + 1 := by omega
    have h2 : E + 1 + k = E + k + 1 := by omega
    rw [h1, h2]
    simp only [natChoose]
    omega

theorem choose_convolution (a b E : Nat) :
    sumUpTo (fun m => natChoose (m + a) a * natChoose (E - m + b) b) E =
      natChoose (E + a + b + 1) (a + b + 1) := by
  induction b generalizing E with
  | zero =>
    have h1 : sumUpTo (fun m => natChoose (m + a) a * natChoose (E - m + 0) 0) E =
        sumUpTo (fun m => natChoose (m + a) a) E := by
      apply sumUpTo_congr
      intro m _
      simp [natChoose]
    rw [h1, hockey_stick a E]
  | succ b ihb =>
    induction E with
    | zero =>
      simp only [sumUpTo, Nat.sub_zero, Nat.zero_add, natChoose_self, Nat.mul_one]
    | succ E ihE =>
      simp only [sumUpTo, Nat.sub_self, Nat.zero_add, natChoose_self, Nat.mul_one]
      have hsplit : sumUpTo (fun m => natChoose (m + a) a * natChoose (E + 1 - m + (b + 1)) (b + 1)) E =
          sumUpTo (fun m => natChoose (m + a) a * natChoose (E + 1 - m + b) b +
                            natChoose (m + a) a * natChoose (E - m + (b + 1)) (b + 1)) E := by
        apply sumUpTo_congr
        intro m hm
        have hsub : E + 1 - m + (b + 1) = (E - m + b + 1) + 1 := by omega
        have hsub1 : E + 1 - m + b = E - m + b + 1 := by omega
        have hsub2 : E - m + (b + 1) = E - m + b + 1 := by omega
        rw [hsub, hsub1, hsub2, natChoose, Nat.mul_add]
      rw [hsplit, sumUpTo_add, ihE]
      have hfirst : sumUpTo (fun m => natChoose (m + a) a * natChoose (E + 1 - m + b) b) E +
          natChoose (E + 1 + a) a =
          sumUpTo (fun m => natChoose (m + a) a * natChoose (E + 1 - m + b) b) (E + 1) := by
        simp only [sumUpTo, Nat.sub_self, Nat.zero_add, natChoose_self, Nat.mul_one]
      have hreord : sumUpTo (fun m => natChoose (m + a) a * natChoose (E + 1 - m + b) b) E +
          natChoose (E + a + (b + 1) + 1) (a + (b + 1) + 1) + natChoose (E + 1 + a) a =
          (sumUpTo (fun m => natChoose (m + a) a * natChoose (E + 1 - m + b) b) E +
            natChoose (E + 1 + a) a) +
          natChoose (E + a + (b + 1) + 1) (a + (b + 1) + 1) := by omega
      rw [hreord, hfirst, ihb (E + 1)]
      have hn : E + 1 + a + (b + 1) + 1 = (E + 1 + a + b + 1) + 1 := by omega
      have hk : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
      have hn2 : E + a + (b + 1) + 1 = E + 1 + a + b + 1 := by omega
      rw [hn, hk, hn2]
      rfl

-- Grounded Multi-Frontier Configuration Predicates & Duplicate-Free Enumerations

def NoDup {α : Type u} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

theorem noDup_append {α : Type u} (xs ys : List α)
    (hx : NoDup xs) (hy : NoDup ys) (hdisj : ∀ a, a ∈ xs → a ∉ ys) :
    NoDup (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a rest ih =>
    rcases hx with ⟨hnot, hrest⟩
    refine ⟨?_, ih hrest (fun b hb => hdisj b (List.mem_cons_of_mem a hb))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hnot h1
    · exact hdisj a (List.mem_cons_self ..) h2

theorem noDup_map {α : Type u} {β : Type v} (f : α → β)
    (hinj : ∀ x y, f x = f y → x = y) (xs : List α) (hx : NoDup xs) :
    NoDup (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    rcases hx with ⟨hnot, hrest⟩
    refine ⟨?_, ih hrest⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    have hba : b = a := hinj b a hfb
    subst hba
    exact hnot hb

def concatUpTo {α : Type u} (f : Nat → List α) : Nat → List α
  | 0 => f 0
  | n + 1 => concatUpTo f n ++ f (n + 1)

theorem length_concatUpTo {α : Type u} (f : Nat → List α) (n : Nat) :
    (concatUpTo f n).length = sumUpTo (fun m => (f m).length) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [concatUpTo, List.length_append, sumUpTo, ih]

theorem mem_concatUpTo {α : Type u} (f : Nat → List α) (n : Nat) (x : α) :
    x ∈ concatUpTo f n ↔ ∃ m : Nat, m ≤ n ∧ x ∈ f m := by
  induction n with
  | zero =>
    simp only [concatUpTo]
    constructor
    · intro hx; exact ⟨0, Nat.le_refl 0, hx⟩
    · rintro ⟨m, hm, hx⟩
      have hm0 : m = 0 := Nat.le_zero.mp hm
      subst hm0; exact hx
  | succ n ih =>
    simp only [concatUpTo, List.mem_append, ih]
    constructor
    · rintro (⟨m, hm, hx⟩ | hx)
      · exact ⟨m, Nat.le_trans hm (Nat.le_succ n), hx⟩
      · exact ⟨n + 1, Nat.le_refl (n + 1), hx⟩
    · rintro ⟨m, hm, hx⟩
      by_cases hlast : m = n + 1
      · subst hlast; exact Or.inr hx
      · exact Or.inl ⟨m, by omega, hx⟩

theorem noDup_concatUpTo {α : Type u} (f : Nat → List α) (n : Nat)
    (hnd : ∀ m, m ≤ n → NoDup (f m))
    (hdisj : ∀ m1 m2, m1 ≤ n → m2 ≤ n → m1 ≠ m2 → ∀ x, x ∈ f m1 → x ∉ f m2) :
    NoDup (concatUpTo f n) := by
  induction n with
  | zero => exact hnd 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [concatUpTo]
    apply noDup_append
    · exact ih (fun m hm => hnd m (Nat.le_trans hm (Nat.le_succ n)))
        (fun m1 m2 h1 h2 hne => hdisj m1 m2 (Nat.le_trans h1 (Nat.le_succ n))
          (Nat.le_trans h2 (Nat.le_succ n)) hne)
    · exact hnd (n + 1) (Nat.le_refl (n + 1))
    · intro x hx
      rcases (mem_concatUpTo f n x).mp hx with ⟨m, hm, hxm⟩
      exact hdisj m (n + 1) (Nat.le_trans hm (Nat.le_succ n)) (Nat.le_refl (n + 1))
        (by omega) x hxm

def consAll {α : Type u} : List α → List (List α) → List (List α)
  | [], _ => []
  | h :: hs, tails => tails.map (fun t => h :: t) ++ consAll hs tails

theorem length_consAll {α : Type u} (hs : List α) (ts : List (List α)) :
    (consAll hs ts).length = hs.length * ts.length := by
  induction hs with
  | nil => simp [consAll]
  | cons h rest ih =>
    simp only [consAll, List.length_append, List.length_map, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem mem_consAll {α : Type u} (hs : List α) (ts : List (List α)) (xs : List α) :
    xs ∈ consAll hs ts ↔ ∃ h t, h ∈ hs ∧ t ∈ ts ∧ xs = h :: t := by
  induction hs with
  | nil =>
    simp only [consAll, List.not_mem_nil, false_and, exists_false]
  | cons h rest ih =>
    simp only [consAll, List.mem_append, List.mem_map, ih, List.mem_cons]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨h', t, hh', ht, rfl⟩)
      · exact ⟨h, t, Or.inl rfl, ht, rfl⟩
      · exact ⟨h', t, Or.inr hh', ht, rfl⟩
    · rintro ⟨h', t, rfl | hh', ht, rfl⟩
      · exact Or.inl ⟨t, ht, rfl⟩
      · exact Or.inr ⟨h', t, hh', ht, rfl⟩

theorem noDup_consAll {α : Type u} (hs : List α) (ts : List (List α))
    (hhs : NoDup hs) (hts : NoDup ts) : NoDup (consAll hs ts) := by
  induction hs with
  | nil => trivial
  | cons h rest ih =>
    rcases hhs with ⟨hnot, hrest⟩
    simp only [consAll]
    apply noDup_append
    · exact noDup_map (fun t => h :: t) (fun _ _ heq => List.cons.inj heq |>.2) ts hts
    · exact ih hrest
    · intro xs hxs hmem
      rcases List.mem_map.mp hxs with ⟨t, _, rfl⟩
      rcases (mem_consAll rest ts (h :: t)).mp hmem with ⟨h', t', hh', _, heq⟩
      have hheq : h = h' := (List.cons.inj heq).1
      subst hheq
      exact hnot hh'

theorem sumUpTo_const (c n : Nat) : sumUpTo (fun _ => c) n = (n + 1) * c := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih =>
    simp only [sumUpTo, ih]
    rw [Nat.add_mul (n + 1) 1 c, Nat.one_mul]

def sumShiftInv : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: rest => (a + b) + sumShiftInv rest

def ValidShiftInvConfig (p E : Nat) (cfg : List (Nat × Nat)) : Prop :=
  cfg.length = p ∧ sumShiftInv cfg ≤ E

def enumShiftInv1 (m : Nat) : List (Nat × Nat) :=
  concatUpTo (fun a => [(a, m - a)]) m

theorem enumShiftInv1_length (m : Nat) : (enumShiftInv1 m).length = m + 1 := by
  simp only [enumShiftInv1, length_concatUpTo, List.length_singleton, sumUpTo_const, Nat.mul_one]

theorem enumShiftInv1_mem (m : Nat) (ab : Nat × Nat) :
    ab ∈ enumShiftInv1 m ↔ ab.1 + ab.2 = m := by
  simp only [enumShiftInv1, mem_concatUpTo, List.mem_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩
    omega
  · intro hsum
    refine ⟨ab.1, by omega, ?_⟩
    cases ab with
    | mk a b =>
      simp only at hsum ⊢
      congr 1
      omega

theorem enumShiftInv1_noDup (m : Nat) : NoDup (enumShiftInv1 m) := by
  apply noDup_concatUpTo
  · intro a _
    exact ⟨by simp, trivial⟩
  · intro a1 a2 _ _ hne x hx1 hx2
    simp only [List.mem_singleton] at hx1 hx2
    rw [hx1] at hx2
    have := (Prod.mk.inj hx2).1
    exact hne this

def enumShiftInv : Nat → Nat → List (List (Nat × Nat))
  | 0, _ => [[]]
  | p + 1, E => concatUpTo (fun m => consAll (enumShiftInv1 m) (enumShiftInv p (E - m))) E

theorem enumShiftInv_props (p E : Nat) :
    NoDup (enumShiftInv p E) ∧
    (∀ cfg, cfg ∈ enumShiftInv p E ↔ ValidShiftInvConfig p E cfg) ∧
    (enumShiftInv p E).length = shiftInvCount p E := by
  induction p generalizing E with
  | zero =>
    refine ⟨⟨by simp, trivial⟩, ?_, rfl⟩
    intro cfg
    simp only [enumShiftInv, List.mem_singleton, ValidShiftInvConfig]
    constructor
    · rintro rfl; exact ⟨rfl, Nat.zero_le E⟩
    · rintro ⟨hlen, _⟩
      cases cfg with
      | nil => rfl
      | cons _ _ => simp at hlen
  | succ p ih =>
    have hnd : NoDup (enumShiftInv (p + 1) E) := by
      simp only [enumShiftInv]
      apply noDup_concatUpTo
      · intro m _
        exact noDup_consAll _ _ (enumShiftInv1_noDup m) (ih (E - m)).1
      · intro m1 m2 _ _ hne cfg h1 h2
        rcases (mem_consAll _ _ cfg).mp h1 with ⟨ab1, t1, hab1, _, rfl⟩
        rcases (mem_consAll _ _ (ab1 :: t1)).mp h2 with ⟨ab2, t2, hab2, _, heq⟩
        have habEq : ab1 = ab2 := (List.cons.inj heq).1
        subst habEq
        have hs1 := (enumShiftInv1_mem m1 ab1).mp hab1
        have hs2 := (enumShiftInv1_mem m2 ab1).mp hab2
        omega
    have hmem : ∀ cfg, cfg ∈ enumShiftInv (p + 1) E ↔ ValidShiftInvConfig (p + 1) E cfg := by
      intro cfg
      simp only [enumShiftInv, mem_concatUpTo, mem_consAll, ValidShiftInvConfig]
      constructor
      · rintro ⟨m, hm, ab, t, hab, ht, rfl⟩
        have hsum := (enumShiftInv1_mem m ab).mp hab
        rcases ((ih (E - m)).2.1 t).mp ht with ⟨htlen, htsum⟩
        cases ab with
        | mk a b =>
          simp only [List.length_cons, sumShiftInv] at hsum ⊢
          exact ⟨by omega, by omega⟩
      · rintro ⟨hlen, hsum⟩
        cases cfg with
        | nil => simp at hlen
        | cons ab t =>
          cases ab with
          | mk a b =>
            simp only [List.length_cons, sumShiftInv] at hlen hsum
            refine ⟨a + b, by omega, (a, b), t,
              (enumShiftInv1_mem (a + b) (a, b)).mpr rfl,
              ((ih (E - (a + b))).2.1 t).mpr ⟨by omega, by omega⟩, rfl⟩
    have hlen : (enumShiftInv (p + 1) E).length = shiftInvCount (p + 1) E := by
      simp only [enumShiftInv, shiftInvCount, length_concatUpTo]
      apply sumUpTo_congr
      intro m _
      rw [length_consAll, enumShiftInv1_length, (ih (E - m)).2.2]
    exact ⟨hnd, hmem, hlen⟩

def ValidCoordTriple (tr : Int × Int × Int) : Prop :=
  tr.1 ≤ 0 ∧ 0 ≤ tr.2.2 ∧ tr.1 ≤ tr.2.1 ∧ tr.2.1 ≤ tr.2.2

def sumCoordAware : List (Int × Int × Int) → Nat
  | [] => 0
  | tr :: rest => (tr.2.2 - tr.1).toNat + sumCoordAware rest

def ValidCoordAwareConfig (p E : Nat) (cfg : List (Int × Int × Int)) : Prop :=
  cfg.length = p ∧ (∀ tr ∈ cfg, ValidCoordTriple tr) ∧ sumCoordAware cfg ≤ E

def enumCoordAware1 (m : Nat) : List (Int × Int × Int) :=
  concatUpTo (fun l =>
    concatUpTo (fun k =>
      [(-(l : Int), -(l : Int) + (k : Int), -(l : Int) + (m : Int))]) m) m

theorem enumCoordAware1_length (m : Nat) :
    (enumCoordAware1 m).length = (m + 1) * (m + 1) := by
  simp only [enumCoordAware1, length_concatUpTo, List.length_singleton, sumUpTo_const, Nat.mul_one]

theorem enumCoordAware1_mem (m : Nat) (tr : Int × Int × Int) :
    tr ∈ enumCoordAware1 m ↔ ValidCoordTriple tr ∧ (tr.2.2 - tr.1).toNat = m := by
  simp only [enumCoordAware1, mem_concatUpTo, List.mem_singleton]
  constructor
  · rintro ⟨l, hl, k, hk, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [ValidCoordTriple]; omega
    · simp only; omega
  · rintro ⟨hvalid, hspan⟩
    rcases tr with ⟨L, pos, R⟩
    simp only [ValidCoordTriple] at hvalid
    simp only at hspan
    refine ⟨(-L).toNat, by omega, (pos - L).toNat, by omega, ?_⟩
    have hL : -(((-L).toNat : Nat) : Int) = L := by omega
    have hpos : L + (((pos - L).toNat : Nat) : Int) = pos := by omega
    have hR : L + (m : Int) = R := by omega
    rw [hL, hpos, hR]

theorem enumCoordAware1_noDup (m : Nat) : NoDup (enumCoordAware1 m) := by
  apply noDup_concatUpTo
  · intro l _
    apply noDup_concatUpTo
    · intro k _
      exact ⟨by simp, trivial⟩
    · intro k1 k2 _ _ hne x hx1 hx2
      simp only [List.mem_singleton] at hx1 hx2
      rw [hx1] at hx2
      have hmid := (Prod.mk.inj (Prod.mk.inj hx2).2).1
      omega
  · intro l1 l2 _ _ hne x hx1 hx2
    rcases (mem_concatUpTo _ m x).mp hx1 with ⟨k1, _, hk1⟩
    rcases (mem_concatUpTo _ m x).mp hx2 with ⟨k2, _, hk2⟩
    simp only [List.mem_singleton] at hk1 hk2
    rw [hk1] at hk2
    have hfst := (Prod.mk.inj hk2).1
    omega

def enumCoordAware : Nat → Nat → List (List (Int × Int × Int))
  | 0, _ => [[]]
  | p + 1, E => concatUpTo (fun m => consAll (enumCoordAware1 m) (enumCoordAware p (E - m))) E

theorem enumCoordAware_props (p E : Nat) :
    NoDup (enumCoordAware p E) ∧
    (∀ cfg, cfg ∈ enumCoordAware p E ↔ ValidCoordAwareConfig p E cfg) ∧
    (enumCoordAware p E).length = coordAwareCount p E := by
  induction p generalizing E with
  | zero =>
    refine ⟨⟨by simp, trivial⟩, ?_, rfl⟩
    intro cfg
    simp only [enumCoordAware, List.mem_singleton, ValidCoordAwareConfig]
    constructor
    · rintro rfl; exact ⟨rfl, (fun _ h => by cases h), Nat.zero_le E⟩
    · rintro ⟨hlen, _, _⟩
      cases cfg with
      | nil => rfl
      | cons _ _ => simp at hlen
  | succ p ih =>
    have hnd : NoDup (enumCoordAware (p + 1) E) := by
      simp only [enumCoordAware]
      apply noDup_concatUpTo
      · intro m _
        exact noDup_consAll _ _ (enumCoordAware1_noDup m) (ih (E - m)).1
      · intro m1 m2 _ _ hne cfg h1 h2
        rcases (mem_consAll _ _ cfg).mp h1 with ⟨tr1, t1, htr1, _, rfl⟩
        rcases (mem_consAll _ _ (tr1 :: t1)).mp h2 with ⟨tr2, t2, htr2, _, heq⟩
        have htrEq : tr1 = tr2 := (List.cons.inj heq).1
        subst htrEq
        have hs1 := ((enumCoordAware1_mem m1 tr1).mp htr1).2
        have hs2 := ((enumCoordAware1_mem m2 tr1).mp htr2).2
        omega
    have hmem : ∀ cfg, cfg ∈ enumCoordAware (p + 1) E ↔ ValidCoordAwareConfig (p + 1) E cfg := by
      intro cfg
      simp only [enumCoordAware, mem_concatUpTo, mem_consAll, ValidCoordAwareConfig]
      constructor
      · rintro ⟨m, hm, tr, t, htr, ht, rfl⟩
        rcases (enumCoordAware1_mem m tr).mp htr with ⟨hvt, hsp⟩
        rcases ((ih (E - m)).2.1 t).mp ht with ⟨htlen, htv, htsum⟩
        refine ⟨by simp [htlen], ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact hvt
          · exact htv x hxt
        · simp only [sumCoordAware]; omega
      · rintro ⟨hlen, hval, hsum⟩
        cases cfg with
        | nil => simp at hlen
        | cons tr t =>
          simp only [List.length_cons, sumCoordAware] at hlen hsum
          refine ⟨(tr.2.2 - tr.1).toNat, by omega, tr, t,
            (enumCoordAware1_mem _ tr).mpr ⟨hval tr (List.mem_cons_self ..), rfl⟩,
            ((ih (E - (tr.2.2 - tr.1).toNat)).2.1 t).mpr
              ⟨by omega, fun x hx => hval x (List.mem_cons_of_mem tr hx), by omega⟩,
            rfl⟩
    have hlen : (enumCoordAware (p + 1) E).length = coordAwareCount (p + 1) E := by
      simp only [enumCoordAware, coordAwareCount, length_concatUpTo]
      apply sumUpTo_congr
      intro m _
      rw [length_consAll, enumCoordAware1_length, (ih (E - m)).2.2]
    exact ⟨hnd, hmem, hlen⟩

-- Trajectory-to-Configuration Bridge (connecting Section 2 to Section 6)

def trajToShiftInv {p : Nat} (D : Fin p → Nat → Int) (t : Nat) : List (Nat × Nat) :=
  match p with
  | 0 => []
  | p' + 1 =>
      let iLast : Fin (p' + 1) := ⟨p', Nat.lt_succ_self p'⟩
      let a := (headPos (D iLast) t - leftFrontier (D iLast) t).toNat
      let b := (rightFrontier (D iLast) t - headPos (D iLast) t).toNat
      (a, b) :: trajToShiftInv (fun i : Fin p' => D i.castSucc) t

def trajToCoordAware {p : Nat} (D : Fin p → Nat → Int) (t : Nat) :
    List (Int × Int × Int) :=
  match p with
  | 0 => []
  | p' + 1 =>
      let iLast : Fin (p' + 1) := ⟨p', Nat.lt_succ_self p'⟩
      (leftFrontier (D iLast) t, headPos (D iLast) t, rightFrontier (D iLast) t) ::
        trajToCoordAware (fun i : Fin p' => D i.castSucc) t

theorem trajToShiftInv_props {p : Nat} (D : Fin p → Nat → Int)
    (hD : ∀ i, UnitMoves (D i)) (t : Nat) :
    (trajToShiftInv D t).length = p ∧
    sumShiftInv (trajToShiftInv D t) = sumFin (fun i => firstBlankCount (D i) t) := by
  induction p with
  | zero => exact ⟨rfl, rfl⟩
  | succ p' ih =>
    rcases ih (fun i => D i.castSucc) (fun i => hD i.castSucc) with ⟨hlen, hsum⟩
    let iLast : Fin (p' + 1) := ⟨p', Nat.lt_succ_self p'⟩
    have hcons := (first_blank_conservation_exact (D iLast) (hD iLast) t).1
    have hpos := headPos_in_frontier (D iLast) t
    simp only [trajToShiftInv, List.length_cons, sumShiftInv, sumFin]
    refine ⟨by omega, ?_⟩
    rw [hsum]
    change (headPos (D iLast) t - leftFrontier (D iLast) t).toNat +
        (rightFrontier (D iLast) t - headPos (D iLast) t).toNat +
        sumFin (fun i : Fin p' => firstBlankCount (D i.castSucc) t) =
      sumFin (fun i : Fin p' => firstBlankCount (D i.castSucc) t) +
        firstBlankCount (D iLast) t
    omega

theorem trajToCoordAware_props {p : Nat} (D : Fin p → Nat → Int)
    (hD : ∀ i, UnitMoves (D i)) (t : Nat) :
    (trajToCoordAware D t).length = p ∧
    (∀ tr ∈ trajToCoordAware D t, ValidCoordTriple tr) ∧
    sumCoordAware (trajToCoordAware D t) = sumFin (fun i => firstBlankCount (D i) t) := by
  induction p with
  | zero => exact ⟨rfl, (fun _ h => by cases h), rfl⟩
  | succ p' ih =>
    rcases ih (fun i => D i.castSucc) (fun i => hD i.castSucc) with ⟨hlen, hval, hsum⟩
    let iLast : Fin (p' + 1) := ⟨p', Nat.lt_succ_self p'⟩
    have hcons := (first_blank_conservation_exact (D iLast) (hD iLast) t).1
    have hpos := headPos_in_frontier (D iLast) t
    have hzero := zero_in_frontier (D iLast) t
    simp only [trajToCoordAware, List.length_cons, sumCoordAware, sumFin]
    refine ⟨by omega, ?_, ?_⟩
    · intro tr htr
      rcases List.mem_cons.mp htr with rfl | hrest
      · exact ⟨hzero.1, hzero.2, hpos.1, hpos.2⟩
      · exact hval tr hrest
    · rw [hsum]
      change (rightFrontier (D iLast) t - leftFrontier (D iLast) t).toNat +
          sumFin (fun i : Fin p' => firstBlankCount (D i.castSucc) t) =
        sumFin (fun i : Fin p' => firstBlankCount (D i.castSucc) t) +
          firstBlankCount (D iLast) t
      omega

/-- Flagship Theorem 6 (`ag/65C` Theorem Z3-2B Grounded Multi-Frontier Stars-and-Bars):
    For ALL tape counts `p : Nat` and ALL fresh-blank budgets `E : Nat`:
    1. Exact duplicate-free enumeration & stars-and-bars identity (shift-invariant):
         `NoDup (enumShiftInv p E)`, exact membership `ValidShiftInvConfig p E`,
         `(enumShiftInv p E).length = shiftInvCount p E = natChoose (E + 2 * p) (2 * p)`.
    2. Exact duplicate-free enumeration & stars-and-bars upper bound (coordinate-aware):
         `NoDup (enumCoordAware p E)`, exact membership `ValidCoordAwareConfig p E`,
         `(enumCoordAware p E).length = coordAwareCount p E ≤ 2 ^ p * natChoose (E + 3 * p) (3 * p)`.
    3. Trajectory-to-configuration bridge: EVERY `p`-tape unit-step trajectory `D` with
       total first-blank count `∑ E_{f,i}(t) ≤ E` lands inside both enumerated sets. -/
theorem multi_frontier_stars_and_bars_exact (p E : Nat) :
    NoDup (enumShiftInv p E) ∧
    (∀ cfg, cfg ∈ enumShiftInv p E ↔ ValidShiftInvConfig p E cfg) ∧
    (enumShiftInv p E).length = shiftInvCount p E ∧
    shiftInvCount p E = natChoose (E + 2 * p) (2 * p) ∧
    NoDup (enumCoordAware p E) ∧
    (∀ cfg, cfg ∈ enumCoordAware p E ↔ ValidCoordAwareConfig p E cfg) ∧
    (enumCoordAware p E).length = coordAwareCount p E ∧
    coordAwareCount p E ≤ 2 ^ p * natChoose (E + 3 * p) (3 * p) ∧
    (∀ (D : Fin p → Nat → Int), (∀ i, UnitMoves (D i)) → ∀ t : Nat,
      sumFin (fun i => firstBlankCount (D i) t) ≤ E →
        trajToShiftInv D t ∈ enumShiftInv p E ∧
        trajToCoordAware D t ∈ enumCoordAware p E) := by
  have hnums : ∀ p E : Nat,
      shiftInvCount p E = natChoose (E + 2 * p) (2 * p) ∧
      coordAwareCount p E ≤ 2 ^ p * natChoose (E + 3 * p) (3 * p) := by
    intro p' E'
    induction p' generalizing E' with
    | zero =>
      simp [shiftInvCount, coordAwareCount, natChoose]
    | succ p' ih =>
      constructor
      · simp only [shiftInvCount]
        have hcongr : sumUpTo (fun m => (m + 1) * shiftInvCount p' (E' - m)) E' =
            sumUpTo (fun m => natChoose (m + 1) 1 * natChoose (E' - m + 2 * p') (2 * p')) E' := by
          apply sumUpTo_congr
          intro m _
          rw [natChoose_succ_one, (ih (E' - m)).1]
        rw [hcongr, choose_convolution 1 (2 * p') E']
        have hn : E' + 1 + 2 * p' + 1 = E' + 2 * (p' + 1) := by omega
        have hk : 1 + 2 * p' + 1 = 2 * (p' + 1) := by omega
        rw [hn, hk]
      · simp only [coordAwareCount]
        have hle : sumUpTo (fun m => (m + 1) * (m + 1) * coordAwareCount p' (E' - m)) E' ≤
            sumUpTo (fun m => 2 ^ (p' + 1) *
              (natChoose (m + 2) 2 * natChoose (E' - m + 3 * p') (3 * p'))) E' := by
          apply sumUpTo_le
          intro m _
          have hbase := coordAware_base_bound m
          have hrec := (ih (E' - m)).2
          have hmul := Nat.mul_le_mul hbase hrec
          have hrew : 2 * natChoose (m + 2) 2 * (2 ^ p' * natChoose (E' - m + 3 * p') (3 * p')) =
              2 ^ (p' + 1) * (natChoose (m + 2) 2 * natChoose (E' - m + 3 * p') (3 * p')) := by
            rw [Nat.pow_succ]
            calc
              2 * natChoose (m + 2) 2 * (2 ^ p' * natChoose (E' - m + 3 * p') (3 * p'))
                  = (2 * 2 ^ p') * (natChoose (m + 2) 2 * natChoose (E' - m + 3 * p') (3 * p')) := by
                    rw [Nat.mul_assoc, Nat.mul_left_comm (natChoose (m + 2) 2) (2 ^ p'), ← Nat.mul_assoc]
              _ = (2 ^ p' * 2) * (natChoose (m + 2) 2 * natChoose (E' - m + 3 * p') (3 * p')) := by
                    rw [Nat.mul_comm 2 (2 ^ p')]
          rw [← hrew]
          exact hmul
        rw [sumUpTo_mul_left, choose_convolution 2 (3 * p') E'] at hle
        have hn : E' + 2 + 3 * p' + 1 = E' + 3 * (p' + 1) := by omega
        have hk : 2 + 3 * p' + 1 = 3 * (p' + 1) := by omega
        rw [hn, hk] at hle
        exact hle
  rcases enumShiftInv_props p E with ⟨hndS, hmemS, hlenS⟩
  rcases enumCoordAware_props p E with ⟨hndC, hmemC, hlenC⟩
  rcases hnums p E with ⟨hEqS, hLeC⟩
  refine ⟨hndS, hmemS, hlenS, hEqS, hndC, hmemC, hlenC, hLeC, ?_⟩
  intro D hD t hEf
  rcases trajToShiftInv_props D hD t with ⟨hlS, hsS⟩
  rcases trajToCoordAware_props D hD t with ⟨hlC, hvC, hsC⟩
  exact ⟨(hmemS _).mpr ⟨hlS, by omega⟩, (hmemC _).mpr ⟨hlC, hvC, by omega⟩⟩

end RereadSpaceSpectrum

#print axioms RereadSpaceSpectrum.contiguous_frontier_exact
#print axioms RereadSpaceSpectrum.first_blank_conservation_exact
#print axioms RereadSpaceSpectrum.zero_tape_watch_cell_exact
#print axioms RereadSpaceSpectrum.online_zero_tape_sim_exact
#print axioms RereadSpaceSpectrum.canonical_mistake_list_unique
#print axioms RereadSpaceSpectrum.multi_frontier_stars_and_bars_exact
