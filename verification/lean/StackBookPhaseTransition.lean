/-
  StackBookPhaseTransition.lean
  =============================
  Pure Lean 4.37.1 (zero Mathlib, zero `import`s, zero `sorry`, zero `admit`,
  zero `axiom`, zero `unsafe`, zero `partial`, zero `opaque`, zero `native_decide`,
  standard axioms only!) formal mechanization of Paper 11 Sections 4–5
  (Crossing-Depth SAT/PH Exclusions, Two-Date CBPO, and Stack-Book Phase Transition):

    1. `thm_lifo_noncrossing` (Paper 11 Section 5, 1-Stack Outerplanarity):
       In ANY valid 1-stack LIFO trace, every pop produces a matched arc
       (`arcs.length = popCount ops`), no two matched (push, pop) arcs cross,
       and distinct arcs are strictly laminar (disjoint or nested) -- certifying
       1-page outerplanarity.
    2. `thm_two_stack_bipartite_pages` (Paper 11 Section 5, 2-Page Book):
       In ANY valid 2-stack LIFO trace, all `popCount ops` matched arcs partition
       disjointly into Stack 1 (Page 1) and Stack 2 (Page 2), each pairwise
       non-crossing and laminar -- certifying 2-page planar book embeddability.
    3. `thm_p3_m8_k33_minor` (Paper 11 Section 5, 3-Stack K_{3,3} Minor):
       Exact 8-contact 3-stack `BalancedLIFO` schedule with spine + matched arcs
       `{(0,7), (1,4), (2,5), (3,6)}` and verified K_{3,3} minor on branch sets
       `A = [{0,1}, {3}, {5}]`, `B = [{2}, {4}, {6,7}]` (disjoint, connected,
       all 9 bipartite edges present).
    4. `thm_radix2_three_stack_stable` (Paper 11 Section 5, 3-Stack Radix-2):
       LSB-first double-reversal 3-stack radix-2 pass satisfies exact partition
       `L.filter (!bit) ++ L.filter bit`, preserves relative order stably within
       buckets, sorts ANY list of k-bit keys stably in exact `4 * n * k` contacts,
       AND certifies operational `ValidLIFO` against Section 1's `execLIFO`.
    5. `thm_gg_matching_contact_bound` (Paper 11 Section 5, Gabber-Galil Matchings):
       Each of the 4 Gabber-Galil bijections `gg1..gg4` on `Z_{2^r} × Z_{2^r}`
       decomposes into 2 disjoint matchings (with bundled undirected deg <= 1)
       via 2-adic bit-flip bipartition (<= 8 matchings total), each paired at
       consecutive indices `(2i, 2i+1)` by an explicit bijective matching key
       with literal `schedAdj` spine-edge realization and `ValidLIFO` certification.
    6. `thm_gg_contact_ceiling` (Paper 11 Section 5, Gabber-Galil Contact Ceiling):
       Explicit composed 8-matching 3-stack Gabber-Galil schedule `ggFullOps r`
       on all `n = 2^(2*r)` vertices of `Z_{2^r} × Z_{2^r}` satisfying `ValidLIFO`,
       covering all 8 matchings with exact contact count
       `8 * (4 * n * (2*r) + 4 * n) + n = 32 * n * (2*r) + 33 * n` (plus the
       general identity `8 * (4 * n * log2n + 4 * n) + n = 32 * n * log2n + 33 * n`).
    7. `thm_depth_D_exact_two_pow_D_replays` (Paper 11 Section 4, Crossing-Depth Replays):
       Grounded crossing-rank semantics on `execLIFO` (`DirCross` across all `p`
       stacks -> `same_rank_noncrossing` -> non-crossing graph cut bound
       `totalCuts <= k - 2 <= k` -> `D`-round run-cut partition `<= 2^D * q` ->
       unique unpaid source per rank independent of `p` -> causal `ReplayTree`
       size `<= 2^D`), plus exact recurrences `R(0) = 1, R(D+1) = 2*R(D) = 2^(D+1)`
       and 0-indexed `F(0) = 1, F(D+1) = 1 + sum_{r<=D} F(r) = 2^(D+1)` (`F(D) = 2^D`,
       matching Paper 11's 1-indexed `F_1(1) = 1, F_1(D+1) = 2^D`).
    8. `thm_depth_D_sat_ph_bounds` (Paper 11 Sections 4–5, Crossing-Depth & 2-Stack):
       Cross-multiplied `c(c + e) >= 2` (`c^2 >= 2` at `e = 0`; `c > 1` for all
       rationals `0 <= e < 1`, plus explicit witness `c = (5 - e)/4 > 1` inside
       the excluded region), `Sigma_k SAT` `c >= 2 - e`, and continuous 3-regime
       2-stack boundary matching (`b^{4/5} m^{2/5} L^{1/5} = sqrt(b m L) = b`).
    9. `thm_two_date_cbpo_lb` (Paper 11 Section 4, Two-Date CBPO Bound):
       Greedy epoch-partition proof (with bundled `SpacedFrom` spacing and unique
       covering witness) of `T_{2-date} >= tau_0 * ceil(M / R)` for every
       `CBPO(R, tau_0)` 2-date schedule.
-/

namespace StackBookPhaseTransition

-- ============================================================================
-- Section 1: General p-Stack LIFO Operational Semantics & Invariants
-- ============================================================================

inductive StackOp (p : Nat) where
  | push (s : Fin p)
  | pop (s : Fin p)
  deriving DecidableEq

structure MatchedArc (p : Nat) where
  stack : Fin p
  pushTime : Nat
  popTime : Nat
  deriving DecidableEq

structure LIFOState (p : Nat) where
  stacks : Fin p → List Nat
  arcs : List (MatchedArc p)
  valid : Bool

def setStack {p : Nat} (f : Fin p → List Nat) (s : Fin p) (v : List Nat) : Fin p → List Nat :=
  fun i => if i = s then v else f i

def initLIFO (p : Nat) : LIFOState p :=
  ⟨fun _ => [], [], true⟩

def stepLIFO {p : Nat} (t : Nat) (st : LIFOState p) (op : StackOp p) : LIFOState p :=
  match op with
  | .push s =>
      ⟨setStack st.stacks s (t :: st.stacks s), st.arcs, st.valid⟩
  | .pop s =>
      match st.stacks s with
      | [] => ⟨st.stacks, st.arcs, false⟩
      | u :: rest =>
          ⟨setStack st.stacks s rest, ⟨s, u, t⟩ :: st.arcs, st.valid⟩

def execLIFOAux {p : Nat} : Nat → LIFOState p → List (StackOp p) → LIFOState p
  | _, st, [] => st
  | t, st, op :: rest => execLIFOAux (t + 1) (stepLIFO t st op) rest

def execLIFO {p : Nat} (ops : List (StackOp p)) : LIFOState p :=
  execLIFOAux 0 (initLIFO p) ops

def ValidLIFO {p : Nat} (ops : List (StackOp p)) : Prop :=
  (execLIFO ops).valid = true

def BalancedLIFO {p : Nat} (ops : List (StackOp p)) : Prop :=
  ValidLIFO ops ∧ ∀ s : Fin p, (execLIFO ops).stacks s = []

-- ============================================================================
-- Section 2: Non-Crossing LIFO & 2-Page Planar Book Partition
-- ============================================================================

def StrictDesc : List Nat → Prop
  | [] => True
  | x :: rest => (∀ y ∈ rest, y < x) ∧ StrictDesc rest

def Crosses {p : Nat} (a1 a2 : MatchedArc p) : Prop :=
  a1.pushTime < a2.pushTime ∧ a2.pushTime < a1.popTime ∧ a1.popTime < a2.popTime

def Laminar {p : Nat} (a1 a2 : MatchedArc p) : Prop :=
  a1 = a2 ∨
  a1.popTime < a2.pushTime ∨
  a2.popTime < a1.pushTime ∨
  (a1.pushTime < a2.pushTime ∧ a2.popTime < a1.popTime) ∨
  (a2.pushTime < a1.pushTime ∧ a1.popTime < a2.popTime)

structure LIFOInv {p : Nat} (t : Nat) (st : LIFOState p) : Prop where
  stack_desc : ∀ s : Fin p, StrictDesc (st.stacks s)
  stack_lt : ∀ s : Fin p, ∀ w ∈ st.stacks s, w < t
  arc_bounds : ∀ a ∈ st.arcs, a.pushTime < a.popTime ∧ a.popTime < t
  live_disjoint : ∀ a ∈ st.arcs, ∀ w ∈ st.stacks a.stack,
    a.popTime < w ∨ w < a.pushTime
  same_stack_laminar : ∀ a1 ∈ st.arcs, ∀ a2 ∈ st.arcs,
    a1.stack = a2.stack → Laminar a1 a2

theorem laminar_not_crosses {p : Nat} {a1 a2 : MatchedArc p} (h : Laminar a1 a2) :
    ¬ Crosses a1 a2 := by
  intro hc
  unfold Crosses at hc
  unfold Laminar at h
  rcases h with rfl | h1 | h2 | ⟨h3, h4⟩ | ⟨h5, h6⟩ <;> omega

theorem initLIFO_inv (p : Nat) : LIFOInv 0 (initLIFO p) where
  stack_desc := fun _ => trivial
  stack_lt := fun _ _ hw => by cases hw
  arc_bounds := fun _ ha => by cases ha
  live_disjoint := fun _ ha => by cases ha
  same_stack_laminar := fun _ ha => by cases ha

theorem stepLIFO_preserves_inv {p : Nat} (t : Nat) (st : LIFOState p) (op : StackOp p)
    (hinv : LIFOInv t st) : LIFOInv (t + 1) (stepLIFO t st op) := by
  cases op with
  | push s =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      simp only [stepLIFO, setStack]
      by_cases hi : i = s
      · subst hi
        simp only [↓reduceIte, StrictDesc]
        exact ⟨fun y hy => hinv.stack_lt i y hy, hinv.stack_desc i⟩
      · simp only [hi, ↓reduceIte]
        exact hinv.stack_desc i
    · intro i w hw
      simp only [stepLIFO, setStack] at hw
      by_cases hi : i = s
      · subst hi
        simp only [↓reduceIte, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · omega
        · have := hinv.stack_lt i w hw'; omega
      · simp only [hi, ↓reduceIte] at hw
        have := hinv.stack_lt i w hw; omega
    · intro a ha
      simp only [stepLIFO] at ha
      have := hinv.arc_bounds a ha
      omega
    · intro a ha w hw
      simp only [stepLIFO, setStack] at ha hw
      by_cases hi : a.stack = s
      · simp only [hi, ↓reduceIte, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · left; exact (hinv.arc_bounds a ha).2
        · rw [← hi] at hw'
          exact hinv.live_disjoint a ha w hw'
      · simp only [hi, ↓reduceIte] at hw
        exact hinv.live_disjoint a ha w hw
    · intro a1 ha1 a2 ha2 hst
      exact hinv.same_stack_laminar a1 ha1 a2 ha2 hst
  | pop s =>
    cases hst_s : st.stacks s with
    | nil =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i; simp [stepLIFO, hst_s]; exact hinv.stack_desc i
      · intro i w hw; simp [stepLIFO, hst_s] at hw; have := hinv.stack_lt i w hw; omega
      · intro a ha; simp [stepLIFO, hst_s] at ha; have := hinv.arc_bounds a ha; omega
      · intro a ha w hw; simp [stepLIFO, hst_s] at ha hw; exact hinv.live_disjoint a ha w hw
      · intro a1 ha1 a2 ha2 hs; simp [stepLIFO, hst_s] at ha1 ha2
        exact hinv.same_stack_laminar a1 ha1 a2 ha2 hs
    | cons u rest =>
      have hdesc := hinv.stack_desc s
      rw [hst_s] at hdesc
      rcases hdesc with ⟨hu_gt, hrest_desc⟩
      have hu_lt : u < t := hinv.stack_lt s u (by rw [hst_s]; exact List.mem_cons_self ..)
      have hsub : ∀ i w, w ∈ setStack st.stacks s rest i → w ∈ st.stacks i := by
        intro i w hw
        simp only [setStack] at hw
        by_cases hi : i = s
        · subst hi; simp only [↓reduceIte] at hw
          rw [hst_s]; exact List.mem_cons_of_mem u hw
        · simp only [hi, ↓reduceIte] at hw; exact hw
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i
        simp only [stepLIFO, hst_s, setStack]
        by_cases hi : i = s
        · subst hi; simp only [↓reduceIte]; exact hrest_desc
        · simp only [hi, ↓reduceIte]; exact hinv.stack_desc i
      · intro i w hw
        simp only [stepLIFO, hst_s] at hw
        have := hinv.stack_lt i w (hsub i w hw); omega
      · intro a ha
        simp only [stepLIFO, hst_s, List.mem_cons] at ha
        rcases ha with rfl | ha'
        · exact ⟨hu_lt, Nat.lt_succ_self t⟩
        · have := hinv.arc_bounds a ha'; omega
      · intro a ha w hw
        simp only [stepLIFO, hst_s, List.mem_cons] at ha
        simp only [stepLIFO, hst_s] at hw
        rcases ha with rfl | ha'
        · simp only [setStack, ↓reduceIte] at hw
          right; exact hu_gt w hw
        · exact hinv.live_disjoint a ha' w (hsub a.stack w hw)
      · intro a1 ha1 a2 ha2 hEqS
        simp only [stepLIFO, hst_s, List.mem_cons] at ha1 ha2
        have hNewVsOld : ∀ a ∈ st.arcs, a.stack = s →
            Laminar ⟨s, u, t⟩ a ∧ Laminar a ⟨s, u, t⟩ := by
          intro a ha has
          have hab := hinv.arc_bounds a ha
          have hld := hinv.live_disjoint a ha u (by rw [has, hst_s]; exact List.mem_cons_self ..)
          rcases hld with h1 | h2
          · exact ⟨Or.inr (Or.inr (Or.inl h1)), Or.inr (Or.inl h1)⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, hab.2⟩))),
                   Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, hab.2⟩)))⟩
        rcases ha1 with rfl | ha1'
        · rcases ha2 with rfl | ha2'
          · exact Or.inl rfl
          · exact (hNewVsOld a2 ha2' hEqS.symm).1
        · rcases ha2 with rfl | ha2'
          · exact (hNewVsOld a1 ha1' hEqS).2
          · exact hinv.same_stack_laminar a1 ha1' a2 ha2' hEqS

theorem execLIFOAux_inv {p : Nat} (ops : List (StackOp p)) (t : Nat) (st : LIFOState p)
    (hinv : LIFOInv t st) : LIFOInv (t + ops.length) (execLIFOAux t st ops) := by
  induction ops generalizing t st with
  | nil =>
    simpa [execLIFOAux] using hinv
  | cons op rest ih =>
    simp only [execLIFOAux, List.length_cons]
    have hstep := stepLIFO_preserves_inv t st op hinv
    have hrec := ih (t + 1) (stepLIFO t st op) hstep
    have heq : t + 1 + rest.length = t + (rest.length + 1) := by omega
    rwa [heq] at hrec

theorem execLIFO_inv {p : Nat} (ops : List (StackOp p)) :
    LIFOInv ops.length (execLIFO ops) := by
  have h := execLIFOAux_inv ops 0 (initLIFO p) (initLIFO_inv p)
  simpa [execLIFO] using h

def popCount {p : Nat} : List (StackOp p) → Nat
  | [] => 0
  | .push _ :: rest => popCount rest
  | .pop _ :: rest => 1 + popCount rest

theorem stepLIFO_valid_mono {p : Nat} (t : Nat) (st : LIFOState p) (op : StackOp p)
    (h : (stepLIFO t st op).valid = true) : st.valid = true := by
  cases op with
  | push s => exact h
  | pop s =>
    simp only [stepLIFO] at h
    cases hs : st.stacks s with
    | nil => simp [hs] at h
    | cons u rest => simp [hs] at h; exact h

theorem execLIFOAux_valid_arcs_len {p : Nat} (ops : List (StackOp p)) (t : Nat) (st : LIFOState p)
    (h : (execLIFOAux t st ops).valid = true) :
    (execLIFOAux t st ops).arcs.length = st.arcs.length + popCount ops := by
  induction ops generalizing t st with
  | nil => simp [execLIFOAux, popCount]
  | cons op rest ih =>
    simp only [execLIFOAux] at h ⊢
    have hrec := ih (t + 1) (stepLIFO t st op) h
    have hstep_valid : (stepLIFO t st op).valid = true := by
      clear hrec ih
      induction rest generalizing t st op with
      | nil => exact h
      | cons op2 rest2 ih2 =>
        simp only [execLIFOAux] at h
        have hv : (stepLIFO (t + 1) (stepLIFO t st op) op2).valid = true := by
          clear ih2
          have : ∀ (k : Nat) (s0 : LIFOState p) (xs : List (StackOp p)),
              (execLIFOAux k s0 xs).valid = true → s0.valid = true := by
            intro k s0 xs
            induction xs generalizing k s0 with
            | nil => intro hx; exact hx
            | cons x xs' ihx =>
              intro hx
              exact stepLIFO_valid_mono k s0 x (ihx (k + 1) (stepLIFO k s0 x) hx)
          exact this (t + 2) (stepLIFO (t + 1) (stepLIFO t st op) op2) rest2 h
        exact stepLIFO_valid_mono (t + 1) (stepLIFO t st op) op2 hv
    cases op with
    | push s =>
      simp only [popCount, stepLIFO] at hrec ⊢
      exact hrec
    | pop s =>
      simp only [popCount]
      rw [hrec]
      simp only [stepLIFO] at hstep_valid ⊢
      cases hs : st.stacks s with
      | nil => simp [hs] at hstep_valid
      | cons u rest_s =>
        simp only [List.length_cons]
        omega

theorem execLIFO_valid_arcs_len {p : Nat} (ops : List (StackOp p)) (hvalid : ValidLIFO ops) :
    (execLIFO ops).arcs.length = popCount ops := by
  have h := execLIFOAux_valid_arcs_len ops 0 (initLIFO p) hvalid
  simpa [execLIFO, initLIFO] using h

/-- Flagship Theorem 1 (Paper 11 Section 5 -- Outerplanar 1-Stack LIFO Non-Crossing):
    In ANY valid 1-stack LIFO trace, EVERY pop produces a matched `(push, pop)` arc
    (`arcs.length = popCount ops`), every arc satisfies `u < t < ops.length`, NO two
    matched arcs cross (`¬ (u1 < u2 < t1 < t2)`), and every pair of arcs is strictly
    laminar (equal, disjoint, or strictly nested). -/
theorem thm_lifo_noncrossing (ops : List (StackOp 1)) (hvalid : ValidLIFO ops) :
    (execLIFO ops).arcs.length = popCount ops ∧
    (∀ a ∈ (execLIFO ops).arcs, a.pushTime < a.popTime ∧ a.popTime < ops.length) ∧
    (∀ a1 ∈ (execLIFO ops).arcs, ∀ a2 ∈ (execLIFO ops).arcs,
      ¬ Crosses a1 a2 ∧ Laminar a1 a2) := by
  have hinv := execLIFO_inv ops
  refine ⟨execLIFO_valid_arcs_len ops hvalid, hinv.arc_bounds, ?_⟩
  intro a1 ha1 a2 ha2
  have hst : a1.stack = a2.stack := by
    have h1 : a1.stack.val = 0 := by omega
    have h2 : a2.stack.val = 0 := by omega
    exact Fin.ext (by omega)
  have hlam := hinv.same_stack_laminar a1 ha1 a2 ha2 hst
  exact ⟨laminar_not_crosses hlam, hlam⟩

def pageArcs (ops : List (StackOp 2)) (pg : Fin 2) : List (MatchedArc 2) :=
  (execLIFO ops).arcs.filter (fun a => decide (a.stack = pg))

/-- Flagship Theorem 2 (Paper 11 Section 5 -- 2-Page Planar Book Partition):
    In ANY valid 2-stack LIFO trace, the `popCount ops` matched arcs partition disjointly
    into Page 1 (`stack = 0`) and Page 2 (`stack = 1`) with `page1.length + page2.length =
    popCount ops`, and EVERY pair of arcs on Page 1 is non-crossing & laminar AND EVERY
    pair of arcs on Page 2 is non-crossing & laminar. -/
theorem thm_two_stack_bipartite_pages (ops : List (StackOp 2)) (hvalid : ValidLIFO ops) :
    let page1 := pageArcs ops ⟨0, by omega⟩
    let page2 := pageArcs ops ⟨1, by omega⟩
    page1.length + page2.length = popCount ops ∧
    (∀ a ∈ (execLIFO ops).arcs, (a ∈ page1 ∨ a ∈ page2) ∧ ¬ (a ∈ page1 ∧ a ∈ page2)) ∧
    (∀ a1 ∈ page1, ∀ a2 ∈ page1, ¬ Crosses a1 a2 ∧ Laminar a1 a2) ∧
    (∀ a1 ∈ page2, ∀ a2 ∈ page2, ¬ Crosses a1 a2 ∧ Laminar a1 a2) := by
  have hinv := execLIFO_inv ops
  have hlen : (pageArcs ops ⟨0, by omega⟩).length + (pageArcs ops ⟨1, by omega⟩).length =
      popCount ops := by
    rw [← execLIFO_valid_arcs_len ops hvalid]
    simp only [pageArcs]
    have hsplit : ∀ xs : List (MatchedArc 2),
        (xs.filter (fun a => decide (a.stack = ⟨0, by omega⟩))).length +
        (xs.filter (fun a => decide (a.stack = ⟨1, by omega⟩))).length = xs.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons a rest ih =>
        have hv : a.stack.val = 0 ∨ a.stack.val = 1 := by omega
        rcases hv with h0 | h1
        · have hs : a.stack = ⟨0, by omega⟩ := Fin.ext h0
          have hne : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := by intro heq; cases heq
          simp only [List.filter, hs, decide_true, decide_eq_false hne, List.length_cons]
          omega
        · have hs : a.stack = ⟨1, by omega⟩ := Fin.ext h1
          have hne : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := by intro heq; cases heq
          simp only [List.filter, hs, decide_true, decide_eq_false hne, List.length_cons]
          omega
    exact hsplit (execLIFO ops).arcs
  refine ⟨hlen, ?_, ?_, ?_⟩
  · intro a ha
    have hval : a.stack.val = 0 ∨ a.stack.val = 1 := by omega
    rcases hval with h0 | h1
    · have hs : a.stack = ⟨0, by omega⟩ := Fin.ext h0
      constructor
      · left; exact List.mem_filter.mpr ⟨ha, by simp [hs]⟩
      · rintro ⟨_, h2⟩
        have h2' := (List.mem_filter.mp h2).2
        simp [hs] at h2'
    · have hs : a.stack = ⟨1, by omega⟩ := Fin.ext h1
      constructor
      · right; exact List.mem_filter.mpr ⟨ha, by simp [hs]⟩
      · rintro ⟨h1', _⟩
        have h1'' := (List.mem_filter.mp h1').2
        simp [hs] at h1''
  · intro a1 ha1 a2 ha2
    rcases List.mem_filter.mp ha1 with ⟨h1, hs1⟩
    rcases List.mem_filter.mp ha2 with ⟨h2, hs2⟩
    simp only [decide_eq_true_eq] at hs1 hs2
    have hlam := hinv.same_stack_laminar a1 h1 a2 h2 (hs1.trans hs2.symm)
    exact ⟨laminar_not_crosses hlam, hlam⟩
  · intro a1 ha1 a2 ha2
    rcases List.mem_filter.mp ha1 with ⟨h1, hs1⟩
    rcases List.mem_filter.mp ha2 with ⟨h2, hs2⟩
    simp only [decide_eq_true_eq] at hs1 hs2
    have hlam := hinv.same_stack_laminar a1 h1 a2 h2 (hs1.trans hs2.symm)
    exact ⟨laminar_not_crosses hlam, hlam⟩

-- ============================================================================
-- Section 3: Exact p = 3, m = 8 K_{3,3} Minor Certificate (`thm_p3_m8_k33_minor`)
-- ============================================================================

def schedAdj {p : Nat} (ops : List (StackOp p)) (u v : Fin ops.length) : Prop :=
  (u.val + 1 = v.val ∨ v.val + 1 = u.val) ∨
  (∃ s : Fin p,
    ⟨s, u.val, v.val⟩ ∈ (execLIFO ops).arcs ∨
    ⟨s, v.val, u.val⟩ ∈ (execLIFO ops).arcs)

def ListDisjoint {α : Type} (xs ys : List α) : Prop :=
  ∀ x, x ∈ xs → x ∉ ys

inductive InducedWalk {α : Type} (adj : α → α → Prop) (S : List α) : α → α → Prop where
  | refl (u : α) (hu : u ∈ S) : InducedWalk adj S u u
  | step {u w v : α} (hu : u ∈ S) (hw : w ∈ S) (hadj : adj u w)
      (rest : InducedWalk adj S w v) : InducedWalk adj S u v

def InducedConnected {α : Type} (adj : α → α → Prop) (S : List α) : Prop :=
  S ≠ [] ∧ ∀ u ∈ S, ∀ v ∈ S, InducedWalk adj S u v

structure IsK33Minor {α : Type} (adj : α → α → Prop)
    (A B : Fin 3 → List α) : Prop where
  disj_A : ∀ i1 i2 : Fin 3, i1 ≠ i2 → ListDisjoint (A i1) (A i2)
  disj_B : ∀ j1 j2 : Fin 3, j1 ≠ j2 → ListDisjoint (B j1) (B j2)
  disj_AB : ∀ i j : Fin 3, ListDisjoint (A i) (B j)
  conn_A : ∀ i : Fin 3, InducedConnected adj (A i)
  conn_B : ∀ j : Fin 3, InducedConnected adj (B j)
  all_9_edges : ∀ i j : Fin 3, ∃ u ∈ A i, ∃ v ∈ B j, adj u v

def p3m8Sched : List (StackOp 3) :=
  [ .push ⟨1, by omega⟩,
    .push ⟨0, by omega⟩,
    .push ⟨2, by omega⟩,
    .push ⟨1, by omega⟩,
    .pop  ⟨0, by omega⟩,
    .pop  ⟨2, by omega⟩,
    .pop  ⟨1, by omega⟩,
    .pop  ⟨1, by omega⟩ ]

def k33BranchA : Fin 3 → List (Fin 8)
  | ⟨0, _⟩ => [⟨0, by omega⟩, ⟨1, by omega⟩]
  | ⟨1, _⟩ => [⟨3, by omega⟩]
  | ⟨2, _⟩ => [⟨5, by omega⟩]

def k33BranchB : Fin 3 → List (Fin 8)
  | ⟨0, _⟩ => [⟨2, by omega⟩]
  | ⟨1, _⟩ => [⟨4, by omega⟩]
  | ⟨2, _⟩ => [⟨6, by omega⟩, ⟨7, by omega⟩]

theorem p3m8Sched_exec_arcs :
    (execLIFO p3m8Sched).arcs =
      [ ⟨⟨1, by omega⟩, 0, 7⟩,
        ⟨⟨1, by omega⟩, 3, 6⟩,
        ⟨⟨2, by omega⟩, 2, 5⟩,
        ⟨⟨0, by omega⟩, 1, 4⟩ ] := by
  decide

theorem inducedConnected_singleton {α : Type} (adj : α → α → Prop) (x : α) :
    InducedConnected adj [x] := by
  refine ⟨by simp, ?_⟩
  intro u hu v hv
  have hux : u = x := by simpa using hu
  have hvx : v = x := by simpa using hv
  subst hux; subst hvx
  exact InducedWalk.refl _ (by simp)

theorem inducedConnected_pair {α : Type} (adj : α → α → Prop) (x y : α)
    (hxy : adj x y) (hyx : adj y x) :
    InducedConnected adj [x, y] := by
  refine ⟨by simp, ?_⟩
  intro u hu v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact InducedWalk.refl _ (by simp)
  · exact InducedWalk.step (by simp) (by simp) hxy (InducedWalk.refl _ (by simp))
  · exact InducedWalk.step (by simp) (by simp) hyx (InducedWalk.refl _ (by simp))
  · exact InducedWalk.refl _ (by simp)

/-- Flagship Theorem 3 (Paper 11 Section 5 -- Exact p = 3, m = 8 K_{3,3} Minor):
    The explicit 8-contact 3-stack LIFO schedule
    `(push_1, push_0, push_2, push_1, pop_0, pop_2, pop_1, pop_1)` is a valid
    balanced 3-stack LIFO trace with exact matched arcs `{(0,7), (1,4), (2,5), (3,6)}`,
    and its schedule graph `G_sched` (spine + matched arcs) contains an exact
    `K_{3,3}` minor on `A = [{0,1}, {3}, {5}]` and `B = [{2}, {4}, {6,7}]`
    (all 6 branch sets pairwise disjoint, each induced subgraph connected,
    and all 9 bipartite edges present). -/
theorem thm_p3_m8_k33_minor :
    p3m8Sched.length = 8 ∧
    BalancedLIFO p3m8Sched ∧
    (∀ u v : Nat,
      (∃ s : Fin 3, ⟨s, u, v⟩ ∈ (execLIFO p3m8Sched).arcs) ↔
        (u = 0 ∧ v = 7) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5) ∨ (u = 3 ∧ v = 6)) ∧
    IsK33Minor (schedAdj p3m8Sched) k33BranchA k33BranchB := by
  have hbal : BalancedLIFO p3m8Sched := by
    refine ⟨rfl, ?_⟩
    intro s
    match s with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  have harcs : ∀ u v : Nat,
      (∃ s : Fin 3, ⟨s, u, v⟩ ∈ (execLIFO p3m8Sched).arcs) ↔
        (u = 0 ∧ v = 7) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5) ∨ (u = 3 ∧ v = 6) := by
    intro u v
    rw [p3m8Sched_exec_arcs]
    constructor
    · rintro ⟨s, hs⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with h | h | h | h <;> cases h <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨1, by omega⟩, by simp⟩
      · exact ⟨⟨0, by omega⟩, by simp⟩
      · exact ⟨⟨2, by omega⟩, by simp⟩
      · exact ⟨⟨1, by omega⟩, by simp⟩
  have hminor : IsK33Minor (schedAdj p3m8Sched) k33BranchA k33BranchB := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change ∀ (i1 i2 : Fin 3), i1 ≠ i2 → ∀ x : Fin 8, x ∈ k33BranchA i1 → x ∉ k33BranchA i2; decide
    · change ∀ (j1 j2 : Fin 3), j1 ≠ j2 → ∀ x : Fin 8, x ∈ k33BranchB j1 → x ∉ k33BranchB j2; decide
    · change ∀ (i j : Fin 3), ∀ x : Fin 8, x ∈ k33BranchA i → x ∉ k33BranchB j; decide
    · intro i
      rcases i with ⟨i, hi⟩
      match i with
      | 0 =>
        exact inducedConnected_pair (schedAdj p3m8Sched) (⟨0, by decide⟩ : Fin 8) (⟨1, by decide⟩ : Fin 8)
          (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl))
      | 1 => exact inducedConnected_singleton _ _
      | 2 => exact inducedConnected_singleton _ _
    · intro j
      rcases j with ⟨j, hj⟩
      match j with
      | 0 => exact inducedConnected_singleton _ _
      | 1 => exact inducedConnected_singleton _ _
      | 2 =>
        exact inducedConnected_pair (schedAdj p3m8Sched) (⟨6, by decide⟩ : Fin 8) (⟨7, by decide⟩ : Fin 8)
          (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl))
    · intro i j
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      match i, j with
      | 0, 0 =>
        exact ⟨(⟨1, by decide⟩ : Fin 8), List.mem_cons_of_mem _ (List.mem_cons_self ..),
               (⟨2, by decide⟩ : Fin 8), List.mem_cons_self .., Or.inl (Or.inl rfl)⟩
      | 0, 1 =>
        exact ⟨(⟨1, by decide⟩ : Fin 8), List.mem_cons_of_mem _ (List.mem_cons_self ..),
               (⟨4, by decide⟩ : Fin 8), List.mem_cons_self ..,
               Or.inr ⟨⟨0, by decide⟩, Or.inl (by rw [p3m8Sched_exec_arcs]; simp)⟩⟩
      | 0, 2 =>
        exact ⟨(⟨0, by decide⟩ : Fin 8), List.mem_cons_self ..,
               (⟨7, by decide⟩ : Fin 8), List.mem_cons_of_mem _ (List.mem_cons_self ..),
               Or.inr ⟨⟨1, by decide⟩, Or.inl (by rw [p3m8Sched_exec_arcs]; simp)⟩⟩
      | 1, 0 =>
        exact ⟨(⟨3, by decide⟩ : Fin 8), List.mem_cons_self ..,
               (⟨2, by decide⟩ : Fin 8), List.mem_cons_self .., Or.inl (Or.inr rfl)⟩
      | 1, 1 =>
        exact ⟨(⟨3, by decide⟩ : Fin 8), List.mem_cons_self ..,
               (⟨4, by decide⟩ : Fin 8), List.mem_cons_self .., Or.inl (Or.inl rfl)⟩
      | 1, 2 =>
        exact ⟨(⟨3, by decide⟩ : Fin 8), List.mem_cons_self ..,
               (⟨6, by decide⟩ : Fin 8), List.mem_cons_self ..,
               Or.inr ⟨⟨1, by decide⟩, Or.inl (by rw [p3m8Sched_exec_arcs]; simp)⟩⟩
      | 2, 0 =>
        exact ⟨(⟨5, by decide⟩ : Fin 8), List.mem_cons_self ..,
               (⟨2, by decide⟩ : Fin 8), List.mem_cons_self ..,
               Or.inr ⟨⟨2, by decide⟩, Or.inr (by rw [p3m8Sched_exec_arcs]; simp)⟩⟩
      | 2, 1 =>
        exact ⟨(⟨5, by decide⟩ : Fin 8), List.mem_cons_self ..,
               (⟨4, by decide⟩ : Fin 8), List.mem_cons_self .., Or.inl (Or.inr rfl)⟩
      | 2, 2 =>
        exact ⟨(⟨5, by decide⟩ : Fin 8), List.mem_cons_self ..,
               (⟨6, by decide⟩ : Fin 8), List.mem_cons_self .., Or.inl (Or.inl rfl)⟩
  exact ⟨rfl, hbal, harcs, hminor⟩

-- ============================================================================
-- Section 4: 3-Stack Double-Reversal Radix-2 Stability & Exact 4nk Contacts
-- ============================================================================

structure ThreeStack (α : Type) where
  s0 : List α
  s1 : List α
  s2 : List α
  opsRev : List (StackOp 3)

def splitByBit {α : Type} (bit : α → Bool) :
    List α → List α → List α → List (StackOp 3) → ThreeStack α
  | [], s1, s2, ops => ⟨[], s1, s2, ops⟩
  | x :: rest, s1, s2, ops =>
      if bit x then
        splitByBit bit rest s1 (x :: s2)
          (.push ⟨2, by decide⟩ :: .pop ⟨0, by decide⟩ :: ops)
      else
        splitByBit bit rest (x :: s1) s2
          (.push ⟨1, by decide⟩ :: .pop ⟨0, by decide⟩ :: ops)

def pour2to0 {α : Type} :
    List α → List α → List α → List (StackOp 3) → ThreeStack α
  | s0, s1, [], ops => ⟨s0, s1, [], ops⟩
  | s0, s1, x :: rest, ops =>
      pour2to0 (x :: s0) s1 rest
        (.push ⟨0, by decide⟩ :: .pop ⟨2, by decide⟩ :: ops)

def pour1to0 {α : Type} :
    List α → List α → List α → List (StackOp 3) → ThreeStack α
  | s0, [], s2, ops => ⟨s0, [], s2, ops⟩
  | s0, x :: rest, s2, ops =>
      pour1to0 (x :: s0) rest s2
        (.push ⟨0, by decide⟩ :: .pop ⟨1, by decide⟩ :: ops)

def radixPass3 {α : Type} (bit : α → Bool) (st : ThreeStack α) : ThreeStack α :=
  let st1 := splitByBit bit st.s0 st.s1 st.s2 st.opsRev
  let st2 := pour2to0 st1.s0 st1.s1 st1.s2 st1.opsRev
  pour1to0 st2.s0 st2.s1 st2.s2 st2.opsRev

def radixBit (key : α → Nat) (j : Nat) (x : α) : Bool :=
  decide ((key x / 2 ^ j) % 2 = 1)

def radixSort3From {α : Type} (key : α → Nat) : Nat → ThreeStack α → ThreeStack α
  | 0, st => st
  | k + 1, st => radixPass3 (radixBit key k) (radixSort3From key k st)

def radixSort3 {α : Type} (key : α → Nat) (k : Nat) (L : List α) : ThreeStack α :=
  radixSort3From key k ⟨L, [], [], []⟩

def initPushes : Nat → List (StackOp 3)
  | 0 => []
  | n + 1 => .push ⟨0, by decide⟩ :: initPushes n

theorem initPushes_length (n : Nat) : (initPushes n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [initPushes, ih]

theorem execLIFOAux_append {p : Nat} (t : Nat) (st : LIFOState p)
    (xs ys : List (StackOp p)) :
    execLIFOAux t st (xs ++ ys) = execLIFOAux (t + xs.length) (execLIFOAux t st xs) ys := by
  induction xs generalizing t st with
  | nil => simp [execLIFOAux]
  | cons x rest ih =>
    simp only [List.cons_append, execLIFOAux, List.length_cons]
    rw [ih (t + 1) (stepLIFO t st x)]
    have heq : t + 1 + rest.length = t + (rest.length + 1) := by omega
    rw [heq]

def SyncLIFO {α : Type} (st : ThreeStack α) (lst : LIFOState 3) : Prop :=
  lst.valid = true ∧
  (lst.stacks ⟨0, by decide⟩).length = st.s0.length ∧
  (lst.stacks ⟨1, by decide⟩).length = st.s1.length ∧
  (lst.stacks ⟨2, by decide⟩).length = st.s2.length

theorem execLIFO_initPushes_aux (t : Nat) (lst : LIFOState 3) (n : Nat)
    (hv : lst.valid = true) :
    let lst' := execLIFOAux t lst (initPushes n)
    lst'.valid = true ∧
    (lst'.stacks ⟨0, by decide⟩).length = (lst.stacks ⟨0, by decide⟩).length + n ∧
    (lst'.stacks ⟨1, by decide⟩).length = (lst.stacks ⟨1, by decide⟩).length ∧
    (lst'.stacks ⟨2, by decide⟩).length = (lst.stacks ⟨2, by decide⟩).length := by
  induction n generalizing t lst with
  | zero => exact ⟨hv, by simp [initPushes, execLIFOAux], rfl, rfl⟩
  | succ n ih =>
    simp only [initPushes, execLIFOAux]
    have hstep_v : (stepLIFO t lst (.push ⟨0, by decide⟩)).valid = true := hv
    rcases ih (t + 1) (stepLIFO t lst (.push ⟨0, by decide⟩)) hstep_v with ⟨hv', h0, h1, h2⟩
    refine ⟨hv', ?_, ?_, ?_⟩
    · rw [h0]; simp only [stepLIFO, setStack, ↓reduceIte, List.length_cons]; omega
    · have hne : (⟨1, by decide⟩ : Fin 3) ≠ ⟨0, by decide⟩ := by decide
      simpa [stepLIFO, setStack, hne] using h1
    · have hne : (⟨2, by decide⟩ : Fin 3) ≠ ⟨0, by decide⟩ := by decide
      simpa [stepLIFO, setStack, hne] using h2

theorem initPushes_sync {α : Type} (L : List α) :
    SyncLIFO ⟨L, [], [], []⟩ (execLIFO (initPushes L.length)) := by
  rcases execLIFO_initPushes_aux 0 (initLIFO 3) L.length rfl with ⟨hv, h0, h1, h2⟩
  refine ⟨hv, ?_, ?_, ?_⟩
  · simpa [execLIFO, initLIFO] using h0
  · simpa [execLIFO, initLIFO] using h1
  · simpa [execLIFO, initLIFO] using h2

theorem filter_len_partition {α : Type} (p : α → Bool) (L : List α) :
    (L.filter (fun x => !p x)).length + (L.filter p).length = L.length := by
  induction L with
  | nil => simp
  | cons x rest ih =>
    cases hp : p x <;> simp [List.filter, hp] <;> omega

theorem splitByBit_spec {α : Type} (bit : α → Bool)
    (L s1 s2 : List α) (ops : List (StackOp 3)) :
    let st := splitByBit bit L s1 s2 ops
    st.s0 = [] ∧
    st.s1 = (L.filter (fun x => !bit x)).reverse ++ s1 ∧
    st.s2 = (L.filter bit).reverse ++ s2 ∧
    st.opsRev.length = ops.length + 2 * L.length := by
  induction L generalizing s1 s2 ops with
  | nil =>
    simp [splitByBit]
  | cons x rest ih =>
    cases hb : bit x
    · simp only [splitByBit, hb, Bool.false_eq_true, ↓reduceIte]
      have h := ih (x :: s1) s2 (.push ⟨1, by decide⟩ :: .pop ⟨0, by decide⟩ :: ops)
      rcases h with ⟨h0, h1, h2, hl⟩
      refine ⟨h0, ?_, ?_, ?_⟩
      · simpa [List.filter, hb, List.reverse_cons, List.append_assoc] using h1
      · simpa [List.filter, hb] using h2
      · simp only [List.length_cons] at hl ⊢; omega
    · simp only [splitByBit, hb, ↓reduceIte]
      have h := ih s1 (x :: s2) (.push ⟨2, by decide⟩ :: .pop ⟨0, by decide⟩ :: ops)
      rcases h with ⟨h0, h1, h2, hl⟩
      refine ⟨h0, ?_, ?_, ?_⟩
      · simpa [List.filter, hb] using h1
      · simpa [List.filter, hb, List.reverse_cons, List.append_assoc] using h2
      · simp only [List.length_cons] at hl ⊢; omega

theorem pour2to0_spec {α : Type} (s0 s1 s2 : List α) (ops : List (StackOp 3)) :
    let st := pour2to0 s0 s1 s2 ops
    st.s0 = s2.reverse ++ s0 ∧
    st.s1 = s1 ∧
    st.s2 = [] ∧
    st.opsRev.length = ops.length + 2 * s2.length := by
  induction s2 generalizing s0 ops with
  | nil => simp [pour2to0]
  | cons x rest ih =>
    simp only [pour2to0]
    rcases ih (x :: s0) (.push ⟨0, by decide⟩ :: .pop ⟨2, by decide⟩ :: ops) with ⟨h0, h1, h2, hl⟩
    refine ⟨?_, h1, h2, ?_⟩
    · simpa [List.reverse_cons, List.append_assoc] using h0
    · simp only [List.length_cons] at hl ⊢; omega

theorem pour1to0_spec {α : Type} (s0 s1 s2 : List α) (ops : List (StackOp 3)) :
    let st := pour1to0 s0 s1 s2 ops
    st.s0 = s1.reverse ++ s0 ∧
    st.s1 = [] ∧
    st.s2 = s2 ∧
    st.opsRev.length = ops.length + 2 * s1.length := by
  induction s1 generalizing s0 ops with
  | nil => simp [pour1to0]
  | cons x rest ih =>
    simp only [pour1to0]
    rcases ih (x :: s0) (.push ⟨0, by decide⟩ :: .pop ⟨1, by decide⟩ :: ops) with ⟨h0, h1, h2, hl⟩
    refine ⟨?_, h1, h2, ?_⟩
    · simpa [List.reverse_cons, List.append_assoc] using h0
    · simp only [List.length_cons] at hl ⊢; omega

theorem radixPass3_spec {α : Type} (bit : α → Bool) (st : ThreeStack α)
    (hs1 : st.s1 = []) (hs2 : st.s2 = []) :
    let st' := radixPass3 bit st
    st'.s0 = st.s0.filter (fun x => !bit x) ++ st.s0.filter bit ∧
    st'.s1 = [] ∧
    st'.s2 = [] ∧
    st'.opsRev.length = st.opsRev.length + 4 * st.s0.length := by
  rcases st with ⟨s0, s1, s2, ops⟩
  simp only at hs1 hs2
  subst hs1; subst hs2
  simp only [radixPass3]
  rcases splitByBit_spec bit s0 [] [] ops with ⟨h10, h11, h12, h1l⟩
  rcases pour2to0_spec (splitByBit bit s0 [] [] ops).s0
    (splitByBit bit s0 [] [] ops).s1
    (splitByBit bit s0 [] [] ops).s2
    (splitByBit bit s0 [] [] ops).opsRev with ⟨h20, h21, h22, h2l⟩
  rcases pour1to0_spec
    (pour2to0 (splitByBit bit s0 [] [] ops).s0
      (splitByBit bit s0 [] [] ops).s1
      (splitByBit bit s0 [] [] ops).s2
      (splitByBit bit s0 [] [] ops).opsRev).s0
    (pour2to0 (splitByBit bit s0 [] [] ops).s0
      (splitByBit bit s0 [] [] ops).s1
      (splitByBit bit s0 [] [] ops).s2
      (splitByBit bit s0 [] [] ops).opsRev).s1
    (pour2to0 (splitByBit bit s0 [] [] ops).s0
      (splitByBit bit s0 [] [] ops).s1
      (splitByBit bit s0 [] [] ops).s2
      (splitByBit bit s0 [] [] ops).opsRev).s2
    (pour2to0 (splitByBit bit s0 [] [] ops).s0
      (splitByBit bit s0 [] [] ops).s1
      (splitByBit bit s0 [] [] ops).s2
      (splitByBit bit s0 [] [] ops).opsRev).opsRev with ⟨h30, h31, h32, h3l⟩
  rw [List.append_nil] at h11 h12
  have hpart := filter_len_partition bit s0
  refine ⟨?_, h31, ?_, ?_⟩
  · rw [h30, h21, h20, h11, h12, h10, List.reverse_reverse, List.reverse_reverse, List.append_nil]
  · rw [h32, h22]
  · rw [h3l, h2l, h1l, h21, h11, h12, List.length_reverse, List.length_reverse]
    omega

theorem filter_filter_eq {α : Type} (p q : α → Bool) (L : List α) :
    (L.filter p).filter q = L.filter (fun x => p x && q x) := by
  induction L with
  | nil => simp
  | cons x rest ih =>
    cases hp : p x <;> cases hq : q x <;> simp [List.filter, hp, hq, ih]

theorem filter_congr_pred {α : Type} {p q : α → Bool} (L : List α)
    (h : ∀ x ∈ L, p x = q x) : L.filter p = L.filter q := by
  induction L with
  | nil => rfl
  | cons x rest ih =>
    have hx := h x (List.mem_cons_self ..)
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [List.filter, hx, hr]

theorem filter_eq_nil_of_false {α : Type} (p : α → Bool) (L : List α)
    (h : ∀ x ∈ L, p x = false) : L.filter p = [] := by
  induction L with
  | nil => rfl
  | cons x rest ih =>
    simp [List.filter, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem mod_two_pow_succ (n j : Nat) :
    n % 2 ^ (j + 1) = n % 2 ^ j + 2 ^ j * ((n / 2 ^ j) % 2) := by
  have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := by rw [Nat.pow_succ]
  rw [hpow, Nat.mod_mul]

theorem mod_two_pow_succ_eq_iff (a b k : Nat) :
    a % 2 ^ (k + 1) = b % 2 ^ (k + 1) ↔
      a % 2 ^ k = b % 2 ^ k ∧ (a / 2 ^ k) % 2 = (b / 2 ^ k) % 2 := by
  rw [mod_two_pow_succ a k, mod_two_pow_succ b k]
  have ha : a % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hb : b % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ k) with ha' | ha' <;>
  rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ k) with hb' | hb' <;>
  simp [ha', hb'] <;> omega

theorem list_count_partition {α : Type} [DecidableEq α] (bit : α → Bool) (L : List α) (a : α) :
    (L.filter (fun x => !bit x) ++ L.filter bit).count a = L.count a := by
  rw [List.count_append]
  induction L with
  | nil => simp
  | cons x rest ih =>
    cases hb : bit x
    · simp only [List.filter, hb, Bool.not_false, List.count_cons]; omega
    · simp only [List.filter, hb, Bool.not_true, List.count_cons]; omega

theorem pairwise_filter {α : Type} {R : α → α → Prop} (p : α → Bool) (L : List α)
    (h : List.Pairwise R L) : List.Pairwise R (L.filter p) := by
  induction L with
  | nil => simp
  | cons x rest ih =>
    rcases List.pairwise_cons.mp h with ⟨hx, hr⟩
    cases hp : p x
    · simp [List.filter, hp, ih hr]
    · simp only [List.filter, hp, List.pairwise_cons]
      refine ⟨?_, ih hr⟩
      intro y hy
      exact hx y (List.mem_filter.mp hy).1

theorem radixPass3_bucket_stable {α : Type} (bit : α → Bool) (L : List α) :
    (L.filter (fun x => !bit x) ++ L.filter bit).filter (fun x => !bit x) =
      L.filter (fun x => !bit x) ∧
    (L.filter (fun x => !bit x) ++ L.filter bit).filter bit = L.filter bit := by
  constructor
  · rw [List.filter_append, filter_filter_eq, filter_filter_eq]
    have h1 : L.filter (fun x => (!bit x) && (!bit x)) = L.filter (fun x => !bit x) :=
      filter_congr_pred L (fun x _ => by cases bit x <;> rfl)
    have h2 : L.filter (fun x => bit x && !bit x) = [] :=
      filter_eq_nil_of_false _ L (fun x _ => by cases bit x <;> rfl)
    rw [h1, h2, List.append_nil]
  · rw [List.filter_append, filter_filter_eq, filter_filter_eq]
    have h1 : L.filter (fun x => (!bit x) && bit x) = [] :=
      filter_eq_nil_of_false _ L (fun x _ => by cases bit x <;> rfl)
    have h2 : L.filter (fun x => bit x && bit x) = L.filter bit :=
      filter_congr_pred L (fun x _ => by cases bit x <;> rfl)
    rw [h1, h2, List.nil_append]

theorem radixSort3_inv {α : Type} [DecidableEq α] (key : α → Nat) (k : Nat) (L : List α) :
    let st := radixSort3 key k L
    st.s1 = [] ∧
    st.s2 = [] ∧
    st.s0.length = L.length ∧
    st.opsRev.length = 4 * L.length * k ∧
    (∀ a : α, st.s0.count a = L.count a) ∧
    List.Pairwise (fun a b => key a % 2 ^ k ≤ key b % 2 ^ k) st.s0 ∧
    (∀ r : Nat, st.s0.filter (fun x => decide (key x % 2 ^ k = r)) =
      L.filter (fun x => decide (key x % 2 ^ k = r))) := by
  induction k with
  | zero =>
    refine ⟨rfl, rfl, rfl, by simp [radixSort3, radixSort3From], fun _ => rfl, ?_, ?_⟩
    · simp only [radixSort3, radixSort3From, Nat.pow_zero, Nat.mod_one]
      clear key
      induction L with
      | nil => exact List.Pairwise.nil
      | cons x rest ih => exact List.pairwise_cons.mpr ⟨fun _ _ => Nat.le_refl 0, ih⟩
    · intro r; rfl
  | succ k ih =>
    rcases ih with ⟨hs1, hs2, hlen, hops, hcnt, hpw, hstab⟩
    have hstep_eq : radixSort3 key (k + 1) L = radixPass3 (radixBit key k) (radixSort3 key k L) := rfl
    rw [hstep_eq]
    rcases radixPass3_spec (radixBit key k) (radixSort3 key k L) hs1 hs2 with
      ⟨h0, h1, h2, hl⟩
    refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h0, List.length_append, filter_len_partition, hlen]
    · rw [hl, hops, hlen, Nat.mul_succ]
    · intro a; rw [h0, list_count_partition, hcnt a]
    · rw [h0, List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · have hp0 := pairwise_filter (fun x => !radixBit key k x) _ hpw
        apply List.Pairwise.imp_of_mem _ hp0
        intro a b ha hb hle
        have hba := (List.mem_filter.mp ha).2
        have hbb := (List.mem_filter.mp hb).2
        simp only [radixBit, Bool.not_eq_true', decide_eq_false_iff_not] at hba hbb
        rw [mod_two_pow_succ (key a) k, mod_two_pow_succ (key b) k]
        have ha0 : (key a / 2 ^ k) % 2 = 0 := by omega
        have hb0 : (key b / 2 ^ k) % 2 = 0 := by omega
        rw [ha0, hb0]; omega
      · have hp1 := pairwise_filter (radixBit key k) _ hpw
        apply List.Pairwise.imp_of_mem _ hp1
        intro a b ha hb hle
        have hba := (List.mem_filter.mp ha).2
        have hbb := (List.mem_filter.mp hb).2
        simp only [radixBit, decide_eq_true_eq] at hba hbb
        rw [mod_two_pow_succ (key a) k, mod_two_pow_succ (key b) k, hba, hbb]
        omega
      · intro a ha b hb
        have hba := (List.mem_filter.mp ha).2
        have hbb := (List.mem_filter.mp hb).2
        simp only [radixBit, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hba hbb
        rw [mod_two_pow_succ (key a) k, mod_two_pow_succ (key b) k, hbb]
        have ha0 : (key a / 2 ^ k) % 2 = 0 := by omega
        have hlt : key a % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
        rw [ha0]; omega
    · intro r
      rw [h0, List.filter_append, filter_filter_eq, filter_filter_eq]
      by_cases hr : r < 2 ^ (k + 1)
      · have hsplit : ∀ x : α,
            decide (key x % 2 ^ (k + 1) = r) =
              (decide (key x % 2 ^ k = r % 2 ^ k) &&
               decide ((key x / 2 ^ k) % 2 = (r / 2 ^ k) % 2)) := by
          intro x
          have hiff : key x % 2 ^ (k + 1) = r ↔
              key x % 2 ^ k = r % 2 ^ k ∧ (key x / 2 ^ k) % 2 = (r / 2 ^ k) % 2 := by
            have hrm : r % 2 ^ (k + 1) = r := Nat.mod_eq_of_lt hr
            rw [← mod_two_pow_succ_eq_iff (key x) r k, hrm]
          by_cases h1 : key x % 2 ^ k = r % 2 ^ k <;>
          by_cases h2 : (key x / 2 ^ k) % 2 = (r / 2 ^ k) % 2 <;>
          simp [hiff, h1, h2]
        by_cases hrb : (r / 2 ^ k) % 2 = 1
        · have hnil : (radixSort3 key k L).s0.filter
              (fun x => !radixBit key k x && decide (key x % 2 ^ (k + 1) = r)) = [] := by
            apply filter_eq_nil_of_false
            intro x _
            rw [hsplit x, hrb]
            simp only [radixBit]
            cases decide ((key x / 2 ^ k) % 2 = 1) <;> simp
          have hkeep : (radixSort3 key k L).s0.filter
              (fun x => radixBit key k x && decide (key x % 2 ^ (k + 1) = r)) =
              ((radixSort3 key k L).s0.filter
                (fun x => decide (key x % 2 ^ k = r % 2 ^ k))).filter (radixBit key k) := by
            rw [filter_filter_eq]
            apply filter_congr_pred
            intro x _
            rw [hsplit x, hrb]
            simp only [radixBit]
            cases decide (key x % 2 ^ k = r % 2 ^ k) <;>
            cases decide ((key x / 2 ^ k) % 2 = 1) <;> rfl
          rw [hnil, List.nil_append, hkeep, hstab (r % 2 ^ k), filter_filter_eq]
          apply filter_congr_pred
          intro x _
          rw [hsplit x, hrb]
          rfl
        · have hrb0 : (r / 2 ^ k) % 2 = 0 := by omega
          have hnil : (radixSort3 key k L).s0.filter
              (fun x => radixBit key k x && decide (key x % 2 ^ (k + 1) = r)) = [] := by
            apply filter_eq_nil_of_false
            intro x _
            rw [hsplit x, hrb0]
            simp only [radixBit]
            by_cases h1 : (key x / 2 ^ k) % 2 = 1 <;> simp [h1]
          have hkeep : (radixSort3 key k L).s0.filter
              (fun x => !radixBit key k x && decide (key x % 2 ^ (k + 1) = r)) =
              ((radixSort3 key k L).s0.filter
                (fun x => decide (key x % 2 ^ k = r % 2 ^ k))).filter (fun x => !radixBit key k x) := by
            rw [filter_filter_eq]
            apply filter_congr_pred
            intro x _
            rw [hsplit x, hrb0]
            simp only [radixBit]
            rcases Nat.mod_two_eq_zero_or_one (key x / 2 ^ k) with hbit | hbit <;> simp [hbit]
          rw [hnil, List.append_nil, hkeep, hstab (r % 2 ^ k), filter_filter_eq]
          apply filter_congr_pred
          intro x _
          rw [hsplit x, hrb0]
          simp only [radixBit]
          rcases Nat.mod_two_eq_zero_or_one (key x / 2 ^ k) with hbit | hbit <;> simp [hbit]
      · have hnone : ∀ (xs : List α), xs.filter (fun x => decide (key x % 2 ^ (k + 1) = r)) = [] := by
          intro xs
          apply filter_eq_nil_of_false
          intro x _
          have hlt : key x % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt _ (Nat.two_pow_pos (k + 1))
          have hne : key x % 2 ^ (k + 1) ≠ r := by omega
          simp [hne]
        have h1 : (radixSort3 key k L).s0.filter
            (fun x => !radixBit key k x && decide (key x % 2 ^ (k + 1) = r)) = [] := by
          apply filter_eq_nil_of_false
          intro x _
          have hlt : key x % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt _ (Nat.two_pow_pos (k + 1))
          have hne : key x % 2 ^ (k + 1) ≠ r := by omega
          simp [hne]
        have h2 : (radixSort3 key k L).s0.filter
            (fun x => radixBit key k x && decide (key x % 2 ^ (k + 1) = r)) = [] := by
          apply filter_eq_nil_of_false
          intro x _
          have hlt : key x % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt _ (Nat.two_pow_pos (k + 1))
          have hne : key x % 2 ^ (k + 1) ≠ r := by omega
          simp [hne]
        rw [h1, h2, List.nil_append, hnone L]

theorem execLIFO_pop_push (t : Nat) (lst : LIFOState 3) (src dst : Fin 3)
    (hne : src ≠ dst) (hv : lst.valid = true) (hpos : 0 < (lst.stacks src).length) :
    let lst' := execLIFOAux t lst [.pop src, .push dst]
    lst'.valid = true ∧
    (lst'.stacks src).length = (lst.stacks src).length - 1 ∧
    (lst'.stacks dst).length = (lst.stacks dst).length + 1 ∧
    (∀ i : Fin 3, i ≠ src → i ≠ dst → (lst'.stacks i).length = (lst.stacks i).length) := by
  cases hs : lst.stacks src with
  | nil => rw [hs] at hpos; simp at hpos
  | cons u rest =>
    simp only [execLIFOAux, stepLIFO, hs, setStack]
    refine ⟨hv, ?_, ?_, ?_⟩
    · simp only [hne, ↓reduceIte, List.length_cons]; omega
    · simp only [hne.symm, ↓reduceIte, List.length_cons]
    · intro i his hid
      simp only [his, hid, ↓reduceIte]

theorem splitByBit_sync {α : Type} (bit : α → Bool) (pre : List (StackOp 3))
    (s0 s1 s2 : List α) (ops : List (StackOp 3))
    (hsync : SyncLIFO ⟨s0, s1, s2, ops⟩ (execLIFO (pre ++ ops.reverse))) :
    SyncLIFO (splitByBit bit s0 s1 s2 ops)
      (execLIFO (pre ++ (splitByBit bit s0 s1 s2 ops).opsRev.reverse)) := by
  induction s0 generalizing s1 s2 ops with
  | nil => exact hsync
  | cons x rest ih =>
    rcases hsync with ⟨hv, h0, h1, h2⟩
    have h0pos : 0 < ((execLIFO (pre ++ ops.reverse)).stacks ⟨0, by decide⟩).length := by
      simp only [List.length_cons] at h0; omega
    cases hb : bit x
    · simp only [splitByBit, hb, Bool.false_eq_true, ↓reduceIte]
      apply ih (x :: s1) s2 (.push ⟨1, by decide⟩ :: .pop ⟨0, by decide⟩ :: ops)
      have happ : pre ++ (.push ⟨1, by decide⟩ :: .pop ⟨0, by decide⟩ :: ops).reverse =
          (pre ++ ops.reverse) ++ [.pop ⟨0, by decide⟩, .push ⟨1, by decide⟩] := by
        simp [List.reverse_cons, List.append_assoc]
      rw [happ, execLIFO, execLIFOAux_append]
      rcases execLIFO_pop_push (0 + (pre ++ ops.reverse).length)
        (execLIFO (pre ++ ops.reverse)) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) hv h0pos
        with ⟨hv', h0', h1', hoth⟩
      refine ⟨hv', ?_, ?_, ?_⟩
      · simp only [execLIFO, List.length_cons] at h0 h0' ⊢; omega
      · simp only [execLIFO, List.length_cons] at h1 h1' ⊢; omega
      · have h2' := hoth ⟨2, by decide⟩ (by decide) (by decide)
        simpa [execLIFO] using h2'.trans h2
    · simp only [splitByBit, hb, ↓reduceIte]
      apply ih s1 (x :: s2) (.push ⟨2, by decide⟩ :: .pop ⟨0, by decide⟩ :: ops)
      have happ : pre ++ (.push ⟨2, by decide⟩ :: .pop ⟨0, by decide⟩ :: ops).reverse =
          (pre ++ ops.reverse) ++ [.pop ⟨0, by decide⟩, .push ⟨2, by decide⟩] := by
        simp [List.reverse_cons, List.append_assoc]
      rw [happ, execLIFO, execLIFOAux_append]
      rcases execLIFO_pop_push (0 + (pre ++ ops.reverse).length)
        (execLIFO (pre ++ ops.reverse)) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) hv h0pos
        with ⟨hv', h0', h2', hoth⟩
      refine ⟨hv', ?_, ?_, ?_⟩
      · simp only [execLIFO, List.length_cons] at h0 h0' ⊢; omega
      · have h1' := hoth ⟨1, by decide⟩ (by decide) (by decide)
        simpa [execLIFO] using h1'.trans h1
      · simp only [execLIFO, List.length_cons] at h2 h2' ⊢; omega

theorem pour2to0_sync {α : Type} (pre : List (StackOp 3))
    (s0 s1 s2 : List α) (ops : List (StackOp 3))
    (hsync : SyncLIFO ⟨s0, s1, s2, ops⟩ (execLIFO (pre ++ ops.reverse))) :
    SyncLIFO (pour2to0 s0 s1 s2 ops)
      (execLIFO (pre ++ (pour2to0 s0 s1 s2 ops).opsRev.reverse)) := by
  induction s2 generalizing s0 ops with
  | nil => exact hsync
  | cons x rest ih =>
    rcases hsync with ⟨hv, h0, h1, h2⟩
    have h2pos : 0 < ((execLIFO (pre ++ ops.reverse)).stacks ⟨2, by decide⟩).length := by
      simp only [List.length_cons] at h2; omega
    simp only [pour2to0]
    apply ih (x :: s0) (.push ⟨0, by decide⟩ :: .pop ⟨2, by decide⟩ :: ops)
    have happ : pre ++ (.push ⟨0, by decide⟩ :: .pop ⟨2, by decide⟩ :: ops).reverse =
        (pre ++ ops.reverse) ++ [.pop ⟨2, by decide⟩, .push ⟨0, by decide⟩] := by
      simp [List.reverse_cons, List.append_assoc]
    rw [happ, execLIFO, execLIFOAux_append]
    rcases execLIFO_pop_push (0 + (pre ++ ops.reverse).length)
      (execLIFO (pre ++ ops.reverse)) ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) hv h2pos
      with ⟨hv', h2', h0', hoth⟩
    refine ⟨hv', ?_, ?_, ?_⟩
    · simp only [execLIFO, List.length_cons] at h0 h0' ⊢; omega
    · have h1' := hoth ⟨1, by decide⟩ (by decide) (by decide)
      simpa [execLIFO] using h1'.trans h1
    · simp only [execLIFO, List.length_cons] at h2 h2' ⊢; omega

theorem pour1to0_sync {α : Type} (pre : List (StackOp 3))
    (s0 s1 s2 : List α) (ops : List (StackOp 3))
    (hsync : SyncLIFO ⟨s0, s1, s2, ops⟩ (execLIFO (pre ++ ops.reverse))) :
    SyncLIFO (pour1to0 s0 s1 s2 ops)
      (execLIFO (pre ++ (pour1to0 s0 s1 s2 ops).opsRev.reverse)) := by
  induction s1 generalizing s0 ops with
  | nil => exact hsync
  | cons x rest ih =>
    rcases hsync with ⟨hv, h0, h1, h2⟩
    have h1pos : 0 < ((execLIFO (pre ++ ops.reverse)).stacks ⟨1, by decide⟩).length := by
      simp only [List.length_cons] at h1; omega
    simp only [pour1to0]
    apply ih (x :: s0) (.push ⟨0, by decide⟩ :: .pop ⟨1, by decide⟩ :: ops)
    have happ : pre ++ (.push ⟨0, by decide⟩ :: .pop ⟨1, by decide⟩ :: ops).reverse =
        (pre ++ ops.reverse) ++ [.pop ⟨1, by decide⟩, .push ⟨0, by decide⟩] := by
      simp [List.reverse_cons, List.append_assoc]
    rw [happ, execLIFO, execLIFOAux_append]
    rcases execLIFO_pop_push (0 + (pre ++ ops.reverse).length)
      (execLIFO (pre ++ ops.reverse)) ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) hv h1pos
      with ⟨hv', h1', h0', hoth⟩
    refine ⟨hv', ?_, ?_, ?_⟩
    · simp only [execLIFO, List.length_cons] at h0 h0' ⊢; omega
    · simp only [execLIFO, List.length_cons] at h1 h1' ⊢; omega
    · have h2' := hoth ⟨2, by decide⟩ (by decide) (by decide)
      simpa [execLIFO] using h2'.trans h2

theorem radixPass3_sync {α : Type} (bit : α → Bool) (pre : List (StackOp 3)) (st : ThreeStack α)
    (hsync : SyncLIFO st (execLIFO (pre ++ st.opsRev.reverse))) :
    SyncLIFO (radixPass3 bit st) (execLIFO (pre ++ (radixPass3 bit st).opsRev.reverse)) := by
  rcases st with ⟨s0, s1, s2, ops⟩
  simp only [radixPass3]
  have h1 := splitByBit_sync bit pre s0 s1 s2 ops hsync
  have h2 := pour2to0_sync pre _ _ _ _ h1
  exact pour1to0_sync pre _ _ _ _ h2

theorem radixSort3From_sync {α : Type} (key : α → Nat) (k : Nat) (pre : List (StackOp 3))
    (st : ThreeStack α)
    (hsync : SyncLIFO st (execLIFO (pre ++ st.opsRev.reverse))) :
    SyncLIFO (radixSort3From key k st)
      (execLIFO (pre ++ (radixSort3From key k st).opsRev.reverse)) := by
  induction k with
  | zero => exact hsync
  | succ k ih => exact radixPass3_sync (radixBit key k) pre (radixSort3From key k st) ih

theorem radixSort3From_inv {α : Type} [DecidableEq α] (key : α → Nat) (k : Nat)
    (st0 : ThreeStack α) (h10 : st0.s1 = []) (h20 : st0.s2 = []) :
    let st := radixSort3From key k st0
    st.s1 = [] ∧
    st.s2 = [] ∧
    st.s0.length = st0.s0.length ∧
    st.opsRev.length = st0.opsRev.length + 4 * st0.s0.length * k ∧
    (∀ a : α, st.s0.count a = st0.s0.count a) ∧
    List.Pairwise (fun a b => key a % 2 ^ k ≤ key b % 2 ^ k) st.s0 ∧
    (∀ r : Nat, st.s0.filter (fun x => decide (key x % 2 ^ k = r)) =
      st0.s0.filter (fun x => decide (key x % 2 ^ k = r))) := by
  have hsame : ∀ j : Nat,
      (radixSort3From key j st0).s0 = (radixSort3 key j st0.s0).s0 ∧
      (radixSort3From key j st0).s1 = (radixSort3 key j st0.s0).s1 ∧
      (radixSort3From key j st0).s2 = (radixSort3 key j st0.s0).s2 ∧
      (radixSort3From key j st0).opsRev.length =
        st0.opsRev.length + (radixSort3 key j st0.s0).opsRev.length := by
    intro j
    induction j with
    | zero =>
      simp [radixSort3From, radixSort3, h10, h20]
    | succ j ih =>
      rcases ih with ⟨hs0, hs1, hs2, hlen⟩
      have hb := radixSort3_inv key j st0.s0
      rcases hb with ⟨hbs1, hbs2, _, _, _, _, _⟩
      have ha1 : (radixSort3From key j st0).s1 = [] := hs1.trans hbs1
      have ha2 : (radixSort3From key j st0).s2 = [] := hs2.trans hbs2
      rcases radixPass3_spec (radixBit key j) (radixSort3From key j st0) ha1 ha2
        with ⟨pa0, pa1, pa2, pal⟩
      rcases radixPass3_spec (radixBit key j) (radixSort3 key j st0.s0) hbs1 hbs2
        with ⟨pb0, pb1, pb2, pbl⟩
      simp only [radixSort3From, radixSort3] at *
      refine ⟨by rw [pa0, pb0, hs0], by rw [pa1, pb1], by rw [pa2, pb2], ?_⟩
      rw [pal, pbl, hs0, hlen]; omega
  rcases hsame k with ⟨hs0, hs1, hs2, hlen⟩
  rcases radixSort3_inv key k st0.s0 with ⟨b1, b2, bl, bo, bc, bp, bst⟩
  refine ⟨hs1.trans b1, hs2.trans b2, by rw [hs0, bl], by rw [hlen, bo],
          fun a => by rw [hs0, bc a], by rw [hs0]; exact bp, fun r => by rw [hs0, bst r]⟩

/-- Flagship Theorem 4 (Paper 11 Section 5 -- 3-Stack Double-Reversal Radix-2
    Stability, Full Sorting, Exact `4 * n * k` Contacts & Operational `ValidLIFO`):
    1. A single 3-stack double-reversal pass (`pop S0 -> S1/S2 by bit`, then
       `pour S2 -> S0`, then `pour S1 -> S0`) outputs exact `L.filter (!bit) ++ L.filter bit`,
       preserves relative order stably within both bit buckets in exact `4 * L.length`
       contacts, and satisfies operational `ValidLIFO (initPushes L.length ++ p.opsRev.reverse)`.
    2. Running `k` LSB-first passes sorts ANY list `L` of `n` items with keys `< 2^k`
       (including ANY permutation of `2^k` items!) stably in exact `4 * n * k` contacts,
       leaving `S1 = S2 = []`, preserving exact element multiplicities, and certifying
       operational `ValidLIFO (initPushes L.length ++ st.opsRev.reverse)` with exact
       `execLIFO` stack heights `(L.length, 0, 0)`. -/
theorem thm_radix2_three_stack_stable {α : Type} [DecidableEq α]
    (key : α → Nat) (k : Nat) (L : List α)
    (hkeys : ∀ x ∈ L, key x < 2 ^ k) :
    (∀ bit : α → Bool,
      let p := radixPass3 bit ⟨L, [], [], []⟩
      p.s0 = L.filter (fun x => !bit x) ++ L.filter bit ∧
      p.s0.filter (fun x => !bit x) = L.filter (fun x => !bit x) ∧
      p.s0.filter bit = L.filter bit ∧
      p.opsRev.length = 4 * L.length ∧
      ValidLIFO (initPushes L.length ++ p.opsRev.reverse)) ∧
    (let st := radixSort3 key k L
     st.s1 = [] ∧
     st.s2 = [] ∧
     st.s0.length = L.length ∧
     st.opsRev.length = 4 * L.length * k ∧
     ValidLIFO (initPushes L.length ++ st.opsRev.reverse) ∧
     SyncLIFO st (execLIFO (initPushes L.length ++ st.opsRev.reverse)) ∧
     (∀ a : α, st.s0.count a = L.count a) ∧
     List.Pairwise (fun a b => key a ≤ key b) st.s0 ∧
     (∀ r : Nat, st.s0.filter (fun x => decide (key x = r)) =
       L.filter (fun x => decide (key x = r)))) := by
  have hinit : SyncLIFO ⟨L, [], [], []⟩
      (execLIFO (initPushes L.length ++ ([] : List (StackOp 3)).reverse)) := by
    simpa using initPushes_sync L
  constructor
  · intro bit
    rcases radixPass3_spec bit ⟨L, [], [], []⟩ rfl rfl with ⟨h0, _, _, hl⟩
    rcases radixPass3_bucket_stable bit L with ⟨hb0, hb1⟩
    have hsync := radixPass3_sync bit (initPushes L.length) ⟨L, [], [], []⟩ hinit
    exact ⟨h0, by rw [h0, hb0], by rw [h0, hb1], by simpa using hl, hsync.1⟩
  · rcases radixSort3_inv key k L with ⟨hs1, hs2, hlen, hops, hcnt, hpw, hstab⟩
    have hsync : SyncLIFO (radixSort3 key k L)
        (execLIFO (initPushes L.length ++ (radixSort3 key k L).opsRev.reverse)) :=
      radixSort3From_sync key k (initPushes L.length) ⟨L, [], [], []⟩ hinit
    have hmem : ∀ x ∈ (radixSort3 key k L).s0, x ∈ L := by
      intro x hx
      have hpos : 0 < (radixSort3 key k L).s0.count x := List.count_pos_iff.mpr hx
      rw [hcnt x] at hpos
      exact List.count_pos_iff.mp hpos
    refine ⟨hs1, hs2, hlen, hops, hsync.1, hsync, hcnt, ?_, ?_⟩
    · apply List.Pairwise.imp_of_mem _ hpw
      intro a b ha hb hmod
      rw [Nat.mod_eq_of_lt (hkeys a (hmem a ha)), Nat.mod_eq_of_lt (hkeys b (hmem b hb))] at hmod
      exact hmod
    · intro r
      have h1 : (radixSort3 key k L).s0.filter (fun x => decide (key x = r)) =
          (radixSort3 key k L).s0.filter (fun x => decide (key x % 2 ^ k = r)) := by
        apply filter_congr_pred
        intro x hx
        rw [Nat.mod_eq_of_lt (hkeys x (hmem x hx))]
      have h2 : L.filter (fun x => decide (key x = r)) =
          L.filter (fun x => decide (key x % 2 ^ k = r)) := by
        apply filter_congr_pred
        intro x hx
        rw [Nat.mod_eq_of_lt (hkeys x hx)]
      rw [h1, h2, hstab r]

-- ============================================================================
-- Section 5: Gabber-Galil Even-Cycle 2-Matching Decomposition & Contact Ceiling
-- ============================================================================

def firstOddBit : Nat → Nat → Nat
  | 0, _ => 0
  | r + 1, step => if step % 2 = 1 then 0 else 1 + firstOddBit r (step / 2)

theorem firstOddBit_spec (r step : Nat) (h : step % 2 ^ r ≠ 0) :
    let a := firstOddBit r step
    a < r ∧ 2 ^ a ∣ step ∧ (step / 2 ^ a) % 2 = 1 := by
  induction r generalizing step with
  | zero =>
    exact False.elim (h (Nat.mod_one step))
  | succ r ih =>
    by_cases hodd : step % 2 = 1
    · simp only [firstOddBit, hodd, ↓reduceIte, Nat.pow_zero, Nat.div_one]
      exact ⟨Nat.zero_lt_succ r, Nat.one_dvd step, trivial⟩
    · have heven : step % 2 = 0 := by omega
      have hstep : step = 2 * (step / 2) := by omega
      have hhalf : (step / 2) % 2 ^ r ≠ 0 := by
        intro h0
        have hdvd : 2 ^ r ∣ step / 2 := Nat.dvd_of_mod_eq_zero h0
        rcases hdvd with ⟨q, hq⟩
        have hmul : step = 2 ^ (r + 1) * q := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.mul_assoc, ← hq]
          exact hstep
        have hzero : step % 2 ^ (r + 1) = 0 := by
          rw [hmul, Nat.mul_mod_right]
        exact h hzero
      rcases ih (step / 2) hhalf with ⟨hlt, hdvd, hbit⟩
      simp only [firstOddBit, hodd, ↓reduceIte]
      refine ⟨Nat.add_lt_add_left hlt 1 |> fun x => by omega, ?_, ?_⟩
      · rcases hdvd with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm (2 ^ firstOddBit r (step / 2)) 2,
            Nat.mul_assoc, ← hq]
        exact hstep
      · rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm (2 ^ firstOddBit r (step / 2)) 2,
            ← Nat.div_div_eq_div_mul]
        exact hbit

theorem mod_two_pow_div_bit (n r a : Nat) (har : a < r) :
    ((n % 2 ^ r) / 2 ^ a) % 2 = (n / 2 ^ a) % 2 := by
  have hd : r = a + 1 + (r - (a + 1)) := by omega
  have hpow : 2 ^ r = 2 ^ a * (2 * 2 ^ (r - (a + 1))) := by
    conv => lhs; rw [hd]
    rw [Nat.pow_add, Nat.pow_succ, Nat.mul_assoc]
  have hdivmod : n = n % 2 ^ r + 2 ^ r * (n / 2 ^ r) := (Nat.mod_add_div n (2 ^ r)).symm
  have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
  have hdiv : n / 2 ^ a = (n % 2 ^ r) / 2 ^ a + (2 * 2 ^ (r - (a + 1))) * (n / 2 ^ r) := by
    calc n / 2 ^ a
        = (n % 2 ^ r + 2 ^ r * (n / 2 ^ r)) / 2 ^ a := by rw [← hdivmod]
      _ = (n % 2 ^ r + 2 ^ a * ((2 * 2 ^ (r - (a + 1))) * (n / 2 ^ r))) / 2 ^ a := by
          rw [hpow, Nat.mul_assoc]
      _ = (n % 2 ^ r) / 2 ^ a + (2 * 2 ^ (r - (a + 1))) * (n / 2 ^ r) :=
          Nat.add_mul_div_left _ _ hpos
  rw [hdiv, Nat.mul_assoc]
  omega

theorem add_mod_two_pow_flips_bit (x step r a : Nat)
    (har : a < r) (hdvd : 2 ^ a ∣ step) (hodd : (step / 2 ^ a) % 2 = 1) :
    (((x + step) % 2 ^ r) / 2 ^ a) % 2 ≠ (x / 2 ^ a) % 2 := by
  rw [mod_two_pow_div_bit (x + step) r a har]
  rcases hdvd with ⟨q, hq⟩
  have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
  have hqeq : step / 2 ^ a = q := by
    rw [hq, Nat.mul_div_cancel_left q hpos]
  rw [hqeq] at hodd
  have hdiv : (x + step) / 2 ^ a = x / 2 ^ a + q := by
    rw [hq, Nat.add_mul_div_left x q hpos]
  rw [hdiv]
  omega

def IsMatching {V : Type} (E : V → V → Prop) : Prop :=
  (∀ u v, E u v → u ≠ v) ∧
  (∀ u v1 v2, E u v1 → E u v2 → v1 = v2) ∧
  (∀ u1 u2 v, E u1 v → E u2 v → u1 = u2) ∧
  (∀ u v w, E u v → ¬ E v w)

def UndirDegLeOne {V : Type} (E : V → V → Prop) : Prop :=
  let U : V → V → Prop := fun u v => E u v ∨ E v u
  (∀ u, ¬ U u u) ∧ (∀ u v1 v2, U u v1 → U u v2 → v1 = v2)

theorem isMatching_undirected_deg_le_one {V : Type} {E : V → V → Prop}
    (hM : IsMatching E) : UndirDegLeOne E := by
  rcases hM with ⟨hirr, hout, hin, hbip⟩
  refine ⟨?_, ?_⟩
  · intro u hu
    rcases hu with h | h <;> exact hirr u u h rfl
  · intro u v1 v2 h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hout u v1 v2 h1 h2
    · exact False.elim (hbip v2 u v1 h2 h1)
    · exact False.elim (hbip v1 u v2 h1 h2)
    · exact hin v1 v2 u h1 h2

structure TwoMatchingDecomp {V : Type} (f : V → V) : Prop where
  bijective : ∃ g : V → V, (∀ v, g (f v) = v) ∧ (∀ v, f (g v) = v)
  exists_two_matchings : ∃ M0 M1 : V → V → Prop,
    IsMatching M0 ∧ IsMatching M1 ∧
    UndirDegLeOne M0 ∧ UndirDegLeOne M1 ∧
    (∀ u v, ¬ (M0 u v ∧ M1 u v)) ∧
    (∀ u v, (M0 u v ∨ M1 u v) ↔ (f u = v ∧ f u ≠ u))

def rowShift (r : Nat) (stepFn : Nat → Nat)
    (p : Fin (2 ^ r) × Fin (2 ^ r)) : Fin (2 ^ r) × Fin (2 ^ r) :=
  (⟨(p.1.val + stepFn p.2.val) % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos r)⟩, p.2)

def rowShiftInv (r : Nat) (stepFn : Nat → Nat)
    (p : Fin (2 ^ r) × Fin (2 ^ r)) : Fin (2 ^ r) × Fin (2 ^ r) :=
  (⟨(p.1.val + (2 ^ r - stepFn p.2.val % 2 ^ r)) % 2 ^ r,
    Nat.mod_lt _ (Nat.two_pow_pos r)⟩, p.2)

def colShift (r : Nat) (stepFn : Nat → Nat)
    (p : Fin (2 ^ r) × Fin (2 ^ r)) : Fin (2 ^ r) × Fin (2 ^ r) :=
  (p.1, ⟨(p.2.val + stepFn p.1.val) % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos r)⟩)

theorem add_mod_sub_cancel (x s q : Nat) (hx : x < q) (hq : 0 < q) :
    ((x + s) % q + (q - s % q)) % q = x := by
  have hs : s % q < q := Nat.mod_lt s hq
  have h1 : ((x + s) % q + (q - s % q)) % q = (x + s + (q - s % q)) % q := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : x + s + (q - s % q) = x + q * (s / q + 1) := by
    have hdm := Nat.div_add_mod s q
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem add_sub_mod_cancel (x s q : Nat) (hx : x < q) (hq : 0 < q) :
    ((x + (q - s % q)) % q + s) % q = x := by
  have hs : s % q < q := Nat.mod_lt s hq
  have h1 : ((x + (q - s % q)) % q + s) % q = (x + (q - s % q) + s) % q := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : x + (q - s % q) + s = x + q * (s / q + 1) := by
    have hdm := Nat.div_add_mod s q
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem rowShift_two_matching_decomp (r : Nat) (stepFn : Nat → Nat) :
    TwoMatchingDecomp (rowShift r stepFn) := by
  have hq : 0 < 2 ^ r := Nat.two_pow_pos r
  have hbij : ∃ g : Fin (2 ^ r) × Fin (2 ^ r) → Fin (2 ^ r) × Fin (2 ^ r),
      (∀ v, g (rowShift r stepFn v) = v) ∧ (∀ v, rowShift r stepFn (g v) = v) := by
    refine ⟨rowShiftInv r stepFn, ?_, ?_⟩
    · intro ⟨x, y⟩
      simp only [rowShift, rowShiftInv, Prod.mk.injEq, Fin.ext_iff, and_true]
      exact add_mod_sub_cancel x.val (stepFn y.val) (2 ^ r) x.isLt hq
    · intro ⟨x, y⟩
      simp only [rowShift, rowShiftInv, Prod.mk.injEq, Fin.ext_iff, and_true]
      exact add_sub_mod_cancel x.val (stepFn y.val) (2 ^ r) x.isLt hq
  have hinj : ∀ u1 u2, rowShift r stepFn u1 = rowShift r stepFn u2 → u1 = u2 := by
    rcases hbij with ⟨g, hgf, _⟩
    intro u1 u2 heq
    have := congrArg g heq
    rwa [hgf u1, hgf u2] at this
  have hnonfix : ∀ u : Fin (2 ^ r) × Fin (2 ^ r),
      rowShift r stepFn u ≠ u ↔ stepFn u.2.val % 2 ^ r ≠ 0 := by
    intro ⟨x, y⟩
    constructor
    · intro hne h0
      apply hne
      simp only [rowShift, Prod.mk.injEq, Fin.ext_iff, and_true]
      rw [Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt x.isLt]
    · intro hne heq
      simp only [rowShift, Prod.mk.injEq, Fin.ext_iff, and_true] at heq
      have h1 : (x.val + stepFn y.val) % 2 ^ r = x.val := heq
      have h2 : ((x.val + stepFn y.val) % 2 ^ r + (2 ^ r - x.val)) % 2 ^ r =
                (x.val + (2 ^ r - x.val)) % 2 ^ r := by rw [h1]
      have h3 : ((x.val + stepFn y.val) % 2 ^ r + (2 ^ r - x.val)) % 2 ^ r =
                stepFn y.val % 2 ^ r := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hx : x.val + stepFn y.val + (2 ^ r - x.val) = stepFn y.val + 2 ^ r := by
          have := x.isLt; omega
        rw [hx, Nat.add_mod_right]
      have h4 : (x.val + (2 ^ r - x.val)) % 2 ^ r = 0 := by
        have := x.isLt
        have hx : x.val + (2 ^ r - x.val) = 2 ^ r := by omega
        rw [hx, Nat.mod_self]
      rw [h3, h4] at h2
      exact hne h2
  let M0 : (Fin (2 ^ r) × Fin (2 ^ r)) → (Fin (2 ^ r) × Fin (2 ^ r)) → Prop :=
    fun u v =>
      rowShift r stepFn u = v ∧
      rowShift r stepFn u ≠ u ∧
      (u.1.val / 2 ^ firstOddBit r (stepFn u.2.val)) % 2 = 0
  let M1 : (Fin (2 ^ r) × Fin (2 ^ r)) → (Fin (2 ^ r) × Fin (2 ^ r)) → Prop :=
    fun u v =>
      rowShift r stepFn u = v ∧
      rowShift r stepFn u ≠ u ∧
      (u.1.val / 2 ^ firstOddBit r (stepFn u.2.val)) % 2 = 1
  have hflip : ∀ u, rowShift r stepFn u ≠ u →
      ((rowShift r stepFn u).1.val / 2 ^ firstOddBit r (stepFn u.2.val)) % 2 ≠
      (u.1.val / 2 ^ firstOddBit r (stepFn u.2.val)) % 2 := by
    intro u hne
    have hs : stepFn u.2.val % 2 ^ r ≠ 0 := (hnonfix u).mp hne
    rcases firstOddBit_spec r (stepFn u.2.val) hs with ⟨har, hdvd, hodd⟩
    exact add_mod_two_pow_flips_bit u.1.val (stepFn u.2.val) r
      (firstOddBit r (stepFn u.2.val)) har hdvd hodd
  have hM0 : IsMatching M0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v ⟨hev, hne, _⟩ heq; subst heq; exact hne hev
    · intro u v1 v2 ⟨h1, _, _⟩ ⟨h2, _, _⟩; exact h1.symm.trans h2
    · intro u1 u2 v ⟨h1, _, _⟩ ⟨h2, _, _⟩; exact hinj u1 u2 (h1.trans h2.symm)
    · intro u v w ⟨hev, hne, hbu⟩ ⟨_, _, hbv⟩
      have hfl := hflip u hne
      have hy : v.2 = u.2 := by rw [← hev]; rfl
      rw [hy] at hbv
      rw [hev] at hfl
      omega
  have hM1 : IsMatching M1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v ⟨hev, hne, _⟩ heq; subst heq; exact hne hev
    · intro u v1 v2 ⟨h1, _, _⟩ ⟨h2, _, _⟩; exact h1.symm.trans h2
    · intro u1 u2 v ⟨h1, _, _⟩ ⟨h2, _, _⟩; exact hinj u1 u2 (h1.trans h2.symm)
    · intro u v w ⟨hev, hne, hbu⟩ ⟨_, _, hbv⟩
      have hfl := hflip u hne
      have hy : v.2 = u.2 := by rw [← hev]; rfl
      rw [hy] at hbv
      rw [hev] at hfl
      omega
  refine ⟨hbij, M0, M1, hM0, hM1,
          isMatching_undirected_deg_le_one hM0,
          isMatching_undirected_deg_le_one hM1, ?_, ?_⟩
  · intro u v ⟨⟨_, _, h0⟩, ⟨_, _, h1⟩⟩; omega
  · intro u v
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases Nat.mod_two_eq_zero_or_one
        (u.1.val / 2 ^ firstOddBit r (stepFn u.2.val)) with hb | hb
      · exact Or.inl ⟨h1, h2, hb⟩
      · exact Or.inr ⟨h1, h2, hb⟩

theorem colShift_two_matching_decomp (r : Nat) (stepFn : Nat → Nat) :
    TwoMatchingDecomp (colShift r stepFn) := by
  rcases rowShift_two_matching_decomp r stepFn with
    ⟨⟨g, hgf, hfg⟩, M0, M1, hM0, hM1, _, _, hdisj, hcov⟩
  have hconj : ∀ p, colShift r stepFn p = (rowShift r stepFn p.swap).swap := by
    intro ⟨x, y⟩; rfl
  have hswap_inv : ∀ p : Fin (2 ^ r) × Fin (2 ^ r), p.swap.swap = p := by
    intro ⟨x, y⟩; rfl
  have hswap_inj : ∀ p1 p2 : Fin (2 ^ r) × Fin (2 ^ r), p1.swap = p2.swap → p1 = p2 := by
    intro p1 p2 h
    have := congrArg Prod.swap h
    rwa [hswap_inv p1, hswap_inv p2] at this
  have hM0' : IsMatching (fun u v : Fin (2 ^ r) × Fin (2 ^ r) => M0 u.swap v.swap) := by
    rcases hM0 with ⟨hirr, hout, hin, hbip⟩
    exact ⟨fun u v h heq => hirr _ _ h (by rw [heq]),
           fun u v1 v2 h1 h2 => hswap_inj _ _ (hout _ _ _ h1 h2),
           fun u1 u2 v h1 h2 => hswap_inj _ _ (hin _ _ _ h1 h2),
           fun u v w h1 h2 => hbip _ _ _ h1 h2⟩
  have hM1' : IsMatching (fun u v : Fin (2 ^ r) × Fin (2 ^ r) => M1 u.swap v.swap) := by
    rcases hM1 with ⟨hirr, hout, hin, hbip⟩
    exact ⟨fun u v h heq => hirr _ _ h (by rw [heq]),
           fun u v1 v2 h1 h2 => hswap_inj _ _ (hout _ _ _ h1 h2),
           fun u1 u2 v h1 h2 => hswap_inj _ _ (hin _ _ _ h1 h2),
           fun u v w h1 h2 => hbip _ _ _ h1 h2⟩
  refine ⟨⟨fun p => (g p.swap).swap, ?_, ?_⟩,
          fun u v => M0 u.swap v.swap, fun u v => M1 u.swap v.swap,
          hM0', hM1',
          isMatching_undirected_deg_le_one hM0',
          isMatching_undirected_deg_le_one hM1', ?_, ?_⟩
  · intro p; dsimp only; rw [hconj p, hswap_inv, hgf, hswap_inv]
  · intro p; dsimp only; rw [hconj, hswap_inv, hfg, hswap_inv]
  · intro u v h; exact hdisj u.swap v.swap h
  · intro u v
    rw [hcov u.swap v.swap, hconj u]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [h1, hswap_inv], fun heq => h2 ?_⟩
      have := congrArg Prod.swap heq
      rwa [hswap_inv] at this
    · rintro ⟨h1, h2⟩
      refine ⟨?_, fun heq => h2 (by rw [heq, hswap_inv])⟩
      have := congrArg Prod.swap h1
      rwa [hswap_inv] at this

def gg1 (r : Nat) := rowShift r (fun y => 2 * y)
def gg2 (r : Nat) := rowShift r (fun y => 2 * y + 1)
def gg3 (r : Nat) := colShift r (fun x => 2 * x)
def gg4 (r : Nat) := colShift r (fun x => 2 * x + 1)

/-- 3-stack pop-and-restore matching sweep (`S0 -> S1`, then `S1 -> S0`):
    restores `S0` identically in exact `4 * n` contacts while realizing adjacent
    matched pairs along the spine. -/
def matchingSweep3 {α : Type} (st : ThreeStack α) : ThreeStack α :=
  let st1 := splitByBit (fun _ => false) st.s0 st.s1 st.s2 st.opsRev
  pour1to0 st1.s0 st1.s1 st1.s2 st1.opsRev

theorem matchingSweep3_spec {α : Type} (st : ThreeStack α)
    (hs1 : st.s1 = []) (hs2 : st.s2 = []) :
    let st' := matchingSweep3 st
    st'.s0 = st.s0 ∧
    st'.s1 = [] ∧
    st'.s2 = [] ∧
    st'.opsRev.length = st.opsRev.length + 4 * st.s0.length := by
  rcases st with ⟨s0, s1, s2, ops⟩
  simp only at hs1 hs2
  subst hs1; subst hs2
  simp only [matchingSweep3]
  rcases splitByBit_spec (fun _ : α => false) s0 [] [] ops with ⟨h10, h11, h12, h1l⟩
  rcases pour1to0_spec
    (splitByBit (fun _ => false) s0 [] [] ops).s0
    (splitByBit (fun _ => false) s0 [] [] ops).s1
    (splitByBit (fun _ => false) s0 [] [] ops).s2
    (splitByBit (fun _ => false) s0 [] [] ops).opsRev with ⟨h20, h21, h22, h2l⟩
  have hfilt : s0.filter (fun _ => !false) = s0 := by simp
  rw [hfilt, List.append_nil] at h11
  have hfilt0 : s0.filter (fun _ => false) = [] :=
    filter_eq_nil_of_false (fun _ => false) s0 (fun _ _ => rfl)
  rw [hfilt0, List.reverse_nil, List.append_nil] at h12
  refine ⟨?_, h21, ?_, ?_⟩
  · rw [h20, h11, h10, List.reverse_reverse, List.append_nil]
  · rw [h22, h12]
  · rw [h2l, h1l, h11, List.length_reverse]; omega

theorem matchingSweep3_sync {α : Type} (pre : List (StackOp 3)) (st : ThreeStack α)
    (hsync : SyncLIFO st (execLIFO (pre ++ st.opsRev.reverse))) :
    SyncLIFO (matchingSweep3 st)
      (execLIFO (pre ++ (matchingSweep3 st).opsRev.reverse)) := by
  rcases st with ⟨s0, s1, s2, ops⟩
  simp only [matchingSweep3]
  have h1 := splitByBit_sync (fun _ : α => false) pre s0 s1 s2 ops hsync
  exact pour1to0_sync pre _ _ _ _ h1

def enumFinAux : (k n : Nat) → k ≤ n → List (Fin n)
  | 0, _, _ => []
  | k + 1, n, hk => ⟨k, hk⟩ :: enumFinAux k n (Nat.le_of_succ_le hk)

def enumFin (n : Nat) : List (Fin n) :=
  enumFinAux n n (Nat.le_refl n)

theorem enumFinAux_length (k n : Nat) (hk : k ≤ n) :
    (enumFinAux k n hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [enumFinAux, ih (Nat.le_of_succ_le hk)]

theorem enumFinAux_count (k n : Nat) (hk : k ≤ n) (x : Fin n) :
    (enumFinAux k n hk).count x = if x.val < k then 1 else 0 := by
  induction k with
  | zero => simp [enumFinAux]
  | succ k ih =>
    simp only [enumFinAux, List.count_cons, ih (Nat.le_of_succ_le hk)]
    by_cases hxeq : (⟨k, hk⟩ : Fin n) = x
    · have hxv : x.val = k := by rw [← hxeq]
      simp [hxeq, hxv]
    · have hne : x.val ≠ k := by
        intro hv; apply hxeq; exact Fin.ext hv.symm
      have hbeq : ((⟨k, hk⟩ : Fin n) == x) = false := beq_false_of_ne hxeq
      simp only [hbeq]
      by_cases hlt : x.val < k
      · have hlt' : x.val < k + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ (x.val < k + 1) := by omega
        simp [hlt, hlt']

theorem enumFin_props (n : Nat) :
    (enumFin n).length = n ∧ ∀ x : Fin n, (enumFin n).count x = 1 := by
  refine ⟨enumFinAux_length n n (Nat.le_refl n), ?_⟩
  intro x
  rw [enumFin, enumFinAux_count n n (Nat.le_refl n) x]
  simp [x.isLt]

def allGridVerts (r : Nat) : List (Fin (2 ^ r) × Fin (2 ^ r)) :=
  (enumFin (2 ^ r)).flatMap (fun y => (enumFin (2 ^ r)).map (fun x => (x, y)))

theorem list_count_map_pair_left {α β : Type} [DecidableEq α] [DecidableEq β]
    (xs : List α) (y0 y : β) (x : α) :
    (xs.map (fun a => (a, y0))).count (x, y) = if y0 = y then xs.count x else 0 := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases hy : y0 = y
    · subst hy
      by_cases ha : a = x
      · subst ha; simp
      · have h1 : ((a, y0) == (x, y0)) = false := beq_false_of_ne (by intro h; cases h; exact ha rfl)
        have h2 : (a == x) = false := beq_false_of_ne ha
        simp [h1, h2]
    · have h1 : ((a, y0) == (x, y)) = false := beq_false_of_ne (by intro h; cases h; exact hy rfl)
      simp [hy, h1]

def sumNat : List Nat → Nat
  | [] => 0
  | x :: rest => x + sumNat rest

theorem list_count_flatMap {α β : Type} [DecidableEq β]
    (xs : List α) (f : α → List β) (b : β) :
    (xs.flatMap f).count b = sumNat (xs.map (fun a => (f a).count b)) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.count_append, List.map_cons, sumNat, ih]

theorem list_length_flatMap {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = sumNat (xs.map (fun a => (f a).length)) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, sumNat, ih]

theorem sumNat_const {α : Type} (xs : List α) (c : Nat) :
    sumNat (xs.map (fun _ => c)) = xs.length * c := by
  induction xs with
  | nil => simp [sumNat]
  | cons _ rest ih =>
    simp only [List.map_cons, sumNat, ih, List.length_cons, Nat.succ_mul]
    omega

theorem sumNat_indicator_eq_count {α : Type} [DecidableEq α] (xs : List α) (y : α) :
    sumNat (xs.map (fun a => if a = y then 1 else 0)) = xs.count y := by
  induction xs with
  | nil => simp [sumNat]
  | cons a rest ih =>
    simp only [List.map_cons, sumNat, ih, List.count_cons]
    by_cases h : a = y
    · subst h; simp; omega
    · have hb : (a == y) = false := beq_false_of_ne h
      simp [h, hb]

theorem allGridVerts_props (r : Nat) :
    (allGridVerts r).length = 2 ^ (2 * r) ∧
    ∀ p : Fin (2 ^ r) × Fin (2 ^ r), (allGridVerts r).count p = 1 := by
  rcases enumFin_props (2 ^ r) with ⟨hlen, hcnt⟩
  constructor
  · simp only [allGridVerts, list_length_flatMap, List.length_map, hlen, sumNat_const]
    have hpow : 2 ^ r * 2 ^ r = 2 ^ (2 * r) := by
      rw [← Nat.pow_add]; congr 1; omega
    exact hpow
  · intro ⟨x, y⟩
    simp only [allGridVerts, list_count_flatMap]
    have hcongr : (enumFin (2 ^ r)).map (fun y0 => ((enumFin (2 ^ r)).map (fun a => (a, y0))).count (x, y)) =
        (enumFin (2 ^ r)).map (fun y0 => if y0 = y then 1 else 0) := by
      apply List.map_congr_left
      intro y0 _
      rw [list_count_map_pair_left, hcnt x]
    rw [hcongr, sumNat_indicator_eq_count, hcnt y]

def dropBit (a x : Nat) : Nat :=
  (x / 2 ^ (a + 1)) * 2 ^ a + x % 2 ^ a

theorem dropBit_reconstruct (a x : Nat) :
    x = (x / 2 ^ (a + 1)) * 2 ^ (a + 1) + ((x / 2 ^ a) % 2) * 2 ^ a + x % 2 ^ a := by
  have h1 : x = x / 2 ^ a * 2 ^ a + x % 2 ^ a := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod x (2 ^ a)).symm
  have h2 : x / 2 ^ a = (x / 2 ^ (a + 1)) * 2 + (x / 2 ^ a) % 2 := by
    have hdiv : x / 2 ^ (a + 1) = (x / 2 ^ a) / 2 := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hdiv, Nat.mul_comm]
    exact (Nat.div_add_mod (x / 2 ^ a) 2).symm
  have h3 : x / 2 ^ a * 2 ^ a = (x / 2 ^ (a + 1)) * 2 ^ (a + 1) + ((x / 2 ^ a) % 2) * 2 ^ a := by
    have hmul := congrArg (· * 2 ^ a) h2
    rw [Nat.add_mul, Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm 2 (2 ^ a)] at hmul
    exact hmul
  omega

theorem dropBit_lt (a x r : Nat) (har : a < r) (hx : x < 2 ^ r) :
    2 * dropBit a x + 1 < 2 ^ r := by
  unfold dropBit
  have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
  have hmod : x % 2 ^ a < 2 ^ a := Nat.mod_lt x hpos
  have hd : r = (a + 1) + (r - (a + 1)) := by omega
  have hpow : 2 ^ r = 2 ^ (a + 1) * 2 ^ (r - (a + 1)) := by
    conv => lhs; rw [hd]
    rw [Nat.pow_add]
  have hq : x / 2 ^ (a + 1) < 2 ^ (r - (a + 1)) := by
    rw [hpow] at hx
    exact Nat.div_lt_of_lt_mul hx
  have h1 : (x / 2 ^ (a + 1)) * 2 ^ a + x % 2 ^ a < 2 ^ (r - (a + 1)) * 2 ^ a := by
    have hle : (x / 2 ^ (a + 1)) + 1 ≤ 2 ^ (r - (a + 1)) := hq
    have hm := Nat.mul_le_mul_right (2 ^ a) hle
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  have h2 : 2 * (2 ^ (r - (a + 1)) * 2 ^ a) = 2 ^ r := by
    rw [hpow, Nat.pow_succ, Nat.mul_comm (2 ^ (r - (a + 1))) (2 ^ a),
        ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ a)]
  omega

theorem dropBit_inj (a x1 x2 : Nat)
    (hd : dropBit a x1 = dropBit a x2)
    (hb : (x1 / 2 ^ a) % 2 = (x2 / 2 ^ a) % 2) : x1 = x2 := by
  have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
  have hm1 : x1 % 2 ^ a < 2 ^ a := Nat.mod_lt x1 hpos
  have hm2 : x2 % 2 ^ a < 2 ^ a := Nat.mod_lt x2 hpos
  unfold dropBit at hd
  have hmod_eq : x1 % 2 ^ a = x2 % 2 ^ a := by
    have h1 := congrArg (· % 2 ^ a) hd
    rw [Nat.mul_comm (x1 / 2 ^ (a + 1)), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hm1,
        Nat.mul_comm (x2 / 2 ^ (a + 1)), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hm2] at h1
    exact h1
  have hdiv_eq : x1 / 2 ^ (a + 1) = x2 / 2 ^ (a + 1) := by
    have h1 : (x1 / 2 ^ (a + 1)) * 2 ^ a = (x2 / 2 ^ (a + 1)) * 2 ^ a := by omega
    exact Nat.eq_of_mul_eq_mul_right hpos h1
  rw [dropBit_reconstruct a x1, dropBit_reconstruct a x2, hdiv_eq, hb, hmod_eq]

def rowMatchKey (r : Nat) (stepFn : Nat → Nat) (c : Nat)
    (p : Fin (2 ^ r) × Fin (2 ^ r)) : Nat :=
  let step := stepFn p.2.val
  if step % 2 ^ r = 0 then
    p.2.val * 2 ^ r + p.1.val
  else
    let a := firstOddBit r step
    if (p.1.val / 2 ^ a) % 2 = c then
      p.2.val * 2 ^ r + 2 * dropBit a p.1.val
    else
      p.2.val * 2 ^ r + 2 * dropBit a (rowShiftInv r stepFn p).1.val + 1

def colMatchKey (r : Nat) (stepFn : Nat → Nat) (c : Nat)
    (p : Fin (2 ^ r) × Fin (2 ^ r)) : Nat :=
  rowMatchKey r stepFn c p.swap

theorem rowMatchKey_props (r : Nat) (stepFn : Nat → Nat) (c : Nat) (hc : c < 2) :
    (∀ p, rowMatchKey r stepFn c p < 2 ^ (2 * r)) ∧
    (∀ p1 p2, rowMatchKey r stepFn c p1 = rowMatchKey r stepFn c p2 → p1 = p2) ∧
    (∀ u, rowShift r stepFn u ≠ u →
      (u.1.val / 2 ^ firstOddBit r (stepFn u.2.val)) % 2 = c →
      rowMatchKey r stepFn c u % 2 = 0 ∧
      rowMatchKey r stepFn c (rowShift r stepFn u) = rowMatchKey r stepFn c u + 1) := by
  have hq : 0 < 2 ^ r := Nat.two_pow_pos r
  have h2r : 2 ^ r * 2 ^ r = 2 ^ (2 * r) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hrem_lt : ∀ p : Fin (2 ^ r) × Fin (2 ^ r),
      (if stepFn p.2.val % 2 ^ r = 0 then p.1.val
       else if (p.1.val / 2 ^ firstOddBit r (stepFn p.2.val)) % 2 = c then
         2 * dropBit (firstOddBit r (stepFn p.2.val)) p.1.val
       else 2 * dropBit (firstOddBit r (stepFn p.2.val)) (rowShiftInv r stepFn p).1.val + 1) < 2 ^ r := by
    intro p
    by_cases hs : stepFn p.2.val % 2 ^ r = 0
    · simp only [hs, ↓reduceIte]; exact p.1.isLt
    · simp only [hs, ↓reduceIte]
      have har : firstOddBit r (stepFn p.2.val) < r := (firstOddBit_spec r _ hs).1
      by_cases hb : (p.1.val / 2 ^ firstOddBit r (stepFn p.2.val)) % 2 = c
      · simp only [hb, ↓reduceIte]
        have := dropBit_lt (firstOddBit r (stepFn p.2.val)) p.1.val r har p.1.isLt; omega
      · simp only [hb, ↓reduceIte]
        exact dropBit_lt (firstOddBit r (stepFn p.2.val))
          (rowShiftInv r stepFn p).1.val r har (rowShiftInv r stepFn p).1.isLt
  have hsplit_key : ∀ p : Fin (2 ^ r) × Fin (2 ^ r),
      rowMatchKey r stepFn c p = p.2.val * 2 ^ r +
        (if stepFn p.2.val % 2 ^ r = 0 then p.1.val
         else if (p.1.val / 2 ^ firstOddBit r (stepFn p.2.val)) % 2 = c then
           2 * dropBit (firstOddBit r (stepFn p.2.val)) p.1.val
         else 2 * dropBit (firstOddBit r (stepFn p.2.val)) (rowShiftInv r stepFn p).1.val + 1) := by
    intro p
    unfold rowMatchKey
    by_cases hs : stepFn p.2.val % 2 ^ r = 0
    · simp [hs]
    · simp only [hs, ↓reduceIte]
      by_cases hb : (p.1.val / 2 ^ firstOddBit r (stepFn p.2.val)) % 2 = c
      · simp [hb]
      · simp [hb]; omega
  have hinv_cancel : ∀ p : Fin (2 ^ r) × Fin (2 ^ r),
      rowShiftInv r stepFn (rowShift r stepFn p) = p ∧
      rowShift r stepFn (rowShiftInv r stepFn p) = p := by
    intro ⟨x, y⟩
    constructor
    · simp only [rowShift, rowShiftInv, Prod.mk.injEq, Fin.ext_iff, and_true]
      exact add_mod_sub_cancel x.val (stepFn y.val) (2 ^ r) x.isLt hq
    · simp only [rowShift, rowShiftInv, Prod.mk.injEq, Fin.ext_iff, and_true]
      exact add_sub_mod_cancel x.val (stepFn y.val) (2 ^ r) x.isLt hq
  refine ⟨?_, ?_, ?_⟩
  · intro p
    rw [hsplit_key p, ← h2r]
    have hlt := hrem_lt p
    have hy : p.2.val + 1 ≤ 2 ^ r := p.2.isLt
    have hm := Nat.mul_le_mul_right (2 ^ r) hy
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  · intro p1 p2 heq
    rw [hsplit_key p1, hsplit_key p2] at heq
    have hl1 := hrem_lt p1
    have hl2 := hrem_lt p2
    have hy_val : p1.2.val = p2.2.val := by
      have hd := congrArg (· / 2 ^ r) heq
      rw [Nat.mul_comm p1.2.val, Nat.mul_add_div hq, Nat.div_eq_of_lt hl1,
          Nat.mul_comm p2.2.val, Nat.mul_add_div hq, Nat.div_eq_of_lt hl2] at hd
      omega
    have hy : p1.2 = p2.2 := Fin.ext hy_val
    have hrem_eq :
        (if stepFn p2.2.val % 2 ^ r = 0 then p1.1.val
         else if (p1.1.val / 2 ^ firstOddBit r (stepFn p2.2.val)) % 2 = c then
           2 * dropBit (firstOddBit r (stepFn p2.2.val)) p1.1.val
         else 2 * dropBit (firstOddBit r (stepFn p2.2.val)) (rowShiftInv r stepFn p1).1.val + 1) =
        (if stepFn p2.2.val % 2 ^ r = 0 then p2.1.val
         else if (p2.1.val / 2 ^ firstOddBit r (stepFn p2.2.val)) % 2 = c then
           2 * dropBit (firstOddBit r (stepFn p2.2.val)) p2.1.val
         else 2 * dropBit (firstOddBit r (stepFn p2.2.val)) (rowShiftInv r stepFn p2).1.val + 1) := by
      rw [hy_val] at heq; omega
    by_cases hs : stepFn p2.2.val % 2 ^ r = 0
    · simp only [hs, ↓reduceIte] at hrem_eq
      exact Prod.ext (Fin.ext hrem_eq) hy
    · simp only [hs, ↓reduceIte] at hrem_eq
      let a := firstOddBit r (stepFn p2.2.val)
      have ha_spec := firstOddBit_spec r (stepFn p2.2.val) hs
      change (if (p1.1.val / 2 ^ a) % 2 = c then 2 * dropBit a p1.1.val
              else 2 * dropBit a (rowShiftInv r stepFn p1).1.val + 1) =
             (if (p2.1.val / 2 ^ a) % 2 = c then 2 * dropBit a p2.1.val
              else 2 * dropBit a (rowShiftInv r stepFn p2).1.val + 1) at hrem_eq
      by_cases hb1 : (p1.1.val / 2 ^ a) % 2 = c <;>
      by_cases hb2 : (p2.1.val / 2 ^ a) % 2 = c
      · simp only [hb1, hb2, ↓reduceIte] at hrem_eq
        have hdb : dropBit a p1.1.val = dropBit a p2.1.val := by omega
        exact Prod.ext (Fin.ext (dropBit_inj a _ _ hdb (hb1.trans hb2.symm))) hy
      · simp only [hb1, hb2, ↓reduceIte] at hrem_eq; omega
      · simp only [hb1, hb2, ↓reduceIte] at hrem_eq; omega
      · simp only [hb1, hb2, ↓reduceIte] at hrem_eq
        have hdb : dropBit a (rowShiftInv r stepFn p1).1.val =
            dropBit a (rowShiftInv r stepFn p2).1.val := by omega
        have hfl1 : ((rowShiftInv r stepFn p1).1.val / 2 ^ a) % 2 = c := by
          have hfl := add_mod_two_pow_flips_bit (rowShiftInv r stepFn p1).1.val
            (stepFn p2.2.val) r a ha_spec.1 ha_spec.2.1 ha_spec.2.2
          have hback : (rowShift r stepFn (rowShiftInv r stepFn p1)).1.val = p1.1.val := by
            rw [(hinv_cancel p1).2]
          have hyinv : (rowShiftInv r stepFn p1).2.val = p2.2.val := hy_val
          simp only [rowShift, hyinv] at hback
          rw [hback] at hfl
          have hm1 : (p1.1.val / 2 ^ a) % 2 < 2 := Nat.mod_lt _ (by omega)
          have hm2 : ((rowShiftInv r stepFn p1).1.val / 2 ^ a) % 2 < 2 := Nat.mod_lt _ (by omega)
          omega
        have hfl2 : ((rowShiftInv r stepFn p2).1.val / 2 ^ a) % 2 = c := by
          have hfl := add_mod_two_pow_flips_bit (rowShiftInv r stepFn p2).1.val
            (stepFn p2.2.val) r a ha_spec.1 ha_spec.2.1 ha_spec.2.2
          have hback : (rowShift r stepFn (rowShiftInv r stepFn p2)).1.val = p2.1.val := by
            rw [(hinv_cancel p2).2]
          have hyinv : (rowShiftInv r stepFn p2).2.val = p2.2.val := rfl
          simp only [rowShift, hyinv] at hback
          rw [hback] at hfl
          have hm1 : (p2.1.val / 2 ^ a) % 2 < 2 := Nat.mod_lt _ (by omega)
          have hm2 : ((rowShiftInv r stepFn p2).1.val / 2 ^ a) % 2 < 2 := Nat.mod_lt _ (by omega)
          omega
        have hxinv : (rowShiftInv r stepFn p1).1 = (rowShiftInv r stepFn p2).1 :=
          Fin.ext (dropBit_inj a _ _ hdb (hfl1.trans hfl2.symm))
        have hpinv : rowShiftInv r stepFn p1 = rowShiftInv r stepFn p2 :=
          Prod.ext hxinv hy
        have := congrArg (rowShift r stepFn) hpinv
        rwa [(hinv_cancel p1).2, (hinv_cancel p2).2] at this
  · intro u hne hbu
    have hs : stepFn u.2.val % 2 ^ r ≠ 0 := by
      intro h0; apply hne
      rcases u with ⟨x, y⟩
      simp only [rowShift, Prod.mk.injEq, Fin.ext_iff, and_true]
      rw [Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt x.isLt]
    rcases firstOddBit_spec r (stepFn u.2.val) hs with ⟨har, hdvd, hodd⟩
    have hfl := add_mod_two_pow_flips_bit u.1.val (stepFn u.2.val) r
      (firstOddBit r (stepFn u.2.val)) har hdvd hodd
    have hbv : ((rowShift r stepFn u).1.val / 2 ^ firstOddBit r (stepFn u.2.val)) % 2 ≠ c := by
      rw [← hbu]; exact hfl
    have hy : (rowShift r stepFn u).2 = u.2 := rfl
    have hku : rowMatchKey r stepFn c u =
        u.2.val * 2 ^ r + 2 * dropBit (firstOddBit r (stepFn u.2.val)) u.1.val := by
      unfold rowMatchKey; simp [hs, hbu]
    have hkv : rowMatchKey r stepFn c (rowShift r stepFn u) =
        u.2.val * 2 ^ r + 2 * dropBit (firstOddBit r (stepFn u.2.val)) u.1.val + 1 := by
      unfold rowMatchKey
      simp only [hy, hs, ↓reduceIte, hbv, (hinv_cancel u).1]
    constructor
    · rw [hku]
      have h2mod : 2 ^ r % 2 = 0 := by
        cases r with
        | zero => omega
        | succ r' => rw [Nat.pow_succ, Nat.mul_mod_left]
      rw [Nat.add_mod, Nat.mul_mod, h2mod]
      simp
    · rw [hku, hkv]

theorem colMatchKey_props (r : Nat) (stepFn : Nat → Nat) (c : Nat) (hc : c < 2) :
    (∀ p, colMatchKey r stepFn c p < 2 ^ (2 * r)) ∧
    (∀ p1 p2, colMatchKey r stepFn c p1 = colMatchKey r stepFn c p2 → p1 = p2) ∧
    (∀ u, colShift r stepFn u ≠ u →
      (u.2.val / 2 ^ firstOddBit r (stepFn u.1.val)) % 2 = c →
      colMatchKey r stepFn c u % 2 = 0 ∧
      colMatchKey r stepFn c (colShift r stepFn u) = colMatchKey r stepFn c u + 1) := by
  rcases rowMatchKey_props r stepFn c hc with ⟨hlt, hinj, hpair⟩
  have hswap_inv : ∀ p : Fin (2 ^ r) × Fin (2 ^ r), p.swap.swap = p := fun ⟨_, _⟩ => rfl
  refine ⟨fun p => hlt p.swap, ?_, ?_⟩
  · intro p1 p2 heq
    have h := hinj p1.swap p2.swap heq
    have h2 := congrArg Prod.swap h
    rwa [hswap_inv p1, hswap_inv p2] at h2
  · intro u hne hbu
    have hne' : rowShift r stepFn u.swap ≠ u.swap := by
      intro heq; apply hne
      rcases u with ⟨x, y⟩
      have h2 := congrArg Prod.swap heq
      simpa [colShift, rowShift] using h2
    have hcol : (colShift r stepFn u).swap = rowShift r stepFn u.swap := by
      rcases u with ⟨x, y⟩; rfl
    have hp := hpair u.swap hne' hbu
    simp only [colMatchKey, hcol]
    exact hp

theorem pairwise_le_to_lt_of_count_one {α : Type} [DecidableEq α] (key : α → Nat)
    (hinj : ∀ a b, key a = key b → a = b) (xs : List α)
    (hcnt : ∀ a ∈ xs, xs.count a = 1)
    (hpw : List.Pairwise (fun a b => key a ≤ key b) xs) :
    List.Pairwise (fun a b => key a < key b) xs := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x rest ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hx, hr⟩
    have hx_notin : x ∉ rest := by
      intro hmem
      have hc1 := hcnt x (List.mem_cons_self ..)
      simp only [List.count_cons_self] at hc1
      have hpos : 0 < rest.count x := List.count_pos_iff.mpr hmem
      omega
    have hrest_cnt : ∀ a ∈ rest, rest.count a = 1 := by
      intro a ha
      have hne : x ≠ a := fun heq => hx_notin (heq ▸ ha)
      have hc := hcnt a (List.mem_cons_of_mem x ha)
      have hb : (x == a) = false := beq_false_of_ne hne
      simp [List.count_cons, hb] at hc
      exact hc
    refine List.pairwise_cons.mpr ⟨?_, ih hrest_cnt hr⟩
    intro y hy
    have hle := hx y hy
    have hne : key x ≠ key y := fun heq => hx_notin (hinj x y heq ▸ hy)
    omega

theorem pairwise_strict_adjacent {α : Type} (key : α → Nat) (xs : List α)
    (hpw : List.Pairwise (fun a b => key a < key b) xs)
    {u v : α} (hu : u ∈ xs) (hv : v ∈ xs) (hconsec : key v = key u + 1) :
    ∃ pre suf : List α, xs = pre ++ [u, v] ++ suf := by
  induction xs with
  | nil => cases hu
  | cons x rest ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hx, hr⟩
    rcases List.mem_cons.mp hu with rfl | hu'
    · rcases List.mem_cons.mp hv with rfl | hv'
      · omega
      · cases rest with
        | nil => cases hv'
        | cons y rest2 =>
          rcases List.pairwise_cons.mp hr with ⟨hy, _⟩
          rcases List.mem_cons.mp hv' with rfl | hv2
          · exact ⟨[], rest2, rfl⟩
          · have h1 := hx y (List.mem_cons_self ..)
            have h2 := hy v hv2
            omega
    · rcases List.mem_cons.mp hv with rfl | hv'
      · have h1 := hx u hu'; omega
      · rcases ih hr hu' hv' with ⟨pre, suf, hEq⟩
        exact ⟨x :: pre, suf, by simp [hEq]⟩

def pop0Push1Ops : Nat → List (StackOp 3)
  | 0 => []
  | n + 1 => .pop ⟨0, by decide⟩ :: .push ⟨1, by decide⟩ :: pop0Push1Ops n

def pop1Push0Ops : Nat → List (StackOp 3)
  | 0 => []
  | n + 1 => .pop ⟨1, by decide⟩ :: .push ⟨0, by decide⟩ :: pop1Push0Ops n

theorem pop0Push1Ops_length (n : Nat) : (pop0Push1Ops n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pop0Push1Ops, ih]; omega

theorem pop0Push1Ops_add (a b : Nat) :
    pop0Push1Ops (a + b) = pop0Push1Ops a ++ pop0Push1Ops b := by
  induction a with
  | zero => simp [pop0Push1Ops]
  | succ a ih =>
    rw [Nat.succ_add]
    simp [pop0Push1Ops, ih]

theorem splitByBit_false_opsRev_reverse {α : Type} (L s1 s2 : List α) (ops : List (StackOp 3)) :
    (splitByBit (fun _ : α => false) L s1 s2 ops).opsRev.reverse =
      ops.reverse ++ pop0Push1Ops L.length := by
  induction L generalizing s1 s2 ops with
  | nil => simp [splitByBit, pop0Push1Ops]
  | cons x rest ih =>
    simp only [splitByBit, Bool.false_eq_true, ↓reduceIte, List.length_cons, pop0Push1Ops]
    rw [ih (x :: s1) s2 (.push ⟨1, by decide⟩ :: .pop ⟨0, by decide⟩ :: ops)]
    simp [List.reverse_cons, List.append_assoc]

theorem pour1to0_opsRev_reverse {α : Type} (s0 s1 s2 : List α) (ops : List (StackOp 3)) :
    (pour1to0 s0 s1 s2 ops).opsRev.reverse = ops.reverse ++ pop1Push0Ops s1.length := by
  induction s1 generalizing s0 ops with
  | nil => simp [pour1to0, pop1Push0Ops]
  | cons x rest ih =>
    simp only [pour1to0, List.length_cons, pop1Push0Ops]
    rw [ih (x :: s0) (.push ⟨0, by decide⟩ :: .pop ⟨1, by decide⟩ :: ops)]
    simp [List.reverse_cons, List.append_assoc]

theorem matchingSweep3_adjacent_spine_edge {α : Type} (st : ThreeStack α)
    (hs1 : st.s1 = []) (hs2 : st.s2 = [])
    (pre suf : List α) (u v : α) (hadj : st.s0 = pre ++ [u, v] ++ suf)
    (initOps afterOps : List (StackOp 3)) :
    let fullOps := initOps ++ (matchingSweep3 st).opsRev.reverse ++ afterOps
    let tu := initOps.length + st.opsRev.length + 2 * pre.length + 1
    let tv := tu + 1
    ∃ (hu : tu < fullOps.length) (hv : tv < fullOps.length),
      fullOps[tu]? = some (.push ⟨1, by decide⟩) ∧
      fullOps[tv]? = some (.pop ⟨0, by decide⟩) ∧
      schedAdj fullOps ⟨tu, hu⟩ ⟨tv, hv⟩ := by
  rcases st with ⟨s0, s1, s2, ops⟩
  simp only at hs1 hs2 hadj
  subst hs1; subst hs2
  have hrev : (matchingSweep3 ⟨s0, [], [], ops⟩).opsRev.reverse =
      ops.reverse ++ pop0Push1Ops pre.length ++
      [.pop ⟨0, by decide⟩, .push ⟨1, by decide⟩, .pop ⟨0, by decide⟩, .push ⟨1, by decide⟩] ++
      (pop0Push1Ops suf.length ++ pop1Push0Ops s0.length) := by
    simp only [matchingSweep3]
    rw [pour1to0_opsRev_reverse, splitByBit_false_opsRev_reverse]
    rcases splitByBit_spec (fun _ : α => false) s0 [] [] ops with ⟨_, h11, _, _⟩
    have hfilt : s0.filter (fun _ => !false) = s0 := by simp
    rw [hfilt, List.append_nil] at h11
    rw [h11, List.length_reverse]
    have hlen_s0 : s0.length = pre.length + (2 + suf.length) := by
      rw [hadj]; simp; omega
    rw [hlen_s0, pop0Push1Ops_add, pop0Push1Ops_add]
    simp [pop0Push1Ops, List.append_assoc]
  let mid := initOps ++ ops.reverse ++ pop0Push1Ops pre.length
  let tail := pop0Push1Ops suf.length ++ pop1Push0Ops s0.length ++ afterOps
  have hfull : initOps ++ (matchingSweep3 ⟨s0, [], [], ops⟩).opsRev.reverse ++ afterOps =
      mid ++ ([.pop ⟨0, by decide⟩, .push ⟨1, by decide⟩,
               .pop ⟨0, by decide⟩, .push ⟨1, by decide⟩] ++ tail) := by
    rw [hrev]
    simp [mid, tail, List.append_assoc]
  have hmid_len : mid.length = initOps.length + ops.length + 2 * pre.length := by
    simp [mid, pop0Push1Ops_length, Nat.add_assoc]
  have htu_lt : initOps.length + ops.length + 2 * pre.length + 1 <
      (initOps ++ (matchingSweep3 ⟨s0, [], [], ops⟩).opsRev.reverse ++ afterOps).length := by
    rw [hfull, List.length_append, hmid_len]; simp
  have htv_lt : initOps.length + ops.length + 2 * pre.length + 1 + 1 <
      (initOps ++ (matchingSweep3 ⟨s0, [], [], ops⟩).opsRev.reverse ++ afterOps).length := by
    rw [hfull, List.length_append, hmid_len]; simp; omega
  refine ⟨htu_lt, htv_lt, ?_, ?_, Or.inl (Or.inl rfl)⟩
  · rw [hfull, ← hmid_len, List.getElem?_append_right (by omega)]
    have : mid.length + 1 - mid.length = 1 := by omega
    rw [this]; rfl
  · rw [hfull, ← hmid_len, List.getElem?_append_right (by omega)]
    have : mid.length + 1 + 1 - mid.length = 2 := by omega
    rw [this]; rfl

def ggStage {α : Type} (key : α → Nat) (k : Nat) (st : ThreeStack α) : ThreeStack α :=
  matchingSweep3 (radixSort3From key k st)

def ggKeys (r : Nat) : Fin 8 → (Fin (2 ^ r) × Fin (2 ^ r)) → Nat
  | ⟨0, _⟩ => rowMatchKey r (fun y => 2 * y) 0
  | ⟨1, _⟩ => rowMatchKey r (fun y => 2 * y) 1
  | ⟨2, _⟩ => rowMatchKey r (fun y => 2 * y + 1) 0
  | ⟨3, _⟩ => rowMatchKey r (fun y => 2 * y + 1) 1
  | ⟨4, _⟩ => colMatchKey r (fun x => 2 * x) 0
  | ⟨5, _⟩ => colMatchKey r (fun x => 2 * x) 1
  | ⟨6, _⟩ => colMatchKey r (fun x => 2 * x + 1) 0
  | ⟨7, _⟩ => colMatchKey r (fun x => 2 * x + 1) 1

def ggMatchingRel (r : Nat) : Fin 8 →
    (Fin (2 ^ r) × Fin (2 ^ r)) → (Fin (2 ^ r) × Fin (2 ^ r)) → Prop
  | ⟨0, _⟩, u, v => gg1 r u = v ∧ gg1 r u ≠ u ∧ (u.1.val / 2 ^ firstOddBit r (2 * u.2.val)) % 2 = 0
  | ⟨1, _⟩, u, v => gg1 r u = v ∧ gg1 r u ≠ u ∧ (u.1.val / 2 ^ firstOddBit r (2 * u.2.val)) % 2 = 1
  | ⟨2, _⟩, u, v => gg2 r u = v ∧ gg2 r u ≠ u ∧ (u.1.val / 2 ^ firstOddBit r (2 * u.2.val + 1)) % 2 = 0
  | ⟨3, _⟩, u, v => gg2 r u = v ∧ gg2 r u ≠ u ∧ (u.1.val / 2 ^ firstOddBit r (2 * u.2.val + 1)) % 2 = 1
  | ⟨4, _⟩, u, v => gg3 r u = v ∧ gg3 r u ≠ u ∧ (u.2.val / 2 ^ firstOddBit r (2 * u.1.val)) % 2 = 0
  | ⟨5, _⟩, u, v => gg3 r u = v ∧ gg3 r u ≠ u ∧ (u.2.val / 2 ^ firstOddBit r (2 * u.1.val)) % 2 = 1
  | ⟨6, _⟩, u, v => gg4 r u = v ∧ gg4 r u ≠ u ∧ (u.2.val / 2 ^ firstOddBit r (2 * u.1.val + 1)) % 2 = 0
  | ⟨7, _⟩, u, v => gg4 r u = v ∧ gg4 r u ≠ u ∧ (u.2.val / 2 ^ firstOddBit r (2 * u.1.val + 1)) % 2 = 1

theorem ggKeys_spec (r : Nat) (idx : Fin 8) :
    (∀ p, ggKeys r idx p < 2 ^ (2 * r)) ∧
    (∀ p1 p2, ggKeys r idx p1 = ggKeys r idx p2 → p1 = p2) ∧
    (∀ u v, ggMatchingRel r idx u v →
      ggKeys r idx u % 2 = 0 ∧ ggKeys r idx v = ggKeys r idx u + 1) := by
  rcases idx with ⟨i, hi⟩
  match i with
  | 0 =>
    rcases rowMatchKey_props r (fun y => 2 * y) 0 (by omega) with ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun u v ⟨hev, hne, hb⟩ => hev ▸ h3 u hne hb⟩
  | 1 =>
    rcases rowMatchKey_props r (fun y => 2 * y) 1 (by omega) with ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun u v ⟨hev, hne, hb⟩ => hev ▸ h3 u hne hb⟩
  | 2 =>
    rcases rowMatchKey_props r (fun y => 2 * y + 1) 0 (by omega) with ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun u v ⟨hev, hne, hb⟩ => hev ▸ h3 u hne hb⟩
  | 3 =>
    rcases rowMatchKey_props r (fun y => 2 * y + 1) 1 (by omega) with ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun u v ⟨hev, hne, hb⟩ => hev ▸ h3 u hne hb⟩
  | 4 =>
    rcases colMatchKey_props r (fun x => 2 * x) 0 (by omega) with ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun u v ⟨hev, hne, hb⟩ => hev ▸ h3 u hne hb⟩
  | 5 =>
    rcases colMatchKey_props r (fun x => 2 * x) 1 (by omega) with ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun u v ⟨hev, hne, hb⟩ => hev ▸ h3 u hne hb⟩
  | 6 =>
    rcases colMatchKey_props r (fun x => 2 * x + 1) 0 (by omega) with ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun u v ⟨hev, hne, hb⟩ => hev ▸ h3 u hne hb⟩
  | 7 =>
    rcases colMatchKey_props r (fun x => 2 * x + 1) 1 (by omega) with ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun u v ⟨hev, hne, hb⟩ => hev ▸ h3 u hne hb⟩

theorem ggStage_props (r : Nat) (idx : Fin 8)
    (st0 : ThreeStack (Fin (2 ^ r) × Fin (2 ^ r)))
    (h10 : st0.s1 = []) (h20 : st0.s2 = [])
    (hlen0 : st0.s0.length = 2 ^ (2 * r))
    (hcnt0 : ∀ p, st0.s0.count p = 1)
    (pre : List (StackOp 3))
    (hsync0 : SyncLIFO st0 (execLIFO (pre ++ st0.opsRev.reverse))) :
    let st := ggStage (ggKeys r idx) (2 * r) st0
    st.s1 = [] ∧
    st.s2 = [] ∧
    st.s0.length = 2 ^ (2 * r) ∧
    (∀ p, st.s0.count p = 1) ∧
    st.opsRev.length = st0.opsRev.length + (4 * 2 ^ (2 * r) * (2 * r) + 4 * 2 ^ (2 * r)) ∧
    SyncLIFO st (execLIFO (pre ++ st.opsRev.reverse)) ∧
    (∀ u v, ggMatchingRel r idx u v →
      ∃ preV sufV, st.s0 = preV ++ [u, v] ++ sufV ∧
        ∀ afterOps,
          let fullOps := pre ++ st.opsRev.reverse ++ afterOps
          let tu := pre.length + (radixSort3From (ggKeys r idx) (2 * r) st0).opsRev.length + 2 * preV.length + 1
          ∃ (hu : tu < fullOps.length) (hv : tu + 1 < fullOps.length),
            fullOps[tu]? = some (.push ⟨1, by decide⟩) ∧
            fullOps[tu + 1]? = some (.pop ⟨0, by decide⟩) ∧
            schedAdj fullOps ⟨tu, hu⟩ ⟨tu + 1, hv⟩) := by
  rcases ggKeys_spec r idx with ⟨hkey_lt, hkey_inj, hkey_pair⟩
  let sorted := radixSort3From (ggKeys r idx) (2 * r) st0
  rcases radixSort3From_inv (ggKeys r idx) (2 * r) st0 h10 h20 with
    ⟨hs1, hs2, hslen, hsops, hscnt, hspw, _⟩
  rcases matchingSweep3_spec sorted hs1 hs2 with ⟨hm0, hm1, hm2, hmops⟩
  have hsync_sorted := radixSort3From_sync (ggKeys r idx) (2 * r) pre st0 hsync0
  have hsync_done := matchingSweep3_sync pre sorted hsync_sorted
  have hpw_le : List.Pairwise (fun a b => ggKeys r idx a ≤ ggKeys r idx b) sorted.s0 := by
    apply List.Pairwise.imp_of_mem _ hspw
    intro a b _ _ hle
    rw [Nat.mod_eq_of_lt (hkey_lt a), Nat.mod_eq_of_lt (hkey_lt b)] at hle
    exact hle
  have hpw_lt : List.Pairwise (fun a b => ggKeys r idx a < ggKeys r idx b) sorted.s0 :=
    pairwise_le_to_lt_of_count_one (ggKeys r idx) hkey_inj sorted.s0
      (fun a _ => (hscnt a).trans (hcnt0 a)) hpw_le
  simp only [ggStage]
  refine ⟨hm1, hm2, by rw [hm0, hslen, hlen0], fun p => by rw [hm0, hscnt p, hcnt0 p],
          ?_, hsync_done, ?_⟩
  · rw [hmops, hsops, hslen, hlen0]; omega
  · intro u v hrel
    have hu_mem : u ∈ sorted.s0 := List.count_pos_iff.mp (by rw [hscnt u, hcnt0 u]; omega)
    have hv_mem : v ∈ sorted.s0 := List.count_pos_iff.mp (by rw [hscnt v, hcnt0 v]; omega)
    rcases pairwise_strict_adjacent (ggKeys r idx) sorted.s0 hpw_lt hu_mem hv_mem
      (hkey_pair u v hrel).2 with ⟨preV, sufV, hadj⟩
    refine ⟨preV, sufV, by rw [hm0]; exact hadj, ?_⟩
    intro afterOps
    exact matchingSweep3_adjacent_spine_edge sorted hs1 hs2 preV sufV u v hadj pre afterOps

def ggSchedule3 (r : Nat) : ThreeStack (Fin (2 ^ r) × Fin (2 ^ r)) :=
  let st0 : ThreeStack (Fin (2 ^ r) × Fin (2 ^ r)) := ⟨allGridVerts r, [], [], []⟩
  let st1 := ggStage (ggKeys r ⟨0, by decide⟩) (2 * r) st0
  let st2 := ggStage (ggKeys r ⟨1, by decide⟩) (2 * r) st1
  let st3 := ggStage (ggKeys r ⟨2, by decide⟩) (2 * r) st2
  let st4 := ggStage (ggKeys r ⟨3, by decide⟩) (2 * r) st3
  let st5 := ggStage (ggKeys r ⟨4, by decide⟩) (2 * r) st4
  let st6 := ggStage (ggKeys r ⟨5, by decide⟩) (2 * r) st5
  let st7 := ggStage (ggKeys r ⟨6, by decide⟩) (2 * r) st6
  ggStage (ggKeys r ⟨7, by decide⟩) (2 * r) st7

def ggFullOps (r : Nat) : List (StackOp 3) :=
  initPushes (2 ^ (2 * r)) ++ (ggSchedule3 r).opsRev.reverse

/-- Flagship Theorem 5 (Paper 11 Section 5 -- Gabber-Galil Even-Cycle 8-Matching
    Decomposition, Explicit Bijective Pairing Key, Literal Spine Edges & `ValidLIFO`):
    For EVERY `r : Nat` (`q = 2^r`, `n = q^2 = 2^(2*r)`):
    1. All 4 Gabber-Galil bijections `gg1..gg4` on `Z_{2^r} × Z_{2^r}` decompose into
       2 disjoint matchings each (with bundled `UndirDegLeOne`, `<= 8` matchings total).
    2. For EVERY one of the 8 matchings `idx : Fin 8`, executing `ggStage (ggKeys r idx)`
       from `allGridVerts r` satisfies operational `ValidLIFO`, uses exact
       `4 * n * (2*r) + 4 * n` contacts, places EVERY matched pair `(u, v)` at consecutive
       positions `preV ++ [u, v] ++ sufV` on `S0`, and creates a literal `schedAdj` spine
       edge between item `u`'s `.push 1` and item `v`'s `.pop 0`! -/
theorem thm_gg_matching_contact_bound (r : Nat) :
    TwoMatchingDecomp (gg1 r) ∧
    TwoMatchingDecomp (gg2 r) ∧
    TwoMatchingDecomp (gg3 r) ∧
    TwoMatchingDecomp (gg4 r) ∧
    (∀ idx : Fin 8,
      let st := ggStage (ggKeys r idx) (2 * r) ⟨allGridVerts r, [], [], []⟩
      let ops := initPushes (2 ^ (2 * r)) ++ st.opsRev.reverse
      st.s1 = [] ∧ st.s2 = [] ∧
      ValidLIFO ops ∧
      st.opsRev.length = 4 * 2 ^ (2 * r) * (2 * r) + 4 * 2 ^ (2 * r) ∧
      (∀ u v, ggMatchingRel r idx u v →
        ∃ preV sufV, st.s0 = preV ++ [u, v] ++ sufV ∧
          let tu := 2 ^ (2 * r) + (radixSort3 (ggKeys r idx) (2 * r) (allGridVerts r)).opsRev.length + 2 * preV.length + 1
          ∃ (hu : tu < ops.length) (hv : tu + 1 < ops.length),
            ops[tu]? = some (.push ⟨1, by decide⟩) ∧
            ops[tu + 1]? = some (.pop ⟨0, by decide⟩) ∧
            schedAdj ops ⟨tu, hu⟩ ⟨tu + 1, hv⟩)) := by
  refine ⟨rowShift_two_matching_decomp r _, rowShift_two_matching_decomp r _,
          colShift_two_matching_decomp r _, colShift_two_matching_decomp r _, ?_⟩
  intro idx
  rcases allGridVerts_props r with ⟨hlen, hcnt⟩
  have hsync0 : SyncLIFO ⟨allGridVerts r, [], [], []⟩
      (execLIFO (initPushes (2 ^ (2 * r)) ++ ([] : List (StackOp 3)).reverse)) := by
    rw [← hlen]; simpa using initPushes_sync (allGridVerts r)
  rcases ggStage_props r idx ⟨allGridVerts r, [], [], []⟩ rfl rfl hlen hcnt
    (initPushes (2 ^ (2 * r))) hsync0 with ⟨h1, h2, _, _, hops, hsync, hspine⟩
  refine ⟨h1, h2, hsync.1, by simpa using hops, ?_⟩
  intro u v hrel
  rcases hspine u v hrel with ⟨preV, sufV, hadj, hedge⟩
  refine ⟨preV, sufV, hadj, ?_⟩
  rcases hedge [] with ⟨hu, hv, hp1, hp2, _⟩
  simp only [List.append_nil, initPushes_length] at hu hv hp1 hp2
  exact ⟨hu, hv, hp1, hp2, Or.inl (Or.inl rfl)⟩

/-- Flagship Theorem 6 (Paper 11 Section 5 -- Composed 8-Matching 3-Stack
    Gabber-Galil Schedule & Exact `32 * n * log2n + 33 * n` Contact Ceiling):
    1. For EVERY `r : Nat` (`n = 2^(2*r)`, `log2n = 2*r`), the actual composed 8-matching
       3-stack schedule `ggFullOps r` on `allGridVerts r` satisfies operational `ValidLIFO`,
       ends with `(S0.length = n, S1 = [], S2 = [])`, and has EXACT contact count
       `8 * (4 * n * log2n + 4 * n) + n = 32 * n * log2n + 33 * n`.
    2. General ceiling identity: `∀ n log2n, 8 * (4 * n * log2n + 4 * n) + n = 32 * n * log2n + 33 * n`. -/
theorem thm_gg_contact_ceiling :
    (∀ r : Nat,
      let n := 2 ^ (2 * r)
      let log2n := 2 * r
      ValidLIFO (ggFullOps r) ∧
      (ggSchedule3 r).s1 = [] ∧
      (ggSchedule3 r).s2 = [] ∧
      (ggSchedule3 r).s0.length = n ∧
      (ggFullOps r).length = 8 * (4 * n * log2n + 4 * n) + n ∧
      (ggFullOps r).length = 32 * n * log2n + 33 * n) ∧
    (∀ n log2n : Nat, 8 * (4 * n * log2n + 4 * n) + n = 32 * n * log2n + 33 * n) := by
  have harith : ∀ n log2n : Nat, 8 * (4 * n * log2n + 4 * n) + n = 32 * n * log2n + 33 * n := by
    intro n log2n
    rw [Nat.mul_add]
    have h1 : 8 * (4 * n * log2n) = 32 * n * log2n := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have h2 : 8 * (4 * n) = 32 * n := by rw [← Nat.mul_assoc]
    rw [h1, h2, Nat.add_assoc]
    have h3 : 32 * n + n = 33 * n := by omega
    rw [h3]
  refine ⟨?_, harith⟩
  intro r
  rcases allGridVerts_props r with ⟨hlen, hcnt⟩
  let pre := initPushes (2 ^ (2 * r))
  let st0 : ThreeStack (Fin (2 ^ r) × Fin (2 ^ r)) := ⟨allGridVerts r, [], [], []⟩
  have hsync0 : SyncLIFO st0 (execLIFO (pre ++ st0.opsRev.reverse)) := by
    dsimp only [pre, st0]; rw [← hlen]; simpa using initPushes_sync (allGridVerts r)
  rcases ggStage_props r ⟨0, by decide⟩ st0 rfl rfl hlen hcnt pre hsync0
    with ⟨h11, h12, h1l, h1c, h1o, h1s, _⟩
  rcases ggStage_props r ⟨1, by decide⟩ _ h11 h12 h1l h1c pre h1s
    with ⟨h21, h22, h2l, h2c, h2o, h2s, _⟩
  rcases ggStage_props r ⟨2, by decide⟩ _ h21 h22 h2l h2c pre h2s
    with ⟨h31, h32, h3l, h3c, h3o, h3s, _⟩
  rcases ggStage_props r ⟨3, by decide⟩ _ h31 h32 h3l h3c pre h3s
    with ⟨h41, h42, h4l, h4c, h4o, h4s, _⟩
  rcases ggStage_props r ⟨4, by decide⟩ _ h41 h42 h4l h4c pre h4s
    with ⟨h51, h52, h5l, h5c, h5o, h5s, _⟩
  rcases ggStage_props r ⟨5, by decide⟩ _ h51 h52 h5l h5c pre h5s
    with ⟨h61, h62, h6l, h6c, h6o, h6s, _⟩
  rcases ggStage_props r ⟨6, by decide⟩ _ h61 h62 h6l h6c pre h6s
    with ⟨h71, h72, h7l, h7c, h7o, h7s, _⟩
  rcases ggStage_props r ⟨7, by decide⟩ _ h71 h72 h7l h7c pre h7s
    with ⟨h81, h82, h8l, _, h8o, h8s, _⟩
  have hlen_full : (ggFullOps r).length =
      8 * (4 * 2 ^ (2 * r) * (2 * r) + 4 * 2 ^ (2 * r)) + 2 ^ (2 * r) := by
    simp only [ggFullOps, List.length_append, initPushes_length, List.length_reverse]
    change 2 ^ (2 * r) + (ggStage (ggKeys r ⟨7, by decide⟩) (2 * r) _).opsRev.length = _
    rw [h8o, h7o, h6o, h5o, h4o, h3o, h2o, h1o]
    simp only [st0, List.length_nil]
    omega
  refine ⟨h8s.1, h81, h82, h8l, hlen_full, hlen_full.trans (harith (2 ^ (2 * r)) (2 * r))⟩

-- ============================================================================
-- Section 6: Depth-D Exact 2^D Materialized Replay & SAT/PH / 2-Stack Bounds
-- ============================================================================

def sumFin {n : Nat} (f : Fin n → Nat) : Nat :=
  match n with
  | 0 => 0
  | n' + 1 => sumFin (fun i : Fin n' => f i.castSucc) + f ⟨n', Nat.lt_succ_self n'⟩

theorem sumFin_le {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => simp [sumFin]
  | succ n' ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨n', Nat.lt_succ_self n'⟩
    omega

theorem sumFin_congr {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc),
        h ⟨n', Nat.lt_succ_self n'⟩]

theorem sumFin_two_pow (n : Nat) :
    1 + sumFin (fun i : Fin n => 2 ^ i.val) = 2 ^ n := by
  induction n with
  | zero => simp [sumFin]
  | succ n' ih =>
    simp only [sumFin, Fin.val_castSucc]
    rw [Nat.pow_succ]
    omega

/-- Timestamp-only directed crossing relation across ALL `p` stacks (Paper 11 Section 4):
    `(a.pushTime, a.popTime) -> (b.pushTime, b.popTime)` iff
    `a.pushTime < b.pushTime < a.popTime < b.popTime`, independent of `a.stack, b.stack`. -/
def DirCross {p : Nat} (a b : MatchedArc p) : Prop :=
  Crosses a b

/-- Valid crossing-chain rank assignment of depth `D` on a list `G` of good matched arcs
    from a `p`-stack trace: every directed crossing strictly increases rank. -/
structure ValidRankAssignment {p : Nat} (G : List (MatchedArc p))
    (rank : MatchedArc p → Nat) (D : Nat) : Prop where
  rank_lt : ∀ a ∈ G, rank a < D
  arc_ordered : ∀ a ∈ G, a.pushTime < a.popTime
  cross_increases_rank : ∀ a ∈ G, ∀ b ∈ G, DirCross a b → rank a < rank b

theorem same_rank_noncrossing {p : Nat} {G : List (MatchedArc p)}
    {rank : MatchedArc p → Nat} {D : Nat} (hR : ValidRankAssignment G rank D)
    {a b : MatchedArc p} (ha : a ∈ G) (hb : b ∈ G) (heq : rank a = rank b) :
    ¬ DirCross a b := by
  intro hc
  have hlt := hR.cross_increases_rank a ha b hb hc
  omega

/-- Monotone contiguous partition of timestamps into `k` blocks `0, ..., k - 1`. -/
def MonotoneBlocks (k : Nat) (blockOf : Nat → Nat) : Prop :=
  (∀ t, blockOf t < k) ∧ (∀ t1 t2, t1 ≤ t2 → blockOf t1 ≤ blockOf t2)

theorem monotoneBlocks_lt {k : Nat} {blockOf : Nat → Nat}
    (hm : MonotoneBlocks k blockOf) {t1 t2 : Nat} (h : blockOf t1 < blockOf t2) :
    t1 < t2 := by
  by_cases hlt : t1 < t2
  · exact hlt
  · exfalso
    have hle : t2 ≤ t1 := by omega
    have := hm.2 t2 t1 hle
    omega

/-- Block-level rank-`r` external source graph across ALL `p` stacks combined. -/
def blockRelB {p : Nat} (G : List (MatchedArc p)) (rank : MatchedArc p → Nat)
    (r : Nat) (blockOf : Nat → Nat) (s t : Nat) : Bool :=
  G.any (fun a => decide (rank a = r ∧ blockOf a.pushTime = s ∧ blockOf a.popTime = t ∧ s < t))

def NonCrossingOn (H : Nat → Nat → Bool) (lo len : Nat) : Prop :=
  ∀ s1 t1 s2 t2,
    lo ≤ s1 → s1 < s2 → s2 < t1 → t1 < t2 → t2 < lo + len →
    ¬ (H s1 t1 = true ∧ H s2 t2 = true)

theorem blockRelB_noncrossing {p : Nat} {G : List (MatchedArc p)}
    {rank : MatchedArc p → Nat} {D k : Nat} {blockOf : Nat → Nat}
    (hR : ValidRankAssignment G rank D) (hM : MonotoneBlocks k blockOf) (r : Nat) :
    NonCrossingOn (blockRelB G rank r blockOf) 0 k := by
  intro s1 t1 s2 t2 _ hs12 hs2t1 ht12 _ ⟨h1, h2⟩
  rcases List.any_eq_true.mp h1 with ⟨a1, ha1, hdec1⟩
  rcases List.any_eq_true.mp h2 with ⟨a2, ha2, hdec2⟩
  simp only [decide_eq_true_eq] at hdec1 hdec2
  rcases hdec1 with ⟨hr1, hp1, hq1, _⟩
  rcases hdec2 with ⟨hr2, hp2, hq2, _⟩
  have hlt1 : a1.pushTime < a2.pushTime := monotoneBlocks_lt hM (by omega)
  have hlt2 : a2.pushTime < a1.popTime := monotoneBlocks_lt hM (by omega)
  have hlt3 : a1.popTime < a2.popTime := monotoneBlocks_lt hM (by omega)
  exact same_rank_noncrossing hR ha1 ha2 (hr1.trans hr2.symm) ⟨hlt1, hlt2, hlt3⟩

def countIn (P : Nat → Bool) (lo : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countIn P lo n + if P (lo + n) then 1 else 0

def cutsIn (H : Nat → Nat → Bool) (lo : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => cutsIn H lo len + (countIn (fun s => H s (lo + len)) lo len - 1)

def totalCuts (H : Nat → Nat → Bool) (k : Nat) : Nat :=
  cutsIn H 0 k

theorem countIn_add (P : Nat → Bool) (lo a b : Nat) :
    countIn P lo (a + b) = countIn P lo a + countIn P (lo + a) b := by
  induction b with
  | zero => simp [countIn]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [countIn, ih]
    have heq : lo + (a + b) = lo + a + b := by omega
    rw [heq]; omega

theorem countIn_eq_zero_of_false (P : Nat → Bool) (lo n : Nat)
    (h : ∀ j, j < n → P (lo + j) = false) : countIn P lo n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countIn, h n (Nat.lt_succ_self n), Bool.false_eq_true, ↓reduceIte,
      ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n)))]

theorem countIn_pos_of_mem (P : Nat → Bool) (lo n j : Nat) (hj : j < n)
    (hp : P (lo + j) = true) : 0 < countIn P lo n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [countIn]
    by_cases hjeq : j = n
    · subst hjeq; simp [hp]
    · have := ih (by omega); omega

theorem countIn_exists_least (P : Nat → Bool) (lo n : Nat) (hpos : 0 < countIn P lo n) :
    ∃ j, j < n ∧ P (lo + j) = true ∧ ∀ i, i < j → P (lo + i) = false := by
  induction n with
  | zero => simp [countIn] at hpos
  | succ n ih =>
    by_cases hprev : 0 < countIn P lo n
    · rcases ih hprev with ⟨j, hj, hp, hmin⟩
      exact ⟨j, Nat.lt_trans hj (Nat.lt_succ_self n), hp, hmin⟩
    · have h0 : countIn P lo n = 0 := by omega
      simp only [countIn, h0, Nat.zero_add] at hpos
      have hpn : P (lo + n) = true := by
        cases h : P (lo + n)
        · simp [h] at hpos
        · rfl
      refine ⟨n, Nat.lt_succ_self n, hpn, ?_⟩
      intro i hi
      cases h : P (lo + i)
      · rfl
      · exfalso
        have := countIn_pos_of_mem P lo n i hi h
        omega

theorem countIn_eq_zero_iff (P : Nat → Bool) (lo n : Nat) :
    countIn P lo n = 0 ↔ ∀ j, j < n → P (lo + j) = false := by
  constructor
  · intro h0 j hj
    cases hp : P (lo + j)
    · rfl
    · exfalso; have := countIn_pos_of_mem P lo n j hj hp; omega
  · exact countIn_eq_zero_of_false P lo n

theorem countIn_le_one_unique (P : Nat → Bool) (lo n : Nat) (hle : countIn P lo n ≤ 1)
    {j1 j2 : Nat} (h1 : j1 < n) (h2 : j2 < n)
    (hp1 : P (lo + j1) = true) (hp2 : P (lo + j2) = true) : j1 = j2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [countIn] at hle
    by_cases hj1 : j1 = n <;> by_cases hj2 : j2 = n
    · omega
    · rw [hj1] at hp1
      simp only [hp1, ↓reduceIte] at hle
      have := countIn_pos_of_mem P lo n j2 (by omega) hp2
      omega
    · rw [hj2] at hp2
      simp only [hp2, ↓reduceIte] at hle
      have := countIn_pos_of_mem P lo n j1 (by omega) hp1
      omega
    · have hle' : countIn P lo n ≤ 1 := by
        cases hpn : P (lo + n) <;> simp [hpn] at hle <;> omega
      exact ih hle' (by omega) (by omega)

theorem cutsIn_split_at (H : Nat → Nat → Bool) (lo s2 m : Nat)
    (hlo : lo < s2) (hs2 : s2 < lo + m)
    (hnc : NonCrossingOn H lo (m + 1))
    (hs2_edge : H s2 (lo + m) = true)
    (hmin : ∀ s, lo < s → s < s2 → H s (lo + m) = false) :
    cutsIn H lo (m + 1) ≤
      cutsIn H lo (s2 - lo + 1) + cutsIn H s2 (lo + m + 1 - s2) + 1 := by
  have hmid_eq : ∀ d : Nat, d ≤ lo + m - s2 - 1 →
      cutsIn H lo (s2 - lo + 1 + d) = cutsIn H lo (s2 - lo + 1) + cutsIn H s2 (1 + d) := by
    intro d hd
    induction d with
    | zero => simp [cutsIn, countIn]
    | succ d ih =>
      have hrec := ih (by omega)
      have h1 : s2 - lo + 1 + (d + 1) = (s2 - lo + 1 + d) + 1 := by omega
      have h2 : 1 + (d + 1) = (1 + d) + 1 := by omega
      rw [h1, h2]
      have hs1 : cutsIn H lo ((s2 - lo + 1 + d) + 1) =
          cutsIn H lo (s2 - lo + 1 + d) +
          (countIn (fun s => H s (lo + (s2 - lo + 1 + d))) lo (s2 - lo + 1 + d) - 1) := rfl
      have hs2' : cutsIn H s2 ((1 + d) + 1) =
          cutsIn H s2 (1 + d) +
          (countIn (fun s => H s (s2 + (1 + d))) s2 (1 + d) - 1) := rfl
      rw [hs1, hs2', hrec]
      have ht_eq : lo + (s2 - lo + 1 + d) = s2 + (1 + d) := by omega
      rw [ht_eq]
      have hsplit_len : s2 - lo + 1 + d = (s2 - lo) + (1 + d) := by omega
      rw [hsplit_len, countIn_add]
      have hlo_eq : lo + (s2 - lo) = s2 := by omega
      rw [hlo_eq]
      have ht_lt : s2 + (1 + d) < lo + m := by omega
      have hzero : countIn (fun s => H s (s2 + (1 + d))) lo (s2 - lo) = 0 := by
        apply countIn_eq_zero_of_false
        intro j hj
        cases hH : H (lo + j) (s2 + (1 + d))
        · rfl
        · exfalso
          exact hnc (lo + j) (s2 + (1 + d)) s2 (lo + m)
            (by omega) (by omega) (by omega) ht_lt (by omega) ⟨hH, hs2_edge⟩
      rw [hzero, Nat.zero_add]; omega
  have hprev_eq := hmid_eq (lo + m - s2 - 1) (Nat.le_refl _)
  have hm_eq : s2 - lo + 1 + (lo + m - s2 - 1) = m := by omega
  have hr_eq : 1 + (lo + m - s2 - 1) = lo + m - s2 := by omega
  rw [hm_eq, hr_eq] at hprev_eq
  have hlen2 : lo + m + 1 - s2 = (lo + m - s2) + 1 := by omega
  rw [hlen2]
  have hstep1 : cutsIn H lo (m + 1) =
      cutsIn H lo m + (countIn (fun s => H s (lo + m)) lo m - 1) := rfl
  have hstep2 : cutsIn H s2 ((lo + m - s2) + 1) =
      cutsIn H s2 (lo + m - s2) +
      (countIn (fun s => H s (s2 + (lo + m - s2))) s2 (lo + m - s2) - 1) := rfl
  rw [hstep1, hstep2, hprev_eq]
  have ht_eq2 : s2 + (lo + m - s2) = lo + m := by omega
  rw [ht_eq2]
  have hm_split : m = 1 + (s2 - lo - 1) + (lo + m - s2) := by omega
  have hd2_pos : 0 < countIn (fun s => H s (lo + m)) s2 (lo + m - s2) := by
    exact countIn_pos_of_mem (fun s => H s (lo + m)) s2 (lo + m - s2) 0 (by omega)
      (by simpa using hs2_edge)
  have hcnt_split : countIn (fun s => H s (lo + m)) lo m =
      (if H lo (lo + m) then 1 else 0) + countIn (fun s => H s (lo + m)) s2 (lo + m - s2) := by
    have hgap : countIn (fun s => H s (lo + m)) (lo + 1) (s2 - lo - 1) = 0 := by
      apply countIn_eq_zero_of_false
      intro j hj
      exact hmin (lo + 1 + j) (by omega) (by omega)
    have hs2_eq : lo + (1 + (s2 - lo - 1)) = s2 := by omega
    have h1 : countIn (fun s => H s (lo + m)) lo 1 = if H lo (lo + m) then 1 else 0 := by
      simp [countIn]
    calc countIn (fun s => H s (lo + m)) lo m
        = countIn (fun s => H s (lo + m)) lo (1 + (s2 - lo - 1) + (lo + m - s2)) := by
            rw [← hm_split]
      _ = countIn (fun s => H s (lo + m)) lo 1 +
          countIn (fun s => H s (lo + m)) (lo + 1) (s2 - lo - 1) +
          countIn (fun s => H s (lo + m)) (lo + (1 + (s2 - lo - 1))) (lo + m - s2) := by
            rw [countIn_add, countIn_add]
      _ = (if H lo (lo + m) then 1 else 0) + countIn (fun s => H s (lo + m)) s2 (lo + m - s2) := by
            rw [h1, hgap, hs2_eq, Nat.add_zero]
  rw [hcnt_split]
  cases H lo (lo + m) <;> simp <;> omega

/-- Genuine Non-Crossing Graph Run-Cut Theorem (Paper 11 Section 4):
    For EVERY `len : Nat`, `lo : Nat`, and ANY pairwise non-crossing relation `H` on
    `[lo, lo + len)`, total rank-`r` run cuts satisfy `cutsIn H lo len ≤ len - 2`
    (hence `totalCuts H k ≤ k - 2 ≤ k`, so one refinement round at most DOUBLES blocks!). -/
theorem noncrossing_cutsIn_le (H : Nat → Nat → Bool) :
    ∀ bound len lo, len ≤ bound → NonCrossingOn H lo len → cutsIn H lo len ≤ len - 2 := by
  intro bound
  induction bound with
  | zero =>
    intro len lo hle _
    have h0 : len = 0 := Nat.le_zero.mp hle
    subst h0; simp [cutsIn]
  | succ bound ih =>
    intro len lo hle hnc
    cases len with
    | zero => simp [cutsIn]
    | succ m =>
      cases m with
      | zero => simp [cutsIn, countIn]
      | succ m' =>
        by_cases hdeg : countIn (fun s => H s (lo + (m' + 1))) lo (m' + 1) ≤ 1
        · have hstep : cutsIn H lo (m' + 2) =
              cutsIn H lo (m' + 1) + (countIn (fun s => H s (lo + (m' + 1))) lo (m' + 1) - 1) := rfl
          rw [hstep]
          have hsub : NonCrossingOn H lo (m' + 1) := by
            intro s1 t1 s2 t2 a b c d e
            exact hnc s1 t1 s2 t2 a b c d (by omega)
          have hprev := ih (m' + 1) lo (by omega) hsub
          omega
        · have hsplit1 : m' + 1 = 1 + m' := by omega
          have hpos_right : 0 < countIn (fun s => H s (lo + (m' + 1))) (lo + 1) m' := by
            have hcnt := countIn_add (fun s => H s (lo + (m' + 1))) lo 1 m'
            rw [← hsplit1] at hcnt
            have h1 : countIn (fun s => H s (lo + (m' + 1))) lo 1 =
                if H lo (lo + (m' + 1)) then 1 else 0 := by simp [countIn]
            rw [h1] at hcnt
            cases hH0 : H lo (lo + (m' + 1)) <;> simp [hH0] at hcnt <;> omega
          rcases countIn_exists_least (fun s => H s (lo + (m' + 1))) (lo + 1) m' hpos_right
            with ⟨j, hj, hj_edge, hj_min⟩
          let s2 := lo + 1 + j
          have hcut := cutsIn_split_at H lo s2 (m' + 1) (by omega) (by omega) hnc hj_edge
            (fun s hs1 hs2 => by
              have hidx : s = lo + 1 + (s - (lo + 1)) := by omega
              rw [hidx]; exact hj_min (s - (lo + 1)) (by omega))
          have hnc1 : NonCrossingOn H lo (s2 - lo + 1) := by
            intro s1 t1 s2' t2 a b c d e
            exact hnc s1 t1 s2' t2 a b c d (by omega)
          have hnc2 : NonCrossingOn H s2 (lo + (m' + 1) + 1 - s2) := by
            intro s1 t1 s2' t2 a b c d e
            exact hnc s1 t1 s2' t2 (by omega) b c d (by omega)
          have h1 := ih (s2 - lo + 1) lo (by omega) hnc1
          have h2 := ih (lo + (m' + 1) + 1 - s2) s2 (by omega) hnc2
          omega

theorem noncrossing_totalCuts_le (H : Nat → Nat → Bool) (k : Nat)
    (hnc : NonCrossingOn H 0 k) :
    totalCuts H k ≤ k - 2 ∧ k + totalCuts H k ≤ 2 * k := by
  unfold totalCuts
  have h := noncrossing_cutsIn_le H k k 0 (Nat.le_refl k) hnc
  exact ⟨h, by omega⟩

/-- Exact run-cut-free uniqueness lemma: if `totalCuts H K = 0` and `t < K`,
    then `countIn (fun s => H s t) 0 t ≤ 1`. -/
theorem totalCuts_zero_inDeg_le_one (H : Nat → Nat → Bool) (K : Nat)
    (h0 : totalCuts H K = 0) {t : Nat} (ht : t < K) :
    countIn (fun s => H s t) 0 t ≤ 1 := by
  unfold totalCuts at h0
  induction K with
  | zero => omega
  | succ K' ih =>
    have hstep : cutsIn H 0 (K' + 1) =
        cutsIn H 0 K' + (countIn (fun s => H s (0 + K')) 0 K' - 1) := rfl
    rw [hstep, Nat.zero_add] at h0
    by_cases htk : t = K'
    · subst htk; omega
    · exact ih (by omega) (by omega)

/-- Search for the unique earlier source block `s < t` sending a rank-`r` good arc
    to block `t` across ALL `p` stacks combined. -/
def findSourceAux {p : Nat} (G : List (MatchedArc p)) (rank : MatchedArc p → Nat)
    (r : Nat) (blockOf : Nat → Nat) (t : Nat) : Nat → Option Nat
  | 0 => none
  | s + 1 =>
      if blockRelB G rank r blockOf s t then some s
      else findSourceAux G rank r blockOf t s

def findSource {p : Nat} (G : List (MatchedArc p)) (rank : MatchedArc p → Nat)
    (r : Nat) (blockOf : Nat → Nat) (t : Nat) : Option Nat :=
  findSourceAux G rank r blockOf t t

theorem findSourceAux_some {p : Nat} (G : List (MatchedArc p)) (rank : MatchedArc p → Nat)
    (r : Nat) (blockOf : Nat → Nat) (t m s : Nat)
    (h : findSourceAux G rank r blockOf t m = some s) :
    s < m ∧ blockRelB G rank r blockOf s t = true := by
  induction m with
  | zero => simp [findSourceAux] at h
  | succ m ih =>
    simp only [findSourceAux] at h
    cases hb : blockRelB G rank r blockOf m t
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      rcases ih h with ⟨hlt, hrel⟩
      exact ⟨Nat.lt_trans hlt (Nat.lt_succ_self m), hrel⟩
    · simp only [hb, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨Nat.lt_succ_self m, hb⟩

theorem findSourceAux_exists {p : Nat} (G : List (MatchedArc p)) (rank : MatchedArc p → Nat)
    (r : Nat) (blockOf : Nat → Nat) (t m s0 : Nat)
    (hs0 : s0 < m) (hrel : blockRelB G rank r blockOf s0 t = true) :
    ∃ s, findSourceAux G rank r blockOf t m = some s := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [findSourceAux]
    cases hb : blockRelB G rank r blockOf m t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : s0 ≠ m := by intro heq; subst heq; rw [hrel] at hb; cases hb
      exact ih (by omega)
    · simp only [↓reduceIte]; exact ⟨m, rfl⟩

theorem unique_source_per_rank_all_stacks {p : Nat} (G : List (MatchedArc p))
    (rank : MatchedArc p → Nat) (K : Nat) (blockOf : Nat → Nat)
    (r t : Nat) (ht : t < K)
    (hzero : totalCuts (blockRelB G rank r blockOf) K = 0) :
    (∀ a1 ∈ G, ∀ a2 ∈ G,
      rank a1 = r → rank a2 = r →
      blockOf a1.popTime = t → blockOf a2.popTime = t →
      blockOf a1.pushTime < t → blockOf a2.pushTime < t →
      blockOf a1.pushTime = blockOf a2.pushTime) ∧
    (∀ a ∈ G, rank a = r → blockOf a.popTime = t → blockOf a.pushTime < t →
      findSource G rank r blockOf t = some (blockOf a.pushTime)) := by
  have hdeg := totalCuts_zero_inDeg_le_one (blockRelB G rank r blockOf) K hzero ht
  have hrel_of_arc : ∀ a ∈ G, rank a = r → blockOf a.popTime = t → blockOf a.pushTime < t →
      blockRelB G rank r blockOf (blockOf a.pushTime) t = true := by
    intro a ha hr hpop hpush
    unfold blockRelB
    exact List.any_eq_true.mpr ⟨a, ha, by simp [hr, hpop, hpush]⟩
  constructor
  · intro a1 ha1 a2 ha2 hr1 hr2 hpop1 hpop2 hpush1 hpush2
    have h1 := hrel_of_arc a1 ha1 hr1 hpop1 hpush1
    have h2 := hrel_of_arc a2 ha2 hr2 hpop2 hpush2
    exact countIn_le_one_unique (fun s => blockRelB G rank r blockOf s t) 0 t hdeg
      hpush1 hpush2 (by simpa using h1) (by simpa using h2)
  · intro a ha hr hpop hpush
    have hrel := hrel_of_arc a ha hr hpop hpush
    rcases findSourceAux_exists G rank r blockOf t t (blockOf a.pushTime) hpush hrel with ⟨s, hs⟩
    rcases findSourceAux_some G rank r blockOf t t s hs with ⟨hslt, hsrel⟩
    have heq : s = blockOf a.pushTime :=
      countIn_le_one_unique (fun u => blockRelB G rank r blockOf u t) 0 t hdeg
        hslt hpush (by simpa using hsrel) (by simpa using hrel)
    rw [findSource, hs, heq]

/-- A genuine `D`-round run-cut refinement starting from `q` initial blocks on a
    `p`-stack trace with good arcs `G` and valid crossing-rank assignment `rank`. -/
structure RunCutChain {p : Nat} (G : List (MatchedArc p)) (rank : MatchedArc p → Nat)
    (D q : Nat) where
  blocks : Nat → Nat
  part : Nat → Nat → Nat
  init_blocks : blocks 0 = q
  part_mono : ∀ r, r < D → MonotoneBlocks (blocks r) (part r)
  round_refine : ∀ r, r < D →
    blocks (r + 1) = blocks r + totalCuts (blockRelB G rank r (part r)) (blocks r)

/-- Depth-D materialized source-block replay recurrence `R(0) = 1, R(D+1) = 2 * R(D)`. -/
def replayRec : Nat → Nat
  | 0 => 1
  | D + 1 => 2 * replayRec D

/-- 0-indexed cumulative-sum replay-tree recurrence `F(0) = 1`,
    `F(D+1) = 1 + sum_{r <= D} F(r) = 2^(D+1)` (`F(D) = 2^D`; matches Paper 11's
    1-indexed `F_1(1) = 1, F_1(D+1) = 2^D`). -/
def replayCumSum : Nat → Nat
  | 0 => 1
  | D + 1 => 1 + sumFin (fun r' : Fin (D + 1) => replayCumSum r'.val)
termination_by D => D

/-- Good-arc run-cut block count recurrence (`K <= 2^D * q`). -/
def runCutBlocks (q : Nat) : Nat → Nat
  | 0 => q
  | D + 1 => 2 * runCutBlocks q D

theorem runCutChain_blocks_le {p : Nat} {G : List (MatchedArc p)}
    {rank : MatchedArc p → Nat} {D q : Nat}
    (hR : ValidRankAssignment G rank D) (chain : RunCutChain G rank D q) :
    chain.blocks D ≤ 2 ^ D * q ∧ chain.blocks D ≤ runCutBlocks q D := by
  have hrc : ∀ d : Nat, runCutBlocks q d = 2 ^ d * q := by
    intro d
    induction d with
    | zero => simp [runCutBlocks]
    | succ d ih =>
      simp only [runCutBlocks, ih, Nat.pow_succ]
      rw [Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc]
  have hle : ∀ r : Nat, r ≤ D → chain.blocks r ≤ 2 ^ r * q := by
    intro r
    induction r with
    | zero =>
      intro _; rw [chain.init_blocks]; simp
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hmono := chain.part_mono r (by omega)
      have hnc := blockRelB_noncrossing hR hmono r
      have hdouble := (noncrossing_totalCuts_le (blockRelB G rank r (chain.part r)) (chain.blocks r) hnc).2
      rw [chain.round_refine r (by omega), Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.mul_assoc]
      omega
  have hd := hle D (Nat.le_refl D)
  exact ⟨hd, by rw [hrc D]; exact hd⟩

/-- Materialized source-block replay tree at rank ceiling `D`:
    either `empty` (absent child, 0 replays) or an active block replay `node`
    invoking at most ONE earlier direct unpaid source block per strictly lower rank
    `r' < D` (justified across all `p` stacks by `unique_source_per_rank_all_stacks`!). -/
inductive ReplayTree : Nat → Type where
  | empty {D : Nat} : ReplayTree D
  | node {D : Nat} (blockId : Nat)
      (children : (r' : Fin D) → ReplayTree r'.val) : ReplayTree D

def replayNodeCount : {D : Nat} → ReplayTree D → Nat
  | _, .empty => 0
  | D, .node _ ch =>
      1 + sumFin (fun r' : Fin D => replayNodeCount (ch r'))
termination_by D => D

/-- Strict temporal causality predicate: every descendant block index strictly
    decreases along every root-to-leaf path (`child.blockId < parent.blockId`). -/
def CausalBelow (bound : Nat) : {D : Nat} → ReplayTree D → Prop
  | _, .empty => True
  | D, .node b ch => b < bound ∧ ∀ r' : Fin D, CausalBelow b (ch r')
termination_by D => D

def CausalTree : {D : Nat} → ReplayTree D → Prop
  | _, .empty => True
  | D, .node b ch => ∀ r' : Fin D, CausalBelow b (ch r')

/-- Constructive causal materialized replay tree built directly from ANY `p`-stack
    trace's good arcs `G`, crossing-rank assignment `rank`, and block partition `blockOf`. -/
def buildReplayTree {p : Nat} (G : List (MatchedArc p)) (rank : MatchedArc p → Nat)
    (blockOf : Nat → Nat) (t : Nat) : (c : Nat) → ReplayTree c
  | _ => .node t (fun r' =>
      match findSource G rank r'.val blockOf t with
      | none => .empty
      | some s => buildReplayTree G rank blockOf s r'.val)
termination_by c => c

def worstReplayTree : (D : Nat) → ReplayTree D
  | D => .node D (fun r' => worstReplayTree r'.val)
termination_by D => D

theorem buildReplayTree_causalBelow {p : Nat} (G : List (MatchedArc p))
    (rank : MatchedArc p → Nat) (blockOf : Nat → Nat) :
    ∀ bound c t, c ≤ bound → ∀ u, t < u →
      CausalBelow u (buildReplayTree G rank blockOf t c) := by
  intro bound
  induction bound with
  | zero =>
    intro c t hc u htu
    have hc0 : c = 0 := Nat.le_zero.mp hc
    subst hc0
    rw [buildReplayTree, CausalBelow]
    exact ⟨htu, fun r' => Fin.elim0 r'⟩
  | succ bound ih =>
    intro c t hc u htu
    rw [buildReplayTree, CausalBelow]
    refine ⟨htu, ?_⟩
    intro r'
    cases hfs : findSource G rank r'.val blockOf t with
    | none => rw [CausalBelow]; trivial
    | some s =>
      have hslt : s < t := (findSourceAux_some G rank r'.val blockOf t t s hfs).1
      exact ih r'.val s (by omega) t hslt

theorem buildReplayTree_causal {p : Nat} (G : List (MatchedArc p))
    (rank : MatchedArc p → Nat) (blockOf : Nat → Nat) (t D : Nat) :
    CausalTree (buildReplayTree G rank blockOf t D) := by
  rw [buildReplayTree, CausalTree]
  intro r'
  cases hfs : findSource G rank r'.val blockOf t with
  | none => rw [CausalBelow]; trivial
  | some s =>
    have hslt : s < t := (findSourceAux_some G rank r'.val blockOf t t s hfs).1
    exact buildReplayTree_causalBelow G rank blockOf r'.val r'.val s (Nat.le_refl _) t hslt

theorem worstReplayTree_causalBelow :
    ∀ bound d, d ≤ bound → ∀ u, d < u → CausalBelow u (worstReplayTree d) := by
  intro bound
  induction bound with
  | zero =>
    intro d hd u hdu
    have hd0 : d = 0 := Nat.le_zero.mp hd
    subst hd0
    rw [worstReplayTree, CausalBelow]
    exact ⟨hdu, fun r' => Fin.elim0 r'⟩
  | succ bound ih =>
    intro d hd u hdu
    rw [worstReplayTree, CausalBelow]
    exact ⟨hdu, fun r' => ih r'.val (by omega) d r'.isLt⟩

theorem worstReplayTree_causal (D : Nat) : CausalTree (worstReplayTree D) := by
  rw [worstReplayTree, CausalTree]
  intro r'
  exact worstReplayTree_causalBelow D r'.val (Nat.le_of_lt r'.isLt) D r'.isLt

theorem replayCumSum_eq_two_pow (D : Nat) : replayCumSum D = 2 ^ D := by
  have hall : ∀ m : Nat, ∀ d : Nat, d ≤ m → replayCumSum d = 2 ^ d := by
    intro m
    induction m with
    | zero =>
      intro d hd
      have hd0 : d = 0 := Nat.le_zero.mp hd
      subst hd0
      simp [replayCumSum]
    | succ m ih =>
      intro d hd
      cases d with
      | zero => simp [replayCumSum]
      | succ d' =>
        rw [replayCumSum]
        have hcongr : sumFin (fun r' : Fin (d' + 1) => replayCumSum r'.val) =
            sumFin (fun r' : Fin (d' + 1) => 2 ^ r'.val) := by
          apply sumFin_congr
          intro r'
          exact ih r'.val (by omega)
        rw [hcongr, sumFin_two_pow]
  exact hall D D (Nat.le_refl D)

theorem replayNodeCount_le_two_pow :
    ∀ D : Nat, ∀ t : ReplayTree D, replayNodeCount t ≤ 2 ^ D := by
  have hall : ∀ m : Nat, ∀ d : Nat, d ≤ m → ∀ t : ReplayTree d, replayNodeCount t ≤ 2 ^ d := by
    intro m
    induction m with
    | zero =>
      intro d hd t
      have hd0 : d = 0 := Nat.le_zero.mp hd
      subst hd0
      cases t with
      | empty => rw [replayNodeCount]; exact Nat.zero_le _
      | node _ ch =>
        rw [replayNodeCount]
        simp [sumFin]
    | succ m ih =>
      intro d hd t
      cases t with
      | empty => rw [replayNodeCount]; exact Nat.zero_le _
      | node _ ch =>
        rw [replayNodeCount]
        have hle : sumFin (fun r' : Fin d => replayNodeCount (ch r')) ≤
            sumFin (fun r' : Fin d => 2 ^ r'.val) := by
          apply sumFin_le
          intro r'
          exact ih r'.val (by omega) (ch r')
        have hsum := sumFin_two_pow d
        omega
  intro D t
  exact hall D D (Nat.le_refl D) t

theorem worstReplayTree_count (D : Nat) :
    replayNodeCount (worstReplayTree D) = 2 ^ D := by
  have hall : ∀ m : Nat, ∀ d : Nat, d ≤ m → replayNodeCount (worstReplayTree d) = 2 ^ d := by
    intro m
    induction m with
    | zero =>
      intro d hd
      have hd0 : d = 0 := Nat.le_zero.mp hd
      subst hd0
      rw [worstReplayTree, replayNodeCount]
      simp [sumFin]
    | succ m ih =>
      intro d hd
      rw [worstReplayTree, replayNodeCount]
      have hcongr : sumFin (fun r' : Fin d => replayNodeCount (worstReplayTree r'.val)) =
          sumFin (fun r' : Fin d => 2 ^ r'.val) := by
        apply sumFin_congr
        intro r'
        exact ih r'.val (by omega)
      simp only [hcongr, sumFin_two_pow]
  exact hall D D (Nat.le_refl D)

/-- Flagship Theorem 7 (Paper 11 Section 4 -- Grounded Crossing-Rank Run-Cut Bound,
    p-Independent Source Uniqueness, Causal Materialized Replay Tree & Exact `2^D`):
    For EVERY stack count `p : Nat`, crossing depth `D : Nat`, and initial block count `q : Nat`:
    1. Exact recurrences: `replayRec D = 2 ^ D`, 0-indexed `replayCumSum D = 2 ^ D` and
       `replayCumSum (D + 1) = 2 * replayCumSum D = 2 ^ (D + 1)`, and `runCutBlocks q D = 2 ^ D * q`.
    2. Grounded `D`-round run-cut refinement: for ANY `p`-stack good arc list `G` with
       `ValidRankAssignment G rank D` and ANY `D`-round run-cut refinement chain `chain`
       starting from `q` blocks, **`chain.blocks D ≤ 2 ^ D * q`** (proved from
       `same_rank_noncrossing` + `noncrossing_totalCuts_le`, independent of `p`!).
    3. Grounded `p`-independent source uniqueness: on ANY run-cut-free `K`-block partition
       (`∀ r < D, totalCuts (blockRelB G rank r blockOf) K = 0`), every block `t < K`
       has AT MOST ONE earlier source block per rank `r < D` across ALL `p` stacks combined!
    4. Grounded causal replay-tree bound: `buildReplayTree G rank blockOf t D` is strictly
       causal (`CausalTree`) and executes **`≤ 2 ^ D`** block replays (independent of `p`!).
    5. Tightness: `worstReplayTree D` is strictly causal and attains exact **`2 ^ D`** replays. -/
theorem thm_depth_D_exact_two_pow_D_replays (p D q : Nat) :
    replayRec D = 2 ^ D ∧
    replayCumSum D = 2 ^ D ∧
    replayCumSum (D + 1) = 2 * replayCumSum D ∧
    runCutBlocks q D = 2 ^ D * q ∧
    (∀ (G : List (MatchedArc p)) (rank : MatchedArc p → Nat),
      ValidRankAssignment G rank D →
      ∀ (chain : RunCutChain G rank D q), chain.blocks D ≤ 2 ^ D * q) ∧
    (∀ (G : List (MatchedArc p)) (rank : MatchedArc p → Nat)
       (K : Nat) (blockOf : Nat → Nat),
      (∀ r, r < D → totalCuts (blockRelB G rank r blockOf) K = 0) →
      ∀ r, r < D → ∀ t, t < K →
        (∀ a1 ∈ G, ∀ a2 ∈ G,
          rank a1 = r → rank a2 = r →
          blockOf a1.popTime = t → blockOf a2.popTime = t →
          blockOf a1.pushTime < t → blockOf a2.pushTime < t →
          blockOf a1.pushTime = blockOf a2.pushTime) ∧
        (∀ a ∈ G, rank a = r → blockOf a.popTime = t → blockOf a.pushTime < t →
          findSource G rank r blockOf t = some (blockOf a.pushTime))) ∧
    (∀ (G : List (MatchedArc p)) (rank : MatchedArc p → Nat)
       (blockOf : Nat → Nat) (t : Nat),
      CausalTree (buildReplayTree G rank blockOf t D) ∧
      replayNodeCount (buildReplayTree G rank blockOf t D) ≤ 2 ^ D) ∧
    (CausalTree (worstReplayTree D) ∧ replayNodeCount (worstReplayTree D) = 2 ^ D) := by
  have hrec : ∀ d : Nat, replayRec d = 2 ^ d := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      simp only [replayRec, ih, Nat.pow_succ]
      omega
  have hrc : ∀ d : Nat, runCutBlocks q d = 2 ^ d * q := by
    intro d
    induction d with
    | zero => simp [runCutBlocks]
    | succ d ih =>
      simp only [runCutBlocks, ih, Nat.pow_succ]
      rw [Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc]
  refine ⟨hrec D, replayCumSum_eq_two_pow D, ?_, hrc D, ?_, ?_, ?_,
          ⟨worstReplayTree_causal D, worstReplayTree_count D⟩⟩
  · rw [replayCumSum_eq_two_pow (D + 1), replayCumSum_eq_two_pow D, Nat.pow_succ]
    omega
  · intro G rank hR chain
    exact (runCutChain_blocks_le hR chain).1
  · intro G rank K blockOf hzero r hr t ht
    exact unique_source_per_rank_all_stacks G rank K blockOf r t ht (hzero r hr)
  · intro G rank blockOf t
    exact ⟨buildReplayTree_causal G rank blockOf t D,
           replayNodeCount_le_two_pow D (buildReplayTree G rank blockOf t D)⟩

/-- Helper: strict monotonicity of multiplication on the right by a positive `Nat`. -/
theorem nat_mul_le_mul_right_iff {a b k : Nat} (hk : 0 < k) :
    a * k ≤ b * k ↔ a ≤ b := by
  constructor
  · intro h; exact Nat.le_of_mul_le_mul_right h hk
  · intro h; exact Nat.mul_le_mul_right k h

theorem nat_mul_eq_mul_right_iff {a b k : Nat} (hk : 0 < k) :
    a * k = b * k ↔ a = b := by
  constructor
  · exact Nat.eq_of_mul_eq_mul_right hk
  · intro h; rw [h]

theorem pow_pos_of_pos {x : Nat} (hx : 0 < x) (k : Nat) : 0 < x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih hx

/-- Flagship Theorem 8 (Paper 11 Sections 4–5 -- Crossing-Depth
    `SAT`/`PH` Exponent Bounds & Continuous 3-Regime 2-Stack Boundary Matching):
    1. Plain `SAT` at `e = 0`: cross-multiplied `c(c + 0) >= 2` implies exact `c^2 >= 2`
       (`cn^2 >= 2 * cd^2`) and strict numerical bound `c > 1.414213` (`1000000*cn > 1414213*cd`).
    2. Plain `SAT` for ALL rationals `0 <= e < 1`: `c(c + e) >= 2` forces `c > 1` (`cn > cd`).
    3. Explicit superlinear witness inside excluded region: for EVERY rational `0 <= e < 1`,
       `c = (5 - e)/4` satisfies `c > 1`, `c(c + e) < 2`, AND `c + e < 2`.
    4. `Sigma_k SAT` (`k >= 2`): `(c + e)/2 >= 1` (`c >= 2 - e`) gives `c >= 2` at `e = 0`
       and `c > 1` for every rational `0 <= e < 1`.
    5. Continuous 3-regime 2-stack boundary 1 (Paper 11 Section 5): exact 10th-power equivalence of
       `b^{4/5} m^{2/5} L^{1/5} <= sqrt(b m L)` and `= sqrt(b m L)` at `b = m^{1/3} L` (`b^3 = m L^3`).
    6. Continuous 3-regime 2-stack boundary 2 (Paper 11 Section 5): exact 2nd-power equivalence of
       `b <= sqrt(b m L)` and `sqrt(b m L) = b` at `b = m L`. -/
theorem thm_depth_D_sat_ph_bounds :
    (∀ cn cd : Nat, 0 < cd →
      cn * (cn * 1 + 0 * cd) ≥ 2 * (cd * cd * 1) →
        cn ^ 2 ≥ 2 * cd ^ 2 ∧ 1000000 * cn > 1414213 * cd) ∧
    (∀ cn cd en ed : Nat, 0 < cd → 0 < ed → en < ed →
      cn * (cn * ed + en * cd) ≥ 2 * (cd * cd * ed) → cn > cd) ∧
    (∀ en ed : Nat, 0 < ed → en < ed →
      let cn := 5 * ed - en
      let cd := 4 * ed
      cn > cd ∧
      cn * (cn * ed + en * cd) < 2 * (cd * cd * ed) ∧
      cn * ed + en * cd < 2 * (cd * ed)) ∧
    (∀ cn cd en ed : Nat, 0 < cd → 0 < ed →
      cn * ed + en * cd ≥ 2 * (cd * ed) →
        (en = 0 → cn ≥ 2 * cd) ∧ (en < ed → cn > cd)) ∧
    (∀ b m L : Nat, 0 < b → 0 < m → 0 < L →
      (b ^ 3 ≤ m * L ^ 3 ↔ b ^ 8 * m ^ 4 * L ^ 2 ≤ b ^ 5 * m ^ 5 * L ^ 5) ∧
      (b ^ 3 = m * L ^ 3 ↔ b ^ 8 * m ^ 4 * L ^ 2 = b ^ 5 * m ^ 5 * L ^ 5)) ∧
    (∀ b m L : Nat, 0 < b →
      (b ≤ m * L ↔ b ^ 2 ≤ b * m * L) ∧
      (b = m * L ↔ b * m * L = b ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cn cd hcd h
    have hsq : cn ^ 2 ≥ 2 * cd ^ 2 := by
      simp only [Nat.pow_two, Nat.mul_one, Nat.zero_mul, Nat.add_zero] at h ⊢
      exact h
    refine ⟨hsq, ?_⟩
    by_cases hgt : 1000000 * cn > 1414213 * cd
    · exact hgt
    · exfalso
      have hle : 1000000 * cn ≤ 1414213 * cd := by omega
      have hmul := Nat.mul_le_mul hle hle
      have h1 : 1000000 * cn * (1000000 * cn) = 1000000000000 * cn ^ 2 := by
        simp only [Nat.pow_two]
        calc 1000000 * cn * (1000000 * cn)
            = 1000000 * (cn * (1000000 * cn)) := Nat.mul_assoc _ _ _
          _ = 1000000 * (1000000 * (cn * cn)) := by rw [Nat.mul_left_comm cn 1000000 cn]
          _ = 1000000000000 * (cn * cn) := by rw [← Nat.mul_assoc]
      have h2 : 1414213 * cd * (1414213 * cd) = 1999998409369 * cd ^ 2 := by
        simp only [Nat.pow_two]
        calc 1414213 * cd * (1414213 * cd)
            = 1414213 * (cd * (1414213 * cd)) := Nat.mul_assoc _ _ _
          _ = 1414213 * (1414213 * (cd * cd)) := by rw [Nat.mul_left_comm cd 1414213 cd]
          _ = 1999998409369 * (cd * cd) := by rw [← Nat.mul_assoc]
      rw [h1, h2] at hmul
      have hcd2 : 0 < cd ^ 2 := pow_pos_of_pos hcd 2
      have h3 : 2000000000000 * cd ^ 2 ≤ 1000000000000 * cn ^ 2 := by
        have := Nat.mul_le_mul_left 1000000000000 hsq
        rw [← Nat.mul_assoc] at this
        exact this
      omega
  · intro cn cd en ed hcd hed hlt h
    by_cases hgt : cn > cd
    · exact hgt
    · exfalso
      have hle : cn ≤ cd := by omega
      have h1 : cn * ed ≤ cd * ed := Nat.mul_le_mul_right ed hle
      have h2 : en * cd < ed * cd := Nat.mul_lt_mul_of_pos_right hlt hcd
      have h3 : cn * ed + en * cd < 2 * (cd * ed) := by
        have hcomm : ed * cd = cd * ed := Nat.mul_comm ed cd
        omega
      have h4 : cn * (cn * ed + en * cd) ≤ cd * (cn * ed + en * cd) :=
        Nat.mul_le_mul_right _ hle
      have h5 : cd * (cn * ed + en * cd) < cd * (2 * (cd * ed)) :=
        Nat.mul_lt_mul_of_pos_left h3 hcd
      have h6 : cd * (2 * (cd * ed)) = 2 * (cd * cd * ed) := by
        rw [Nat.mul_left_comm cd 2 (cd * ed), ← Nat.mul_assoc cd cd ed]
      omega
  · intro en ed hed hlt
    dsimp only
    refine ⟨by omega, ?_, ?_⟩
    · have hsum : (5 * ed - en) * ed + en * (4 * ed) = (5 * ed + 3 * en) * ed := by
        have hsub : (5 * ed - en) * ed + en * ed = 5 * ed * ed := by
          rw [← Nat.add_mul]
          have : 5 * ed - en + en = 5 * ed := by omega
          rw [this]
        have h4 : en * (4 * ed) = en * ed + 3 * en * ed := by
          have : 4 * ed = ed + 3 * ed := by omega
          rw [this, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm en 3]
        rw [h4, ← Nat.add_assoc, hsub, ← Nat.add_mul]
      rw [hsum]
      have hdiff : 2 * (4 * ed * (4 * ed) * ed) = 32 * ed * ed * ed := by
        calc 2 * (4 * ed * (4 * ed) * ed)
            = 2 * (4 * (ed * (4 * ed)) * ed) := by rw [Nat.mul_assoc 4 ed (4 * ed)]
          _ = 2 * (4 * (4 * (ed * ed)) * ed) := by rw [Nat.mul_left_comm ed 4 ed]
          _ = 2 * (16 * (ed * ed) * ed) := by rw [← Nat.mul_assoc 4 4 (ed * ed)]
          _ = 2 * (16 * ((ed * ed) * ed)) := by rw [Nat.mul_assoc 16 (ed * ed) ed]
          _ = 32 * ((ed * ed) * ed) := by rw [← Nat.mul_assoc 2 16]
          _ = 32 * ed * ed * ed := by rw [← Nat.mul_assoc 32 (ed * ed) ed, ← Nat.mul_assoc 32 ed ed]
      have hpos_ed : 0 < ed := hed
      have hlt_prod : (5 * ed - en) * (5 * ed + 3 * en) < 32 * ed * ed := by
        have hgap : (ed - en) * (7 * ed - 3 * en) > 0 :=
          Nat.mul_pos (by omega) (by omega)
        have hident : (5 * ed - en) * (5 * ed + 3 * en) + (ed - en) * (7 * ed - 3 * en) =
            32 * ed * ed := by
          have h1 : (5 * ed - en) * (5 * ed + 3 * en) + en * (5 * ed + 3 * en) =
              5 * ed * (5 * ed + 3 * en) := by
            rw [← Nat.add_mul]
            have : 5 * ed - en + en = 5 * ed := by omega
            rw [this]
          have h2 : (ed - en) * (7 * ed - 3 * en) + (ed - en) * (3 * en) =
              (ed - en) * (7 * ed) := by
            rw [← Nat.mul_add]
            have : 7 * ed - 3 * en + 3 * en = 7 * ed := by omega
            rw [this]
          have h3 : (ed - en) * (7 * ed) + en * (7 * ed) = ed * (7 * ed) := by
            rw [← Nat.add_mul]
            have : ed - en + en = ed := by omega
            rw [this]
          have h4 : (ed - en) * (3 * en) + en * (3 * en) = ed * (3 * en) := by
            rw [← Nat.add_mul]
            have : ed - en + en = ed := by omega
            rw [this]
          have h5 : 5 * ed * (5 * ed + 3 * en) = 25 * (ed * ed) + 15 * (ed * en) := by
            rw [Nat.mul_add]
            have ha : 5 * ed * (5 * ed) = 25 * (ed * ed) := by
              rw [Nat.mul_assoc 5 ed, Nat.mul_left_comm ed 5 ed, ← Nat.mul_assoc 5 5]
            have hb : 5 * ed * (3 * en) = 15 * (ed * en) := by
              rw [Nat.mul_assoc 5 ed, Nat.mul_left_comm ed 3 en, ← Nat.mul_assoc 5 3]
            rw [ha, hb]
          have h6 : en * (5 * ed + 3 * en) = 5 * (ed * en) + 3 * (en * en) := by
            rw [Nat.mul_add, Nat.mul_left_comm en 5 ed, Nat.mul_comm en ed,
                Nat.mul_left_comm en 3 en]
          have h7 : ed * (7 * ed) = 7 * (ed * ed) := by rw [Nat.mul_left_comm]
          have h8 : en * (7 * ed) = 7 * (ed * en) := by rw [Nat.mul_left_comm, Nat.mul_comm en ed]
          have h9 : ed * (3 * en) = 3 * (ed * en) := by rw [Nat.mul_left_comm]
          have h10 : en * (3 * en) = 3 * (en * en) := by rw [Nat.mul_left_comm]
          have h11 : 32 * ed * ed = 32 * (ed * ed) := Nat.mul_assoc 32 ed ed
          omega
        omega
      rw [hdiff, ← Nat.mul_assoc (5 * ed - en) (5 * ed + 3 * en) ed]
      exact Nat.mul_lt_mul_of_pos_right hlt_prod hpos_ed
    · have h1 : (5 * ed - en) * ed + en * (4 * ed) = (5 * ed + 3 * en) * ed := by
        have hsub : (5 * ed - en) * ed + en * ed = 5 * ed * ed := by
          rw [← Nat.add_mul]
          have : 5 * ed - en + en = 5 * ed := by omega
          rw [this]
        have h4 : en * (4 * ed) = en * ed + 3 * en * ed := by
          have : 4 * ed = ed + 3 * ed := by omega
          rw [this, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm en 3]
        rw [h4, ← Nat.add_assoc, hsub, ← Nat.add_mul]
      have h2 : 2 * (4 * ed * ed) = (8 * ed) * ed := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [h1, h2]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hed
  · intro cn cd en ed hcd hed h
    constructor
    · intro h0
      subst h0
      simp only [Nat.zero_mul, Nat.add_zero] at h
      have h' : 2 * cd * ed ≤ cn * ed := by rw [Nat.mul_assoc]; exact h
      exact (nat_mul_le_mul_right_iff hed).mp h'
    · intro hlt
      have h1 : en * cd < ed * cd := Nat.mul_lt_mul_of_pos_right hlt hcd
      have hcomm : ed * cd = cd * ed := Nat.mul_comm ed cd
      have h2 : cd * ed < cn * ed := by omega
      exact Nat.lt_of_mul_lt_mul_right h2
  · intro b m L hb hm hL
    have hk : 0 < b ^ 5 * m ^ 4 * L ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (pow_pos_of_pos hb 5) (pow_pos_of_pos hm 4)) (pow_pos_of_pos hL 2)
    have hlhs : b ^ 8 * m ^ 4 * L ^ 2 = b ^ 3 * (b ^ 5 * m ^ 4 * L ^ 2) := by
      have hb8 : b ^ 8 = b ^ 3 * b ^ 5 := by rw [← Nat.pow_add]
      rw [hb8, Nat.mul_assoc (b ^ 3), Nat.mul_assoc (b ^ 3)]
    have hrhs : b ^ 5 * m ^ 5 * L ^ 5 = (m * L ^ 3) * (b ^ 5 * m ^ 4 * L ^ 2) := by
      have hm5 : m ^ 5 = m * m ^ 4 := by rw [Nat.pow_succ, Nat.mul_comm]
      have hL5 : L ^ 5 = L ^ 3 * L ^ 2 := by rw [← Nat.pow_add]
      rw [hm5, hL5]
      calc b ^ 5 * (m * m ^ 4) * (L ^ 3 * L ^ 2)
          = (m * (b ^ 5 * m ^ 4)) * (L ^ 3 * L ^ 2) := by rw [Nat.mul_left_comm (b ^ 5) m (m ^ 4)]
        _ = m * ((b ^ 5 * m ^ 4) * (L ^ 3 * L ^ 2)) := Nat.mul_assoc _ _ _
        _ = m * (L ^ 3 * ((b ^ 5 * m ^ 4) * L ^ 2)) := by rw [Nat.mul_left_comm (b ^ 5 * m ^ 4) (L ^ 3) (L ^ 2)]
        _ = (m * L ^ 3) * (b ^ 5 * m ^ 4 * L ^ 2) := by rw [← Nat.mul_assoc]
    rw [hlhs, hrhs]
    exact ⟨(nat_mul_le_mul_right_iff hk).symm, (nat_mul_eq_mul_right_iff hk).symm⟩
  · intro b m L hb
    have hsq : b ^ 2 = b * b := Nat.pow_two b
    have hmul : b * m * L = b * (m * L) := Nat.mul_assoc b m L
    rw [hsq, hmul]
    constructor
    · constructor
      · intro h; exact Nat.mul_le_mul_left b h
      · intro h; exact Nat.le_of_mul_le_mul_left h hb
    · constructor
      · intro h; rw [h]
      · intro h; exact (Nat.eq_of_mul_eq_mul_left hb h).symm

-- ============================================================================
-- Section 7: Exact Two-Date CBPO(R, tau_0) Lower-Bound Ceiling Identity
-- ============================================================================

def ceilDiv (M R : Nat) : Nat :=
  (M + R - 1) / R

theorem ceilDiv_le_iff (M R K : Nat) (hR : 0 < R) :
    ceilDiv M R ≤ K ↔ M ≤ K * R := by
  unfold ceilDiv
  constructor
  · intro h
    have hdm := Nat.div_add_mod (M + R - 1) R
    have hmod : (M + R - 1) % R < R := Nat.mod_lt _ hR
    have hmul : R * ((M + R - 1) / R) ≤ R * K := Nat.mul_le_mul_left R h
    have hcomm : R * K = K * R := Nat.mul_comm R K
    omega
  · intro h
    cases M with
    | zero =>
      have hlt : R - 1 < R := by omega
      have h0 : (0 + R - 1) / R = 0 := Nat.div_eq_of_lt (by omega)
      rw [h0]
      exact Nat.zero_le K
    | succ M' =>
      have hlt : M' + 1 + R - 1 < R * (K + 1) := by
        rw [Nat.mul_succ, Nat.mul_comm R K]
        omega
      have hdiv : (M' + 1 + R - 1) / R < K + 1 := Nat.div_lt_of_lt_mul hlt
      omega

def greedyEpochStarts (τ₀ : Nat) : Option Nat → List Nat → List Nat
  | _, [] => []
  | none, u :: rest => u :: greedyEpochStarts τ₀ (some u) rest
  | some s, u :: rest =>
      if u < s + τ₀ then
        greedyEpochStarts τ₀ (some s) rest
      else
        u :: greedyEpochStarts τ₀ (some u) rest

def epochTicks (τ₀ s : Nat) (ticks : List Nat) : List Nat :=
  ticks.filter (fun u => decide (s ≤ u ∧ u < s + τ₀))

def SpacedFrom (τ₀ : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | base, s :: rest => base ≤ s ∧ SpacedFrom τ₀ (s + τ₀) rest

theorem greedyEpochStarts_subset (τ₀ : Nat) (cur : Option Nat) (ticks : List Nat) :
    ∀ s ∈ greedyEpochStarts τ₀ cur ticks, s ∈ ticks := by
  induction ticks generalizing cur with
  | nil =>
    intro s hs; cases hs
  | cons u rest ih =>
    cases cur with
    | none =>
      intro s hs
      simp only [greedyEpochStarts, List.mem_cons] at hs
      rcases hs with rfl | hs'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem u (ih (some u) s hs')
    | some s0 =>
      intro s hs
      simp only [greedyEpochStarts] at hs
      by_cases hlt : u < s0 + τ₀
      · simp only [hlt, ↓reduceIte] at hs
        exact List.mem_cons_of_mem u (ih (some s0) s hs)
      · simp only [hlt, ↓reduceIte, List.mem_cons] at hs
        rcases hs with rfl | hs'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem u (ih (some u) s hs')

theorem greedyEpochStarts_spaced_some (τ₀ s0 : Nat) (ticks : List Nat) :
    SpacedFrom τ₀ (s0 + τ₀) (greedyEpochStarts τ₀ (some s0) ticks) := by
  induction ticks generalizing s0 with
  | nil => trivial
  | cons u rest ih =>
    simp only [greedyEpochStarts]
    by_cases hlt : u < s0 + τ₀
    · simp only [hlt, ↓reduceIte]
      exact ih s0
    · simp only [hlt, ↓reduceIte, SpacedFrom]
      exact ⟨by omega, ih u⟩

theorem greedyEpochStarts_spaced_none (τ₀ : Nat) (ticks : List Nat)
    (hge : ∀ u ∈ ticks, τ₀ ≤ u) :
    SpacedFrom τ₀ τ₀ (greedyEpochStarts τ₀ none ticks) := by
  cases ticks with
  | nil => trivial
  | cons u rest =>
    exact ⟨hge u (List.mem_cons_self ..), greedyEpochStarts_spaced_some τ₀ u rest⟩

theorem spacedFrom_time_bound (τ₀ base T : Nat) (xs : List Nat)
    (hsp : SpacedFrom τ₀ base xs) (hbd : ∀ s ∈ xs, s ≤ T) (hne : xs ≠ []) :
    base + (xs.length - 1) * τ₀ ≤ T := by
  induction xs generalizing base with
  | nil => exact False.elim (hne rfl)
  | cons s rest ih =>
    rcases hsp with ⟨hbs, hrest⟩
    cases rest with
    | nil =>
      have hsT := hbd s (List.mem_cons_self ..)
      simp only [List.length_cons, List.length_nil]
      omega
    | cons s2 rest2 =>
      have hrec := ih (s + τ₀) hrest
        (fun x hx => hbd x (List.mem_cons_of_mem s hx)) (by simp)
      simp only [List.length_cons] at hrec ⊢
      have hrew : (rest2.length + 1 + 1 - 1) * τ₀ = τ₀ + (rest2.length + 1 - 1) * τ₀ := by
        have h1 : rest2.length + 1 + 1 - 1 = (rest2.length + 1 - 1) + 1 := by omega
        rw [h1, Nat.succ_mul, Nat.add_comm]
      omega

theorem greedyEpochStarts_covers_some (τ₀ : Nat) (hτ : 0 < τ₀) (s0 : Nat) (ticks : List Nat)
    (hsort : List.Pairwise (· ≤ ·) ticks) (hge : ∀ u ∈ ticks, s0 ≤ u) :
    ∀ u ∈ ticks, (s0 ≤ u ∧ u < s0 + τ₀) ∨
      ∃ s ∈ greedyEpochStarts τ₀ (some s0) ticks, s ≤ u ∧ u < s + τ₀ := by
  induction ticks generalizing s0 with
  | nil => intro _ hu; cases hu
  | cons u0 rest ih =>
    rcases List.pairwise_cons.mp hsort with ⟨hu0_le, hrest_sort⟩
    intro u hu
    simp only [greedyEpochStarts]
    by_cases hlt : u0 < s0 + τ₀
    · simp only [hlt, ↓reduceIte]
      rcases List.mem_cons.mp hu with rfl | hurest
      · exact Or.inl ⟨hge u (List.mem_cons_self ..), hlt⟩
      · exact ih s0 hrest_sort (fun x hx => hge x (List.mem_cons_of_mem u0 hx)) u hurest
    · simp only [hlt, ↓reduceIte]
      rcases List.mem_cons.mp hu with rfl | hurest
      · exact Or.inr ⟨u, List.mem_cons_self .., Nat.le_refl u, by omega⟩
      · rcases ih u0 hrest_sort hu0_le u hurest with hcov0 | ⟨s, hs, hle, hlt'⟩
        · exact Or.inr ⟨u0, List.mem_cons_self .., hcov0⟩
        · exact Or.inr ⟨s, List.mem_cons_of_mem u0 hs, hle, hlt'⟩

theorem greedyEpochStarts_covers (τ₀ : Nat) (hτ : 0 < τ₀) (ticks : List Nat)
    (hsort : List.Pairwise (· ≤ ·) ticks) :
    ∀ u ∈ ticks, ∃ s ∈ greedyEpochStarts τ₀ none ticks, s ≤ u ∧ u < s + τ₀ := by
  cases ticks with
  | nil => intro _ hu; cases hu
  | cons u0 rest =>
    rcases List.pairwise_cons.mp hsort with ⟨hu0_le, hrest_sort⟩
    intro u hu
    simp only [greedyEpochStarts]
    rcases List.mem_cons.mp hu with rfl | hurest
    · exact ⟨u, List.mem_cons_self .., Nat.le_refl u, by omega⟩
    · rcases greedyEpochStarts_covers_some τ₀ hτ u0 rest hrest_sort hu0_le u hurest with
        hcov0 | ⟨s, hs, hle, hlt⟩
      · exact ⟨u0, List.mem_cons_self .., hcov0⟩
      · exact ⟨s, List.mem_cons_of_mem u0 hs, hle, hlt⟩

theorem spacedFrom_all_ge (τ₀ base : Nat) (xs : List Nat) (hsp : SpacedFrom τ₀ base xs) :
    ∀ s ∈ xs, base ≤ s := by
  induction xs generalizing base with
  | nil => intro _ hs; cases hs
  | cons x rest ih =>
    rcases hsp with ⟨hbx, hrest⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact hbx
    · have := ih (x + τ₀) hrest s hs'; omega

theorem count_intervals_eq_one (τ₀ base u : Nat) (xs : List Nat)
    (hsp : SpacedFrom τ₀ base xs)
    (hcov : ∃ s ∈ xs, s ≤ u ∧ u < s + τ₀) :
    sumNat (xs.map (fun s => if decide (s ≤ u ∧ u < s + τ₀) then 1 else 0)) = 1 := by
  induction xs generalizing base with
  | nil =>
    rcases hcov with ⟨_, hs, _⟩; cases hs
  | cons x rest ih =>
    rcases hsp with ⟨_, hrest⟩
    simp only [List.map_cons, sumNat]
    by_cases hx : x ≤ u ∧ u < x + τ₀
    · simp only [decide_eq_true hx, ↓reduceIte]
      have hzero : sumNat (rest.map (fun s => if decide (s ≤ u ∧ u < s + τ₀) then 1 else 0)) = 0 := by
        have hge := spacedFrom_all_ge τ₀ (x + τ₀) rest hrest
        clear hrest hcov ih
        induction rest with
        | nil => rfl
        | cons y ys ihy =>
          simp only [List.map_cons, sumNat]
          have hy : x + τ₀ ≤ y := hge y (List.mem_cons_self ..)
          have hnot : ¬ (y ≤ u ∧ u < y + τ₀) := by omega
          simp only [decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact ihy (fun z hz => hge z (List.mem_cons_of_mem y hz))
      omega
    · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rcases hcov with ⟨s, hs, hsu⟩
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact False.elim (hx hsu)
      · exact ih (x + τ₀) hrest ⟨s, hs', hsu⟩

theorem sum_epochTicks_len (τ₀ base : Nat) (starts ticks : List Nat)
    (hsp : SpacedFrom τ₀ base starts)
    (hcov : ∀ u ∈ ticks, ∃ s ∈ starts, s ≤ u ∧ u < s + τ₀) :
    sumNat (starts.map (fun s => (epochTicks τ₀ s ticks).length)) = ticks.length := by
  induction ticks with
  | nil =>
    have hnil : ∀ xs : List Nat, sumNat (xs.map (fun _ => 0)) = 0 := by
      intro xs
      induction xs with
      | nil => rfl
      | cons _ r ihr => simp [sumNat, ihr]
    simpa [epochTicks] using hnil starts
  | cons u rest ih =>
    have hstep : ∀ xs : List Nat,
        sumNat (xs.map (fun s => (epochTicks τ₀ s (u :: rest)).length)) =
        sumNat (xs.map (fun s => if decide (s ≤ u ∧ u < s + τ₀) then 1 else 0)) +
        sumNat (xs.map (fun s => (epochTicks τ₀ s rest).length)) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons s r ihr =>
        simp only [List.map_cons, sumNat]
        rw [ihr]
        have hlen : (epochTicks τ₀ s (u :: rest)).length =
            (if decide (s ≤ u ∧ u < s + τ₀) then 1 else 0) + (epochTicks τ₀ s rest).length := by
          simp only [epochTicks, List.filter]
          cases decide (s ≤ u ∧ u < s + τ₀) <;> simp <;> omega
        omega
    rw [hstep starts,
        count_intervals_eq_one τ₀ base u starts hsp (hcov u (List.mem_cons_self ..)),
        ih (fun x hx => hcov x (List.mem_cons_of_mem u hx))]
    simp only [List.length_cons]
    omega

theorem sumNat_map_le_mul {α : Type} (xs : List α) (f : α → Nat) (R : Nat)
    (hf : ∀ x ∈ xs, f x ≤ R) :
    sumNat (xs.map f) ≤ xs.length * R := by
  induction xs with
  | nil => simp [sumNat]
  | cons x rest ih =>
    simp only [List.map_cons, sumNat, List.length_cons, Nat.succ_mul]
    have hx := hf x (List.mem_cons_self ..)
    have hr := ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
    omega

theorem spacedFrom_unique_cover (τ₀ base u : Nat) (xs : List Nat)
    (hsp : SpacedFrom τ₀ base xs)
    {s1 s2 : Nat} (h1 : s1 ∈ xs) (h2 : s2 ∈ xs)
    (hu1 : s1 ≤ u ∧ u < s1 + τ₀) (hu2 : s2 ≤ u ∧ u < s2 + τ₀) : s1 = s2 := by
  induction xs generalizing base with
  | nil => cases h1
  | cons x rest ih =>
    rcases hsp with ⟨_, hrest⟩
    rcases List.mem_cons.mp h1 with rfl | h1' <;>
    rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · have hge := spacedFrom_all_ge τ₀ (s1 + τ₀) rest hrest s2 h2'
      omega
    · have hge := spacedFrom_all_ge τ₀ (s2 + τ₀) rest hrest s1 h1'
      omega
    · exact ih (x + τ₀) hrest h1' h2'

/-- Flagship Theorem 9 (Paper 11 Section 4 -- Exact Two-Date `CBPO(R, tau_0)`
    Lower-Bound Ceiling Identity `T_{2-date} >= tau_0 * ceil(M / R)`):
    For EVERY sorted sequence `ticks` of `M = ticks.length` public carrier ticks in
    `[tau_0, T]` with `tau_0 > 0` and clean-boundary budget `R > 0`, letting
    `starts := greedyEpochStarts tau_0 none ticks` and `K := starts.length`:
    1. Spacing: `SpacedFrom tau_0 tau_0 starts` (first start `>= tau_0`, gaps `>= tau_0`).
    2. Exact unique epoch partition: every tick `u ∈ ticks` falls in `[s, s + tau_0)` for a
       UNIQUE `s ∈ starts`, with `sum_{s ∈ starts} |epochTicks tau_0 s ticks| = M`.
    3. Physical-time separation: `K * tau_0 ≤ T`.
    4. Under `CBPO(R, tau_0)` joint emission bound `M ≤ K * R` (which ALSO follows
       automatically if each `< tau_0`-step epoch emits at most `R` target bits!):
       - **`tau_0 * ceilDiv M R ≤ T`** (`T_{2-date} >= tau_0 * ceil(M / R)`), AND
       - **`M * tau_0 ≤ T * R`**. -/
theorem thm_two_date_cbpo_lb (R τ₀ T : Nat) (hR : 0 < R) (hτ : 0 < τ₀)
    (ticks : List Nat) (hsort : List.Pairwise (· ≤ ·) ticks)
    (hbounds : ∀ u ∈ ticks, τ₀ ≤ u ∧ u ≤ T) :
    let starts := greedyEpochStarts τ₀ none ticks
    let K := starts.length
    let M := ticks.length
    SpacedFrom τ₀ τ₀ starts ∧
    (∀ u ∈ ticks, ∃ s ∈ starts, (s ≤ u ∧ u < s + τ₀) ∧
      ∀ s' ∈ starts, (s' ≤ u ∧ u < s' + τ₀) → s' = s) ∧
    sumNat (starts.map (fun s => (epochTicks τ₀ s ticks).length)) = M ∧
    K * τ₀ ≤ T ∧
    ((∀ s ∈ starts, (epochTicks τ₀ s ticks).length ≤ R) → M ≤ K * R) ∧
    (M ≤ K * R → τ₀ * ceilDiv M R ≤ T ∧ M * τ₀ ≤ T * R) := by
  have hsp := greedyEpochStarts_spaced_none τ₀ ticks (fun u hu => (hbounds u hu).1)
  have hcov := greedyEpochStarts_covers τ₀ hτ ticks hsort
  have huniq : ∀ u ∈ ticks, ∃ s ∈ greedyEpochStarts τ₀ none ticks,
      (s ≤ u ∧ u < s + τ₀) ∧
      ∀ s' ∈ greedyEpochStarts τ₀ none ticks, (s' ≤ u ∧ u < s' + τ₀) → s' = s := by
    intro u hu
    rcases hcov u hu with ⟨s, hs, hsu⟩
    exact ⟨s, hs, hsu, fun s' hs' hsu' =>
      spacedFrom_unique_cover τ₀ τ₀ u (greedyEpochStarts τ₀ none ticks) hsp hs' hs hsu' hsu⟩
  have hsum := sum_epochTicks_len τ₀ τ₀ (greedyEpochStarts τ₀ none ticks) ticks hsp hcov
  have hKT : (greedyEpochStarts τ₀ none ticks).length * τ₀ ≤ T := by
    cases hst : greedyEpochStarts τ₀ none ticks with
    | nil => simp
    | cons s rest =>
      have hbd : ∀ x ∈ greedyEpochStarts τ₀ none ticks, x ≤ T :=
        fun x hx => (hbounds x (greedyEpochStarts_subset τ₀ none ticks x hx)).2
      have htb := spacedFrom_time_bound τ₀ τ₀ T (greedyEpochStarts τ₀ none ticks) hsp hbd
        (by rw [hst]; simp)
      rw [hst] at htb
      simp only [List.length_cons] at htb ⊢
      have heq : (rest.length + 1) * τ₀ = τ₀ + (rest.length + 1 - 1) * τ₀ := by
        have h1 : rest.length + 1 - 1 = rest.length := by omega
        rw [h1, Nat.succ_mul, Nat.add_comm]
      omega
  refine ⟨hsp, huniq, hsum, hKT, ?_, ?_⟩
  · intro hcap
    rw [← hsum]
    exact sumNat_map_le_mul (greedyEpochStarts τ₀ none ticks)
      (fun s => (epochTicks τ₀ s ticks).length) R hcap
  · intro hKR
    have hceil : ceilDiv ticks.length R ≤ (greedyEpochStarts τ₀ none ticks).length :=
      (ceilDiv_le_iff ticks.length R (greedyEpochStarts τ₀ none ticks).length hR).mpr hKR
    have h1 : τ₀ * ceilDiv ticks.length R ≤ T := by
      have hm := Nat.mul_le_mul_left τ₀ hceil
      rw [Nat.mul_comm τ₀ (greedyEpochStarts τ₀ none ticks).length] at hm
      exact Nat.le_trans hm hKT
    have h2 : ticks.length * τ₀ ≤ T * R := by
      have hm1 : ticks.length * τ₀ ≤ (greedyEpochStarts τ₀ none ticks).length * R * τ₀ :=
        Nat.mul_le_mul_right τ₀ hKR
      have hm2 : (greedyEpochStarts τ₀ none ticks).length * τ₀ * R ≤ T * R :=
        Nat.mul_le_mul_right R hKT
      have hre : (greedyEpochStarts τ₀ none ticks).length * R * τ₀ =
          (greedyEpochStarts τ₀ none ticks).length * τ₀ * R := by
        rw [Nat.mul_assoc, Nat.mul_comm R τ₀, ← Nat.mul_assoc]
      rw [hre] at hm1
      exact Nat.le_trans hm1 hm2
    exact ⟨h1, h2⟩

end StackBookPhaseTransition

#print axioms StackBookPhaseTransition.thm_lifo_noncrossing
#print axioms StackBookPhaseTransition.thm_two_stack_bipartite_pages
#print axioms StackBookPhaseTransition.thm_p3_m8_k33_minor
#print axioms StackBookPhaseTransition.thm_radix2_three_stack_stable
#print axioms StackBookPhaseTransition.thm_gg_matching_contact_bound
#print axioms StackBookPhaseTransition.thm_gg_contact_ceiling
#print axioms StackBookPhaseTransition.thm_depth_D_exact_two_pow_D_replays
#print axioms StackBookPhaseTransition.thm_depth_D_sat_ph_bounds
#print axioms StackBookPhaseTransition.thm_two_date_cbpo_lb
