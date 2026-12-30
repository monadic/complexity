/-
  GeometricCatalyticSimulation.lean
  =================================
  Pure Lean 4.37.1 (zero Mathlib, zero `import`s, zero `sorry`, zero custom
  axioms, zero warnings, standard Lean axioms only) formal mechanization of
  the core mathematical identities and theorems of Paper 10 (Sections 1–4:
  Planar/Bounded-Genus Circuit Evaluation, Sparse-Epoch Multidimensional/RAM
  Simulation, Directed Boundaries, and Tree–Cotree Planarization):

    1. `thm_char2_catalytic_extraction`: Explicit field `F_16 = F_2[x]/(x^4+x+1)`,
       all field axioms, primitive element of order 15, `mem_units_iff`, universal
       power-sum cancellation `∑_{λ ∈ F_16^×} λ^k = (if k % 15 == 0 then 1 else 0)`,
       exact multivariate polynomial constant-term extraction along `H + λ·D`, and
       concrete `F_4 ⊆ F_16` Lagrange indicator interpolation.
    2. `thm_three_bank_restoration`: Bit-for-bit restoration & clean scalar
       extraction for composed 3-bank catalytic evaluation (`evalCleanScalar3` +
       `evalRound3WithScalar` actively scrambling/restoring the 3rd bank `tmp`)
       and composed 1-bank evaluation (`evalCleanScalar1` + `evalDisjointRound1Full`
       interleaving full-bank scalar extraction over a partially accumulated single
       bank plus post-loop unscaled `H_prev` prefix install, Paper 10 Remark 4.4).
    3. `thm_sparse_epoch_degree_bound`: Exact sparse-epoch degree safety inequality
       `K * m * (2^w - 1) + 1 < 2^(2*w) - 1` (and 1-bank `(K+1)*m*(2^w-1) < 2^(2*w)-1`).
    4. `thm_five_vertex_directed_boundary`: Graph-theoretic formalization of
       the 5-vertex planar DAG (`0->2, 1->3, 2->3, 2->4, 3->4`, Paper 10 Ex. 2.2),
       proving the naive undirected boundary `{0,3,4}` misses `1` and admits a
       Boolean collision, while the directed incoming boundary `D(3) = {0,1}`
       uniquely determines `val(3)` across all `2^2` inputs and all gate families.
    5. `thm_planar_fanout_size_degree`: Cyclic-rotation arc splitting (`≤ 2`
       contiguous arcs) with multiset-compatible rotation systems, EXPLICIT expanded
       directed graph `(V' := expandedVerts E, E' := expandedEdges rot)` with
       `V'.Nodup`, endpoint closure, edge-counted `inDegG E' u ≤ 2`,
       `outDegG E' u ≤ 2`, `inDegG E' u + outDegG E' u ≤ 4`, exact gate in-degree
       preservation, and `|V'| = ∑_v (1 + (d^+(v) - 2)) ≤ |V| + |E| ≤ 3 |V|`.
    6. `thm_exponent_dominance_hierarchy`: Universal exact-rational exponent
       inequalities across all `d : Nat` (`2/5 < 1/2`, `2d/(3d+2) < 2/3`,
       `2d/(3d+2) < d/(d+1)`, `2/3 < d/(d+1)` for `d ≥ 3`, `d = 2` log shave,
       and separator-to-space threshold `2γ/(2+γ) < 1/2 ↔ γ < 2/3`).
    7. `thm_saddle_balance`: Universal AM-GM product lower bounds for ALL `T, L : Nat`,
       exact 3-term saddle-point equalization for Bit-RAM / d-D TM, Word-RAM,
       and Planar-CVP, and unique exponent-system solution.
    8. `thm_euler_genus_planarization_bound`: Finite tree–cotree edge-partition
       counting (`|X| = g̃`, `χ(N) = 1 - g̃`, `χ(M) = 1` forcing `g̃_M = 0`
       and `b = 1` under Euler-characteristic arithmetic), `ceilSqrt` & BFS light-level
       pigeonhole wired directly into separator existence bounds `(10 + 8g)⌈√m⌉`,
       `(10 + 4g̃)⌈√m⌉`, and strict `< 8⌈√m⌉` (Paper 10 Lemmas 3.3–3.4).
-/

namespace GeometricCatalyticSimulation

-- ============================================================================
-- Section 1: Concrete Field F_16 = F_2[x]/(x^4 + x + 1) & Catalytic Protocols
-- ============================================================================

/-- Elements of `F_16 = F_2[x]/(x^4 + x + 1)` represented explicitly as
    polynomial coefficients `c0 + c1*x + c2*x^2 + c3*x^3` over `F_2`. -/
structure F16 where
  c0 : Bool
  c1 : Bool
  c2 : Bool
  c3 : Bool
  deriving DecidableEq, Repr

namespace F16

def zero : F16 := ⟨false, false, false, false⟩
def one  : F16 := ⟨true,  false, false, false⟩
def genX : F16 := ⟨false, true,  false, false⟩

/-- Addition in `F_16` (characteristic 2, componentwise XOR). -/
def add : F16 → F16 → F16
  | ⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩ =>
    ⟨xor a0 b0, xor a1 b1, xor a2 b2, xor a3 b3⟩

/-- Exact polynomial multiplication in `F_2[x]/(x^4 + x + 1)`:
    `x^4 = x + 1`, `x^5 = x^2 + x`, `x^6 = x^3 + x^2`. -/
def mul : F16 → F16 → F16
  | ⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩ =>
    let d0 := a0 && b0
    let d1 := xor (a0 && b1) (a1 && b0)
    let d2 := xor (xor (a0 && b2) (a1 && b1)) (a2 && b0)
    let d3 := xor (xor (a0 && b3) (a1 && b2)) (xor (a2 && b1) (a3 && b0))
    let d4 := xor (xor (a1 && b3) (a2 && b2)) (a3 && b1)
    let d5 := xor (a2 && b3) (a3 && b2)
    let d6 := a3 && b3
    ⟨xor d0 d4, xor (xor d1 d4) d5, xor (xor d2 d5) d6, xor d3 d6⟩

instance : Add F16 := ⟨F16.add⟩
instance : Mul F16 := ⟨F16.mul⟩
instance : Zero F16 := ⟨F16.zero⟩
instance : One F16 := ⟨F16.one⟩

/-- Multiplication by `x` in `F_2[x]/(x^4 + x + 1)`. -/
def mulX : F16 → F16
  | ⟨c0, c1, c2, c3⟩ => ⟨c3, xor c0 c3, c1, c2⟩

private def fBool {α : Type} (b : Bool) (k : Bool → α) : α :=
  match b with | false => k false | true => k true

private def forceF16 : F16 → F16
  | ⟨c0, c1, c2, c3⟩ =>
    fBool c0 fun c0 => fBool c1 fun c1 => fBool c2 fun c2 => fBool c3 fun c3 => ⟨c0, c1, c2, c3⟩

private theorem forceF16_eq (a : F16) : forceF16 a = a := by
  cases a with | mk c0 c1 c2 c3 =>
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> rfl

def pow (a : F16) : Nat → F16
  | 0 => one
  | n + 1 => forceF16 (mul a (pow a n))

/-- Multiplicative inverse on `F_16^×`: `a^(-1) = a^14` (and `0^(-1) = 0`). -/
def inv (a : F16) : F16 := pow a 14

def ofFin (n : Fin 16) : F16 :=
  ⟨n.val % 2 == 1, (n.val / 2) % 2 == 1, (n.val / 4) % 2 == 1, (n.val / 8) % 2 == 1⟩

def toNat : F16 → Nat
  | ⟨c0, c1, c2, c3⟩ =>
    (if c0 then 1 else 0) + (if c1 then 2 else 0) +
    (if c2 then 4 else 0) + (if c3 then 8 else 0)

/-- All 16 elements of `F_16` in canonical order `0..15`. -/
def all : List F16 := (List.finRange 16).map ofFin

/-- The 15 nonzero elements `F_16^× = {1, ..., 15}`. -/
def units : List F16 := all.filter (fun a => a != zero)

def sumList {α : Type} (l : List α) (f : α → F16) : F16 :=
  match l with
  | [] => zero
  | x :: xs => forceF16 (add (f x) (sumList xs f))

theorem ext {a b : F16} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1)
    (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) : a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; cases h3; rfl

theorem add_comm (a b : F16) : add a b = add b a := by
  cases a; cases b; simp [add, Bool.xor_comm]

theorem add_assoc (a b c : F16) : add (add a b) c = add a (add b c) := by
  cases a; cases b; cases c; simp [add]

theorem add_zero (a : F16) : add a zero = a := by
  cases a; simp [add, zero]

theorem zero_add (a : F16) : add zero a = a := by
  cases a; simp [add, zero]

theorem add_self (a : F16) : add a a = zero := by
  cases a; simp [add, zero]

theorem mulX_add (a b : F16) : mulX (add a b) = add (mulX a) (mulX b) := by
  cases a; cases b
  simp only [mulX, add]
  apply ext <;> simp [Bool.xor_comm, Bool.xor_left_comm]

theorem mulX_zero : mulX zero = zero := rfl

theorem mulX_pow4 (a : F16) : mulX (mulX (mulX (mulX a))) = add a (mulX a) := by
  cases a
  simp [mulX, add, Bool.xor_comm, Bool.xor_left_comm]

private def scaleBit (bit : Bool) (a : F16) : F16 :=
  if bit then a else zero

private theorem scaleBit_add (bit : Bool) (a b : F16) :
    scaleBit bit (add a b) = add (scaleBit bit a) (scaleBit bit b) := by
  cases bit <;> simp [scaleBit, add_zero]

private theorem scaleBit_xor (x y : Bool) (a : F16) :
    scaleBit (xor x y) a = add (scaleBit x a) (scaleBit y a) := by
  cases x <;> cases y <;> simp [scaleBit, add_zero, zero_add, add_self]

private theorem add_swap4 (u v w z : F16) :
    add (add u v) (add w z) = add (add u w) (add v z) := by
  rw [add_assoc, ← add_assoc v w z, add_comm v w, add_assoc w v z, ← add_assoc]

private theorem mul_eq_linComb (a b : F16) :
    mul a b = add (add (scaleBit a.c0 b) (scaleBit a.c1 (mulX b)))
                  (add (scaleBit a.c2 (mulX (mulX b))) (scaleBit a.c3 (mulX (mulX (mulX b))))) := by
  cases a with
  | mk a0 a1 a2 a3 =>
    cases b with
    | mk b0 b1 b2 b3 =>
      cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
        simp [mul, add, mulX, scaleBit, zero, Bool.xor_comm, Bool.xor_left_comm]

theorem left_distrib (a b c : F16) : mul a (add b c) = add (mul a b) (mul a c) := by
  rw [mul_eq_linComb a (add b c), mul_eq_linComb a b, mul_eq_linComb a c]
  simp only [mulX_add, scaleBit_add]
  rw [add_swap4 (scaleBit a.c0 b) (scaleBit a.c0 c),
      add_swap4 (scaleBit a.c2 (mulX (mulX b))) (scaleBit a.c2 (mulX (mulX c))),
      add_swap4]

theorem mul_comm (a b : F16) : mul a b = mul b a := by
  cases a with
  | mk a0 a1 a2 a3 =>
    cases b with
    | mk b0 b1 b2 b3 =>
      simp only [mul]
      apply ext <;> simp [Bool.and_comm, Bool.xor_comm, Bool.xor_left_comm]

theorem right_distrib (a b c : F16) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem zero_mul (a : F16) : mul zero a = zero := by
  cases a; simp [mul, zero]

theorem mul_zero (a : F16) : mul a zero = zero := by
  rw [mul_comm, zero_mul]

theorem one_mul (a : F16) : mul one a = a := by
  cases a; simp [mul, one]

theorem mul_one (a : F16) : mul a one = a := by
  rw [mul_comm, one_mul]

private theorem mulX_mul (a b : F16) : mul (mulX a) b = mulX (mul a b) := by
  cases a with
  | mk a0 a1 a2 a3 =>
    cases b with
    | mk b0 b1 b2 b3 =>
      cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
        simp [mul, mulX, Bool.xor_comm, Bool.xor_left_comm]

private theorem scaleBit_mul (bit : Bool) (a b : F16) :
    mul (scaleBit bit a) b = scaleBit bit (mul a b) := by
  cases bit <;> simp [scaleBit, zero_mul]

theorem mul_assoc (a b c : F16) : mul (mul a b) c = mul a (mul b c) := by
  rw [mul_eq_linComb a b, mul_eq_linComb a (mul b c)]
  simp only [right_distrib, scaleBit_mul, mulX_mul]

theorem genX_poly_eq_zero : add (add (pow genX 4) genX) one = zero := rfl

theorem mul_inv_cancel (a : F16) (ha : a ≠ zero) : mul a (inv a) = one := by
  cases a with
  | mk c0 c1 c2 c3 =>
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3
    · exact absurd rfl ha
    all_goals rfl

theorem inv_mul_cancel (a : F16) (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm]; exact mul_inv_cancel a ha

theorem pow_fifteen (a : F16) (ha : a ≠ zero) : pow a 15 = one := by
  rw [pow, forceF16_eq]
  exact mul_inv_cancel a ha

theorem pow_add (a : F16) (m n : Nat) : pow a (m + n) = mul (pow a m) (pow a n) := by
  induction m with
  | zero => simp [pow, one_mul]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [pow, forceF16_eq, ih, mul_assoc]

theorem pow_mul (a : F16) (m n : Nat) : pow a (m * n) = pow (pow a m) n := by
  induction n with
  | zero => simp [pow]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, pow_add, ih]
    simp only [pow, forceF16_eq]

theorem pow_mod_fifteen (a : F16) (ha : a ≠ zero) (k : Nat) :
    pow a k = pow a (k % 15) := by
  have hone : ∀ n : Nat, pow one n = one := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [pow, forceF16_eq, ih, one_mul]
  calc pow a k
      = pow a (15 * (k / 15) + k % 15) := by rw [Nat.div_add_mod]
    _ = mul (pow a (15 * (k / 15))) (pow a (k % 15)) := pow_add a _ _
    _ = mul (pow (pow a 15) (k / 15)) (pow a (k % 15)) := by rw [pow_mul]
    _ = mul (pow one (k / 15)) (pow a (k % 15)) := by rw [pow_fifteen a ha]
    _ = pow a (k % 15) := by rw [hone, one_mul]

theorem units_length : units.length = 15 := rfl

theorem units_nodup : units.Nodup := by decide

theorem mem_units_iff (a : F16) : a ∈ units ↔ a ≠ zero := by
  cases a with
  | mk c0 c1 c2 c3 =>
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> decide

theorem genX_order_15 :
    pow genX 15 = one ∧ ∀ k : Fin 15, k.val ≥ 1 → pow genX k.val ≠ one := by
  refine ⟨rfl, ?_⟩
  decide

theorem sumList_add {α : Type} (l : List α) (f g : α → F16) :
    sumList l (fun x => add (f x) (g x)) = add (sumList l f) (sumList l g) := by
  induction l with
  | nil => simp [sumList, add_zero]
  | cons x xs ih =>
    simp only [sumList, forceF16_eq, ih]
    rw [add_assoc, ← add_assoc (g x), add_comm (g x) (sumList xs f),
        add_assoc (sumList xs f), ← add_assoc]

theorem sumList_const_mul {α : Type} (l : List α) (c : F16) (f : α → F16) :
    sumList l (fun x => mul c (f x)) = mul c (sumList l f) := by
  induction l with
  | nil => simp [sumList, mul_zero]
  | cons x xs ih => simp [sumList, forceF16_eq, ih, left_distrib]

theorem sumList_congr {α : Type} (l : List α) (f g : α → F16)
    (h : ∀ x ∈ l, f x = g x) : sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList, forceF16_eq]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sum_units_pow_lt15 :
    sumList units (fun lam => pow lam 0) = one ∧
    ∀ k : Fin 15, 1 ≤ k.val → sumList units (fun lam => pow lam k.val) = zero := by
  refine ⟨rfl, ?_⟩
  decide

/-- Universal characteristic-2 multiplicative-group power-sum theorem over `F_16^×`:
    `∑_{λ ∈ F_16^×} λ^k = 1` if `15 ∣ k`, and `0` otherwise! -/
theorem sum_units_pow (k : Nat) :
    sumList units (fun lam => pow lam k) = if k % 15 == 0 then one else zero := by
  have hcongr : sumList units (fun lam => pow lam k) =
      sumList units (fun lam => pow lam (k % 15)) := by
    apply sumList_congr
    intro lam hlam
    exact pow_mod_fifteen lam ((mem_units_iff lam).mp hlam) k
  rw [hcongr]
  have hlt : k % 15 < 15 := Nat.mod_lt k (by omega)
  by_cases h0 : k % 15 = 0
  · simp [h0, sum_units_pow_lt15.1]
  · have hge : 1 ≤ k % 15 := by omega
    have hz := sum_units_pow_lt15.2 ⟨k % 15, hlt⟩ hge
    simp [h0, hz]

end F16

-- ----------------------------------------------------------------------------
-- Section 1B: Univariate & Multivariate Polynomial Constant-Term Extraction
-- ----------------------------------------------------------------------------

/-- Univariate polynomial over `F_16` stored in ascending-degree coefficient list
    `[c_0, c_1, ..., c_d]` representing `∑_{j=0}^d c_j * lam^j`. -/
def evalUniPoly (p : List F16) (lam : F16) : F16 :=
  match p with
  | [] => F16.zero
  | c :: cs => F16.add c (F16.mul lam (evalUniPoly cs lam))

def evalUniPolyAt (p : List F16) (k : Nat) (lam : F16) : F16 :=
  match p with
  | [] => F16.zero
  | c :: cs => F16.add (F16.mul c (F16.pow lam k)) (evalUniPolyAt cs (k + 1) lam)

private theorem evalUniPolyAt_succ (p : List F16) (k : Nat) (lam : F16) :
    evalUniPolyAt p (k + 1) lam = F16.mul lam (evalUniPolyAt p k lam) := by
  induction p generalizing k with
  | nil => simp [evalUniPolyAt, F16.mul_zero]
  | cons c cs ih =>
    simp only [evalUniPolyAt, F16.left_distrib, ih (k + 1)]
    have hpow : F16.pow lam (k + 1) = F16.mul lam (F16.pow lam k) := by
      simp [F16.pow, F16.forceF16_eq]
    rw [hpow, ← F16.mul_assoc, F16.mul_comm c lam, F16.mul_assoc]

theorem evalUniPoly_eq_at0 (p : List F16) (lam : F16) :
    evalUniPoly p lam = evalUniPolyAt p 0 lam := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalUniPoly, evalUniPolyAt, F16.pow, F16.mul_one, ih, evalUniPolyAt_succ]

theorem sum_units_evalUniPolyAt_pos (p : List F16) (k : Nat)
    (hk1 : 1 ≤ k) (hbound : k + p.length ≤ 15) :
    F16.sumList F16.units (fun lam => evalUniPolyAt p k lam) = F16.zero := by
  induction p generalizing k with
  | nil =>
    have h0 : F16.sumList F16.units (fun _ => F16.zero) = F16.zero := by decide
    simpa [evalUniPolyAt] using h0
  | cons c cs ih =>
    simp only [evalUniPolyAt]
    rw [F16.sumList_add, F16.sumList_const_mul]
    have hlt : k < 15 := by simp [List.length] at hbound; omega
    have hmod : (k % 15 == 0) = false := by
      have : k % 15 = k := Nat.mod_eq_of_lt hlt
      simp [this]; omega
    rw [F16.sum_units_pow k, hmod]
    simp only [Bool.false_eq_true, ↓reduceIte, F16.mul_zero, F16.zero_add]
    exact ih (k + 1) (by omega) (by simp [List.length] at hbound; omega)

/-- Exact characteristic-2 univariate extraction: summing any polynomial of
    degree `≤ 14` (`p.length ≤ 15`) over `F_16^×` recovers its constant term `p(0)`! -/
theorem sum_units_evalUniPoly (p : List F16) (hlen : p.length ≤ 15) :
    F16.sumList F16.units (fun lam => evalUniPoly p lam) = p.headD F16.zero := by
  match p with
  | [] =>
    have h0 : F16.sumList F16.units (fun _ => F16.zero) = F16.zero := by decide
    simpa [evalUniPoly] using h0
  | c :: cs =>
    have hcongr : F16.sumList F16.units (fun lam => evalUniPoly (c :: cs) lam) =
        F16.sumList F16.units (fun lam => evalUniPolyAt (c :: cs) 0 lam) :=
      F16.sumList_congr F16.units _ _ (fun lam _ => evalUniPoly_eq_at0 (c :: cs) lam)
    rw [hcongr]
    simp only [evalUniPolyAt, F16.pow, F16.mul_one]
    rw [F16.sumList_add]
    have hconst : F16.sumList F16.units (fun _ => c) = c := by
      have := F16.sumList_const_mul F16.units c (fun _ => F16.one)
      have h1 : F16.sumList F16.units (fun _ => F16.one) = F16.one := F16.sum_units_pow_lt15.1
      simpa [F16.mul_one, h1] using this
    have htail : F16.sumList F16.units (fun lam => evalUniPolyAt cs 1 lam) = F16.zero :=
      sum_units_evalUniPolyAt_pos cs 1 (by omega) (by simp [List.length] at hlen; omega)
    rw [hconst, htail, F16.add_zero]
    rfl

def addUni : List F16 → List F16 → List F16
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => F16.add a b :: addUni as bs

def scaleUni (c : F16) : List F16 → List F16
  | [] => []
  | a :: as => F16.mul c a :: scaleUni c as

def mulUni : List F16 → List F16 → List F16
  | [], _ => []
  | a :: as, q => addUni (scaleUni a q) (F16.zero :: mulUni as q)

private theorem evalUniPoly_addUni (p q : List F16) (lam : F16) :
    evalUniPoly (addUni p q) lam = F16.add (evalUniPoly p lam) (evalUniPoly q lam) := by
  induction p generalizing q with
  | nil => simp [addUni, evalUniPoly, F16.zero_add]
  | cons a as ih =>
    cases q with
    | nil => simp [addUni, evalUniPoly, F16.add_zero]
    | cons b bs =>
      simp only [addUni, evalUniPoly, ih, F16.left_distrib]
      rw [F16.add_assoc, ← F16.add_assoc b, F16.add_comm b (F16.mul lam _),
          F16.add_assoc (F16.mul lam _), ← F16.add_assoc]

private theorem addUni_length (p q : List F16) :
    (addUni p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [addUni]
  | cons a as ih =>
    cases q with
    | nil => simp [addUni]
    | cons b bs => simp [addUni, ih]

private theorem addUni_headD (p q : List F16) :
    (addUni p q).headD F16.zero = F16.add (p.headD F16.zero) (q.headD F16.zero) := by
  cases p <;> cases q <;> simp [addUni, F16.zero_add, F16.add_zero]

private theorem evalUniPoly_scaleUni (c : F16) (q : List F16) (lam : F16) :
    evalUniPoly (scaleUni c q) lam = F16.mul c (evalUniPoly q lam) := by
  induction q with
  | nil => simp [scaleUni, evalUniPoly, F16.mul_zero]
  | cons b bs ih =>
    simp only [scaleUni, evalUniPoly, ih, F16.left_distrib]
    rw [← F16.mul_assoc, F16.mul_comm lam c, F16.mul_assoc]

private theorem scaleUni_length (c : F16) (q : List F16) : (scaleUni c q).length = q.length := by
  induction q with
  | nil => rfl
  | cons _ _ ih => simp [scaleUni, ih]

private theorem scaleUni_headD (c : F16) (q : List F16) :
    (scaleUni c q).headD F16.zero = F16.mul c (q.headD F16.zero) := by
  cases q <;> simp [scaleUni, F16.mul_zero]

private theorem evalUniPoly_mulUni (p q : List F16) (lam : F16) :
    evalUniPoly (mulUni p q) lam = F16.mul (evalUniPoly p lam) (evalUniPoly q lam) := by
  induction p with
  | nil => simp [mulUni, evalUniPoly, F16.zero_mul]
  | cons a as ih =>
    simp only [mulUni, evalUniPoly_addUni, evalUniPoly_scaleUni, evalUniPoly,
               F16.zero_add, ih, F16.right_distrib, F16.mul_assoc]

private theorem mulUni_length_le (p q : List F16) (hp : 1 ≤ p.length) (hq : 1 ≤ q.length) :
    (mulUni p q).length ≤ p.length + q.length - 1 := by
  induction p with
  | nil => simp at hp
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [mulUni, addUni_length, scaleUni_length, List.length]
      omega
    | cons a' as' =>
      have ih' := ih (by simp)
      simp only [mulUni, addUni_length, scaleUni_length, List.length] at ih' ⊢
      omega

private theorem mulUni_headD (p q : List F16) :
    (mulUni p q).headD F16.zero = F16.mul (p.headD F16.zero) (q.headD F16.zero) := by
  cases p with
  | nil => simp [mulUni, F16.zero_mul]
  | cons a as =>
    rw [mulUni, addUni_headD, scaleUni_headD]
    exact F16.add_zero _

/-- Explicit multivariate polynomial expressions over `F_16` in `m` bank variables. -/
inductive MVPoly (m : Nat) : Type where
  | const : F16 → MVPoly m
  | var   : Fin m → MVPoly m
  | add   : MVPoly m → MVPoly m → MVPoly m
  | mul   : MVPoly m → MVPoly m → MVPoly m

def MVPoly.deg {m : Nat} : MVPoly m → Nat
  | .const _ => 0
  | .var _   => 1
  | .add p q => max p.deg q.deg
  | .mul p q => p.deg + q.deg

def MVPoly.eval {m : Nat} : MVPoly m → (Fin m → F16) → F16
  | .const c, _ => c
  | .var i,   x => x i
  | .add p q, x => F16.add (p.eval x) (q.eval x)
  | .mul p q, x => F16.mul (p.eval x) (q.eval x)

/-- Restriction of `P : MVPoly m` to the catalytic affine line `lam ↦ H + lam • D`. -/
def MVPoly.restrictLine {m : Nat} (P : MVPoly m) (H D : Fin m → F16) : List F16 :=
  match P with
  | .const c => [c]
  | .var i   => [H i, D i]
  | .add p q => addUni (p.restrictLine H D) (q.restrictLine H D)
  | .mul p q => mulUni (p.restrictLine H D) (q.restrictLine H D)

private theorem MVPoly.restrictLine_spec {m : Nat} (P : MVPoly m) (H D : Fin m → F16) :
    1 ≤ (P.restrictLine H D).length ∧
    (P.restrictLine H D).length ≤ P.deg + 1 ∧
    (P.restrictLine H D).headD F16.zero = P.eval H ∧
    ∀ lam : F16, evalUniPoly (P.restrictLine H D) lam =
      P.eval (fun i => F16.add (H i) (F16.mul lam (D i))) := by
  induction P with
  | const c =>
    refine ⟨by simp [restrictLine], by simp [restrictLine, deg], rfl, ?_⟩
    intro lam; simp [restrictLine, evalUniPoly, eval, F16.mul_zero, F16.add_zero]
  | var i =>
    refine ⟨by simp [restrictLine], by simp [restrictLine, deg], rfl, ?_⟩
    intro lam; simp [restrictLine, evalUniPoly, eval, F16.mul_zero, F16.add_zero]
  | add p q ihp ihq =>
    rcases ihp with ⟨hp1, hpl, hph, hpe⟩
    rcases ihq with ⟨hq1, hql, hqh, hqe⟩
    refine ⟨by rw [restrictLine, addUni_length]; omega,
            by rw [restrictLine, addUni_length]; simp only [deg]; omega,
            by rw [restrictLine, addUni_headD, hph, hqh]; rfl, ?_⟩
    intro lam
    simp only [restrictLine, evalUniPoly_addUni, hpe, hqe, eval]
  | mul p q ihp ihq =>
    rcases ihp with ⟨hp1, hpl, hph, hpe⟩
    rcases ihq with ⟨hq1, hql, hqh, hqe⟩
    have hmul_pos : 1 ≤ (mulUni (p.restrictLine H D) (q.restrictLine H D)).length := by
      cases hp : p.restrictLine H D with
      | nil => rw [hp] at hp1; simp at hp1
      | cons a as =>
        simp only [mulUni, addUni_length, scaleUni_length]
        omega
    have hmul_le := mulUni_length_le (p.restrictLine H D) (q.restrictLine H D) hp1 hq1
    refine ⟨hmul_pos,
            by simp only [restrictLine, deg]; omega,
            by rw [restrictLine, mulUni_headD, hph, hqh]; rfl, ?_⟩
    intro lam
    simp only [restrictLine, evalUniPoly_mulUni, hpe, hqe, eval]

/-- Exact affine-line catalytic extraction for ANY multivariate polynomial `P : MVPoly m`
    of degree `≤ 14` over `F_16`, ANY target `H`, and ANY dirty bank vector `D`. -/
theorem mvpoly_catalytic_extract {m : Nat} (P : MVPoly m) (hdeg : P.deg ≤ 14)
    (H D : Fin m → F16) :
    F16.sumList F16.units (fun lam => P.eval (fun i => F16.add (H i) (F16.mul lam (D i)))) =
    P.eval H := by
  rcases P.restrictLine_spec H D with ⟨_, hlen, hhead, heval⟩
  have hcongr :
      F16.sumList F16.units (fun lam => P.eval (fun i => F16.add (H i) (F16.mul lam (D i)))) =
      F16.sumList F16.units (fun lam => evalUniPoly (P.restrictLine H D) lam) :=
    F16.sumList_congr F16.units _ _ (fun lam _ => (heval lam).symm)
  rw [hcongr, sum_units_evalUniPoly (P.restrictLine H D) (by omega), hhead]

/-- The 4-element subfield `F_4 = {0, 1, ω, ω^2} ⊆ F_16` (Paper 10's `F_{2^w} ⊆ F_{2^{2w}}`
    at `w = 2`), where `ω = x^5` satisfies `ω^2 + ω + 1 = 0`. -/
def f4Omega : F16 := F16.pow F16.genX 5

def f4Elem : Fin 4 → F16
  | ⟨0, _⟩ => F16.zero
  | ⟨1, _⟩ => F16.one
  | ⟨2, _⟩ => f4Omega
  | ⟨3, _⟩ => F16.pow F16.genX 10

theorem f4Omega_rel : F16.add (F16.add (F16.mul f4Omega f4Omega) f4Omega) F16.one = F16.zero := rfl

theorem f4Elem_injective : ∀ (a b : Fin 4), f4Elem a = f4Elem b → a = b := by
  decide

/-- Single Lagrange linear factor `(z_i + b) * (a + b)^(-1)` over `F_4 ⊆ F_16`. -/
def lagrangeFactor {m : Nat} (i : Fin m) (a b : Fin 4) : MVPoly m :=
  MVPoly.mul
    (MVPoly.add (MVPoly.var i) (MVPoly.const (f4Elem b)))
    (MVPoly.const (F16.inv (F16.add (f4Elem a) (f4Elem b))))

private theorem lagrangeFactor_self {m : Nat} (i : Fin m) (a c : Fin 4) (hne : a ≠ c)
    (x : Fin m → F16) (hx : x i = f4Elem a) :
    (lagrangeFactor i a c).eval x = F16.one := by
  simp only [lagrangeFactor, MVPoly.eval, hx]
  apply F16.mul_inv_cancel
  intro h0
  have heq : f4Elem a = f4Elem c := by
    have h1 := congrArg (fun z => F16.add z (f4Elem c)) h0
    simpa [F16.add_assoc, F16.add_self, F16.add_zero, F16.zero_add] using h1
  exact hne (f4Elem_injective a c heq)

private theorem lagrangeFactor_zero {m : Nat} (i : Fin m) (a c : Fin 4)
    (x : Fin m → F16) (hx : x i = f4Elem c) :
    (lagrangeFactor i a c).eval x = F16.zero := by
  simp only [lagrangeFactor, MVPoly.eval, hx, F16.add_self, F16.zero_mul]

/-- Explicit degree-3 (`= 2^w - 1` at `w = 2`) Lagrange indicator polynomial on coordinate `i`
    for `a ∈ F_4`: `L_a(z) = ∏_{b ∈ F_4 \ {a}} (z + b) * (a + b)^(-1)`. -/
def lagrangeF4 {m : Nat} (i : Fin m) (a : Fin 4) : MVPoly m :=
  match a with
  | ⟨0, _⟩ => MVPoly.mul (MVPoly.mul (lagrangeFactor i 0 1) (lagrangeFactor i 0 2)) (lagrangeFactor i 0 3)
  | ⟨1, _⟩ => MVPoly.mul (MVPoly.mul (lagrangeFactor i 1 0) (lagrangeFactor i 1 2)) (lagrangeFactor i 1 3)
  | ⟨2, _⟩ => MVPoly.mul (MVPoly.mul (lagrangeFactor i 2 0) (lagrangeFactor i 2 1)) (lagrangeFactor i 2 3)
  | ⟨3, _⟩ => MVPoly.mul (MVPoly.mul (lagrangeFactor i 3 0) (lagrangeFactor i 3 1)) (lagrangeFactor i 3 2)

theorem lagrangeF4_spec {m : Nat} (i : Fin m) (a : Fin 4) :
    (lagrangeF4 i a).deg = 3 ∧
    ∀ (x : Fin m → F16) (b : Fin 4),
      x i = f4Elem b → (lagrangeF4 i a).eval x = if b = a then F16.one else F16.zero := by
  constructor
  · match a with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  · intro x b hx
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      simp only [lagrangeF4, MVPoly.eval,
        lagrangeFactor_self i 0 1 (by decide) x hx,
        lagrangeFactor_self i 0 2 (by decide) x hx,
        lagrangeFactor_self i 0 3 (by decide) x hx, F16.one_mul, ↓reduceIte]
    | ⟨0, _⟩, ⟨1, _⟩ =>
      simp [lagrangeF4, MVPoly.eval, lagrangeFactor_zero i 0 1 x hx, F16.zero_mul]
    | ⟨0, _⟩, ⟨2, _⟩ =>
      simp [lagrangeF4, MVPoly.eval, lagrangeFactor_zero i 0 2 x hx, F16.mul_zero, F16.zero_mul]
    | ⟨0, _⟩, ⟨3, _⟩ =>
      simp [lagrangeF4, MVPoly.eval, lagrangeFactor_zero i 0 3 x hx, F16.mul_zero]
    | ⟨1, _⟩, ⟨1, _⟩ =>
      simp only [lagrangeF4, MVPoly.eval,
        lagrangeFactor_self i 1 0 (by decide) x hx,
        lagrangeFactor_self i 1 2 (by decide) x hx,
        lagrangeFactor_self i 1 3 (by decide) x hx, F16.one_mul, ↓reduceIte]
    | ⟨1, _⟩, ⟨0, _⟩ =>
      simp [lagrangeF4, MVPoly.eval, lagrangeFactor_zero i 1 0 x hx, F16.zero_mul]
    | ⟨1, _⟩, ⟨2, _⟩ =>
      simp [lagrangeF4, MVPoly.eval, lagrangeFactor_zero i 1 2 x hx, F16.mul_zero, F16.zero_mul]
    | ⟨1, _⟩, ⟨3, _⟩ =>
      simp [lagrangeF4, MVPoly.eval, lagrangeFactor_zero i 1 3 x hx, F16.mul_zero]
    | ⟨2, _⟩, ⟨2, _⟩ =>
      simp only [lagrangeF4, MVPoly.eval,
        lagrangeFactor_self i 2 0 (by decide) x hx,
        lagrangeFactor_self i 2 1 (by decide) x hx,
        lagrangeFactor_self i 2 3 (by decide) x hx, F16.one_mul, ↓reduceIte]
    | ⟨2, _⟩, ⟨0, _⟩ =>
      simp [lagrangeF4, MVPoly.eval, lagrangeFactor_zero i 2 0 x hx, F16.zero_mul]
    | ⟨2, _⟩, ⟨1, _⟩ =>
      simp [lagrangeF4, MVPoly.eval, lagrangeFactor_zero i 2 1 x hx, F16.mul_zero, F16.zero_mul]
    | ⟨2, _⟩, ⟨3, _⟩ =>
      simp [lagrangeF4, MVPoly.eval, lagrangeFactor_zero i 2 3 x hx, F16.mul_zero]
    | ⟨3, _⟩, ⟨3, _⟩ =>
      simp only [lagrangeF4, MVPoly.eval,
        lagrangeFactor_self i 3 0 (by decide) x hx,
        lagrangeFactor_self i 3 1 (by decide) x hx,
        lagrangeFactor_self i 3 2 (by decide) x hx, F16.one_mul, ↓reduceIte]
    | ⟨3, _⟩, ⟨0, _⟩ =>
      simp [lagrangeF4, MVPoly.eval, lagrangeFactor_zero i 3 0 x hx, F16.zero_mul]
    | ⟨3, _⟩, ⟨1, _⟩ =>
      simp [lagrangeF4, MVPoly.eval, lagrangeFactor_zero i 3 1 x hx, F16.mul_zero, F16.zero_mul]
    | ⟨3, _⟩, ⟨2, _⟩ =>
      simp [lagrangeF4, MVPoly.eval, lagrangeFactor_zero i 3 2 x hx, F16.mul_zero]

/-- **Flagship Theorem 1 (`thm_char2_catalytic_extraction`):**
    Complete formalization of characteristic-2 finite field `F_16 = F_2[x]/(x^4 + x + 1)`
    with subfield `F_4 ⊆ F_16`, odd multiplicative group order `|F_16^×| = 15`, exact
    power-sum cancellation (`∑ λ^0 = 1`, `∑ λ^k = 0` for `1 ≤ k ≤ 14`, and general
    `k % 15 == 0` law), exact multivariate polynomial catalytic extraction along
    `H + λ·D` for EVERY `P : MVPoly m` with `P.deg ≤ 14` and EVERY dirty bank `D`,
    and exact degree-3 `F_4` Lagrange indicators. -/
theorem thm_char2_catalytic_extraction :
    (F16.add (F16.add (F16.pow F16.genX 4) F16.genX) F16.one = F16.zero) ∧
    (F16.one ≠ F16.zero) ∧
    (∀ a b : F16, F16.add a b = F16.add b a) ∧
    (∀ a b c : F16, F16.add (F16.add a b) c = F16.add a (F16.add b c)) ∧
    (∀ a : F16, F16.add a F16.zero = a ∧ F16.add a a = F16.zero) ∧
    (∀ a b : F16, F16.mul a b = F16.mul b a) ∧
    (∀ a b c : F16, F16.mul (F16.mul a b) c = F16.mul a (F16.mul b c)) ∧
    (∀ a : F16, F16.mul a F16.one = a) ∧
    (∀ a b c : F16, F16.mul a (F16.add b c) = F16.add (F16.mul a b) (F16.mul a c)) ∧
    (∀ a : F16, a ≠ F16.zero → F16.mul a (F16.inv a) = F16.one) ∧
    (F16.units.Nodup ∧ F16.units.length = 15 ∧ F16.units.length % 2 = 1 ∧
      ∀ a : F16, a ∈ F16.units ↔ a ≠ F16.zero) ∧
    (F16.pow F16.genX 15 = F16.one ∧ ∀ k : Fin 15, 1 ≤ k.val → F16.pow F16.genX k.val ≠ F16.one) ∧
    (F16.sumList F16.units (fun lam => F16.pow lam 0) = F16.one ∧
      (∀ k : Nat, 1 ≤ k → k ≤ 14 →
        F16.sumList F16.units (fun lam => F16.pow lam k) = F16.zero) ∧
      (∀ k : Nat,
        F16.sumList F16.units (fun lam => F16.pow lam k) =
          if k % 15 == 0 then F16.one else F16.zero)) ∧
    (∀ (m : Nat) (P : MVPoly m), P.deg ≤ 14 →
      ∀ (H D : Fin m → F16),
        F16.sumList F16.units
          (fun lam => P.eval (fun i => F16.add (H i) (F16.mul lam (D i)))) = P.eval H) ∧
    (F16.add (F16.add (F16.mul f4Omega f4Omega) f4Omega) F16.one = F16.zero ∧
      ∀ (m : Nat) (i : Fin m) (a : Fin 4),
        (lagrangeF4 i a).deg = 3 ∧
        ∀ (x : Fin m → F16) (b : Fin 4),
          x i = f4Elem b →
          (lagrangeF4 i a).eval x = if b = a then F16.one else F16.zero) := by
  refine ⟨F16.genX_poly_eq_zero, by decide, F16.add_comm, F16.add_assoc,
          fun a => ⟨F16.add_zero a, F16.add_self a⟩, F16.mul_comm, F16.mul_assoc,
          F16.mul_one, F16.left_distrib, F16.mul_inv_cancel,
          ⟨F16.units_nodup, F16.units_length, rfl, F16.mem_units_iff⟩, F16.genX_order_15,
          ⟨F16.sum_units_pow_lt15.1, ?_, F16.sum_units_pow⟩, ?_, ⟨f4Omega_rel, ?_⟩⟩
  · intro k hk1 hk14
    have hlt : k < 15 := by omega
    exact F16.sum_units_pow_lt15.2 ⟨k, hlt⟩ hk1
  · intro m P hdeg H D
    exact mvpoly_catalytic_extract P hdeg H D
  · intro m i a
    exact lagrangeF4_spec i a

-- ----------------------------------------------------------------------------
-- Section 1C: 3-Bank & 1-Bank Catalytic Restoration (`thm_three_bank_restoration`)
--             and Sparse-Epoch Degree Safety Bound (`thm_sparse_epoch_degree_bound`)
-- ----------------------------------------------------------------------------

abbrev Bank3 (m : Nat) := Fin 3 → Fin m → F16

def scaleBank3 {m : Nat} (bk : Fin 3) (lam : F16) (st : Bank3 m) : Bank3 m :=
  fun j i => if j = bk then F16.mul lam (st j i) else st j i

def xorAddBank3 {m : Nat} (bk : Fin 3) (vec : Fin m → F16) (st : Bank3 m) : Bank3 m :=
  fun j i => if j = bk then F16.add (st j i) (vec i) else st j i

private theorem bank3_unmask_restore {m : Nat} (bk : Fin 3) (lam : F16) (hlam : lam ≠ F16.zero)
    (H : Fin m → F16) (st : Bank3 m) :
    scaleBank3 bk (F16.inv lam) (xorAddBank3 bk H (xorAddBank3 bk H (scaleBank3 bk lam st))) = st := by
  funext j i
  simp only [scaleBank3, xorAddBank3]
  by_cases h : j = bk
  · simp only [h, ↓reduceIte]
    rw [F16.add_assoc, F16.add_self, F16.add_zero, ← F16.mul_assoc,
        F16.inv_mul_cancel lam hlam, F16.one_mul]
  · simp [h]

/-- Single `λ`-iteration of 3-bank `EvalCleanScalar`. -/
def cleanScalarStep3 {m : Nat} (tmp : Fin 3) (H : Fin m → F16) (P : MVPoly m)
    (st : Bank3 m) (acc : F16) (lam : F16) : Bank3 m × F16 :=
  let st1 := scaleBank3 tmp lam st
  let st2 := xorAddBank3 tmp H st1
  let acc' := F16.add acc (P.eval (st2 tmp))
  let st3 := xorAddBank3 tmp H st2
  let st4 := scaleBank3 tmp (F16.inv lam) st3
  (st4, acc')

def runCleanScalar3 {m : Nat} (l : List F16) (tmp : Fin 3) (H : Fin m → F16) (P : MVPoly m)
    (st : Bank3 m) (acc : F16) : Bank3 m × F16 :=
  match l with
  | [] => (st, acc)
  | lam :: rest =>
    let p := cleanScalarStep3 tmp H P st acc lam
    runCleanScalar3 rest tmp H P p.1 p.2

def evalCleanScalar3 {m : Nat} (tmp : Fin 3) (H : Fin m → F16) (P : MVPoly m)
    (st : Bank3 m) : Bank3 m × F16 :=
  runCleanScalar3 F16.units tmp H P st F16.zero

private theorem runCleanScalar3_spec {m : Nat} (l : List F16)
    (hl : ∀ lam ∈ l, lam ≠ F16.zero) (tmp : Fin 3) (H : Fin m → F16) (P : MVPoly m)
    (st : Bank3 m) (acc : F16) :
    (runCleanScalar3 l tmp H P st acc).1 = st ∧
    (runCleanScalar3 l tmp H P st acc).2 =
      F16.add acc (F16.sumList l (fun lam =>
        P.eval (fun i => F16.add (H i) (F16.mul lam (st tmp i))))) := by
  induction l generalizing st acc with
  | nil =>
    simp [runCleanScalar3, F16.sumList, F16.add_zero]
  | cons lam rest ih =>
    have hlam : lam ≠ F16.zero := hl lam List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ≠ F16.zero := fun x hx => hl x (List.mem_cons_of_mem lam hx)
    simp only [runCleanScalar3, cleanScalarStep3]
    have hst : scaleBank3 tmp (F16.inv lam)
        (xorAddBank3 tmp H (xorAddBank3 tmp H (scaleBank3 tmp lam st))) = st :=
      bank3_unmask_restore tmp lam hlam H st
    have hvec : (xorAddBank3 tmp H (scaleBank3 tmp lam st)) tmp =
        fun i => F16.add (H i) (F16.mul lam (st tmp i)) := by
      funext i; simp [xorAddBank3, scaleBank3, F16.add_comm]
    rw [hst, hvec]
    rcases ih hrest st (F16.add acc (P.eval (fun i => F16.add (H i) (F16.mul lam (st tmp i)))))
      with ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2, F16.sumList, F16.forceF16_eq, F16.add_assoc]

/-- Single `λ`-iteration of 3-bank `EvalHistoryRound(e, r, dst)` using `h_bk ≠ dst`. -/
def roundStep3 {m : Nat} (dst h_bk : Fin 3) (H_prev : Fin m → F16) (G : Fin m → MVPoly m)
    (st : Bank3 m) (lam : F16) : Bank3 m :=
  let st1 := scaleBank3 h_bk lam st
  let st2 := xorAddBank3 h_bk H_prev st1
  let st3 := xorAddBank3 dst (fun q => (G q).eval (st2 h_bk)) st2
  let st4 := xorAddBank3 h_bk H_prev st3
  scaleBank3 h_bk (F16.inv lam) st4

def runRound3 {m : Nat} (l : List F16) (dst h_bk : Fin 3) (H_prev : Fin m → F16)
    (G : Fin m → MVPoly m) (st : Bank3 m) : Bank3 m :=
  match l with
  | [] => st
  | lam :: rest => runRound3 rest dst h_bk H_prev G (roundStep3 dst h_bk H_prev G st lam)

def evalRound3 {m : Nat} (dst h_bk : Fin 3) (H_prev : Fin m → F16) (G : Fin m → MVPoly m)
    (st : Bank3 m) : Bank3 m :=
  runRound3 F16.units dst h_bk H_prev G st

private theorem runRound3_spec {m : Nat} (l : List F16) (hl : ∀ lam ∈ l, lam ≠ F16.zero)
    (dst h_bk : Fin 3) (hne : dst ≠ h_bk) (H_prev : Fin m → F16) (G : Fin m → MVPoly m)
    (st : Bank3 m) :
    (∀ q : Fin m,
      (runRound3 l dst h_bk H_prev G st) dst q =
        F16.add (st dst q)
          (F16.sumList l (fun lam =>
            (G q).eval (fun i => F16.add (H_prev i) (F16.mul lam (st h_bk i)))))) ∧
    (∀ (bk : Fin 3) (q : Fin m), bk ≠ dst →
      (runRound3 l dst h_bk H_prev G st) bk q = st bk q) := by
  induction l generalizing st with
  | nil =>
    exact ⟨fun q => by simp [runRound3, F16.sumList, F16.add_zero],
           fun _ _ _ => rfl⟩
  | cons lam rest ih =>
    have hlam : lam ≠ F16.zero := hl lam List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ≠ F16.zero := fun x hx => hl x (List.mem_cons_of_mem lam hx)
    let st' := roundStep3 dst h_bk H_prev G st lam
    have hst'_dst : ∀ q : Fin m, st' dst q =
        F16.add (st dst q)
          ((G q).eval (fun i => F16.add (H_prev i) (F16.mul lam (st h_bk i)))) := by
      intro q
      simp only [st', roundStep3, scaleBank3, xorAddBank3, hne, ↓reduceIte]
      congr 1; congr 1; funext i
      simp only [xorAddBank3, scaleBank3, ↓reduceIte]
      exact F16.add_comm _ _
    have hst'_other : ∀ (bk : Fin 3) (q : Fin m), bk ≠ dst → st' bk q = st bk q := by
      intro bk q hbd
      simp only [st', roundStep3, scaleBank3, xorAddBank3, hbd, ↓reduceIte]
      by_cases hbh : bk = h_bk
      · simp only [hbh, ↓reduceIte]
        rw [F16.add_assoc, F16.add_self, F16.add_zero, ← F16.mul_assoc,
            F16.inv_mul_cancel lam hlam, F16.one_mul]
      · simp [hbh]
    have hhbk : st' h_bk = st h_bk := by
      funext i; exact hst'_other h_bk i (fun h => hne h.symm)
    rcases ih hrest st' with ⟨ih_dst, ih_other⟩
    refine ⟨?_, ?_⟩
    · intro q
      simp only [runRound3]
      rw [ih_dst q, hst'_dst q, hhbk, F16.sumList, F16.forceF16_eq, F16.add_assoc]
    · intro bk q hbd
      simp only [runRound3]
      rw [ih_other bk q hbd, hst'_other bk q hbd]

/-- Single dirty bank (`Bank1 m`, Paper 10 Remark 4.4):
    clean scalar extraction and disjoint-slot round append. -/
def evalCleanScalar1 {m : Nat} (H : Fin m → F16) (P : MVPoly m) (D : Fin m → F16) :
    (Fin m → F16) × F16 :=
  let res := evalCleanScalar3 0 H P (fun _ => D)
  (res.1 0, res.2)

/-- Structural predicate: `P : MVPoly m` reads ONLY earlier slots (`isEarlier i = true`). -/
def MVPoly.UsesOnlyEarlier {m : Nat} (isEarlier : Fin m → Bool) : MVPoly m → Prop
  | .const _ => True
  | .var i   => isEarlier i = true
  | .add p q => p.UsesOnlyEarlier isEarlier ∧ q.UsesOnlyEarlier isEarlier
  | .mul p q => p.UsesOnlyEarlier isEarlier ∧ q.UsesOnlyEarlier isEarlier

private theorem MVPoly.eval_eq_of_earlier {m : Nat} {isEarlier : Fin m → Bool}
    {P : MVPoly m} (hP : P.UsesOnlyEarlier isEarlier) {x y : Fin m → F16}
    (hxy : ∀ i, isEarlier i = true → x i = y i) : P.eval x = P.eval y := by
  induction P with
  | const _ => rfl
  | var i => exact hxy i hP
  | add p q ihp ihq => simp [MVPoly.eval, ihp hP.1, ihq hP.2]
  | mul p q ihp ihq => simp [MVPoly.eval, ihp hP.1, ihq hP.2]

def disjointAppendStep1 {m : Nat} (isEarlier : Fin m → Bool) (H_prev : Fin m → F16)
    (G : Fin m → MVPoly m) (D : Fin m → F16) (lam : F16) : Fin m → F16 :=
  let d1 := fun i => if isEarlier i then F16.mul lam (D i) else D i
  let d2 := fun i => if isEarlier i then F16.add (d1 i) (H_prev i) else d1 i
  let d3 := fun i => if isEarlier i then d2 i else F16.add (d2 i) ((G i).eval d2)
  let d4 := fun i => if isEarlier i then F16.add (d3 i) (H_prev i) else d3 i
  fun i => if isEarlier i then F16.mul (F16.inv lam) (d4 i) else d4 i

def runDisjointAppend1 {m : Nat} (l : List F16) (isEarlier : Fin m → Bool)
    (H_prev : Fin m → F16) (G : Fin m → MVPoly m) (D : Fin m → F16) : Fin m → F16 :=
  match l with
  | [] => D
  | lam :: rest =>
    runDisjointAppend1 rest isEarlier H_prev G (disjointAppendStep1 isEarlier H_prev G D lam)

def evalDisjointAppend1 {m : Nat} (isEarlier : Fin m → Bool) (H_prev : Fin m → F16)
    (G : Fin m → MVPoly m) (D : Fin m → F16) : Fin m → F16 :=
  runDisjointAppend1 F16.units isEarlier H_prev G D

private theorem runDisjointAppend1_spec {m : Nat} (l : List F16)
    (hl : ∀ lam ∈ l, lam ≠ F16.zero) (isEarlier : Fin m → Bool)
    (H_prev : Fin m → F16) (G : Fin m → MVPoly m)
    (hG : ∀ q, isEarlier q = false → (G q).UsesOnlyEarlier isEarlier)
    (D : Fin m → F16) :
    (∀ q : Fin m, isEarlier q = true →
      runDisjointAppend1 l isEarlier H_prev G D q = D q) ∧
    (∀ q : Fin m, isEarlier q = false →
      runDisjointAppend1 l isEarlier H_prev G D q =
        F16.add (D q)
          (F16.sumList l (fun lam =>
            (G q).eval (fun i => F16.add (H_prev i) (F16.mul lam (D i)))))) := by
  induction l generalizing D with
  | nil =>
    exact ⟨fun _ _ => rfl, fun _ _ => by simp [runDisjointAppend1, F16.sumList, F16.add_zero]⟩
  | cons lam rest ih =>
    have hlam : lam ≠ F16.zero := hl lam List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ≠ F16.zero := fun x hx => hl x (List.mem_cons_of_mem lam hx)
    let D' := disjointAppendStep1 isEarlier H_prev G D lam
    have hD'_ear : ∀ i, isEarlier i = true → D' i = D i := by
      intro i hi
      simp only [D', disjointAppendStep1, hi, ↓reduceIte]
      rw [F16.add_assoc, F16.add_self, F16.add_zero, ← F16.mul_assoc,
          F16.inv_mul_cancel lam hlam, F16.one_mul]
    have hD'_tgt : ∀ q, isEarlier q = false →
        D' q = F16.add (D q)
          ((G q).eval (fun i => F16.add (H_prev i) (F16.mul lam (D i)))) := by
      intro q hq
      simp only [D', disjointAppendStep1, hq, Bool.false_eq_true, ↓reduceIte]
      congr 1
      apply MVPoly.eval_eq_of_earlier (hG q hq)
      intro i hi
      simp [hi, F16.add_comm]
    rcases ih hrest D' with ⟨ih_ear, ih_tgt⟩
    refine ⟨fun q hq => by simp only [runDisjointAppend1]; rw [ih_ear q hq, hD'_ear q hq], ?_⟩
    intro q hq
    simp only [runDisjointAppend1]
    rw [ih_tgt q hq, hD'_tgt q hq, F16.sumList, F16.forceF16_eq, F16.add_assoc]
    congr 1; congr 1
    apply F16.sumList_congr
    intro x _
    apply MVPoly.eval_eq_of_earlier (hG q hq)
    intro i hi
    rw [hD'_ear i hi]

/-- Composed 3-bank `EvalHistoryRound` step (Paper 10 Section 4):
    inside EVERY `λ`-iteration while `dst` holds partial sums and `h_bk` holds
    `H_prev + λ·D_h`, actively invokes inner `evalCleanScalar3` on the 3rd bank
    `tmp` (scrambling & restoring `tmp` across all 15 units of `F_16^×`) to
    extract clean scalar `s_clean = P_scalar(H_earlier)` and feed it into `G s_clean`! -/
def roundStep3WithScalar {m : Nat} (dst h_bk tmp : Fin 3)
    (H_prev H_earlier : Fin m → F16) (P_scalar : MVPoly m) (G : F16 → Fin m → MVPoly m)
    (st : Bank3 m) (lam : F16) : Bank3 m :=
  let st1 := scaleBank3 h_bk lam st
  let st2 := xorAddBank3 h_bk H_prev st1
  let inner := evalCleanScalar3 tmp H_earlier P_scalar st2
  let st3 := inner.1
  let s_clean := inner.2
  let st4 := xorAddBank3 dst (fun q => (G s_clean q).eval (st3 h_bk)) st3
  let st5 := xorAddBank3 h_bk H_prev st4
  scaleBank3 h_bk (F16.inv lam) st5

def runRound3WithScalar {m : Nat} (l : List F16) (dst h_bk tmp : Fin 3)
    (H_prev H_earlier : Fin m → F16) (P_scalar : MVPoly m) (G : F16 → Fin m → MVPoly m)
    (st : Bank3 m) : Bank3 m :=
  match l with
  | [] => st
  | lam :: rest =>
    runRound3WithScalar rest dst h_bk tmp H_prev H_earlier P_scalar G
      (roundStep3WithScalar dst h_bk tmp H_prev H_earlier P_scalar G st lam)

def evalRound3WithScalar {m : Nat} (dst h_bk tmp : Fin 3)
    (H_prev H_earlier : Fin m → F16) (P_scalar : MVPoly m) (G : F16 → Fin m → MVPoly m)
    (st : Bank3 m) : Bank3 m :=
  runRound3WithScalar F16.units dst h_bk tmp H_prev H_earlier P_scalar G st

private theorem roundStep3WithScalar_eq {m : Nat} (dst h_bk tmp : Fin 3)
    (H_prev H_earlier : Fin m → F16) (P_scalar : MVPoly m) (hP : P_scalar.deg ≤ 14)
    (G : F16 → Fin m → MVPoly m) (st : Bank3 m) (lam : F16) :
    roundStep3WithScalar dst h_bk tmp H_prev H_earlier P_scalar G st lam =
      roundStep3 dst h_bk H_prev (G (P_scalar.eval H_earlier)) st lam := by
  have hunits : ∀ x ∈ F16.units, x ≠ F16.zero := fun x h => (F16.mem_units_iff x).mp h
  simp only [roundStep3WithScalar, roundStep3]
  rcases runCleanScalar3_spec F16.units hunits tmp H_earlier P_scalar
    (xorAddBank3 h_bk H_prev (scaleBank3 h_bk lam st)) F16.zero with ⟨h1, h2⟩
  have he1 : (evalCleanScalar3 tmp H_earlier P_scalar
      (xorAddBank3 h_bk H_prev (scaleBank3 h_bk lam st))).1 =
      xorAddBank3 h_bk H_prev (scaleBank3 h_bk lam st) := h1
  have he2 : (evalCleanScalar3 tmp H_earlier P_scalar
      (xorAddBank3 h_bk H_prev (scaleBank3 h_bk lam st))).2 =
      P_scalar.eval H_earlier := by
    rw [evalCleanScalar3, h2, F16.zero_add, mvpoly_catalytic_extract P_scalar hP H_earlier]
  rw [he1, he2]

/-- Composed 1-bank round step (Paper 10 Remark 4.4):
    inside EVERY `λ`-iteration while `!isEarlier` holds intermediate partial sums
    and `isEarlier` holds `H_prev + λ·D_0`, actively interleaves an inner full-bank
    `evalCleanScalar1` over ALL `m` slots of the single bank, then feeds the extracted
    clean scalar `s_clean` into `G s_clean`. After the `λ`-loop finishes,
    `evalDisjointRound1Full` performs the final unscaled `Add(e, r-1)` prefix install
    on `isEarlier` slots! -/
def disjointRoundStep1WithScalar {m : Nat} (isEarlier : Fin m → Bool)
    (H_prev H_earlier : Fin m → F16) (P_scalar : MVPoly m) (G : F16 → Fin m → MVPoly m)
    (D : Fin m → F16) (lam : F16) : Fin m → F16 :=
  let d1 := fun i => if isEarlier i then F16.mul lam (D i) else D i
  let d2 := fun i => if isEarlier i then F16.add (d1 i) (H_prev i) else d1 i
  let inner := evalCleanScalar1 H_earlier P_scalar d2
  let d3 := inner.1
  let s_clean := inner.2
  let d4 := fun i => if isEarlier i then d3 i else F16.add (d3 i) ((G s_clean i).eval d3)
  let d5 := fun i => if isEarlier i then F16.add (d4 i) (H_prev i) else d4 i
  fun i => if isEarlier i then F16.mul (F16.inv lam) (d5 i) else d5 i

def runDisjointRound1WithScalar {m : Nat} (l : List F16) (isEarlier : Fin m → Bool)
    (H_prev H_earlier : Fin m → F16) (P_scalar : MVPoly m) (G : F16 → Fin m → MVPoly m)
    (D : Fin m → F16) : Fin m → F16 :=
  match l with
  | [] => D
  | lam :: rest =>
    runDisjointRound1WithScalar rest isEarlier H_prev H_earlier P_scalar G
      (disjointRoundStep1WithScalar isEarlier H_prev H_earlier P_scalar G D lam)

/-- Full 1-bank round `Add(e, r)` = interleaved inner-scalar `λ`-loop + final unscaled
    `Add(e, r-1)` install of `H_prev` on `isEarlier` slots (Paper 10 Remark 4.4). -/
def evalDisjointRound1Full {m : Nat} (isEarlier : Fin m → Bool)
    (H_prev H_earlier : Fin m → F16) (P_scalar : MVPoly m) (G : F16 → Fin m → MVPoly m)
    (D : Fin m → F16) : Fin m → F16 :=
  let dLoop := runDisjointRound1WithScalar F16.units isEarlier H_prev H_earlier P_scalar G D
  fun i => if isEarlier i then F16.add (dLoop i) (H_prev i) else dLoop i

private theorem disjointRoundStep1WithScalar_eq {m : Nat} (isEarlier : Fin m → Bool)
    (H_prev H_earlier : Fin m → F16) (P_scalar : MVPoly m) (hP : P_scalar.deg ≤ 14)
    (G : F16 → Fin m → MVPoly m) (D : Fin m → F16) (lam : F16) :
    disjointRoundStep1WithScalar isEarlier H_prev H_earlier P_scalar G D lam =
      disjointAppendStep1 isEarlier H_prev (G (P_scalar.eval H_earlier)) D lam := by
  have hunits : ∀ x ∈ F16.units, x ≠ F16.zero := fun x h => (F16.mem_units_iff x).mp h
  simp only [disjointRoundStep1WithScalar, disjointAppendStep1]
  let d2 := fun i => if isEarlier i then F16.add (if isEarlier i then F16.mul lam (D i) else D i) (H_prev i)
                     else if isEarlier i then F16.mul lam (D i) else D i
  rcases runCleanScalar3_spec F16.units hunits 0 H_earlier P_scalar (fun _ => d2) F16.zero with ⟨h1, h2⟩
  have he1 : (evalCleanScalar1 H_earlier P_scalar d2).1 = d2 := by
    simp only [evalCleanScalar1, evalCleanScalar3, h1]
  have he2 : (evalCleanScalar1 H_earlier P_scalar d2).2 = P_scalar.eval H_earlier := by
    simp only [evalCleanScalar1, evalCleanScalar3, h2, F16.zero_add]
    exact mvpoly_catalytic_extract P_scalar hP H_earlier d2
  change (let inner := evalCleanScalar1 H_earlier P_scalar d2; _) = _
  rw [he1, he2]

/-- **Flagship Theorem 2 (`thm_three_bank_restoration`):**
    Exact bit-for-bit bank restoration and clean extraction for BOTH the composed
    3-bank (Paper 10 Thm 1.3: `EvalCleanScalar` + nested `EvalHistoryRound` actively
    scrambling/restoring the 3rd bank `tmp`) and composed 1-bank (Paper 10
    Paper 10 Remark 4.4: single-bank scalar extraction + interleaved inner-scalar
    disjoint-slot append + post-loop unscaled `H_prev` prefix install) over `F_16`,
    for arbitrary dirty bank contents `st` / `D` and every polynomial of degree `≤ 14`. -/
theorem thm_three_bank_restoration {m : Nat} :
    -- (1) 3-bank clean scalar extraction restores ALL 3 banks & recovers P(H)
    (∀ (tmp : Fin 3) (H : Fin m → F16) (P : MVPoly m), P.deg ≤ 14 →
      ∀ (st : Bank3 m),
        (evalCleanScalar3 tmp H P st).1 = st ∧
        (evalCleanScalar3 tmp H P st).2 = P.eval H) ∧
    -- (2) Composed 3-bank round-update with active inner `evalCleanScalar3` on 3rd bank `tmp`:
    --     XOR-adds `G(P_scalar(H_earlier))(H_prev)` into `dst` & restores BOTH `h_bk` and `tmp`!
    (∀ (dst h_bk tmp : Fin 3), dst ≠ h_bk → dst ≠ tmp → h_bk ≠ tmp →
      ∀ (H_prev H_earlier : Fin m → F16) (P_scalar : MVPoly m) (G : F16 → Fin m → MVPoly m),
        P_scalar.deg ≤ 14 → (∀ s q, (G s q).deg ≤ 14) →
      ∀ (st : Bank3 m),
        (∀ q, evalRound3WithScalar dst h_bk tmp H_prev H_earlier P_scalar G st dst q =
          F16.add (st dst q) ((G (P_scalar.eval H_earlier) q).eval H_prev)) ∧
        (∀ bk q, bk ≠ dst →
          evalRound3WithScalar dst h_bk tmp H_prev H_earlier P_scalar G st bk q = st bk q)) ∧
    -- (3) 1-bank scalar extraction (Paper 10 Remark 4.4)
    (∀ (H : Fin m → F16) (P : MVPoly m), P.deg ≤ 14 →
      ∀ (D : Fin m → F16),
        (evalCleanScalar1 H P D).1 = D ∧ (evalCleanScalar1 H P D).2 = P.eval H) ∧
    -- (4) Composed 1-bank round with interleaved full-bank `evalCleanScalar1` over partially
    --     accumulated bank + post-loop unscaled `H_prev` install (Paper 10 Remark 4.4)
    (∀ (isEarlier : Fin m → Bool) (H_prev H_earlier : Fin m → F16)
      (P_scalar : MVPoly m) (G : F16 → Fin m → MVPoly m),
      P_scalar.deg ≤ 14 →
      (∀ s q, isEarlier q = false → (G s q).UsesOnlyEarlier isEarlier ∧ (G s q).deg ≤ 14) →
      ∀ (D : Fin m → F16),
        (∀ q, isEarlier q = true →
          runDisjointRound1WithScalar F16.units isEarlier H_prev H_earlier P_scalar G D q = D q) ∧
        (∀ q, isEarlier q = false →
          runDisjointRound1WithScalar F16.units isEarlier H_prev H_earlier P_scalar G D q =
            F16.add (D q) ((G (P_scalar.eval H_earlier) q).eval H_prev)) ∧
        (∀ q, evalDisjointRound1Full isEarlier H_prev H_earlier P_scalar G D q =
          if isEarlier q then F16.add (D q) (H_prev q)
          else F16.add (D q) ((G (P_scalar.eval H_earlier) q).eval H_prev))) := by
  have hunits : ∀ lam ∈ F16.units, lam ≠ F16.zero := fun lam h => (F16.mem_units_iff lam).mp h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro tmp H P hdeg st
    rcases runCleanScalar3_spec F16.units hunits tmp H P st F16.zero with ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [evalCleanScalar3, h2, F16.zero_add, mvpoly_catalytic_extract P hdeg H (st tmp)]
  · intro dst h_bk tmp hne _ _ H_prev H_earlier P_scalar G hP hG st
    have hrun : ∀ (l : List F16) (s : Bank3 m),
        runRound3WithScalar l dst h_bk tmp H_prev H_earlier P_scalar G s =
        runRound3 l dst h_bk H_prev (G (P_scalar.eval H_earlier)) s := by
      intro l
      induction l with
      | nil => intro s; rfl
      | cons lam rest ih =>
        intro s
        simp only [runRound3WithScalar, runRound3,
          roundStep3WithScalar_eq dst h_bk tmp H_prev H_earlier P_scalar hP G s lam]
        exact ih _
    rw [evalRound3WithScalar, hrun F16.units st]
    rcases runRound3_spec F16.units hunits dst h_bk hne H_prev
      (G (P_scalar.eval H_earlier)) st with ⟨h1, h2⟩
    refine ⟨fun q => ?_, h2⟩
    rw [h1 q, mvpoly_catalytic_extract _ (hG _ q) H_prev (st h_bk)]
  · intro H P hdeg D
    rcases runCleanScalar3_spec F16.units hunits 0 H P (fun _ => D) F16.zero with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simp only [evalCleanScalar1, evalCleanScalar3, h1]
    · simp only [evalCleanScalar1, evalCleanScalar3, h2, F16.zero_add]
      exact mvpoly_catalytic_extract P hdeg H D
  · intro isEarlier H_prev H_earlier P_scalar G hP hG D
    have hrun : ∀ (l : List F16) (d : Fin m → F16),
        runDisjointRound1WithScalar l isEarlier H_prev H_earlier P_scalar G d =
        runDisjointAppend1 l isEarlier H_prev (G (P_scalar.eval H_earlier)) d := by
      intro l
      induction l with
      | nil => intro d; rfl
      | cons lam rest ih =>
        intro d
        simp only [runDisjointRound1WithScalar, runDisjointAppend1,
          disjointRoundStep1WithScalar_eq isEarlier H_prev H_earlier P_scalar hP G d lam]
        exact ih _
    rcases runDisjointAppend1_spec F16.units hunits isEarlier H_prev
      (G (P_scalar.eval H_earlier)) (fun q hq => (hG _ q hq).1) D with ⟨h1, h2⟩
    have hLoopE : ∀ q, isEarlier q = true →
        runDisjointRound1WithScalar F16.units isEarlier H_prev H_earlier P_scalar G D q = D q := by
      intro q hq; rw [hrun]; exact h1 q hq
    have hLoopT : ∀ q, isEarlier q = false →
        runDisjointRound1WithScalar F16.units isEarlier H_prev H_earlier P_scalar G D q =
          F16.add (D q) ((G (P_scalar.eval H_earlier) q).eval H_prev) := by
      intro q hq
      rw [hrun, h2 q hq, mvpoly_catalytic_extract _ (hG _ q hq).2 H_prev D]
    refine ⟨hLoopE, hLoopT, ?_⟩
    intro q
    simp only [evalDisjointRound1Full]
    cases hq : isEarlier q
    · simp [hLoopT q hq]
    · simp [hLoopE q hq]

/-- **Flagship Theorem 3 (`thm_sparse_epoch_degree_bound`):**
    Exact sparse-epoch polynomial-degree safety inequality over `F_{2^{2w}}`:
    For ALL `K : Nat`, `B ≥ 1`, `w ≥ 1` with `2 * (K + 2) * B ≤ 2 ^ w` and `m ≤ B`:
      (1) `K * m * (2 ^ w - 1) + 1 < 2 ^ (2 * w) - 1` (3-bank sparse-epoch round-update degree), AND
      (2) `(K + 1) * m * (2 ^ w - 1) < 2 ^ (2 * w) - 1` (1-bank / separator-epoch degree bound). -/
theorem thm_sparse_epoch_degree_bound (K B w m : Nat)
    (hB : 1 ≤ B) (hw : 1 ≤ w)
    (hQ : 2 * (K + 2) * B ≤ 2 ^ w) (hm : m ≤ B) :
    K * m * (2 ^ w - 1) + 1 < 2 ^ (2 * w) - 1 ∧
    (K + 1) * m * (2 ^ w - 1) < 2 ^ (2 * w) - 1 := by
  let Q := 2 ^ w
  have hQ_ge2 : 2 ≤ Q := by
    have h1 : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
    simpa [Q] using h1
  have hQ2 : 2 ^ (2 * w) = Q * Q := by
    rw [Nat.two_mul, Nat.pow_add]
  have hfact : (Q + 1) * (Q - 1) = Q * Q - 1 := by
    have hQ1 : 1 ≤ Q := by omega
    have h1 : (Q + 1) * (Q - 1) + 1 = Q * Q := by
      calc (Q + 1) * (Q - 1) + 1
          = Q * (Q - 1) + (Q - 1) + 1 := by rw [Nat.add_mul, Nat.one_mul]
        _ = Q * (Q - 1) + Q := by omega
        _ = Q * ((Q - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = Q * Q := by rw [Nat.sub_add_cancel hQ1]
    omega
  have hKB : K * B + B < Q := by
    have h2 : 2 * (K + 2) * B = 2 * (K * B) + 4 * B := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    have hQ' : 2 * (K + 2) * B ≤ Q := hQ
    omega
  have hKm1 : K * m + 1 < Q + 1 := by
    have hKm : K * m ≤ K * B := Nat.mul_le_mul_left K hm
    omega
  have hK1m : (K + 1) * m < Q + 1 := by
    have h1 : (K + 1) * m ≤ (K + 1) * B := Nat.mul_le_mul_left (K + 1) hm
    have h2 : (K + 1) * B = K * B + B := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hQm1_pos : 0 < Q - 1 := by omega
  constructor
  · change K * m * (Q - 1) + 1 < 2 ^ (2 * w) - 1
    rw [hQ2, ← hfact]
    have hstep1 : K * m * (Q - 1) + 1 ≤ (K * m + 1) * (Q - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hstep2 : (K * m + 1) * (Q - 1) < (Q + 1) * (Q - 1) :=
      Nat.mul_lt_mul_of_pos_right hKm1 hQm1_pos
    omega
  · change (K + 1) * m * (Q - 1) < 2 ^ (2 * w) - 1
    rw [hQ2, ← hfact]
    exact Nat.mul_lt_mul_of_pos_right hK1m hQm1_pos

-- ============================================================================
-- Section 2: Exact Directed-Boundary `D(v)` 5-Vertex Witness & Fix
--            (Paper 10 Example 2.2)
-- ============================================================================

/-- The 5-vertex planar DAG (`0->2, 1->3, 2->3, 2->4, 3->4`, Paper 10 Ex. 2.2). -/
def edge5 (u v : Fin 5) : Bool :=
  (u.val == 0 && v.val == 2) ||
  (u.val == 1 && v.val == 3) ||
  (u.val == 2 && v.val == 3) ||
  (u.val == 2 && v.val == 4) ||
  (u.val == 3 && v.val == 4)

def undirEdge5 (u v : Fin 5) : Bool := edge5 u v || edge5 v u

/-- Boundary `∂ = {0, 1, 3, 4}` and single interior region `R = {2}` (Paper 10 Example 2.2). -/
def isBdy5 (v : Fin 5) : Bool := v.val != 2

/-- Positive-length directed path `u ~> v` whose ALL internal vertices are interior (`!isBdy5`). -/
def hasIntPathStep : Nat → Fin 5 → Fin 5 → Bool
  | 0, u, v => edge5 u v
  | k + 1, u, v =>
    edge5 u v ||
    (List.finRange 5).any (fun w => !isBdy5 w && edge5 u w && hasIntPathStep k w v)

def hasIntPath (u v : Fin 5) : Bool := hasIntPathStep 5 u v

/-- Graph-theoretic interior ancestor set `Anc_int(v)`. -/
def inIntAnc5 (v u : Fin 5) : Bool := !isBdy5 u && hasIntPath u v

/-- Naive undirected boundary of `Anc_int(v)`: vertices outside `Anc_int(v)` adjacent
    by any undirected edge to a vertex in `Anc_int(v)`. -/
def inNaiveUndirBdy5 (v u : Fin 5) : Bool :=
  !inIntAnc5 v u && (List.finRange 5).any (fun w => inIntAnc5 v w && undirEdge5 u w)

/-- Repaired directed incoming boundary `D(v)`: boundary vertices `u ∈ ∂` admitting a
    positive-length interior-only directed path `u ~> v` (including length-1 edges). -/
def inDirectedBdy5 (v u : Fin 5) : Bool := isBdy5 u && hasIntPath u v

/-- Exact Boolean circuit evaluation on the 5-vertex DAG for arbitrary gate functions
    `(g2, g3, g4)` and Boolean inputs `(x0, x1)` on `(0, 1)`. -/
def evalDag5 (g2 : Bool → Bool) (g3 g4 : Bool → Bool → Bool) (x0 x1 : Bool) : Fin 5 → Bool
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1
  | ⟨2, _⟩ => g2 x0
  | ⟨3, _⟩ => g3 x1 (g2 x0)
  | ⟨4, _⟩ => g4 (g2 x0) (g3 x1 (g2 x0))

/-- **Flagship Theorem 4 (`thm_five_vertex_directed_boundary`):**
    Formal verification of the 5-vertex planar DAG (`0->2, 1->3, 2->3, 2->4, 3->4`)
    with boundary `∂ = {0, 1, 3, 4}` and interior region `R = {2}` (Paper 10 Example 2.2):
      (1) Acyclicity (`u -> v` implies `u < v`) and `Anc_int(3) = {2}`.
      (2) Naive undirected boundary of `Anc_int(3)` is `{0, 3, 4}` -- missing incoming
          boundary vertex `1` while spuriously including target `3` and future vertex `4`.
      (3) Input-dependent collision witness: NO function of the earlier vertices in the
          naive undirected boundary `{u < 3 | u ∈ ∂_undir(Anc_int(3))} = {0}` determines
          `val(3)` (e.g. `g2 = id, g3 = xor` collides on `(false, false)` vs `(false, true)`).
      (4) Directed incoming boundary `D(3) = {0, 1}` uniquely determines `val(3)` across
          ALL `2^2 = 4` Boolean input assignments and ALL gate functions `(g2, g3, g4)`. -/
theorem thm_five_vertex_directed_boundary :
    (∀ u v : Fin 5, edge5 u v = true → u.val < v.val) ∧
    (∀ u : Fin 5, inIntAnc5 3 u = true ↔ u = 2) ∧
    (∀ u : Fin 5, inNaiveUndirBdy5 3 u = true ↔ (u = 0 ∨ u = 3 ∨ u = 4)) ∧
    (inNaiveUndirBdy5 3 1 = false ∧ inNaiveUndirBdy5 3 3 = true ∧ inNaiveUndirBdy5 3 4 = true) ∧
    (∃ (g2 : Bool → Bool) (g3 g4 : Bool → Bool → Bool) (x0 x1 x0' x1' : Bool),
      (∀ u : Fin 5, u.val < 3 → inNaiveUndirBdy5 3 u = true →
        evalDag5 g2 g3 g4 x0 x1 u = evalDag5 g2 g3 g4 x0' x1' u) ∧
      evalDag5 g2 g3 g4 x0 x1 3 ≠ evalDag5 g2 g3 g4 x0' x1' 3) ∧
    (∀ u : Fin 5, inDirectedBdy5 3 u = true ↔ (u = 0 ∨ u = 1)) ∧
    (∀ (g2 : Bool → Bool) (g3 g4 : Bool → Bool → Bool) (x0 x1 x0' x1' : Bool),
      (∀ u : Fin 5, inDirectedBdy5 3 u = true →
        evalDag5 g2 g3 g4 x0 x1 u = evalDag5 g2 g3 g4 x0' x1' u) →
      evalDag5 g2 g3 g4 x0 x1 3 = evalDag5 g2 g3 g4 x0' x1' 3) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, ?_⟩
  · refine ⟨id, xor, and, false, false, false, true, ?_, by decide⟩
    intro u hu hnb
    have hu0 : u = 0 := by
      revert u hu hnb; decide
    subst hu0
    rfl
  · intro g2 g3 g4 x0 x1 x0' x1' hagree
    have h0 : x0 = x0' := hagree 0 (by decide)
    have h1 : x1 = x1' := hagree 1 (by decide)
    subst h0; subst h1; rfl

-- ============================================================================
-- Section 3: Exact `FL` Planar Fan-Out ≤ 2 Arc-Splitting Size & Degree Bounds
--            (Paper 10 Lemma 3.1, `thm_planar_fanout_size_degree`)
-- ============================================================================

/-- Cyclic dart around a vertex in a combinatorial planar embedding `rot_G(v)`. -/
inductive Dart (α : Type) where
  | inDart  : α → Dart α
  | outDart : α → Dart α

def inCount {α : Type} : List (Dart α) → Nat
  | [] => 0
  | .inDart _ :: rest => 1 + inCount rest
  | .outDart _ :: rest => inCount rest

def inSources {α : Type} : List (Dart α) → List α
  | [] => []
  | .inDart x :: rest => x :: inSources rest
  | .outDart _ :: rest => inSources rest

theorem inSources_length {α : Type} (l : List (Dart α)) :
    (inSources l).length = inCount l := by
  induction l with
  | nil => rfl
  | cons d rest ih => cases d <;> simp [inSources, inCount, ih]; omega

def outTargets {α : Type} : List (Dart α) → List α
  | [] => []
  | .inDart _ :: rest => outTargets rest
  | .outDart y :: rest => y :: outTargets rest

/-- Collect leading outgoing darts before the first incoming dart. -/
def splitBeforeIn {α : Type} : List (Dart α) → List α × Option (List (Dart α))
  | [] => ([], none)
  | .inDart _ :: rest => ([], some rest)
  | .outDart y :: rest =>
    let p := splitBeforeIn rest
    (y :: p.1, p.2)

/-- Partition the clockwise cyclic outgoing darts around a fan-in-`≤ 2` gate into
    at most 2 contiguous cyclic arcs `(A0, A1)`. -/
def splitCyclicArcs {α : Type} (rot : List (Dart α)) : List α × List α :=
  match splitBeforeIn rot with
  | (p0, none) => (p0, [])
  | (p0, some r1) =>
    match splitBeforeIn r1 with
    | (p1, none) => (p1 ++ p0, [])
    | (p1, some r2) => (p1, outTargets r2 ++ p0)

private theorem splitBeforeIn_none {α : Type} (l : List (Dart α)) (p0 : List α)
    (h : splitBeforeIn l = (p0, none)) :
    inCount l = 0 ∧ outTargets l = p0 := by
  induction l generalizing p0 with
  | nil =>
    simp [splitBeforeIn] at h; subst h; exact ⟨rfl, rfl⟩
  | cons d rest ih =>
    cases d with
    | inDart x => simp [splitBeforeIn] at h
    | outDart y =>
      simp only [splitBeforeIn] at h
      cases hs : splitBeforeIn rest with
      | mk q o =>
        rw [hs] at h
        cases o with
        | none =>
          have hq : y :: q = p0 := by injection h
          subst hq
          rcases ih q hs with ⟨hi, ho⟩
          exact ⟨hi, by simp [outTargets, ho]⟩
        | some _ => cases h

private theorem splitBeforeIn_some {α : Type} (l : List (Dart α)) (p0 : List α) (r : List (Dart α))
    (h : splitBeforeIn l = (p0, some r)) :
    inCount l = 1 + inCount r ∧ outTargets l = p0 ++ outTargets r := by
  induction l generalizing p0 r with
  | nil => simp [splitBeforeIn] at h
  | cons d rest ih =>
    cases d with
    | inDart x =>
      simp only [splitBeforeIn] at h
      have hp : p0 = [] := by injection h with h1 _; exact h1.symm
      have hr : r = rest := by injection h with _ h2; injection h2 with h2'; exact h2'.symm
      subst hp; subst hr
      exact ⟨rfl, rfl⟩
    | outDart y =>
      simp only [splitBeforeIn] at h
      cases hs : splitBeforeIn rest with
      | mk q o =>
        rw [hs] at h
        cases o with
        | none => cases h
        | some r' =>
          have hp : y :: q = p0 := by injection h
          have hr : r' = r := by injection h with _ h2; injection h2
          subst hp; subst hr
          rcases ih q r' hs with ⟨hi, ho⟩
          exact ⟨hi, by simp [outTargets, ho]⟩

/-- For ANY cyclic rotation list `rot` with `inCount rot ≤ 2`, `splitCyclicArcs rot`
    yields two contiguous cyclic arcs `(A0, A1)` (with no unsplit incoming darts
    remaining) whose concatenation is an exact cyclic rotation of `outTargets rot`
    (hence `|A0| + |A1| = |outTargets rot|`). -/
theorem splitCyclicArcs_spec {α : Type} (rot : List (Dart α)) (hin : inCount rot ≤ 2) :
    (∃ pre suf : List α, outTargets rot = pre ++ suf ∧
      (splitCyclicArcs rot).1 ++ (splitCyclicArcs rot).2 = suf ++ pre) ∧
    (splitCyclicArcs rot).1.length + (splitCyclicArcs rot).2.length = (outTargets rot).length ∧
    (∀ p0 r1 p1 r2, splitBeforeIn rot = (p0, some r1) → splitBeforeIn r1 = (p1, some r2) →
      inCount r2 = 0) := by
  have hcont : ∀ p0 r1 p1 r2, splitBeforeIn rot = (p0, some r1) →
      splitBeforeIn r1 = (p1, some r2) → inCount r2 = 0 := by
    intro p0 r1 p1 r2 h1 h2
    have hi1 := (splitBeforeIn_some rot p0 r1 h1).1
    have hi2 := (splitBeforeIn_some r1 p1 r2 h2).1
    omega
  refine ⟨?_, ?_, hcont⟩
  · cases h1 : splitBeforeIn rot with
    | mk p0 o1 =>
      cases o1 with
      | none =>
        rcases splitBeforeIn_none rot p0 h1 with ⟨_, ho⟩
        simp only [splitCyclicArcs, h1, List.append_nil]
        exact ⟨[], p0, by simp [ho], by simp⟩
      | some r1 =>
        rcases splitBeforeIn_some rot p0 r1 h1 with ⟨_, ho1⟩
        cases h2 : splitBeforeIn r1 with
        | mk p1 o2 =>
          cases o2 with
          | none =>
            rcases splitBeforeIn_none r1 p1 h2 with ⟨_, ho2⟩
            simp only [splitCyclicArcs, h1, h2, List.append_nil]
            exact ⟨p0, p1, by rw [ho1, ho2], rfl⟩
          | some r2 =>
            rcases splitBeforeIn_some r1 p1 r2 h2 with ⟨_, ho2⟩
            simp only [splitCyclicArcs, h1, h2]
            exact ⟨p0, p1 ++ outTargets r2, by rw [ho1, ho2], by rw [List.append_assoc]⟩
  · cases h1 : splitBeforeIn rot with
    | mk p0 o1 =>
      cases o1 with
      | none =>
        rcases splitBeforeIn_none rot p0 h1 with ⟨_, ho⟩
        simp only [splitCyclicArcs, h1, List.length_nil, Nat.add_zero, ho]
      | some r1 =>
        rcases splitBeforeIn_some rot p0 r1 h1 with ⟨_, ho1⟩
        cases h2 : splitBeforeIn r1 with
        | mk p1 o2 =>
          cases o2 with
          | none =>
            rcases splitBeforeIn_none r1 p1 h2 with ⟨_, ho2⟩
            simp only [splitCyclicArcs, h1, h2, List.length_nil, Nat.add_zero]
            rw [ho1, ho2, List.length_append, List.length_append, Nat.add_comm]
          | some r2 =>
            rcases splitBeforeIn_some r1 p1 r2 h2 with ⟨_, ho2⟩
            simp only [splitCyclicArcs, h1, h2]
            rw [ho1, ho2, List.length_append, List.length_append, List.length_append]
            omega

/-- Sum of a `Nat`-valued function over a list. -/
def sumNat {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + sumNat xs f

private theorem sumNat_add {α : Type} (l : List α) (f g : α → Nat) :
    sumNat l (fun x => f x + g x) = sumNat l f + sumNat l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumNat, ih]; omega

private theorem sumNat_const {α : Type} (l : List α) (c : Nat) :
    sumNat l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.succ_mul, Nat.add_comm]

private theorem sumNat_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumNat l f ≤ sumNat l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumNat]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem sumNat_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : sumNat l f = sumNat l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumNat]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem sumNat_indicator_fin (n : Nat) (target : Fin n) :
    sumNat (List.finRange n) (fun v => if target == v then 1 else 0) = 1 := by
  have hgen : ∀ (L : List (Fin n)), L.Nodup → target ∈ L →
      sumNat L (fun v => if target == v then 1 else 0) = 1 := by
    intro L
    induction L with
    | nil => intro _ hm; simp at hm
    | cons a as ih =>
      intro hnd hm
      rcases List.pairwise_cons.mp hnd with ⟨hnt, hnd'⟩
      simp only [sumNat]
      by_cases h : target = a
      · subst h
        have h0 : sumNat as (fun v => if target == v then 1 else 0) = 0 := by
          have hc := sumNat_congr as (fun v => if target == v then 1 else 0) (fun _ => 0)
            (fun v hv => by have hne : target ≠ v := hnt v hv; simp [hne])
          rw [hc, sumNat_const, Nat.mul_zero]
        rw [h0]; simp
      · have hm' : target ∈ as := by
          rcases List.mem_cons.mp hm with rfl | h'
          · exact absurd rfl h
          · exact h'
        have hb : (target == a) = false := beq_false_of_ne h
        rw [ih hnd' hm']; simp [hb]
  exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange target)

private theorem sumNat_single_fin (n : Nat) (target : Fin n) (f : Fin n → Nat)
    (hzero : ∀ v : Fin n, v ≠ target → f v = 0) :
    sumNat (List.finRange n) f = f target := by
  have hgen : ∀ (L : List (Fin n)), L.Nodup → target ∈ L → sumNat L f = f target := by
    intro L
    induction L with
    | nil => intro _ hm; simp at hm
    | cons a as ih =>
      intro hnd hm
      rcases List.pairwise_cons.mp hnd with ⟨hnt, hnd'⟩
      simp only [sumNat]
      by_cases h : a = target
      · subst h
        have h0 : sumNat as f = 0 := by
          have hc := sumNat_congr as f (fun _ => 0) (fun v hv => hzero v (fun eq => hnt v hv eq.symm))
          rw [hc, sumNat_const, Nat.mul_zero]
        omega
      · have hm' : target ∈ as := by
          rcases List.mem_cons.mp hm with rfl | h'
          · exact absurd rfl h
          · exact h'
        rw [hzero a h, ih hnd' hm', Nat.zero_add]
  exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange target)

private theorem sumNat_filter_fin {n : Nat} (xs : List (Fin n)) :
    sumNat (List.finRange n) (fun w => (xs.filter (fun u => u == w)).length) = xs.length := by
  induction xs with
  | nil =>
    have h0 : sumNat (List.finRange n) (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
    exact h0
  | cons a rest ih =>
    have hcongr : sumNat (List.finRange n) (fun w => ((a :: rest).filter (fun u => u == w)).length) =
        sumNat (List.finRange n) (fun w => (if a == w then 1 else 0) + (rest.filter (fun u => u == w)).length) := by
      apply sumNat_congr
      intro w _
      cases hb : (a == w) <;> simp [List.filter, hb, Nat.add_comm]
    rw [hcongr, sumNat_add, sumNat_indicator_fin, ih, List.length_cons]
    omega

private theorem filter_flatMap_length {α β : Type} (L : List α) (f : α → List β) (p : β → Bool) :
    ((L.flatMap f).filter p).length = sumNat L (fun x => ((f x).filter p).length) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, sumNat, ih]

private theorem flatMap_length {α β : Type} (L : List α) (f : α → List β) :
    (L.flatMap f).length = sumNat L (fun x => (f x).length) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, sumNat, ih]

/-- Polymorphic directed in-degree and out-degree counted directly on an explicit edge list. -/
def inDegG {α : Type} [BEq α] (E : List (α × α)) (v : α) : Nat :=
  (E.filter (fun e => e.2 == v)).length

def outDegG {α : Type} [BEq α] (E : List (α × α)) (v : α) : Nat :=
  (E.filter (fun e => e.1 == v)).length

def inDeg {n : Nat} (E : List (Fin n × Fin n)) (v : Fin n) : Nat := inDegG E v
def outDeg {n : Nat} (E : List (Fin n × Fin n)) (v : Fin n) : Nat := outDegG E v

private theorem inDegG_append {α : Type} [BEq α] (E1 E2 : List (α × α)) (u : α) :
    inDegG (E1 ++ E2) u = inDegG E1 u + inDegG E2 u := by
  simp [inDegG, List.filter_append, List.length_append]

private theorem outDegG_append {α : Type} [BEq α] (E1 E2 : List (α × α)) (u : α) :
    outDegG (E1 ++ E2) u = outDegG E1 u + outDegG E2 u := by
  simp [outDegG, List.filter_append, List.length_append]

theorem directed_handshaking {n : Nat} (E : List (Fin n × Fin n)) :
    sumNat (List.finRange n) (inDeg E) = E.length ∧
    sumNat (List.finRange n) (outDeg E) = E.length := by
  induction E with
  | nil =>
    have h0 : sumNat (List.finRange n) (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
    exact ⟨h0, h0⟩
  | cons e rest ih =>
    rcases ih with ⟨ihi, iho⟩
    have hstep : ∀ (proj : Fin n × Fin n → Fin n),
        sumNat (List.finRange n) (fun v => ((e :: rest).filter (fun x => proj x == v)).length) =
        1 + sumNat (List.finRange n) (fun v => (rest.filter (fun x => proj x == v)).length) := by
      intro proj
      have hcongr : sumNat (List.finRange n)
            (fun v => ((e :: rest).filter (fun x => proj x == v)).length) =
          sumNat (List.finRange n)
            (fun v => (if proj e == v then 1 else 0) + (rest.filter (fun x => proj x == v)).length) := by
        apply sumNat_congr
        intro v _
        cases hb : (proj e == v) <;> simp [List.filter, hb, Nat.add_comm]
      rw [hcongr, sumNat_add, sumNat_indicator_fin]
    constructor
    · change sumNat (List.finRange n) (fun v => ((e :: rest).filter (fun x => x.2 == v)).length) = rest.length + 1
      rw [hstep Prod.snd]
      change 1 + sumNat (List.finRange n) (inDeg rest) = rest.length + 1
      omega
    · change sumNat (List.finRange n) (fun v => ((e :: rest).filter (fun x => x.1 == v)).length) = rest.length + 1
      rw [hstep Prod.fst]
      change 1 + sumNat (List.finRange n) (outDeg rest) = rest.length + 1
      omega

private theorem outDegG_nil {α : Type} [BEq α] (u : α) : outDegG ([] : List (α × α)) u = 0 := rfl
private theorem inDegG_nil {α : Type} [BEq α] (u : α) : inDegG ([] : List (α × α)) u = 0 := rfl

private theorem outDegG_cons {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    (e : α × α) (E : List (α × α)) (u : α) :
    outDegG (e :: E) u = (if e.1 = u then 1 else 0) + outDegG E u := by
  simp only [outDegG, List.filter]
  by_cases h : e.1 = u
  · simp [h, Nat.add_comm]
  · have hb : (e.1 == u) = false := beq_false_of_ne h
    simp [h, hb]

private theorem inDegG_cons {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    (e : α × α) (E : List (α × α)) (u : α) :
    inDegG (e :: E) u = (if e.2 = u then 1 else 0) + inDegG E u := by
  simp only [inDegG, List.filter]
  by_cases h : e.2 = u
  · simp [h, Nat.add_comm]
  · have hb : (e.2 == u) = false := beq_false_of_ne h
    simp [h, hb]

private theorem filter_cons_eq {n : Nat} (a w : Fin n) (xs : List (Fin n)) :
    ((a :: xs).filter (fun y => y == w)).length =
    (if a = w then 1 else 0) + (xs.filter (fun y => y == w)).length := by
  simp only [List.filter]
  by_cases h : a = w
  · simp [h, Nat.add_comm]
  · have hb : (a == w) = false := beq_false_of_ne h
    simp [h, hb]

private theorem sumNat_edge_inDeg {n : Nat} (E : List (Fin n × Fin n)) (w : Fin n) :
    sumNat (List.finRange n) (fun v => (E.filter (fun e => e.1 == v && e.2 == w)).length) =
    inDeg E w := by
  induction E with
  | nil =>
    have h0 : sumNat (List.finRange n) (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
    exact h0
  | cons e rest ih =>
    have hcongr :
        sumNat (List.finRange n) (fun v => ((e :: rest).filter (fun x => x.1 == v && x.2 == w)).length) =
        sumNat (List.finRange n)
          (fun v => (if e.1 == v && e.2 == w then 1 else 0) +
                    (rest.filter (fun x => x.1 == v && x.2 == w)).length) := by
      apply sumNat_congr
      intro v _
      cases hb : (e.1 == v && e.2 == w) <;> simp [List.filter, hb, Nat.add_comm]
    rw [hcongr, sumNat_add, ih]
    change _ + inDegG rest w = inDegG (e :: rest) w
    rw [inDegG_cons]
    by_cases hw : e.2 = w
    · have hwb : (e.2 == w) = true := beq_iff_eq.mpr hw
      have h1 : sumNat (List.finRange n) (fun v => if e.1 == v && e.2 == w then 1 else 0) = 1 := by
        have hc := sumNat_congr (List.finRange n)
          (fun v => if e.1 == v && e.2 == w then 1 else 0)
          (fun v => if e.1 == v then 1 else 0) (fun v _ => by rw [hwb]; simp)
        rw [hc]; exact sumNat_indicator_fin n e.1
      rw [h1]; simp [hw]
    · have hwb : (e.2 == w) = false := beq_false_of_ne hw
      have h0 : sumNat (List.finRange n) (fun v => if e.1 == v && e.2 == w then 1 else 0) = 0 := by
        have hc := sumNat_congr (List.finRange n)
          (fun v => if e.1 == v && e.2 == w then 1 else 0) (fun _ => 0)
          (fun v _ => by rw [hwb]; simp)
        rw [hc, sumNat_const, Nat.mul_zero]
      rw [h0]; simp [hw]

/-- Explicit vertices of the expanded graph `G'`: `(v, 0)` is gate `v_G` and
    `(v, 1), ..., (v, k_v)` are `v`'s unary `BUF` copy vertices. -/
abbrev ExpVert (n : Nat) := Fin n × Nat

/-- Explicit internal + external directed edge list of a `BUF` chain starting at `(v, s)`
    and emitting an outgoing cyclic arc `xs` of length `≥ 2` to external gates `(y, 0)`. -/
def chainEdges {n : Nat} (v : Fin n) (s : Nat) : List (Fin n) → List (ExpVert n × ExpVert n)
  | [] => []
  | [_] => []
  | [y0, y1] => [((v, s), (y0, 0)), ((v, s), (y1, 0))]
  | y :: y1 :: y2 :: rest =>
    ((v, s), (y, 0)) :: ((v, s), (v, s + 1)) :: chainEdges v (s + 1) (y1 :: y2 :: rest)

private theorem chainEdges_spec {n : Nat} (v : Fin n) (s : Nat) (xs : List (Fin n))
    (hs : 1 ≤ s) (h2 : 2 ≤ xs.length) :
    (∀ u : ExpVert n,
      outDegG (chainEdges v s xs) u =
        if u.1 = v ∧ s ≤ u.2 ∧ u.2 ≤ s + xs.length - 2 then 2 else 0) ∧
    (∀ u : ExpVert n, 1 ≤ u.2 →
      inDegG (chainEdges v s xs) u =
        if u.1 = v ∧ s + 1 ≤ u.2 ∧ u.2 ≤ s + xs.length - 2 then 1 else 0) ∧
    (∀ w : Fin n,
      inDegG (chainEdges v s xs) (w, 0) = (xs.filter (fun y => y == w)).length) ∧
    (((chainEdges v s xs).filter (fun e => e.2.2 == 0)).map (fun e => e.2.1) = xs) ∧
    (∀ e ∈ chainEdges v s xs,
      (e.1.1 = v ∧ s ≤ e.1.2 ∧ e.1.2 ≤ s + xs.length - 2) ∧
      (e.2.2 = 0 ∨ (e.2.1 = v ∧ s + 1 ≤ e.2.2 ∧ e.2.2 ≤ s + xs.length - 2))) := by
  match xs with
  | [] => simp at h2
  | [_] => simp at h2
  | [y0, y1] =>
    refine ⟨?_, ?_, ?_, by simp [chainEdges], ?_⟩
    · intro ⟨uv, ui⟩
      simp only [chainEdges, outDegG_cons, outDegG_nil, Prod.mk.injEq, List.length_cons, List.length_nil]
      by_cases h1 : uv = v
      · subst h1; split <;> split <;> omega
      · have hne : ¬ (v = uv ∧ s = ui) := fun h => h1 h.1.symm
        have hne' : ¬ (uv = v ∧ s ≤ ui ∧ ui ≤ s + (0 + 1 + 1) - 2) := fun h => h1 h.1
        simp only [hne, hne', ↓reduceIte]
    · intro ⟨uv, ui⟩ hu
      simp only [chainEdges, inDegG_cons, inDegG_nil, Prod.mk.injEq, List.length_cons, List.length_nil]
      split <;> split <;> split <;> omega
    · intro w
      simp only [chainEdges, inDegG_cons, inDegG_nil, filter_cons_eq, List.filter_nil,
                 List.length_nil, Prod.mk.injEq, and_true]
    · intro e he
      simp only [chainEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp
  | y :: y1 :: y2 :: rest =>
    have ih := chainEdges_spec v (s + 1) (y1 :: y2 :: rest) (by omega) (by simp)
    rcases ih with ⟨ihOut, ihInBuf, ihInGate, ihExt, ihEnd⟩
    have hlen : (y :: y1 :: y2 :: rest).length = (y1 :: y2 :: rest).length + 1 := rfl
    have hlen2 : 2 ≤ (y1 :: y2 :: rest).length := by simp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨uv, ui⟩
      simp only [chainEdges, outDegG_cons, ihOut (uv, ui), Prod.mk.injEq]
      by_cases h1 : uv = v
      · subst uv
        rw [hlen]
        split <;> split <;> split <;> omega
      · have hA : ¬ (v = uv ∧ s = ui) := fun h => h1 h.1.symm
        have hB : ¬ (uv = v ∧ s + 1 ≤ ui ∧ ui ≤ s + 1 + (y1 :: y2 :: rest).length - 2) := fun h => h1 h.1
        have hC : ¬ (uv = v ∧ s ≤ ui ∧ ui ≤ s + (y :: y1 :: y2 :: rest).length - 2) := fun h => h1 h.1
        simp only [hA, hB, hC, ↓reduceIte]
    · intro ⟨uv, ui⟩ hu
      simp only [chainEdges, inDegG_cons, ihInBuf (uv, ui) hu, Prod.mk.injEq]
      have h0 : ¬ (y = uv ∧ (0 : Nat) = ui) := by omega
      simp only [h0, ↓reduceIte, Nat.zero_add]
      by_cases h1 : uv = v
      · subst uv
        rw [hlen]
        split <;> split <;> split <;> omega
      · have hA : ¬ (v = uv ∧ s + 1 = ui) := fun h => h1 h.1.symm
        have hB : ¬ (uv = v ∧ s + 1 + 1 ≤ ui ∧ ui ≤ s + 1 + (y1 :: y2 :: rest).length - 2) := fun h => h1 h.1
        have hC : ¬ (uv = v ∧ s + 1 ≤ ui ∧ ui ≤ s + (y :: y1 :: y2 :: rest).length - 2) := fun h => h1 h.1
        simp only [hA, hB, hC, ↓reduceIte]
    · intro w
      simp only [chainEdges, inDegG_cons, filter_cons_eq, ihInGate w, Prod.mk.injEq, and_true]
      have hne : ¬ (v = w ∧ s + 1 = 0) := by omega
      simp only [hne, ↓reduceIte, Nat.zero_add]
    · simp [chainEdges, ihExt]
    · intro e he
      simp only [chainEdges, List.mem_cons] at he
      rcases he with rfl | rfl | hrest
      · exact ⟨⟨rfl, by dsimp only; omega, by dsimp only; rw [hlen]; omega⟩, Or.inl rfl⟩
      · exact ⟨⟨rfl, by dsimp only; omega, by dsimp only; rw [hlen]; omega⟩,
               Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; rw [hlen]; omega⟩⟩
      · rcases ihEnd e hrest with ⟨⟨h1, h2, h3⟩, h4⟩
        refine ⟨⟨h1, by omega, by rw [hlen]; omega⟩, ?_⟩
        rcases h4 with h0 | ⟨h4a, h4b, h4c⟩
        · exact Or.inl h0
        · exact Or.inr ⟨h4a, by omega, by rw [hlen]; omega⟩

/-- Explicit internal + external directed edge list of the local planar fan-out-`≤ 2`
    gadget replacing gate `v` across its `≤ 2` cyclic outgoing arcs `(A0, A1)`. -/
def gadgetEdges {n : Nat} (v : Fin n) (A0 A1 : List (Fin n)) : List (ExpVert n × ExpVert n) :=
  match A0, A1 with
  | [], [] => []
  | [y0], [] => [((v, 0), (y0, 0))]
  | [y0, y1], [] => [((v, 0), (y0, 0)), ((v, 0), (y1, 0))]
  | y0 :: y1 :: y2 :: rest, [] =>
    ((v, 0), (y0, 0)) :: ((v, 0), (v, 1)) :: chainEdges v 1 (y1 :: y2 :: rest)
  | [], [z0] => [((v, 0), (z0, 0))]
  | [], [z0, z1] => [((v, 0), (z0, 0)), ((v, 0), (z1, 0))]
  | [], z0 :: z1 :: z2 :: rest =>
    ((v, 0), (z0, 0)) :: ((v, 0), (v, 1)) :: chainEdges v 1 (z1 :: z2 :: rest)
  | a :: as, b :: bs =>
    match as, bs with
    | [], [] => [((v, 0), (a, 0)), ((v, 0), (b, 0))]
    | [], b1 :: bs' =>
      ((v, 0), (a, 0)) :: ((v, 0), (v, 1)) :: chainEdges v 1 (b :: b1 :: bs')
    | a1 :: as', [] =>
      chainEdges v 1 (a :: a1 :: as') ++ [((v, 0), (v, 1)), ((v, 0), (b, 0))]
    | a1 :: as', b1 :: bs' =>
      let k0 := (a :: a1 :: as').length - 1
      ((v, 0), (v, 1)) :: ((v, 0), (v, k0 + 1)) ::
        (chainEdges v 1 (a :: a1 :: as') ++ chainEdges v (k0 + 1) (b :: b1 :: bs'))

private theorem gadgetEdges_spec {n : Nat} (v : Fin n) (A0 A1 : List (Fin n)) :
    let numBuf := A0.length + A1.length - 2
    (∀ u : ExpVert n,
      (u.1 = v → outDegG (gadgetEdges v A0 A1) u ≤ 2) ∧
      (u.1 ≠ v → outDegG (gadgetEdges v A0 A1) u = 0)) ∧
    (∀ u : ExpVert n, 1 ≤ u.2 →
      (u.1 = v → inDegG (gadgetEdges v A0 A1) u ≤ 1) ∧
      (u.1 ≠ v → inDegG (gadgetEdges v A0 A1) u = 0)) ∧
    (∀ w : Fin n,
      inDegG (gadgetEdges v A0 A1) (w, 0) = ((A0 ++ A1).filter (fun y => y == w)).length) ∧
    (((gadgetEdges v A0 A1).filter (fun e => e.2.2 == 0)).map (fun e => e.2.1) = A0 ++ A1) ∧
    (∀ e ∈ gadgetEdges v A0 A1,
      (e.1.1 = v ∧ e.1.2 ≤ numBuf) ∧
      (e.2.2 = 0 ∨ (e.2.1 = v ∧ 1 ≤ e.2.2 ∧ e.2.2 ≤ numBuf))) := by
  dsimp only
  match A0, A1 with
  | [], [] =>
    refine ⟨fun _ => ⟨by simp [gadgetEdges, outDegG_nil], fun _ => rfl⟩,
            fun _ _ => ⟨by simp [gadgetEdges, inDegG_nil], fun _ => rfl⟩,
            fun _ => rfl, rfl, fun _ h => by simp [gadgetEdges] at h⟩
  | [y0], [] =>
    refine ⟨fun ⟨uv, ui⟩ => ⟨by simp only [gadgetEdges, outDegG_cons, outDegG_nil]; split <;> omega,
                             fun hne => by simp only [gadgetEdges, outDegG_cons, outDegG_nil, Prod.mk.injEq]; have h : ¬ (v = uv ∧ 0 = ui) := fun hx => hne hx.1.symm; simp only [h, ↓reduceIte]⟩,
            fun ⟨uv, ui⟩ hu => by
              have h0 : ¬ (y0 = uv ∧ (0 : Nat) = ui) := by omega
              exact ⟨fun _ => by simp only [gadgetEdges, inDegG_cons, inDegG_nil, Prod.mk.injEq, h0, ↓reduceIte]; omega,
                     fun _ => by simp only [gadgetEdges, inDegG_cons, inDegG_nil, Prod.mk.injEq, h0, ↓reduceIte]⟩,
            fun w => by simp only [gadgetEdges, inDegG_cons, inDegG_nil, List.append_nil, filter_cons_eq, List.filter_nil, List.length_nil, Prod.mk.injEq, and_true],
            by simp [gadgetEdges],
            fun e he => by simp [gadgetEdges] at he; subst he; simp⟩
  | [y0, y1], [] =>
    refine ⟨fun ⟨uv, ui⟩ => ⟨by simp only [gadgetEdges, outDegG_cons, outDegG_nil]; split <;> omega,
                             fun hne => by simp only [gadgetEdges, outDegG_cons, outDegG_nil, Prod.mk.injEq]; have h : ¬ (v = uv ∧ 0 = ui) := fun hx => hne hx.1.symm; simp only [h, ↓reduceIte]⟩,
            fun ⟨uv, ui⟩ hu => by
              have h0 : ¬ (y0 = uv ∧ (0 : Nat) = ui) := by omega
              have h1 : ¬ (y1 = uv ∧ (0 : Nat) = ui) := by omega
              exact ⟨fun _ => by simp only [gadgetEdges, inDegG_cons, inDegG_nil, Prod.mk.injEq, h0, h1, ↓reduceIte]; omega,
                     fun _ => by simp only [gadgetEdges, inDegG_cons, inDegG_nil, Prod.mk.injEq, h0, h1, ↓reduceIte]⟩,
            fun w => by simp only [gadgetEdges, inDegG_cons, inDegG_nil, List.append_nil, filter_cons_eq, List.filter_nil, List.length_nil, Prod.mk.injEq, and_true],
            by simp [gadgetEdges],
            fun e he => by simp [gadgetEdges] at he; rcases he with rfl | rfl <;> simp⟩
  | y0 :: y1 :: y2 :: rest, [] =>
    rcases chainEdges_spec v 1 (y1 :: y2 :: rest) (by omega) (by simp) with ⟨hOut, hInB, hInG, hExt, hEnd⟩
    have hlen : (y0 :: y1 :: y2 :: rest).length = (y1 :: y2 :: rest).length + 1 := rfl
    refine ⟨?_, ?_, ?_, by simp [gadgetEdges, hExt], ?_⟩
    · intro ⟨uv, ui⟩
      simp only [gadgetEdges, outDegG_cons, hOut (uv, ui), Prod.mk.injEq]
      constructor
      · intro _; split <;> split <;> omega
      · intro hne
        have h : ¬ (v = uv ∧ 0 = ui) := fun hx => hne hx.1.symm
        have h' : ¬ (uv = v ∧ 1 ≤ ui ∧ ui ≤ 1 + (y1 :: y2 :: rest).length - 2) := fun hx => hne hx.1
        simp only [h, h', ↓reduceIte]
    · intro ⟨uv, ui⟩ hu
      simp only [gadgetEdges, inDegG_cons, hInB (uv, ui) hu, Prod.mk.injEq]
      have h0 : ¬ (y0 = uv ∧ (0 : Nat) = ui) := by omega
      simp only [h0, ↓reduceIte, Nat.zero_add]
      constructor
      · intro _; split <;> split <;> omega
      · intro hne
        have h1 : ¬ (v = uv ∧ 1 = ui) := fun hx => hne hx.1.symm
        have h' : ¬ (uv = v ∧ 1 + 1 ≤ ui ∧ ui ≤ 1 + (y1 :: y2 :: rest).length - 2) := fun hx => hne hx.1
        simp only [h1, h', ↓reduceIte]
    · intro w
      simp only [gadgetEdges, inDegG_cons, hInG w, List.append_nil, filter_cons_eq, Prod.mk.injEq, and_true]
      have hne : ¬ (v = w ∧ (1 : Nat) = 0) := by omega
      simp only [hne, ↓reduceIte, Nat.zero_add]
    · intro e he
      simp only [gadgetEdges, List.mem_cons] at he
      rcases he with rfl | rfl | hr
      · exact ⟨⟨rfl, by dsimp only; omega⟩, Or.inl rfl⟩
      · exact ⟨⟨rfl, by dsimp only; omega⟩,
               Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; simp only [List.length_cons, List.length_nil]; omega⟩⟩
      · rcases hEnd e hr with ⟨⟨h1, _, h3⟩, h4⟩
        refine ⟨⟨h1, by rw [hlen]; simp only [List.length_nil] at *; omega⟩, ?_⟩
        rcases h4 with h0 | ⟨h4a, h4b, h4c⟩
        · exact Or.inl h0
        · exact Or.inr ⟨h4a, by omega, by rw [hlen]; simp only [List.length_nil] at *; omega⟩
  | [], [z0] =>
    refine ⟨fun ⟨uv, ui⟩ => ⟨by simp only [gadgetEdges, outDegG_cons, outDegG_nil]; split <;> omega,
                             fun hne => by simp only [gadgetEdges, outDegG_cons, outDegG_nil, Prod.mk.injEq]; have h : ¬ (v = uv ∧ 0 = ui) := fun hx => hne hx.1.symm; simp only [h, ↓reduceIte]⟩,
            fun ⟨uv, ui⟩ hu => by
              have h0 : ¬ (z0 = uv ∧ (0 : Nat) = ui) := by omega
              exact ⟨fun _ => by simp only [gadgetEdges, inDegG_cons, inDegG_nil, Prod.mk.injEq, h0, ↓reduceIte]; omega,
                     fun _ => by simp only [gadgetEdges, inDegG_cons, inDegG_nil, Prod.mk.injEq, h0, ↓reduceIte]⟩,
            fun w => by simp only [gadgetEdges, inDegG_cons, inDegG_nil, List.nil_append, filter_cons_eq, List.filter_nil, List.length_nil, Prod.mk.injEq, and_true],
            by simp [gadgetEdges],
            fun e he => by simp [gadgetEdges] at he; subst he; simp⟩
  | [], [z0, z1] =>
    refine ⟨fun ⟨uv, ui⟩ => ⟨by simp only [gadgetEdges, outDegG_cons, outDegG_nil]; split <;> omega,
                             fun hne => by simp only [gadgetEdges, outDegG_cons, outDegG_nil, Prod.mk.injEq]; have h : ¬ (v = uv ∧ 0 = ui) := fun hx => hne hx.1.symm; simp only [h, ↓reduceIte]⟩,
            fun ⟨uv, ui⟩ hu => by
              have h0 : ¬ (z0 = uv ∧ (0 : Nat) = ui) := by omega
              have h1 : ¬ (z1 = uv ∧ (0 : Nat) = ui) := by omega
              exact ⟨fun _ => by simp only [gadgetEdges, inDegG_cons, inDegG_nil, Prod.mk.injEq, h0, h1, ↓reduceIte]; omega,
                     fun _ => by simp only [gadgetEdges, inDegG_cons, inDegG_nil, Prod.mk.injEq, h0, h1, ↓reduceIte]⟩,
            fun w => by simp only [gadgetEdges, inDegG_cons, inDegG_nil, List.nil_append, filter_cons_eq, List.filter_nil, List.length_nil, Prod.mk.injEq, and_true],
            by simp [gadgetEdges],
            fun e he => by simp [gadgetEdges] at he; rcases he with rfl | rfl <;> simp⟩
  | [], z0 :: z1 :: z2 :: rest =>
    rcases chainEdges_spec v 1 (z1 :: z2 :: rest) (by omega) (by simp) with ⟨hOut, hInB, hInG, hExt, hEnd⟩
    have hlen : (z0 :: z1 :: z2 :: rest).length = (z1 :: z2 :: rest).length + 1 := rfl
    refine ⟨?_, ?_, ?_, by simp [gadgetEdges, hExt], ?_⟩
    · intro ⟨uv, ui⟩
      simp only [gadgetEdges, outDegG_cons, hOut (uv, ui), Prod.mk.injEq]
      constructor
      · intro _; split <;> split <;> omega
      · intro hne
        have h : ¬ (v = uv ∧ 0 = ui) := fun hx => hne hx.1.symm
        have h' : ¬ (uv = v ∧ 1 ≤ ui ∧ ui ≤ 1 + (z1 :: z2 :: rest).length - 2) := fun hx => hne hx.1
        simp only [h, h', ↓reduceIte]
    · intro ⟨uv, ui⟩ hu
      simp only [gadgetEdges, inDegG_cons, hInB (uv, ui) hu, Prod.mk.injEq]
      have h0 : ¬ (z0 = uv ∧ (0 : Nat) = ui) := by omega
      simp only [h0, ↓reduceIte, Nat.zero_add]
      constructor
      · intro _; split <;> split <;> omega
      · intro hne
        have h1 : ¬ (v = uv ∧ 1 = ui) := fun hx => hne hx.1.symm
        have h' : ¬ (uv = v ∧ 1 + 1 ≤ ui ∧ ui ≤ 1 + (z1 :: z2 :: rest).length - 2) := fun hx => hne hx.1
        simp only [h1, h', ↓reduceIte]
    · intro w
      simp only [gadgetEdges, inDegG_cons, hInG w, List.nil_append, filter_cons_eq, Prod.mk.injEq, and_true]
      have hne : ¬ (v = w ∧ (1 : Nat) = 0) := by omega
      simp only [hne, ↓reduceIte, Nat.zero_add]
    · intro e he
      simp only [gadgetEdges, List.mem_cons] at he
      rcases he with rfl | rfl | hr
      · exact ⟨⟨rfl, by dsimp only; omega⟩, Or.inl rfl⟩
      · exact ⟨⟨rfl, by dsimp only; omega⟩,
               Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; simp only [List.length_cons, List.length_nil]; omega⟩⟩
      · rcases hEnd e hr with ⟨⟨h1, _, h3⟩, h4⟩
        refine ⟨⟨h1, by rw [hlen]; simp only [List.length_nil] at *; omega⟩, ?_⟩
        rcases h4 with h0 | ⟨h4a, h4b, h4c⟩
        · exact Or.inl h0
        · exact Or.inr ⟨h4a, by omega, by rw [hlen]; simp only [List.length_nil] at *; omega⟩
  | a :: as, b :: bs =>
    cases as with
    | nil =>
      cases bs with
      | nil =>
        refine ⟨fun ⟨uv, ui⟩ => ⟨by simp only [gadgetEdges, outDegG_cons, outDegG_nil]; split <;> omega,
                                 fun hne => by simp only [gadgetEdges, outDegG_cons, outDegG_nil, Prod.mk.injEq]; have h : ¬ (v = uv ∧ 0 = ui) := fun hx => hne hx.1.symm; simp only [h, ↓reduceIte]⟩,
                fun ⟨uv, ui⟩ hu => by
                  have h0 : ¬ (a = uv ∧ (0 : Nat) = ui) := by omega
                  have h1 : ¬ (b = uv ∧ (0 : Nat) = ui) := by omega
                  exact ⟨fun _ => by simp only [gadgetEdges, inDegG_cons, inDegG_nil, Prod.mk.injEq, h0, h1, ↓reduceIte]; omega,
                         fun _ => by simp only [gadgetEdges, inDegG_cons, inDegG_nil, Prod.mk.injEq, h0, h1, ↓reduceIte]⟩,
                fun w => by simp only [gadgetEdges, inDegG_cons, inDegG_nil, List.cons_append, List.nil_append, filter_cons_eq, List.filter_nil, List.length_nil, Prod.mk.injEq, and_true],
                by simp [gadgetEdges],
                fun e he => by simp [gadgetEdges] at he; rcases he with rfl | rfl <;> simp⟩
      | cons b1 bs' =>
        rcases chainEdges_spec v 1 (b :: b1 :: bs') (by omega) (by simp) with ⟨hOut, hInB, hInG, hExt, hEnd⟩
        refine ⟨?_, ?_, ?_, by simp [gadgetEdges, hExt], ?_⟩
        · intro ⟨uv, ui⟩
          simp only [gadgetEdges, outDegG_cons, hOut (uv, ui), Prod.mk.injEq]
          constructor
          · intro _; split <;> split <;> omega
          · intro hne
            have h : ¬ (v = uv ∧ 0 = ui) := fun hx => hne hx.1.symm
            have h' : ¬ (uv = v ∧ 1 ≤ ui ∧ ui ≤ 1 + (b :: b1 :: bs').length - 2) := fun hx => hne hx.1
            simp only [h, h', ↓reduceIte]
        · intro ⟨uv, ui⟩ hu
          simp only [gadgetEdges, inDegG_cons, hInB (uv, ui) hu, Prod.mk.injEq]
          have h0 : ¬ (a = uv ∧ (0 : Nat) = ui) := by omega
          simp only [h0, ↓reduceIte, Nat.zero_add]
          constructor
          · intro _; split <;> split <;> omega
          · intro hne
            have h1 : ¬ (v = uv ∧ 1 = ui) := fun hx => hne hx.1.symm
            have h' : ¬ (uv = v ∧ 1 + 1 ≤ ui ∧ ui ≤ 1 + (b :: b1 :: bs').length - 2) := fun hx => hne hx.1
            simp only [h1, h', ↓reduceIte]
        · intro w
          simp only [gadgetEdges, inDegG_cons, hInG w, List.cons_append, List.nil_append,
                     filter_cons_eq, Prod.mk.injEq, and_true]
          have hne : ¬ (v = w ∧ (1 : Nat) = 0) := by omega
          simp only [hne, ↓reduceIte, Nat.zero_add]
        · intro e he
          simp only [gadgetEdges, List.mem_cons] at he
          rcases he with rfl | rfl | hr
          · exact ⟨⟨rfl, by dsimp only; omega⟩, Or.inl rfl⟩
          · exact ⟨⟨rfl, by dsimp only; omega⟩,
                   Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; simp only [List.length_cons, List.length_nil]; omega⟩⟩
          · rcases hEnd e hr with ⟨⟨h1, _, h3⟩, h4⟩
            refine ⟨⟨h1, by simp only [List.length_cons, List.length_nil] at h3 ⊢; omega⟩, ?_⟩
            rcases h4 with h0 | ⟨h4a, h4b, h4c⟩
            · exact Or.inl h0
            · exact Or.inr ⟨h4a, by omega, by simp only [List.length_cons, List.length_nil] at h4c ⊢; omega⟩
    | cons a1 as' =>
      rcases chainEdges_spec v 1 (a :: a1 :: as') (by omega) (by simp) with ⟨hOut0, hInB0, hInG0, hExt0, hEnd0⟩
      cases bs with
      | nil =>
        refine ⟨?_, ?_, ?_, by simp [gadgetEdges, List.filter_append, List.map_append, hExt0], ?_⟩
        · intro ⟨uv, ui⟩
          simp only [gadgetEdges, outDegG_append, hOut0 (uv, ui), outDegG_cons, outDegG_nil, Prod.mk.injEq]
          constructor
          · intro _; split <;> split <;> omega
          · intro hne
            have h : ¬ (v = uv ∧ 0 = ui) := fun hx => hne hx.1.symm
            have h' : ¬ (uv = v ∧ 1 ≤ ui ∧ ui ≤ 1 + (a :: a1 :: as').length - 2) := fun hx => hne hx.1
            simp only [h, h', ↓reduceIte]
        · intro ⟨uv, ui⟩ hu
          simp only [gadgetEdges, inDegG_append, hInB0 (uv, ui) hu, inDegG_cons, inDegG_nil, Prod.mk.injEq]
          have hb0 : ¬ (b = uv ∧ (0 : Nat) = ui) := by omega
          simp only [hb0, ↓reduceIte, Nat.add_zero]
          constructor
          · intro _; split <;> split <;> omega
          · intro hne
            have h1 : ¬ (v = uv ∧ 1 = ui) := fun hx => hne hx.1.symm
            have h' : ¬ (uv = v ∧ 1 + 1 ≤ ui ∧ ui ≤ 1 + (a :: a1 :: as').length - 2) := fun hx => hne hx.1
            simp only [h1, h', ↓reduceIte]
        · intro w
          simp only [gadgetEdges, inDegG_append, hInG0 w, inDegG_cons, inDegG_nil,
                     List.filter_append, List.length_append, filter_cons_eq, List.filter_nil,
                     List.length_nil, Prod.mk.injEq, and_true]
          have hne : ¬ (v = w ∧ (1 : Nat) = 0) := by omega
          simp only [hne, ↓reduceIte, Nat.zero_add]
        · intro e he
          simp only [gadgetEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with hr | rfl | rfl
          · rcases hEnd0 e hr with ⟨⟨h1, _, h3⟩, h4⟩
            refine ⟨⟨h1, by simp only [List.length_cons, List.length_nil] at h3 ⊢; omega⟩, ?_⟩
            rcases h4 with h0 | ⟨h4a, h4b, h4c⟩
            · exact Or.inl h0
            · exact Or.inr ⟨h4a, by omega, by simp only [List.length_cons, List.length_nil] at h4c ⊢; omega⟩
          · exact ⟨⟨rfl, by dsimp only; omega⟩,
                   Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; simp only [List.length_cons, List.length_nil]; omega⟩⟩
          · exact ⟨⟨rfl, by dsimp only; omega⟩, Or.inl rfl⟩
      | cons b1 bs' =>
        have hk0 : 1 ≤ (a :: a1 :: as').length - 1 := by simp
        rcases chainEdges_spec v ((a :: a1 :: as').length - 1 + 1) (b :: b1 :: bs') (by omega) (by simp)
          with ⟨hOut1, hInB1, hInG1, hExt1, hEnd1⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        case refine_4 =>
          have h1 : ((1 : Nat) == 0) = false := rfl
          have h2 : (((a :: a1 :: as').length - 1 + 1) == 0) = false :=
            beq_false_of_ne (by omega)
          simp only [gadgetEdges, List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte,
                     List.filter_append, List.map_append, hExt0, hExt1]
        · intro ⟨uv, ui⟩
          have iteP : ∀ {P : Prop} [Decidable P] {x y : Nat}, P → (if P then x else y) = x :=
            fun h => by simp [h]
          have iteN : ∀ {P : Prop} [Decidable P] {x y : Nat}, ¬ P → (if P then x else y) = y :=
            fun h => by simp [h]
          simp only [gadgetEdges, outDegG_cons, outDegG_append, hOut0 (uv, ui), hOut1 (uv, ui), Prod.mk.injEq]
          constructor
          · intro _
            by_cases h0 : v = uv ∧ 0 = ui
            · have hA : ¬ (uv = v ∧ 1 ≤ ui ∧ ui ≤ 1 + (a :: a1 :: as').length - 2) := by omega
              have hB : ¬ (uv = v ∧ (a :: a1 :: as').length - 1 + 1 ≤ ui ∧
                  ui ≤ (a :: a1 :: as').length - 1 + 1 + (b :: b1 :: bs').length - 2) := by omega
              rw [iteP h0, iteN hA, iteN hB]; exact Nat.le_refl 2
            · rw [iteN h0]
              by_cases hA : uv = v ∧ 1 ≤ ui ∧ ui ≤ 1 + (a :: a1 :: as').length - 2
              · have hB : ¬ (uv = v ∧ (a :: a1 :: as').length - 1 + 1 ≤ ui ∧
                    ui ≤ (a :: a1 :: as').length - 1 + 1 + (b :: b1 :: bs').length - 2) := by omega
                rw [iteP hA, iteN hB]; exact Nat.le_refl 2
              · rw [iteN hA]; split <;> omega
          · intro hne
            have h0 : ¬ (v = uv ∧ 0 = ui) := fun hx => hne hx.1.symm
            have hA : ¬ (uv = v ∧ 1 ≤ ui ∧ ui ≤ 1 + (a :: a1 :: as').length - 2) := fun hx => hne hx.1
            have hB : ¬ (uv = v ∧ (a :: a1 :: as').length - 1 + 1 ≤ ui ∧
                ui ≤ (a :: a1 :: as').length - 1 + 1 + (b :: b1 :: bs').length - 2) := fun hx => hne hx.1
            simp only [h0, hA, hB, ↓reduceIte]
        · intro ⟨uv, ui⟩ hu
          have iteP : ∀ {P : Prop} [Decidable P] {x y : Nat}, P → (if P then x else y) = x :=
            fun h => by simp [h]
          have iteN : ∀ {P : Prop} [Decidable P] {x y : Nat}, ¬ P → (if P then x else y) = y :=
            fun h => by simp [h]
          simp only [gadgetEdges, inDegG_cons, inDegG_append, hInB0 (uv, ui) hu, hInB1 (uv, ui) hu, Prod.mk.injEq]
          constructor
          · intro _
            by_cases h1 : v = uv ∧ 1 = ui
            · have h2 : ¬ (v = uv ∧ (a :: a1 :: as').length - 1 + 1 = ui) := by omega
              have hA : ¬ (uv = v ∧ 1 + 1 ≤ ui ∧ ui ≤ 1 + (a :: a1 :: as').length - 2) := by omega
              have hB : ¬ (uv = v ∧ (a :: a1 :: as').length - 1 + 1 + 1 ≤ ui ∧
                  ui ≤ (a :: a1 :: as').length - 1 + 1 + (b :: b1 :: bs').length - 2) := by omega
              rw [iteP h1, iteN h2, iteN hA, iteN hB]; exact Nat.le_refl 1
            · by_cases h2 : v = uv ∧ (a :: a1 :: as').length - 1 + 1 = ui
              · have hA : ¬ (uv = v ∧ 1 + 1 ≤ ui ∧ ui ≤ 1 + (a :: a1 :: as').length - 2) := by omega
                have hB : ¬ (uv = v ∧ (a :: a1 :: as').length - 1 + 1 + 1 ≤ ui ∧
                    ui ≤ (a :: a1 :: as').length - 1 + 1 + (b :: b1 :: bs').length - 2) := by omega
                rw [iteN h1, iteP h2, iteN hA, iteN hB]; exact Nat.le_refl 1
              · rw [iteN h1, iteN h2]
                by_cases hA : uv = v ∧ 1 + 1 ≤ ui ∧ ui ≤ 1 + (a :: a1 :: as').length - 2
                · have hB : ¬ (uv = v ∧ (a :: a1 :: as').length - 1 + 1 + 1 ≤ ui ∧
                      ui ≤ (a :: a1 :: as').length - 1 + 1 + (b :: b1 :: bs').length - 2) := by omega
                  rw [iteP hA, iteN hB]; exact Nat.le_refl 1
                · rw [iteN hA]; split <;> omega
          · intro hne
            have h1 : ¬ (v = uv ∧ 1 = ui) := fun hx => hne hx.1.symm
            have h2 : ¬ (v = uv ∧ (a :: a1 :: as').length - 1 + 1 = ui) := fun hx => hne hx.1.symm
            have hA : ¬ (uv = v ∧ 1 + 1 ≤ ui ∧ ui ≤ 1 + (a :: a1 :: as').length - 2) := fun hx => hne hx.1
            have hB : ¬ (uv = v ∧ (a :: a1 :: as').length - 1 + 1 + 1 ≤ ui ∧
                ui ≤ (a :: a1 :: as').length - 1 + 1 + (b :: b1 :: bs').length - 2) := fun hx => hne hx.1
            simp only [h1, h2, hA, hB, ↓reduceIte]
        · intro w
          simp only [gadgetEdges, inDegG_cons, inDegG_append, hInG0 w, hInG1 w,
                     List.filter_append, List.length_append, Prod.mk.injEq]
          have h1 : ¬ (v = w ∧ (1 : Nat) = 0) := by omega
          have h2 : ¬ (v = w ∧ (a :: a1 :: as').length - 1 + 1 = 0) := by omega
          simp only [h1, h2, ↓reduceIte, Nat.zero_add]
        · intro e he
          simp only [gadgetEdges, List.mem_cons, List.mem_append] at he
          rcases he with rfl | rfl | hr0 | hr1
          · exact ⟨⟨rfl, by dsimp only; omega⟩,
                   Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; simp only [List.length_cons]; omega⟩⟩
          · exact ⟨⟨rfl, by dsimp only; omega⟩,
                   Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; simp only [List.length_cons]; omega⟩⟩
          · rcases hEnd0 e hr0 with ⟨⟨h1, _, h3⟩, h4⟩
            refine ⟨⟨h1, by simp only [List.length_cons] at h3 ⊢; omega⟩, ?_⟩
            rcases h4 with h0 | ⟨h4a, h4b, h4c⟩
            · exact Or.inl h0
            · exact Or.inr ⟨h4a, by omega, by simp only [List.length_cons] at h4c ⊢; omega⟩
          · rcases hEnd1 e hr1 with ⟨⟨h1, _, h3⟩, h4⟩
            refine ⟨⟨h1, by simp only [List.length_cons] at h3 ⊢; omega⟩, ?_⟩
            rcases h4 with h0 | ⟨h4a, h4b, h4c⟩
            · exact Or.inl h0
            · exact Or.inr ⟨h4a, by omega, by simp only [List.length_cons] at h4c ⊢; omega⟩

/-- Explicit vertex list `V(G')` of the expanded planar fan-out-`≤ 2` graph. -/
def expandedVerts {n : Nat} (E : List (Fin n × Fin n)) : List (ExpVert n) :=
  (List.finRange n).flatMap (fun v => (List.range (1 + (outDeg E v - 2))).map (fun idx => (v, idx)))

/-- Explicit directed edge list `E(G')` of the expanded planar fan-out-`≤ 2` graph. -/
def expandedEdges {n : Nat} (rot : Fin n → List (Dart (Fin n))) : List (ExpVert n × ExpVert n) :=
  (List.finRange n).flatMap (fun v =>
    let (A0, A1) := splitCyclicArcs (rot v)
    gadgetEdges v A0 A1)

private theorem nodup_map_inj {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y)
    (L : List α) (h : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    rcases List.pairwise_cons.mp h with ⟨hnt, hnd⟩
    refine List.pairwise_cons.mpr ⟨?_, ih hnd⟩
    intro b hb
    rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
    intro heq
    exact hnt x hx (hinj a x heq)

private theorem nodup_append {α : Type} (l1 l2 : List α) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hdisj : ∀ x ∈ l1, x ∉ l2) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact h2
  | cons a as ih =>
    rcases List.pairwise_cons.mp h1 with ⟨hnt, hnd⟩
    refine List.pairwise_cons.mpr ⟨?_, ih hnd (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    intro b hb
    rcases List.mem_append.mp hb with hb1 | hb2
    · exact hnt b hb1
    · intro heq; subst heq; exact hdisj a List.mem_cons_self hb2

private theorem expandedVerts_nodup {n : Nat} (E : List (Fin n × Fin n)) :
    (expandedVerts E).Nodup := by
  have hgen : ∀ (L : List (Fin n)), L.Nodup →
      (L.flatMap (fun v => (List.range (1 + (outDeg E v - 2))).map (fun idx => (v, idx)))).Nodup := by
    intro L
    induction L with
    | nil => intro _; exact List.Pairwise.nil
    | cons v vs ih =>
      intro hnd
      rcases List.pairwise_cons.mp hnd with ⟨hnt, hnd'⟩
      simp only [List.flatMap_cons]
      apply nodup_append
      · exact nodup_map_inj (fun idx => (v, idx)) (fun _ _ h => by injection h)
          _ (List.nodup_range)
      · exact ih hnd'
      · intro x hx hmem
        rcases List.mem_map.mp hx with ⟨idx, _, rfl⟩
        rcases List.mem_flatMap.mp hmem with ⟨w, hw, hmw⟩
        rcases List.mem_map.mp hmw with ⟨j, _, heq⟩
        have hvw : v = w := by injection heq with h1 _; exact h1.symm
        exact hnt w hw hvw
  exact hgen (List.finRange n) (List.nodup_finRange n)

private theorem mem_expandedVerts_iff {n : Nat} (E : List (Fin n × Fin n)) (u : ExpVert n) :
    u ∈ expandedVerts E ↔ u.2 ≤ outDeg E u.1 - 2 := by
  simp only [expandedVerts, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨v, _, idx, hlt, heq⟩
    rw [← heq]; dsimp only; omega
  · intro hle
    exact ⟨u.1, List.mem_finRange u.1, u.2, by omega, rfl⟩

/-- **Flagship Theorem 5 (`thm_planar_fanout_size_degree`):**
    Exact `FL` planar fan-out-`≤ 2` arc-splitting graph transformation (Paper 10 Lemma 3.1,
    Paper 10 Lemma 3.1):
    For EVERY `n : Nat`, EVERY directed graph `E` on `Fin n` with fan-in `≤ 2`
    (`∀ v, inDeg E v ≤ 2`), and EVERY rotation system `rot` multiset-compatible with `E`
    (blocking bogus rotation targets!):
      (1) Cyclic arc-splitting partitions every vertex's outgoing wires into `≤ 2`
          contiguous cyclic arcs (`inCount r2 = 0`), preserving exact cyclic order.
      (2) On the EXPLICIT expanded directed graph `(V' := expandedVerts E, E' := expandedEdges rot)`:
          - `V'` is duplicate-free (`V'.Nodup`) and every edge in `E'` has both endpoints in `V'`.
          - EVERY vertex `u : ExpVert n` has **edge-counted** degrees directly on `E'`:
            `inDegG E' u ≤ 2`, `outDegG E' u ≤ 2`, and `inDegG E' u + outDegG E' u ≤ 4`!
          - External edges in `E'` arriving at each gate `(w, 0)` from each `v`'s gadget
            preserve exact edge multiplicities of `E` and exact cyclic wire order around `v`!
      (3) Directed handshaking yields `|E| ≤ 2 * n`, and the exact expanded vertex count
          `|V'| = ∑_v (1 + max(0, d^+(v) - 2))` satisfies
            `|V'| ≤ |V| + |E| ≤ 3 * |V|`! -/
theorem thm_planar_fanout_size_degree {n : Nat} (E : List (Fin n × Fin n))
    (hfanIn : ∀ v : Fin n, inDeg E v ≤ 2)
    (rot : Fin n → List (Dart (Fin n)))
    (hrotIn : ∀ v u : Fin n,
      ((inSources (rot v)).filter (fun x => x == u)).length =
      (E.filter (fun e => e.1 == u && e.2 == v)).length)
    (hrotOut : ∀ v w : Fin n,
      ((outTargets (rot v)).filter (fun x => x == w)).length =
      (E.filter (fun e => e.1 == v && e.2 == w)).length) :
    let V' := expandedVerts E
    let E' := expandedEdges rot
    (V'.Nodup) ∧
    (∀ e ∈ E', e.1 ∈ V' ∧ e.2 ∈ V') ∧
    (∀ u : ExpVert n, inDegG E' u ≤ 2 ∧ outDegG E' u ≤ 2 ∧ inDegG E' u + outDegG E' u ≤ 4) ∧
    (∀ w : Fin n, inDegG E' (w, 0) = inDeg E w) ∧
    (∀ v : Fin n,
      ∃ pre suf : List (Fin n),
        outTargets (rot v) = pre ++ suf ∧
        (((gadgetEdges v (splitCyclicArcs (rot v)).1 (splitCyclicArcs (rot v)).2).filter
          (fun e => e.2.2 == 0)).map (fun e => e.2.1)) = suf ++ pre) ∧
    (∀ v : Fin n, ∀ p0 r1 p1 r2,
      splitBeforeIn (rot v) = (p0, some r1) → splitBeforeIn r1 = (p1, some r2) →
      inCount r2 = 0) ∧
    (E.length ≤ 2 * n) ∧
    (V'.length = sumNat (List.finRange n) (fun v => 1 + (outDeg E v - 2))) ∧
    (V'.length ≤ n + E.length) ∧
    (V'.length ≤ 3 * n) := by
  dsimp only
  have hrotInLen : ∀ v : Fin n, inCount (rot v) = inDeg E v := by
    intro v
    rw [← inSources_length (rot v), ← sumNat_filter_fin (inSources (rot v))]
    have hc : sumNat (List.finRange n) (fun u => ((inSources (rot v)).filter (fun x => x == u)).length) =
        sumNat (List.finRange n) (fun u => (E.filter (fun e => e.1 == u && e.2 == v)).length) :=
      sumNat_congr (List.finRange n) _ _ (fun u _ => hrotIn v u)
    rw [hc, sumNat_edge_inDeg E v]
  have hrotOutLen : ∀ v : Fin n, (outTargets (rot v)).length = outDeg E v := by
    intro v
    rw [← sumNat_filter_fin (outTargets (rot v))]
    have hc : sumNat (List.finRange n) (fun w => ((outTargets (rot v)).filter (fun x => x == w)).length) =
        sumNat (List.finRange n) (fun w => (E.filter (fun e => e.1 == v && e.2 == w)).length) :=
      sumNat_congr (List.finRange n) _ _ (fun w _ => hrotOut v w)
    rw [hc]
    have hsumOut : ∀ (E0 : List (Fin n × Fin n)),
        sumNat (List.finRange n) (fun w => (E0.filter (fun e => e.1 == v && e.2 == w)).length) =
        outDeg E0 v := by
      intro E0
      induction E0 with
      | nil =>
        have h0 : sumNat (List.finRange n) (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
        exact h0
      | cons e rest ih =>
        have hcg : sumNat (List.finRange n) (fun w => ((e :: rest).filter (fun x => x.1 == v && x.2 == w)).length) =
            sumNat (List.finRange n)
              (fun w => (if e.1 == v && e.2 == w then 1 else 0) +
                        (rest.filter (fun x => x.1 == v && x.2 == w)).length) := by
          apply sumNat_congr; intro w _
          cases hb : (e.1 == v && e.2 == w) <;> simp [List.filter, hb, Nat.add_comm]
        rw [hcg, sumNat_add, ih]
        change _ + outDegG rest v = outDegG (e :: rest) v
        rw [outDegG_cons]
        by_cases hv : e.1 = v
        · have hvb : (e.1 == v) = true := beq_iff_eq.mpr hv
          have h1 : sumNat (List.finRange n) (fun w => if e.1 == v && e.2 == w then 1 else 0) = 1 := by
            have h1c := sumNat_congr (List.finRange n)
              (fun w => if e.1 == v && e.2 == w then 1 else 0)
              (fun w => if e.2 == w then 1 else 0) (fun w _ => by rw [hvb]; simp)
            rw [h1c]; exact sumNat_indicator_fin n e.2
          rw [h1]; simp [hv]
        · have hvb : (e.1 == v) = false := beq_false_of_ne hv
          have h0 : sumNat (List.finRange n) (fun w => if e.1 == v && e.2 == w then 1 else 0) = 0 := by
            have h0c := sumNat_congr (List.finRange n)
              (fun w => if e.1 == v && e.2 == w then 1 else 0) (fun _ => 0)
              (fun w _ => by rw [hvb]; simp)
            rw [h0c, sumNat_const, Nat.mul_zero]
          rw [h0]; simp [hv]
    exact hsumOut E
  have hInGate : ∀ w : Fin n, inDegG (expandedEdges rot) (w, 0) = inDeg E w := by
    intro w
    have hfm : inDegG (expandedEdges rot) (w, 0) =
        sumNat (List.finRange n)
          (fun v => inDegG (gadgetEdges v (splitCyclicArcs (rot v)).1 (splitCyclicArcs (rot v)).2) (w, 0)) :=
      filter_flatMap_length (List.finRange n) _ _
    rw [hfm]
    have hc : sumNat (List.finRange n)
          (fun v => inDegG (gadgetEdges v (splitCyclicArcs (rot v)).1 (splitCyclicArcs (rot v)).2) (w, 0)) =
        sumNat (List.finRange n) (fun v => (E.filter (fun e => e.1 == v && e.2 == w)).length) := by
      apply sumNat_congr
      intro v _
      have hg := (gadgetEdges_spec v (splitCyclicArcs (rot v)).1 (splitCyclicArcs (rot v)).2).2.2.1 w
      have hs := (splitCyclicArcs_spec (rot v) (by rw [hrotInLen v]; exact hfanIn v)).1
      rcases hs with ⟨pre, suf, h1, h2⟩
      rw [hg, h2, ← hrotOut v w, h1, List.filter_append, List.filter_append,
          List.length_append, List.length_append, Nat.add_comm]
    rw [hc, sumNat_edge_inDeg E w]
  have hOutAll : ∀ u : ExpVert n, outDegG (expandedEdges rot) u ≤ 2 := by
    intro u
    have hfm : outDegG (expandedEdges rot) u =
        sumNat (List.finRange n)
          (fun v => outDegG (gadgetEdges v (splitCyclicArcs (rot v)).1 (splitCyclicArcs (rot v)).2) u) :=
      filter_flatMap_length (List.finRange n) _ _
    rw [hfm]
    have hsingle := sumNat_single_fin n u.1
      (fun v => outDegG (gadgetEdges v (splitCyclicArcs (rot v)).1 (splitCyclicArcs (rot v)).2) u)
      (fun v hv => ((gadgetEdges_spec v (splitCyclicArcs (rot v)).1 (splitCyclicArcs (rot v)).2).1 u).2
        (fun h => hv h.symm))
    rw [hsingle]
    exact ((gadgetEdges_spec u.1 (splitCyclicArcs (rot u.1)).1 (splitCyclicArcs (rot u.1)).2).1 u).1 rfl
  have hInAll : ∀ u : ExpVert n, inDegG (expandedEdges rot) u ≤ 2 := by
    intro u
    cases hidx : u.2 with
    | zero =>
      have hu : u = (u.1, 0) := by cases u; dsimp only at hidx; subst hidx; rfl
      rw [hu, hInGate u.1]
      exact hfanIn u.1
    | succ k =>
      have hu1 : 1 ≤ u.2 := by omega
      have hfm : inDegG (expandedEdges rot) u =
          sumNat (List.finRange n)
            (fun v => inDegG (gadgetEdges v (splitCyclicArcs (rot v)).1 (splitCyclicArcs (rot v)).2) u) :=
        filter_flatMap_length (List.finRange n) _ _
      rw [hfm]
      have hsingle := sumNat_single_fin n u.1
        (fun v => inDegG (gadgetEdges v (splitCyclicArcs (rot v)).1 (splitCyclicArcs (rot v)).2) u)
        (fun v hv => ((gadgetEdges_spec v (splitCyclicArcs (rot v)).1 (splitCyclicArcs (rot v)).2).2.1 u hu1).2
          (fun h => hv h.symm))
      rw [hsingle]
      have hle1 := ((gadgetEdges_spec u.1 (splitCyclicArcs (rot u.1)).1 (splitCyclicArcs (rot u.1)).2).2.1 u hu1).1 rfl
      omega
  have hEdge : E.length ≤ 2 * n := by
    have hhs := (directed_handshaking E).1
    have hle := sumNat_le (List.finRange n) (inDeg E) (fun _ => 2) (fun v _ => hfanIn v)
    rw [hhs, sumNat_const, List.length_finRange] at hle
    omega
  have hVlen : (expandedVerts E).length = sumNat (List.finRange n) (fun v => 1 + (outDeg E v - 2)) := by
    simp only [expandedVerts, flatMap_length, List.length_map, List.length_range]
  have hsizeLe : sumNat (List.finRange n) (fun v => 1 + (outDeg E v - 2)) ≤ n + E.length := by
    have h1 := sumNat_le (List.finRange n)
      (fun v => 1 + (outDeg E v - 2)) (fun v => 1 + outDeg E v) (fun _ _ => by omega)
    have h2 : sumNat (List.finRange n) (fun v => 1 + outDeg E v) = n + E.length := by
      rw [sumNat_add, sumNat_const, List.length_finRange, Nat.mul_one, (directed_handshaking E).2]
    omega
  refine ⟨expandedVerts_nodup E, ?_, ?_, hInGate, ?_, ?_, hEdge, hVlen,
          by rw [hVlen]; exact hsizeLe, by omega⟩
  · intro e he
    simp only [expandedEdges, List.mem_flatMap] at he
    rcases he with ⟨v, _, hv⟩
    have hs := (splitCyclicArcs_spec (rot v) (by rw [hrotInLen v]; exact hfanIn v)).2.1
    have hend := (gadgetEdges_spec v (splitCyclicArcs (rot v)).1 (splitCyclicArcs (rot v)).2).2.2.2.2 e hv
    rw [hs, hrotOutLen v] at hend
    rcases hend with ⟨⟨h1a, h1b⟩, h2⟩
    constructor
    · rw [mem_expandedVerts_iff, h1a]; exact h1b
    · rcases h2 with h0 | ⟨h2a, _, h2c⟩
      · rw [mem_expandedVerts_iff, h0]; omega
      · rw [mem_expandedVerts_iff, h2a]; exact h2c
  · intro u
    have hi := hInAll u
    have ho := hOutAll u
    exact ⟨hi, ho, by omega⟩
  · intro v
    have hs := (splitCyclicArcs_spec (rot v) (by rw [hrotInLen v]; exact hfanIn v)).1
    have hg := (gadgetEdges_spec v (splitCyclicArcs (rot v)).1 (splitCyclicArcs (rot v)).2).2.2.2.1
    rcases hs with ⟨pre, suf, h1, h2⟩
    exact ⟨pre, suf, h1, by rw [hg, h2]⟩
  · intro v
    exact (splitCyclicArcs_spec (rot v) (by rw [hrotInLen v]; exact hfanIn v)).2.2

-- ============================================================================
-- Section 4: Exact Universal Exponent-Dominance Hierarchy
--            (`thm_exponent_dominance_hierarchy`)
-- ============================================================================

/-- Exact nonnegative rational `num / den` (`den > 0`) compared via cross-multiplication. -/
structure RatNN where
  num    : Nat
  den    : Nat
  denPos : 0 < den

def RatNN.lt (p q : RatNN) : Prop := p.num * q.den < q.num * p.den
def RatNN.le (p q : RatNN) : Prop := p.num * q.den ≤ q.num * p.den
def RatNN.eq (p q : RatNN) : Prop := p.num * q.den = q.num * p.den

theorem RatNN.lt_trans {p q r : RatNN} (hpq : RatNN.lt p q) (hqr : RatNN.lt q r) :
    RatNN.lt p r := by
  unfold RatNN.lt at *
  have h1 : p.num * q.den * r.den < q.num * p.den * r.den :=
    Nat.mul_lt_mul_of_pos_right hpq r.denPos
  have h2 : q.num * r.den * p.den < r.num * q.den * p.den :=
    Nat.mul_lt_mul_of_pos_right hqr p.denPos
  have hmid : q.num * p.den * r.den = q.num * r.den * p.den := by
    rw [Nat.mul_assoc, Nat.mul_comm p.den r.den, ← Nat.mul_assoc]
  have hcomb : p.num * r.den * q.den < r.num * p.den * q.den := by
    have hl : p.num * q.den * r.den = p.num * r.den * q.den := by
      rw [Nat.mul_assoc, Nat.mul_comm q.den r.den, ← Nat.mul_assoc]
    have hr : r.num * q.den * p.den = r.num * p.den * q.den := by
      rw [Nat.mul_assoc, Nat.mul_comm q.den p.den, ← Nat.mul_assoc]
    omega
  exact Nat.lt_of_mul_lt_mul_right hcomb

/-- Exact Paper 10 space exponents (`T^α` and `(log T)^β`). -/
def expPlanar : RatNN := ⟨2, 5, by omega⟩
def expLiptonTarjan : RatNN := ⟨1, 2, by omega⟩
def expSingleHead (d : Nat) : RatNN := ⟨2 * d, 3 * d + 2, by omega⟩
def expSparseEpoch : RatNN := ⟨2, 3, by omega⟩
def expWilliams (d : Nat) : RatNN := ⟨d, d + 1, by omega⟩
def expLogSparseEpoch : RatNN := ⟨1, 3, by omega⟩
def expLogWilliams2D : RatNN := ⟨2, 3, by omega⟩
def expSepSpace (p q : Nat) (hq : 0 < q) : RatNN := ⟨2 * p, 2 * q + p, by omega⟩

/-- **Flagship Theorem 6 (`thm_exponent_dominance_hierarchy`):**
    Complete universal exponent-dominance hierarchy across ALL dimensions `d : Nat`:
      (1) Planar / Fixed-Genus (`2/5`) strictly beats Lipton–Tarjan / Williams-1D (`1/2`),
          matching `expSingleHead 1 = 2/5` and `expWilliams 1 = 1/2`.
      (2) Single-head `d`-D (`2d/(3d+2)`, Paper 10 Thm 1.3(1)) strictly beats Universal `2/3`
          for ALL `d : Nat`, strictly beats Williams Thm 1.5 (`d/(d+1)`) for ALL `d ≥ 1`,
          and is strictly increasing in `d`.
      (3) Universal `2/3` (Paper 10 Thm 1.3(2)) strictly beats Williams Thm 1.5 (`d/(d+1)`) for
          ALL `d ≥ 3`, and at `d = 2` matches `2/3` while strictly shaving `log^(1/3) T`
          (`1/3 < 2/3`).
      (4) Oblivious (Paper 10 Thm 1.4, `1/2`) strictly beats `2/3` and strictly beats
          Williams Thm 1.5 for ALL `d ≥ 2`.
      (5) Exact separator-to-space threshold: `2γ/(2+γ) < 1/2 ↔ γ < 2/3` for all `γ = p/q`. -/
theorem thm_exponent_dominance_hierarchy :
    (RatNN.lt expPlanar expLiptonTarjan ∧
      RatNN.eq (expSingleHead 1) expPlanar ∧
      RatNN.eq (expWilliams 1) expLiptonTarjan) ∧
    (∀ d : Nat, RatNN.lt (expSingleHead d) expSparseEpoch) ∧
    (∀ d : Nat, 1 ≤ d → RatNN.lt (expSingleHead d) (expWilliams d)) ∧
    (∀ d : Nat, RatNN.lt (expSingleHead d) (expSingleHead (d + 1))) ∧
    (∀ d : Nat, 3 ≤ d → RatNN.lt expSparseEpoch (expWilliams d)) ∧
    (RatNN.eq expSparseEpoch (expWilliams 2) ∧ RatNN.lt expLogSparseEpoch expLogWilliams2D) ∧
    (RatNN.lt expLiptonTarjan expSparseEpoch ∧
      ∀ d : Nat, 2 ≤ d → RatNN.lt expLiptonTarjan (expWilliams d)) ∧
    (∀ (p q : Nat) (hq : 0 < q),
      RatNN.lt (expSepSpace p q hq) expLiptonTarjan ↔ RatNN.lt ⟨p, q, hq⟩ expSparseEpoch) := by
  refine ⟨⟨by simp [RatNN.lt, expPlanar, expLiptonTarjan],
           by simp [RatNN.eq, expSingleHead, expPlanar],
           by simp [RatNN.eq, expWilliams, expLiptonTarjan]⟩,
          ?_, ?_, ?_, ?_,
          ⟨by simp [RatNN.eq, expSparseEpoch, expWilliams],
           by simp [RatNN.lt, expLogSparseEpoch, expLogWilliams2D]⟩,
          ⟨by simp [RatNN.lt, expLiptonTarjan, expSparseEpoch], ?_⟩, ?_⟩
  · intro d
    simp only [RatNN.lt, expSingleHead, expSparseEpoch]
    omega
  · intro d hd
    simp only [RatNN.lt, expSingleHead, expWilliams]
    have h1 : 2 * d * (d + 1) = 2 * (d * d) + 2 * d := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    have h2 : d * (3 * d + 2) = 3 * (d * d) + 2 * d := by
      rw [Nat.mul_add, Nat.mul_comm d (3 * d), Nat.mul_assoc, Nat.mul_comm d 2]
    have hsq : 1 ≤ d * d := Nat.mul_pos hd hd
    omega
  · intro d
    simp only [RatNN.lt, expSingleHead]
    have h6 : 2 * d * (3 * d) = 6 * (d * d) := by
      calc 2 * d * (3 * d) = (2 * 3) * (d * d) := by ac_rfl
        _ = 6 * (d * d) := rfl
    have h1 : 2 * d * (3 * (d + 1) + 2) = 6 * (d * d) + 10 * d := by
      have : 3 * (d + 1) + 2 = 3 * d + 5 := by omega
      rw [this, Nat.mul_add, h6]
      omega
    have h2 : 2 * (d + 1) * (3 * d + 2) = 6 * (d * d) + 10 * d + 4 := by
      have hl : 2 * (d + 1) = 2 * d + 2 := by omega
      rw [hl, Nat.add_mul, Nat.mul_add, Nat.mul_add, h6]
      omega
    omega
  · intro d hd
    simp only [RatNN.lt, expSparseEpoch, expWilliams]
    omega
  · intro d hd
    simp only [RatNN.lt, expLiptonTarjan, expWilliams]
    omega
  · intro p q hq
    simp only [RatNN.lt, expSepSpace, expLiptonTarjan, expSparseEpoch]
    omega

-- ============================================================================
-- Section 5: 3-Term Saddle-Point Equivalence & Bounded-Genus Euler Arithmetic
-- ============================================================================

private theorem nat_pow_lt_pow_of_lt {a b : Nat} (h : a < b) :
    ∀ k : Nat, 1 ≤ k → a ^ k < b ^ k
  | 0, hk => by omega
  | 1, _ => by simpa using h
  | k + 2, _ => by
    have ih : a ^ (k + 1) < b ^ (k + 1) := nat_pow_lt_pow_of_lt h (k + 1) (by omega)
    calc a ^ (k + 2)
        = a ^ (k + 1) * a := Nat.pow_succ a (k + 1)
      _ ≤ a ^ (k + 1) * b := Nat.mul_le_mul_left _ (Nat.le_of_lt h)
      _ < b ^ (k + 1) * b := Nat.mul_lt_mul_of_pos_right ih (by omega)
      _ = b ^ (k + 2) := (Nat.pow_succ b (k + 1)).symm

private theorem nat_le_of_pow_le {a b k : Nat} (hk : 1 ≤ k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hlt : b < a := by omega
    have hp := nat_pow_lt_pow_of_lt hlt k hk
    omega

/-- **Flagship Theorem 7 (`thm_saddle_balance`):**
    Universal product/AM-GM optimality for ALL `T, L : Nat`, exact 3-term saddle-point
    equalization on perfect-power `(T, L)`, and unique exponent-system solution for:
      (1) Bit-RAM / `d`-D TM (Thm 1.3): universal `T^2 L ≤ M^3` for ALL `T, L`, plus exact
          equalization of `(b, T*L/u, T*u/b)` at `T^(2/3) L^(1/3)`.
      (2) Word-RAM (Thm 1.3): universal `T^2 L^3 ≤ M^3` for ALL `T, L`, plus exact
          equalization of `(b*L, T*L/u, T*u*L/b)` at `T^(2/3) L`.
      (3) Planar-CVP (Thm 1.2): universal `T^2 L ≤ M^5` for ALL `T, L`, plus exact
          equalization `B^5 = T^2 L`.
      (4) Unique solution `(2, 1, 1, 2)` to the 3x-cleared sparse-epoch exponent balance system. -/
theorem thm_saddle_balance :
    -- (0) Universal product lower bounds for ALL `T, L : Nat` (no perfect-power restriction!)
    ((∀ T L b' u' M : Nat, 1 ≤ b' → 1 ≤ u' →
        b' ≤ M → T * L ≤ M * u' → T * u' ≤ M * b' → T ^ 2 * L ≤ M ^ 3) ∧
     (∀ T L b' u' M : Nat, 1 ≤ b' → 1 ≤ u' →
        b' * L ≤ M → T * L ≤ M * u' → T * u' * L ≤ M * b' → T ^ 2 * L ^ 3 ≤ M ^ 3) ∧
     (∀ T L B' M : Nat,
        B' ≤ M → T ^ 2 * L ≤ M ^ 2 * B' ^ 3 → T ^ 2 * L ≤ M ^ 5)) ∧
    -- (1) Bit-RAM / d-D TM exact equalization & cube-root optimality
    (∀ t ℓ : Nat, 1 ≤ t → 1 ≤ ℓ →
      let T := t ^ 3; let L := ℓ ^ 3
      let b := t ^ 2 * ℓ; let u := t * ℓ ^ 2; let opt := t ^ 2 * ℓ
      b = opt ∧
      T * L = opt * u ∧ (T * L) / u = opt ∧ (T * L) % u = 0 ∧
      T * u = opt * b ∧ (T * u) / b = opt ∧ (T * u) % b = 0 ∧
      (∀ b' u' M : Nat, 1 ≤ b' → 1 ≤ u' →
        b' ≤ M → T * L ≤ M * u' → T * u' ≤ M * b' →
        T ^ 2 * L ≤ M ^ 3 ∧ opt ≤ M)) ∧
    -- (2) Word-RAM exact equalization & cube-root optimality
    (∀ t L : Nat, 1 ≤ t → 1 ≤ L →
      let T := t ^ 3; let b := t ^ 2; let u := t; let opt := t ^ 2 * L
      b * L = opt ∧
      T * L = opt * u ∧ (T * L) / u = opt ∧ (T * L) % u = 0 ∧
      T * u * L = opt * b ∧ (T * u * L) / b = opt ∧ (T * u * L) % b = 0 ∧
      (∀ b' u' M : Nat, 1 ≤ b' → 1 ≤ u' →
        b' * L ≤ M → T * L ≤ M * u' → T * u' * L ≤ M * b' →
        T ^ 2 * L ^ 3 ≤ M ^ 3 ∧ opt ≤ M)) ∧
    -- (3) Planar-CVP 2-term balance & 5th-root optimality
    (∀ t ℓ : Nat, 1 ≤ t → 1 ≤ ℓ →
      let T := t ^ 5; let L := ℓ ^ 5; let B := t ^ 2 * ℓ
      B ^ 5 = T ^ 2 * L ∧
      (∀ B' M : Nat, B' ≤ M → T ^ 2 * L ≤ M ^ 2 * B' ^ 3 →
        T ^ 2 * L ≤ M ^ 5 ∧ B ≤ M)) ∧
    -- (4) Exact uniqueness of 3x-cleared sparse-epoch exponents `(2/3, 1/3, 1/3, 2/3)`
    (∀ βT βL υT υL : Int,
      (βT = 3 - υT ∧ βT = 3 + υT - βT ∧ βL = 3 - υL ∧ βL = υL - βL) ↔
      (βT = 2 ∧ βL = 1 ∧ υT = 1 ∧ υL = 2)) := by
  have huniv1 : ∀ T L b' u' M : Nat, 1 ≤ b' → 1 ≤ u' →
      b' ≤ M → T * L ≤ M * u' → T * u' ≤ M * b' → T ^ 2 * L ≤ M ^ 3 := by
    intro T L b' u' M hb' hu' h1 h2 h3
    have hbu_pos : 0 < b' * u' := Nat.mul_pos hb' hu'
    have hprod : T ^ 2 * L * (b' * u') ≤ M ^ 3 * (b' * u') := by
      have hlhs : T ^ 2 * L * (b' * u') = b' * (T * L) * (T * u') := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      have hrhs : M ^ 3 * (b' * u') = M * (M * u') * (M * b') := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      rw [hlhs, hrhs]
      exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    exact Nat.le_of_mul_le_mul_right hprod hbu_pos
  have huniv2 : ∀ T L b' u' M : Nat, 1 ≤ b' → 1 ≤ u' →
      b' * L ≤ M → T * L ≤ M * u' → T * u' * L ≤ M * b' → T ^ 2 * L ^ 3 ≤ M ^ 3 := by
    intro T L b' u' M hb' hu' h1 h2 h3
    have hbu_pos : 0 < b' * u' := Nat.mul_pos hb' hu'
    have hprod : T ^ 2 * L ^ 3 * (b' * u') ≤ M ^ 3 * (b' * u') := by
      have hlhs : T ^ 2 * L ^ 3 * (b' * u') = (b' * L) * (T * L) * (T * u' * L) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      have hrhs : M ^ 3 * (b' * u') = M * (M * u') * (M * b') := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      rw [hlhs, hrhs]
      exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    exact Nat.le_of_mul_le_mul_right hprod hbu_pos
  have huniv3 : ∀ T L B' M : Nat,
      B' ≤ M → T ^ 2 * L ≤ M ^ 2 * B' ^ 3 → T ^ 2 * L ≤ M ^ 5 := by
    intro T L B' M hBM h2
    have hB3 : B' ^ 3 ≤ M ^ 3 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul hBM hBM) hBM
    have hm : M ^ 2 * B' ^ 3 ≤ M ^ 2 * M ^ 3 := Nat.mul_le_mul_left _ hB3
    have hpow : M ^ 2 * M ^ 3 = M ^ 5 := by rw [← Nat.pow_add]
    omega
  refine ⟨⟨huniv1, huniv2, huniv3⟩, ?_, ?_, ?_, ?_⟩
  · intro t ℓ ht hℓ
    dsimp only
    have hu_pos : 0 < t * ℓ ^ 2 := Nat.mul_pos ht (Nat.pow_pos hℓ)
    have hb_pos : 0 < t ^ 2 * ℓ := Nat.mul_pos (Nat.pow_pos ht) hℓ
    have hTL : t ^ 3 * ℓ ^ 3 = (t ^ 2 * ℓ) * (t * ℓ ^ 2) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    have hTu : t ^ 3 * (t * ℓ ^ 2) = (t ^ 2 * ℓ) * (t ^ 2 * ℓ) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    have hopt3 : (t ^ 2 * ℓ) ^ 3 = (t ^ 3) ^ 2 * ℓ ^ 3 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    refine ⟨rfl, hTL, by rw [hTL, Nat.mul_div_cancel _ hu_pos],
            by rw [hTL, Nat.mul_mod_left],
            hTu, by rw [hTu, Nat.mul_div_cancel _ hb_pos],
            by rw [hTu, Nat.mul_mod_left], ?_⟩
    intro b' u' M hb' hu' h1 h2 h3
    have hM3 := huniv1 (t ^ 3) (ℓ ^ 3) b' u' M hb' hu' h1 h2 h3
    exact ⟨hM3, nat_le_of_pow_le (k := 3) (by omega) (by rw [hopt3]; exact hM3)⟩
  · intro t L ht _
    dsimp only
    have hb_pos : 0 < t ^ 2 := Nat.pow_pos ht
    have hTL : t ^ 3 * L = (t ^ 2 * L) * t := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    have hTuL : t ^ 3 * t * L = (t ^ 2 * L) * t ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    have hopt3 : (t ^ 2 * L) ^ 3 = (t ^ 3) ^ 2 * L ^ 3 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    refine ⟨rfl, hTL, by rw [hTL, Nat.mul_div_cancel _ ht],
            by rw [hTL, Nat.mul_mod_left],
            hTuL, by rw [hTuL, Nat.mul_div_cancel _ hb_pos],
            by rw [hTuL, Nat.mul_mod_left], ?_⟩
    intro b' u' M hb' hu' h1 h2 h3
    have hM3 := huniv2 (t ^ 3) L b' u' M hb' hu' h1 h2 h3
    exact ⟨hM3, nat_le_of_pow_le (k := 3) (by omega) (by rw [hopt3]; exact hM3)⟩
  · intro t ℓ _ _
    dsimp only
    have hB5 : (t ^ 2 * ℓ) ^ 5 = (t ^ 5) ^ 2 * ℓ ^ 5 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    refine ⟨hB5, ?_⟩
    intro B' M hBM h2
    have hM5 := huniv3 (t ^ 5) (ℓ ^ 5) B' M hBM h2
    exact ⟨hM5, nat_le_of_pow_le (k := 5) (by omega) (by rw [hB5]; exact hM5)⟩
  · intro βT βL υT υL; omega

-- ----------------------------------------------------------------------------
-- Section 5B: Bounded-Genus Euler Characteristic Planarization (Paper 10 Lem 3.3)
--             & Embedding-Free Separator Bounds (Paper 10 Lem 3.4)
-- ----------------------------------------------------------------------------

/-- Exact integer ceiling square root `⌈√m⌉` via pure-core `Nat.sqrt`. -/
def ceilSqrt (m : Nat) : Nat :=
  if m = 0 then 0
  else
    let r := Nat.sqrt m
    if r * r = m then r else r + 1

theorem ceilSqrt_spec (m : Nat) (hm : 1 ≤ m) :
    1 ≤ ceilSqrt m ∧
    (ceilSqrt m - 1) * (ceilSqrt m - 1) < m ∧
    m ≤ ceilSqrt m * ceilSqrt m := by
  have hm0 : m ≠ 0 := by omega
  have hle : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
  have hlt : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
  simp only [ceilSqrt, hm0, ↓reduceIte]
  by_cases heq : Nat.sqrt m * Nat.sqrt m = m
  · simp only [heq, ↓reduceIte]
    have hr1 : 1 ≤ Nat.sqrt m := by
      cases h : Nat.sqrt m with
      | zero => rw [h] at heq; simp at heq; omega
      | succ _ => omega
    have hlt' : (Nat.sqrt m - 1) * (Nat.sqrt m - 1) < Nat.sqrt m * Nat.sqrt m := by
      have h1 : Nat.sqrt m - 1 < Nat.sqrt m := by omega
      have h2 : (Nat.sqrt m - 1) * (Nat.sqrt m - 1) ≤ (Nat.sqrt m - 1) * Nat.sqrt m :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt h1)
      have h3 : (Nat.sqrt m - 1) * Nat.sqrt m < Nat.sqrt m * Nat.sqrt m :=
        Nat.mul_lt_mul_of_pos_right h1 hr1
      omega
    exact ⟨hr1, by omega, by omega⟩
  · simp only [heq, ↓reduceIte]
    have hstrict : Nat.sqrt m * Nat.sqrt m < m := by omega
    refine ⟨by omega, ?_, by omega⟩
    have hsub : Nat.sqrt m + 1 - 1 = Nat.sqrt m := by omega
    rw [hsub]
    exact hstrict

/-- BFS light-level pigeonhole lemma (Paper 10 Lemma 3.4 / Lipton–Tarjan):
    If `D ≥ 1` disjoint BFS levels contain at most `m ≤ D^2` vertices in total,
    at least one level has size `≤ D`. -/
theorem exists_light_level (levels : List Nat) (D m : Nat)
    (hD : 1 ≤ D) (hlen : levels.length = D)
    (hsum : sumNat levels id ≤ m) (hm : m ≤ D * D) :
    ∃ sz ∈ levels, sz ≤ D := by
  have hall : ∀ (L : List Nat), (∀ x ∈ L, D + 1 ≤ x) → L.length * (D + 1) ≤ sumNat L id := by
    intro L
    induction L with
    | nil => intro _; simp [sumNat]
    | cons x xs ih =>
      intro h
      have hx : D + 1 ≤ x := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [sumNat, id, List.length_cons, Nat.succ_mul] at hxs ⊢
      omega
  by_cases hex : ∃ sz ∈ levels, sz ≤ D
  · exact hex
  · exfalso
    have hge : ∀ x ∈ levels, D + 1 ≤ x := by
      intro x hx
      by_cases hle : x ≤ D
      · exact absurd ⟨x, hx, hle⟩ hex
      · omega
    have hbig := hall levels hge
    rw [hlen, Nat.mul_add, Nat.mul_one] at hbig
    omega

/-- Disjoint 3-way partition counting over a finite edge set `Fin E` classified into
    primal spanning tree `T` (`0`), dual spanning tree `C*` (`1`), and cotree `X` (`2`). -/
def countRole {E : Nat} (role : Fin E → Fin 3) (r : Fin 3) : Nat :=
  ((List.finRange E).filter (fun e => role e == r)).length

theorem countRole_partition {E : Nat} (role : Fin E → Fin 3) :
    countRole role 0 + countRole role 1 + countRole role 2 = E := by
  have hgen : ∀ (L : List (Fin E)),
      (L.filter (fun e => role e == 0)).length +
      (L.filter (fun e => role e == 1)).length +
      (L.filter (fun e => role e == 2)).length = L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons e es ih =>
      simp only [List.filter_cons, List.length_cons]
      have h012 : role e = 0 ∨ role e = 1 ∨ role e = 2 := by
        match role e with
        | ⟨0, _⟩ => exact Or.inl rfl
        | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
        | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
      rcases h012 with h | h | h
      · rw [h]; simp; omega
      · rw [h]; simp; omega
      · rw [h]; simp; omega
  simpa [countRole, List.length_finRange] using hgen (List.finRange E)

/-- **Flagship Theorem 8 (`thm_euler_genus_planarization_bound`):**
    Exact tree–cotree Euler-characteristic edge-partition arithmetic (Paper 10 Lem 3.3) and
    BFS light-level pigeonhole-derived separator bounds (Paper 10 Lemma 3.4):
      (1) Finite tree–cotree edge partition & Euler-characteristic arithmetic (Lem 3.3):
          Given any finite edge set `Fin E` partitioned by `role : Fin E → Fin 3` into
          spanning tree `T` (`|T| = V - 1`), dual spanning tree `C*` (`|C*| = F - 1`),
          and cotree `X`, satisfying cellular Euler's formula `V - E + F = 2 - g̃`,
          exact partition counting proves `|X| = g̃`, `χ(N) = 1 - g̃`, `χ(M) = 1`, and
          surface-classification arithmetic `2 - g̃_M - b = χ(M)` (`b ≥ 1`) uniquely
          forces `g̃_M = 0` and `b = 1`! *(Scope note: cellularity, subtree edge count
          `|E(T_L)| = V_L - 1`, and the homeomorphism `M ≅ D^2` come from standard
          surface topology; Lean mechanizes the finite edge-partition counting and
          exact Euler-characteristic cutting arithmetic.)*
      (2) Exact `ceilSqrt` bounds and BFS light-level pigeonhole (`exists_light_level`).
      (3) Wired BFS light-level separator existence bounds (Paper 10 Lemma 3.4):
          For ALL `m ≥ 1` (`D := ⌈√m⌉`) and ANY two BFS level-size windows `winA, winB`
          of length `D` with `∑ winA ≤ m` and `∑ winB ≤ m`, invokes `ceilSqrt_spec` AND
          `exists_light_level` to prove existence of light cut-levels `sa ∈ winA`,
          `sb ∈ winB` (`sa ≤ D`, `sb ≤ D`) achieving:
            - Orientable genus `g`: `sa + sb + r * (2D - 1) + spl ≤ (10 + 8g) * ⌈√m⌉`
            - Euler genus `g̃`:     `sa + sb + r * (2D - 1) + spl ≤ (10 + 4g̃) * ⌈√m⌉`
            - Planar 3-path (`g=0`): **STRICT** `sa + sb + 3 * (2D - 1) < 8 * ⌈√m⌉`! -/
theorem thm_euler_genus_planarization_bound :
    -- (1) Finite tree–cotree edge-partition counting & Euler-characteristic arithmetic
    (∀ (V E F gTilde VL gM b : Nat) (role : Fin E → Fin 3),
      1 ≤ V → 1 ≤ F → 1 ≤ VL → 1 ≤ b →
      (V : Int) - (E : Int) + (F : Int) = 2 - (gTilde : Int) →
      countRole role 0 = V - 1 →
      countRole role 1 = F - 1 →
      let cardX := countRole role 2
      let chiN : Int := (VL : Int) - (((VL - 1 : Nat) + cardX : Nat) : Int)
      let chiM : Int := (2 - (gTilde : Int)) - chiN
      cardX = gTilde ∧
      chiN = 1 - (gTilde : Int) ∧
      chiM = 1 ∧
      (2 - (gM : Int) - (b : Int) = chiM → gM = 0 ∧ b = 1)) ∧
    -- (2) Exact ceilSqrt specification & BFS light-level pigeonhole
    (∀ m : Nat, 1 ≤ m →
      1 ≤ ceilSqrt m ∧
      (ceilSqrt m - 1) * (ceilSqrt m - 1) < m ∧
      m ≤ ceilSqrt m * ceilSqrt m) ∧
    (∀ (levels : List Nat) (D m : Nat),
      1 ≤ D → levels.length = D → sumNat levels id ≤ m → m ≤ D * D →
      ∃ sz ∈ levels, sz ≤ D) ∧
    -- (3) Wired BFS-window separator existence bounds (using `ceilSqrt_spec` + `exists_light_level`!)
    (∀ (m g r spl : Nat) (winA winB : List Nat), 1 ≤ m →
      let D := ceilSqrt m
      winA.length = D → winB.length = D →
      sumNat winA id ≤ m → sumNat winB id ≤ m →
      r ≤ 4 * g → spl ≤ 8 * D →
      ∃ sa ∈ winA, ∃ sb ∈ winB,
        sa ≤ D ∧ sb ≤ D ∧ sa + sb + r * (2 * D - 1) + spl ≤ (10 + 8 * g) * D) ∧
    (∀ (m gTilde r spl : Nat) (winA winB : List Nat), 1 ≤ m →
      let D := ceilSqrt m
      winA.length = D → winB.length = D →
      sumNat winA id ≤ m → sumNat winB id ≤ m →
      r ≤ 2 * gTilde → spl ≤ 8 * D →
      ∃ sa ∈ winA, ∃ sb ∈ winB,
        sa ≤ D ∧ sb ≤ D ∧ sa + sb + r * (2 * D - 1) + spl ≤ (10 + 4 * gTilde) * D) ∧
    (∀ (m : Nat) (winA winB : List Nat), 1 ≤ m →
      let D := ceilSqrt m
      winA.length = D → winB.length = D →
      sumNat winA id ≤ m → sumNat winB id ≤ m →
      ∃ sa ∈ winA, ∃ sb ∈ winB,
        sa ≤ D ∧ sb ≤ D ∧ sa + sb + 3 * (2 * D - 1) < 8 * D) := by
  refine ⟨?_, ceilSqrt_spec, exists_light_level, ?_, ?_, ?_⟩
  · intro V E F gTilde VL gM b role hV hF hVL hb hEuler hT hC
    dsimp only
    have hpart := countRole_partition role
    refine ⟨by omega, by omega, by omega, fun hSurf => by omega⟩
  · intro m g r spl winA winB hm
    dsimp only
    intro hlenA hlenB hsumA hsumB hr hspl
    let D := ceilSqrt m
    rcases ceilSqrt_spec m hm with ⟨hD1, _, hD2⟩
    rcases exists_light_level winA D m hD1 hlenA hsumA hD2 with ⟨sa, hsaMem, hsa⟩
    rcases exists_light_level winB D m hD1 hlenB hsumB hD2 with ⟨sb, hsbMem, hsb⟩
    refine ⟨sa, hsaMem, sb, hsbMem, hsa, hsb, ?_⟩
    have hr1 : r * (2 * D - 1) ≤ (4 * g) * (2 * D) :=
      Nat.mul_le_mul hr (by omega)
    have h4g : (4 * g) * (2 * D) = (8 * g) * D := by
      calc (4 * g) * (2 * D) = (4 * 2) * (g * D) := by ac_rfl
        _ = (8 * g) * D := by ac_rfl
    have hdist : (10 + 8 * g) * D = 10 * D + (8 * g) * D := Nat.add_mul 10 (8 * g) D
    have hspl' : spl ≤ 8 * D := hspl
    change sa + sb + r * (2 * D - 1) + spl ≤ (10 + 8 * g) * D
    omega
  · intro m gTilde r spl winA winB hm
    dsimp only
    intro hlenA hlenB hsumA hsumB hr hspl
    let D := ceilSqrt m
    rcases ceilSqrt_spec m hm with ⟨hD1, _, hD2⟩
    rcases exists_light_level winA D m hD1 hlenA hsumA hD2 with ⟨sa, hsaMem, hsa⟩
    rcases exists_light_level winB D m hD1 hlenB hsumB hD2 with ⟨sb, hsbMem, hsb⟩
    refine ⟨sa, hsaMem, sb, hsbMem, hsa, hsb, ?_⟩
    have hr1 : r * (2 * D - 1) ≤ (2 * gTilde) * (2 * D) :=
      Nat.mul_le_mul hr (by omega)
    have h2g : (2 * gTilde) * (2 * D) = (4 * gTilde) * D := by
      calc (2 * gTilde) * (2 * D) = (2 * 2) * (gTilde * D) := by ac_rfl
        _ = (4 * gTilde) * D := by ac_rfl
    have hdist : (10 + 4 * gTilde) * D = 10 * D + (4 * gTilde) * D := Nat.add_mul 10 (4 * gTilde) D
    have hspl' : spl ≤ 8 * D := hspl
    change sa + sb + r * (2 * D - 1) + spl ≤ (10 + 4 * gTilde) * D
    omega
  · intro m winA winB hm
    dsimp only
    intro hlenA hlenB hsumA hsumB
    let D := ceilSqrt m
    rcases ceilSqrt_spec m hm with ⟨hD1, _, hD2⟩
    rcases exists_light_level winA D m hD1 hlenA hsumA hD2 with ⟨sa, hsaMem, hsa⟩
    rcases exists_light_level winB D m hD1 hlenB hsumB hD2 with ⟨sb, hsbMem, hsb⟩
    refine ⟨sa, hsaMem, sb, hsbMem, hsa, hsb, ?_⟩
    change sa + sb + 3 * (2 * D - 1) < 8 * D
    omega

end GeometricCatalyticSimulation

-- ============================================================================
-- Axiom Verification (Standard Lean 4 Core Axioms Only, Zero `sorryAx`)
-- ============================================================================

#print axioms GeometricCatalyticSimulation.thm_char2_catalytic_extraction
#print axioms GeometricCatalyticSimulation.thm_three_bank_restoration
#print axioms GeometricCatalyticSimulation.thm_sparse_epoch_degree_bound
#print axioms GeometricCatalyticSimulation.thm_five_vertex_directed_boundary
#print axioms GeometricCatalyticSimulation.thm_planar_fanout_size_degree
#print axioms GeometricCatalyticSimulation.thm_exponent_dominance_hierarchy
#print axioms GeometricCatalyticSimulation.thm_saddle_balance
#print axioms GeometricCatalyticSimulation.thm_euler_genus_planarization_bound
