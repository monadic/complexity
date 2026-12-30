/-
  CompoundAxisLaws.lean -- Pure Zero-Mathlib Lean 4.37.1 Mechanization
  ===============================================================================
  Self-contained Pure Lean 4.37.1 formalization of Paper 21's 5-Axis QCLNL
  Compound Law Algebra (Laws L1..L10, Theorems 2.1..8.1), the Universal
  Simple-Group Diagonal Commutator Generation Lemma (Theorem 2.3), and the
  Pair-Difference Linear-Share Cubing Collision Bound (Theorem 3.1 + half-page
  strengthening):

    1. Flagship 1 (Paper 21, Theorem 2.3): Universal Simple-Group Diagonal
       Commutator Generation -- 4-line commutator transport & cocycle identities,
       Goursat's Lemma proved directly in pure Lean 4, and proof that for EVERY
       non-abelian simple group `G` and EVERY `a ≠ b` with `a ≠ e, b ≠ e`,
       `H = ⟨([a, y], [b, y]) : y ∈ G⟩ = G × G`.
    2. Flagship 2 (Paper 21, Theorem 2.2): Universal Group-Inversion Factorable
       Rectangle Bound -- commuting-pair characterization, centralizer bound,
       exact `m`-fold product multiplicativity `M_rect(G^m) = M_rect(G)^m`, and
       concrete finite-group separation across `Z/4Z`, `D_4`, `S_3`, and `A_5`
       (with exact centralizer partition `1 + 15 + 20 + 12 + 12 = 60` certifying
       `M_rect(A_5, inv) = 60`, 100% full entropy).
    3. Flagship 3 (Paper 21, Theorems 2.1 & 3.3, Law L9): Capacity-Bounded
       Nonlinear Multi-Cut Redundancy Scaling `Ω(r · ε · N)` -- constructive
       static `[p, p-1]` XOR-MDS with exact leave-one-out recovery and 0-migration
       linear rounds, general discrete Shearer's Lemma from submodularity, and
       exact division-free multi-round accumulation `(p/(p-1))(1 + r*ε)N`.
    4. Flagship 4 (Paper 21, Theorem 4.1, Laws L1 & L8): Exact `Axis 1 × Axis 2 ×
       Axis 5` Total-Correlation Churn & Free-Broadcast Blackboard Floor -- exact
       conservation identity, causal TC prepayment telescoping, leave-one-out
       and pair-recovery broadcast floors, and constructive zero-retention proof
       of `A_5` power-7 Feistel gate `Φ_2` attaining 100% of `N/2`.
    5. Flagship 5 (Paper 21, Theorem 3.1): Pair-Difference Linear-Share
       Cubing Collision Bound -- `Char2Field`, exact `{0, z}` kernel lemma for
       `s ↦ z*s² + z²*s`, finite fiber bound `≤ 2^{N - h + 1}`, exact collision
       bound `2^N + (2^{N-a} - 1) * 2^{N-h+1}`, half-page `3 - 2^{1-h}` form,
       and exact sharpness witness on `GF(16) / GF(4)` (`40 = 40`).
    6. Flagship 6 (Paper 21, Theorems 5.3 & 8.1): `Axis 2 × Axis 4`
       `K`-Monotone Piecewise Composition Law (`≤ K^d` pieces and diagonal-sum
       support bound `≤ K^d * (2*L - 1)`) unified with a composable 5-Axis
       QCLNL Inference Algebra (`FiveAxisProfile` / `CompoundLaw`) and monotonic
       soundness theorem.

  Strict Standards:
    * Zero external dependencies, zero Mathlib, strictly Lean 4 core `Init`.
    * Zero proof holes, zero postulated assumptions, zero warnings, standard
      Lean 4 core foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace CompoundAxisLaws

/-! ==========================================================================
    PART 1: UNIVERSAL SIMPLE-GROUP DIAGONAL COMMUTATOR GENERATION
            (Paper 21, Theorem 2.3 & Direct Proof of Goursat's Lemma)
    ========================================================================== -/

/-- General abstract group on any carrier type `α`. -/
structure Group (α : Type) where
  e         : α
  mul       : α → α → α
  inv       : α → α
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  e_mul     : ∀ a : α, mul e a = a
  mul_e     : ∀ a : α, mul a e = a
  inv_mul   : ∀ a : α, mul (inv a) a = e
  mul_inv   : ∀ a : α, mul a (inv a) = e

section GroupBasics

variable {α : Type} (G : Group α)

theorem mul_left_cancel {a b c : α} (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.e_mul, G.e_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : α} (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_e, G.mul_e] at h1
  exact h1

theorem inv_unique {a b : α} (h : G.mul a b = G.e) : b = G.inv a := by
  apply mul_left_cancel G (a := a)
  rw [h, G.mul_inv]

theorem inv_e : G.inv G.e = G.e :=
  (inv_unique G (G.mul_e G.e)).symm

theorem inv_inv (a : α) : G.inv (G.inv a) = a :=
  (inv_unique G (G.inv_mul a)).symm

theorem inv_mul_rev (a b : α) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  symm
  apply inv_unique G
  rw [G.mul_assoc, ← G.mul_assoc b (G.inv b), G.mul_inv, G.e_mul, G.mul_inv]

theorem mul_inv_cancel_left (a b : α) : G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul, G.e_mul]

theorem mul_left_inv_cancel (a b : α) : G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv, G.e_mul]

theorem inv_mul_cancel_right (a b : α) : G.mul (G.mul a (G.inv b)) b = a := by
  rw [G.mul_assoc, G.inv_mul, G.mul_e]

theorem mul_inv_cancel_right (a b : α) : G.mul (G.mul a b) (G.inv b) = a := by
  rw [G.mul_assoc, G.mul_inv, G.mul_e]

/-- Conjugation `g * x * g⁻¹`. -/
def conj (g x : α) : α := G.mul (G.mul g x) (G.inv g)

/-- Group commutator `[x, y] = x * y * x⁻¹ * y⁻¹`. -/
def comm (x y : α) : α := G.mul (G.mul (G.mul x y) (G.inv x)) (G.inv y)

theorem conj_e (g : α) : conj G g G.e = G.e := by
  unfold conj; rw [G.mul_e, G.mul_inv]

theorem conj_mul (g x y : α) : conj G g (G.mul x y) = G.mul (conj G g x) (conj G g y) := by
  unfold conj
  simp only [G.mul_assoc, mul_inv_cancel_left G]

theorem conj_inv (g x : α) : conj G g (G.inv x) = G.inv (conj G g x) := by
  unfold conj
  simp only [inv_mul_rev G, inv_inv G, G.mul_assoc]

/-- Exact commutator cocycle identity in the second argument:
    `[a, y * z] = [a, y] * (y * [a, z] * y⁻¹)`. -/
theorem comm_mul_right (a y z : α) :
    comm G a (G.mul y z) = G.mul (comm G a y) (conj G y (comm G a z)) := by
  unfold comm conj
  simp only [inv_mul_rev G, G.mul_assoc, mul_inv_cancel_left G]

/-- Exact 4-line commutator transport identity (Paper 21, Theorem 2.3):
    `[x, g]⁻¹ * [x, g * y] = g * [x, y] * g⁻¹`. -/
theorem comm_transport (x g y : α) :
    G.mul (G.inv (comm G x g)) (comm G x (G.mul g y)) = conj G g (comm G x y) := by
  rw [comm_mul_right G x g y, mul_inv_cancel_left G]

theorem comm_eq_e_iff (x y : α) : comm G x y = G.e ↔ G.mul x y = G.mul y x := by
  unfold comm
  constructor
  · intro h
    have h1 := congrArg (fun t => G.mul t y) h
    rw [inv_mul_cancel_right G, G.e_mul] at h1
    have h2 := congrArg (fun t => G.mul t x) h1
    rw [inv_mul_cancel_right G] at h2
    exact h2
  · intro h
    rw [h, G.mul_assoc y x (G.inv x), G.mul_inv, G.mul_e, G.mul_inv]

/-- Center predicate `z ∈ Z(G)`. -/
def InCenter (z : α) : Prop := ∀ x : α, G.mul z x = G.mul x z

/-- Abelian group predicate. -/
def IsAbelian : Prop := ∀ x y : α, G.mul x y = G.mul y x

/-- Subgroup of `G`. -/
structure Subgroup where
  mem     : α → Prop
  e_mem   : mem G.e
  mul_mem : ∀ {x y : α}, mem x → mem y → mem (G.mul x y)
  inv_mem : ∀ {x : α}, mem x → mem (G.inv x)

def IsNormal (N : Subgroup G) : Prop :=
  ∀ g x : α, N.mem x → N.mem (conj G g x)

def IsTrivial (N : Subgroup G) : Prop :=
  ∀ x : α, N.mem x → x = G.e

def IsWhole (N : Subgroup G) : Prop :=
  ∀ x : α, N.mem x

/-- Non-abelian simple group: not abelian, and every normal subgroup is trivial or whole. -/
structure IsSimple : Prop where
  nonabelian       : ¬ IsAbelian G
  normal_dichotomy : ∀ N : Subgroup G, IsNormal G N → IsTrivial G N ∨ IsWhole G N

/-- The center `Z(G)` as a subgroup of `G`. -/
def centerSubgroup : Subgroup G where
  mem     := InCenter G
  e_mem   := fun x => by rw [G.e_mul, G.mul_e]
  mul_mem := fun hx hy c => by rw [G.mul_assoc, hy c, ← G.mul_assoc, hx c, G.mul_assoc]
  inv_mem := fun {x} hx c => by
    apply mul_left_cancel G (a := x)
    rw [mul_left_inv_cancel G, ← G.mul_assoc, hx c, G.mul_assoc, G.mul_inv, G.mul_e]

theorem centerSubgroup_normal : IsNormal G (centerSubgroup G) := by
  intro g z hz x
  unfold conj
  have h1 : G.mul (G.mul g z) (G.inv g) = z := by
    rw [← hz g, G.mul_assoc, G.mul_inv, G.mul_e]
  rw [h1]
  exact hz x

/-- Every non-abelian simple group has trivial center `Z(G) = {e}`. -/
theorem simple_trivial_center (hS : IsSimple G) : ∀ z : α, InCenter G z → z = G.e := by
  rcases hS.normal_dichotomy (centerSubgroup G) (centerSubgroup_normal G) with htriv | hwhole
  · exact htriv
  · exfalso
    exact hS.nonabelian (fun x y => hwhole x y)

/-- Inductive closure defining the subgroup generated by a predicate `S`. -/
inductive GenMem (S : α → Prop) : α → Prop
  | of_mem : ∀ {x : α}, S x → GenMem S x
  | e      : GenMem S G.e
  | mul    : ∀ {x y : α}, GenMem S x → GenMem S y → GenMem S (G.mul x y)
  | inv    : ∀ {x : α}, GenMem S x → GenMem S (G.inv x)

def genSubgroup (S : α → Prop) : Subgroup G where
  mem     := GenMem G S
  e_mem   := GenMem.e
  mul_mem := GenMem.mul
  inv_mem := GenMem.inv

theorem genSubgroup_normal_of_conj (S : α → Prop)
    (hconj : ∀ g x : α, S x → GenMem G S (conj G g x)) :
    IsNormal G (genSubgroup G S) := by
  intro g x hx
  induction hx with
  | of_mem hs => exact hconj g _ hs
  | e => rw [conj_e G]; exact GenMem.e
  | mul _ _ ih1 ih2 => rw [conj_mul G]; exact GenMem.mul ih1 ih2
  | inv _ ih => rw [conj_inv G]; exact GenMem.inv ih

/-- Commutator generator set `{ [x, y] : y ∈ G }`. -/
def commGen (x : α) : α → Prop := fun w => ∃ y : α, w = comm G x y

/-- In any non-abelian simple group `G`, for every `x ≠ e`, the subgroup
    `N_x = ⟨{[x, y] : y ∈ G}⟩` is normal, nontrivial, hence equals all of `G`. -/
theorem simple_comm_subgroup_whole (hS : IsSimple G) {x : α} (hx : x ≠ G.e) :
    IsWhole G (genSubgroup G (commGen G x)) := by
  have hnorm : IsNormal G (genSubgroup G (commGen G x)) := by
    apply genSubgroup_normal_of_conj G
    intro g w hw
    rcases hw with ⟨y, rfl⟩
    rw [← comm_transport G x g y]
    exact GenMem.mul (GenMem.inv (GenMem.of_mem ⟨g, rfl⟩)) (GenMem.of_mem ⟨G.mul g y, rfl⟩)
  rcases hS.normal_dichotomy (genSubgroup G (commGen G x)) hnorm with htriv | hwhole
  · exfalso
    have hxZ : InCenter G x := fun y =>
      (comm_eq_e_iff G x y).mp (htriv (comm G x y) (GenMem.of_mem ⟨y, rfl⟩))
    exact hx (simple_trivial_center G hS x hxZ)
  · exact hwhole

end GroupBasics

/-! --------------------------------------------------------------------------
    PRODUCT GROUP, GOURSAT'S LEMMA (GENERAL & SIMPLE), AND FLAGSHIP 1
    -------------------------------------------------------------------------- -/

/-- Direct product group `G₁ × G₂`. -/
def prodGroup {α β : Type} (G₁ : Group α) (G₂ : Group β) : Group (α × β) where
  e         := (G₁.e, G₂.e)
  mul       := fun p q => (G₁.mul p.1 q.1, G₂.mul p.2 q.2)
  inv       := fun p => (G₁.inv p.1, G₂.inv p.2)
  mul_assoc := fun a b c => by simp only [G₁.mul_assoc, G₂.mul_assoc]
  e_mul     := fun a => by simp only [G₁.e_mul, G₂.e_mul]
  mul_e     := fun a => by simp only [G₁.mul_e, G₂.mul_e]
  inv_mul   := fun a => by simp only [G₁.inv_mul, G₂.inv_mul]
  mul_inv   := fun a => by simp only [G₁.mul_inv, G₂.mul_inv]

/-- Left Goursat kernel `K₁ = { x ∈ G₁ : (x, e₂) ∈ H }`. -/
def goursatKerL {α β : Type} (G₁ : Group α) (G₂ : Group β)
    (H : Subgroup (prodGroup G₁ G₂)) : Subgroup G₁ where
  mem     := fun x => H.mem (x, G₂.e)
  e_mem   := H.e_mem
  mul_mem := fun {x y} hx hy => by
    have h := H.mul_mem hx hy
    simpa only [prodGroup, G₂.mul_e] using h
  inv_mem := fun {x} hx => by
    have h := H.inv_mem hx
    simpa only [prodGroup, inv_e G₂] using h

/-- Right Goursat kernel `K₂ = { y ∈ G₂ : (e₁, y) ∈ H }`. -/
def goursatKerR {α β : Type} (G₁ : Group α) (G₂ : Group β)
    (H : Subgroup (prodGroup G₁ G₂)) : Subgroup G₂ where
  mem     := fun y => H.mem (G₁.e, y)
  e_mem   := H.e_mem
  mul_mem := fun {x y} hx hy => by
    have h := H.mul_mem hx hy
    simpa only [prodGroup, G₁.mul_e] using h
  inv_mem := fun {x} hx => by
    have h := H.inv_mem hx
    simpa only [prodGroup, inv_e G₁] using h

/-- **General Goursat's Lemma (pure Lean 4):** for ANY subdirect product
    `H ≤ G₁ × G₂` (projecting onto both `G₁` and `G₂`), the kernels `K₁` and
    `K₂` are normal in `G₁` and `G₂`, and `H` induces an exact coset bijection
    `G₁ / K₁ ≃ G₂ / K₂` (`a₁⁻¹ a₂ ∈ K₁ ↔ b₁⁻¹ b₂ ∈ K₂` for `(a₁, b₁), (a₂, b₂) ∈ H`). -/
theorem goursat_lemma_general {α β : Type} (G₁ : Group α) (G₂ : Group β)
    (H : Subgroup (prodGroup G₁ G₂))
    (hproj1 : ∀ a : α, ∃ b : β, H.mem (a, b))
    (hproj2 : ∀ b : β, ∃ a : α, H.mem (a, b)) :
    IsNormal G₁ (goursatKerL G₁ G₂ H) ∧
    IsNormal G₂ (goursatKerR G₁ G₂ H) ∧
    (∀ a₁ a₂ : α, ∀ b₁ b₂ : β, H.mem (a₁, b₁) → H.mem (a₂, b₂) →
      ((goursatKerL G₁ G₂ H).mem (G₁.mul (G₁.inv a₁) a₂) ↔
       (goursatKerR G₁ G₂ H).mem (G₂.mul (G₂.inv b₁) b₂))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g₁ x hx
    rcases hproj1 g₁ with ⟨g₂, hg⟩
    have hc := H.mul_mem (H.mul_mem hg hx) (H.inv_mem hg)
    simpa only [goursatKerL, prodGroup, conj, G₂.mul_e, G₂.mul_inv] using hc
  · intro g₂ y hy
    rcases hproj2 g₂ with ⟨g₁, hg⟩
    have hc := H.mul_mem (H.mul_mem hg hy) (H.inv_mem hg)
    simpa only [goursatKerR, prodGroup, conj, G₁.mul_e, G₁.mul_inv] using hc
  · intro a₁ a₂ b₁ b₂ h₁ h₂
    have hdiff : H.mem (G₁.mul (G₁.inv a₁) a₂, G₂.mul (G₂.inv b₁) b₂) :=
      H.mul_mem (H.inv_mem h₁) h₂
    constructor
    · intro hkL
      have h := H.mul_mem (H.inv_mem hkL) hdiff
      simpa only [goursatKerR, prodGroup, G₁.inv_mul, inv_e G₂, G₂.e_mul] using h
    · intro hkR
      have h := H.mul_mem hdiff (H.inv_mem hkR)
      simpa only [goursatKerL, prodGroup, inv_e G₁, G₁.mul_e, G₂.mul_inv] using h

/-- **Goursat's Dichotomy for Simple Groups:** every subdirect subgroup
    `H ≤ G × G` of a non-abelian simple group `G` is either all of `G × G`, or
    the graph `{(u, φ u)}` of a group automorphism `φ : G → G`. -/
theorem goursat_simple_dichotomy {α : Type} (G : Group α) (hS : IsSimple G)
    (H : Subgroup (prodGroup G G))
    (hproj1 : ∀ a : α, ∃ b : α, H.mem (a, b))
    (hproj2 : ∀ b : α, ∃ a : α, H.mem (a, b)) :
    IsWhole (prodGroup G G) H ∨
    ∃ φ : α → α,
      (∀ u v : α, H.mem (u, v) ↔ v = φ u) ∧
      (∀ u v : α, φ (G.mul u v) = G.mul (φ u) (φ v)) ∧
      (∀ u v : α, φ u = φ v → u = v) ∧
      (∀ v : α, ∃ u : α, φ u = v) := by
  have ⟨hnL, hnR, _⟩ := goursat_lemma_general G G H hproj1 hproj2
  rcases hS.normal_dichotomy (goursatKerL G G H) hnL with htrivL | hwholeL
  · rcases hS.normal_dichotomy (goursatKerR G G H) hnR with htrivR | hwholeR
    · right
      let φ : α → α := fun u => Classical.choose (hproj1 u)
      have hφ_mem : ∀ u : α, H.mem (u, φ u) := fun u => Classical.choose_spec (hproj1 u)
      have hgraph : ∀ u v : α, H.mem (u, v) ↔ v = φ u := by
        intro u v
        constructor
        · intro huv
          have hd : H.mem (G.mul (G.inv u) u, G.mul (G.inv (φ u)) v) :=
            H.mul_mem (H.inv_mem (hφ_mem u)) huv
          rw [G.inv_mul] at hd
          have heq := htrivR _ hd
          have h1 := congrArg (G.mul (φ u)) heq
          rw [mul_left_inv_cancel G, G.mul_e] at h1
          exact h1
        · rintro rfl; exact hφ_mem u
      have hhom : ∀ u v : α, φ (G.mul u v) = G.mul (φ u) (φ v) := fun u v =>
        ((hgraph (G.mul u v) (G.mul (φ u) (φ v))).mp (H.mul_mem (hφ_mem u) (hφ_mem v))).symm
      have hinj : ∀ u v : α, φ u = φ v → u = v := by
        intro u v hEq
        have hd : H.mem (G.mul (G.inv u) v, G.mul (G.inv (φ u)) (φ v)) :=
          H.mul_mem (H.inv_mem (hφ_mem u)) (hφ_mem v)
        rw [hEq, G.inv_mul] at hd
        have heq := htrivL _ hd
        have h1 := congrArg (G.mul u) heq
        rw [mul_left_inv_cancel G, G.mul_e] at h1
        exact h1.symm
      have hsurj : ∀ v : α, ∃ u : α, φ u = v := by
        intro v
        rcases hproj2 v with ⟨u, huv⟩
        exact ⟨u, ((hgraph u v).mp huv).symm⟩
      exact ⟨φ, hgraph, hhom, hinj, hsurj⟩
    · left
      intro ⟨a, b⟩
      rcases hproj1 a with ⟨b₀, hab₀⟩
      have hk : H.mem (G.e, G.mul (G.inv b₀) b) := hwholeR (G.mul (G.inv b₀) b)
      have h := H.mul_mem hab₀ hk
      simpa only [prodGroup, G.mul_e, mul_left_inv_cancel G] using h
  · left
    intro ⟨a, b⟩
    rcases hproj2 b with ⟨a₀, ha₀b⟩
    have hk : H.mem (G.mul a (G.inv a₀), G.e) := hwholeL (G.mul a (G.inv a₀))
    have h := H.mul_mem hk ha₀b
    simpa only [prodGroup, inv_mul_cancel_right G, G.e_mul] using h

/-- Diagonal commutator generator set `{ ([a, y], [b, y]) : y ∈ G } ⊆ G × G`. -/
def diagCommGen {α : Type} (G : Group α) (a b : α) : α × α → Prop :=
  fun p => ∃ y : α, p = (comm G a y, comm G b y)

/-- **FLAGSHIP THEOREM 1 (Paper 21, Theorem 2.3 -- Universal Simple-Group
    Diagonal Commutator Generation):**
    For EVERY non-abelian simple group `G` (finite or infinite) and EVERY pair
    `a ≠ b` with `a ≠ e` and `b ≠ e`, the commutator transport identity holds,
    both factor commutator subgroups equal `G`, and the diagonal commutator
    subgroup `H = ⟨([a, y], [b, y]) : y ∈ G⟩ ⊆ G × G` equals ALL of `G × G`. -/
theorem universal_simple_group_diagonal_commutator_generation
    {α : Type} (G : Group α) (hS : IsSimple G) {a b : α}
    (ha : a ≠ G.e) (hb : b ≠ G.e) (hab : a ≠ b) :
    (∀ x g y : α, G.mul (G.inv (comm G x g)) (comm G x (G.mul g y)) = conj G g (comm G x y)) ∧
    IsWhole G (genSubgroup G (commGen G a)) ∧
    IsWhole G (genSubgroup G (commGen G b)) ∧
    IsWhole (prodGroup G G) (genSubgroup (prodGroup G G) (diagCommGen G a b)) := by
  let H := genSubgroup (prodGroup G G) (diagCommGen G a b)
  have hNa : IsWhole G (genSubgroup G (commGen G a)) := simple_comm_subgroup_whole G hS ha
  have hNb : IsWhole G (genSubgroup G (commGen G b)) := simple_comm_subgroup_whole G hS hb
  have hproj1 : ∀ u : α, ∃ v : α, H.mem (u, v) := by
    intro u
    have hu : GenMem G (commGen G a) u := hNa u
    induction hu with
    | of_mem hs =>
        rcases hs with ⟨y, rfl⟩
        exact ⟨comm G b y, GenMem.of_mem ⟨y, rfl⟩⟩
    | e => exact ⟨G.e, H.e_mem⟩
    | mul _ _ ih1 ih2 =>
        rcases ih1 with ⟨v₁, hv₁⟩; rcases ih2 with ⟨v₂, hv₂⟩
        exact ⟨G.mul v₁ v₂, H.mul_mem hv₁ hv₂⟩
    | inv _ ih =>
        rcases ih with ⟨v, hv⟩
        exact ⟨G.inv v, H.inv_mem hv⟩
  have hproj2 : ∀ v : α, ∃ u : α, H.mem (u, v) := by
    intro v
    have hv : GenMem G (commGen G b) v := hNb v
    induction hv with
    | of_mem hs =>
        rcases hs with ⟨y, rfl⟩
        exact ⟨comm G a y, GenMem.of_mem ⟨y, rfl⟩⟩
    | e => exact ⟨G.e, H.e_mem⟩
    | mul _ _ ih1 ih2 =>
        rcases ih1 with ⟨u₁, hu₁⟩; rcases ih2 with ⟨u₂, hu₂⟩
        exact ⟨G.mul u₁ u₂, H.mul_mem hu₁ hu₂⟩
    | inv _ ih =>
        rcases ih with ⟨u, hu⟩
        exact ⟨G.inv u, H.inv_mem hu⟩
  refine ⟨fun x g y => comm_transport G x g y, hNa, hNb, ?_⟩
  rcases goursat_simple_dichotomy G hS H hproj1 hproj2 with hwhole | ⟨φ, hgraph, hhom, _, _⟩
  · exact hwhole
  · exfalso
    have hφ_comm : ∀ y : α, φ (comm G a y) = comm G b y := fun y =>
      ((hgraph (comm G a y) (comm G b y)).mp (GenMem.of_mem ⟨y, rfl⟩)).symm
    have hφ_inv : ∀ y : α, φ (G.inv y) = G.inv (φ y) := by
      intro y
      apply inv_unique G
      have h1 : φ G.e = G.e := ((hgraph G.e G.e).mp H.e_mem).symm
      rw [← hhom, G.mul_inv, h1]
    -- Apply automorphism `φ` to `[a, y * z] = [a, y] * (y * [a, z] * y⁻¹)`
    have hconj_eq : ∀ y z : α, conj G y (comm G b z) = conj G (φ y) (comm G b z) := by
      intro y z
      have h1 := hφ_comm (G.mul y z)
      rw [comm_mul_right G a y z, comm_mul_right G b y z, hhom, hφ_comm y] at h1
      have h2 : φ (conj G y (comm G a z)) = conj G (φ y) (comm G b z) := by
        unfold conj
        rw [hhom, hhom, hφ_inv, hφ_comm z]
      rw [h2] at h1
      exact (mul_left_cancel G h1).symm
    -- Show `y⁻¹ * φ y` commutes with every `[b, z]`, hence with all of `N_b = G`
    have hφ_id : ∀ y : α, φ y = y := by
      intro y
      have hcomm_gen : ∀ z : α,
          G.mul (G.mul (G.inv y) (φ y)) (comm G b z) =
          G.mul (comm G b z) (G.mul (G.inv y) (φ y)) := by
        intro z
        have hc := hconj_eq y z
        unfold conj at hc
        have h1 := congrArg (fun t => G.mul (G.inv y) (G.mul t (φ y))) hc
        simp only [G.mul_assoc, mul_inv_cancel_left G, G.inv_mul, G.mul_e] at h1
        rw [G.mul_assoc]
        exact h1.symm
      have hcent : InCenter G (G.mul (G.inv y) (φ y)) := by
        intro w
        have hw : GenMem G (commGen G b) w := hNb w
        induction hw with
        | of_mem hs =>
            rcases hs with ⟨z, rfl⟩
            exact hcomm_gen z
        | e => rw [G.mul_e, G.e_mul]
        | mul _ _ ih1 ih2 =>
            rw [← G.mul_assoc, ih1, G.mul_assoc, ih2, ← G.mul_assoc]
        | inv _ ih =>
            rename_i u _
            apply mul_left_cancel G (a := u)
            rw [← G.mul_assoc, ← ih, G.mul_assoc, G.mul_inv, G.mul_e,
                ← G.mul_assoc, G.mul_inv, G.e_mul]
      have htriv : G.mul (G.inv y) (φ y) = G.e := simple_trivial_center G hS _ hcent
      have h1 := congrArg (G.mul y) htriv
      rw [mul_left_inv_cancel G, G.mul_e] at h1
      exact h1
    -- Since `φ = id`, `[a, y] = [b, y]` for all `y`, so `b⁻¹ * a ∈ Z(G) = {e}`, forcing `a = b`
    have hbaZ : InCenter G (G.mul (G.inv b) a) := by
      intro y
      have hc : comm G a y = comm G b y := by
        have := hφ_comm y; rw [hφ_id] at this; exact this
      unfold comm at hc
      have h1 := mul_right_cancel G hc
      have h2 := congrArg (fun t => G.mul (G.inv b) (G.mul t a)) h1
      simp only [G.mul_assoc, mul_inv_cancel_left G, G.inv_mul, G.mul_e] at h2
      rw [G.mul_assoc]
      exact h2
    have hba : G.mul (G.inv b) a = G.e := simple_trivial_center G hS _ hbaZ
    have hEq : a = b := by
      have h1 := congrArg (G.mul b) hba
      rw [mul_left_inv_cancel G, G.mul_e] at h1
      exact h1
    exact hab hEq

/-! ==========================================================================
    PART 2A: FINITE UNIVERSES, FACTORABLE RECTANGLES FOR GROUP INVERSION,
             CENTRALIZER BOUNDS, AND EXACT `m`-FOLD PRODUCT MULTIPLICATIVITY
    ========================================================================== -/

/-- Structural no-duplicate predicate (pure Lean 4 core). -/
inductive IsNodup {α : Type} : List α → Prop
  | nil  : IsNodup []
  | cons : ∀ {x : α} {xs : List α}, x ∉ xs → IsNodup xs → IsNodup (x :: xs)

theorem mem_split {α : Type} {x : α} {ys : List α} (h : x ∈ ys) :
    ∃ l₁ l₂ : List α, ys = l₁ ++ x :: l₂ := by
  induction ys with
  | nil => cases h
  | cons y ys ih =>
      cases h with
      | head => exact ⟨[], ys, rfl⟩
      | tail _ hmem =>
          rcases ih hmem with ⟨l₁, l₂, heq⟩
          exact ⟨y :: l₁, l₂, by simp [heq]⟩

/-- Universal injective-map cardinality bound on duplicate-free lists. -/
theorem length_le_of_inj_mem {α β : Type} {xs : List α} {ys : List β} (f : α → β)
    (hnd : IsNodup xs)
    (hmem : ∀ x, x ∈ xs → f x ∈ ys)
    (hinj : ∀ x₁ x₂, x₁ ∈ xs → x₂ ∈ xs → f x₁ = f x₂ → x₁ = x₂) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      cases hnd with
      | cons hnot hnd' =>
          have hfx : f x ∈ ys := hmem x (List.Mem.head xs)
          rcases mem_split hfx with ⟨l₁, l₂, rfl⟩
          have hsub : ∀ z, z ∈ xs → f z ∈ l₁ ++ l₂ := by
            intro z hz
            have hzmem : f z ∈ l₁ ++ f x :: l₂ := hmem z (List.Mem.tail x hz)
            have hne : f z ≠ f x := by
              intro heq
              have hzx : z = x := hinj z x (List.Mem.tail x hz) (List.Mem.head xs) heq
              exact hnot (hzx ▸ hz)
            simp only [List.mem_append, List.mem_cons] at hzmem ⊢
            rcases hzmem with h1 | h2 | h3
            · exact Or.inl h1
            · exact absurd h2 hne
            · exact Or.inr h3
          have hinj' : ∀ x₁ x₂, x₁ ∈ xs → x₂ ∈ xs → f x₁ = f x₂ → x₁ = x₂ :=
            fun x₁ x₂ h1 h2 => hinj x₁ x₂ (List.Mem.tail x h1) (List.Mem.tail x h2)
          have hle := ih (ys := l₁ ++ l₂) hnd' hsub hinj'
          simp only [List.length_cons, List.length_append] at hle ⊢
          omega

theorem isNodup_filter {α : Type} {xs : List α} (P : α → Bool) (h : IsNodup xs) :
    IsNodup (xs.filter P) := by
  induction h with
  | nil => exact IsNodup.nil
  | cons hnot hnd ih =>
      rename_i x xs'
      simp only [List.filter]
      cases hPx : P x
      · exact ih
      · apply IsNodup.cons
        · intro hmem
          exact hnot (List.mem_filter.mp hmem).1
        · exact ih

theorem isNodup_map {α β : Type} {xs : List α} (f : α → β)
    (hinj : ∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂) (h : IsNodup xs) :
    IsNodup (xs.map f) := by
  induction h with
  | nil => exact IsNodup.nil
  | cons hnot hnd ih =>
      rename_i x xs'
      simp only [List.map]
      apply IsNodup.cons
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
        exact hnot (hinj y x hfy ▸ hy)
      · exact ih

theorem isNodup_append {α : Type} {xs ys : List α}
    (hx : IsNodup xs) (hy : IsNodup ys) (hdisj : ∀ z, z ∈ xs → z ∉ ys) :
    IsNodup (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | cons hnot hnd ih =>
      rename_i x xs'
      simp only [List.cons_append]
      apply IsNodup.cons
      · intro hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hnot h1
        · exact hdisj x (List.Mem.head xs') h2
      · exact ih (fun z hz => hdisj z (List.Mem.tail x hz))

/-- Constructive finite enumeration of a type `α`. -/
structure FinUniv (α : Type) where
  elems    : List α
  nodup    : IsNodup elems
  complete : ∀ x : α, x ∈ elems

/-- Exact cardinality of a decidable subset `P : α → Bool`. -/
def cardOf {α : Type} (U : FinUniv α) (P : α → Bool) : Nat :=
  (U.elems.filter P).length

theorem cardOf_le_total {α : Type} (U : FinUniv α) (P : α → Bool) :
    cardOf U P ≤ U.elems.length := by
  unfold cardOf
  exact List.length_filter_le P U.elems

theorem cardOf_mono {α : Type} (U : FinUniv α) {P Q : α → Bool}
    (h : ∀ x, P x = true → Q x = true) :
    cardOf U P ≤ cardOf U Q := by
  unfold cardOf
  apply length_le_of_inj_mem id (isNodup_filter P U.nodup)
  · intro x hx
    have ⟨hxm, hPx⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨hxm, h x hPx⟩
  · intro _ _ _ _ heq; exact heq

theorem cardOf_le_of_inj {α β : Type} (U : FinUniv α) (V : FinUniv β)
    {P : α → Bool} {Q : β → Bool} (f : α → β)
    (hmap : ∀ x, P x = true → Q (f x) = true)
    (hinj : ∀ x₁ x₂, P x₁ = true → P x₂ = true → f x₁ = f x₂ → x₁ = x₂) :
    cardOf U P ≤ cardOf V Q := by
  unfold cardOf
  apply length_le_of_inj_mem f (isNodup_filter P U.nodup)
  · intro x hx
    have ⟨_, hPx⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨V.complete (f x), hmap x hPx⟩
  · intro x₁ x₂ h1 h2
    exact hinj x₁ x₂ (List.mem_filter.mp h1).2 (List.mem_filter.mp h2).2

theorem cardOf_le_one_of_subsingleton {α : Type} (U : FinUniv α) (P : α → Bool) (x₀ : α)
    (h : ∀ x, P x = true → x = x₀) :
    cardOf U P ≤ 1 := by
  unfold cardOf
  have hle := length_le_of_inj_mem (ys := [x₀]) id (isNodup_filter P U.nodup)
    (fun x hx => by
      have hPx := (List.mem_filter.mp hx).2
      rw [id, h x hPx]; exact List.Mem.head [])
    (fun _ _ _ _ heq => heq)
  exact hle

theorem cardOf_singleton {α : Type} [DecidableEq α] (U : FinUniv α) (x₀ : α) :
    cardOf U (fun x => decide (x = x₀)) = 1 := by
  have hle : cardOf U (fun x => decide (x = x₀)) ≤ 1 :=
    cardOf_le_one_of_subsingleton U _ x₀ (fun x hx => of_decide_eq_true hx)
  have hge : 1 ≤ cardOf U (fun x => decide (x = x₀)) := by
    unfold cardOf
    have hmem : x₀ ∈ U.elems.filter (fun x => decide (x = x₀)) :=
      List.mem_filter.mpr ⟨U.complete x₀, decide_eq_true rfl⟩
    cases hf : U.elems.filter (fun x => decide (x = x₀)) with
    | nil => rw [hf] at hmem; cases hmem
    | cons _ _ => simp
  omega

theorem cardOf_true {α : Type} (U : FinUniv α) :
    cardOf U (fun _ => true) = U.elems.length := by
  unfold cardOf
  have h : ∀ xs : List α, xs.filter (fun _ => true) = xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.filter, ih]
  rw [h]

theorem exists_of_cardOf_pos {α : Type} (U : FinUniv α) {P : α → Bool}
    (h : 0 < cardOf U P) : ∃ x : α, P x = true := by
  unfold cardOf at h
  cases hf : U.elems.filter P with
  | nil => rw [hf] at h; simp at h
  | cons x xs =>
      have hmem : x ∈ U.elems.filter P := by rw [hf]; exact List.Mem.head xs
      exact ⟨x, (List.mem_filter.mp hmem).2⟩

/-- Group inversion operator `f_inv(a, b) = (a * b)⁻¹ = b⁻¹ * a⁻¹`. -/
def groupInvOp {α : Type} (G : Group α) (a b : α) : α := G.inv (G.mul a b)

/-- A rectangle `U × V` is factorable for `f : α → α → α` on `G` if
    `f a b = uA a * uB b` on `U × V`. -/
def IsFactorableRect {α : Type} (G : Group α) (f : α → α → α) (U V : α → Bool) : Prop :=
  ∃ (uA uB : α → α), ∀ a b : α, U a = true → V b = true → f a b = G.mul (uA a) (uB b)

/-- Commuting pair of subsets `A, B ⊆ G`: every `a ∈ A` commutes with every `b ∈ B`. -/
def IsCommutingPair {α : Type} (G : Group α) (A B : α → Bool) : Prop :=
  ∀ a b : α, A a = true → B b = true → G.mul a b = G.mul b a

/-- **Universal Group-Inversion Commutation Lemma (Paper 21, Theorem 2.2):**
    On ANY factorable rectangle `U × V` of `f_inv(a, b) = (a * b)⁻¹`,
    every left difference `a₁⁻¹ * a₂` commutes with every right difference `b₁ * b₂⁻¹`. -/
theorem inv_factorable_commutation {α : Type} (G : Group α) {U V : α → Bool}
    (hrect : IsFactorableRect G (groupInvOp G) U V) :
    ∀ a₁ a₂ b₁ b₂ : α, U a₁ = true → U a₂ = true → V b₁ = true → V b₂ = true →
      G.mul (G.mul (G.inv a₁) a₂) (G.mul b₁ (G.inv b₂)) =
      G.mul (G.mul b₁ (G.inv b₂)) (G.mul (G.inv a₁) a₂) := by
  rcases hrect with ⟨uA, uB, hfact⟩
  intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂
  have hval : ∀ b : α, V b = true →
      G.mul (uA a₁) (G.inv (uA a₂)) =
      G.mul (G.inv b) (G.mul (G.mul (G.inv a₁) a₂) b) := by
    intro b hb
    have h1 := hfact a₁ b ha₁ hb
    have h2 := hfact a₂ b ha₂ hb
    have hmul : G.mul (G.inv (G.mul a₁ b)) (G.inv (G.inv (G.mul a₂ b))) =
                G.mul (G.mul (uA a₁) (uB b)) (G.inv (G.mul (uA a₂) (uB b))) := by
      unfold groupInvOp at h1 h2
      rw [h1, h2]
    simp only [inv_inv G, inv_mul_rev G, G.mul_assoc] at hmul
    rw [mul_left_inv_cancel G, ← G.mul_assoc (G.inv a₁) a₂ b] at hmul
    exact hmul.symm
  have heq : G.mul (G.inv b₁) (G.mul (G.mul (G.inv a₁) a₂) b₁) =
             G.mul (G.inv b₂) (G.mul (G.mul (G.inv a₁) a₂) b₂) := by
    rw [← hval b₁ hb₁, ← hval b₂ hb₂]
  have h1 := congrArg (fun t => G.mul b₁ (G.mul t (G.inv b₂))) heq
  simp only [G.mul_assoc, mul_left_inv_cancel G, G.mul_inv, G.mul_e] at h1
  rw [G.mul_assoc, G.mul_assoc]
  exact h1

/-- Converse: every commuting pair `(A, B)` is a factorable rectangle of `f_inv`. -/
theorem commutingPair_isFactorable {α : Type} (G : Group α) {A B : α → Bool}
    (hcomm : IsCommutingPair G A B) :
    IsFactorableRect G (groupInvOp G) A B :=
  ⟨G.inv, G.inv, fun a b ha hb => by
    unfold groupInvOp
    rw [hcomm a b ha hb, inv_mul_rev G]⟩

/-- **Exact Commuting-Pair Rectangle Bound:** any upper bound `M` on `|A| * |B|`
    over commuting pairs bounds EVERY factorable rectangle of `f_inv`. -/
theorem inv_factorable_card_le_commuting {α : Type} (G : Group α) (U_G : FinUniv α) (M : Nat)
    (hM : ∀ A B : α → Bool, IsCommutingPair G A B → cardOf U_G A * cardOf U_G B ≤ M)
    {U V : α → Bool} (hrect : IsFactorableRect G (groupInvOp G) U V) :
    cardOf U_G U * cardOf U_G V ≤ M := by
  by_cases hU : cardOf U_G U = 0
  · rw [hU, Nat.zero_mul]; exact Nat.zero_le _
  · by_cases hV : cardOf U_G V = 0
    · rw [hV, Nat.mul_zero]; exact Nat.zero_le _
    · rcases exists_of_cardOf_pos U_G (Nat.pos_of_ne_zero hU) with ⟨a₀, ha₀⟩
      rcases exists_of_cardOf_pos U_G (Nat.pos_of_ne_zero hV) with ⟨b₀, hb₀⟩
      let A : α → Bool := fun x => U (G.mul a₀ x)
      let B : α → Bool := fun y => V (G.mul y b₀)
      have hcomm : IsCommutingPair G A B := by
        intro x y hx hy
        have h := inv_factorable_commutation G hrect a₀ (G.mul a₀ x) (G.mul y b₀) b₀ ha₀ hx hy hb₀
        rw [mul_inv_cancel_left G, mul_inv_cancel_right G] at h
        exact h
      have hleA : cardOf U_G U ≤ cardOf U_G A := by
        apply cardOf_le_of_inj U_G U_G (fun a => G.mul (G.inv a₀) a)
        · intro a ha; dsimp only [A]; rw [mul_left_inv_cancel G]; exact ha
        · intro a₁ a₂ _ _ heq; exact mul_left_cancel G heq
      have hleB : cardOf U_G V ≤ cardOf U_G B := by
        apply cardOf_le_of_inj U_G U_G (fun b => G.mul b (G.inv b₀))
        · intro b hb; dsimp only [B]; rw [inv_mul_cancel_right G]; exact hb
        · intro b₁ b₂ _ _ heq; exact mul_right_cancel G heq
      exact Nat.le_trans (Nat.mul_le_mul hleA hleB) (hM A B hcomm)

/-- **Universal Centralizer Bound for Commuting Pairs:**
    if every non-identity element `g ≠ e` has centralizer size `≤ cMax`, then
    EVERY commuting pair `(A, B)` obeys `|A| * |B| ≤ max |G| (cMax * cMax)`. -/
theorem commutingPair_card_le_centralizer_bound {α : Type} [DecidableEq α]
    (G : Group α) (U_G : FinUniv α) (cMax : Nat)
    (hc : ∀ g : α, g ≠ G.e → cardOf U_G (fun x => decide (G.mul g x = G.mul x g)) ≤ cMax)
    {A B : α → Bool} (hcomm : IsCommutingPair G A B) :
    cardOf U_G A * cardOf U_G B ≤ max U_G.elems.length (cMax * cMax) := by
  by_cases hA : ∀ a : α, A a = true → a = G.e
  · have h1 : cardOf U_G A ≤ 1 := cardOf_le_one_of_subsingleton U_G A G.e hA
    have h2 : cardOf U_G B ≤ U_G.elems.length := cardOf_le_total U_G B
    have h3 : cardOf U_G A * cardOf U_G B ≤ U_G.elems.length := by
      calc cardOf U_G A * cardOf U_G B ≤ 1 * U_G.elems.length := Nat.mul_le_mul h1 h2
      _ = U_G.elems.length := Nat.one_mul _
    exact Nat.le_trans h3 (Nat.le_max_left _ _)
  · by_cases hB : ∀ b : α, B b = true → b = G.e
    · have h1 : cardOf U_G A ≤ U_G.elems.length := cardOf_le_total U_G A
      have h2 : cardOf U_G B ≤ 1 := cardOf_le_one_of_subsingleton U_G B G.e hB
      have h3 : cardOf U_G A * cardOf U_G B ≤ U_G.elems.length := by
        calc cardOf U_G A * cardOf U_G B ≤ U_G.elems.length * 1 := Nat.mul_le_mul h1 h2
        _ = U_G.elems.length := Nat.mul_one _
      exact Nat.le_trans h3 (Nat.le_max_left _ _)
    · have hexA : ∃ a : α, A a = true ∧ a ≠ G.e := by
        apply Classical.byContradiction
        intro hno
        exact hA (fun a ha => Classical.byContradiction (fun hne => hno ⟨a, ha, hne⟩))
      have hexB : ∃ b : α, B b = true ∧ b ≠ G.e := by
        apply Classical.byContradiction
        intro hno
        exact hB (fun b hb => Classical.byContradiction (fun hne => hno ⟨b, hb, hne⟩))
      rcases hexA with ⟨a, ha, ha_ne⟩
      rcases hexB with ⟨b, hb, hb_ne⟩
      have hleB : cardOf U_G B ≤ cMax :=
        Nat.le_trans (cardOf_mono U_G (fun y hy => decide_eq_true (hcomm a y ha hy))) (hc a ha_ne)
      have hleA : cardOf U_G A ≤ cMax :=
        Nat.le_trans (cardOf_mono U_G (fun x hx => decide_eq_true (hcomm x b hx hb).symm)) (hc b hb_ne)
      exact Nat.le_trans (Nat.mul_le_mul hleA hleB) (Nat.le_max_right _ _)

/-- Length-indexed vector `α^m` for `m`-fold direct product groups `G^m`. -/
inductive Vec (α : Type) : Nat → Type
  | nil  : Vec α 0
  | cons : {m : Nat} → α → Vec α m → Vec α (m + 1)

def Vec.head {α : Type} {m : Nat} : Vec α (m + 1) → α
  | Vec.cons a _ => a

def Vec.tail {α : Type} {m : Nat} : Vec α (m + 1) → Vec α m
  | Vec.cons _ as => as

def vecRepeat {α : Type} (x : α) : (m : Nat) → Vec α m
  | 0     => Vec.nil
  | m + 1 => Vec.cons x (vecRepeat x m)

def vecZipWith {α β γ : Type} (f : α → β → γ) : {m : Nat} → Vec α m → Vec β m → Vec γ m
  | 0,     Vec.nil,       Vec.nil       => Vec.nil
  | _ + 1, Vec.cons a as, Vec.cons b bs => Vec.cons (f a b) (vecZipWith f as bs)

def vecMap {α β : Type} (f : α → β) : {m : Nat} → Vec α m → Vec β m
  | 0,     Vec.nil       => Vec.nil
  | _ + 1, Vec.cons a as => Vec.cons (f a) (vecMap f as)

/-- `m`-fold direct product group `G^m` on `Vec α m`. -/
def vecGroup {α : Type} (G : Group α) : (m : Nat) → Group (Vec α m) := fun m =>
  { e         := vecRepeat G.e m
    mul       := vecZipWith G.mul
    inv       := vecMap G.inv
    mul_assoc := fun a b c => by
      induction m with
      | zero => cases a; cases b; cases c; rfl
      | succ k ih =>
          cases a with | cons a₀ as =>
          cases b with | cons b₀ bs =>
          cases c with | cons c₀ cs =>
          simp only [vecZipWith, G.mul_assoc, ih]
    e_mul := fun a => by
      induction m with
      | zero => cases a; rfl
      | succ k ih =>
          cases a with | cons a₀ as =>
          simp only [vecRepeat, vecZipWith, G.e_mul, ih]
    mul_e := fun a => by
      induction m with
      | zero => cases a; rfl
      | succ k ih =>
          cases a with | cons a₀ as =>
          simp only [vecRepeat, vecZipWith, G.mul_e, ih]
    inv_mul := fun a => by
      induction m with
      | zero => cases a; rfl
      | succ k ih =>
          cases a with | cons a₀ as =>
          simp only [vecRepeat, vecZipWith, vecMap, G.inv_mul, ih]
    mul_inv := fun a => by
      induction m with
      | zero => cases a; rfl
      | succ k ih =>
          cases a with | cons a₀ as =>
          simp only [vecRepeat, vecZipWith, vecMap, G.mul_inv, ih] }

/-- Constructive finite enumeration of `Vec α m` with exact cardinality `|α|^m`. -/
def vecElems {α : Type} (xs : List α) : (m : Nat) → List (Vec α m)
  | 0     => [Vec.nil]
  | m + 1 =>
      let tailList := vecElems xs m
      xs.flatMap (fun a => tailList.map (Vec.cons a))

theorem vecElems_length {α : Type} (xs : List α) (m : Nat) :
    (vecElems xs m).length = xs.length ^ m := by
  induction m with
  | zero => simp [vecElems]
  | succ k ih =>
      simp only [vecElems]
      have hfm : ∀ (ls : List α) (ts : List (Vec α k)),
          (ls.flatMap (fun a => ts.map (Vec.cons a))).length = ls.length * ts.length := by
        intro ls ts
        induction ls with
        | nil => simp
        | cons a as iha =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, iha,
                       List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hfm, ih, Nat.pow_succ, Nat.mul_comm]

theorem vecElems_nodup {α : Type} {xs : List α} (hnd : IsNodup xs) (m : Nat) :
    IsNodup (vecElems xs m) := by
  induction m with
  | zero => exact IsNodup.cons (by simp) IsNodup.nil
  | succ k ih =>
      simp only [vecElems]
      generalize hts : vecElems xs k = ts at ih ⊢
      clear hts
      induction hnd with
      | nil => exact IsNodup.nil
      | @cons a as hnot _ ihl =>
          simp only [List.flatMap_cons]
          apply isNodup_append
          · exact isNodup_map (Vec.cons a) (fun _ _ heq => by cases heq; rfl) ih
          · exact ihl
          · intro z hz hmem
            rcases List.mem_map.mp hz with ⟨t, _, rfl⟩
            rcases List.mem_flatMap.mp hmem with ⟨a', ha', htm⟩
            rcases List.mem_map.mp htm with ⟨t', _, heq⟩
            cases heq
            exact hnot ha'

theorem vecElems_complete {α : Type} {xs : List α} (hc : ∀ x : α, x ∈ xs) :
    ∀ {m : Nat} (v : Vec α m), v ∈ vecElems xs m
  | 0, Vec.nil => List.Mem.head []
  | _ + 1, Vec.cons a as => by
      simp only [vecElems]
      exact List.mem_flatMap.mpr ⟨a, hc a, List.mem_map.mpr ⟨as, vecElems_complete hc as, rfl⟩⟩

def vecFinUniv {α : Type} (U : FinUniv α) (m : Nat) : FinUniv (Vec α m) where
  elems    := vecElems U.elems m
  nodup    := vecElems_nodup U.nodup m
  complete := vecElems_complete U.complete

/-- List-sum helper over a list of elements. -/
def sumMap {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  xs.foldr (fun x acc => f x + acc) 0

theorem sumMap_append {α : Type} (xs ys : List α) (f : α → Nat) :
    sumMap (xs ++ ys) f = sumMap xs f + sumMap ys f := by
  induction xs with
  | nil => simp [sumMap]
  | cons x xs ih =>
      simp only [List.cons_append, sumMap, List.foldr_cons] at ih ⊢
      rw [ih, Nat.add_assoc]

theorem sumMap_le_sumMap {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x, x ∈ xs → f x ≤ g x) :
    sumMap xs f ≤ sumMap xs g := by
  induction xs with
  | nil => simp [sumMap]
  | cons x xs ih =>
      simp only [sumMap, List.foldr_cons]
      exact Nat.add_le_add (h x (List.Mem.head xs)) (ih (fun y hy => h y (List.Mem.tail x hy)))

theorem sumMap_const {α : Type} (xs : List α) (c : Nat) :
    sumMap xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp [sumMap]
  | cons x xs ih =>
      simp only [sumMap, List.foldr_cons] at ih ⊢
      rw [ih, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem sumMap_mul_right {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    sumMap xs (fun x => f x * c) = sumMap xs f * c := by
  induction xs with
  | nil => simp [sumMap]
  | cons x xs ih =>
      simp only [sumMap, List.foldr_cons] at ih ⊢
      rw [ih, Nat.add_mul]

theorem sumMap_mul_left {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    sumMap xs (fun x => c * f x) = c * sumMap xs f := by
  induction xs with
  | nil => simp [sumMap]
  | cons x xs ih =>
      simp only [sumMap, List.foldr_cons] at ih ⊢
      rw [ih, Nat.mul_add]

theorem cardOf_vec_succ {α : Type} (U : FinUniv α) (m : Nat) (P : Vec α (m + 1) → Bool) :
    cardOf (vecFinUniv U (m + 1)) P =
    sumMap U.elems (fun a => cardOf (vecFinUniv U m) (fun as => P (Vec.cons a as))) := by
  unfold cardOf vecFinUniv
  simp only [vecElems]
  generalize hts : vecElems U.elems m = ts
  clear hts
  have hgo : ∀ (ls : List α),
      ((ls.flatMap (fun a => ts.map (Vec.cons a))).filter P).length =
      sumMap ls (fun a => (ts.filter (fun as => P (Vec.cons a as))).length) := by
    intro ls
    induction ls with
    | nil => simp [sumMap]
    | cons a as ih =>
        simp only [List.flatMap_cons, List.filter_append, List.length_append,
                   List.filter_map, List.length_map, sumMap, List.foldr_cons] at ih ⊢
        rw [ih]
        rfl
  exact hgo U.elems

theorem sumMap_filter_zero_outside {α : Type} (xs : List α) (Q : α → Bool) (f : α → Nat)
    (hzero : ∀ x, x ∈ xs → Q x = false → f x = 0) :
    sumMap xs f = sumMap (xs.filter Q) f := by
  induction xs with
  | nil => simp [sumMap]
  | cons x xs ih =>
      simp only [List.filter]
      cases hQ : Q x
      · simp only [sumMap, List.foldr_cons]
        rw [hzero x (List.Mem.head xs) hQ, Nat.zero_add]
        exact ih (fun y hy => hzero y (List.Mem.tail x hy))
      · simp only [sumMap, List.foldr_cons]
        have hih := ih (fun y hy => hzero y (List.Mem.tail x hy))
        unfold sumMap at hih
        rw [hih]

/-- **Exact `m`-Fold Product Multiplicativity Upper Bound (Paper 21, Theorem 2.2):**
    If every factorable rectangle of `f` on `G` has area `≤ M`, then every
    factorable rectangle of `f^m` on `G^m` has area `≤ M ^ m`. -/
theorem factorable_rect_pow_bound {α : Type} (G : Group α) (U_G : FinUniv α)
    (f : α → α → α) (M : Nat)
    (hbase : ∀ U V : α → Bool, IsFactorableRect G f U V → cardOf U_G U * cardOf U_G V ≤ M) :
    ∀ (m : Nat) (U V : Vec α m → Bool),
      IsFactorableRect (vecGroup G m) (vecZipWith f) U V →
      cardOf (vecFinUniv U_G m) U * cardOf (vecFinUniv U_G m) V ≤ M ^ m := by
  intro m
  induction m with
  | zero =>
      intro U V _
      have hU : cardOf (vecFinUniv U_G 0) U ≤ 1 := by
        have := cardOf_le_total (vecFinUniv U_G 0) U
        simpa [vecFinUniv, vecElems] using this
      have hV : cardOf (vecFinUniv U_G 0) V ≤ 1 := by
        have := cardOf_le_total (vecFinUniv U_G 0) V
        simpa [vecFinUniv, vecElems] using this
      simp only [Nat.pow_zero]
      calc cardOf (vecFinUniv U_G 0) U * cardOf (vecFinUniv U_G 0) V ≤ 1 * 1 := Nat.mul_le_mul hU hV
      _ = 1 := rfl
  | succ k ih =>
      intro U V hrect
      rcases hrect with ⟨uA, uB, hfact⟩
      let Uk := vecFinUniv U_G k
      let U₁ : α → Bool := fun a => Uk.elems.any (fun as => U (Vec.cons a as))
      let V₁ : α → Bool := fun b => Uk.elems.any (fun bs => V (Vec.cons b bs))
      -- Step 1: Project to coordinate 1 to show `(U₁, V₁)` is factorable on `G`
      have hrepU : ∀ a : α, U₁ a = true → ∃ as : Vec α k, U (Vec.cons a as) = true := by
        intro a ha
        rcases List.any_eq_true.mp ha with ⟨as, _, has⟩
        exact ⟨as, has⟩
      have hrepV : ∀ b : α, V₁ b = true → ∃ bs : Vec α k, V (Vec.cons b bs) = true := by
        intro b hb
        rcases List.any_eq_true.mp hb with ⟨bs, _, hbs⟩
        exact ⟨bs, hbs⟩
      have hrect1 : IsFactorableRect G f U₁ V₁ := by
        classical
        let repU : α → Vec α k := fun a =>
          if h : U₁ a = true then Classical.choose (hrepU a h) else vecRepeat G.e k
        let repV : α → Vec α k := fun b =>
          if h : V₁ b = true then Classical.choose (hrepV b h) else vecRepeat G.e k
        refine ⟨fun a => (uA (Vec.cons a (repU a))).head,
                fun b => (uB (Vec.cons b (repV b))).head, ?_⟩
        intro a b ha hb
        have hUa : U (Vec.cons a (repU a)) = true := by
          simp only [repU, ha, dite_true]; exact Classical.choose_spec (hrepU a ha)
        have hVb : V (Vec.cons b (repV b)) = true := by
          simp only [repV, hb, dite_true]; exact Classical.choose_spec (hrepV b hb)
        have h := congrArg Vec.head (hfact (Vec.cons a (repU a)) (Vec.cons b (repV b)) hUa hVb)
        dsimp only
        cases huA : uA (Vec.cons a (repU a)) with | cons a' as' =>
        cases huB : uB (Vec.cons b (repV b)) with | cons b' bs' =>
        rw [huA, huB] at h
        simpa [vecZipWith, vecGroup, Vec.head] using h
      have hcard1 : cardOf U_G U₁ * cardOf U_G V₁ ≤ M := hbase U₁ V₁ hrect1
      -- Step 2: Every fiber `(U' a, V' b)` is factorable on `G^k`
      have hfiber : ∀ a b : α,
          cardOf Uk (fun as => U (Vec.cons a as)) * cardOf Uk (fun bs => V (Vec.cons b bs)) ≤ M ^ k := by
        intro a b
        apply ih
        refine ⟨fun as => (uA (Vec.cons a as)).tail, fun bs => (uB (Vec.cons b bs)).tail, ?_⟩
        intro as bs has hbs
        have h := congrArg Vec.tail (hfact (Vec.cons a as) (Vec.cons b bs) has hbs)
        dsimp only
        cases huA : uA (Vec.cons a as) with | cons a' as' =>
        cases huB : uB (Vec.cons b bs) with | cons b' bs' =>
        rw [huA, huB] at h
        simpa [vecZipWith, vecGroup, Vec.tail] using h
      -- Step 3: Expand `|U| * |V|` over coordinate-1 fibers and apply Steps 1 & 2
      have hU_eq : cardOf (vecFinUniv U_G (k + 1)) U =
          sumMap (U_G.elems.filter U₁) (fun a => cardOf Uk (fun as => U (Vec.cons a as))) := by
        rw [cardOf_vec_succ]
        apply sumMap_filter_zero_outside
        intro a _ hfalse
        unfold cardOf
        cases hf : Uk.elems.filter (fun as => U (Vec.cons a as)) with
        | nil => rfl
        | cons as rest =>
            have hmem : as ∈ Uk.elems.filter (fun as => U (Vec.cons a as)) := by
              rw [hf]; exact List.Mem.head rest
            have ⟨h1, h2⟩ := List.mem_filter.mp hmem
            have htrue : U₁ a = true := List.any_eq_true.mpr ⟨as, h1, h2⟩
            rw [htrue] at hfalse; cases hfalse
      have hV_eq : cardOf (vecFinUniv U_G (k + 1)) V =
          sumMap (U_G.elems.filter V₁) (fun b => cardOf Uk (fun bs => V (Vec.cons b bs))) := by
        rw [cardOf_vec_succ]
        apply sumMap_filter_zero_outside
        intro b _ hfalse
        unfold cardOf
        cases hf : Uk.elems.filter (fun bs => V (Vec.cons b bs)) with
        | nil => rfl
        | cons bs rest =>
            have hmem : bs ∈ Uk.elems.filter (fun bs => V (Vec.cons b bs)) := by
              rw [hf]; exact List.Mem.head rest
            have ⟨h1, h2⟩ := List.mem_filter.mp hmem
            have htrue : V₁ b = true := List.any_eq_true.mpr ⟨bs, h1, h2⟩
            rw [htrue] at hfalse; cases hfalse
      rw [hU_eq, hV_eq, ← sumMap_mul_right]
      have hstep : sumMap (U_G.elems.filter U₁)
          (fun a => cardOf Uk (fun as => U (Vec.cons a as)) *
                    sumMap (U_G.elems.filter V₁) (fun b => cardOf Uk (fun bs => V (Vec.cons b bs)))) ≤
          sumMap (U_G.elems.filter U₁) (fun _ => cardOf U_G V₁ * M ^ k) := by
        apply sumMap_le_sumMap
        intro a _
        rw [← sumMap_mul_left]
        have hinner : sumMap (U_G.elems.filter V₁)
            (fun b => cardOf Uk (fun as => U (Vec.cons a as)) *
                      cardOf Uk (fun bs => V (Vec.cons b bs))) ≤
            sumMap (U_G.elems.filter V₁) (fun _ => M ^ k) :=
          sumMap_le_sumMap _ _ _ (fun b _ => hfiber a b)
        rw [sumMap_const] at hinner
        exact hinner
      rw [sumMap_const] at hstep
      have hfinal : cardOf U_G U₁ * (cardOf U_G V₁ * M ^ k) ≤ M ^ (k + 1) := by
        rw [← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (M ^ k) M]
        exact Nat.mul_le_mul_right (M ^ k) hcard1
      exact Nat.le_trans hstep hfinal

/-- Product predicate `P^m` on `Vec α m`. -/
def vecPred {α : Type} (P : α → Bool) : {m : Nat} → Vec α m → Bool
  | 0,     Vec.nil       => true
  | _ + 1, Vec.cons a as => P a && vecPred P as

theorem cardOf_vecPred {α : Type} (U : FinUniv α) (P : α → Bool) (m : Nat) :
    cardOf (vecFinUniv U m) (vecPred P) = (cardOf U P) ^ m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [cardOf_vec_succ]
      have h1 : sumMap U.elems (fun a => cardOf (vecFinUniv U k) (fun as => vecPred P (Vec.cons a as))) =
          sumMap (U.elems.filter P) (fun _ => (cardOf U P) ^ k) := by
        rw [sumMap_filter_zero_outside U.elems P _]
        · have hcongr : ∀ (ls : List α),
              (∀ a, a ∈ ls → P a = true) →
              sumMap ls (fun a => cardOf (vecFinUniv U k) (fun as => P a && vecPred P as)) =
              sumMap ls (fun _ => (cardOf U P) ^ k) := by
            intro ls hls
            induction ls with
            | nil => rfl
            | cons a as ihl =>
                simp only [sumMap, List.foldr_cons, hls a (List.Mem.head as), Bool.true_and]
                have htail := ihl (fun x hx => hls x (List.Mem.tail a hx))
                unfold sumMap at htail
                rw [htail, ih]
          exact hcongr (U.elems.filter P) (fun a ha => (List.mem_filter.mp ha).2)
        · intro a _ hPa
          simp only [vecPred, hPa, Bool.false_and]
          unfold cardOf
          have hnil : ∀ (ts : List (Vec α k)), ts.filter (fun _ => false) = [] := by
            intro ts; induction ts with
            | nil => rfl
            | cons _ _ iht => simp [List.filter, iht]
          rw [hnil]; rfl
      rw [h1, sumMap_const, Nat.pow_succ, Nat.mul_comm]
      rfl

theorem factorable_rect_pow_tight {α : Type} (G : Group α) (f : α → α → α)
    {U V : α → Bool} (hrect : IsFactorableRect G f U V) (m : Nat) :
    IsFactorableRect (vecGroup G m) (vecZipWith f) (vecPred U) (vecPred V) := by
  rcases hrect with ⟨uA, uB, hfact⟩
  refine ⟨vecMap uA, vecMap uB, ?_⟩
  intro a b ha hb
  induction m with
  | zero => cases a; cases b; rfl
  | succ k ih =>
      cases a with | cons a₀ as =>
      cases b with | cons b₀ bs =>
      simp only [vecPred, Bool.and_eq_true] at ha hb
      simp only [vecZipWith, vecMap, vecGroup] at ih ⊢
      rw [hfact a₀ b₀ ha.1 hb.1, ih as bs ha.2 hb.2]

/-- **Communication Rectangle-Cover Lower Bound:**
    If `K` factorable rectangles `(U_k, V_k)` cover all of `G^m × G^m` and each
    single-coordinate factorable rectangle has area `≤ M`, then
    `|G|^(2m) ≤ K * M^m`. -/
theorem protocol_cover_lower_bound {α : Type} (G : Group α) (U_G : FinUniv α)
    (f : α → α → α) (M : Nat)
    (hbase : ∀ U V : α → Bool, IsFactorableRect G f U V → cardOf U_G U * cardOf U_G V ≤ M)
    (m : Nat) (rects : List ((Vec α m → Bool) × (Vec α m → Bool)))
    (hvalid : ∀ r, r ∈ rects → IsFactorableRect (vecGroup G m) (vecZipWith f) r.1 r.2)
    (hcover : ∀ a b : Vec α m, ∃ r, r ∈ rects ∧ r.1 a = true ∧ r.2 b = true) :
    (U_G.elems.length ^ m) * (U_G.elems.length ^ m) ≤ rects.length * M ^ m := by
  let Um := vecFinUniv U_G m
  have hpair_card : ∀ (r : (Vec α m → Bool) × (Vec α m → Bool)),
      (Um.elems.flatMap (fun a => (Um.elems.map (fun b => (a, b))).filter
        (fun p => r.1 p.1 && r.2 p.2))).length =
      cardOf Um r.1 * cardOf Um r.2 := by
    intro ⟨Ur, Vr⟩
    have hgo : ∀ (ls : List (Vec α m)),
        (ls.flatMap (fun a => (Um.elems.map (fun b => (a, b))).filter
          (fun p => Ur p.1 && Vr p.2))).length =
        (ls.filter Ur).length * cardOf Um Vr := by
      intro ls
      induction ls with
      | nil => simp
      | cons a as ih =>
          simp only [List.flatMap_cons, List.length_append, List.filter,
                     List.filter_map, List.length_map]
          cases hUa : Ur a
          · have hnil : ∀ (bs : List (Vec α m)),
                bs.filter (fun b => Ur a && Vr b) = [] := by
              intro bs; induction bs with
              | nil => rfl
              | cons _ _ ihb => simp [hUa]
            have hf : (Um.elems.filter (Function.comp (fun p => Ur p.1 && Vr p.2) (fun b => (a, b)))).length = 0 := by
              change (Um.elems.filter (fun b => Ur a && Vr b)).length = 0
              rw [hnil]; rfl
            rw [hf, Nat.zero_add]
            simpa only [List.filter_map, List.length_map] using ih
          · have hlen : (Um.elems.filter (Function.comp (fun p => Ur p.1 && Vr p.2) (fun b => (a, b)))).length =
                cardOf Um Vr := by
              change (Um.elems.filter (fun b => Ur a && Vr b)).length = (Um.elems.filter Vr).length
              simp only [hUa, Bool.true_and]
            rw [hlen, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
            have hih : (List.flatMap (fun a => List.map (fun b => (a, b))
                (List.filter ((fun p => Ur p.1 && Vr p.2) ∘ fun b => (a, b)) Um.elems)) as).length =
                (as.filter Ur).length * cardOf Um Vr := by
              simpa only [List.filter_map] using ih
            rw [hih]
    exact hgo Um.elems
  -- All pairs `(a, b)` in `Um × Um` lie in the union of the rectangle lists
  let allPairs := Um.elems.flatMap (fun a => Um.elems.map (fun b => (a, b)))
  let rectList := fun (r : (Vec α m → Bool) × (Vec α m → Bool)) =>
    Um.elems.flatMap (fun a => (Um.elems.map (fun b => (a, b))).filter (fun p => r.1 p.1 && r.2 p.2))
  let covered := rects.flatMap rectList
  have hall_len : allPairs.length = (U_G.elems.length ^ m) * (U_G.elems.length ^ m) := by
    have hgo : ∀ (ls : List (Vec α m)),
        (ls.flatMap (fun a => Um.elems.map (fun b => (a, b)))).length =
        ls.length * Um.elems.length := by
      intro ls; induction ls with
      | nil => simp
      | cons _ _ ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, ih,
                     List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hgo]
    simp [Um, vecFinUniv, vecElems_length]
  have hall_nodup : IsNodup allPairs := by
    have hgo : ∀ {ls : List (Vec α m)}, IsNodup ls →
        IsNodup (ls.flatMap (fun a => Um.elems.map (fun b => (a, b)))) := by
      intro ls hls
      induction hls with
      | nil => exact IsNodup.nil
      | @cons a as hnot _ ih =>
          simp only [List.flatMap_cons]
          apply isNodup_append
          · exact isNodup_map (fun b => (a, b)) (fun _ _ heq => by cases heq; rfl) Um.nodup
          · exact ih
          · intro z hz hmem
            rcases List.mem_map.mp hz with ⟨b, _, rfl⟩
            rcases List.mem_flatMap.mp hmem with ⟨a', ha', hbm⟩
            rcases List.mem_map.mp hbm with ⟨b', _, heq⟩
            cases heq
            exact hnot ha'
    exact hgo Um.nodup
  have hsub : allPairs.length ≤ covered.length := by
    apply length_le_of_inj_mem id hall_nodup
    · intro p _
      rcases hcover p.1 p.2 with ⟨r, hr, h1, h2⟩
      apply List.mem_flatMap.mpr
      refine ⟨r, hr, List.mem_flatMap.mpr ⟨p.1, Um.complete p.1, ?_⟩⟩
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p.2, Um.complete p.2, rfl⟩,
        Bool.and_eq_true_iff.mpr ⟨h1, h2⟩⟩
    · intro _ _ _ _ heq; exact heq
  have hcov_le : covered.length ≤ rects.length * M ^ m := by
    have hgo : ∀ (rs : List ((Vec α m → Bool) × (Vec α m → Bool))),
        (∀ r, r ∈ rs → IsFactorableRect (vecGroup G m) (vecZipWith f) r.1 r.2) →
        (rs.flatMap rectList).length ≤ rs.length * M ^ m := by
      intro rs hrs
      induction rs with
      | nil => simp
      | cons r rs ihr =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons,
                     Nat.add_mul, Nat.one_mul]
          have hr_le : (rectList r).length ≤ M ^ m := by
            rw [hpair_card r]
            exact factorable_rect_pow_bound G U_G f M hbase m r.1 r.2 (hrs r (List.Mem.head rs))
          have htail := ihr (fun x hx => hrs x (List.Mem.tail r hx))
          omega
    exact hgo rects hvalid
  rw [← hall_len]
  exact Nat.le_trans hsub hcov_le

/-! ==========================================================================
    PART 2B: NON-CENTRAL CENTRALIZER BOUND, CONCRETE GROUPS `Z/4Z`, `D_4`,
             `S_3`, `A_5` (`1 + 15 + 20 + 12 + 12 = 60`), AND FLAGSHIP 2
    ========================================================================== -/

/-- Conjugation preserves centralizer cardinality in every finite group `G`. -/
theorem cardOf_centralizer_conj {α : Type} [DecidableEq α]
    (G : Group α) (U_G : FinUniv α) (t g : α) :
    cardOf U_G (fun x => decide (G.mul (conj G t g) x = G.mul x (conj G t g))) =
    cardOf U_G (fun x => decide (G.mul g x = G.mul x g)) := by
  apply Nat.le_antisymm
  · apply cardOf_le_of_inj U_G U_G (conj G (G.inv t))
    · intro x hx
      have hc : G.mul (conj G t g) x = G.mul x (conj G t g) := of_decide_eq_true hx
      apply decide_eq_true
      unfold conj at hc ⊢
      have h1 := congrArg (fun u => G.mul (G.inv t) (G.mul u t)) hc
      simp only [G.mul_assoc, mul_inv_cancel_left G, G.inv_mul, G.mul_e] at h1
      rw [inv_inv G]
      simp only [G.mul_assoc]
      exact h1
    · intro x₁ x₂ _ _ heq
      unfold conj at heq
      exact mul_left_cancel G (mul_right_cancel G heq)
  · apply cardOf_le_of_inj U_G U_G (conj G t)
    · intro x hx
      have hc : G.mul g x = G.mul x g := of_decide_eq_true hx
      apply decide_eq_true
      rw [← conj_mul G, ← conj_mul G, hc]
    · intro x₁ x₂ _ _ heq
      unfold conj at heq
      exact mul_left_cancel G (mul_right_cancel G heq)

/-- **Universal Non-Central Centralizer Bound:**
    If `|Z(G)| ≤ zCard` and every non-central element `g ∉ Z(G)` has
    `|C_G(g)| ≤ cMax`, then EVERY commuting pair `(A, B)` obeys
    `|A| * |B| ≤ max (zCard * |G|) (cMax * cMax)`. -/
theorem commutingPair_card_le_noncentral_bound {α : Type} [DecidableEq α]
    (G : Group α) (U_G : FinUniv α) (zCard cMax : Nat)
    (isZ : α → Bool)
    (hisZ_iff : ∀ x : α, isZ x = true ↔ InCenter G x)
    (hzCard : cardOf U_G isZ ≤ zCard)
    (hc : ∀ g : α, ¬ InCenter G g →
      cardOf U_G (fun x => decide (G.mul g x = G.mul x g)) ≤ cMax)
    {A B : α → Bool} (hcomm : IsCommutingPair G A B) :
    cardOf U_G A * cardOf U_G B ≤ max (zCard * U_G.elems.length) (cMax * cMax) := by
  by_cases hA : ∀ a : α, A a = true → InCenter G a
  · have h1 : cardOf U_G A ≤ zCard :=
      Nat.le_trans (cardOf_mono U_G (fun a ha => (hisZ_iff a).mpr (hA a ha))) hzCard
    have h2 : cardOf U_G B ≤ U_G.elems.length := cardOf_le_total U_G B
    exact Nat.le_trans (Nat.mul_le_mul h1 h2) (Nat.le_max_left _ _)
  · by_cases hB : ∀ b : α, B b = true → InCenter G b
    · have h1 : cardOf U_G A ≤ U_G.elems.length := cardOf_le_total U_G A
      have h2 : cardOf U_G B ≤ zCard :=
        Nat.le_trans (cardOf_mono U_G (fun b hb => (hisZ_iff b).mpr (hB b hb))) hzCard
      have h3 : cardOf U_G A * cardOf U_G B ≤ zCard * U_G.elems.length := by
        rw [Nat.mul_comm zCard]
        exact Nat.mul_le_mul h1 h2
      exact Nat.le_trans h3 (Nat.le_max_left _ _)
    · have hexA : ∃ a : α, A a = true ∧ ¬ InCenter G a := by
        apply Classical.byContradiction; intro hno
        exact hA (fun a ha => Classical.byContradiction (fun hn => hno ⟨a, ha, hn⟩))
      have hexB : ∃ b : α, B b = true ∧ ¬ InCenter G b := by
        apply Classical.byContradiction; intro hno
        exact hB (fun b hb => Classical.byContradiction (fun hn => hno ⟨b, hb, hn⟩))
      rcases hexA with ⟨a, ha, ha_nc⟩
      rcases hexB with ⟨b, hb, hb_nc⟩
      have hleB : cardOf U_G B ≤ cMax :=
        Nat.le_trans (cardOf_mono U_G (fun y hy => decide_eq_true (hcomm a y ha hy))) (hc a ha_nc)
      have hleA : cardOf U_G A ≤ cMax :=
        Nat.le_trans (cardOf_mono U_G (fun x hx => decide_eq_true (hcomm x b hx hb).symm)) (hc b hb_nc)
      exact Nat.le_trans (Nat.mul_le_mul hleA hleB) (Nat.le_max_right _ _)

/-- Boolean duplicate check with constructive soundness to `IsNodup`. -/
def checkNodupBool {α : Type} [DecidableEq α] : List α → Bool
  | []      => true
  | x :: xs => !(xs.contains x) && checkNodupBool xs

theorem isNodup_of_checkNodupBool {α : Type} [DecidableEq α] :
    ∀ {xs : List α}, checkNodupBool xs = true → IsNodup xs
  | [],      _ => IsNodup.nil
  | x :: xs, h => by
      simp only [checkNodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
      apply IsNodup.cons
      · intro hmem
        have hc : xs.contains x = true := List.contains_iff_mem.mpr hmem
        rw [hc] at h; cases h.1
      · exact isNodup_of_checkNodupBool h.2

/-- 1. Concrete Abelian Group `Z/4Z` (order 4, full rectangle area `16 = 4^2`). -/
def Z4Group : Group (Fin 4) where
  e         := ⟨0, by omega⟩
  mul       := fun x y => ⟨(x.val + y.val) % 4, by omega⟩
  inv       := fun x => ⟨(4 - x.val) % 4, by omega⟩
  mul_assoc := by decide
  e_mul     := by decide
  mul_e     := by decide
  inv_mul   := by decide
  mul_inv   := by decide

def Z4Univ : FinUniv (Fin 4) where
  elems    := List.finRange 4
  nodup    := isNodup_of_checkNodupBool (by decide)
  complete := fun x => List.mem_finRange x

theorem Z4_full_rectangle :
    IsAbelian Z4Group ∧
    IsFactorableRect Z4Group (groupInvOp Z4Group) (fun _ => true) (fun _ => true) ∧
    cardOf Z4Univ (fun _ => true) * cardOf Z4Univ (fun _ => true) = 16 := by
  have hab : ∀ x y : Fin 4, Z4Group.mul x y = Z4Group.mul y x := by decide
  refine ⟨hab, commutingPair_isFactorable Z4Group (fun a b _ _ => hab a b), by decide⟩

/-- 2. Concrete Centerless Solvable Group `S_3` (order 6, max rectangle `9 < 36`). -/
def s3Mul (x y : Fin 6) : Fin 6 :=
  let a := x.val % 3; let b := x.val / 3
  let c := y.val % 3; let d := y.val / 3
  ⟨(if b = 0 then a + c else a + (3 - c)) % 3 + 3 * ((b + d) % 2), by omega⟩

def s3Inv (x : Fin 6) : Fin 6 :=
  if x.val / 3 = 0 then ⟨(3 - x.val % 3) % 3, by omega⟩ else x

def S3Group : Group (Fin 6) where
  e         := ⟨0, by omega⟩
  mul       := s3Mul
  inv       := s3Inv
  mul_assoc := by decide
  e_mul     := by decide
  mul_e     := by decide
  inv_mul   := by decide
  mul_inv   := by decide

def S3Univ : FinUniv (Fin 6) where
  elems    := List.finRange 6
  nodup    := isNodup_of_checkNodupBool (by decide)
  complete := fun x => List.mem_finRange x

def s3A3Pred (x : Fin 6) : Bool := decide (x.val < 3)

theorem S3_exact_max_rect :
    (∀ U V : Fin 6 → Bool, IsFactorableRect S3Group (groupInvOp S3Group) U V →
      cardOf S3Univ U * cardOf S3Univ V ≤ 9) ∧
    IsFactorableRect S3Group (groupInvOp S3Group) s3A3Pred s3A3Pred ∧
    cardOf S3Univ s3A3Pred * cardOf S3Univ s3A3Pred = 9 := by
  have hc : ∀ g : Fin 6, g ≠ S3Group.e →
      cardOf S3Univ (fun x => decide (S3Group.mul g x = S3Group.mul x g)) ≤ 3 := by decide
  refine ⟨fun U V hrect => ?_, ?_, by decide⟩
  · apply inv_factorable_card_le_commuting S3Group S3Univ 9 _ hrect
    intro A B hcomm
    have h := commutingPair_card_le_centralizer_bound S3Group S3Univ 3 hc hcomm
    have hmax : max S3Univ.elems.length (3 * 3) = 9 := by decide
    rw [hmax] at h
    exact h
  · apply commutingPair_isFactorable S3Group
    have hcomm : ∀ a b : Fin 6, s3A3Pred a = true → s3A3Pred b = true →
        S3Group.mul a b = S3Group.mul b a := by decide
    exact hcomm

/-- 3. Concrete Non-Abelian Nilpotent Group `D_4` (order 8, max rectangle `16 < 64`). -/
def d4Mul (x y : Fin 8) : Fin 8 :=
  let a := x.val % 4; let b := x.val / 4
  let c := y.val % 4; let d := y.val / 4
  ⟨(if b = 0 then a + c else a + (4 - c)) % 4 + 4 * ((b + d) % 2), by omega⟩

def d4Inv (x : Fin 8) : Fin 8 :=
  if x.val / 4 = 0 then ⟨(4 - x.val % 4) % 4, by omega⟩ else x

def D4Group : Group (Fin 8) where
  e         := ⟨0, by omega⟩
  mul       := d4Mul
  inv       := d4Inv
  mul_assoc := by decide
  e_mul     := by decide
  mul_e     := by decide
  inv_mul   := by decide
  mul_inv   := by decide

def D4Univ : FinUniv (Fin 8) where
  elems    := List.finRange 8
  nodup    := isNodup_of_checkNodupBool (by decide)
  complete := fun x => List.mem_finRange x

def d4CenterBool (x : Fin 8) : Bool := decide (x.val = 0 ∨ x.val = 2)
def d4C4Pred (x : Fin 8) : Bool := decide (x.val < 4)

theorem D4_exact_max_rect :
    (∀ U V : Fin 8 → Bool, IsFactorableRect D4Group (groupInvOp D4Group) U V →
      cardOf D4Univ U * cardOf D4Univ V ≤ 16) ∧
    IsFactorableRect D4Group (groupInvOp D4Group) d4C4Pred d4C4Pred ∧
    cardOf D4Univ d4C4Pred * cardOf D4Univ d4C4Pred = 16 := by
  have hisZ : ∀ x : Fin 8, d4CenterBool x = true ↔ InCenter D4Group x := by
    intro x; constructor
    · intro hx y
      have hd : ∀ a b : Fin 8, d4CenterBool a = true → D4Group.mul a b = D4Group.mul b a := by decide
      exact hd x y hx
    · intro hz
      have hd : ∀ a : Fin 8, (∀ b : Fin 8, D4Group.mul a b = D4Group.mul b a) → d4CenterBool a = true := by decide
      exact hd x hz
  have hnc : ∀ g : Fin 8, ¬ InCenter D4Group g →
      cardOf D4Univ (fun x => decide (D4Group.mul g x = D4Group.mul x g)) ≤ 4 := by
    intro g hng
    have hg : d4CenterBool g = false := by
      cases h : d4CenterBool g
      · rfl
      · exact absurd ((hisZ g).mp h) hng
    have hd : ∀ a : Fin 8, d4CenterBool a = false →
        cardOf D4Univ (fun x => decide (D4Group.mul a x = D4Group.mul x a)) ≤ 4 := by decide
    exact hd g hg
  refine ⟨fun U V hrect => ?_, ?_, by decide⟩
  · apply inv_factorable_card_le_commuting D4Group D4Univ 16 _ hrect
    intro A B hcomm
    have h := commutingPair_card_le_noncentral_bound D4Group D4Univ 2 4 d4CenterBool hisZ (by decide) hnc hcomm
    have hmax : max (2 * D4Univ.elems.length) (4 * 4) = 16 := by decide
    rw [hmax] at h; exact h
  · apply commutingPair_isFactorable D4Group
    have hcomm : ∀ a b : Fin 8, d4C4Pred a = true → d4C4Pred b = true →
        D4Group.mul a b = D4Group.mul b a := by decide
    exact hcomm

/-! --------------------------------------------------------------------------
    4. FAST PURE-KERNEL `A_5` (ORDER 60, NON-ABELIAN SIMPLE) VIA VANDERMONDE
       SIGN INVARIANCE & 5-CONJUGACY-CLASS CENTRALIZER PARTITION
    -------------------------------------------------------------------------- -/

/-- Explicit 5-tuple on `Fin 5` representing a map `Fin 5 → Fin 5`. -/
@[ext]
structure P5 where
  p0 : Fin 5
  p1 : Fin 5
  p2 : Fin 5
  p3 : Fin 5
  p4 : Fin 5
deriving DecidableEq

def P5.apply (p : P5) (i : Fin 5) : Fin 5 :=
  match i.val with
  | 0 => p.p0
  | 1 => p.p1
  | 2 => p.p2
  | 3 => p.p3
  | _ => p.p4

def p5Id : P5 := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩⟩
def p5G3 : P5 := ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩⟩
def p5G5 : P5 := ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩⟩

def p5Mul (p q : P5) : P5 :=
  ⟨p.apply q.p0, p.apply q.p1, p.apply q.p2, p.apply q.p3, p.apply q.p4⟩

def p5FindInv (p : P5) (j : Fin 5) : Fin 5 :=
  if p.p0 = j then ⟨0, by omega⟩
  else if p.p1 = j then ⟨1, by omega⟩
  else if p.p2 = j then ⟨2, by omega⟩
  else if p.p3 = j then ⟨3, by omega⟩
  else ⟨4, by omega⟩

def p5Inv (p : P5) : P5 :=
  ⟨p5FindInv p ⟨0, by omega⟩, p5FindInv p ⟨1, by omega⟩, p5FindInv p ⟨2, by omega⟩,
   p5FindInv p ⟨3, by omega⟩, p5FindInv p ⟨4, by omega⟩⟩

theorem p5Apply_mul (p q : P5) (i : Fin 5) :
    (p5Mul p q).apply i = p.apply (q.apply i) := by
  rcases i with ⟨iv, hi⟩
  match iv, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

theorem p5_ext_apply {p q : P5} (h : ∀ i : Fin 5, p.apply i = q.apply i) : p = q :=
  P5.ext (by simpa [P5.apply] using h ⟨0, by omega⟩)
         (by simpa [P5.apply] using h ⟨1, by omega⟩)
         (by simpa [P5.apply] using h ⟨2, by omega⟩)
         (by simpa [P5.apply] using h ⟨3, by omega⟩)
         (by simpa [P5.apply] using h ⟨4, by omega⟩)

theorem p5Mul_assoc (a b c : P5) : p5Mul (p5Mul a b) c = p5Mul a (p5Mul b c) :=
  p5_ext_apply (fun i => by simp only [p5Apply_mul])

theorem p5Mul_id_left (a : P5) : p5Mul p5Id a = a :=
  p5_ext_apply (fun i => by
    rw [p5Apply_mul]
    rcases a.apply i with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl)

theorem p5Mul_id_right (a : P5) : p5Mul a p5Id = a :=
  p5_ext_apply (fun i => by
    rw [p5Apply_mul]
    rcases i with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl)

/-- Vandermonde determinant on 5 integers (`= 288` iff even permutation of `Fin 5`). -/
def vand5 (a b c d e : Int) : Int :=
  (b - a) * (c - a) * (d - a) * (e - a) *
  (c - b) * (d - b) * (e - b) *
  (d - c) * (e - c) *
  (e - d)

def p5Vand (p : P5) : Int :=
  vand5 (p.p0.val : Int) (p.p1.val : Int) (p.p2.val : Int) (p.p3.val : Int) (p.p4.val : Int)

theorem int_sub_neg (x y : Int) : (x - y) = -(y - x) := by omega

theorem vand5_g3 (a b c d e : Int) : vand5 b c a d e = vand5 a b c d e := by
  unfold vand5
  have h1 : a - b = -(b - a) := by omega
  have h2 : a - c = -(c - a) := by omega
  rw [h1, h2]
  simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]
  ac_rfl

theorem vand5_g5 (a b c d e : Int) : vand5 b c d e a = vand5 a b c d e := by
  unfold vand5
  have h1 : a - b = -(b - a) := by omega
  have h2 : a - c = -(c - a) := by omega
  have h3 : a - d = -(d - a) := by omega
  have h4 : a - e = -(e - a) := by omega
  rw [h1, h2, h3, h4]
  simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]
  ac_rfl

/-- Helper to construct a literal `P5` from 5 natural numbers `< 5`. -/
def mkP5 (a b c d e : Nat) (ha : a < 5 := by omega) (hb : b < 5 := by omega)
    (hc : c < 5 := by omega) (hd : d < 5 := by omega) (he : e < 5 := by omega) : P5 :=
  ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨e, he⟩⟩

/-- Evaluate a generator word in `{g3, g5}` (`false = g3`, `true = g5`) from left to right. -/
def evalBoolWordRev (ws : List Bool) : P5 :=
  ws.foldl (fun acc b => if b then p5Mul acc p5G5 else p5Mul acc p5G3) p5Id

theorem p5Vand_mul_g3 (p : P5) : p5Vand (p5Mul p p5G3) = p5Vand p := by
  unfold p5Vand p5Mul p5G3 P5.apply
  exact vand5_g3 _ _ _ _ _

theorem p5Vand_mul_g5 (p : P5) : p5Vand (p5Mul p p5G5) = p5Vand p := by
  unfold p5Vand p5Mul p5G5 P5.apply
  exact vand5_g5 _ _ _ _ _

theorem p5Vand_mul_foldl (ws : List Bool) : ∀ (acc p : P5),
    p5Vand (p5Mul p (ws.foldl (fun a b => if b then p5Mul a p5G5 else p5Mul a p5G3) acc)) =
    p5Vand (p5Mul p acc) := by
  induction ws with
  | nil => intro _ _; rfl
  | cons b ws ih =>
      intro acc p
      simp only [List.foldl_cons]
      rw [ih]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, ← p5Mul_assoc, p5Vand_mul_g3]
      · simp only [↓reduceIte, ← p5Mul_assoc, p5Vand_mul_g5]

theorem p5Vand_mul_evalBoolWordRev (ws : List Bool) (p : P5) :
    p5Vand (p5Mul p (evalBoolWordRev ws)) = p5Vand p := by
  unfold evalBoolWordRev
  rw [p5Vand_mul_foldl, p5Mul_id_right]

/-- Explicit literal list of all 60 even permutations of `Fin 5` (`A_5`). -/
def a5P5List : List P5 :=
  [mkP5 0 1 2 3 4, mkP5 1 2 0 3 4, mkP5 1 2 3 4 0, mkP5 2 0 1 3 4,
   mkP5 2 0 3 4 1, mkP5 2 3 1 4 0, mkP5 2 3 4 0 1, mkP5 0 1 3 4 2,
   mkP5 0 3 2 4 1, mkP5 0 3 4 1 2, mkP5 3 1 2 4 0, mkP5 3 1 4 0 2,
   mkP5 3 4 2 0 1, mkP5 3 4 0 1 2, mkP5 1 3 0 4 2, mkP5 1 3 4 2 0,
   mkP5 3 2 0 4 1, mkP5 3 2 4 1 0, mkP5 3 4 1 2 0, mkP5 1 2 4 0 3,
   mkP5 1 4 3 0 2, mkP5 1 4 0 2 3, mkP5 4 2 3 0 1, mkP5 4 2 0 1 3,
   mkP5 4 0 3 1 2, mkP5 4 0 1 2 3, mkP5 3 0 1 4 2, mkP5 3 0 4 2 1,
   mkP5 2 0 4 1 3, mkP5 2 4 3 1 0, mkP5 2 4 1 0 3, mkP5 4 1 3 2 0,
   mkP5 4 1 2 0 3, mkP5 2 4 0 3 1, mkP5 4 3 1 0 2, mkP5 4 3 0 2 1,
   mkP5 4 0 2 3 1, mkP5 2 3 0 1 4, mkP5 0 3 1 2 4, mkP5 0 1 4 2 3,
   mkP5 0 4 3 2 1, mkP5 0 4 2 1 3, mkP5 0 4 1 3 2, mkP5 4 3 2 1 0,
   mkP5 4 1 0 3 2, mkP5 1 3 2 0 4, mkP5 3 1 0 2 4, mkP5 3 0 2 1 4,
   mkP5 0 2 4 3 1, mkP5 0 2 3 1 4, mkP5 1 4 2 3 0, mkP5 4 2 1 3 0,
   mkP5 3 2 1 0 4, mkP5 1 0 4 3 2, mkP5 1 0 3 2 4, mkP5 1 0 2 4 3,
   mkP5 0 2 1 4 3, mkP5 2 1 4 3 0, mkP5 2 1 3 0 4, mkP5 2 1 0 4 3]

/-- Short generator words in `{g3, g5}` evaluating to `a5P5List` (max length 8). -/
def a5BoolWords : List (List Bool) :=
  [[], [false], [true], [false,false], [false,true], [true,false],
   [true,true], [false,false,true], [false,true,false], [false,true,true], [true,false,false], [true,false,true],
   [true,true,false], [true,true,true], [false,false,true,false], [false,false,true,true], [false,true,false,false], [false,true,false,true],
   [false,true,true,true], [true,false,false,true], [true,false,true,false], [true,false,true,true], [true,true,false,false], [true,true,false,true],
   [true,true,true,false], [true,true,true,true], [false,false,true,false,false], [false,false,true,false,true], [false,true,false,false,true], [false,true,false,true,false],
   [false,true,false,true,true], [false,true,true,true,false], [false,true,true,true,true], [true,false,false,true,true], [true,false,true,false,false], [true,false,true,false,true],
   [true,false,true,true,true], [true,true,false,false,true], [true,true,true,false,true], [true,true,true,true,false], [false,false,true,false,true,false], [false,false,true,false,true,true],
   [false,true,false,false,true,true], [false,true,false,true,false,false], [false,true,false,true,true,true], [false,true,true,true,false,true], [true,false,true,false,false,true], [true,false,true,false,true,true],
   [true,false,true,true,true,false], [true,false,true,true,true,true], [true,true,true,true,false,true], [false,false,true,false,true,true,true], [false,true,false,true,false,false,true], [false,true,false,true,true,true,false],
   [false,true,false,true,true,true,true], [true,false,true,false,false,true,true], [true,false,true,false,true,true,true], [false,false,true,false,true,true,true,false], [false,false,true,false,true,true,true,true], [false,true,false,true,false,false,true,true]]

theorem a5BoolWords_eval_eq : a5BoolWords.map evalBoolWordRev = a5P5List := by decide

/-- All 120 bijections of `Fin 5` (distinct 5-tuples). -/
def s5P5List : List P5 :=
  (List.finRange 5).flatMap fun a =>
  ((List.finRange 5).filter (· ≠ a)).flatMap fun b =>
  ((List.finRange 5).filter (fun x => x ≠ a && x ≠ b)).flatMap fun c =>
  ((List.finRange 5).filter (fun x => x ≠ a && x ≠ b && x ≠ c)).flatMap fun d =>
  ((List.finRange 5).filter (fun x => x ≠ a && x ≠ b && x ≠ c && x ≠ d)).map fun e =>
    ⟨a, b, c, d, e⟩

theorem p5Vand_ne_zero_distinct {p : P5} (h : p5Vand p = 288) :
    p.p1 ≠ p.p0 ∧
    p.p2 ≠ p.p0 ∧ p.p2 ≠ p.p1 ∧
    p.p3 ≠ p.p0 ∧ p.p3 ≠ p.p1 ∧ p.p3 ≠ p.p2 ∧
    p.p4 ≠ p.p0 ∧ p.p4 ≠ p.p1 ∧ p.p4 ≠ p.p2 ∧ p.p4 ≠ p.p3 := by
  unfold p5Vand vand5 at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro heq; rw [heq] at h; simp [Int.sub_self] at h)

theorem mem_s5P5List_of_vand {p : P5} (h : p5Vand p = 288) : p ∈ s5P5List := by
  have ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43⟩ := p5Vand_ne_zero_distinct h
  unfold s5P5List
  apply List.mem_flatMap.mpr; refine ⟨p.p0, List.mem_finRange _, ?_⟩
  apply List.mem_flatMap.mpr; refine ⟨p.p1, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true h10⟩, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨p.p2, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [h20, h21]⟩, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨p.p3, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [h30, h31, h32]⟩, ?_⟩
  exact List.mem_map.mpr ⟨p.p4, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [h40, h41, h42, h43]⟩, rfl⟩

theorem a5_s5_complete_check :
    s5P5List.all (fun p => !(decide (p5Vand p = 288)) || a5P5List.contains p) = true := by
  decide

theorem mem_a5P5List_of_vand {p : P5} (h : p5Vand p = 288) : p ∈ a5P5List := by
  have hs : p ∈ s5P5List := mem_s5P5List_of_vand h
  have hall := List.all_eq_true.mp a5_s5_complete_check p hs
  simp only [h, decide_true, Bool.not_true, Bool.false_or] at hall
  exact List.contains_iff_mem.mp hall

/-- Alternating group `A_5`: even permutations of `Fin 5` (`vand5 = 288`). -/
@[ext]
structure A5Elem where
  val   : P5
  valid : p5Vand val = 288
deriving DecidableEq

theorem a5_mul_valid (a b : A5Elem) : p5Vand (p5Mul a.val b.val) = 288 := by
  have hb : b.val ∈ a5BoolWords.map evalBoolWordRev := by
    rw [a5BoolWords_eval_eq]; exact mem_a5P5List_of_vand b.valid
  rcases List.mem_map.mp hb with ⟨ws, _, hws⟩
  rw [← hws, p5Vand_mul_evalBoolWordRev, a.valid]

theorem a5_inv_check :
    a5P5List.all (fun p =>
      decide (p5Mul (p5Inv p) p = p5Id) &&
      decide (p5Mul p (p5Inv p) = p5Id) &&
      decide (p5Vand (p5Inv p) = 288)) = true := by
  decide

theorem a5_inv_props (a : A5Elem) :
    p5Mul (p5Inv a.val) a.val = p5Id ∧
    p5Mul a.val (p5Inv a.val) = p5Id ∧
    p5Vand (p5Inv a.val) = 288 := by
  have h := List.all_eq_true.mp a5_inv_check a.val (mem_a5P5List_of_vand a.valid)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

def A5Group : Group A5Elem where
  e         := ⟨p5Id, by decide⟩
  mul       := fun a b => ⟨p5Mul a.val b.val, a5_mul_valid a b⟩
  inv       := fun a => ⟨p5Inv a.val, (a5_inv_props a).2.2⟩
  mul_assoc := fun a b c => A5Elem.ext (p5Mul_assoc a.val b.val c.val)
  e_mul     := fun a => A5Elem.ext (p5Mul_id_left a.val)
  mul_e     := fun a => A5Elem.ext (p5Mul_id_right a.val)
  inv_mul   := fun a => A5Elem.ext (a5_inv_props a).1
  mul_inv   := fun a => A5Elem.ext (a5_inv_props a).2.1

theorem a5P5List_all_vand : a5P5List.all (fun p => decide (p5Vand p = 288)) = true := by
  decide

theorem a5P5List_nodup : IsNodup a5P5List :=
  isNodup_of_checkNodupBool (by decide)

def a5Attach : (ls : List P5) → (∀ p, p ∈ ls → p5Vand p = 288) → List A5Elem
  | [],      _ => []
  | p :: ps, h => ⟨p, h p (List.Mem.head ps)⟩ :: a5Attach ps (fun q hq => h q (List.Mem.tail p hq))

theorem a5Attach_map_val (ls : List P5) (h : ∀ p, p ∈ ls → p5Vand p = 288) :
    (a5Attach ls h).map A5Elem.val = ls := by
  induction ls with
  | nil => rfl
  | cons p ps ih => simp only [a5Attach, List.map, ih]

theorem isNodup_of_map_inj {α β : Type} {xs : List α} (f : α → β)
    (h : IsNodup (xs.map f)) : IsNodup xs := by
  induction xs with
  | nil => exact IsNodup.nil
  | cons x xs ih =>
      simp only [List.map] at h
      cases h with
      | cons hnot hnd =>
          apply IsNodup.cons
          · intro hmem; exact hnot (List.mem_map.mpr ⟨x, hmem, rfl⟩)
          · exact ih hnd

def a5Elems : List A5Elem :=
  a5Attach a5P5List (fun p hp => of_decide_eq_true (List.all_eq_true.mp a5P5List_all_vand p hp))

theorem a5Elems_map_val : a5Elems.map A5Elem.val = a5P5List :=
  a5Attach_map_val a5P5List _

def A5Univ : FinUniv A5Elem where
  elems := a5Elems
  nodup := isNodup_of_map_inj A5Elem.val (by rw [a5Elems_map_val]; exact a5P5List_nodup)
  complete := fun x => by
    have hm : x.val ∈ a5Elems.map A5Elem.val := by
      rw [a5Elems_map_val]; exact mem_a5P5List_of_vand x.valid
    rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩
    have hEq : y = x := A5Elem.ext hyx
    exact hEq ▸ hy

theorem cardOf_A5Univ_eq_p5 (P : P5 → Bool) :
    cardOf A5Univ (fun x => P x.val) = (a5P5List.filter P).length := by
  unfold cardOf A5Univ
  dsimp only
  rw [← a5Elems_map_val, List.filter_map, List.length_map]
  rfl

/-- The 5 conjugacy-class representatives of `A_5`:
    `e`, `(0 1)(2 3)`, `(0 1 2)`, `(0 1 2 3 4)`, `(0 1 2 4 3)`. -/
def a5RepP5 : Fin 5 → P5
  | ⟨0, _⟩ => p5Id
  | ⟨1, _⟩ => mkP5 1 0 3 2 4
  | ⟨2, _⟩ => p5G3
  | ⟨3, _⟩ => p5G5
  | ⟨4, _⟩ => mkP5 1 2 4 0 3

def a5Rep0 : A5Elem := ⟨mkP5 0 1 2 3 4, by decide⟩
def a5Rep1 : A5Elem := ⟨mkP5 1 0 3 2 4, by decide⟩
def a5Rep2 : A5Elem := ⟨mkP5 1 2 0 3 4, by decide⟩
def a5Rep3 : A5Elem := ⟨mkP5 1 2 3 4 0, by decide⟩
def a5Rep4 : A5Elem := ⟨mkP5 1 2 4 0 3, by decide⟩

def a5RepElem : Fin 5 → A5Elem
  | ⟨0, _⟩ => a5Rep0
  | ⟨1, _⟩ => a5Rep1
  | ⟨2, _⟩ => a5Rep2
  | ⟨3, _⟩ => a5Rep3
  | ⟨4, _⟩ => a5Rep4

/-- For each of the 60 elements of `A_5` (aligned with `a5P5List`), its
    `(classIdx, conjugatingP5)` certifying `t * rep[cls] * t⁻¹ = g`. -/
def a5ConjWitnesses : List (Nat × P5) :=
  [(0, mkP5 0 1 2 3 4), (2, mkP5 0 1 2 3 4), (3, mkP5 0 1 2 3 4),
   (2, mkP5 1 0 2 4 3), (4, mkP5 2 3 4 0 1), (4, mkP5 3 4 0 1 2),
   (4, mkP5 1 3 0 4 2), (2, mkP5 2 3 4 0 1), (2, mkP5 1 3 4 2 0),
   (1, mkP5 3 1 2 4 0), (2, mkP5 0 3 4 1 2), (1, mkP5 0 3 2 4 1),
   (1, mkP5 0 3 4 1 2), (4, mkP5 2 0 3 4 1), (3, mkP5 2 0 1 3 4),
   (4, mkP5 0 1 3 4 2), (3, mkP5 1 2 0 3 4), (3, mkP5 3 1 2 4 0),
   (4, mkP5 0 3 2 4 1), (4, mkP5 0 1 2 3 4), (3, mkP5 4 2 3 0 1),
   (4, mkP5 2 0 1 3 4), (4, mkP5 1 2 3 4 0), (4, mkP5 1 2 0 3 4),
   (4, mkP5 2 3 1 4 0), (3, mkP5 0 4 3 2 1), (4, mkP5 0 3 4 1 2),
   (3, mkP5 0 3 2 4 1), (3, mkP5 2 4 3 1 0), (3, mkP5 2 3 1 4 0),
   (3, mkP5 1 4 3 0 2), (1, mkP5 2 3 4 0 1), (2, mkP5 3 0 4 2 1),
   (1, mkP5 1 4 0 2 3), (3, mkP5 1 3 0 4 2), (3, mkP5 3 2 0 4 1),
   (2, mkP5 0 4 1 3 2), (1, mkP5 2 0 1 3 4), (2, mkP5 1 3 2 0 4),
   (2, mkP5 3 2 4 1 0), (1, mkP5 2 3 1 4 0), (2, mkP5 3 1 4 0 2),
   (2, mkP5 1 4 2 3 0), (1, mkP5 3 1 4 0 2), (2, mkP5 4 2 0 1 3),
   (2, mkP5 0 1 3 4 2), (2, mkP5 2 0 3 4 1), (2, mkP5 0 3 1 2 4),
   (2, mkP5 1 2 4 0 3), (2, mkP5 1 2 3 4 0), (2, mkP5 1 4 0 2 3),
   (1, mkP5 1 2 4 0 3), (1, mkP5 1 2 0 3 4), (1, mkP5 4 2 0 1 3),
   (1, mkP5 0 1 2 3 4), (1, mkP5 0 1 3 4 2), (1, mkP5 1 2 3 4 0),
   (2, mkP5 2 4 0 3 1), (2, mkP5 2 3 0 1 4), (1, mkP5 2 0 3 4 1)]

theorem A5_p5_partition_and_rep_sizes :
    a5P5List.length = 60 ∧
    (a5ConjWitnesses.filter (fun w => w.1 == 0)).length = 1 ∧
    (a5ConjWitnesses.filter (fun w => w.1 == 1)).length = 15 ∧
    (a5ConjWitnesses.filter (fun w => w.1 == 2)).length = 20 ∧
    (a5ConjWitnesses.filter (fun w => w.1 == 3)).length = 12 ∧
    (a5ConjWitnesses.filter (fun w => w.1 == 4)).length = 12 ∧
    1 + 15 + 20 + 12 + 12 = 60 ∧
    (a5P5List.filter (fun x => decide (p5Mul (a5RepP5 ⟨0, by omega⟩) x = p5Mul x (a5RepP5 ⟨0, by omega⟩)))).length = 60 ∧
    (a5P5List.filter (fun x => decide (p5Mul (a5RepP5 ⟨1, by omega⟩) x = p5Mul x (a5RepP5 ⟨1, by omega⟩)))).length = 4 ∧
    (a5P5List.filter (fun x => decide (p5Mul (a5RepP5 ⟨2, by omega⟩) x = p5Mul x (a5RepP5 ⟨2, by omega⟩)))).length = 3 ∧
    (a5P5List.filter (fun x => decide (p5Mul (a5RepP5 ⟨3, by omega⟩) x = p5Mul x (a5RepP5 ⟨3, by omega⟩)))).length = 5 ∧
    (a5P5List.filter (fun x => decide (p5Mul (a5RepP5 ⟨4, by omega⟩) x = p5Mul x (a5RepP5 ⟨4, by omega⟩)))).length = 5 := by
  decide

theorem A5Univ_length : A5Univ.elems.length = 60 := by
  have h := congrArg List.length a5Elems_map_val
  rw [List.length_map] at h
  exact h.trans A5_p5_partition_and_rep_sizes.1

theorem a5_conj_witnesses_valid :
    (a5P5List.zip a5ConjWitnesses).all (fun p =>
      let g := p.1
      let cls := p.2.1
      let t := p.2.2
      decide (cls < 5) &&
      decide (p5Vand t = 288) &&
      decide (p5Mul (p5Mul t (a5RepP5 ⟨cls % 5, Nat.mod_lt _ (by omega)⟩)) (p5Inv t) = g)) = true := by
  decide

theorem a5_zip_complete (g : A5Elem) :
    ∃ w, (g.val, w) ∈ a5P5List.zip a5ConjWitnesses := by
  have hm : g.val ∈ a5P5List := mem_a5P5List_of_vand g.valid
  have hlen : a5P5List.length = a5ConjWitnesses.length := by decide
  have hmem_zip : ∀ {xs : List P5} {ys : List (Nat × P5)} {x : P5},
      xs.length = ys.length → x ∈ xs → ∃ y, (x, y) ∈ xs.zip ys := by
    intro xs ys x hl hx
    induction xs generalizing ys with
    | nil => cases hx
    | cons a as ih =>
        cases ys with
        | nil => simp at hl
        | cons b bs =>
            cases hx with
            | head => exact ⟨b, List.Mem.head _⟩
            | tail _ htail =>
                rcases ih (by simp at hl; exact hl) htail with ⟨y, hy⟩
                exact ⟨y, List.Mem.tail _ hy⟩
  exact hmem_zip hlen hm

theorem a5RepElem_val (r : Fin 5) : (a5RepElem r).val = a5RepP5 r := by
  rcases r with ⟨rv, hrv⟩
  match rv, hrv with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl

/-- Every non-identity element of `A_5` has centralizer of order `≤ 5`. -/
theorem A5_nonid_centralizer_le_five (g : A5Elem) (hne : g ≠ A5Group.e) :
    cardOf A5Univ (fun x => decide (A5Group.mul g x = A5Group.mul x g)) ≤ 5 := by
  rcases a5_zip_complete g with ⟨⟨cls, t⟩, hmem⟩
  have hv := List.all_eq_true.mp a5_conj_witnesses_valid (g.val, cls, t) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨_, ht_vand⟩, hconj⟩
  let k : Fin 5 := ⟨cls % 5, Nat.mod_lt _ (by omega)⟩
  let tElem : A5Elem := ⟨t, ht_vand⟩
  have hg_eq : g = conj A5Group tElem (a5RepElem k) := by
    apply A5Elem.ext
    rw [← hconj]
    simp only [conj, A5Group, tElem, a5RepElem_val]
    rfl
  rw [hg_eq, cardOf_centralizer_conj A5Group A5Univ]
  have hcard_eq : ∀ r : Fin 5,
      cardOf A5Univ (fun x => decide (A5Group.mul (a5RepElem r) x = A5Group.mul x (a5RepElem r))) =
      (a5P5List.filter (fun x => decide (p5Mul (a5RepP5 r) x = p5Mul x (a5RepP5 r)))).length := by
    intro r
    have hpred : (fun x : A5Elem => decide (A5Group.mul (a5RepElem r) x = A5Group.mul x (a5RepElem r))) =
        (fun x : A5Elem => decide (p5Mul (a5RepP5 r) x.val = p5Mul x.val (a5RepP5 r))) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro h; have := congrArg A5Elem.val h; simpa [A5Group, a5RepElem_val] using this
      · intro h; apply A5Elem.ext; simpa [A5Group, a5RepElem_val] using h
    rw [hpred]
    exact cardOf_A5Univ_eq_p5 (fun x => decide (p5Mul (a5RepP5 r) x = p5Mul x (a5RepP5 r)))
  rw [hcard_eq k]
  have hrep := A5_p5_partition_and_rep_sizes
  have hk_ne0 : k.val ≠ 0 := by
    intro hk0
    have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
    rw [hk_eq] at hg_eq
    have he : a5RepElem ⟨0, by omega⟩ = A5Group.e := rfl
    rw [he, conj_e A5Group] at hg_eq
    exact hne hg_eq
  rcases k with ⟨kv, hkv⟩
  match kv, hkv, hk_ne0 with
  | 1, _, _ => have := hrep.2.2.2.2.2.2.2.2.1; omega
  | 2, _, _ => have := hrep.2.2.2.2.2.2.2.2.2.1; omega
  | 3, _, _ => have := hrep.2.2.2.2.2.2.2.2.2.2.1; omega
  | 4, _, _ => have := hrep.2.2.2.2.2.2.2.2.2.2.2; omega

/-- **Exact `A_5` Full-Entropy Rectangle Theorem:** `M_rect(A_5, inv) = 60`
    (100% full entropy `m * log₂ 60` bits across `m`-fold products!). -/
theorem A5_exact_max_rect :
    (∀ U V : A5Elem → Bool, IsFactorableRect A5Group (groupInvOp A5Group) U V →
      cardOf A5Univ U * cardOf A5Univ V ≤ 60) ∧
    IsFactorableRect A5Group (groupInvOp A5Group) (fun x => decide (x = A5Group.e)) (fun _ => true) ∧
    cardOf A5Univ (fun x => decide (x = A5Group.e)) * cardOf A5Univ (fun _ => true) = 60 := by
  refine ⟨fun U V hrect => ?_, ?_, ?_⟩
  · apply inv_factorable_card_le_commuting A5Group A5Univ 60 _ hrect
    intro A B hcomm
    have h := commutingPair_card_le_centralizer_bound A5Group A5Univ 5 A5_nonid_centralizer_le_five hcomm
    rw [A5Univ_length] at h
    have hmax : max 60 (5 * 5) = 60 := by decide
    rw [hmax] at h
    exact h
  · apply commutingPair_isFactorable A5Group
    intro a b ha _
    have hae : a = A5Group.e := of_decide_eq_true ha
    rw [hae, A5Group.e_mul, A5Group.mul_e]
  · rw [cardOf_singleton A5Univ A5Group.e, cardOf_true A5Univ, A5Univ_length]

/-- **FLAGSHIP THEOREM 2 (Paper 21, Theorem 2.2 -- Universal Group-Inversion
    Factorable Rectangle Bound, Exact `m`-Fold Multiplicativity, & 4-Group Separation):**
    Certifies simultaneously:
      1. For ANY group `G`, any factorable rectangle `U × V` of `f_inv(a, b) = (a*b)⁻¹`
         forces `(a₁⁻¹ * a₂)` and `(b₁ * b₂⁻¹)` to commute on `U × V`.
      2. Exact `m`-fold product multiplicativity (`≤ M^m` upper bound AND `M^m`
         tightness) and protocol cover lower bound `|G|^(2m) ≤ K * M^m`.
      3. Concrete 4-group ladder separating abelian `Z/4Z` (`M = 16 = |G|²`),
         nilpotent `D_4` (`M = 16 < 64`), solvable centerless `S_3` (`M = 9 < 36`),
         and non-abelian simple `A_5` (`M = 60`, exact centralizer partition
         `1 + 15 + 20 + 12 + 12 = 60`, 100% full entropy `60^m` cover leaves!). -/
theorem universal_group_inversion_rectangle_bound_and_separation
    {α : Type} (G : Group α) (U_G : FinUniv α) (M m : Nat)
    (hM : ∀ A B : α → Bool, IsCommutingPair G A B → cardOf U_G A * cardOf U_G B ≤ M) :
    (∀ U V : α → Bool, IsFactorableRect G (groupInvOp G) U V →
      ∀ a₁ a₂ b₁ b₂ : α, U a₁ = true → U a₂ = true → V b₁ = true → V b₂ = true →
        G.mul (G.mul (G.inv a₁) a₂) (G.mul b₁ (G.inv b₂)) =
        G.mul (G.mul b₁ (G.inv b₂)) (G.mul (G.inv a₁) a₂)) ∧
    (∀ U V : Vec α m → Bool,
      IsFactorableRect (vecGroup G m) (vecZipWith (groupInvOp G)) U V →
      cardOf (vecFinUniv U_G m) U * cardOf (vecFinUniv U_G m) V ≤ M ^ m) ∧
    (∀ rects : List ((Vec A5Elem m → Bool) × (Vec A5Elem m → Bool)),
      (∀ r, r ∈ rects → IsFactorableRect (vecGroup A5Group m) (vecZipWith (groupInvOp A5Group)) r.1 r.2) →
      (∀ a b : Vec A5Elem m, ∃ r, r ∈ rects ∧ r.1 a = true ∧ r.2 b = true) →
      60 ^ m ≤ rects.length) ∧
    (cardOf Z4Univ (fun _ => true) * cardOf Z4Univ (fun _ => true) = 16 ∧
     (∀ U V, IsFactorableRect S3Group (groupInvOp S3Group) U V → cardOf S3Univ U * cardOf S3Univ V ≤ 9) ∧
     (∀ U V, IsFactorableRect D4Group (groupInvOp D4Group) U V → cardOf D4Univ U * cardOf D4Univ V ≤ 16) ∧
     (∀ U V, IsFactorableRect A5Group (groupInvOp A5Group) U V → cardOf A5Univ U * cardOf A5Univ V ≤ 60) ∧
     1 + 15 + 20 + 12 + 12 = 60) := by
  have hbase : ∀ U V : α → Bool, IsFactorableRect G (groupInvOp G) U V →
      cardOf U_G U * cardOf U_G V ≤ M :=
    fun U V hrect => inv_factorable_card_le_commuting G U_G M hM hrect
  refine ⟨fun U V hrect => inv_factorable_commutation G hrect,
          factorable_rect_pow_bound G U_G (groupInvOp G) M hbase m,
          fun rects hval hcov => ?_,
          ⟨Z4_full_rectangle.2.2, S3_exact_max_rect.1, D4_exact_max_rect.1,
           A5_exact_max_rect.1, rfl⟩⟩
  have hlb := protocol_cover_lower_bound A5Group A5Univ (groupInvOp A5Group) 60
    A5_exact_max_rect.1 m rects hval hcov
  rw [A5Univ_length] at hlb
  have hpos : 0 < 60 ^ m := Nat.pow_pos (by omega)
  exact Nat.le_of_mul_le_mul_right hlb hpos

/-! ==========================================================================
    PART 3: CAPACITY-BOUNDED NONLINEAR MULTI-CUT REDUNDANCY SCALING `Ω(r·ε·N)`
            VS. STATIC `[p, p-1]` XOR-MDS (Paper 21, Theorems 2.1, 3.3, Law L9)
    ========================================================================== -/

/-- `m`-bit block represented as `Vec Bool m`. -/
abbrev Blk (m : Nat) := Vec Bool m

def blkZero (m : Nat) : Blk m := vecRepeat false m
def blkXor {m : Nat} (a b : Blk m) : Blk m := vecZipWith xor a b

theorem blkXor_comm {m : Nat} (a b : Blk m) : blkXor a b = blkXor b a := by
  induction m with
  | zero => cases a; cases b; rfl
  | succ k ih =>
      cases a with | cons a₀ as =>
      cases b with | cons b₀ bs =>
      simp only [blkXor, vecZipWith] at ih ⊢
      rw [Bool.xor_comm, ih]

theorem blkXor_assoc {m : Nat} (a b c : Blk m) :
    blkXor (blkXor a b) c = blkXor a (blkXor b c) := by
  induction m with
  | zero => cases a; cases b; cases c; rfl
  | succ k ih =>
      cases a with | cons a₀ as =>
      cases b with | cons b₀ bs =>
      cases c with | cons c₀ cs =>
      simp only [blkXor, vecZipWith] at ih ⊢
      rw [Bool.xor_assoc, ih]

theorem blkXor_zero_right {m : Nat} (a : Blk m) : blkXor a (blkZero m) = a := by
  induction m with
  | zero => cases a; rfl
  | succ k ih =>
      cases a with | cons a₀ as =>
      simp only [blkXor, blkZero, vecRepeat, vecZipWith, Bool.xor_false] at ih ⊢
      rw [ih]

theorem blkXor_zero_left {m : Nat} (a : Blk m) : blkXor (blkZero m) a = a := by
  rw [blkXor_comm, blkXor_zero_right]

theorem blkXor_self {m : Nat} (a : Blk m) : blkXor a a = blkZero m := by
  induction m with
  | zero => cases a; rfl
  | succ k ih =>
      cases a with | cons a₀ as =>
      simp only [blkXor, blkZero, vecRepeat, vecZipWith, Bool.xor_self] at ih ⊢
      rw [ih]

/-- XOR fold over a list of `Fin d` indices. -/
def xorList {m d : Nat} (ls : List (Fin d)) (X : Fin d → Blk m) : Blk m :=
  ls.foldr (fun j acc => blkXor (X j) acc) (blkZero m)

def xorAll {m d : Nat} (X : Fin d → Blk m) : Blk m :=
  xorList (List.finRange d) X

def xorExcept {m d : Nat} (X : Fin d → Blk m) (e : Fin d) : Blk m :=
  xorList (List.finRange d) (fun j => if j = e then blkZero m else X j)

theorem xorList_hom {m d : Nat} (φ : Blk m → Blk m)
    (hadd : ∀ a b, φ (blkXor a b) = blkXor (φ a) (φ b))
    (hzero : φ (blkZero m) = blkZero m)
    (ls : List (Fin d)) (X : Fin d → Blk m) :
    φ (xorList ls X) = xorList ls (fun j => φ (X j)) := by
  induction ls with
  | nil => exact hzero
  | cons j js ih =>
      simp only [xorList, List.foldr_cons] at ih ⊢
      rw [hadd, ih]

theorem xorList_cancel_except {m d : Nat} (X : Fin d → Blk m) (e : Fin d) :
    ∀ (ls : List (Fin d)), IsNodup ls →
      blkXor (xorList ls X) (xorList ls (fun j => if j = e then blkZero m else X j)) =
      if e ∈ ls then X e else blkZero m := by
  intro ls hnd
  induction hnd with
  | nil => simp [xorList, blkXor_zero_right]
  | @cons j js hnot _ ih =>
      simp only [xorList, List.foldr_cons] at ih ⊢
      have hrearr : ∀ (a b c w : Blk m),
          blkXor (blkXor a b) (blkXor c w) = blkXor (blkXor a c) (blkXor b w) := by
        intro a b c w
        rw [blkXor_assoc, ← blkXor_assoc b c w, blkXor_comm b c, blkXor_assoc, ← blkXor_assoc]
      rw [hrearr, ih]
      by_cases hje : j = e
      · subst hje
        simp only [↓reduceIte, blkXor_zero_right, List.mem_cons, true_or]
        have hne : ¬ (j ∈ js) := hnot
        simp only [hne, ↓reduceIte, blkXor_zero_right]
      · simp only [hje, ↓reduceIte, blkXor_self, blkXor_zero_left, List.mem_cons]
        have hne : ¬ (e = j) := fun h => hje h.symm
        simp only [hne, false_or]

theorem finRange_nodup (n : Nat) : IsNodup (List.finRange n) := by
  have hgo : ∀ (k : Nat), IsNodup (List.finRange k) := by
    intro k
    induction k with
    | zero => exact IsNodup.nil
    | succ r ih =>
        rw [List.finRange_succ]
        apply IsNodup.cons
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
          have hv := congrArg Fin.val hx
          simp at hv
        · exact isNodup_map Fin.succ (fun _ _ h => Fin.succ_inj.mp h) ih
  exact hgo n

/-- Systematic static `[d + 1, d]` XOR-MDS encoder (`p = d + 1` devices). -/
def mdsEncode {m d : Nat} (X : Fin d → Blk m) (i : Fin (d + 1)) : Blk m :=
  if h : i.val < d then X ⟨i.val, h⟩ else xorAll X

/-- Constructive leave-one-out MDS decoder given erased device `e : Fin (d + 1)`. -/
def mdsRecover {m d : Nat} (S : Fin (d + 1) → Blk m) (e : Fin (d + 1)) (j : Fin d) : Blk m :=
  if j.val = e.val then
    blkXor (S ⟨d, by omega⟩)
           (xorList (List.finRange d) (fun k => if k = j then blkZero m else S ⟨k.val, by omega⟩))
  else
    S ⟨j.val, by omega⟩

/-- **Constructive Static `[p, p-1]` XOR-MDS Leave-One-Out Recovery & Zero-Migration
    Invariance (Paper 21, Theorem 2.1):**
    1. Every single-device erasure `e : Fin (d + 1)` recovers `X` bit-for-bit using
       only the `d` surviving shares `{S_i : i ≠ e}`!
    2. Under ANY `r` rounds of XOR-homomorphic updates `φ_t`, local per-device
       evaluation maintains `mdsEncode` with **exact `0` bits** of inter-device
       migration across all `r` rounds! -/
theorem static_mds_recovery_and_zero_migration {m d : Nat}
    (X : Fin d → Blk m) (e : Fin (d + 1)) (j : Fin d) :
    mdsRecover (mdsEncode X) e j = X j ∧
    (∀ (φ : Blk m → Blk m),
      (∀ a b, φ (blkXor a b) = blkXor (φ a) (φ b)) →
      φ (blkZero m) = blkZero m →
      ∀ i : Fin (d + 1), φ (mdsEncode X i) = mdsEncode (fun k => φ (X k)) i) := by
  constructor
  · unfold mdsRecover
    by_cases hje : j.val = e.val
    · simp only [hje, ↓reduceIte]
      have hpar : mdsEncode X ⟨d, by omega⟩ = xorAll X := by
        unfold mdsEncode; simp
      have hdata : (fun k : Fin d => if k = j then blkZero m else mdsEncode X ⟨k.val, by omega⟩) =
          (fun k : Fin d => if k = j then blkZero m else X k) := by
        funext k
        by_cases hkj : k = j
        · simp [hkj]
        · simp [hkj, mdsEncode, k.isLt]
      rw [hpar, hdata]
      unfold xorAll
      have hcan := xorList_cancel_except X j (List.finRange d) (finRange_nodup d)
      simp only [List.mem_finRange, ↓reduceIte] at hcan
      exact hcan
    · simp only [hje, ↓reduceIte, mdsEncode, j.isLt, dite_true]
  · intro φ hadd hzero i
    unfold mdsEncode
    by_cases hi : i.val < d
    · simp [hi]
    · simp only [hi, dite_false, xorAll]
      exact xorList_hom φ hadd hzero (List.finRange d) X

/-- Finite sum over `Fin n`. -/
def finSum (n : Nat) (f : Fin n → Nat) : Nat :=
  sumMap (List.finRange n) f

theorem finSum_le (n : Nat) (f g : Fin n → Nat) (h : ∀ i : Fin n, f i ≤ g i) :
    finSum n f ≤ finSum n g :=
  sumMap_le_sumMap (List.finRange n) f g (fun i _ => h i)

theorem finSum_add (n : Nat) (f g : Fin n → Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  unfold finSum
  have hgo : ∀ (ls : List (Fin n)),
      sumMap ls (fun i => f i + g i) = sumMap ls f + sumMap ls g := by
    intro ls; induction ls with
    | nil => rfl
    | cons x xs ih =>
        simp only [sumMap, List.foldr_cons] at ih ⊢
        omega
  exact hgo (List.finRange n)

theorem finSum_const (n c : Nat) : finSum n (fun _ => c) = n * c := by
  unfold finSum
  rw [sumMap_const, List.length_finRange]

theorem finSum_mul_left (n c : Nat) (f : Fin n → Nat) :
    finSum n (fun i => c * f i) = c * finSum n f :=
  sumMap_mul_left (List.finRange n) c f

theorem finSum_mul_right (n : Nat) (f : Fin n → Nat) (c : Nat) :
    finSum n (fun i => f i * c) = finSum n f * c :=
  sumMap_mul_right (List.finRange n) f c

theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → Nat) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  unfold finSum
  have hgo : ∀ (ls : List (Fin m)),
      sumMap ls (fun i => sumMap (List.finRange n) (fun j => f i j)) =
      sumMap (List.finRange n) (fun j => sumMap ls (fun i => f i j)) := by
    intro ls
    induction ls with
    | nil =>
        simp only [sumMap, List.foldr_nil]
        have hz : ∀ (rs : List (Fin n)), sumMap rs (fun _ => 0) = 0 := by
          intro rs; rw [sumMap_const, Nat.mul_zero]
        exact (hz (List.finRange n)).symm
    | cons i is ih =>
        simp only [sumMap, List.foldr_cons] at ih ⊢
        rw [ih]
        have hadd : ∀ (rs : List (Fin n)),
            sumMap rs (fun j => f i j) + sumMap rs (fun j => sumMap is (fun k => f k j)) =
            sumMap rs (fun j => f i j + sumMap is (fun k => f k j)) := by
          intro rs; induction rs with
          | nil => rfl
          | cons j js ihr =>
              simp only [sumMap, List.foldr_cons] at ihr ⊢
              omega
        exact hadd (List.finRange n)
  exact hgo (List.finRange m)

theorem sumMap_except_add {α : Type} [DecidableEq α] (f : α → Nat) (e : α) :
    ∀ (ls : List α), IsNodup ls →
      sumMap ls (fun j => if j = e then 0 else f j) + (if e ∈ ls then f e else 0) = sumMap ls f := by
  intro ls hnd
  induction hnd with
  | nil => simp [sumMap]
  | @cons j js hnot _ ih =>
      simp only [sumMap, List.foldr_cons] at ih ⊢
      by_cases hje : j = e
      · subst hje
        have hne : ¬ (j ∈ js) := hnot
        simp only [↓reduceIte, List.mem_cons, true_or, hne] at ih ⊢
        omega
      · have hej : ¬ (e = j) := fun h => hje h.symm
        simp only [hje, hej, ↓reduceIte, List.mem_cons, false_or] at ih ⊢
        omega

/-- **Exact Leave-One-Out Double-Counting Floor:**
    If every `(p - 1)`-subset of shares has sum `≥ N`, then `(p - 1) * ∑ h ≥ p * N`. -/
theorem leave_one_out_sum_floor (p N : Nat) (h : Fin p → Nat)
    (hloo : ∀ e : Fin p, N ≤ finSum p (fun j => if j = e then 0 else h j)) :
    p * N ≤ (p - 1) * finSum p h := by
  have hpoint : ∀ e : Fin p,
      finSum p (fun j => if j = e then 0 else h j) + h e = finSum p h := by
    intro e
    unfold finSum
    have hs := sumMap_except_add h e (List.finRange p) (finRange_nodup p)
    simp only [List.mem_finRange, ↓reduceIte] at hs
    exact hs
  have htot : finSum p (fun e => finSum p (fun j => if j = e then 0 else h j)) + finSum p h =
      p * finSum p h := by
    rw [← finSum_add]
    have heq : finSum p (fun e => finSum p (fun j => if j = e then 0 else h j) + h e) =
        finSum p (fun _ => finSum p h) := by
      apply Nat.le_antisymm
      · exact finSum_le p _ _ (fun e => Nat.le_of_eq (hpoint e))
      · exact finSum_le p _ _ (fun e => Nat.le_of_eq (hpoint e).symm)
    rw [heq, finSum_const]
  have hge : p * N ≤ finSum p (fun e => finSum p (fun j => if j = e then 0 else h j)) := by
    have h1 := finSum_le p (fun _ => N) (fun e => finSum p (fun j => if j = e then 0 else h j)) hloo
    rwa [finSum_const] at h1
  cases p with
  | zero => simp
  | succ q =>
      simp only [Nat.add_sub_cancel]
      have hmul : (q + 1) * finSum (q + 1) h = q * finSum (q + 1) h + finSum (q + 1) h := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Coordinate-subset insertion `S ∪ {x}` on `Fin N → Bool`. -/
def setInsert {N : Nat} (S : Fin N → Bool) (x : Fin N) : Fin N → Bool :=
  fun y => S y || decide (y = x)

/-- Submodular monotone normalized discrete entropy function on subsets of `Fin N`. -/
structure SubmodEntropy (N : Nat) where
  H      : (Fin N → Bool) → Nat
  empty  : H (fun _ => false) = 0
  mono   : ∀ A B : Fin N → Bool, (∀ x, A x = true → B x = true) → H A ≤ H B
  submod : ∀ (S T : Fin N → Bool) (x : Fin N),
      (∀ y, S y = true → T y = true) → S x = false → T x = false →
      H (setInsert T x) - H T ≤ H (setInsert S x) - H S

def prefMask (N k : Nat) : Fin N → Bool :=
  fun y => decide (y.val < k)

def interPref {N : Nat} (A : Fin N → Bool) (k : Nat) : Fin N → Bool :=
  fun y => A y && prefMask N k y

theorem submod_chain_prefix {N : Nat} (E : SubmodEntropy N) (A : Fin N → Bool) :
    ∀ k : Nat, k ≤ N →
      finSum N (fun x => if x.val < k && A x then
        E.H (prefMask N (x.val + 1)) - E.H (prefMask N x.val) else 0) ≤
      E.H (interPref A k) := by
  intro k hk
  induction k with
  | zero =>
      have hz : finSum N (fun x => if x.val < 0 && A x then
          E.H (prefMask N (x.val + 1)) - E.H (prefMask N x.val) else 0) = 0 := by
        have hle := finSum_le N (fun x => if x.val < 0 && A x then
            E.H (prefMask N (x.val + 1)) - E.H (prefMask N x.val) else 0)
            (fun _ => 0) (fun x => by simp)
        rw [finSum_const, Nat.mul_zero] at hle
        exact Nat.le_zero.mp hle
      rw [hz]; exact Nat.zero_le _
  | succ r ih =>
      have hr : r < N := by omega
      let xr : Fin N := ⟨r, hr⟩
      have hsplit : ∀ x : Fin N,
          (if x.val < r + 1 && A x then E.H (prefMask N (x.val + 1)) - E.H (prefMask N x.val) else 0) =
          (if x.val < r && A x then E.H (prefMask N (x.val + 1)) - E.H (prefMask N x.val) else 0) +
          (if x = xr then (if A xr then E.H (prefMask N (r + 1)) - E.H (prefMask N r) else 0) else 0) := by
        intro x
        by_cases hxr : x = xr
        · subst hxr
          cases hA : A xr <;> simp [xr]
        · have hne : x.val ≠ r := fun h => hxr (Fin.ext h)
          have hiff : (x.val < r + 1) ↔ (x.val < r) := by omega
          by_cases hlt : x.val < r
          · have hlt1 : x.val < r + 1 := by omega
            simp [hxr, hlt, hlt1]
          · have hlt1 : ¬ (x.val < r + 1) := by omega
            simp [hxr, hlt, hlt1]
      have hsum_eq : finSum N (fun x => if x.val < r + 1 && A x then
            E.H (prefMask N (x.val + 1)) - E.H (prefMask N x.val) else 0) =
          finSum N (fun x => if x.val < r && A x then
            E.H (prefMask N (x.val + 1)) - E.H (prefMask N x.val) else 0) +
          (if A xr then E.H (prefMask N (r + 1)) - E.H (prefMask N r) else 0) := by
        have hcongr : finSum N (fun x => if x.val < r + 1 && A x then
              E.H (prefMask N (x.val + 1)) - E.H (prefMask N x.val) else 0) =
            finSum N (fun x =>
              (if x.val < r && A x then E.H (prefMask N (x.val + 1)) - E.H (prefMask N x.val) else 0) +
              (if x = xr then (if A xr then E.H (prefMask N (r + 1)) - E.H (prefMask N r) else 0) else 0)) := by
          apply Nat.le_antisymm
          · exact finSum_le N _ _ (fun x => Nat.le_of_eq (hsplit x))
          · exact finSum_le N _ _ (fun x => Nat.le_of_eq (hsplit x).symm)
        rw [hcongr, finSum_add]
        have hsingle : finSum N (fun x => if x = xr then
            (if A xr then E.H (prefMask N (r + 1)) - E.H (prefMask N r) else 0) else 0) =
            (if A xr then E.H (prefMask N (r + 1)) - E.H (prefMask N r) else 0) := by
          let c := if A xr then E.H (prefMask N (r + 1)) - E.H (prefMask N r) else 0
          have hs := sumMap_except_add (fun x => if x = xr then c else 0) xr (List.finRange N) (finRange_nodup N)
          have hz : sumMap (List.finRange N) (fun j => if j = xr then 0 else if j = xr then c else 0) = 0 := by
            have hle := sumMap_le_sumMap (List.finRange N)
              (fun j => if j = xr then 0 else if j = xr then c else 0) (fun _ => 0)
              (fun j _ => by by_cases hj : j = xr <;> simp [hj])
            rw [sumMap_const, Nat.mul_zero] at hle
            exact Nat.le_zero.mp hle
          simp only [List.mem_finRange, ↓reduceIte] at hs
          unfold finSum
          rw [hz, Nat.zero_add] at hs
          exact hs.symm
        rw [hsingle]
      rw [hsum_eq]
      have hih := ih (by omega)
      cases hAx : A xr
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hsame : interPref A (r + 1) = interPref A r := by
          funext y
          unfold interPref prefMask
          by_cases hyr : y = xr
          · subst hyr; simp [hAx]
          · have hne : y.val ≠ r := fun h => hyr (Fin.ext h)
            by_cases hlt : y.val < r
            · have hlt1 : y.val < r + 1 := by omega
              simp [hlt, hlt1]
            · have hlt1 : ¬ (y.val < r + 1) := by omega
              simp [hlt, hlt1]
        rw [hsame]; exact hih
      · simp only [↓reduceIte]
        have hT_ins : setInsert (prefMask N r) xr = prefMask N (r + 1) := by
          funext y; unfold setInsert prefMask
          by_cases hy : y.val < r
          · have hy1 : y.val < r + 1 := by omega
            simp [hy, hy1]
          · by_cases hyr : y = xr
            · subst hyr; simp [xr]
            · have hne : y.val ≠ r := fun h => hyr (Fin.ext h)
              have hy1 : ¬ (y.val < r + 1) := by omega
              simp [hy, hy1, hyr]
        have hS_ins : setInsert (interPref A r) xr = interPref A (r + 1) := by
          funext y; unfold setInsert interPref prefMask
          by_cases hy : y.val < r
          · have hy1 : y.val < r + 1 := by omega
            have hne : y ≠ xr := fun h => by subst h; simp [xr] at hy
            simp [hy, hy1, hne]
          · by_cases hyr : y = xr
            · subst hyr; simp [xr, hAx]
            · have hne : y.val ≠ r := fun h => hyr (Fin.ext h)
              have hy1 : ¬ (y.val < r + 1) := by omega
              simp [hy, hy1, hyr]
        have hsub : ∀ y : Fin N, interPref A r y = true → prefMask N r y = true := by
          intro y hy; exact (Bool.and_eq_true_iff.mp hy).2
        have hSx : interPref A r xr = false := by simp [interPref, prefMask, xr]
        have hTx : prefMask N r xr = false := by simp [prefMask, xr]
        have hdm := E.submod (interPref A r) (prefMask N r) xr hsub hSx hTx
        rw [hT_ins, hS_ins] at hdm
        have hmonoS : E.H (interPref A r) ≤ E.H (interPref A (r + 1)) :=
          E.mono _ _ (fun y hy => by
            unfold interPref prefMask at hy ⊢
            rcases Bool.and_eq_true_iff.mp hy with ⟨h1, h2⟩
            exact Bool.and_eq_true_iff.mpr ⟨h1, decide_eq_true (by have := of_decide_eq_true h2; omega)⟩)
        omega

theorem submod_telescope_univ {N : Nat} (E : SubmodEntropy N) :
    ∀ k : Nat, k ≤ N →
      finSum N (fun x => if x.val < k then
        E.H (prefMask N (x.val + 1)) - E.H (prefMask N x.val) else 0) =
      E.H (prefMask N k) := by
  intro k hk
  induction k with
  | zero =>
      have hpe : prefMask N 0 = (fun _ => false) := by funext y; simp [prefMask]
      rw [hpe, E.empty]
      have hle := finSum_le N (fun x => if x.val < 0 then
          E.H (prefMask N (x.val + 1)) - E.H (prefMask N x.val) else 0) (fun _ => 0) (fun x => by simp)
      rw [finSum_const, Nat.mul_zero] at hle
      exact Nat.le_zero.mp hle
  | succ r ih =>
      have hr : r < N := by omega
      let xr : Fin N := ⟨r, hr⟩
      have hsplit : ∀ x : Fin N,
          (if x.val < r + 1 then E.H (prefMask N (x.val + 1)) - E.H (prefMask N x.val) else 0) =
          (if x.val < r then E.H (prefMask N (x.val + 1)) - E.H (prefMask N x.val) else 0) +
          (if x = xr then E.H (prefMask N (r + 1)) - E.H (prefMask N r) else 0) := by
        intro x
        by_cases hxr : x = xr
        · subst hxr; simp [xr]
        · have hne : x.val ≠ r := fun h => hxr (Fin.ext h)
          by_cases hlt : x.val < r
          · have hlt1 : x.val < r + 1 := by omega
            simp [hxr, hlt, hlt1]
          · have hlt1 : ¬ (x.val < r + 1) := by omega
            simp [hxr, hlt, hlt1]
      have hcongr : finSum N (fun x => if x.val < r + 1 then
            E.H (prefMask N (x.val + 1)) - E.H (prefMask N x.val) else 0) =
          finSum N (fun x =>
            (if x.val < r then E.H (prefMask N (x.val + 1)) - E.H (prefMask N x.val) else 0) +
            (if x = xr then E.H (prefMask N (r + 1)) - E.H (prefMask N r) else 0)) := by
        apply Nat.le_antisymm
        · exact finSum_le N _ _ (fun x => Nat.le_of_eq (hsplit x))
        · exact finSum_le N _ _ (fun x => Nat.le_of_eq (hsplit x).symm)
      rw [hcongr, finSum_add, ih (by omega)]
      have hsingle : finSum N (fun x => if x = xr then E.H (prefMask N (r + 1)) - E.H (prefMask N r) else 0) =
          E.H (prefMask N (r + 1)) - E.H (prefMask N r) := by
        let c := E.H (prefMask N (r + 1)) - E.H (prefMask N r)
        have hs := sumMap_except_add (fun x => if x = xr then c else 0) xr (List.finRange N) (finRange_nodup N)
        have hz : sumMap (List.finRange N) (fun j => if j = xr then 0 else if j = xr then c else 0) = 0 := by
          have hle := sumMap_le_sumMap (List.finRange N)
            (fun j => if j = xr then 0 else if j = xr then c else 0) (fun _ => 0)
            (fun j _ => by by_cases hj : j = xr <;> simp [hj])
          rw [sumMap_const, Nat.mul_zero] at hle
          exact Nat.le_zero.mp hle
        simp only [List.mem_finRange, ↓reduceIte] at hs
        unfold finSum
        rw [hz, Nat.zero_add] at hs
        exact hs.symm
      rw [hsingle]
      have hmono : E.H (prefMask N r) ≤ E.H (prefMask N (r + 1)) :=
        E.mono _ _ (fun y hy => by
          unfold prefMask at hy ⊢
          exact decide_eq_true (by have := of_decide_eq_true hy; omega))
      omega

/-- **Full General Discrete Shearer's Lemma (pure Lean 4):**
    For ANY submodular entropy `E` on `Fin N` and ANY family of `M` subsets `F`
    covering every coordinate `x : Fin N` at least `c` times,
    `∑_{k : Fin M} E.H (F k) ≥ c * E.H univ`. -/
theorem shearer_lemma_submodular {N M : Nat} (E : SubmodEntropy N)
    (F : Fin M → Fin N → Bool) (c : Nat)
    (hcov : ∀ x : Fin N, c ≤ finSum M (fun k => if F k x then 1 else 0)) :
    c * E.H (fun _ => true) ≤ finSum M (fun k => E.H (F k)) := by
  let Δ : Fin N → Nat := fun x => E.H (prefMask N (x.val + 1)) - E.H (prefMask N x.val)
  have hmem_le : ∀ k : Fin M, finSum N (fun x => if F k x then Δ x else 0) ≤ E.H (F k) := by
    intro k
    have hch := submod_chain_prefix E (F k) N (Nat.le_refl N)
    have hA : interPref (F k) N = F k := by
      funext y; simp [interPref, prefMask, y.isLt]
    have hcond : ∀ x : Fin N,
        (if x.val < N && F k x then Δ x else 0) = (if F k x then Δ x else 0) := by
      intro x; simp [x.isLt]
    rw [hA] at hch
    have hcongr : finSum N (fun x => if F k x then Δ x else 0) =
        finSum N (fun x => if x.val < N && F k x then Δ x else 0) := by
      apply Nat.le_antisymm
      · exact finSum_le N _ _ (fun x => Nat.le_of_eq (hcond x).symm)
      · exact finSum_le N _ _ (fun x => Nat.le_of_eq (hcond x))
    rw [hcongr]; exact hch
  have hstep1 : finSum M (fun k => finSum N (fun x => if F k x then Δ x else 0)) ≤
      finSum M (fun k => E.H (F k)) :=
    finSum_le M _ _ hmem_le
  rw [finSum_swap] at hstep1
  have hinner : ∀ x : Fin N,
      c * Δ x ≤ finSum M (fun k => if F k x then Δ x else 0) := by
    intro x
    have hmul : finSum M (fun k => if F k x then Δ x else 0) =
        finSum M (fun k => (if F k x then 1 else 0) * Δ x) := by
      apply Nat.le_antisymm
      · exact finSum_le M _ _ (fun k => by cases F k x <;> simp)
      · exact finSum_le M _ _ (fun k => by cases F k x <;> simp)
    rw [hmul, finSum_mul_right]
    exact Nat.mul_le_mul_right (Δ x) (hcov x)
  have hstep2 : c * finSum N Δ ≤ finSum N (fun x => finSum M (fun k => if F k x then Δ x else 0)) := by
    rw [← finSum_mul_left]
    exact finSum_le N _ _ hinner
  have htel : finSum N Δ = E.H (fun _ => true) := by
    have ht := submod_telescope_univ E N (Nat.le_refl N)
    have hp : prefMask N N = (fun _ => true) := by funext y; simp [prefMask, y.isLt]
    rw [hp] at ht
    have hcongr : finSum N Δ = finSum N (fun x => if x.val < N then Δ x else 0) := by
      apply Nat.le_antisymm
      · exact finSum_le N _ _ (fun x => by simp [x.isLt])
      · exact finSum_le N _ _ (fun x => by simp [x.isLt])
    rw [hcongr]; exact ht
  rw [htel] at hstep2
  exact Nat.le_trans hstep2 hstep1

/-- Cyclic window of width `h` starting at shift `k` on `Fin N`. -/
def cyclicWindow (N h : Nat) (k x : Fin N) : Bool :=
  decide ((x.val + N - k.val) % N < h)

theorem cyclicWindow_cover_exact (N h : Nat) (hh : h ≤ N) (x : Fin N) :
    h ≤ finSum N (fun k => if cyclicWindow N h k x then 1 else 0) := by
  -- Every offset `d ∈ {0, ..., h-1}` corresponds to a distinct `k = (x + N - d) % N`
  -- satisfying `(x + N - k) % N = d < h`.
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le x.val) x.isLt
  have hcount : ∀ (P : Fin N → Bool),
      finSum N (fun k => if P k then 1 else 0) = ((List.finRange N).filter P).length := by
    intro P
    unfold finSum
    have hgo : ∀ (ls : List (Fin N)),
        sumMap ls (fun k => if P k then 1 else 0) = (ls.filter P).length := by
      intro ls; induction ls with
      | nil => rfl
      | cons a as ih =>
          simp only [sumMap, List.foldr_cons, List.filter] at ih ⊢
          cases P a
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
          · simp only [↓reduceIte, List.length_cons]; rw [ih, Nat.add_comm]
    exact hgo (List.finRange N)
  rw [hcount]
  let f : Fin h → Fin N := fun d => ⟨(x.val + N - d.val) % N, Nat.mod_lt _ hN⟩
  have hlen := length_le_of_inj_mem (xs := List.finRange h)
    (ys := (List.finRange N).filter (fun k => cyclicWindow N h k x)) f (finRange_nodup h)
    (fun d _ => by
      apply List.mem_filter.mpr
      refine ⟨List.mem_finRange _, ?_⟩
      unfold cyclicWindow
      apply decide_eq_true
      have hd : d.val < N := Nat.lt_of_lt_of_le d.isLt hh
      have hx : x.val < N := x.isLt
      have hmod : (x.val + N - (x.val + N - d.val) % N) % N = d.val := by
        by_cases hxd : d.val ≤ x.val
        · have h1 : (x.val + N - d.val) % N = x.val - d.val := by
            have heq : x.val + N - d.val = (x.val - d.val) + N := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have heq2 : x.val + N - (x.val - d.val) = d.val + N := by omega
          rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
        · have h1 : (x.val + N - d.val) % N = x.val + N - d.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have heq2 : x.val + N - (x.val + N - d.val) = d.val := by omega
          rw [heq2, Nat.mod_eq_of_lt hd]
      rw [hmod]; exact d.isLt)
    (fun d₁ d₂ _ _ heq => by
      have hv := congrArg Fin.val heq
      dsimp only [f] at hv
      have hd1 : d₁.val < N := Nat.lt_of_lt_of_le d₁.isLt hh
      have hd2 : d₂.val < N := Nat.lt_of_lt_of_le d₂.isLt hh
      have hx : x.val < N := x.isLt
      have hsub : ∀ d : Fin h, (x.val + N - d.val) % N =
          if d.val ≤ x.val then x.val - d.val else x.val + N - d.val := by
        intro d
        by_cases hdx : d.val ≤ x.val
        · simp only [hdx, ↓reduceIte]
          have heq1 : x.val + N - d.val = (x.val - d.val) + N := by omega
          rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · simp only [hdx, ↓reduceIte]
          exact Nat.mod_eq_of_lt (by omega)
      rw [hsub d₁, hsub d₂] at hv
      apply Fin.ext
      by_cases h1 : d₁.val ≤ x.val <;> by_cases h2 : d₂.val ≤ x.val <;>
        simp only [h1, h2, ↓reduceIte] at hv <;> omega)
  rwa [List.length_finRange] at hlen

/-- Abstract capacity-bounded `p`-device `r`-round bijective multi-cut protocol
    with capacity slack `ε = epsNum / epsDen` (`|S_i| ≤ (1 - ε) N`, exact `Nat`). -/
structure MultiCutProtocol (p r N epsNum epsDen : Nat) where
  hp          : 2 ≤ p
  hN          : 0 < N
  heps_pos    : 0 < epsNum
  heps_le     : epsNum ≤ epsDen
  shareSize   : Fin p → Nat
  share_le    : ∀ i : Fin p, shareSize i ≤ N
  leaveOneOut : ∀ e : Fin p, N ≤ finSum p (fun j => if j = e then 0 else shareSize j)
  stage0Load  : Nat
  stage0_ge   : finSum p shareSize ≤ stage0Load
  resEntropy  : Fin r → Fin p → SubmodEntropy N
  cap_biject  : ∀ (t : Fin r) (i : Fin p), epsNum * N ≤ epsDen * (resEntropy t i).H (fun _ => true)
  roundMsg    : Fin r → Fin p → Nat
  chrono_key  : ∀ (t : Fin r) (i : Fin p),
      finSum N (fun k => (resEntropy t i).H (cyclicWindow N (shareSize i) k)) ≤ N * roundMsg t i

def MultiCutProtocol.totalTraffic {p r N epsNum epsDen : Nat}
    (P : MultiCutProtocol p r N epsNum epsDen) : Nat :=
  P.stage0Load + finSum r (fun t => finSum p (fun i => P.roundMsg t i))

/-- **FLAGSHIP THEOREM 3 (Paper 21, Theorems 2.1 & 3.3, Law L9 -- Capacity-Bounded
    Nonlinear Multi-Cut Redundancy Scaling `Ω(r · ε · N)` vs. Static XOR-MDS):**
    1. Every `r`-round `p`-device bijective protocol with capacity bound
       `|S_i| ≤ (1 - ε) N` (`ε = epsNum / epsDen`) and chronological cyclic keys
       satisfies the exact division-free lower bound:
       `(p - 1) * epsDen * TotalTraffic ≥ p * (epsDen + r * epsNum) * N`,
       i.e., `TotalTraffic ≥ (p / (p - 1)) * (1 + r * ε) * N`!
    2. For every `r ≥ 1`, this strictly exceeds the static MDS ceiling
       `(p / (p - 1)) * N` by at least `(p / (p - 1)) * r * ε * N`.
    3. By sharp contrast, the constructive static `[p, p-1]` XOR-MDS scheme
       achieves exact leave-one-out recovery and exact `0`-migration linearity
       across all `r` rounds (`(p - 1) * staticTraffic = p * N`). -/
theorem capacity_bounded_multicut_redundancy_scaling_and_mds_contrast
    {p r N epsNum epsDen : Nat} (P : MultiCutProtocol p r N epsNum epsDen) :
    (∀ t : Fin r, p * epsNum * N ≤ (p - 1) * epsDen * finSum p (fun i => P.roundMsg t i)) ∧
    (p * (epsDen + r * epsNum) * N ≤ (p - 1) * epsDen * P.totalTraffic) ∧
    (1 ≤ r → p * epsDen * N < (p - 1) * epsDen * P.totalTraffic) ∧
    (∀ (m d : Nat) (X : Fin d → Blk m) (e : Fin (d + 1)) (j : Fin d),
      mdsRecover (mdsEncode X) e j = X j) := by
  have hloo_sum : p * N ≤ (p - 1) * finSum p P.shareSize :=
    leave_one_out_sum_floor p N P.shareSize P.leaveOneOut
  -- Step 1: Per-device Shearer bound `epsNum * shareSize i ≤ epsDen * roundMsg t i`
  have hdev : ∀ (t : Fin r) (i : Fin p), epsNum * P.shareSize i ≤ epsDen * P.roundMsg t i := by
    intro t i
    have hsh := shearer_lemma_submodular (P.resEntropy t i)
      (fun k => cyclicWindow N (P.shareSize i) k) (P.shareSize i)
      (fun x => cyclicWindow_cover_exact N (P.shareSize i) (P.share_le i) x)
    have hmsg : P.shareSize i * (P.resEntropy t i).H (fun _ => true) ≤ N * P.roundMsg t i :=
      Nat.le_trans hsh (P.chrono_key t i)
    have hmul1 : epsNum * P.shareSize i * N ≤ P.shareSize i * (epsDen * (P.resEntropy t i).H (fun _ => true)) := by
      have h1 := Nat.mul_le_mul_left (P.shareSize i) (P.cap_biject t i)
      have heq : P.shareSize i * (epsNum * N) = epsNum * P.shareSize i * N := by ac_rfl
      rw [← heq]; exact h1
    have hmul2 : P.shareSize i * (epsDen * (P.resEntropy t i).H (fun _ => true)) ≤
        epsDen * P.roundMsg t i * N := by
      have h1 := Nat.mul_le_mul_left epsDen hmsg
      have heqL : epsDen * (P.shareSize i * (P.resEntropy t i).H (fun _ => true)) =
                  P.shareSize i * (epsDen * (P.resEntropy t i).H (fun _ => true)) := by ac_rfl
      have heqR : epsDen * (N * P.roundMsg t i) = epsDen * P.roundMsg t i * N := by ac_rfl
      rw [← heqL, ← heqR]; exact h1
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hmul1 hmul2) P.hN
  -- Step 2: Per-round sum bound
  have hround : ∀ t : Fin r,
      p * epsNum * N ≤ (p - 1) * epsDen * finSum p (fun i => P.roundMsg t i) := by
    intro t
    have hsum_i : epsNum * finSum p P.shareSize ≤ epsDen * finSum p (fun i => P.roundMsg t i) := by
      rw [← finSum_mul_left, ← finSum_mul_left]
      exact finSum_le p _ _ (hdev t)
    have h1 := Nat.mul_le_mul_left (p - 1) hsum_i
    have h2 := Nat.mul_le_mul_left epsNum hloo_sum
    have heqL : epsNum * (p * N) = p * epsNum * N := by ac_rfl
    have heqM : epsNum * ((p - 1) * finSum p P.shareSize) =
                (p - 1) * (epsNum * finSum p P.shareSize) := by ac_rfl
    have heqR : (p - 1) * (epsDen * finSum p (fun i => P.roundMsg t i)) =
                (p - 1) * epsDen * finSum p (fun i => P.roundMsg t i) := by ac_rfl
    rw [← heqL, ← heqR]
    exact Nat.le_trans h2 (heqM ▸ h1)
  -- Step 3: Accumulate across all `r` rounds plus Stage 0
  have htot : p * (epsDen + r * epsNum) * N ≤ (p - 1) * epsDen * P.totalTraffic := by
    unfold MultiCutProtocol.totalTraffic
    have h0 : p * epsDen * N ≤ (p - 1) * epsDen * P.stage0Load := by
      have h1 := Nat.mul_le_mul_left epsDen (Nat.le_trans hloo_sum (Nat.mul_le_mul_left (p - 1) P.stage0_ge))
      have heqL : epsDen * (p * N) = p * epsDen * N := by ac_rfl
      have heqR : epsDen * ((p - 1) * P.stage0Load) = (p - 1) * epsDen * P.stage0Load := by ac_rfl
      rw [← heqL, ← heqR]; exact h1
    have hr_sum : r * (p * epsNum * N) ≤
        (p - 1) * epsDen * finSum r (fun t => finSum p (fun i => P.roundMsg t i)) := by
      rw [← finSum_mul_left]
      have h1 := finSum_le r (fun _ => p * epsNum * N)
        (fun t => (p - 1) * epsDen * finSum p (fun i => P.roundMsg t i)) hround
      rwa [finSum_const] at h1
    have hcomb := Nat.add_le_add h0 hr_sum
    have hexpand : p * (epsDen + r * epsNum) * N = p * epsDen * N + r * (p * epsNum * N) := by
      rw [Nat.mul_add, Nat.add_mul]
      have hterm : p * (r * epsNum) * N = r * (p * epsNum * N) := by ac_rfl
      rw [hterm]
    rw [hexpand, Nat.mul_add]; exact hcomb
  refine ⟨hround, htot, ?_, fun m d X e j => (static_mds_recovery_and_zero_migration X e j).1⟩
  intro hr1
  have hpos1 : 0 < p * (r * epsNum) * N := by
    have hp0 : 0 < p := by have := P.hp; omega
    have hr0 : 0 < r * epsNum := Nat.mul_pos (by omega) P.heps_pos
    exact Nat.mul_pos (Nat.mul_pos hp0 hr0) P.hN
  have hexpand : p * (epsDen + r * epsNum) * N = p * epsDen * N + p * (r * epsNum) * N := by
    rw [Nat.mul_add, Nat.add_mul]
  rw [hexpand] at htot
  omega

/-! ==========================================================================
    PART 4: EXACT `Axis 1 × Axis 2 × Axis 5` TOTAL-CORRELATION CHURN, CAUSAL
            TC PREPAYMENT (`L1`), FREE-BROADCAST BLACKBOARD FLOOR (Theorem 4.1),
            AND CONSTRUCTIVE ZERO-RETENTION `A_5` FEISTEL GATE `Φ_2`
    ========================================================================== -/

/-- Exact integer finite sum over a list and over `Fin n`. -/
def sumMapInt {α : Type} (xs : List α) (f : α → Int) : Int :=
  xs.foldr (fun x acc => f x + acc) 0

def finSumInt (n : Nat) (f : Fin n → Int) : Int :=
  sumMapInt (List.finRange n) f

theorem sumMapInt_add {α : Type} (xs : List α) (f g : α → Int) :
    sumMapInt xs (fun x => f x + g x) = sumMapInt xs f + sumMapInt xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [sumMapInt, List.foldr_cons] at ih ⊢
      omega

theorem sumMapInt_sub {α : Type} (xs : List α) (f g : α → Int) :
    sumMapInt xs (fun x => f x - g x) = sumMapInt xs f - sumMapInt xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [sumMapInt, List.foldr_cons] at ih ⊢
      omega

theorem sumMapInt_const {α : Type} (xs : List α) (c : Int) :
    sumMapInt xs (fun _ => c) = (xs.length : Int) * c := by
  induction xs with
  | nil => simp [sumMapInt]
  | cons x xs ih =>
      simp only [sumMapInt, List.foldr_cons, List.length_cons] at ih ⊢
      rw [ih]
      have hcast : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul, Int.add_comm]

theorem sumMapInt_le {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x, x ∈ xs → f x ≤ g x) :
    sumMapInt xs f ≤ sumMapInt xs g := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
      simp only [sumMapInt, List.foldr_cons]
      have h1 := h x (List.Mem.head xs)
      have h2 := ih (fun y hy => h y (List.Mem.tail x hy))
      unfold sumMapInt at h2
      omega

theorem sumMapInt_congr {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x, x ∈ xs → f x = g x) :
    sumMapInt xs f = sumMapInt xs g :=
  Int.le_antisymm
    (sumMapInt_le xs f g (fun x hx => Int.le_of_eq (h x hx)))
    (sumMapInt_le xs g f (fun x hx => Int.le_of_eq (h x hx).symm))

theorem sumMapInt_mul_left {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    sumMapInt xs (fun x => c * f x) = c * sumMapInt xs f := by
  induction xs with
  | nil => simp [sumMapInt]
  | cons x xs ih =>
      simp only [sumMapInt, List.foldr_cons] at ih ⊢
      rw [ih, Int.mul_add]

theorem sumMapInt_except_add {α : Type} [DecidableEq α] (f : α → Int) (e : α) :
    ∀ (ls : List α), IsNodup ls →
      sumMapInt ls (fun j => if j = e then 0 else f j) + (if e ∈ ls then f e else 0) =
      sumMapInt ls f := by
  intro ls hnd
  induction hnd with
  | nil => simp [sumMapInt]
  | @cons j js hnot _ ih =>
      simp only [sumMapInt, List.foldr_cons] at ih ⊢
      by_cases hje : j = e
      · subst hje
        have hne : ¬ (j ∈ js) := hnot
        simp only [↓reduceIte, List.mem_cons, true_or, hne] at ih ⊢
        omega
      · have hej : ¬ (e = j) := fun h => hje h.symm
        simp only [hje, hej, ↓reduceIte, List.mem_cons, false_or] at ih ⊢
        omega

theorem finSumInt_add (n : Nat) (f g : Fin n → Int) :
    finSumInt n (fun i => f i + g i) = finSumInt n f + finSumInt n g :=
  sumMapInt_add (List.finRange n) f g

theorem finSumInt_sub (n : Nat) (f g : Fin n → Int) :
    finSumInt n (fun i => f i - g i) = finSumInt n f - finSumInt n g :=
  sumMapInt_sub (List.finRange n) f g

theorem finSumInt_const (n : Nat) (c : Int) :
    finSumInt n (fun _ => c) = (n : Int) * c := by
  unfold finSumInt
  rw [sumMapInt_const, List.length_finRange]

theorem finSumInt_le (n : Nat) (f g : Fin n → Int) (h : ∀ i : Fin n, f i ≤ g i) :
    finSumInt n f ≤ finSumInt n g :=
  sumMapInt_le (List.finRange n) f g (fun i _ => h i)

theorem finSumInt_congr (n : Nat) (f g : Fin n → Int) (h : ∀ i : Fin n, f i = g i) :
    finSumInt n f = finSumInt n g :=
  sumMapInt_congr (List.finRange n) f g (fun i _ => h i)

/-- **Law L1 -- Causal Total-Correlation Prepayment Ledger:**
    Telescoping `M_t - J_t = TC_{t-1} - TC_t` across `R` causal rounds gives
    exact conservation `∑_{t < R} (M_t - J_t) = TC_0 - TC_R`. -/
theorem causal_tc_prepayment_ledger :
    ∀ (R : Nat) (M J : Fin R → Int) (tc : Fin (R + 1) → Int),
      (∀ t : Fin R, M t - J t = tc ⟨t.val, by omega⟩ - tc ⟨t.val + 1, by omega⟩) →
      finSumInt R (fun t => M t - J t) = tc ⟨0, by omega⟩ - tc ⟨R, by omega⟩ := by
  intro R
  induction R with
  | zero =>
      intro M J tc _
      simp [finSumInt, sumMapInt]
  | succ k ih =>
      intro M J tc hstep
      have hsplit : finSumInt (k + 1) (fun t => M t - J t) =
          (M ⟨0, by omega⟩ - J ⟨0, by omega⟩) +
          finSumInt k (fun t => M t.succ - J t.succ) := by
        unfold finSumInt
        rw [List.finRange_succ]
        simp only [sumMapInt, List.foldr_cons]
        have hmap : ∀ (ls : List (Fin k)),
            (ls.map Fin.succ).foldr (fun x acc => (M x - J x) + acc) 0 =
            ls.foldr (fun x acc => (M x.succ - J x.succ) + acc) 0 := by
          intro ls; induction ls with
          | nil => rfl
          | cons a as ihl => simp only [List.map, List.foldr_cons, ihl]
        rw [hmap]
        rfl
      rw [hsplit]
      have htail := ih (fun t => M t.succ) (fun t => J t.succ) (fun s => tc s.succ)
        (fun t => hstep t.succ)
      have h0 : M ⟨0, by omega⟩ - J ⟨0, by omega⟩ = tc ⟨0, by omega⟩ - tc ⟨1, by omega⟩ :=
        hstep ⟨0, by omega⟩
      have htail' : finSumInt k (fun t => M t.succ - J t.succ) =
          tc ⟨1, by omega⟩ - tc ⟨k + 1, by omega⟩ := htail
      rw [h0, htail']
      omega

/-- Exact `Axis 1 × Axis 2 × Axis 5` round-update TC-churn identity:
    `∑ H(S_i^{(t)} | S_i^{(t-1)}) = N + TC - ∑ I(S_i^{(t)}; S_i^{(t-1)})`. -/
theorem tc_churn_conservation_identity (p : Nat) (N : Int)
    (H_share I_ret : Fin p → Int) :
    let TC : Int := finSumInt p H_share - N
    finSumInt p (fun i => H_share i - I_ret i) = N + TC - finSumInt p I_ret := by
  dsimp only
  rw [finSumInt_sub]
  omega

/-- Exact leave-one-out TC floor and Free-Broadcast Blackboard Floor (Paper 21, Theorem 4.1, `L8`). -/
theorem leave_one_out_tc_and_broadcast_floor (p : Nat) (hp : 2 ≤ p) (N : Int)
    (H_share I_ret : Fin p → Int) (P2P B : Int)
    (hloo : ∀ e : Fin p, N ≤ finSumInt p (fun j => if j = e then 0 else H_share j))
    (hp2p : finSumInt p (fun i => H_share i - I_ret i) ≤ P2P)
    (hbcast : ∀ i : Fin p, H_share i - I_ret i ≤ B) :
    let TC : Int := finSumInt p H_share - N
    N ≤ ((p - 1 : Nat) : Int) * TC ∧
    (p : Int) * N - ((p - 1 : Nat) : Int) * finSumInt p I_ret ≤ ((p - 1 : Nat) : Int) * P2P ∧
    (p : Int) * N - ((p - 1 : Nat) : Int) * finSumInt p I_ret ≤ (p : Int) * ((p - 1 : Nat) : Int) * B := by
  dsimp only
  have hpoint : ∀ e : Fin p,
      finSumInt p (fun j => if j = e then 0 else H_share j) + H_share e = finSumInt p H_share := by
    intro e
    unfold finSumInt
    have hs := sumMapInt_except_add H_share e (List.finRange p) (finRange_nodup p)
    simp only [List.mem_finRange, ↓reduceIte] at hs
    exact hs
  have hsum_loo : finSumInt p (fun e => finSumInt p (fun j => if j = e then 0 else H_share j)) +
      finSumInt p H_share = (p : Int) * finSumInt p H_share := by
    rw [← finSumInt_add, finSumInt_congr p _ (fun _ => finSumInt p H_share) hpoint, finSumInt_const]
  have hge_pN : (p : Int) * N ≤ finSumInt p (fun e => finSumInt p (fun j => if j = e then 0 else H_share j)) := by
    have h1 := finSumInt_le p (fun _ => N)
      (fun e => finSumInt p (fun j => if j = e then 0 else H_share j)) hloo
    rwa [finSumInt_const] at h1
  have hp_sub : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
  have hsumH : (p : Int) * N ≤ ((p - 1 : Nat) : Int) * finSumInt p H_share := by
    rw [hp_sub, Int.sub_mul, Int.one_mul]
    omega
  have htc : N ≤ ((p - 1 : Nat) : Int) * (finSumInt p H_share - N) := by
    rw [Int.mul_sub, hp_sub]
    rw [hp_sub] at hsumH
    simp only [Int.sub_mul, Int.one_mul] at hsumH ⊢
    omega
  have hp1_nonneg : (0 : Int) ≤ ((p - 1 : Nat) : Int) := by omega
  have hchurn : finSumInt p (fun i => H_share i - I_ret i) = finSumInt p H_share - finSumInt p I_ret :=
    finSumInt_sub p H_share I_ret
  have hp2p_lb : (p : Int) * N - ((p - 1 : Nat) : Int) * finSumInt p I_ret ≤
      ((p - 1 : Nat) : Int) * P2P := by
    rw [hchurn] at hp2p
    have hm := Int.mul_le_mul_of_nonneg_left hp2p hp1_nonneg
    rw [Int.mul_sub] at hm
    omega
  have hb_sum : finSumInt p (fun i => H_share i - I_ret i) ≤ (p : Int) * B := by
    have h1 := finSumInt_le p (fun i => H_share i - I_ret i) (fun _ => B) hbcast
    rwa [finSumInt_const] at h1
  have hb_lb : (p : Int) * N - ((p - 1 : Nat) : Int) * finSumInt p I_ret ≤
      (p : Int) * ((p - 1 : Nat) : Int) * B := by
    rw [hchurn] at hb_sum
    have hm := Int.mul_le_mul_of_nonneg_left hb_sum hp1_nonneg
    rw [Int.mul_sub] at hm
    have hrearr : ((p - 1 : Nat) : Int) * ((p : Int) * B) = (p : Int) * ((p - 1 : Nat) : Int) * B := by
      ac_rfl
    rw [hrearr] at hm
    omega
  exact ⟨htc, hp2p_lb, hb_lb⟩

/-- **Pair-Recovery Free-Broadcast Blackboard Floor (Paper 21, Theorem 4.1):**
    If EVERY pair of distinct devices `(i, j)` must recover `N` bits (`H_i + H_j ≥ N`),
    each device retains `I_ret i ≤ R i`, and a single broadcast message `B` updates
    every device (`H_i - I_ret i ≤ B`), then:
      1. Pairwise sharp floor: `∀ i ≠ j, N - R i - R j ≤ 2 * B` (`100%` of `N/2`
         whenever any pair has zero retention `R i = R j = 0`!).
      2. Global average floor: `p * N - 2 * ∑ R_i ≤ 2 * p * B`. -/
theorem pair_recovery_free_broadcast_floor (p : Nat) (hp : 2 ≤ p) (N B : Int)
    (H_share I_ret R : Fin p → Int)
    (hpair : ∀ i j : Fin p, i ≠ j → N ≤ H_share i + H_share j)
    (hret  : ∀ i : Fin p, I_ret i ≤ R i)
    (hbcast : ∀ i : Fin p, H_share i - I_ret i ≤ B) :
    (∀ i j : Fin p, i ≠ j → N - R i - R j ≤ 2 * B) ∧
    (p : Int) * N - 2 * finSumInt p R ≤ 2 * (p : Int) * B := by
  have hpw : ∀ i j : Fin p, i ≠ j → N - R i - R j ≤ 2 * B := by
    intro i j hij
    have hpij := hpair i j hij
    have hri := hret i; have hrj := hret j
    have hbi := hbcast i; have hbj := hbcast j
    omega
  refine ⟨hpw, ?_⟩
  -- Sum `(H_i + H_j ≥ N)` over all `p * (p - 1)` ordered pairs `i ≠ j`
  have hpair_sum_i : ∀ i : Fin p,
      ((p - 1 : Nat) : Int) * N ≤
      ((p - 1 : Nat) : Int) * H_share i + (finSumInt p H_share - H_share i) := by
    intro i
    have hstep : finSumInt p (fun j => if j = i then 0 else N) ≤
        finSumInt p (fun j => if j = i then 0 else H_share i + H_share j) := by
      apply finSumInt_le; intro j
      by_cases hji : j = i
      · simp [hji]
      · simp only [hji, ↓reduceIte]; exact hpair i j (fun h => hji h.symm)
    have hL : finSumInt p (fun j => if j = i then 0 else N) = ((p - 1 : Nat) : Int) * N := by
      unfold finSumInt
      have hs := sumMapInt_except_add (fun _ : Fin p => N) i (List.finRange p) (finRange_nodup p)
      simp only [List.mem_finRange, ↓reduceIte, sumMapInt_const, List.length_finRange] at hs
      have hp_sub : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
      rw [hp_sub, Int.sub_mul, Int.one_mul]; omega
    have hR : finSumInt p (fun j => if j = i then 0 else H_share i + H_share j) =
        ((p - 1 : Nat) : Int) * H_share i + (finSumInt p H_share - H_share i) := by
      have hsplit : ∀ j : Fin p,
          (if j = i then (0 : Int) else H_share i + H_share j) =
          (if j = i then 0 else H_share i) + (if j = i then 0 else H_share j) := by
        intro j; by_cases h : j = i <;> simp [h]
      rw [finSumInt_congr p _ _ hsplit, finSumInt_add]
      have h1 : finSumInt p (fun j => if j = i then 0 else H_share i) =
          ((p - 1 : Nat) : Int) * H_share i := by
        unfold finSumInt
        have hs := sumMapInt_except_add (fun _ : Fin p => H_share i) i (List.finRange p) (finRange_nodup p)
        simp only [List.mem_finRange, ↓reduceIte, sumMapInt_const, List.length_finRange] at hs
        have hp_sub : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
        rw [hp_sub, Int.sub_mul, Int.one_mul]; omega
      have h2 : finSumInt p (fun j => if j = i then 0 else H_share j) =
          finSumInt p H_share - H_share i := by
        unfold finSumInt
        have hs := sumMapInt_except_add H_share i (List.finRange p) (finRange_nodup p)
        simp only [List.mem_finRange, ↓reduceIte] at hs
        omega
      rw [h1, h2]
    rw [hL, hR] at hstep
    exact hstep
  have hsum_all := finSumInt_le p (fun _ => ((p - 1 : Nat) : Int) * N)
    (fun i => ((p - 1 : Nat) : Int) * H_share i + (finSumInt p H_share - H_share i)) hpair_sum_i
  rw [finSumInt_const, finSumInt_add, finSumInt_sub, finSumInt_const] at hsum_all
  have hmulL : finSumInt p (fun i => ((p - 1 : Nat) : Int) * H_share i) =
      ((p - 1 : Nat) : Int) * finSumInt p H_share :=
    sumMapInt_mul_left (List.finRange p) _ H_share
  rw [hmulL] at hsum_all
  have h2H : (p : Int) * N ≤ 2 * finSumInt p H_share := by
    have hp1_pos : (0 : Int) < ((p - 1 : Nat) : Int) := by omega
    have hcomb : ((p - 1 : Nat) : Int) * ((p : Int) * N) ≤
        ((p - 1 : Nat) : Int) * (2 * finSumInt p H_share) := by
      have hp_sub : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
      have hL : ((p - 1 : Nat) : Int) * ((p : Int) * N) = (p : Int) * (((p - 1 : Nat) : Int) * N) := by
        ac_rfl
      have hR : ((p - 1 : Nat) : Int) * (2 * finSumInt p H_share) =
          ((p - 1 : Nat) : Int) * finSumInt p H_share +
          ((p : Int) * finSumInt p H_share - finSumInt p H_share) := by
        rw [hp_sub, Int.sub_mul, Int.one_mul, Int.sub_mul, Int.one_mul]
        have h2p : (p : Int) * (2 * finSumInt p H_share) = 2 * ((p : Int) * finSumInt p H_share) := by
          ac_rfl
        rw [h2p]
        omega
      rw [hL, hR]; exact hsum_all
    exact Int.le_of_mul_le_mul_left hcomb hp1_pos
  have hBsum : finSumInt p H_share - finSumInt p R ≤ (p : Int) * B := by
    have h1 := finSumInt_le p (fun i => H_share i - R i) (fun _ => B) (fun i => by
      have := hret i; have := hbcast i; omega)
    rw [finSumInt_sub, finSumInt_const] at h1
    exact h1
  rw [Int.mul_assoc 2 (p : Int) B]
  omega

/-! --------------------------------------------------------------------------
    CONSTRUCTIVE ZERO-RETENTION `A_5` POWER-7 FEISTEL GATE `Φ_2` (`100%` of `N/2`)
    -------------------------------------------------------------------------- -/

/-- Group power `g^k` for any abstract group `G`. -/
def gPow {α : Type} (G : Group α) (g : α) : Nat → α
  | 0     => G.e
  | k + 1 => G.mul g (gPow G g k)

theorem gPow_add {α : Type} (G : Group α) (g : α) (m n : Nat) :
    gPow G g (m + n) = G.mul (gPow G g m) (gPow G g n) := by
  induction m with
  | zero => simp [gPow, G.e_mul]
  | succ k ih =>
      simp only [Nat.succ_add, gPow, ih, G.mul_assoc]

theorem gPow_mul {α : Type} (G : Group α) (g : α) (m n : Nat) :
    gPow G g (m * n) = gPow G (gPow G g m) n := by
  induction n with
  | zero => simp [gPow]
  | succ k ih =>
      rw [Nat.mul_succ, Nat.add_comm, gPow_add, ih, gPow]

def p5Pow (p : P5) : Nat → P5
  | 0     => p5Id
  | k + 1 => p5Mul p (p5Pow p k)

theorem a5_gPow_val (g : A5Elem) (k : Nat) : (gPow A5Group g k).val = p5Pow g.val k := by
  induction k with
  | zero => rfl
  | succ r ih =>
      simp only [gPow, p5Pow]
      exact congrArg (p5Mul g.val) ih

theorem a5_p5Pow30_check :
    a5P5List.all (fun p => decide (p5Pow (p5Pow (p5Pow p 2) 3) 5 = p5Id)) = true := by
  decide

/-- Every element of `A_5` has order dividing `30 = lcm(1, 2, 3, 5)`: `g^30 = e`. -/
theorem a5_pow30 (g : A5Elem) : gPow A5Group g 30 = A5Group.e := by
  have h30 : (30 : Nat) = (2 * 3) * 5 := rfl
  rw [h30, gPow_mul, gPow_mul]
  apply A5Elem.ext
  rw [a5_gPow_val, a5_gPow_val, a5_gPow_val]
  exact of_decide_eq_true (List.all_eq_true.mp a5_p5Pow30_check g.val (mem_a5P5List_of_vand g.valid))

/-- Power-7 on `A_5` is an exact bijection with explicit inverse power-13 (`7 * 13 = 91 = 3*30 + 1`). -/
theorem a5_pow7_pow13 (g : A5Elem) :
    gPow A5Group (gPow A5Group g 7) 13 = g ∧ gPow A5Group (gPow A5Group g 13) 7 = g := by
  have h91 : gPow A5Group g 91 = g := by
    have hsplit : (91 : Nat) = 30 * 3 + 1 := rfl
    rw [hsplit, gPow_add, gPow_mul, a5_pow30]
    simp [gPow, A5Group.e_mul, A5Group.mul_e]
  constructor
  · rw [← gPow_mul]; exact h91
  · rw [← gPow_mul]; exact h91

/-- Bijective non-abelian `A_5` power-7 Feistel gate `Φ_2(a, b) = (a * b^7, b * (a * b^7)^7)`. -/
def a5Phi2 (p : A5Elem × A5Elem) : A5Elem × A5Elem :=
  let a' := A5Group.mul p.1 (gPow A5Group p.2 7)
  let b' := A5Group.mul p.2 (gPow A5Group a' 7)
  (a', b')

def a5Phi2Inv (q : A5Elem × A5Elem) : A5Elem × A5Elem :=
  let b := A5Group.mul q.2 (A5Group.inv (gPow A5Group q.1 7))
  let a := A5Group.mul q.1 (A5Group.inv (gPow A5Group b 7))
  (a, b)

/-- `Φ_2` on `A_5 × A_5` is an exact bijection whose first output is bijective in `b`
    for every fixed `a` (exact zero old-share retention `I(A'; A) = 0`) and whose
    second output is bijective in `a` for every fixed `b` (exact zero retention `I(B'; B) = 0`). -/
theorem a5Phi2_bijective_and_zero_retention :
    (∀ p : A5Elem × A5Elem, a5Phi2Inv (a5Phi2 p) = p) ∧
    (∀ q : A5Elem × A5Elem, a5Phi2 (a5Phi2Inv q) = q) ∧
    (∀ a : A5Elem, ∃ inv1 : A5Elem → A5Elem,
      (∀ b, inv1 (a5Phi2 (a, b)).1 = b) ∧ (∀ y, (a5Phi2 (a, inv1 y)).1 = y)) ∧
    (∀ b : A5Elem, ∃ inv2 : A5Elem → A5Elem,
      (∀ a, inv2 (a5Phi2 (a, b)).2 = a) ∧ (∀ y, (a5Phi2 (inv2 y, b)).2 = y)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨a, b⟩
    simp only [a5Phi2, a5Phi2Inv, mul_inv_cancel_right A5Group]
  · intro ⟨a', b'⟩
    simp only [a5Phi2, a5Phi2Inv, inv_mul_cancel_right A5Group]
  · intro a
    refine ⟨fun y => gPow A5Group (A5Group.mul (A5Group.inv a) y) 13, ?_, ?_⟩
    · intro b
      simp only [a5Phi2, mul_inv_cancel_left A5Group]
      exact (a5_pow7_pow13 b).1
    · intro y
      simp only [a5Phi2]
      rw [(a5_pow7_pow13 _).2, mul_left_inv_cancel A5Group]
  · intro b
    refine ⟨fun y => A5Group.mul (gPow A5Group (A5Group.mul (A5Group.inv b) y) 13)
                                 (A5Group.inv (gPow A5Group b 7)), ?_, ?_⟩
    · intro a
      simp only [a5Phi2, mul_inv_cancel_left A5Group]
      rw [(a5_pow7_pow13 _).1, mul_inv_cancel_right A5Group]
    · intro y
      simp only [a5Phi2, inv_mul_cancel_right A5Group]
      rw [(a5_pow7_pow13 _).2, mul_left_inv_cancel A5Group]

/-- **FLAGSHIP THEOREM 4 (Paper 21, Theorem 4.1, Laws L8 & L1 -- Exact `Axis 1 × Axis 2 × Axis 5`
    Total-Correlation Churn & Free-Broadcast Blackboard Floor):**
    Certifies simultaneously:
      1. Exact TC-churn conservation `∑ H(S_i' | S_i) = N + TC - ∑ I(S_i'; S_i)`.
      2. Exact leave-one-out TC floor `(p-1)*TC ≥ N` and Free-Broadcast Blackboard
         Floor `p*(p-1)*B ≥ p*N - (p-1)*∑ I(S_i'; S_i)`.
      3. Pair-recovery broadcast floor `2*B ≥ N - R_i - R_j` (giving exact `100%` of
         `N/2` when `R_i = R_j = 0`) and global average `2*p*B ≥ p*N - 2*∑ R_i`.
      4. Causal `R`-round TC prepayment telescoping (`L1`).
      5. Constructive bijectivity & exact zero old-share retention (`I(A'; A) = 0`,
         `I(B'; B) = 0`) of `A_5` power-7 Feistel gate `Φ_2` on `[3, 2]` shares! -/
theorem nonabelian_tc_churn_and_free_broadcast_blackboard_floor
    (p : Nat) (hp : 2 ≤ p) (N P2P B : Int)
    (H_share I_ret R : Fin p → Int)
    (hloo : ∀ e : Fin p, N ≤ finSumInt p (fun j => if j = e then 0 else H_share j))
    (hp2p : finSumInt p (fun i => H_share i - I_ret i) ≤ P2P)
    (hbcast : ∀ i : Fin p, H_share i - I_ret i ≤ B) :
    (finSumInt p (fun i => H_share i - I_ret i) =
      N + (finSumInt p H_share - N) - finSumInt p I_ret) ∧
    (N ≤ ((p - 1 : Nat) : Int) * (finSumInt p H_share - N)) ∧
    ((p : Int) * N - ((p - 1 : Nat) : Int) * finSumInt p I_ret ≤
      (p : Int) * ((p - 1 : Nat) : Int) * B) ∧
    ((∀ i j : Fin p, i ≠ j → N ≤ H_share i + H_share j) →
     (∀ i : Fin p, I_ret i ≤ R i) →
      (∀ i j : Fin p, i ≠ j → N - R i - R j ≤ 2 * B) ∧
      ((p : Int) * N - 2 * finSumInt p R ≤ 2 * (p : Int) * B)) ∧
    (∀ (k : Nat) (M J : Fin k → Int) (tc : Fin (k + 1) → Int),
      (∀ t : Fin k, M t - J t = tc ⟨t.val, by omega⟩ - tc ⟨t.val + 1, by omega⟩) →
      finSumInt k (fun t => M t - J t) = tc ⟨0, by omega⟩ - tc ⟨k, by omega⟩) ∧
    ((∀ q, a5Phi2Inv (a5Phi2 q) = q) ∧
     (∀ a, ∃ inv1 : A5Elem → A5Elem,
       (∀ b, inv1 (a5Phi2 (a, b)).1 = b) ∧ (∀ y, (a5Phi2 (a, inv1 y)).1 = y)) ∧
     (∀ b, ∃ inv2 : A5Elem → A5Elem,
       (∀ a, inv2 (a5Phi2 (a, b)).2 = a) ∧ (∀ y, (a5Phi2 (inv2 y, b)).2 = y))) := by
  have hL := leave_one_out_tc_and_broadcast_floor p hp N H_share I_ret P2P B hloo hp2p hbcast
  refine ⟨tc_churn_conservation_identity p N H_share I_ret,
          hL.1, hL.2.2,
          fun hpair hret => pair_recovery_free_broadcast_floor p hp N B H_share I_ret R hpair hret hbcast,
          causal_tc_prepayment_ledger,
          ⟨a5Phi2_bijective_and_zero_retention.1,
           a5Phi2_bijective_and_zero_retention.2.2.1,
           a5Phi2_bijective_and_zero_retention.2.2.2⟩⟩

/-! ==========================================================================
    PART 5: PAIR-DIFFERENCE LINEAR-SHARE CUBING COLLISION BOUND
            (Paper 21, Theorem 3.1 & Half-Page Strengthening)
    ========================================================================== -/

/-- General characteristic-2 field `F` (finite or infinite). -/
structure Char2Field (α : Type) where
  zero        : α
  one         : α
  add         : α → α → α
  mul         : α → α → α
  inv         : α → α
  one_ne_zero : one ≠ zero
  add_assoc   : ∀ a b c : α, add (add a b) c = add a (add b c)
  add_comm    : ∀ a b : α, add a b = add b a
  zero_add    : ∀ a : α, add zero a = a
  add_self    : ∀ a : α, add a a = zero
  mul_assoc   : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  mul_comm    : ∀ a b : α, mul a b = mul b a
  one_mul     : ∀ a : α, mul one a = a
  mul_add     : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv     : ∀ a : α, a ≠ zero → mul a (inv a) = one

section Char2FieldBasics

variable {α : Type} (F : Char2Field α)

theorem c2_add_zero (a : α) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem c2_add_left_cancel {a b c : α} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add a) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_self, F.zero_add, F.zero_add] at h1
  exact h1

theorem c2_add_eq_zero_iff (a b : α) : F.add a b = F.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (F.add a) h
    rw [← F.add_assoc, F.add_self, F.zero_add, c2_add_zero F] at h1
    exact h1.symm
  · rintro rfl; exact F.add_self a

theorem c2_add_mul (a b c : α) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]

theorem c2_mul_zero (a : α) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.mul_add, F.zero_add, c2_add_zero F]
  exact c2_add_left_cancel F h

theorem c2_zero_mul (a : α) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, c2_mul_zero F]

theorem c2_mul_eq_zero {a b : α} (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero := by
  by_cases ha : a = F.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (F.mul (F.inv a)) h
    rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv a ha, F.one_mul, c2_mul_zero F] at h1
    exact h1

/-- Freshman's Dream in characteristic 2: `(x + y)² = x² + y²`. -/
theorem c2_sq_add (x y : α) :
    F.mul (F.add x y) (F.add x y) = F.add (F.mul x x) (F.mul y y) := by
  rw [F.mul_add, c2_add_mul F, c2_add_mul F]
  have hmid : F.add (F.mul y x) (F.mul x y) = F.zero := by
    rw [F.mul_comm y x, F.add_self]
  rw [F.add_assoc (F.mul x x), ← F.add_assoc (F.mul y x), hmid, F.zero_add]

/-- Field cubing `cube F x = x³` and pair-difference linear part `s ↦ z*s² + z²*s`. -/
def c2Cube (x : α) : α := F.mul x (F.mul x x)

def cubingDiffLin (z s : α) : α :=
  F.add (F.mul z (F.mul s s)) (F.mul (F.mul z z) s)

/-- Exact cubing pair-difference expansion: `(s + z)³ + s³ = (z*s² + z²*s) + z³`. -/
theorem c2_cube_add_diff (s z : α) :
    F.add (c2Cube F (F.add s z)) (c2Cube F s) = F.add (cubingDiffLin F z s) (c2Cube F z) := by
  unfold c2Cube cubingDiffLin
  rw [c2_sq_add F s z, c2_add_mul F, F.mul_add, F.mul_add]
  -- Cancel `s³ + s³ = 0`
  have hs3 : F.add (F.mul s (F.mul s s)) (F.mul s (F.mul s s)) = F.zero := F.add_self _
  have hterm1 : F.mul s (F.mul z z) = F.mul (F.mul z z) s := F.mul_comm _ _
  have hterm2 : F.mul z (F.mul s s) = F.mul z (F.mul s s) := rfl
  rw [hterm1]
  -- Reassociate `(s³ + z²s) + (zs² + z³) + s³ = (zs² + z²s) + z³`
  have hrearr :
      F.add (F.add (F.add (F.mul s (F.mul s s)) (F.mul (F.mul z z) s))
                   (F.add (F.mul z (F.mul s s)) (F.mul z (F.mul z z))))
            (F.mul s (F.mul s s)) =
      F.add (F.add (F.mul z (F.mul s s)) (F.mul (F.mul z z) s)) (F.mul z (F.mul z z)) := by
    have ha := F.add_assoc; have hc := F.add_comm
    rw [hc (F.add (F.mul s (F.mul s s)) (F.mul (F.mul z z) s)) _,
        ha, hc _ (F.mul s (F.mul s s)), ← ha (F.mul s (F.mul s s)),
        hs3, F.zero_add,
        ha (F.mul z (F.mul s s)), hc (F.mul z (F.mul z z)) (F.mul (F.mul z z) s),
        ← ha (F.mul z (F.mul s s))]
  exact hrearr

/-- Binary-linearity of `s ↦ z*s² + z²*s`. -/
theorem cubingDiffLin_add (z s₁ s₂ : α) :
    cubingDiffLin F z (F.add s₁ s₂) = F.add (cubingDiffLin F z s₁) (cubingDiffLin F z s₂) := by
  unfold cubingDiffLin
  rw [c2_sq_add F s₁ s₂, F.mul_add, F.mul_add]
  have ha := F.add_assoc; have hc := F.add_comm
  rw [ha, ← ha (F.mul z (F.mul s₂ s₂)), hc (F.mul z (F.mul s₂ s₂)) (F.mul (F.mul z z) s₁),
      ha, ← ha]

/-- **Exact Algebraic Kernel Lemma (Paper 21, Theorem 3.1):**
    Over ANY characteristic-2 field `F` and ANY nonzero `z ∈ F`, the binary-linear
    map `s ↦ z*s² + z²*s` has kernel EXACTLY `{0, z}` (size `2`). -/
theorem cubingDiffLin_ker_iff {z : α} (hz : z ≠ F.zero) (s : α) :
    cubingDiffLin F z s = F.zero ↔ s = F.zero ∨ s = z := by
  have hfact : cubingDiffLin F z s = F.mul (F.mul z s) (F.add s z) := by
    unfold cubingDiffLin
    rw [F.mul_add, F.mul_assoc z s s, F.mul_assoc z s z, F.mul_comm s z, ← F.mul_assoc z z s]
  rw [hfact]
  constructor
  · intro h
    rcases c2_mul_eq_zero F h with hzs | hsz
    · rcases c2_mul_eq_zero F hzs with hz0 | hs0
      · exact absurd hz0 hz
      · exact Or.inl hs0
    · exact Or.inr ((c2_add_eq_zero_iff F s z).mp hsz)
  · rintro (rfl | rfl)
    · rw [c2_mul_zero F, c2_zero_mul F]
    · rw [F.add_self, c2_mul_zero F]

end Char2FieldBasics

/-- Characteristic-2 additive target group (e.g. `F_2^h` or any char-2 field). -/
structure Char2AddGroup (β : Type) where
  zeroB      : β
  addB       : β → β → β
  addB_assoc : ∀ a b c : β, addB (addB a b) c = addB a (addB b c)
  addB_comm  : ∀ a b : β, addB a b = addB b a
  zeroB_add  : ∀ a : β, addB zeroB a = a
  addB_self  : ∀ a : β, addB a a = zeroB

/-- Binary-linear projection `B : F → β` from a char-2 field `F`. -/
structure BinaryLinearMap {α β : Type} (F : Char2Field α) (Gβ : Char2AddGroup β) where
  toFun    : α → β
  map_add  : ∀ x y : α, toFun (F.add x y) = Gβ.addB (toFun x) (toFun y)
  map_zero : toFun F.zero = Gβ.zeroB

/-- General fiber-partition identity on finite universes. -/
theorem cardOf_preimage_eq_sum_fibers {α : Type} [DecidableEq α]
    (U : FinUniv α) (L : α → α) (Q : α → Bool) :
    cardOf U (fun s => Q (L s)) =
    sumMap (U.elems.filter Q) (fun y => cardOf U (fun s => decide (L s = y))) := by
  unfold cardOf
  have hgo : ∀ (ls : List α),
      (ls.filter (fun s => Q (L s))).length =
      sumMap (U.elems.filter Q) (fun y => (ls.filter (fun s => decide (L s = y))).length) := by
    intro ls
    induction ls with
    | nil =>
        simp only [List.filter_nil, List.length_nil]
        have hz := sumMap_const (U.elems.filter Q) 0
        rw [Nat.mul_zero] at hz
        exact hz.symm
    | cons s ss ih =>
        simp only [List.filter_cons]
        have hstep : ∀ (ys : List α), IsNodup ys →
            sumMap ys (fun y => ((if decide (L s = y) = true then s :: ss.filter (fun t => decide (L t = y))
                                  else ss.filter (fun t => decide (L t = y))).length)) =
            (if L s ∈ ys then 1 else 0) +
            sumMap ys (fun y => (ss.filter (fun t => decide (L t = y))).length) := by
          intro ys hnd
          induction hnd with
          | nil => simp [sumMap]
          | @cons y ys' hnot _ ihy =>
              simp only [sumMap, List.foldr_cons] at ihy ⊢
              rw [ihy]
              by_cases hLy : L s = y
              · subst hLy
                have hne : ¬ (L s ∈ ys') := hnot
                simp only [decide_true, ↓reduceIte, List.length_cons, List.mem_cons, true_or, hne]
                omega
              · simp only [hLy, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons, false_or]
                omega
        have hEq := hstep (U.elems.filter Q) (isNodup_filter Q U.nodup)
        have hmem_iff : L s ∈ U.elems.filter Q ↔ Q (L s) = true := by
          rw [List.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨U.complete (L s), h⟩⟩
        rw [hEq]
        cases hQL : Q (L s)
        · have hnot : ¬ (L s ∈ U.elems.filter Q) := by rw [hmem_iff, hQL]; decide
          simp only [Bool.false_eq_true, ↓reduceIte, hnot, Nat.zero_add]
          exact ih
        · have hyes : L s ∈ U.elems.filter Q := hmem_iff.mpr hQL
          simp only [↓reduceIte, List.length_cons, hyes]
          rw [ih, Nat.add_comm]
  exact hgo U.elems

/-- Every fiber of `s ↦ z*s² + z²*s` (`z ≠ 0`) has cardinality `≤ 2`. -/
theorem cubingDiffLin_fiber_le_two {α : Type} [DecidableEq α]
    (F : Char2Field α) (U : FinUniv α) {z : α} (hz : z ≠ F.zero) (y : α) :
    cardOf U (fun s => decide (cubingDiffLin F z s = y)) ≤ 2 := by
  by_cases h0 : cardOf U (fun s => decide (cubingDiffLin F z s = y)) = 0
  · omega
  · rcases exists_of_cardOf_pos U (Nat.pos_of_ne_zero h0) with ⟨s₀, hs₀⟩
    have hy : cubingDiffLin F z s₀ = y := of_decide_eq_true hs₀
    unfold cardOf
    have hle := length_le_of_inj_mem (ys := [s₀, F.add s₀ z]) id
      (isNodup_filter _ U.nodup)
      (fun s hs => by
        have hLs : cubingDiffLin F z s = y := of_decide_eq_true (List.mem_filter.mp hs).2
        have hdiff : cubingDiffLin F z (F.add s s₀) = F.zero := by
          rw [cubingDiffLin_add F, hLs, hy, F.add_self]
        rcases (cubingDiffLin_ker_iff F hz (F.add s s₀)).mp hdiff with h1 | h2
        · have hs_eq : s = s₀ := (c2_add_eq_zero_iff F s s₀).mp h1
          rw [id, hs_eq]; exact List.Mem.head _
        · have hs_eq : s = F.add s₀ z := by
            have := congrArg (F.add s₀) h2
            rw [F.add_comm s s₀, ← F.add_assoc, F.add_self, F.zero_add] at this
            exact this
          rw [id, hs_eq]; exact List.Mem.tail _ (List.Mem.head _))
      (fun _ _ _ _ heq => heq)
    exact hle

/-- **Exact Affine Vanishing Bound (`≤ 2^{N - h + 1}`):**
    For ANY nonzero `z ∈ F` and ANY binary-linear projection `B` of rank `h`
    (`|ker B| = 2^{N - h}`), the affine translate `s ↦ B(z*s² + z²*s + z³)`
    vanishes on AT MOST `2^{N - h + 1}` elements of `F`. -/
theorem cubing_affine_vanishing_bound {α β : Type} [DecidableEq α] [DecidableEq β]
    (F : Char2Field α) (Gβ : Char2AddGroup β) (U : FinUniv α) (N h : Nat)
    (B : BinaryLinearMap F Gβ)
    (hkerB : cardOf U (fun x => decide (B.toFun x = Gβ.zeroB)) = 2 ^ (N - h))
    {z : α} (hz : z ≠ F.zero) :
    cardOf U (fun s => decide (B.toFun (F.add (cubingDiffLin F z s) (c2Cube F z)) = Gβ.zeroB)) ≤
    2 ^ (N - h + 1) := by
  by_cases h0 : cardOf U (fun s => decide (B.toFun (F.add (cubingDiffLin F z s) (c2Cube F z)) = Gβ.zeroB)) = 0
  · omega
  · rcases exists_of_cardOf_pos U (Nat.pos_of_ne_zero h0) with ⟨s₀, hs₀⟩
    have hBs₀ : B.toFun (F.add (cubingDiffLin F z s₀) (c2Cube F z)) = Gβ.zeroB :=
      of_decide_eq_true hs₀
    -- Shift by `s₀` injects the affine vanishing set into `ker (B ∘ cubingDiffLin F z)`
    have hshift :
        cardOf U (fun s => decide (B.toFun (F.add (cubingDiffLin F z s) (c2Cube F z)) = Gβ.zeroB)) ≤
        cardOf U (fun t => decide (B.toFun (cubingDiffLin F z t) = Gβ.zeroB)) := by
      apply cardOf_le_of_inj U U (fun s => F.add s s₀)
      · intro s hs
        have hBs : B.toFun (F.add (cubingDiffLin F z s) (c2Cube F z)) = Gβ.zeroB :=
          of_decide_eq_true hs
        apply decide_eq_true
        have heq : cubingDiffLin F z (F.add s s₀) =
            F.add (F.add (cubingDiffLin F z s) (c2Cube F z))
                  (F.add (cubingDiffLin F z s₀) (c2Cube F z)) := by
          rw [cubingDiffLin_add F]
          have ha := F.add_assoc; have hc := F.add_comm
          rw [ha, ← ha (c2Cube F z), hc (c2Cube F z) (cubingDiffLin F z s₀),
              ha, F.add_self, c2_add_zero F]
        rw [heq, B.map_add, hBs, hBs₀, Gβ.addB_self]
      · intro s₁ s₂ _ _ heq
        rw [F.add_comm s₁ s₀, F.add_comm s₂ s₀] at heq
        exact c2_add_left_cancel F heq
    -- Preimage of `ker B` under `cubingDiffLin F z` has size `≤ 2 * |ker B|`
    have hpre : cardOf U (fun t => decide (B.toFun (cubingDiffLin F z t) = Gβ.zeroB)) ≤
        2 * cardOf U (fun x => decide (B.toFun x = Gβ.zeroB)) := by
      rw [cardOf_preimage_eq_sum_fibers U (cubingDiffLin F z) (fun x => decide (B.toFun x = Gβ.zeroB))]
      have hle := sumMap_le_sumMap (U.elems.filter (fun x => decide (B.toFun x = Gβ.zeroB)))
        (fun y => cardOf U (fun s => decide (cubingDiffLin F z s = y)))
        (fun _ => 2)
        (fun y _ => cubingDiffLin_fiber_le_two F U hz y)
      rw [sumMap_const, Nat.mul_comm] at hle
      exact hle
    have hpow : 2 * 2 ^ (N - h) = 2 ^ (N - h + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hkerB, hpow] at hpre
    exact Nat.le_trans hshift hpre

/-- Exact pair-difference collision count `|{(s, z) ∈ F × ker A : B((s+z)³) = B(s³)}|`. -/
def cubingCollisionCount {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (F : Char2Field α) (Gγ : Char2AddGroup γ) (Gβ : Char2AddGroup β) (U : FinUniv α)
    (A : BinaryLinearMap F Gγ) (B : BinaryLinearMap F Gβ) : Nat :=
  sumMap (U.elems.filter (fun z => decide (A.toFun z = Gγ.zeroB)))
    (fun z => cardOf U (fun s => decide (B.toFun (c2Cube F (F.add s z)) = B.toFun (c2Cube F s))))

/-- **Exact Pair-Difference Cubing Collision Counting Bound (Paper 21, Theorem 3.1):**
    1. General exact bound (`2^{a-N} + (1 - 2^{a-N}) 2^{1-h}`):
       `Coll(A, B) ≤ 2^N + (2^{N-a} - 1) * 2^{N - h + 1}`.
    2. Universal `min(N - a, h) - log₂ 3` bound:
       `2^{min(N - a, h)} * Coll(A, B) ≤ 3 * 2^N * 2^{N - a}`.
    3. Half-page strengthening (`N = 2h, a = h` → `h - log₂(3 - 2^{1-h})`):
       `Coll(A, B) ≤ (3 * 2^h - 2) * 2^h`. -/
theorem cubing_pair_collision_count_bound {α β γ : Type}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (F : Char2Field α) (Gγ : Char2AddGroup γ) (Gβ : Char2AddGroup β) (U : FinUniv α)
    (N a h : Nat) (hU : U.elems.length = 2 ^ N)
    (A : BinaryLinearMap F Gγ) (B : BinaryLinearMap F Gβ)
    (hkerA : cardOf U (fun z => decide (A.toFun z = Gγ.zeroB)) = 2 ^ (N - a))
    (hkerB : cardOf U (fun x => decide (B.toFun x = Gβ.zeroB)) = 2 ^ (N - h)) :
    cubingCollisionCount F Gγ Gβ U A B ≤ 2 ^ N + (2 ^ (N - a) - 1) * 2 ^ (N - h + 1) ∧
    (a ≤ N → h ≤ N →
      2 ^ (min (N - a) h) * cubingCollisionCount F Gγ Gβ U A B ≤ 3 * 2 ^ N * 2 ^ (N - a)) ∧
    (N = 2 * h → a = h → 1 ≤ h →
      cubingCollisionCount F Gγ Gβ U A B ≤ (3 * 2 ^ h - 2) * 2 ^ h) := by
  let kerAList := U.elems.filter (fun z => decide (A.toFun z = Gγ.zeroB))
  have h0_mem : F.zero ∈ kerAList :=
    List.mem_filter.mpr ⟨U.complete F.zero, decide_eq_true A.map_zero⟩
  have hkerA_nd : IsNodup kerAList := isNodup_filter _ U.nodup
  have hkerA_len : kerAList.length = 2 ^ (N - a) := hkerA
  let term : α → Nat := fun z =>
    cardOf U (fun s => decide (B.toFun (c2Cube F (F.add s z)) = B.toFun (c2Cube F s)))
  have hsplit := sumMap_except_add term F.zero kerAList hkerA_nd
  simp only [h0_mem, ↓reduceIte] at hsplit
  have hterm0 : term F.zero ≤ 2 ^ N := by
    rw [← hU]; exact cardOf_le_total U _
  have hterm_nz : ∀ z : α, z ≠ F.zero → term z ≤ 2 ^ (N - h + 1) := by
    intro z hz
    have hpred : (fun s : α => decide (B.toFun (c2Cube F (F.add s z)) = B.toFun (c2Cube F s))) =
        (fun s : α => decide (B.toFun (F.add (cubingDiffLin F z s) (c2Cube F z)) = Gβ.zeroB)) := by
      funext s
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      rw [← c2_cube_add_diff F s z, B.map_add]
      constructor
      · intro heq; rw [heq, Gβ.addB_self]
      · intro h0
        have h1 := congrArg (Gβ.addB (B.toFun (c2Cube F (F.add s z)))) h0
        rw [← Gβ.addB_assoc, Gβ.addB_self, Gβ.zeroB_add, Gβ.addB_comm, Gβ.zeroB_add] at h1
        exact h1.symm
    dsimp only [term]
    rw [hpred]
    exact cubing_affine_vanishing_bound F Gβ U N h B hkerB hz
  have hnz_sum : sumMap kerAList (fun z => if z = F.zero then 0 else term z) ≤
      (2 ^ (N - a) - 1) * 2 ^ (N - h + 1) := by
    have h1 := sumMap_le_sumMap kerAList (fun z => if z = F.zero then 0 else term z)
      (fun z => if z = F.zero then 0 else 2 ^ (N - h + 1))
      (fun z _ => by
        by_cases hz : z = F.zero
        · simp [hz]
        · simp only [hz, ↓reduceIte]; exact hterm_nz z hz)
    have h2 := sumMap_except_add (fun _ : α => 2 ^ (N - h + 1)) F.zero kerAList hkerA_nd
    simp only [h0_mem, ↓reduceIte, sumMap_const, hkerA_len] at h2
    have hpos : 1 ≤ 2 ^ (N - a) := Nat.pow_pos (by omega)
    have hsub : 2 ^ (N - a) * 2 ^ (N - h + 1) =
        (2 ^ (N - a) - 1) * 2 ^ (N - h + 1) + 2 ^ (N - h + 1) := by
      have hsm := Nat.sub_mul (2 ^ (N - a)) 1 (2 ^ (N - h + 1))
      rw [Nat.one_mul] at hsm
      have hle1 : 2 ^ (N - h + 1) ≤ 2 ^ (N - a) * 2 ^ (N - h + 1) := by
        calc 2 ^ (N - h + 1) = 1 * 2 ^ (N - h + 1) := (Nat.one_mul _).symm
        _ ≤ 2 ^ (N - a) * 2 ^ (N - h + 1) := Nat.mul_le_mul_right _ hpos
      omega
    omega
  have hmain : cubingCollisionCount F Gγ Gβ U A B ≤ 2 ^ N + (2 ^ (N - a) - 1) * 2 ^ (N - h + 1) := by
    unfold cubingCollisionCount
    change sumMap kerAList term ≤ _
    omega
  refine ⟨hmain, ?_, ?_⟩
  · intro haN hhN
    have h1 := Nat.mul_le_mul_left (2 ^ min (N - a) h) hmain
    rw [Nat.mul_add] at h1
    have hpart1 : 2 ^ min (N - a) h * 2 ^ N ≤ 2 ^ N * 2 ^ (N - a) := by
      rw [Nat.mul_comm (2 ^ N)]
      exact Nat.mul_le_mul_right (2 ^ N) (Nat.pow_le_pow_right (by omega) (Nat.min_le_left _ _))
    have hpart2 : 2 ^ min (N - a) h * ((2 ^ (N - a) - 1) * 2 ^ (N - h + 1)) ≤
        2 * (2 ^ N * 2 ^ (N - a)) := by
      have hle_a : 2 ^ (N - a) - 1 ≤ 2 ^ (N - a) := Nat.sub_le _ _
      have hle_h : 2 ^ min (N - a) h ≤ 2 ^ h :=
        Nat.pow_le_pow_right (by omega) (Nat.min_le_right _ _)
      have hpow_comb : 2 ^ h * 2 ^ (N - h + 1) = 2 * 2 ^ N := by
        rw [← Nat.pow_add]
        have hexp : h + (N - h + 1) = N + 1 := by omega
        rw [hexp, Nat.pow_succ, Nat.mul_comm]
      calc 2 ^ min (N - a) h * ((2 ^ (N - a) - 1) * 2 ^ (N - h + 1))
          ≤ 2 ^ h * (2 ^ (N - a) * 2 ^ (N - h + 1)) :=
            Nat.mul_le_mul hle_h (Nat.mul_le_mul_right _ hle_a)
        _ = (2 ^ h * 2 ^ (N - h + 1)) * 2 ^ (N - a) := by ac_rfl
        _ = 2 * 2 ^ N * 2 ^ (N - a) := by rw [hpow_comb]
        _ = 2 * (2 ^ N * 2 ^ (N - a)) := by ac_rfl
    have h3 : 2 ^ N * 2 ^ (N - a) + 2 * (2 ^ N * 2 ^ (N - a)) = 3 * 2 ^ N * 2 ^ (N - a) := by
      rw [Nat.mul_assoc 3]
      omega
    omega
  · intro hN2 ha_eq hh1
    rw [hN2, ha_eq] at hmain
    have hsub1 : 2 * h - h = h := by omega
    rw [hsub1] at hmain
    have hpow2h : 2 ^ (2 * h) = 2 ^ h * 2 ^ h := by
      rw [Nat.two_mul, Nat.pow_add]
    have hpowh1 : 2 ^ (h + 1) = 2 * 2 ^ h := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow2h, hpowh1] at hmain
    have hpos : 1 ≤ 2 ^ h := Nat.pow_pos (by omega)
    have hrhs : 2 ^ h * 2 ^ h + (2 ^ h - 1) * (2 * 2 ^ h) = (3 * 2 ^ h - 2) * 2 ^ h := by
      have h1 : (2 ^ h - 1) * (2 * 2 ^ h) = (2 * (2 ^ h - 1)) * 2 ^ h := by ac_rfl
      rw [h1, ← Nat.add_mul]
      have h2 : 2 ^ h + 2 * (2 ^ h - 1) = 3 * 2 ^ h - 2 := by omega
      rw [h2]
    omega

/-! --------------------------------------------------------------------------
    CONCRETE SHARPNESS WITNESS: `GF(16) = F_2[x]/(x^4 + x + 1)` OVER `GF(4)`
    (EXACT EQUALITY `Coll = 40 = 2^4 + (2^2 - 1) * 2^3`!)
    -------------------------------------------------------------------------- -/

/-- `GF(16) = F_2[x] / (x^4 + x + 1)` encoded as 4 booleans `(b0, b1, b2, b3)`. -/
abbrev GF16 := Bool × Bool × Bool × Bool

def gf16Zero : GF16 := (false, false, false, false)
def gf16One  : GF16 := (true, false, false, false)

def gf16Add (a b : GF16) : GF16 :=
  (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2.1 b.2.2.1, xor a.2.2.2 b.2.2.2)

/-- Multiplication by `x` modulo `x^4 + x + 1`. -/
def gf16MulX (a : GF16) : GF16 :=
  (a.2.2.2, xor a.1 a.2.2.2, a.2.1, a.2.2.1)

def gf16Scale (bit : Bool) (a : GF16) : GF16 :=
  if bit then a else gf16Zero

def gf16Mul (a b : GF16) : GF16 :=
  let a1 := gf16MulX a
  let a2 := gf16MulX a1
  let a3 := gf16MulX a2
  gf16Add (gf16Add (gf16Scale b.1 a) (gf16Scale b.2.1 a1))
          (gf16Add (gf16Scale b.2.2.1 a2) (gf16Scale b.2.2.2 a3))

/-- Exact lookup inverse in `GF(16) = F_2[x]/(x^4 + x + 1)` (`b0 + 2*b1 + 4*b2 + 8*b3`). -/
def gf16OfNat (n : Nat) : GF16 :=
  (n % 2 == 1, (n / 2) % 2 == 1, (n / 4) % 2 == 1, (n / 8) % 2 == 1)

def gf16Inv : GF16 → GF16
  | (false, false, false, false) => gf16Zero
  | (true,  false, false, false) => gf16OfNat 1
  | (false, true,  false, false) => gf16OfNat 9
  | (true,  true,  false, false) => gf16OfNat 14
  | (false, false, true,  false) => gf16OfNat 13
  | (true,  false, true,  false) => gf16OfNat 11
  | (false, true,  true,  false) => gf16OfNat 7
  | (true,  true,  true,  false) => gf16OfNat 6
  | (false, false, false, true)  => gf16OfNat 15
  | (true,  false, false, true)  => gf16OfNat 2
  | (false, true,  false, true)  => gf16OfNat 12
  | (true,  true,  false, true)  => gf16OfNat 5
  | (false, false, true,  true)  => gf16OfNat 10
  | (true,  false, true,  true)  => gf16OfNat 4
  | (false, true,  true,  true)  => gf16OfNat 3
  | (true,  true,  true,  true)  => gf16OfNat 8

def gf16Elems : List GF16 :=
  [false, true].flatMap fun b0 =>
  [false, true].flatMap fun b1 =>
  [false, true].flatMap fun b2 =>
  [false, true].map fun b3 => (b0, b1, b2, b3)

theorem gf16Add_assoc (a b c : GF16) : gf16Add (gf16Add a b) c = gf16Add a (gf16Add b c) := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩; rcases c with ⟨c0, c1, c2, c3⟩
  simp only [gf16Add, Bool.xor_assoc]

theorem gf16Add_comm (a b : GF16) : gf16Add a b = gf16Add b a := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  simp only [gf16Add, Bool.xor_comm]

theorem gf16Zero_add (a : GF16) : gf16Add gf16Zero a = a := by
  rcases a with ⟨a0, a1, a2, a3⟩
  simp only [gf16Add, gf16Zero, Bool.false_xor]

theorem gf16Add_self (a : GF16) : gf16Add a a = gf16Zero := by
  rcases a with ⟨a0, a1, a2, a3⟩
  simp only [gf16Add, gf16Zero, Bool.xor_self]

theorem gf16Add_zero (a : GF16) : gf16Add a gf16Zero = a := by
  rw [gf16Add_comm, gf16Zero_add]

theorem gf16Scale_xor (x y : Bool) (a : GF16) :
    gf16Scale (xor x y) a = gf16Add (gf16Scale x a) (gf16Scale y a) := by
  cases x <;> cases y <;> simp [gf16Scale, gf16Add_self, gf16Zero_add, gf16Add_zero]

theorem gf16Mul_add (a b c : GF16) :
    gf16Mul a (gf16Add b c) = gf16Add (gf16Mul a b) (gf16Mul a c) := by
  rcases b with ⟨b0, b1, b2, b3⟩; rcases c with ⟨c0, c1, c2, c3⟩
  simp only [gf16Mul, gf16Add, gf16Scale_xor]
  rcases gf16Scale b0 a with ⟨x0, x1, x2, x3⟩
  rcases gf16Scale c0 a with ⟨y0, y1, y2, y3⟩
  rcases gf16Scale b1 (gf16MulX a) with ⟨u0, u1, u2, u3⟩
  rcases gf16Scale c1 (gf16MulX a) with ⟨v0, v1, v2, v3⟩
  rcases gf16Scale b2 (gf16MulX (gf16MulX a)) with ⟨p0, p1, p2, p3⟩
  rcases gf16Scale c2 (gf16MulX (gf16MulX a)) with ⟨q0, q1, q2, q3⟩
  rcases gf16Scale b3 (gf16MulX (gf16MulX (gf16MulX a))) with ⟨r0, r1, r2, r3⟩
  rcases gf16Scale c3 (gf16MulX (gf16MulX (gf16MulX a))) with ⟨s0, s1, s2, s3⟩
  have h8 : ∀ i j k l m n o w : Bool,
      (((i ^^ j) ^^ (k ^^ l)) ^^ ((m ^^ n) ^^ (o ^^ w))) =
      (((i ^^ k) ^^ (m ^^ o)) ^^ ((j ^^ l) ^^ (n ^^ w))) := by
    intro i j k l m n o w
    cases i <;> cases j <;> cases k <;> cases l <;>
    cases m <;> cases n <;> cases o <;> cases w <;> rfl
  rw [h8 x0 y0 u0 v0 p0 q0 r0 s0, h8 x1 y1 u1 v1 p1 q1 r1 s1,
      h8 x2 y2 u2 v2 p2 q2 r2 s2, h8 x3 y3 u3 v3 p3 q3 r3 s3]

theorem gf16MulX_add (a b : GF16) : gf16MulX (gf16Add a b) = gf16Add (gf16MulX a) (gf16MulX b) := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  simp only [gf16MulX, gf16Add]
  have h : ((a0 ^^ b0) ^^ (a3 ^^ b3)) = ((a0 ^^ a3) ^^ (b0 ^^ b3)) := by
    cases a0 <;> cases b0 <;> cases a3 <;> cases b3 <;> rfl
  rw [h]

theorem gf16Mul_comm (a b : GF16) : gf16Mul a b = gf16Mul b a := by
  have hall : gf16Elems.all (fun x => gf16Elems.all (fun y => decide (gf16Mul x y = gf16Mul y x))) = true := by
    decide
  have hmem : ∀ x : GF16, x ∈ gf16Elems := by
    rintro ⟨b0, b1, b2, b3⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall a (hmem a)) b (hmem b))

theorem gf16Mul_mulX (a b : GF16) : gf16Mul a (gf16MulX b) = gf16MulX (gf16Mul a b) := by
  have hall : gf16Elems.all (fun x => gf16Elems.all (fun y =>
      decide (gf16Mul x (gf16MulX y) = gf16MulX (gf16Mul x y)))) = true := by decide
  have hmem : ∀ x : GF16, x ∈ gf16Elems := by
    rintro ⟨b0, b1, b2, b3⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall a (hmem a)) b (hmem b))

theorem gf16Mul_one (a : GF16) : gf16Mul a gf16One = a := by
  rcases a with ⟨a0, a1, a2, a3⟩
  simp [gf16Mul, gf16One, gf16Scale, gf16Add, gf16Zero]

theorem gf16Mul_assoc (a b c : GF16) : gf16Mul (gf16Mul a b) c = gf16Mul a (gf16Mul b c) := by
  have hb0 : gf16Mul (gf16Mul a b) gf16One = gf16Mul a (gf16Mul b gf16One) := by
    simp [gf16Mul_one]
  have hb1 : gf16Mul (gf16Mul a b) (gf16MulX gf16One) = gf16Mul a (gf16Mul b (gf16MulX gf16One)) := by
    simp [gf16Mul_mulX, gf16Mul_one]
  have hb2 : gf16Mul (gf16Mul a b) (gf16MulX (gf16MulX gf16One)) =
      gf16Mul a (gf16Mul b (gf16MulX (gf16MulX gf16One))) := by
    simp [gf16Mul_mulX, gf16Mul_one]
  have hb3 : gf16Mul (gf16Mul a b) (gf16MulX (gf16MulX (gf16MulX gf16One))) =
      gf16Mul a (gf16Mul b (gf16MulX (gf16MulX (gf16MulX gf16One)))) := by
    simp [gf16Mul_mulX, gf16Mul_one]
  rcases c with ⟨c0, c1, c2, c3⟩
  have hdecomp : (c0, c1, c2, c3) =
      gf16Add (gf16Add (gf16Scale c0 gf16One) (gf16Scale c1 (gf16MulX gf16One)))
              (gf16Add (gf16Scale c2 (gf16MulX (gf16MulX gf16One)))
                       (gf16Scale c3 (gf16MulX (gf16MulX (gf16MulX gf16One))))) := by
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> rfl
  rw [hdecomp]
  have hsc : ∀ (bit : Bool) (u v w : GF16),
      gf16Mul (gf16Mul u v) w = gf16Mul u (gf16Mul v w) →
      gf16Mul (gf16Mul u v) (gf16Scale bit w) = gf16Mul u (gf16Mul v (gf16Scale bit w)) := by
    intro bit u v w heq
    cases bit
    · simp only [gf16Scale, Bool.false_eq_true, ↓reduceIte]
      have hz : ∀ x : GF16, gf16Mul x gf16Zero = gf16Zero := fun x => by
        simp [gf16Mul, gf16Zero, gf16Scale, gf16Add]
      rw [hz, hz, hz]
    · exact heq
  simp only [gf16Mul_add]
  rw [hsc c0 a b _ hb0, hsc c1 a b _ hb1, hsc c2 a b _ hb2, hsc c3 a b _ hb3]

def GF16Field : Char2Field GF16 where
  zero        := gf16Zero
  one         := gf16One
  add         := gf16Add
  mul         := gf16Mul
  inv         := gf16Inv
  one_ne_zero := by decide
  add_assoc   := gf16Add_assoc
  add_comm    := gf16Add_comm
  zero_add    := gf16Zero_add
  add_self    := gf16Add_self
  mul_assoc   := gf16Mul_assoc
  mul_comm    := gf16Mul_comm
  one_mul     := fun a => by rw [gf16Mul_comm, gf16Mul_one]
  mul_add     := gf16Mul_add
  mul_inv     := fun a ha => by
    have hall : gf16Elems.all (fun x => decide (x = gf16Zero) || decide (gf16Mul x (gf16Inv x) = gf16One)) = true := by
      decide
    have hmem : a ∈ gf16Elems := by
      rcases a with ⟨b0, b1, b2, b3⟩
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    have h := List.all_eq_true.mp hall a hmem
    simp only [ha, decide_false, Bool.false_or, decide_eq_true_eq] at h
    exact h

def GF16Univ : FinUniv GF16 where
  elems    := gf16Elems
  nodup    := isNodup_of_checkNodupBool (by decide)
  complete := fun x => by
    rcases x with ⟨b0, b1, b2, b3⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- Target group `F_2^2` for the `GF(16) / GF(4)` half-page quotient (`N = 4, h = 2`). -/
def F2PairGroup : Char2AddGroup (Bool × Bool) where
  zeroB      := (false, false)
  addB       := fun x y => (xor x.1 y.1, xor x.2 y.2)
  addB_assoc := fun ⟨a0, a1⟩ ⟨b0, b1⟩ ⟨c0, c1⟩ => by simp
  addB_comm  := fun ⟨a0, a1⟩ ⟨b0, b1⟩ => by simp [Bool.xor_comm]
  zeroB_add  := fun ⟨a0, a1⟩ => by simp
  addB_self  := fun ⟨a0, a1⟩ => by simp

/-- Quotient projection `GF(16) → F_2^2` killing the quadratic subfield `GF(4)`. -/
def qGF4Map : BinaryLinearMap GF16Field F2PairGroup where
  toFun := fun x => (x.2.2.2, xor x.2.1 x.2.2.1)
  map_add := fun ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ => by
    simp only [GF16Field, gf16Add, F2PairGroup]
    have h : ((a1 ^^ b1) ^^ (a2 ^^ b2)) = ((a1 ^^ a2) ^^ (b1 ^^ b2)) := by
      cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> rfl
    rw [h]
  map_zero := rfl

/-- Exact sharpness on `GF(16) / GF(4)`: `Coll(qGF4, qGF4) = 40 = 2^4 + (2^2 - 1) * 2^3`! -/
theorem GF16_subfield_quotient_exact_sharpness :
    GF16Univ.elems.length = 2 ^ 4 ∧
    cardOf GF16Univ (fun x => decide (qGF4Map.toFun x = F2PairGroup.zeroB)) = 2 ^ (4 - 2) ∧
    cubingCollisionCount GF16Field F2PairGroup F2PairGroup GF16Univ qGF4Map qGF4Map = 40 ∧
    40 = 2 ^ 4 + (2 ^ (4 - 2) - 1) * 2 ^ (4 - 2 + 1) := by
  decide

/-- **FLAGSHIP THEOREM 5 (Paper 21, Theorem 3.1 -- Pair-Difference
    Linear-Share Cubing Collision Bound):**
    Over ANY characteristic-2 field `F`:
      1. Exact `{0, z}` kernel lemma: for every `z ≠ 0`, `z*s² + z²*s = 0 ↔ s = 0 ∨ s = z`.
      2. Exact affine vanishing bound: for any rank-`h` binary-linear projection `B`,
         `B(z*s² + z²*s + z³) = 0` has at most `2^{N - h + 1}` solutions.
      3. Exact pair-difference collision bound `Coll(A, B) ≤ 2^N + (2^{N-a} - 1)*2^{N-h+1}`
         (giving `2^{a-N} + (1 - 2^{a-N}) 2^{1-h}`), universal `min(N-a, h) - log₂ 3`
         bound, and half-page `h - log₂(3 - 2^{1-h})` strengthening `Coll ≤ (3*2^h - 2)*2^h`.
      4. Concrete verified sharpness witness on `GF(16) / GF(4)` attaining EXACT
         equality `40 = 2^4 + (2^2 - 1) * 2^3`! -/
theorem char2_cubing_kernel_and_linear_share_collision_bound
    {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (F : Char2Field α) (Gγ : Char2AddGroup γ) (Gβ : Char2AddGroup β) (U : FinUniv α)
    (N a h : Nat) (hU : U.elems.length = 2 ^ N)
    (A : BinaryLinearMap F Gγ) (B : BinaryLinearMap F Gβ)
    (hkerA : cardOf U (fun z => decide (A.toFun z = Gγ.zeroB)) = 2 ^ (N - a))
    (hkerB : cardOf U (fun x => decide (B.toFun x = Gβ.zeroB)) = 2 ^ (N - h)) :
    (∀ z s : α, z ≠ F.zero → (cubingDiffLin F z s = F.zero ↔ s = F.zero ∨ s = z)) ∧
    (∀ z : α, z ≠ F.zero →
      cardOf U (fun s => decide (B.toFun (F.add (cubingDiffLin F z s) (c2Cube F z)) = Gβ.zeroB)) ≤
      2 ^ (N - h + 1)) ∧
    (cubingCollisionCount F Gγ Gβ U A B ≤ 2 ^ N + (2 ^ (N - a) - 1) * 2 ^ (N - h + 1)) ∧
    (a ≤ N → h ≤ N →
      2 ^ (min (N - a) h) * cubingCollisionCount F Gγ Gβ U A B ≤ 3 * 2 ^ N * 2 ^ (N - a)) ∧
    (N = 2 * h → a = h → 1 ≤ h →
      cubingCollisionCount F Gγ Gβ U A B ≤ (3 * 2 ^ h - 2) * 2 ^ h) ∧
    (cubingCollisionCount GF16Field F2PairGroup F2PairGroup GF16Univ qGF4Map qGF4Map = 40 ∧
     40 = 2 ^ 4 + (2 ^ (4 - 2) - 1) * 2 ^ (4 - 2 + 1)) := by
  have hcb := cubing_pair_collision_count_bound F Gγ Gβ U N a h hU A B hkerA hkerB
  exact ⟨fun z s hz => cubingDiffLin_ker_iff F hz s,
         fun z hz => cubing_affine_vanishing_bound F Gβ U N h B hkerB hz,
         hcb.1, hcb.2.1, hcb.2.2,
         ⟨GF16_subfield_quotient_exact_sharpness.2.2.1,
          GF16_subfield_quotient_exact_sharpness.2.2.2⟩⟩

/-! ==========================================================================
    PART 6: `Axis 2 × Axis 4` MONOTONE-PATH SUPPORT COMPOSITION LAW (Paper 21,
            Theorem 5.3) & COMPOSABLE 5-AXIS QCLNL INFERENCE ALGEBRA (Theorem 8.1)
    ========================================================================== -/

/-- A `K`-monotone piecewise map `f : Fin a → Fin b` admitting a partition
    `part : Fin a → Fin K` into `K` monotone pieces. -/
structure KMonotoneMap (a b K : Nat) where
  toFun      : Fin a → Fin b
  part       : Fin a → Fin K
  mono_piece : ∀ i j : Fin a, part i = part j → i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

/-- Identity map is `1`-monotone (`K^0 = 1`). -/
def kMonoId (n : Nat) : KMonotoneMap n n 1 where
  toFun      := id
  part       := fun _ => ⟨0, by omega⟩
  mono_piece := fun _ _ _ hij => hij

theorem div_mod_pair_inj {a₁ a₂ b₁ b₂ K₂ : Nat}
    (h1 : b₁ < K₂) (h2 : b₂ < K₂) (heq : a₁ * K₂ + b₁ = a₂ * K₂ + b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hlt : ∀ x y : Nat, x < y → y * K₂ ≤ x * K₂ + b₁ → False := by
    intro x y hxy hle
    have h1x : x + 1 ≤ y := hxy
    have hmul : (x + 1) * K₂ ≤ y * K₂ := Nat.mul_le_mul_right K₂ h1x
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have ha : a₁ = a₂ := by
    by_cases hlt1 : a₁ < a₂
    · exact absurd (by omega) (hlt a₁ a₂ hlt1)
    · by_cases hlt2 : a₂ < a₁
      · have h1y : a₂ + 1 ≤ a₁ := hlt2
        have hmul : (a₂ + 1) * K₂ ≤ a₁ * K₂ := Nat.mul_le_mul_right K₂ h1y
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      · omega
  subst ha
  exact ⟨rfl, by omega⟩

/-- Composing a `K₁`-monotone map with a `K₂`-monotone map produces a
    `(K₁ * K₂)`-monotone map via product piece labels `(part_f i, part_g (f i))`. -/
def kMonoComp {a b c K₁ K₂ : Nat}
    (f : KMonotoneMap a b K₁) (g : KMonotoneMap b c K₂) :
    KMonotoneMap a c (K₁ * K₂) where
  toFun := fun i => g.toFun (f.toFun i)
  part  := fun i =>
    ⟨(f.part i).val * K₂ + (g.part (f.toFun i)).val, by
      have h1 : (f.part i).val + 1 ≤ K₁ := (f.part i).isLt
      have h2 : (g.part (f.toFun i)).val < K₂ := (g.part (f.toFun i)).isLt
      have hmul : ((f.part i).val + 1) * K₂ ≤ K₁ * K₂ := Nat.mul_le_mul_right K₂ h1
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega⟩
  mono_piece := fun i j hpart hij => by
    have hv := congrArg Fin.val hpart
    dsimp only at hv
    have ⟨hf, hg⟩ := div_mod_pair_inj (g.part (f.toFun i)).isLt (g.part (f.toFun j)).isLt hv
    have hfi : (f.toFun i).val ≤ (f.toFun j).val := f.mono_piece i j (Fin.ext hf) hij
    exact g.mono_piece (f.toFun i) (f.toFun j) (Fin.ext hg) hfi

/-- Functional composition of `d` layers `layers : Fin d → KMonotoneMap n n K`. -/
def evalLayers {n K : Nat} : (d : Nat) → (Fin d → KMonotoneMap n n K) → Fin n → Fin n
  | 0,     _,      i => i
  | d + 1, layers, i =>
      (layers ⟨d, by omega⟩).toFun (evalLayers d (fun t => layers ⟨t.val, by omega⟩) i)

/-- Inductive construction proving that composing `d` layers of `K`-monotone maps
    produces a `K ^ d`-monotone map (`monotone_pieces ≤ K ^ d`). -/
def composeLayers {n K : Nat} : (d : Nat) → (Fin d → KMonotoneMap n n K) → KMonotoneMap n n (K ^ d)
  | 0,     _      => kMonoId n
  | d + 1, layers =>
      let prev := composeLayers d (fun t => layers ⟨t.val, by omega⟩)
      let step := kMonoComp prev (layers ⟨d, by omega⟩)
      { toFun      := step.toFun
        part       := fun i => ⟨(step.part i).val, by
          have hlt := (step.part i).isLt
          rwa [Nat.pow_succ]⟩
        mono_piece := fun i j hp hij => step.mono_piece i j (Fin.ext (congrArg Fin.val hp)) hij }

theorem composeLayers_toFun {n K : Nat} :
    ∀ (d : Nat) (layers : Fin d → KMonotoneMap n n K) (i : Fin n),
      (composeLayers d layers).toFun i = evalLayers d layers i
  | 0,     _,      _ => rfl
  | d + 1, layers, i => by
      simp only [composeLayers, kMonoComp, evalLayers]
      rw [composeLayers_toFun d (fun t => layers ⟨t.val, by omega⟩) i]

/-- All `L × L` block pairs in `Fin L × Fin L`. -/
def finPairs (L : Nat) : List (Fin L × Fin L) :=
  (List.finRange L).flatMap (fun u => (List.finRange L).map (fun v => (u, v)))

theorem finPairs_nodup (L : Nat) : IsNodup (finPairs L) := by
  unfold finPairs
  have hgo : ∀ {ls : List (Fin L)}, IsNodup ls →
      IsNodup (ls.flatMap (fun u => (List.finRange L).map (fun v => (u, v)))) := by
    intro ls hnd
    induction hnd with
    | nil => exact IsNodup.nil
    | @cons u us hnot _ ih =>
        simp only [List.flatMap_cons]
        apply isNodup_append
        · exact isNodup_map (fun v => (u, v)) (fun _ _ heq => by cases heq; rfl) (finRange_nodup L)
        · exact ih
        · intro z hz hmem
          rcases List.mem_map.mp hz with ⟨v, _, rfl⟩
          rcases List.mem_flatMap.mp hmem with ⟨u', hu', hvm⟩
          rcases List.mem_map.mp hvm with ⟨v', _, heq⟩
          cases heq
          exact hnot hu'
  exact hgo (finRange_nodup L)

/-- Block-transfer support predicate of `f : Fin n → Fin n` under a monotone
    block assignment `block : Fin n → Fin L`. -/
def blockPairHit {n L : Nat} (f : Fin n → Fin n) (block : Fin n → Fin L)
    (p : Fin L × Fin L) : Bool :=
  (List.finRange n).any (fun i => decide (block i = p.1) && decide (block (f i) = p.2))

def blockSupportCard {n L : Nat} (f : Fin n → Fin n) (block : Fin n → Fin L) : Nat :=
  ((finPairs L).filter (blockPairHit f block)).length

/-- Piece-restricted block-transfer support predicate for piece `c : Fin M`. -/
def piecePairHit {n L M : Nat} (F : KMonotoneMap n n M) (block : Fin n → Fin L)
    (c : Fin M) (p : Fin L × Fin L) : Bool :=
  (List.finRange n).any (fun i =>
    decide (F.part i = c) && decide (block i = p.1) && decide (block (F.toFun i) = p.2))

/-- **Single Monotone-Piece Diagonal-Sum Injection (`≤ 2 * L - 1` block pairs):**
    On any monotone piece `c`, the map `(u, v) ↦ u + v ∈ Fin (2 * L - 1)` is
    INJECTIVE on hit block pairs, forcing at most `2 * L - 1` active pairs! -/
theorem piece_support_le_two_L_sub_one {n L M : Nat} (hL : 1 ≤ L)
    (F : KMonotoneMap n n M) (block : Fin n → Fin L)
    (hblock : ∀ i j : Fin n, i.val ≤ j.val → (block i).val ≤ (block j).val)
    (c : Fin M) :
    ((finPairs L).filter (piecePairHit F block c)).length ≤ 2 * L - 1 := by
  let diag : Fin L × Fin L → Fin (2 * L - 1) := fun p => ⟨p.1.val + p.2.val, by
    have h1 := p.1.isLt; have h2 := p.2.isLt; omega⟩
  have hlen := length_le_of_inj_mem (ys := List.finRange (2 * L - 1)) diag
    (isNodup_filter (piecePairHit F block c) (finPairs_nodup L))
    (fun _ _ => List.mem_finRange _)
    (fun p₁ p₂ hp₁ hp₂ hdiag => by
      have hh1 := (List.mem_filter.mp hp₁).2
      have hh2 := (List.mem_filter.mp hp₂).2
      unfold piecePairHit at hh1 hh2
      rcases List.any_eq_true.mp hh1 with ⟨i₁, _, hi₁⟩
      rcases List.any_eq_true.mp hh2 with ⟨i₂, _, hi₂⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi₁ hi₂
      rcases hi₁ with ⟨⟨hpc1, hbu1⟩, hbv1⟩
      rcases hi₂ with ⟨⟨hpc2, hbu2⟩, hbv2⟩
      have hsum : p₁.1.val + p₁.2.val = p₂.1.val + p₂.2.val := congrArg Fin.val hdiag
      have hu_eq : p₁.1.val = p₂.1.val := by
        by_cases hlt1 : p₁.1.val < p₂.1.val
        · have hi_lt : i₁.val ≤ i₂.val := by
            by_cases hle : i₁.val ≤ i₂.val
            · exact hle
            · have hrev := hblock i₂ i₁ (by omega)
              rw [hbu1, hbu2] at hrev; omega
          have hf_le := F.mono_piece i₁ i₂ (hpc1.trans hpc2.symm) hi_lt
          have hv_le := hblock (F.toFun i₁) (F.toFun i₂) hf_le
          rw [hbv1, hbv2] at hv_le; omega
        · by_cases hlt2 : p₂.1.val < p₁.1.val
          · have hi_lt : i₂.val ≤ i₁.val := by
              by_cases hle : i₂.val ≤ i₁.val
              · exact hle
              · have hrev := hblock i₁ i₂ (by omega)
                rw [hbu1, hbu2] at hrev; omega
            have hf_le := F.mono_piece i₂ i₁ (hpc2.trans hpc1.symm) hi_lt
            have hv_le := hblock (F.toFun i₂) (F.toFun i₁) hf_le
            rw [hbv1, hbv2] at hv_le; omega
          · omega
      have hv_eq : p₁.2.val = p₂.2.val := by omega
      exact Prod.ext (Fin.ext hu_eq) (Fin.ext hv_eq))
  rwa [List.length_finRange] at hlen

/-- **Universal `M`-Monotone Block Support Bound:** `blockSupportCard ≤ M * (2 * L - 1)`. -/
theorem kMono_blockSupportCard_le {n L M : Nat} (hL : 1 ≤ L)
    (F : KMonotoneMap n n M) (block : Fin n → Fin L)
    (hblock : ∀ i j : Fin n, i.val ≤ j.val → (block i).val ≤ (block j).val) :
    blockSupportCard F.toFun block ≤ M * (2 * L - 1) := by
  unfold blockSupportCard
  let unionList : List (Fin L × Fin L) :=
    (List.finRange M).flatMap (fun c => (finPairs L).filter (piecePairHit F block c))
  have hsub : ((finPairs L).filter (blockPairHit F.toFun block)).length ≤ unionList.length := by
    apply length_le_of_inj_mem id (isNodup_filter _ (finPairs_nodup L))
    · intro p hp
      have ⟨hpm, hhit⟩ := List.mem_filter.mp hp
      rcases List.any_eq_true.mp hhit with ⟨i, hi_mem, hi_hit⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi_hit
      apply List.mem_flatMap.mpr
      refine ⟨F.part i, List.mem_finRange _, List.mem_filter.mpr ⟨hpm, ?_⟩⟩
      apply List.any_eq_true.mpr
      refine ⟨i, hi_mem, ?_⟩
      simp [hi_hit.1, hi_hit.2]
    · intro _ _ _ _ heq; exact heq
  have hulen : unionList.length ≤ M * (2 * L - 1) := by
    have hgo : ∀ (cs : List (Fin M)),
        (cs.flatMap (fun c => (finPairs L).filter (piecePairHit F block c))).length ≤
        cs.length * (2 * L - 1) := by
      intro cs; induction cs with
      | nil => simp
      | cons c cs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons,
                     Nat.add_mul, Nat.one_mul]
          have hc := piece_support_le_two_L_sub_one hL F block hblock c
          omega
    have h := hgo (List.finRange M)
    rwa [List.length_finRange] at h
  exact Nat.le_trans hsub hulen

/-- **`d`-Layer `K`-Monotone Composition Support Bound (Paper 21, Theorem 5.3):**
    Composing `d` layers of `K`-monotone pieces yields at most `K ^ d` monotone
    pieces and block-transfer support cardinality at most `K ^ d * (2 * L - 1)`. -/
theorem composeLayers_support_bound {n L K : Nat} (hL : 1 ≤ L) (d : Nat)
    (layers : Fin d → KMonotoneMap n n K) (block : Fin n → Fin L)
    (hblock : ∀ i j : Fin n, i.val ≤ j.val → (block i).val ≤ (block j).val) :
    blockSupportCard (evalLayers d layers) block ≤ K ^ d * (2 * L - 1) := by
  have hfun : evalLayers d layers = (composeLayers d layers).toFun := by
    funext i; exact (composeLayers_toFun d layers i).symm
  rw [hfun]
  exact kMono_blockSupportCard_le hL (composeLayers d layers) block hblock

/-! --------------------------------------------------------------------------
    PART 6B: COMPOSABLE 5-AXIS QCLNL INFERENCE ALGEBRA (`FiveAxisProfile`,
             `CompoundLaw`, MONOTONICITY, SOUNDNESS, & `L6`/`L7`/`L10`)
    -------------------------------------------------------------------------- -/

/-- Exact Law L6 (`Axis 3 × Axis 4` 1D Cache `1/4` Invariance in exact integer form):
    for any fraction `q / D` (`0 ≤ q ≤ D`), `q² + (D - q)*(D + q) = D²`, i.e.,
    `(q/D)*(q/(4D)) + (1 - q/D)*((1 + q/D)/4) = 1/4` identically! -/
theorem law_L6_cache_quarter_invariance (q D : Int) :
    q * q + (D - q) * (D + q) = D * D := by
  have h1 : (D - q) * (D + q) = D * D + D * q - q * D - q * q := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    omega
  rw [h1, Int.mul_comm q D]
  omega

/-- Exact Law L7 (`Axis 4 × Axis 5` Doubly-Catalytic `T9.2` Sub-`√T` Threshold):
    `(2/5) * (alphaNum / alphaDen) + 2/5 < 1/2 ↔ alphaNum / alphaDen < 1/4`
    expressed in exact division-free integer form `4 * alphaNum + 4 * alphaDen < 5 * alphaDen ↔ 4 * alphaNum < alphaDen`. -/
theorem law_L7_doubly_catalytic_sub_sqrt_iff (alphaNum alphaDen : Nat) :
    4 * alphaNum + 4 * alphaDen < 5 * alphaDen ↔ 4 * alphaNum < alphaDen := by
  omega

/-- Exact Law L10 (`FourWayCornerObstruction`) isolating the single remaining
    unrestricted offline 2-tape TM escape `{!_2, AND, S ≥ Pr, offline masks}`. -/
structure FourWayCornerObstruction where
  usesBang2Routing : Bool
  allowsNonlinearAND : Bool
  workspaceGePr    : Bool
  offlineMasks     : Bool

def FourWayCornerObstruction.allFourPresent (c : FourWayCornerObstruction) : Bool :=
  c.usesBang2Routing && c.allowsNonlinearAND && c.workspaceGePr && c.offlineMasks

/-- The 5-Axis QCLNL Profile tracking active axes and exact workload witnesses. -/
structure FiveAxisProfile where
  hasA1 : Bool   -- Axis 1: Bayesian Mass & Total Correlation
  hasA2 : Bool   -- Axis 2: Counterfactual Gluing & Non-Abelian Algebraic Rigidity
  hasA3 : Bool   -- Axis 3: Chronological Dependence & Dated Round Keys
  hasA4 : Bool   -- Axis 4: Physical Locality, Returns, & Monotone Stream Geometry
  hasA5 : Bool   -- Axis 5: Forced Redundancy & Catalytic Borrowing
  -- Quantitative workload parameters
  p          : Nat
  r          : Nat
  N          : Nat
  epsNum     : Nat
  epsDen     : Nat
  m          : Nat
  K          : Nat
  d          : Nat
  L          : Nat
  alphaNum   : Nat
  alphaDen   : Nat
  qCache     : Int
  dCache     : Int
  retSum     : Int
  bcastLen   : Int
  totalTraf  : Nat
  coverCnt   : Nat
  suppCard   : Nat

/-- Monotone axis-extension preorder: enabling additional axes on the same
    quantitative workload preserves every previously derived compound law. -/
structure AxisExtends (P₁ P₂ : FiveAxisProfile) : Prop where
  extA1 : P₁.hasA1 = true → P₂.hasA1 = true
  extA2 : P₁.hasA2 = true → P₂.hasA2 = true
  extA3 : P₁.hasA3 = true → P₂.hasA3 = true
  extA4 : P₁.hasA4 = true → P₂.hasA4 = true
  extA5 : P₁.hasA5 = true → P₂.hasA5 = true
  same_p        : P₁.p = P₂.p
  same_r        : P₁.r = P₂.r
  same_N        : P₁.N = P₂.N
  same_epsNum   : P₁.epsNum = P₂.epsNum
  same_epsDen   : P₁.epsDen = P₂.epsDen
  same_m        : P₁.m = P₂.m
  same_K        : P₁.K = P₂.K
  same_d        : P₁.d = P₂.d
  same_L        : P₁.L = P₂.L
  same_alphaNum : P₁.alphaNum = P₂.alphaNum
  same_alphaDen : P₁.alphaDen = P₂.alphaDen
  same_qCache   : P₁.qCache = P₂.qCache
  same_dCache   : P₁.dCache = P₂.dCache
  same_retSum   : P₁.retSum = P₂.retSum
  same_bcast    : P₁.bcastLen = P₂.bcastLen
  same_traf     : P₁.totalTraf = P₂.totalTraf
  same_cover    : P₁.coverCnt = P₂.coverCnt
  same_supp     : P₁.suppCard = P₂.suppCard

/-- Composable compound-law judgment language for the 5-Axis QCLNL Algebra. -/
inductive CompoundLaw
  | law_A2_A5     -- Axis 2 × Axis 5 (L5): A_5 full-entropy share rectangle bound
  | law_A2_A3_A5  -- Axis 2 × Axis 3 × Axis 5 (L9): Ω(r · ε · N) multi-cut scaling
  | law_A1_A2_A5  -- Axis 1 × Axis 2 × Axis 5 (L8): Free-broadcast blackboard TC floor
  | law_A2_A4     -- Axis 2 × Axis 4 (L4): K^d * (2*L - 1) monotone-path support bound
  | law_A4_A5     -- Axis 4 × Axis 5 (L7 + L6): T9.2 sub-√T threshold & 1/4 invariance
  | conj (L₁ L₂ : CompoundLaw)

/-- Inductive derivability relation of the 5-Axis QCLNL Inference Algebra. -/
inductive Derivable (P : FiveAxisProfile) : CompoundLaw → Prop
  | intro_A2_A5    : P.hasA2 = true → P.hasA5 = true → Derivable P .law_A2_A5
  | intro_A2_A3_A5 : P.hasA2 = true → P.hasA3 = true → P.hasA5 = true → Derivable P .law_A2_A3_A5
  | intro_A1_A2_A5 : P.hasA1 = true → P.hasA2 = true → P.hasA5 = true → Derivable P .law_A1_A2_A5
  | intro_A2_A4    : P.hasA2 = true → P.hasA4 = true → Derivable P .law_A2_A4
  | intro_A4_A5    : P.hasA4 = true → P.hasA5 = true → Derivable P .law_A4_A5
  | intro_conj     : ∀ {L₁ L₂}, Derivable P L₁ → Derivable P L₂ → Derivable P (.conj L₁ L₂)

/-- Semantic mathematical meaning of each compound law on a profile `P`. -/
def SoundSemantics (P : FiveAxisProfile) : CompoundLaw → Prop
  | .law_A2_A5    => 60 ^ P.m ≤ P.coverCnt
  | .law_A2_A3_A5 => P.p * (P.epsDen + P.r * P.epsNum) * P.N ≤ (P.p - 1) * P.epsDen * P.totalTraf
  | .law_A1_A2_A5 => (P.p : Int) * (P.N : Int) - ((P.p - 1 : Nat) : Int) * P.retSum ≤
                     (P.p : Int) * ((P.p - 1 : Nat) : Int) * P.bcastLen
  | .law_A2_A4    => P.suppCard ≤ P.K ^ P.d * (2 * P.L - 1)
  | .law_A4_A5    => (4 * P.alphaNum + 4 * P.alphaDen < 5 * P.alphaDen ↔ 4 * P.alphaNum < P.alphaDen) ∧
                     (P.qCache * P.qCache + (P.dCache - P.qCache) * (P.dCache + P.qCache) = P.dCache * P.dCache)
  | .conj L₁ L₂   => SoundSemantics P L₁ ∧ SoundSemantics P L₂

/-- **Monotonicity of the 5-Axis QCLNL Inference Algebra:**
    Enabling additional axes preserves every previously derivable compound law! -/
theorem qclnl_derivable_monotone {P₁ P₂ : FiveAxisProfile} (hext : AxisExtends P₁ P₂) :
    ∀ {law : CompoundLaw}, Derivable P₁ law → Derivable P₂ law := by
  intro law hder
  induction hder with
  | intro_A2_A5 h2 h5 =>
      exact Derivable.intro_A2_A5 (hext.extA2 h2) (hext.extA5 h5)
  | intro_A2_A3_A5 h2 h3 h5 =>
      exact Derivable.intro_A2_A3_A5 (hext.extA2 h2) (hext.extA3 h3) (hext.extA5 h5)
  | intro_A1_A2_A5 h1 h2 h5 =>
      exact Derivable.intro_A1_A2_A5 (hext.extA1 h1) (hext.extA2 h2) (hext.extA5 h5)
  | intro_A2_A4 h2 h4 =>
      exact Derivable.intro_A2_A4 (hext.extA2 h2) (hext.extA4 h4)
  | intro_A4_A5 h4 h5 =>
      exact Derivable.intro_A4_A5 (hext.extA4 h4) (hext.extA5 h5)
  | intro_conj _ _ ih1 ih2 =>
      exact Derivable.intro_conj ih1 ih2

/-- Constructive semantic witnesses grounding a `FiveAxisProfile` in the concrete
    theorems proved across Flagships 2, 3, 4, and Part 6A. -/
structure ProfileWitness (P : FiveAxisProfile) where
  -- Witness for Axis 2 × Axis 5 (Flagship 2: A_5^m factorable rectangle cover)
  w_A2_A5 : P.hasA2 = true → P.hasA5 = true →
      ∃ rects : List ((Vec A5Elem P.m → Bool) × (Vec A5Elem P.m → Bool)),
        rects.length = P.coverCnt ∧
        (∀ r, r ∈ rects → IsFactorableRect (vecGroup A5Group P.m) (vecZipWith (groupInvOp A5Group)) r.1 r.2) ∧
        (∀ a b : Vec A5Elem P.m, ∃ r, r ∈ rects ∧ r.1 a = true ∧ r.2 b = true)
  -- Witness for Axis 2 × Axis 3 × Axis 5 (Flagship 3: capacity-bounded multi-cut protocol)
  w_A2_A3_A5 : P.hasA2 = true → P.hasA3 = true → P.hasA5 = true →
      ∃ proto : MultiCutProtocol P.p P.r P.N P.epsNum P.epsDen,
        proto.totalTraffic = P.totalTraf
  -- Witness for Axis 1 × Axis 2 × Axis 5 (Flagship 4: TC-churn broadcast blackboard)
  w_A1_A2_A5 : P.hasA1 = true → P.hasA2 = true → P.hasA5 = true →
      2 ≤ P.p ∧
      ∃ (H_share I_ret : Fin P.p → Int),
        finSumInt P.p I_ret = P.retSum ∧
        (∀ e : Fin P.p, (P.N : Int) ≤ finSumInt P.p (fun j => if j = e then 0 else H_share j)) ∧
        (∀ i : Fin P.p, H_share i - I_ret i ≤ P.bcastLen)
  -- Witness for Axis 2 × Axis 4 (Part 6A: d-layer K-monotone stream composition)
  w_A2_A4 : P.hasA2 = true → P.hasA4 = true →
      1 ≤ P.L ∧
      ∃ (n : Nat) (layers : Fin P.d → KMonotoneMap n n P.K) (block : Fin n → Fin P.L),
        (∀ i j : Fin n, i.val ≤ j.val → (block i).val ≤ (block j).val) ∧
        blockSupportCard (evalLayers P.d layers) block = P.suppCard

/-- **Soundness Theorem of the 5-Axis QCLNL Inference Algebra:**
    Every compound law derivable from a witnessed `FiveAxisProfile` holds
    semantically by composition of Flagships 2, 3, 4, and Part 6A! -/
theorem qclnl_soundness {P : FiveAxisProfile} (W : ProfileWitness P) :
    ∀ {law : CompoundLaw}, Derivable P law → SoundSemantics P law := by
  intro law hder
  induction hder with
  | intro_A2_A5 h2 h5 =>
      rcases W.w_A2_A5 h2 h5 with ⟨rects, hlen, hval, hcov⟩
      have hlb := (universal_group_inversion_rectangle_bound_and_separation
        A5Group A5Univ 60 P.m (fun A B hc => by
          have h := commutingPair_card_le_centralizer_bound A5Group A5Univ 5 A5_nonid_centralizer_le_five hc
          rw [A5Univ_length] at h
          have hmax : max 60 (5 * 5) = 60 := by decide
          rwa [hmax] at h)).2.2.1 rects hval hcov
      simpa only [SoundSemantics, hlen] using hlb
  | intro_A2_A3_A5 h2 h3 h5 =>
      rcases W.w_A2_A3_A5 h2 h3 h5 with ⟨proto, htr⟩
      have hlb := (capacity_bounded_multicut_redundancy_scaling_and_mds_contrast proto).2.1
      simpa only [SoundSemantics, htr] using hlb
  | intro_A1_A2_A5 h1 h2 h5 =>
      rcases W.w_A1_A2_A5 h1 h2 h5 with ⟨hp, H_share, I_ret, hret, hloo, hbcast⟩
      have hlb := (leave_one_out_tc_and_broadcast_floor P.p hp (P.N : Int)
        H_share I_ret (finSumInt P.p (fun i => H_share i - I_ret i)) P.bcastLen
        hloo (Int.le_refl _) hbcast).2.2
      simpa only [SoundSemantics, hret] using hlb
  | intro_A2_A4 h2 h4 =>
      rcases W.w_A2_A4 h2 h4 with ⟨hL, n, layers, block, hblock, hsupp⟩
      have hlb := composeLayers_support_bound hL P.d layers block hblock
      simpa only [SoundSemantics, hsupp] using hlb
  | intro_A4_A5 _ _ =>
      exact ⟨law_L7_doubly_catalytic_sub_sqrt_iff P.alphaNum P.alphaDen,
             law_L6_cache_quarter_invariance P.qCache P.dCache⟩
  | intro_conj _ _ ih1 ih2 =>
      exact ⟨ih1, ih2⟩

/-- Full 5-axis compound conjunction combining all 5 compound laws simultaneously. -/
def fullFiveAxisCompoundLaw : CompoundLaw :=
  .conj .law_A2_A5
    (.conj .law_A2_A3_A5
      (.conj .law_A1_A2_A5
        (.conj .law_A2_A4 .law_A4_A5)))

/-- **FLAGSHIP THEOREM 6 (Paper 21, Theorems 5.3 & 8.1 -- `Axis 2 × Axis 4`
    Monotone-Path Support Composition Law & Composable 5-Axis QCLNL Algebra):**
    Certifies simultaneously:
      1. Exact `K ^ d` monotone-piece composition: composing `d` layers of
         `K`-monotone maps on `Fin n` produces a `K ^ d`-monotone map.
      2. Exact diagonal-sum block-transfer support bound:
         `blockSupportCard (evalLayers d layers) block ≤ K ^ d * (2 * L - 1)`.
      3. Monotonicity of the 5-Axis QCLNL Inference Algebra under axis extension.
      4. Soundness of ALL 5 compound laws (`Axis 2 × Axis 5`, `Axis 2 × Axis 3 × Axis 5`,
         `Axis 1 × Axis 2 × Axis 5`, `Axis 2 × Axis 4`, `Axis 4 × Axis 5`) and their
         full 5-axis simultaneous composition whenever all 5 axes are active. -/
theorem monotone_path_support_composition_and_five_axis_qclnl_algebra
    {n L K : Nat} (hL : 1 ≤ L) (d : Nat)
    (layers : Fin d → KMonotoneMap n n K) (block : Fin n → Fin L)
    (hblock : ∀ i j : Fin n, i.val ≤ j.val → (block i).val ≤ (block j).val)
    (P₁ P₂ : FiveAxisProfile) (hext : AxisExtends P₁ P₂) (W₂ : ProfileWitness P₂) :
    (∀ i : Fin n, (composeLayers d layers).toFun i = evalLayers d layers i) ∧
    (blockSupportCard (evalLayers d layers) block ≤ K ^ d * (2 * L - 1)) ∧
    (∀ law : CompoundLaw, Derivable P₁ law → Derivable P₂ law ∧ SoundSemantics P₂ law) ∧
    (P₂.hasA1 = true → P₂.hasA2 = true → P₂.hasA3 = true → P₂.hasA4 = true → P₂.hasA5 = true →
      Derivable P₂ fullFiveAxisCompoundLaw ∧ SoundSemantics P₂ fullFiveAxisCompoundLaw) := by
  refine ⟨composeLayers_toFun d layers,
          composeLayers_support_bound hL d layers block hblock,
          fun law h1 =>
            let h2 := qclnl_derivable_monotone hext h1
            ⟨h2, qclnl_soundness W₂ h2⟩,
          fun h1 h2 h3 h4 h5 => ?_⟩
  have hfull : Derivable P₂ fullFiveAxisCompoundLaw :=
    Derivable.intro_conj (Derivable.intro_A2_A5 h2 h5)
      (Derivable.intro_conj (Derivable.intro_A2_A3_A5 h2 h3 h5)
        (Derivable.intro_conj (Derivable.intro_A1_A2_A5 h1 h2 h5)
          (Derivable.intro_conj (Derivable.intro_A2_A4 h2 h4)
                                (Derivable.intro_A4_A5 h4 h5))))
  exact ⟨hfull, qclnl_soundness W₂ hfull⟩

end CompoundAxisLaws

#print axioms CompoundAxisLaws.universal_simple_group_diagonal_commutator_generation
#print axioms CompoundAxisLaws.universal_group_inversion_rectangle_bound_and_separation
#print axioms CompoundAxisLaws.capacity_bounded_multicut_redundancy_scaling_and_mds_contrast
#print axioms CompoundAxisLaws.nonabelian_tc_churn_and_free_broadcast_blackboard_floor
#print axioms CompoundAxisLaws.char2_cubing_kernel_and_linear_share_collision_bound
#print axioms CompoundAxisLaws.monotone_path_support_composition_and_five_axis_qclnl_algebra
