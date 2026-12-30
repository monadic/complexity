/-
  ConstructiveHolonomyAndSubTwoFifths.lean
  ========================================
  Pure Lean 4.37.1 (zero Mathlib, zero `import`s, zero `sorry`, zero `admit`,
  zero `axiom`, zero `unsafe`, zero `partial`, zero `opaque`, zero `native_decide`,
  standard Lean axioms only!) formal mechanization of the core algebraic,
  combinatorial, and LP-dual kernels of Papers 13 and 14:

  SCOPE STATEMENT:
    This module mechanizes the exact finite, algebraic, group-theoretic,
    combinatorial, graph-theoretic, and telescoping LP-dual kernels underlying
    Paper 13 (Theorems 5.1, 6.1, 6.2; Proposition 2.4) and Paper 14 (Theorems
    4.2, 4.3; Lemma 4.5). It does NOT claim to mechanize
    asymptotic Turing-machine / `DSPACE` complexity classes, analytic Peter-Weyl
    representation bounds, or `FL` topological drawing reductions.

  SIX PARAMETRIC FLAGSHIP THEOREMS:
    1. `holonomy_gauge_invariance_and_flat_iff_section` (Paper 13, Thm. 5.1):
       For any `Bool`-valued signed cocycle `Y : X → Y → Bool` (representing `{±1}`
       under `xor`) and any 0-cochain gauge potentials `(α, β)`:
       (a) strict gauge invariance of both 4-cycle holonomy `hol4` and arbitrary
           closed bipartite walk holonomy `walkHol`;
       (b) constructive flatness ↔ 1-bit local section equivalence on every
           nonempty complete bipartite fiber `U × V`;
       (c) exact flatness ↔ 1-bit local section equivalence on every connected
           bipartite graph component `(X, Y, E)`;
       (d) explicit flat foliation sections on any functionally coupled fiber.
    2. `joint_oracle_one_bit_summary_flatness_and_orbit_transport` (Paper 13, Prop. 2.4 / Thm. 6.1):
       For any group `G`, any cocycle `ω : αA → αB → G`, and any readout `b : G → Bool`:
       (a) exact 1-bit local sections and zero 4-cycle holonomy on BOTH fibers
           `s ∈ {false, true}` of the 1-bit joint oracle summary
           `M₀ := b(P₁) ⊕ b(Q₁) ⊕ b(ω(A, B))`;
       (b) exact holonomy pullback and flatness transport under arbitrary local
           page re-encodings `(σX, σY)` and summary post-processing `ψ`;
       (c) exact abelian-blindness: every group homomorphism `φ : G → H` into any
           abelian group `H` maps every commutator `[a, b]` and every finite
           commutator product `∏ [A_t, B_t]` to `1_H` (and collapses every perfect
           group identically to `1_H`).
    3. `separating_index_commutator_identity_all_groups` (Paper 13, Thm. 6.2):
       For ANY group `G`, ANY `r ≥ 2`, ANY permutation `σ` of `Fin r`, and ANY
       prescribed parent products `A, B ∈ G`, with separating index
       `β(σ) := if σ(r-1) = r-1 then 0 else σ(r-1)`:
       (a) exact preservation of both parent products `∏ x_i = A` and `∏ y_j = B`;
       (b) Case 1 (`σ(r-1) = r-1`): `h(x₀, z) = x₀ z x₀⁻¹ A z⁻¹ B`, and BOTH the
           Page-1 right difference and Page-2 cancelled difference equal `[x₀, z]`;
       (c) Case 2 (`σ(r-1) = β < r-1`): `h(x₀, B z⁻¹) = x₀ z x₀⁻¹ (A B) z⁻¹`, and
           BOTH differences equal `[x₀, z]`.
    4. `k_level_telescoping_dual_conservation` (Paper 14, Thm. 4.2):
       For ANY nesting depth `k ≥ 1` and ANY rational separator exponent
       `γ = p / q ∈ (0, 1)` (`0 < p < q`): exact scaled dual weights achieving
       identical cancellation of all intermediate scales `s_1, ..., s_k` and bank
       widths `B_1, ..., B_k`, exact exponent ratios `2γ/(2+γ)` on `T` and
       `γ/(2+γ)` on `ℓ` (specializing to `2/5` and `1/5` at `p = 1, q = 2`),
       exact `k`-independent bound `∑ j · w_j < W_1 / γ`, and full multiplicative
       space-conservation bound `T^{2p} · ℓ^p ≤ S^{2q+p}` (plus `k`-independent
       `c₁` constant factor bound).
    5. `hamiltonian_acyclic_region_iff_interval` (Paper 14, Thm. 4.3):
       For ANY finite DAG on `Fin T` containing the Hamiltonian directed path
       `0 → 1 → ... → T - 1` and ANY region partition `π : Fin T → Fin m`:
       the quotient region graph is acyclic iff every fiber is convex iff every
       nonempty fiber is an explicit contiguous interval `[a, b] ⊆ Fin T`.
    6. `blocker_graph_greedy_sweep_pathwidth` (Paper 14, Lemma 4.5):
       For ANY `h ≥ 1`, ANY layer widths `w : Fin h → Nat`, and ANY proper
       `h`-level planar (non-crossing) graph `H`: the computable Blocker-Graph
       greedy sweep has zero 2-cycles, always finds an active unblocked sink,
       terminates in exactly `N = ∑ w_t` steps covering all `N` vertices, yields a
       valid path decomposition (vertex coverage, edge coverage, vertex-interval
       contiguity, duplicate-free bags) of bag size `≤ h` (`pw(H) ≤ h - 1`), and
       gives a balanced frontier separator at `r = N / 2` with both strict sides
       `≤ N / 2` and zero left-to-right crossing edges.
-/

namespace ConstructiveHolonomyAndSubTwoFifths

-- ============================================================================
-- Section 1: Boolean / Z/2Z Holonomy, Gauge Invariance, and Bipartite Sections
--            (Paper 13, Theorem 5.1)
-- ============================================================================

section HolonomyZ2

/-- `Bool` `xor` algebra helpers (representing `{±1} ≅ ℤ/2ℤ`). -/
theorem xor_comm (a b : Bool) : xor a b = xor b a := by cases a <;> cases b <;> rfl
theorem xor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem xor_self (a : Bool) : xor a a = false := by cases a <;> rfl
theorem xor_false (a : Bool) : xor a false = a := by cases a <;> rfl
theorem false_xor (a : Bool) : xor false a = a := by cases a <;> rfl
theorem xor_eq_false_iff (a b : Bool) : xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide
theorem xor_cancel_left (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl
theorem xor_cancel_right (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

/-- 4-cycle holonomy of a `Bool`-valued signed bipartite 1-cochain `C : X → Y → Bool`. -/
def hol4 {X : Type u} {Y : Type v} (C : X → Y → Bool) (x x' : X) (y y' : Y) : Bool :=
  xor (xor (C x y) (C x' y)) (xor (C x' y') (C x y'))

/-- 0-cochain gauge twist `C(x, y) ↦ C(x, y) ⊕ α(x) ⊕ β(y)`. -/
def gaugeTwist {X : Type u} {Y : Type v}
    (C : X → Y → Bool) (α : X → Bool) (β : Y → Bool) (x : X) (y : Y) : Bool :=
  xor (C x y) (xor (α x) (β y))

/-- Exact 4-cycle gauge invariance under arbitrary 0-cochain potentials `(α, β)`. -/
theorem hol4_gauge_invariant {X : Type u} {Y : Type v}
    (C : X → Y → Bool) (α : X → Bool) (β : Y → Bool) (x x' : X) (y y' : Y) :
    hol4 (gaugeTwist C α β) x x' y y' = hol4 C x x' y y' := by
  unfold hol4 gaugeTwist
  cases C x y <;> cases C x' y <;> cases C x' y' <;> cases C x y' <;>
    cases α x <;> cases α x' <;> cases β y <;> cases β y' <;> rfl

/-- Even-length bipartite walks from `x : X` to `x' : X` along edges `E : X → Y → Prop`. -/
inductive BipWalk {X : Type u} {Y : Type v} (E : X → Y → Prop) : X → X → Type (max u v) where
  | nil (x : X) : BipWalk E x x
  | step {x x' x'' : X} (y : Y) (h1 : E x y) (h2 : E x' y) (w : BipWalk E x' x'') :
      BipWalk E x x''

/-- Concatenation of bipartite walks. -/
def BipWalk.append {X : Type u} {Y : Type v} {E : X → Y → Prop} {x x' x'' : X} :
    BipWalk E x x' → BipWalk E x' x'' → BipWalk E x x''
  | .nil _, w2 => w2
  | .step y h1 h2 w1, w2 => .step y h1 h2 (w1.append w2)

/-- Reversal of a bipartite walk. -/
def BipWalk.reverse {X : Type u} {Y : Type v} {E : X → Y → Prop} {x x' : X} :
    BipWalk E x x' → BipWalk E x' x
  | .nil x => .nil x
  | .step y h1 h2 w => w.reverse.append (.step y h2 h1 (.nil _))

/-- Holonomy accumulated along a bipartite walk. -/
def walkHol {X : Type u} {Y : Type v} {E : X → Y → Prop} (C : X → Y → Bool) :
    {x x' : X} → BipWalk E x x' → Bool
  | _, _, .nil _ => false
  | x, _, .step (x' := x') y _ _ w => xor (xor (C x y) (C x' y)) (walkHol C w)

theorem walkHol_append {X : Type u} {Y : Type v} {E : X → Y → Prop} (C : X → Y → Bool)
    {x x' x'' : X} (w1 : BipWalk E x x') (w2 : BipWalk E x' x'') :
    walkHol C (w1.append w2) = xor (walkHol C w1) (walkHol C w2) := by
  induction w1 with
  | nil _ => simp [BipWalk.append, walkHol]
  | step y h1 h2 w1 ih =>
    simp only [BipWalk.append, walkHol, ih, xor_assoc]

theorem walkHol_reverse {X : Type u} {Y : Type v} {E : X → Y → Prop} (C : X → Y → Bool)
    {x x' : X} (w : BipWalk E x x') :
    walkHol C w.reverse = walkHol C w := by
  induction w with
  | nil _ => rfl
  | step y h1 h2 w ih =>
    simp only [BipWalk.reverse, walkHol_append, walkHol, ih, xor_false]
    rw [xor_comm (walkHol C w), xor_comm (C _ y)]

/-- Open-walk gauge transformation law: only the endpoint potentials `α(x) ⊕ α(x')` survive. -/
theorem walkHol_gauge_open {X : Type u} {Y : Type v} {E : X → Y → Prop}
    (C : X → Y → Bool) (α : X → Bool) (β : Y → Bool)
    {x x' : X} (w : BipWalk E x x') :
    walkHol (gaugeTwist C α β) w = xor (xor (α x) (α x')) (walkHol C w) := by
  induction w with
  | nil x =>
    simp [walkHol]
  | @step a b c y _ _ w ih =>
    simp only [walkHol, ih, gaugeTwist]
    cases C a y <;> cases C b y <;> cases α a <;> cases α b <;> cases α c <;>
      cases β y <;> cases walkHol C w <;> rfl

/-- Closed-walk gauge invariance: for every closed bipartite walk `w`, holonomy is strictly invariant. -/
theorem walkHol_gauge_invariant {X : Type u} {Y : Type v} {E : X → Y → Prop}
    (C : X → Y → Bool) (α : X → Bool) (β : Y → Bool)
    {x : X} (w : BipWalk E x x) :
    walkHol (gaugeTwist C α β) w = walkHol C w := by
  rw [walkHol_gauge_open, xor_self, false_xor]

/-- Constructive flatness ↔ exact 1-bit local sections on any nonempty complete bipartite fiber `U × V`. -/
theorem flat_iff_section_complete {U : Type u} {V : Type v}
    (C : U → V → Bool) (u0 : U) (v0 : V) :
    (∀ u u' v v', hol4 C u u' v v' = false) ↔
    (∃ (α : U → Bool) (β : V → Bool), ∀ u v, C u v = xor (α u) (β v)) := by
  constructor
  · intro hflat
    refine ⟨fun u => C u v0, fun v => xor (C u0 v) (C u0 v0), fun u v => ?_⟩
    have h := hflat u u0 v0 v
    unfold hol4 at h
    cases hu : C u v0 <;> cases hu0 : C u0 v0 <;> cases hv0 : C u0 v <;> cases huv : C u v <;>
      simp [hu, hu0, hv0, huv] at h ⊢
  · rintro ⟨α, β, hsec⟩ u u' v v'
    unfold hol4
    rw [hsec u v, hsec u' v, hsec u' v', hsec u v']
    cases α u <;> cases α u' <;> cases β v <;> cases β v' <;> rfl

/-- Exact cohomology equivalence on any connected bipartite graph component `(X, Y, E)`:
    every closed walk has trivial holonomy iff `C|_E` admits exact 1-bit local sections `(α, β)`. -/
theorem flat_iff_section_bipartite {X : Type u} {Y : Type v}
    (E : X → Y → Prop) (C : X → Y → Bool) (x0 : X)
    (hconn : ∀ x : X, Nonempty (BipWalk E x0 x)) :
    (∀ (x : X) (w : BipWalk E x x), walkHol C w = false) ↔
    (∃ (α : X → Bool) (β : Y → Bool), ∀ x y, E x y → C x y = xor (α x) (β y)) := by
  constructor
  · intro hflat
    let pickWalk : (x : X) → BipWalk E x0 x := fun x => Classical.choice (hconn x)
    let α : X → Bool := fun x => walkHol C (pickWalk x)
    have hpath_indep : ∀ (x : X) (w : BipWalk E x0 x), walkHol C w = α x := by
      intro x w
      have hcl := hflat x0 (w.append (pickWalk x).reverse)
      rw [walkHol_append, walkHol_reverse] at hcl
      exact (xor_eq_false_iff _ _).mp hcl
    let β : Y → Bool := fun y =>
      @dite Bool (∃ x : X, E x y) (Classical.propDecidable _)
        (fun h => xor (α (Classical.choose h)) (C (Classical.choose h) y))
        (fun _ => false)
    refine ⟨α, β, fun x y hxy => ?_⟩
    have hex : ∃ x' : X, E x' y := ⟨x, hxy⟩
    have hβ : β y = xor (α (Classical.choose hex)) (C (Classical.choose hex) y) := by
      simp [β, hex]
    let x' := Classical.choose hex
    have hx'y : E x' y := Classical.choose_spec hex
    have hstep : walkHol C ((pickWalk x').append (.step y hx'y hxy (.nil x))) = α x :=
      hpath_indep x _
    rw [walkHol_append, walkHol, walkHol, xor_false] at hstep
    rw [hβ]
    change C x y = xor (α x) (xor (α x') (C x' y))
    change xor (α x') (xor (C x' y) (C x y)) = α x at hstep
    cases ha : α x <;> cases ha' : α x' <;> cases hc : C x y <;> cases hc' : C x' y <;>
      simp [ha, ha', hc, hc'] at hstep ⊢
  · rintro ⟨α, β, hsec⟩ x w
    have hzero : ∀ {a b : X} (w' : BipWalk E a b), walkHol C w' = xor (α a) (α b) := by
      intro a b w'
      induction w' with
      | nil u => simp [walkHol]
      | @step u v z y h1 h2 rest ih =>
        simp only [walkHol, hsec u y h1, hsec v y h2, ih]
        cases α u <;> cases α v <;> cases α z <;> cases β y <;> rfl
    rw [hzero w, xor_self]

/-- Explicit flat foliation local sections whenever `B` is determined from `(A, h)` on fiber `h`. -/
theorem flat_foliation_explicit_section
    {αA αB αH : Type _} (φ : αA → αB → Bool) (invF : αA → αH → αB) (h : αH) :
    let Y : (Bool × αA) → (Bool × αB) → Bool :=
      fun x y => xor x.1 (xor y.1 (φ x.2 y.2))
    let α : (Bool × αA) → Bool := fun x => xor x.1 (φ x.2 (invF x.2 h))
    let β : (Bool × αB) → Bool := fun y => y.1
    (∀ x y, y.2 = invF x.2 h → Y x y = xor (α x) (β y)) ∧
    (∀ x x' y y',
      y.2 = invF x.2 h → y.2 = invF x'.2 h →
      y'.2 = invF x'.2 h → y'.2 = invF x.2 h →
      hol4 Y x x' y y' = false) := by
  have hsec : ∀ (x : Bool × αA) (y : Bool × αB), y.2 = invF x.2 h →
      xor x.1 (xor y.1 (φ x.2 y.2)) = xor (xor x.1 (φ x.2 (invF x.2 h))) y.1 := by
    intro x y hrel
    rw [hrel]
    cases x.1 <;> cases y.1 <;> cases φ x.2 (invF x.2 h) <;> rfl
  refine ⟨hsec, fun x x' y y' h1 h2 h3 h4 => ?_⟩
  unfold hol4
  dsimp only
  rw [hsec x y h1, hsec x' y h2, hsec x' y' h3, hsec x y' h4]
  cases (xor x.1 (φ x.2 (invF x.2 h))) <;> cases (xor x'.1 (φ x'.2 (invF x'.2 h))) <;>
    cases y.1 <;> cases y'.1 <;> rfl

/-- **Flagship Theorem 1 (`holonomy_gauge_invariance_and_flat_iff_section` -- Paper 13, Thm. 5.1):**
    Complete parametric mechanization of the algebraic holonomy kernel:
    (1) Strict 0-cochain gauge invariance of 4-cycle holonomy `hol4` for all `C, α, β`;
    (2) Strict 0-cochain gauge invariance of arbitrary closed bipartite walk holonomy `walkHol`;
    (3) Constructive equivalence `hol4 ≡ false ↔ ∃ 1-bit local sections (α, β)` on every
        nonempty complete bipartite fiber `U × V`;
    (4) Exact equivalence `walkHol ≡ false ↔ ∃ 1-bit local sections (α, β)` on every
        connected bipartite graph component `(X, Y, E)`;
    (5) Explicit flat-foliation 1-bit local sections and zero 4-cycle holonomy whenever `B` is
        functionally determined from `(A, h)` (covering all `GL_m(F_2)` flat foliations `H_L`). -/
theorem holonomy_gauge_invariance_and_flat_iff_section :
    (∀ {X : Type u} {Y : Type v} (C : X → Y → Bool) (α : X → Bool) (β : Y → Bool)
        (x x' : X) (y y' : Y),
      hol4 (gaugeTwist C α β) x x' y y' = hol4 C x x' y y') ∧
    (∀ {X : Type u} {Y : Type v} {E : X → Y → Prop}
        (C : X → Y → Bool) (α : X → Bool) (β : Y → Bool) {x : X} (w : BipWalk E x x),
      walkHol (gaugeTwist C α β) w = walkHol C w) ∧
    (∀ {U : Type u} {V : Type v} (C : U → V → Bool) (_u0 : U) (_v0 : V),
      (∀ u u' v v', hol4 C u u' v v' = false) ↔
      (∃ (α : U → Bool) (β : V → Bool), ∀ u v, C u v = xor (α u) (β v))) ∧
    (∀ {X : Type u} {Y : Type v} (E : X → Y → Prop) (C : X → Y → Bool) (x0 : X),
      (∀ x : X, Nonempty (BipWalk E x0 x)) →
      ((∀ (x : X) (w : BipWalk E x x), walkHol C w = false) ↔
       (∃ (α : X → Bool) (β : Y → Bool), ∀ x y, E x y → C x y = xor (α x) (β y)))) ∧
    (∀ {αA αB αH : Type _} (φ : αA → αB → Bool) (invF : αA → αH → αB) (h : αH),
      let Y : (Bool × αA) → (Bool × αB) → Bool :=
        fun x y => xor x.1 (xor y.1 (φ x.2 y.2))
      let α : (Bool × αA) → Bool := fun x => xor x.1 (φ x.2 (invF x.2 h))
      let β : (Bool × αB) → Bool := fun y => y.1
      (∀ x y, y.2 = invF x.2 h → Y x y = xor (α x) (β y)) ∧
      (∀ x x' y y',
        y.2 = invF x.2 h → y.2 = invF x'.2 h →
        y'.2 = invF x'.2 h → y'.2 = invF x.2 h →
        hol4 Y x x' y y' = false)) :=
  ⟨fun C α β x x' y y' => hol4_gauge_invariant C α β x x' y y',
   fun {_ _ _} C α β {_} w => walkHol_gauge_invariant C α β w,
   fun C u0 v0 => flat_iff_section_complete C u0 v0,
   fun E C x0 hconn => flat_iff_section_bipartite E C x0 hconn,
   fun φ invF h => flat_foliation_explicit_section φ invF h⟩

end HolonomyZ2

-- ============================================================================
-- Section 2: Pure-Core Groups, Homomorphisms, Abelian Blindness, and the
--            1-Bit Joint-Oracle Summary Kernel (Paper 13, Prop. 2.4 & Thm. 6.1)
-- ============================================================================

section GroupTheoryAndHolonomyGauge

/-- Pure-core group structure (zero Mathlib). -/
structure Grp (α : Type u) where
  mul       : α → α → α
  one       : α
  inv       : α → α
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul   : ∀ a, mul one a = a
  mul_one   : ∀ a, mul a one = a
  mul_inv   : ∀ a, mul a (inv a) = one
  inv_mul   : ∀ a, mul (inv a) a = one

namespace Grp

theorem mul_left_cancel {G : Grp α} {a b c : α} (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

theorem mul_right_cancel {G : Grp α} {a b c : α} (h : G.mul b a = G.mul c a) : b = c := by
  have h1 := congrArg (fun x => G.mul x (G.inv a)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h1
  exact h1

theorem inv_unique {G : Grp α} {a b : α} (h : G.mul a b = G.one) : b = G.inv a := by
  apply mul_left_cancel (G := G) (a := a)
  rw [h, G.mul_inv]

theorem inv_one (G : Grp α) : G.inv G.one = G.one :=
  (inv_unique (G := G) (G.one_mul G.one)).symm

theorem inv_inv (G : Grp α) (a : α) : G.inv (G.inv a) = a :=
  (inv_unique (G := G) (G.inv_mul a)).symm

theorem inv_mul_rev (G : Grp α) (a b : α) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  symm
  apply inv_unique (G := G)
  rw [G.mul_assoc, ← G.mul_assoc b, G.mul_inv, G.one_mul, G.mul_inv]

theorem mul_inv_cancel_right (G : Grp α) (a b : α) : G.mul (G.mul a b) (G.inv b) = a := by
  rw [G.mul_assoc, G.mul_inv, G.mul_one]

theorem inv_mul_cancel_right (G : Grp α) (a b : α) : G.mul (G.mul a (G.inv b)) b = a := by
  rw [G.mul_assoc, G.inv_mul, G.mul_one]

theorem mul_inv_cancel_left (G : Grp α) (a b : α) : G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

theorem inv_mul_cancel_left (G : Grp α) (a b : α) : G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

/-- Group commutator `[a, b] := a b a⁻¹ b⁻¹`. -/
def comm (G : Grp α) (a b : α) : α :=
  G.mul (G.mul (G.mul a b) (G.inv a)) (G.inv b)

/-- Left-to-right product of a list of group elements. -/
def prodList (G : Grp α) : List α → α
  | [] => G.one
  | a :: l => G.mul a (prodList G l)

/-- Product of commutators `∏ [a_t, b_t]` over a list of pairs `(a_t, b_t)`. -/
def commProd (G : Grp α) (pairs : List (α × α)) : α :=
  prodList G (pairs.map (fun p => comm G p.1 p.2))

/-- Abelian predicate on a group `H`. -/
def IsAbelian (H : Grp β) : Prop :=
  ∀ x y : β, H.mul x y = H.mul y x

/-- Perfect group predicate: every element is a finite product of commutators (`[G, G] = G`). -/
def IsPerfect (G : Grp α) : Prop :=
  ∀ g : α, ∃ pairs : List (α × α), commProd G pairs = g

end Grp

/-- Group homomorphism `φ : G → H`. -/
structure GrpHom {α : Type u} {β : Type v} (G : Grp α) (H : Grp β) where
  toFun   : α → β
  map_mul : ∀ a b, toFun (G.mul a b) = H.mul (toFun a) (toFun b)

namespace GrpHom

theorem map_one {G : Grp α} {H : Grp β} (φ : GrpHom G H) : φ.toFun G.one = H.one := by
  have h : H.mul (φ.toFun G.one) (φ.toFun G.one) = H.mul (φ.toFun G.one) H.one := by
    rw [← φ.map_mul, G.one_mul, H.mul_one]
  exact Grp.mul_left_cancel h

theorem map_inv {G : Grp α} {H : Grp β} (φ : GrpHom G H) (a : α) :
    φ.toFun (G.inv a) = H.inv (φ.toFun a) := by
  apply Grp.inv_unique (G := H)
  rw [← φ.map_mul, G.mul_inv, φ.map_one]

theorem map_prodList {G : Grp α} {H : Grp β} (φ : GrpHom G H) (l : List α) :
    φ.toFun (G.prodList l) = H.prodList (l.map φ.toFun) := by
  induction l with
  | nil => exact φ.map_one
  | cons a rest ih => simp [Grp.prodList, φ.map_mul, ih]

/-- Every homomorphism into an abelian group annihilates every commutator `[a, b]`. -/
theorem map_comm_eq_one_of_abelian {G : Grp α} {H : Grp β} (hab : H.IsAbelian)
    (φ : GrpHom G H) (a b : α) :
    φ.toFun (G.comm a b) = H.one := by
  unfold Grp.comm
  rw [φ.map_mul, φ.map_mul, φ.map_mul, φ.map_inv, φ.map_inv]
  rw [hab (φ.toFun a) (φ.toFun b), H.mul_assoc (φ.toFun b), H.mul_inv, H.mul_one, H.mul_inv]

/-- Every homomorphism into an abelian group annihilates every product of commutators `∏ [A_t, B_t]`. -/
theorem map_commProd_eq_one_of_abelian {G : Grp α} {H : Grp β} (hab : H.IsAbelian)
    (φ : GrpHom G H) (pairs : List (α × α)) :
    φ.toFun (G.commProd pairs) = H.one := by
  induction pairs with
  | nil => exact φ.map_one
  | cons p rest ih =>
    simp only [Grp.commProd, List.map_cons, Grp.prodList] at ih ⊢
    rw [φ.map_mul, map_comm_eq_one_of_abelian hab φ p.1 p.2, ih, H.one_mul]

/-- Every homomorphism from a perfect group (`[G, G] = G`, such as `A_5`) into ANY abelian
    group is identically trivial (`φ ≡ 1_H`). -/
theorem map_eq_one_of_perfect_to_abelian {G : Grp α} {H : Grp β}
    (hperf : G.IsPerfect) (hab : H.IsAbelian) (φ : GrpHom G H) (g : α) :
    φ.toFun g = H.one := by
  obtain ⟨pairs, hEq⟩ := hperf g
  rw [← hEq]
  exact map_commProd_eq_one_of_abelian hab φ pairs

end GrpHom

/-- Verdict 1-cochain `Y(x1, P1, A; y1, Q1, B) := x1 ⊕ y1 ⊕ b(ω(A, B))`. -/
def jointOracleVerdict {G αA αB : Type _} (ω : αA → αB → G) (b : G → Bool)
    (x : Bool × G × αA) (y : Bool × G × αB) : Bool :=
  xor x.1 (xor y.1 (b (ω x.2.2 y.2.2)))

/-- 1-bit joint-oracle summary `M₀ := b(P₁) ⊕ b(Q₁) ⊕ b(ω(A, B))` (Paper 13, Prop. 2.4 negative control). -/
def jointOracleSummary {G αA αB : Type _} (ω : αA → αB → G) (b : G → Bool)
    (x : Bool × G × αA) (y : Bool × G × αB) : Bool :=
  xor (b x.2.1) (xor (b y.2.1) (b (ω x.2.2 y.2.2)))

/-- Explicit 1-bit local section on both fibers `s ∈ {false, true}` of `M₀`. -/
theorem jointOracleSummary_exact_sections {G αA αB : Type _} (ω : αA → αB → G) (b : G → Bool)
    (s : Bool) :
    let α : Bool × G × αA → Bool := fun x => xor x.1 (xor (b x.2.1) s)
    let β : Bool × G × αB → Bool := fun y => xor y.1 (b y.2.1)
    (∀ x y, jointOracleSummary ω b x y = s →
      jointOracleVerdict ω b x y = xor (α x) (β y)) ∧
    (∀ x x' y y',
      jointOracleSummary ω b x y = s →
      jointOracleSummary ω b x' y = s →
      jointOracleSummary ω b x' y' = s →
      jointOracleSummary ω b x y' = s →
      hol4 (jointOracleVerdict ω b) x x' y y' = false) := by
  have hsec : ∀ x y, jointOracleSummary ω b x y = s →
      jointOracleVerdict ω b x y = xor (xor x.1 (xor (b x.2.1) s)) (xor y.1 (b y.2.1)) := by
    intro x y hs
    unfold jointOracleVerdict
    unfold jointOracleSummary at hs
    rw [← hs]
    cases x.1 <;> cases y.1 <;> cases b x.2.1 <;> cases b y.2.1 <;> cases b (ω x.2.2 y.2.2) <;> rfl
  refine ⟨hsec, fun x x' y y' h1 h2 h3 h4 => ?_⟩
  unfold hol4
  rw [hsec x y h1, hsec x' y h2, hsec x' y' h3, hsec x y' h4]
  cases (xor x.1 (xor (b x.2.1) s)) <;> cases (xor x'.1 (xor (b x'.2.1) s)) <;>
    cases (xor y.1 (b y.2.1)) <;> cases (xor y'.1 (b y'.2.1)) <;> rfl

/-- Orbit-transport pullback: local page re-encodings `(σX, σY)` preserve 4-cycle holonomy
    verbatim, and any section on a post-processed summary `ψ ∘ M` pulls back to `(X, Y, M)`. -/
theorem orbit_transport_holonomy_and_sections
    {X X' Y Y' S S' : Type _} (C : X → Y → Bool) (M : X → Y → S)
    (σX : X' → X) (σY : Y' → Y) (ψ : S → S') :
    (∀ x1 x2 y1 y2,
      hol4 (fun x' y' => C (σX x') (σY y')) x1 x2 y1 y2 =
      hol4 C (σX x1) (σX x2) (σY y1) (σY y2)) ∧
    (∀ (α' : S' → X' → Bool) (β' : S' → Y' → Bool),
      (∀ x' y', C (σX x') (σY y') = xor (α' (ψ (M (σX x') (σY y'))) x')
                                        (β' (ψ (M (σX x') (σY y'))) y')) →
      ∀ (invX : X → X') (invY : Y → Y'),
        (∀ x, σX (invX x) = x) → (∀ y, σY (invY y) = y) →
        ∃ (α : S → X → Bool) (β : S → Y → Bool),
          ∀ x y, C x y = xor (α (M x y) x) (β (M x y) y)) := by
  refine ⟨fun _ _ _ _ => rfl, fun α' β' hsec invX invY hX hY => ?_⟩
  refine ⟨fun s x => α' (ψ s) (invX x), fun s y => β' (ψ s) (invY y), fun x y => ?_⟩
  have h := hsec (invX x) (invY y)
  rw [hX x, hY y] at h
  exact h

/-- **Flagship Theorem 2 (`joint_oracle_one_bit_summary_flatness_and_orbit_transport` -- Paper 13, Prop. 2.4 & Thm. 6.1):**
    (1) On `Y(x1, P1, A; y1, Q1, B) = x1 ⊕ y1 ⊕ b(ω(A, B))`, the 1-bit joint summary
        `M₀ = b(P1) ⊕ b(Q1) ⊕ b(ω(A, B))` admits exact 1-bit local sections and zero
        4-cycle holonomy on BOTH fibers `s = false` and `s = true`;
    (2) Exact holonomy pullback & section pullback across arbitrary local page re-encodings
        `(σX, σY)` and summary post-processings `ψ`;
    (3) Exact abelian-blindness: EVERY group homomorphism `φ : G → H` into ANY abelian group `H`
        maps every commutator `[a, b]` and every commutator product `∏ [A_t, B_t]` to `1_H`
        (and maps every element of any perfect group `G` to `1_H`). -/
theorem joint_oracle_one_bit_summary_flatness_and_orbit_transport :
    (∀ {G αA αB : Type _} (ω : αA → αB → G) (b : G → Bool) (s : Bool),
      ∃ (α : Bool × G × αA → Bool) (β : Bool × G × αB → Bool),
        (∀ x y, jointOracleSummary ω b x y = s →
          jointOracleVerdict ω b x y = xor (α x) (β y)) ∧
        (∀ x x' y y',
          jointOracleSummary ω b x y = s →
          jointOracleSummary ω b x' y = s →
          jointOracleSummary ω b x' y' = s →
          jointOracleSummary ω b x y' = s →
          hol4 (jointOracleVerdict ω b) x x' y y' = false)) ∧
    (∀ {X X' Y Y' S S' : Type _} (C : X → Y → Bool) (M : X → Y → S)
        (σX : X' → X) (σY : Y' → Y) (ψ : S → S'),
      (∀ x1 x2 y1 y2,
        hol4 (fun x' y' => C (σX x') (σY y')) x1 x2 y1 y2 =
        hol4 C (σX x1) (σX x2) (σY y1) (σY y2)) ∧
      (∀ (α' : S' → X' → Bool) (β' : S' → Y' → Bool),
        (∀ x' y', C (σX x') (σY y') = xor (α' (ψ (M (σX x') (σY y'))) x')
                                          (β' (ψ (M (σX x') (σY y'))) y')) →
        ∀ (invX : X → X') (invY : Y → Y'),
          (∀ x, σX (invX x) = x) → (∀ y, σY (invY y) = y) →
          ∃ (α : S → X → Bool) (β : S → Y → Bool),
            ∀ x y, C x y = xor (α (M x y) x) (β (M x y) y))) ∧
    (∀ {α β : Type _} (G : Grp α) (H : Grp β), H.IsAbelian → ∀ (φ : GrpHom G H),
      (∀ a b, φ.toFun (G.comm a b) = H.one) ∧
      (∀ pairs, φ.toFun (G.commProd pairs) = H.one) ∧
      (G.IsPerfect → ∀ g, φ.toFun g = H.one)) :=
  ⟨fun ω b s =>
      ⟨fun x => xor x.1 (xor (b x.2.1) s),
       fun y => xor y.1 (b y.2.1),
       jointOracleSummary_exact_sections ω b s⟩,
   fun C M σX σY ψ => orbit_transport_holonomy_and_sections C M σX σY ψ,
   fun _ _ hab φ =>
      ⟨fun a b => φ.map_comm_eq_one_of_abelian hab a b,
       fun pairs => φ.map_commProd_eq_one_of_abelian hab pairs,
       fun hperf g => φ.map_eq_one_of_perfect_to_abelian hperf hab g⟩⟩

end GroupTheoryAndHolonomyGauge

-- ============================================================================
-- Section 3: Separating-Index Commutator Identity for ALL Groups, ALL `r ≥ 2`,
--            ALL Permutations `σ ∈ S_r`, and ALL Parent Totals `(A, B)`
--            (Paper 13, Theorem 6.2)
-- ============================================================================

section SeparatingIndexCommutator

/-- Explicit permutation (bijection) of `Fin r`. -/
structure Perm (r : Nat) where
  toFun     : Fin r → Fin r
  invFun    : Fin r → Fin r
  left_inv  : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

theorem Perm.injective {r : Nat} (σ : Perm r) {i j : Fin r} (h : σ.toFun i = σ.toFun j) :
    i = j := by
  have := congrArg σ.invFun h
  rwa [σ.left_inv, σ.left_inv] at this

/-- Left-to-right product `f 0 * f 1 * ... * f (m - 1)` for `m ≤ n`. -/
def finProdPrefix {α : Type u} (G : Grp α) {n : Nat} (f : Fin n → α) :
    (m : Nat) → m ≤ n → α
  | 0, _ => G.one
  | m + 1, hm => G.mul (finProdPrefix G f m (Nat.le_of_succ_le hm)) (f ⟨m, hm⟩)

/-- Full left-to-right product `∏_{i=0}^{n-1} f i`. -/
def finProd {α : Type u} (G : Grp α) {n : Nat} (f : Fin n → α) : α :=
  finProdPrefix G f n (Nat.le_refl n)

/-- Product of `i ↦ u i * v i` when `u` is supported at `{0, r-1}` and `v` is supported at
    `{k, r-1}` with `k < r - 1`: collapses identically to `u 0 * v k * u (r-1) * v (r-1)`! -/
theorem finProd_two_point_interleave {α : Type u} (G : Grp α) {r : Nat} (hr : 2 ≤ r)
    (u v : Fin r → α) (k : Fin r) (hk : k.val < r - 1)
    (hu : ∀ i : Fin r, i.val ≠ 0 → i.val ≠ r - 1 → u i = G.one)
    (hv : ∀ i : Fin r, i ≠ k → i.val ≠ r - 1 → v i = G.one) :
    finProd G (fun i => G.mul (u i) (v i)) =
      G.mul (G.mul (G.mul (u ⟨0, by omega⟩) (v k))
                   (u ⟨r - 1, by omega⟩))
            (v ⟨r - 1, by omega⟩) := by
  have hprefix : ∀ (m : Nat) (hm : m ≤ r - 1), 1 ≤ m →
      finProdPrefix G (fun i => G.mul (u i) (v i)) m (by omega) =
        if k.val < m then G.mul (u ⟨0, by omega⟩) (v k) else u ⟨0, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _ h1; omega
    | succ m ih =>
      intro hm _
      cases m with
      | zero =>
        simp only [finProdPrefix, G.one_mul]
        by_cases hk0 : k.val = 0
        · have heq : (⟨0, by omega⟩ : Fin r) = k := Fin.ext hk0.symm
          have hlt1 : k.val < 1 := by omega
          simp only [hlt1, ↓reduceIte, heq]
        · have hne : (⟨0, by omega⟩ : Fin r) ≠ k := by
            intro heq; apply hk0; exact (congrArg Fin.val heq).symm
          have hnlt1 : ¬ (k.val < 1) := by omega
          have hne_last : (⟨0, by omega⟩ : Fin r).val ≠ r - 1 := by dsimp; omega
          simp only [hnlt1, ↓reduceIte, hv ⟨0, by omega⟩ hne hne_last, G.mul_one]
      | succ m' =>
        have h1 : 1 ≤ m' + 1 := by omega
        have hpre := ih (by omega) h1
        have hu_cur : u ⟨m' + 1, by omega⟩ = G.one :=
          hu ⟨m' + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rw [finProdPrefix, hpre, hu_cur, G.one_mul]
        have hne_last : (⟨m' + 1, by omega⟩ : Fin r).val ≠ r - 1 := by dsimp; omega
        by_cases hkm : k.val < m' + 1
        · have hne : (⟨m' + 1, by omega⟩ : Fin r) ≠ k := by
            intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
          have hkm2 : k.val < m' + 1 + 1 := by omega
          simp only [hkm, hkm2, ↓reduceIte, hv _ hne hne_last, G.mul_one]
        · by_cases hkeq : k.val = m' + 1
          · have heq : (⟨m' + 1, by omega⟩ : Fin r) = k := Fin.ext hkeq.symm
            have hkm2 : k.val < m' + 1 + 1 := by omega
            simp only [hkm, hkm2, ↓reduceIte, heq]
          · have hne : (⟨m' + 1, by omega⟩ : Fin r) ≠ k := by
              intro heq; apply hkeq; exact (congrArg Fin.val heq).symm
            have hkm2 : ¬ (k.val < m' + 1 + 1) := by omega
            simp only [hkm, hkm2, ↓reduceIte, hv _ hne hne_last, G.mul_one]
  unfold finProd
  have hstep : ∀ (n : Nat) (hn : n = r) (hle : n ≤ r),
      finProdPrefix G (fun i => G.mul (u i) (v i)) n hle =
        G.mul (finProdPrefix G (fun i => G.mul (u i) (v i)) (r - 1) (by omega))
              (G.mul (u ⟨r - 1, by omega⟩) (v ⟨r - 1, by omega⟩)) := by
    intro n hn hle
    cases n with
    | zero => omega
    | succ m =>
      have hm : m = r - 1 := by omega
      subst hm
      rfl
  rw [hstep r rfl (Nat.le_refl r), hprefix (r - 1) (Nat.le_refl _) (by omega)]
  simp only [hk, ↓reduceIte, ← G.mul_assoc]

/-- Exact separating index `β(σ)` of Paper 13, Theorem 6.2. -/
def sepIndex {r : Nat} (hr : 2 ≤ r) (σ : Perm r) : Fin r :=
  if σ.toFun ⟨r - 1, by omega⟩ = ⟨r - 1, by omega⟩ then ⟨0, by omega⟩
  else σ.toFun ⟨r - 1, by omega⟩

theorem sepIndex_ne_last {r : Nat} (hr : 2 ≤ r) (σ : Perm r) :
    sepIndex hr σ ≠ ⟨r - 1, by omega⟩ := by
  unfold sepIndex
  split
  · intro heq
    have := congrArg Fin.val heq
    dsimp at this
    omega
  · rename_i hne
    exact hne

/-- Left-page child products `x_0 = x0`, `x_{r-1} = x0⁻¹ A`, all other children `= 1`. -/
def xChild {α : Type u} (G : Grp α) {r : Nat} (_hr : 2 ≤ r) (x0 A : α) (i : Fin r) : α :=
  if i.val = 0 then x0
  else if i.val = r - 1 then G.mul (G.inv x0) A
  else G.one

/-- Right-page child products `y_β = yβ`, `y_{r-1} = yβ⁻¹ B`, all other children `= 1`. -/
def yChild {α : Type u} (G : Grp α) {r : Nat} (_hr : 2 ≤ r) (β : Fin r) (yβ B : α)
    (j : Fin r) : α :=
  if j = β then yβ
  else if j.val = r - 1 then G.mul (G.inv yβ) B
  else G.one

/-- Parent-product preservation for left page: `∏_{i=0}^{r-1} x_i = A`. -/
theorem finProd_xChild {α : Type u} (G : Grp α) {r : Nat} (hr : 2 ≤ r) (x0 A : α) :
    finProd G (xChild G hr x0 A) = A := by
  have h : finProd G (fun i => G.mul (xChild G hr x0 A i) G.one) = finProd G (xChild G hr x0 A) := by
    congr 1; funext i; exact G.mul_one _
  rw [← h]
  rw [finProd_two_point_interleave G hr (xChild G hr x0 A) (fun _ => G.one) ⟨0, by omega⟩ (by dsimp; omega)
        (fun i h0 hlast => by unfold xChild; simp only [h0, hlast, ↓reduceIte])
        (fun _ _ _ => rfl)]
  unfold xChild
  have hne : (r - 1 : Nat) ≠ 0 := by omega
  simp only [↓reduceIte, hne, G.mul_one]
  exact G.mul_inv_cancel_left x0 A

/-- Parent-product preservation for right page: `∏_{j=0}^{r-1} y_j = B` (for any `β ≠ r - 1`). -/
theorem finProd_yChild {α : Type u} (G : Grp α) {r : Nat} (hr : 2 ≤ r)
    (β : Fin r) (hβ : β ≠ ⟨r - 1, by omega⟩) (yβ B : α) :
    finProd G (yChild G hr β yβ B) = B := by
  have hβlt : β.val < r - 1 := by
    have hlt := β.isLt
    have hne : β.val ≠ r - 1 := fun heq => hβ (Fin.ext heq)
    omega
  have h : finProd G (fun i => G.mul G.one (yChild G hr β yβ B i)) = finProd G (yChild G hr β yβ B) := by
    congr 1; funext i; exact G.one_mul _
  rw [← h]
  rw [finProd_two_point_interleave G hr (fun _ => G.one) (yChild G hr β yβ B) β hβlt
        (fun _ _ _ => rfl)
        (fun i hne hlast => by unfold yChild; simp only [hne, hlast, ↓reduceIte])]
  unfold yChild
  have hne : (⟨r - 1, by omega⟩ : Fin r) ≠ β := hβ.symm
  simp only [↓reduceIte, hne, G.one_mul, G.mul_one]
  exact G.mul_inv_cancel_left yβ B

/-- Interleaved paired-child product `h(x₀, y_β) := ∏_{i=0}^{r-1} x_i · y_{σ(i)}`. -/
def interleaveH {α : Type u} (G : Grp α) {r : Nat} (hr : 2 ≤ r) (σ : Perm r)
    (A B x0 yβ : α) : α :=
  finProd G (fun i : Fin r =>
    G.mul (xChild G hr x0 A i) (yChild G hr (sepIndex hr σ) yβ B (σ.toFun i)))

/-- Page-1 right difference `h(x0, z) · h(1, z)⁻¹`. -/
def page1Diff {α : Type u} (G : Grp α) (f : α → α → α) (x0 z : α) : α :=
  G.mul (f x0 z) (G.inv (f G.one z))

/-- Page-2 cancelled difference `(h(x0, z) · h(x0, 1)⁻¹) · (h(1, z) · h(1, 1)⁻¹)⁻¹`. -/
def page2Diff {α : Type u} (G : Grp α) (f : α → α → α) (x0 z : α) : α :=
  G.mul (G.mul (f x0 z) (G.inv (f x0 G.one)))
        (G.inv (G.mul (f G.one z) (G.inv (f G.one G.one))))

/-- Case 1 (`σ(r-1) = r-1`, `β = 0`): exact closed form `h(x0, z) = x0 z x0⁻¹ A z⁻¹ B`. -/
theorem interleaveH_case1 {α : Type u} (G : Grp α) {r : Nat} (hr : 2 ≤ r) (σ : Perm r)
    (hcase : σ.toFun ⟨r - 1, by omega⟩ = ⟨r - 1, by omega⟩) (A B x0 z : α) :
    interleaveH G hr σ A B x0 z =
      G.mul (G.mul (G.mul x0 z) (G.mul (G.inv x0) A)) (G.mul (G.inv z) B) := by
  have hβ : sepIndex hr σ = ⟨0, by omega⟩ := by unfold sepIndex; simp only [hcase, ↓reduceIte]
  let k : Fin r := σ.invFun ⟨0, by omega⟩
  have hσk : σ.toFun k = ⟨0, by omega⟩ := σ.right_inv ⟨0, by omega⟩
  have hk_lt : k.val < r - 1 := by
    have hlt := k.isLt
    have hne : k ≠ ⟨r - 1, by omega⟩ := by
      intro heq
      have h1 := congrArg σ.toFun heq
      rw [hσk, hcase] at h1
      have := congrArg Fin.val h1
      dsimp at this
      omega
    have : k.val ≠ r - 1 := fun h => hne (Fin.ext h)
    omega
  unfold interleaveH
  rw [hβ]
  rw [finProd_two_point_interleave G hr (xChild G hr x0 A)
        (fun i => yChild G hr ⟨0, by omega⟩ z B (σ.toFun i)) k hk_lt
        (fun i h0 hlast => by unfold xChild; simp only [h0, hlast, ↓reduceIte])
        (fun i hnek hlast => by
          unfold yChild
          have h1 : σ.toFun i ≠ ⟨0, by omega⟩ := by
            intro h0; apply hnek; exact σ.injective (h0.trans hσk.symm)
          have h2 : (σ.toFun i).val ≠ r - 1 := by
            intro hlast'
            apply hlast
            have heq : σ.toFun i = ⟨r - 1, by omega⟩ := Fin.ext hlast'
            exact congrArg Fin.val (σ.injective (heq.trans hcase.symm))
          simp only [h1, h2, ↓reduceIte])]
  have hne0 : (r - 1 : Nat) ≠ 0 := by omega
  have hneLast : (⟨r - 1, by omega⟩ : Fin r) ≠ ⟨0, by omega⟩ := by
    intro h; exact hne0 (congrArg Fin.val h)
  simp only [xChild, yChild, hσk, hcase, ↓reduceIte, hne0, hneLast]

/-- Case 2 (`σ(r-1) = β < r-1`, `y_β = B z⁻¹`): exact closed form
    `h(x0, B z⁻¹) = x0 z x0⁻¹ (A B) z⁻¹`. -/
theorem interleaveH_case2 {α : Type u} (G : Grp α) {r : Nat} (hr : 2 ≤ r) (σ : Perm r)
    (hcase : σ.toFun ⟨r - 1, by omega⟩ ≠ ⟨r - 1, by omega⟩) (A B x0 z : α) :
    interleaveH G hr σ A B x0 (G.mul B (G.inv z)) =
      G.mul (G.mul (G.mul (G.mul x0 z) (G.inv x0)) (G.mul A B)) (G.inv z) := by
  have hβ : sepIndex hr σ = σ.toFun ⟨r - 1, by omega⟩ := by
    unfold sepIndex; simp only [hcase, ↓reduceIte]
  let k : Fin r := σ.invFun ⟨r - 1, by omega⟩
  have hσk : σ.toFun k = ⟨r - 1, by omega⟩ := σ.right_inv ⟨r - 1, by omega⟩
  have hk_lt : k.val < r - 1 := by
    have hlt := k.isLt
    have hne : k ≠ ⟨r - 1, by omega⟩ := by
      intro heq
      exact hcase ((congrArg σ.toFun heq.symm).trans hσk)
    have : k.val ≠ r - 1 := fun h => hne (Fin.ext h)
    omega
  unfold interleaveH
  rw [hβ]
  rw [finProd_two_point_interleave G hr (xChild G hr x0 A)
        (fun i => yChild G hr (σ.toFun ⟨r - 1, by omega⟩) (G.mul B (G.inv z)) B (σ.toFun i)) k hk_lt
        (fun i h0 hlast => by unfold xChild; simp only [h0, hlast, ↓reduceIte])
        (fun i hnek hlast => by
          unfold yChild
          have h1 : σ.toFun i ≠ σ.toFun ⟨r - 1, by omega⟩ := by
            intro heq; exact hlast (congrArg Fin.val (σ.injective heq))
          have h2 : (σ.toFun i).val ≠ r - 1 := by
            intro hlast'
            apply hnek
            exact σ.injective ((Fin.ext hlast').trans hσk.symm)
          simp only [h1, h2, ↓reduceIte])]
  have hne0 : (r - 1 : Nat) ≠ 0 := by omega
  have hneLastβ : (⟨r - 1, by omega⟩ : Fin r) ≠ σ.toFun ⟨r - 1, by omega⟩ := hcase.symm
  simp only [xChild, yChild, hσk, ↓reduceIte, hne0, hneLastβ]
  rw [G.inv_mul_rev B (G.inv z), G.inv_inv z, G.mul_assoc z (G.inv B) B, G.inv_mul B, G.mul_one]
  simp only [G.mul_assoc]

/-- Exact commutator cancellation for Case 1 (`page1Diff` and `page2Diff` both equal `[x0, z]`). -/
theorem case1_diffs_eq_comm {α : Type u} (G : Grp α) {r : Nat} (hr : 2 ≤ r) (σ : Perm r)
    (hcase : σ.toFun ⟨r - 1, by omega⟩ = ⟨r - 1, by omega⟩) (A B x0 z : α) :
    let f : α → α → α := fun u v => interleaveH G hr σ A B u v
    page1Diff G f x0 z = G.comm x0 z ∧ page2Diff G f x0 z = G.comm x0 z := by
  have h1 : ∀ u v, interleaveH G hr σ A B u v =
      G.mul (G.mul (G.mul u v) (G.mul (G.inv u) A)) (G.mul (G.inv v) B) :=
    fun u v => interleaveH_case1 G hr σ hcase A B u v
  have hp1 : page1Diff G (fun u v => interleaveH G hr σ A B u v) x0 z = G.comm x0 z := by
    unfold page1Diff Grp.comm
    dsimp only
    rw [h1 x0 z, h1 G.one z, G.one_mul, G.inv_one, G.one_mul]
    rw [G.inv_mul_rev, G.inv_mul_rev, G.inv_mul_rev, G.inv_inv]
    simp only [G.mul_assoc]
    rw [← G.mul_assoc B (G.inv B), G.mul_inv, G.one_mul]
    rw [← G.mul_assoc (G.inv z) z, G.inv_mul, G.one_mul]
    rw [← G.mul_assoc A (G.inv A), G.mul_inv, G.one_mul]
  have hf1 : ∀ u, interleaveH G hr σ A B u G.one = G.mul A B := by
    intro u
    rw [h1 u G.one, G.mul_one, G.inv_one, G.one_mul, G.mul_inv_cancel_left]
  have hp2 : page2Diff G (fun u v => interleaveH G hr σ A B u v) x0 z = G.comm x0 z := by
    unfold page2Diff
    dsimp only
    rw [hf1 x0, hf1 G.one,
        G.inv_mul_rev (interleaveH G hr σ A B G.one z) (G.inv (G.mul A B)),
        G.inv_inv, G.mul_assoc, ← G.mul_assoc (G.inv (G.mul A B)), G.inv_mul, G.one_mul]
    exact hp1
  exact ⟨hp1, hp2⟩

/-- Exact commutator cancellation for Case 2 (`page1Diff` and `page2Diff` both equal `[x0, z]`). -/
theorem case2_diffs_eq_comm {α : Type u} (G : Grp α) {r : Nat} (hr : 2 ≤ r) (σ : Perm r)
    (hcase : σ.toFun ⟨r - 1, by omega⟩ ≠ ⟨r - 1, by omega⟩) (A B x0 z : α) :
    let f : α → α → α := fun u v => interleaveH G hr σ A B u (G.mul B (G.inv v))
    page1Diff G f x0 z = G.comm x0 z ∧ page2Diff G f x0 z = G.comm x0 z := by
  have h2 : ∀ u v, interleaveH G hr σ A B u (G.mul B (G.inv v)) =
      G.mul (G.mul (G.mul (G.mul u v) (G.inv u)) (G.mul A B)) (G.inv v) :=
    fun u v => interleaveH_case2 G hr σ hcase A B u v
  have hp1 : page1Diff G (fun u v => interleaveH G hr σ A B u (G.mul B (G.inv v))) x0 z =
      G.comm x0 z := by
    unfold page1Diff Grp.comm
    dsimp only
    rw [h2 x0 z, h2 G.one z, G.one_mul, G.inv_one, G.mul_one]
    rw [G.inv_mul_rev, G.inv_mul_rev, G.inv_mul_rev A B, G.inv_inv]
    simp only [G.mul_assoc]
    rw [← G.mul_assoc (G.inv z) z, G.inv_mul, G.one_mul]
    rw [← G.mul_assoc B (G.inv B), G.mul_inv, G.one_mul]
    rw [← G.mul_assoc A (G.inv A), G.mul_inv, G.one_mul]
  have hf1 : ∀ u, interleaveH G hr σ A B u (G.mul B (G.inv G.one)) = G.mul A B := by
    intro u
    rw [h2 u G.one, G.mul_one, G.mul_inv, G.one_mul, G.inv_one, G.mul_one]
  have hp2 : page2Diff G (fun u v => interleaveH G hr σ A B u (G.mul B (G.inv v))) x0 z =
      G.comm x0 z := by
    unfold page2Diff
    dsimp only
    rw [hf1 x0, hf1 G.one,
        G.inv_mul_rev (interleaveH G hr σ A B G.one (G.mul B (G.inv z))) (G.inv (G.mul A B)),
        G.inv_inv, G.mul_assoc, ← G.mul_assoc (G.inv (G.mul A B)), G.inv_mul, G.one_mul]
    exact hp1
  exact ⟨hp1, hp2⟩

/-- **Flagship Theorem 3 (`separating_index_commutator_identity_all_groups` -- Paper 13, Thm. 6.2):**
    Parametrically for EVERY group `G`, EVERY `r ≥ 2`, EVERY permutation `σ : Perm r`,
    EVERY pair of prescribed parent products `(A, B) ∈ G²`, and EVERY `(x0, z) ∈ G²`:
    (1) Both child assignments preserve the exact parent products `∏ x_i = A` and `∏ y_j = B`;
    (2) Case 1 (`σ(r-1) = r-1`, `β = 0`): `h(x0, z) = x0 z x0⁻¹ A z⁻¹ B`, and BOTH the
        Page-1 right difference and the Page-2 cancelled difference equal `[x0, z]`;
    (3) Case 2 (`σ(r-1) = β < r-1`, `y_β = B z⁻¹`): `h(x0, B z⁻¹) = x0 z x0⁻¹ (A B) z⁻¹`,
        and BOTH the Page-1 right difference and the Page-2 cancelled difference equal `[x0, z]`. -/
theorem separating_index_commutator_identity_all_groups
    {α : Type u} (G : Grp α) {r : Nat} (hr : 2 ≤ r) (σ : Perm r) (A B x0 z : α) :
    (finProd G (xChild G hr x0 A) = A ∧
     ∀ yβ, finProd G (yChild G hr (sepIndex hr σ) yβ B) = B) ∧
    (σ.toFun ⟨r - 1, by omega⟩ = ⟨r - 1, by omega⟩ →
      let f : α → α → α := fun u v => interleaveH G hr σ A B u v
      f x0 z = G.mul (G.mul (G.mul x0 z) (G.mul (G.inv x0) A)) (G.mul (G.inv z) B) ∧
      page1Diff G f x0 z = G.comm x0 z ∧
      page2Diff G f x0 z = G.comm x0 z) ∧
    (σ.toFun ⟨r - 1, by omega⟩ ≠ ⟨r - 1, by omega⟩ →
      let f : α → α → α := fun u v => interleaveH G hr σ A B u (G.mul B (G.inv v))
      f x0 z = G.mul (G.mul (G.mul (G.mul x0 z) (G.inv x0)) (G.mul A B)) (G.inv z) ∧
      page1Diff G f x0 z = G.comm x0 z ∧
      page2Diff G f x0 z = G.comm x0 z) := by
  refine ⟨⟨finProd_xChild G hr x0 A,
           fun yβ => finProd_yChild G hr (sepIndex hr σ) (sepIndex_ne_last hr σ) yβ B⟩,
          fun h1 => ?_,
          fun h2 => ?_⟩
  · have ⟨hp1, hp2⟩ := case1_diffs_eq_comm G hr σ h1 A B x0 z
    exact ⟨interleaveH_case1 G hr σ h1 A B x0 z, hp1, hp2⟩
  · have ⟨hp1, hp2⟩ := case2_diffs_eq_comm G hr σ h2 A B x0 z
    exact ⟨interleaveH_case2 G hr σ h2 A B x0 z, hp1, hp2⟩

end SeparatingIndexCommutator

-- ============================================================================
-- Section 4: Universal k-Level Telescoping LP Dual Conservation Law
--            (Paper 14, Theorem 4.2)
-- ============================================================================

section TelescopingDualConservation

/-- Sum of `f(a) + f(a + 1) + ... + f(a + len - 1)`. -/
def sumSlice (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => sumSlice f a len + f (a + len)

/-- Product of `f(a) * f(a + 1) * ... * f(a + len - 1)`. -/
def prodSlice (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 1
  | len + 1 => prodSlice f a len * f (a + len)

theorem sumSlice_add (f g : Nat → Nat) (a len : Nat) :
    sumSlice (fun i => f i + g i) a len = sumSlice f a len + sumSlice g a len := by
  induction len with
  | zero => rfl
  | succ len ih => simp only [sumSlice, ih]; omega

theorem sumSlice_mul_left (c : Nat) (f : Nat → Nat) (a len : Nat) :
    sumSlice (fun i => c * f i) a len = c * sumSlice f a len := by
  induction len with
  | zero => simp [sumSlice]
  | succ len ih => simp only [sumSlice, ih, Nat.mul_add]

theorem sumSlice_cons (f : Nat → Nat) (a len : Nat) :
    sumSlice f a (len + 1) = f a + sumSlice f (a + 1) len := by
  induction len with
  | zero => simp [sumSlice]
  | succ len ih =>
    rw [sumSlice, ih, sumSlice]
    have hidx : a + (len + 1) = (a + 1) + len := by omega
    rw [hidx, Nat.add_assoc]

theorem sumSlice_congr {f g : Nat → Nat} {a len : Nat}
    (h : ∀ i, a ≤ i → i < a + len → f i = g i) :
    sumSlice f a len = sumSlice g a len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [sumSlice]
    rw [ih (fun i ha hlt => h i ha (by omega)), h (a + len) (by omega) (by omega)]

theorem prodSlice_mul (f g : Nat → Nat) (a len : Nat) :
    prodSlice (fun i => f i * g i) a len = prodSlice f a len * prodSlice g a len := by
  induction len with
  | zero => simp [prodSlice]
  | succ len ih =>
    simp only [prodSlice, ih]
    rw [Nat.mul_assoc, ← Nat.mul_assoc (prodSlice g a len),
        Nat.mul_comm (prodSlice g a len) (f (a + len)), Nat.mul_assoc, ← Nat.mul_assoc]

theorem prodSlice_pow (f : Nat → Nat) (e a len : Nat) :
    prodSlice (fun i => (f i) ^ e) a len = (prodSlice f a len) ^ e := by
  induction len with
  | zero => simp [prodSlice]
  | succ len ih => simp only [prodSlice, ih, Nat.mul_pow]

theorem prodSlice_const_pow (x : Nat) (e : Nat → Nat) (a len : Nat) :
    prodSlice (fun i => x ^ (e i)) a len = x ^ (sumSlice e a len) := by
  induction len with
  | zero => simp [prodSlice, sumSlice]
  | succ len ih => simp only [prodSlice, sumSlice, ih, Nat.pow_add]

theorem prodSlice_le_prodSlice {f g : Nat → Nat} {a len : Nat}
    (h : ∀ i, a ≤ i → i < a + len → f i ≤ g i) :
    prodSlice f a len ≤ prodSlice g a len := by
  induction len with
  | zero => exact Nat.le_refl 1
  | succ len ih =>
    simp only [prodSlice]
    exact Nat.mul_le_mul (ih (fun i ha hlt => h i ha (by omega)))
      (h (a + len) (by omega) (by omega))

theorem prodSlice_pos {f : Nat → Nat} {a len : Nat}
    (h : ∀ i, a ≤ i → i < a + len → 0 < f i) :
    0 < prodSlice f a len := by
  induction len with
  | zero => exact Nat.zero_lt_one
  | succ len ih =>
    simp only [prodSlice]
    exact Nat.mul_pos (ih (fun i ha hlt => h i ha (by omega)))
      (h (a + len) (by omega) (by omega))

theorem prodSlice_cons (f : Nat → Nat) (a len : Nat) :
    prodSlice f a (len + 1) = f a * prodSlice f (a + 1) len := by
  induction len with
  | zero => simp [prodSlice]
  | succ len ih =>
    rw [prodSlice, ih, prodSlice]
    have hidx : a + (len + 1) = (a + 1) + len := by omega
    rw [hidx, Nat.mul_assoc]

theorem prodSlice_congr {f g : Nat → Nat} {a len : Nat}
    (h : ∀ i, a ≤ i → i < a + len → f i = g i) :
    prodSlice f a len = prodSlice g a len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [prodSlice]
    rw [ih (fun i ha hlt => h i ha (by omega)), h (a + len) (by omega) (by omega)]

/-- Exact cancellation of a positive common power in `Nat` inequalities. -/
theorem nat_le_of_pow_le_pow {a b m : Nat} (hm : 0 < m) (h : a ^ m ≤ b ^ m) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : b < a := by omega
    have hpow : ∀ k, b ^ (k + 1) < a ^ (k + 1) := by
      intro k
      induction k with
      | zero => simpa using hlt
      | succ k ih =>
        rw [Nat.pow_succ, Nat.pow_succ]
        have ha_pos : 0 < a := by omega
        exact Nat.lt_of_le_of_lt
          (Nat.mul_le_mul_right b (Nat.le_of_lt ih))
          (Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos ha_pos))
    cases m with
    | zero => omega
    | succ m' =>
      have := hpow m'
      omega

/-- Double-product swap for lower-triangular epoch products:
    `∏_{j=0}^{n-1} (∏_{i=0}^{j} E i)^(e j) = ∏_{i=0}^{n-1} (E i)^(∑_{j=i}^{n-1} e j)`. -/
theorem prodSlice_triangular_swap (E e : Nat → Nat) (n : Nat) :
    prodSlice (fun j => (prodSlice E 0 (j + 1)) ^ (e j)) 0 n =
    prodSlice (fun i => (E i) ^ (sumSlice e i (n - i))) 0 n := by
  induction n with
  | zero => simp [prodSlice]
  | succ n ih =>
    have hLstep : prodSlice (fun j => (prodSlice E 0 (j + 1)) ^ (e j)) 0 (n + 1) =
        prodSlice (fun j => (prodSlice E 0 (j + 1)) ^ (e j)) 0 n * (prodSlice E 0 (n + 1)) ^ (e n) := by
      simp only [prodSlice, Nat.zero_add]
    have hRstep : prodSlice (fun i => (E i) ^ (sumSlice e i (n + 1 - i))) 0 (n + 1) =
        prodSlice (fun i => (E i) ^ (sumSlice e i (n + 1 - i))) 0 n * (E n) ^ (sumSlice e n (n + 1 - n)) := by
      simp only [prodSlice, Nat.zero_add]
    rw [hLstep, hRstep, ih]
    have hsplit : (prodSlice E 0 (n + 1)) ^ (e n) =
        prodSlice (fun i => (E i) ^ (e n)) 0 n * (E n) ^ (e n) := by
      rw [prodSlice, Nat.zero_add, Nat.mul_pow, prodSlice_pow]
    rw [hsplit, ← Nat.mul_assoc, ← prodSlice_mul]
    have hleft : prodSlice (fun i => (E i) ^ sumSlice e i (n - i) * (E i) ^ e n) 0 n =
        prodSlice (fun i => (E i) ^ sumSlice e i (n + 1 - i)) 0 n := by
      apply prodSlice_congr
      intro i _ hlt
      rw [← Nat.pow_add]
      have hsub : n + 1 - i = (n - i) + 1 := by omega
      have hidx : i + (n - i) = n := by omega
      rw [hsub, sumSlice, hidx]
    rw [hleft]
    have hlast : n + 1 - n = 1 := by omega
    rw [hlast]
    simp [sumSlice]

/-- Exact integer-scaled telescoping LP dual weights (`W_i = 2p (q-p)^i q^{k-1-i}` for `0 ≤ i < k`,
    representing `2p (q-p)^{k-1} · (1 - γ)^{-(k - 1 - i)}` at `γ = p / q`). -/
def dualW (k p q i : Nat) : Nat :=
  if i < k then 2 * p * (q - p) ^ i * q ^ (k - 1 - i) else 0

/-- Half of `w_i = W_i - W_{i+1}`, avoiding integer division (`2 * dualwHalf = dualw`). -/
def dualwHalf (k p q i : Nat) : Nat :=
  if i + 1 < k then p * p * (q - p) ^ i * q ^ (k - 2 - i)
  else if i < k then p * (q - p) ^ (k - 1)
  else 0

/-- Level-`i` stack dual weight `w_i = W_i - W_{i+1}` (always even and strictly positive for `i < k`). -/
def dualw (k p q i : Nat) : Nat := 2 * dualwHalf k p q i

/-- Leaf dual weight `w_leaf = 2 (q - p)^k` (representing `(1 - γ) / γ` in the same scale). -/
def dualwLeaf (k p q : Nat) : Nat := 2 * (q - p) ^ k

/-- Level-`i` bank dual weight `c_i = w_i / 2 + W_{i+1}`. -/
def dualc (k p q i : Nat) : Nat := dualwHalf k p q i + dualW k p q (i + 1)

/-- Total LHS exponent sum on `S`: `∑ w_j + w_leaf + ∑ c_i`. -/
def dualLHS (k p q : Nat) : Nat :=
  sumSlice (dualw k p q) 0 k + dualwLeaf k p q + sumSlice (dualc k p q) 0 k

/-- Fundamental adjacent-level ratio `(q - p) · W_i = q · W_{i+1}` for `i + 1 < k`. -/
theorem dualW_step_ratio {k p q i : Nat} (hi : i + 1 < k) :
    (q - p) * dualW k p q i = q * dualW k p q (i + 1) := by
  have hi0 : i < k := by omega
  unfold dualW
  simp only [hi0, hi, ↓reduceIte]
  have hexp : k - 1 - i = (k - 1 - (i + 1)) + 1 := by omega
  rw [hexp, Nat.pow_succ, Nat.pow_succ]
  grind

/-- Exact difference identity `dualw i + dualW (i + 1) = dualW i` for all `i < k`. -/
theorem dualw_add_dualW_succ {k p q i : Nat} (hpq : p < q) (hi : i < k) :
    dualw k p q i + dualW k p q (i + 1) = dualW k p q i := by
  unfold dualw dualwHalf dualW
  by_cases hlt : i + 1 < k
  · simp only [hlt, hi, ↓reduceIte]
    have hexp1 : k - 1 - i = (k - 2 - i) + 1 := by omega
    have hexp2 : k - 1 - (i + 1) = k - 2 - i := by omega
    rw [hexp1, hexp2, Nat.pow_succ, Nat.pow_succ]
    have hqp : p + (q - p) = q := by omega
    grind
  · have heq : i = k - 1 := by omega
    subst heq
    have hnot : ¬ (k - 1 + 1 < k) := by omega
    have hsub : k - 1 - (k - 1) = 0 := by omega
    simp only [hnot, hi, ↓reduceIte, hsub, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    grind

/-- Exact telescoping tail sum `∑_{j=a}^{k-1} w_j = W_a` for all `a ≤ k`. -/
theorem sumSlice_dualw_eq_dualW {k p q : Nat} (hpq : p < q) :
    ∀ len a, a + len = k → sumSlice (dualw k p q) a len = dualW k p q a := by
  intro len
  induction len with
  | zero =>
    intro a ha
    have : ¬ (a < k) := by omega
    simp [sumSlice, dualW, this]
  | succ len ih =>
    intro a ha
    rw [sumSlice_cons, ih (a + 1) (by omega)]
    exact dualw_add_dualW_succ hpq (by omega)

/-- Exact cancellation of every intermediate scale exponent `s_i` (`i + 1 < k`):
    `-(1 - γ) w_i + γ ∑_{j=i+1}^{k-1} w_j = 0`. -/
theorem dual_cancel_intermediate_scale {k p q i : Nat} (hpq : p < q) (hi : i + 1 < k) :
    (q - p) * dualw k p q i = p * sumSlice (dualw k p q) (i + 1) (k - (i + 1)) := by
  rw [sumSlice_dualw_eq_dualW hpq (k - (i + 1)) (i + 1) (by omega)]
  unfold dualw dualwHalf dualW
  simp only [hi, ↓reduceIte]
  have hexp : k - 1 - (i + 1) = k - 2 - i := by omega
  rw [hexp, Nat.pow_succ]
  grind

/-- Exact cancellation of the leaf scale exponent `s_k`:
    `-(1 - γ) w_{k-1} + γ w_leaf = 0`. -/
theorem dual_cancel_leaf_scale {k p q : Nat} (hk : 1 ≤ k) :
    (q - p) * dualw k p q (k - 1) = p * dualwLeaf k p q := by
  have hi : k - 1 < k := by omega
  have hnot : ¬ (k - 1 + 1 < k) := by omega
  unfold dualw dualwHalf dualwLeaf
  simp only [hnot, hi, ↓reduceIte]
  have hpow : (q - p) ^ k = (q - p) ^ (k - 1) * (q - p) := by
    have hk1 : k = (k - 1) + 1 := by omega
    calc (q - p) ^ k = (q - p) ^ ((k - 1) + 1) := by rw [← hk1]
      _ = (q - p) ^ (k - 1) * (q - p) := Nat.pow_succ _ _
  rw [hpow]
  grind

/-- Exact cancellation of every bank width exponent `B_i` (`i < k`):
    `c_i - (1/2) w_i - ∑_{j=i+1}^{k-1} w_j = 0`. -/
theorem dual_cancel_bank_width {k p q i : Nat} (hpq : p < q) (hi : i < k) :
    2 * dualc k p q i = dualw k p q i + 2 * sumSlice (dualw k p q) (i + 1) (k - (i + 1)) := by
  rw [sumSlice_dualw_eq_dualW hpq (k - (i + 1)) (i + 1) (by omega)]
  unfold dualc dualw
  omega

/-- Geometric sum identity for `dualW`: `∑_{i=0}^{k-1} W_i + 2 (q - p)^k = 2 q^k`. -/
theorem sumSlice_dualW_add_leaf {k p q : Nat} (hpq : p < q) :
    ∀ len a, a + len = k →
      sumSlice (dualW k p q) a len + 2 * (q - p) ^ k = 2 * (q - p) ^ a * q ^ len := by
  intro len
  induction len with
  | zero =>
    intro a ha
    subst ha
    simp [sumSlice]
  | succ len ih =>
    intro a ha
    rw [sumSlice_cons]
    have hih := ih (a + 1) (by omega)
    have ha_lt : a < k := by omega
    have hWa : dualW k p q a = 2 * p * (q - p) ^ a * q ^ len := by
      unfold dualW
      simp only [ha_lt, ↓reduceIte]
      have hsub : k - 1 - a = len := by omega
      rw [hsub]
    have hqp : p + (q - p) = q := by omega
    have hstep : dualW k p q a + (sumSlice (dualW k p q) (a + 1) len + 2 * (q - p) ^ k) =
        dualW k p q a + 2 * (q - p) ^ (a + 1) * q ^ len := by rw [hih]
    rw [Nat.add_assoc, hstep, hWa, Nat.pow_succ (q - p) a, Nat.pow_succ q len]
    grind

/-- Summation by parts: `∑_{j=0}^{k-1} (j + 1) · w_j = ∑_{j=0}^{k-1} W_j`. -/
theorem sumSlice_weighted_dualw_eq_sumW {k p q : Nat} (hpq : p < q) :
    ∀ len a, a + len = k →
      sumSlice (fun j => (j - a + 1) * dualw k p q j) a len = sumSlice (dualW k p q) a len := by
  intro len
  induction len with
  | zero => intro _ _; simp [sumSlice]
  | succ len ih =>
    intro a ha
    rw [sumSlice_cons, sumSlice_cons]
    have hshift :
        sumSlice (fun j => (j - a + 1) * dualw k p q j) (a + 1) len =
        sumSlice (fun j => dualw k p q j) (a + 1) len +
        sumSlice (fun j => (j - (a + 1) + 1) * dualw k p q j) (a + 1) len := by
      rw [← sumSlice_add]
      apply sumSlice_congr
      intro j hge _
      have h1 : j - a + 1 = 1 + (j - (a + 1) + 1) := by omega
      rw [h1, Nat.add_mul, Nat.one_mul]
    rw [hshift, ih (a + 1) (by omega), sumSlice_dualw_eq_dualW hpq len (a + 1) (by omega)]
    have ha0 : a - a + 1 = 1 := by omega
    rw [ha0, Nat.one_mul, ← Nat.add_assoc, dualw_add_dualW_succ hpq (by omega)]

/-- Exact `k`-independent bound `∑_{j=1}^k j · w_j < W_1 / γ` (cross-multiplied:
    `p · ∑ (j+1) w_j + 2 p (q - p)^k = q · W_1`, hence `< q · W_1`). -/
theorem dual_k_independent_weighted_sum {k p q : Nat} (hk : 1 ≤ k) (hp : 0 < p) (hpq : p < q) :
    p * sumSlice (fun j => (j + 1) * dualw k p q j) 0 k + 2 * p * (q - p) ^ k =
      q * dualW k p q 0 ∧
    p * sumSlice (fun j => (j + 1) * dualw k p q j) 0 k < q * dualW k p q 0 := by
  have h1 : sumSlice (fun j => (j + 1) * dualw k p q j) 0 k = sumSlice (dualW k p q) 0 k := by
    have h := sumSlice_weighted_dualw_eq_sumW (k := k) (p := p) (q := q) hpq k 0 (by omega)
    simpa using h
  have h2 := sumSlice_dualW_add_leaf (k := k) (p := p) (q := q) hpq k 0 (by omega)
  simp only [Nat.pow_zero, Nat.mul_one] at h2
  have hW0 : dualW k p q 0 = 2 * p * q ^ (k - 1) := by
    have hk0 : 0 < k := by omega
    unfold dualW
    simp [hk0]
  have hqk : q * q ^ (k - 1) = q ^ k := by
    have hk1 : k = (k - 1) + 1 := by omega
    calc q * q ^ (k - 1) = q ^ (k - 1) * q := Nat.mul_comm _ _
      _ = q ^ ((k - 1) + 1) := (Nat.pow_succ _ _).symm
      _ = q ^ k := by rw [← hk1]
  have heq : p * sumSlice (fun j => (j + 1) * dualw k p q j) 0 k + 2 * p * (q - p) ^ k =
      q * dualW k p q 0 := by
    rw [h1, hW0]
    have hmul := congrArg (fun x => p * x) h2
    rw [Nat.mul_add] at hmul
    have hqpow : p * (2 * q ^ k) = q * (2 * p * q ^ (k - 1)) := by
      rw [← hqk]; grind
    grind
  have hpos : 0 < 2 * p * (q - p) ^ k :=
    Nat.mul_pos (Nat.mul_pos (by omega) hp) (Nat.pow_pos (by omega))
  exact ⟨heq, by omega⟩

/-- Exact closed form for total LHS exponent sum: `dualLHS k p q = (2 q + p) · q^{k - 1}`. -/
theorem dualLHS_exact {k p q : Nat} (hk : 1 ≤ k) (hpq : p < q) :
    dualLHS k p q = (2 * q + p) * q ^ (k - 1) := by
  unfold dualLHS
  have hW0 : dualW k p q 0 = 2 * p * q ^ (k - 1) := by
    have hk0 : 0 < k := by omega
    unfold dualW
    simp [hk0]
  have hsumw : sumSlice (dualw k p q) 0 k = 2 * p * q ^ (k - 1) := by
    rw [sumSlice_dualw_eq_dualW hpq k 0 (by omega), hW0]
  have hsumHalf : sumSlice (dualwHalf k p q) 0 k = p * q ^ (k - 1) := by
    have h2 : 2 * sumSlice (dualwHalf k p q) 0 k = 2 * (p * q ^ (k - 1)) := by
      rw [← sumSlice_mul_left, ← Nat.mul_assoc]; exact hsumw
    omega
  have hsumc : sumSlice (dualc k p q) 0 k =
      sumSlice (dualwHalf k p q) 0 k + sumSlice (fun i => dualW k p q (i + 1)) 0 k := by
    unfold dualc
    exact sumSlice_add _ _ 0 k
  have hshiftW : dualW k p q 0 + sumSlice (fun i => dualW k p q (i + 1)) 0 k =
      sumSlice (dualW k p q) 0 k := by
    have hlast : dualW k p q k = 0 := by unfold dualW; simp
    have h1 : sumSlice (fun i => dualW k p q (i + 1)) 0 k =
        sumSlice (dualW k p q) 1 (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      have hstep : sumSlice (fun i => dualW k p q (i + 1)) 0 k =
          sumSlice (fun i => dualW k p q (i + 1)) 0 (k - 1) := by
        calc sumSlice (fun i => dualW k p q (i + 1)) 0 k
            = sumSlice (fun i => dualW k p q (i + 1)) 0 ((k - 1) + 1) := by rw [← hk1]
          _ = sumSlice (fun i => dualW k p q (i + 1)) 0 (k - 1) + dualW k p q (0 + (k - 1) + 1) := rfl
          _ = sumSlice (fun i => dualW k p q (i + 1)) 0 (k - 1) := by
              rw [Nat.zero_add, ← hk1, hlast, Nat.add_zero]
      rw [hstep]
      clear hstep hlast hk1
      induction (k - 1) with
      | zero => rfl
      | succ m ih =>
        simp only [sumSlice, Nat.zero_add, ih]
        have : 1 + m = m + 1 := by omega
        rw [this]
    rw [h1]
    have hk1 : k = (k - 1) + 1 := by omega
    calc dualW k p q 0 + sumSlice (dualW k p q) 1 (k - 1)
        = sumSlice (dualW k p q) 0 ((k - 1) + 1) := (sumSlice_cons (dualW k p q) 0 (k - 1)).symm
      _ = sumSlice (dualW k p q) 0 k := by rw [← hk1]
  have hsumW_leaf := sumSlice_dualW_add_leaf (k := k) (p := p) (q := q) hpq k 0 (by omega)
  simp only [Nat.pow_zero, Nat.mul_one] at hsumW_leaf
  have hqk : q * q ^ (k - 1) = q ^ k := by
    have hk1 : k = (k - 1) + 1 := by omega
    calc q * q ^ (k - 1) = q ^ (k - 1) * q := Nat.mul_comm _ _
      _ = q ^ ((k - 1) + 1) := (Nat.pow_succ _ _).symm
      _ = q ^ k := by rw [← hk1]
  unfold dualwLeaf
  rw [hsumc, hsumHalf, hsumw]
  have hcomb : 2 * p * q ^ (k - 1) + 2 * (q - p) ^ k +
      (p * q ^ (k - 1) + sumSlice (fun i => dualW k p q (i + 1)) 0 k) =
      p * q ^ (k - 1) + (sumSlice (dualW k p q) 0 k + 2 * (q - p) ^ k) := by
    rw [← hshiftW, hW0]; omega
  rw [hcomb, hsumW_leaf, ← hqk]
  grind

/-- Exact multiplicative `k`-level conservation inequality with `k`-independent constant factor:
    from the `2k + 1` bank, leaf, epoch, and suspended-stack inequalities at ANY depth `k ≥ 1`
    and ANY rational `γ = p / q ∈ (0, 1)`, derives literally
      `a1 ^ (2 q) · T ^ (2 p) · ell ^ p ≤ b1 ^ (2 q) · S ^ (2 q + p)`
    (with `a1 = b1 = 1`: `T ^ (2 p) · ell ^ p ≤ S ^ (2 q + p)`). -/
theorem k_level_multiplicative_conservation
    {k p q S T ell a1 b1 : Nat} (hk : 1 ≤ k) (_hp : 0 < p) (hpq : p < q)
    (ha1 : a1 ≤ b1)
    (s B E : Nat → Nat)
    (hs0 : s 0 = T)
    (hs_pos : ∀ i, i + 1 < k → 0 < s (i + 1))
    (hBank : ∀ i, i < k → B i ≤ S)
    (hLeaf : (s k) ^ p ≤ S ^ q)
    (hEpoch : ∀ i, i < k →
      (a1 * s i) ^ q ≤ (b1 * E i * B i) ^ q * (s (i + 1)) ^ (q - p))
    (hStack : ∀ j, j < k →
      (prodSlice E 0 (j + 1)) ^ 2 * B j * ell ≤ S ^ 2) :
    a1 ^ (2 * q) * T ^ (2 * p) * ell ^ p ≤ b1 ^ (2 * q) * S ^ (2 * q + p) := by
  -- 1. Multiply bank bounds raised to `2 * q * c_i`
  have hBankProd :
      prodSlice (fun i => (B i) ^ (2 * q * dualc k p q i)) 0 k ≤
      S ^ (2 * q * sumSlice (dualc k p q) 0 k) := by
    rw [← sumSlice_mul_left, ← prodSlice_const_pow]
    exact prodSlice_le_prodSlice (fun i _ hlt => Nat.pow_le_pow_left (hBank i (by omega)) _)
  -- 2. Multiply stack bounds raised to `q * w_j`
  have hStackProd :
      prodSlice (fun i => (E i) ^ (2 * q * dualW k p q i)) 0 k *
      prodSlice (fun j => (B j) ^ (q * dualw k p q j)) 0 k *
      ell ^ (q * dualW k p q 0) ≤
      S ^ (2 * q * sumSlice (dualw k p q) 0 k) := by
    have hraw :
        prodSlice (fun j => ((prodSlice E 0 (j + 1)) ^ 2 * B j * ell) ^ (q * dualw k p q j)) 0 k ≤
        prodSlice (fun j => (S ^ 2) ^ (q * dualw k p q j)) 0 k :=
      prodSlice_le_prodSlice (fun j _ hlt => Nat.pow_le_pow_left (hStack j (by omega)) _)
    have hL :
        prodSlice (fun j => ((prodSlice E 0 (j + 1)) ^ 2 * B j * ell) ^ (q * dualw k p q j)) 0 k =
        prodSlice (fun i => (E i) ^ (2 * q * dualW k p q i)) 0 k *
        prodSlice (fun j => (B j) ^ (q * dualw k p q j)) 0 k *
        ell ^ (q * dualW k p q 0) := by
      have h1 :
          prodSlice (fun j => ((prodSlice E 0 (j + 1)) ^ 2 * B j * ell) ^ (q * dualw k p q j)) 0 k =
          prodSlice (fun j => (prodSlice E 0 (j + 1)) ^ (2 * q * dualw k p q j)) 0 k *
          prodSlice (fun j => (B j) ^ (q * dualw k p q j)) 0 k *
          prodSlice (fun j => ell ^ (q * dualw k p q j)) 0 k := by
        rw [← prodSlice_mul, ← prodSlice_mul]
        apply prodSlice_congr
        intro j _ _
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc 2 q]
      rw [h1, prodSlice_triangular_swap, prodSlice_const_pow, sumSlice_mul_left,
          sumSlice_dualw_eq_dualW hpq k 0 (by omega)]
      congr 2
      apply prodSlice_congr
      intro i _ hlt
      rw [sumSlice_mul_left, sumSlice_dualw_eq_dualW hpq (k - i) i (by omega)]
    have hR :
        prodSlice (fun j => (S ^ 2) ^ (q * dualw k p q j)) 0 k =
        S ^ (2 * q * sumSlice (dualw k p q) 0 k) := by
      have h2 : prodSlice (fun j => (S ^ 2) ^ (q * dualw k p q j)) 0 k =
          prodSlice (fun j => S ^ (2 * q * dualw k p q j)) 0 k := by
        apply prodSlice_congr; intro j _ _; rw [← Nat.pow_mul, ← Nat.mul_assoc 2 q]
      rw [h2, prodSlice_const_pow, sumSlice_mul_left]
    rw [hL, hR] at hraw
    exact hraw
  -- 3. Combine Bank + Stack: notice `B_i` exponent combines to `2 * q * W_i`!
  have hEB :
      prodSlice (fun i => (E i * B i) ^ (2 * q * dualW k p q i)) 0 k *
      ell ^ (q * dualW k p q 0) ≤
      S ^ (2 * q * sumSlice (dualc k p q) 0 k + 2 * q * sumSlice (dualw k p q) 0 k) := by
    have hmul := Nat.mul_le_mul hBankProd hStackProd
    rw [← Nat.pow_add] at hmul
    have hcomb :
        prodSlice (fun i => (B i) ^ (2 * q * dualc k p q i)) 0 k *
        (prodSlice (fun i => (E i) ^ (2 * q * dualW k p q i)) 0 k *
         prodSlice (fun j => (B j) ^ (q * dualw k p q j)) 0 k *
         ell ^ (q * dualW k p q 0)) =
        prodSlice (fun i => (E i * B i) ^ (2 * q * dualW k p q i)) 0 k *
        ell ^ (q * dualW k p q 0) := by
      have hBcomb :
          prodSlice (fun i => (B i) ^ (2 * q * dualc k p q i)) 0 k *
          prodSlice (fun j => (B j) ^ (q * dualw k p q j)) 0 k =
          prodSlice (fun i => (B i) ^ (2 * q * dualW k p q i)) 0 k := by
        rw [← prodSlice_mul]
        apply prodSlice_congr
        intro i _ hlt
        rw [← Nat.pow_add]
        have hexp : 2 * q * dualc k p q i + q * dualw k p q i = 2 * q * dualW k p q i := by
          have h1 := dualw_add_dualW_succ (k := k) (p := p) (q := q) (i := i) hpq (by omega)
          unfold dualc dualw at h1 ⊢
          grind
        rw [hexp]
      have hEBsplit :
          prodSlice (fun i => (E i * B i) ^ (2 * q * dualW k p q i)) 0 k =
          prodSlice (fun i => (E i) ^ (2 * q * dualW k p q i)) 0 k *
          prodSlice (fun i => (B i) ^ (2 * q * dualW k p q i)) 0 k := by
        rw [← prodSlice_mul]
        apply prodSlice_congr; intro i _ _; rw [Nat.mul_pow]
      rw [hEBsplit, ← hBcomb]
      grind
    rwa [hcomb] at hmul
  -- 4. Multiply Epoch bounds raised to `2 * W_i`: all intermediate `s_1, ..., s_{k-1}` telescope!
  have hEpochProd :
      a1 ^ (2 * q * sumSlice (dualW k p q) 0 k) *
      (s 0) ^ (2 * q * dualW k p q 0) *
      prodSlice (fun i => (s (i + 1)) ^ (2 * q * dualW k p q (i + 1))) 0 (k - 1) ≤
      b1 ^ (2 * q * sumSlice (dualW k p q) 0 k) *
      prodSlice (fun i => (E i * B i) ^ (2 * q * dualW k p q i)) 0 k *
      prodSlice (fun i => (s (i + 1)) ^ (2 * q * dualW k p q (i + 1))) 0 (k - 1) *
      (s k) ^ (2 * p * dualwLeaf k p q) := by
    have hraw :
        prodSlice (fun i => ((a1 * s i) ^ q) ^ (2 * dualW k p q i)) 0 k ≤
        prodSlice (fun i => ((b1 * E i * B i) ^ q * (s (i + 1)) ^ (q - p)) ^ (2 * dualW k p q i)) 0 k :=
      prodSlice_le_prodSlice (fun i _ hlt => Nat.pow_le_pow_left (hEpoch i (by omega)) _)
    have hL :
        prodSlice (fun i => ((a1 * s i) ^ q) ^ (2 * dualW k p q i)) 0 k =
        a1 ^ (2 * q * sumSlice (dualW k p q) 0 k) *
        ((s 0) ^ (2 * q * dualW k p q 0) *
         prodSlice (fun i => (s (i + 1)) ^ (2 * q * dualW k p q (i + 1))) 0 (k - 1)) := by
      have h1 :
          prodSlice (fun i => ((a1 * s i) ^ q) ^ (2 * dualW k p q i)) 0 k =
          prodSlice (fun i => a1 ^ (2 * q * dualW k p q i)) 0 k *
          prodSlice (fun i => (s i) ^ (2 * q * dualW k p q i)) 0 k := by
        rw [← prodSlice_mul]
        apply prodSlice_congr; intro i _ _
        rw [← Nat.pow_mul, Nat.mul_pow]
        have : q * (2 * dualW k p q i) = 2 * q * dualW k p q i := by grind
        rw [this]
      rw [h1, prodSlice_const_pow, sumSlice_mul_left]
      congr 1
      have hk1 : k = (k - 1) + 1 := by omega
      have hcons : prodSlice (fun i => (s i) ^ (2 * q * dualW k p q i)) 0 k =
          (s 0) ^ (2 * q * dualW k p q 0) *
          prodSlice (fun i => (s i) ^ (2 * q * dualW k p q i)) 1 (k - 1) := by
        calc prodSlice (fun i => (s i) ^ (2 * q * dualW k p q i)) 0 k
            = prodSlice (fun i => (s i) ^ (2 * q * dualW k p q i)) 0 ((k - 1) + 1) := by rw [← hk1]
          _ = _ := prodSlice_cons _ 0 (k - 1)
      rw [hcons]
      congr 1
      clear h1 hk1 hcons
      induction (k - 1) with
      | zero => rfl
      | succ m ih =>
        simp only [prodSlice, Nat.zero_add, ih]
        have : 1 + m = m + 1 := by omega
        rw [this]
    have hR :
        prodSlice (fun i => ((b1 * E i * B i) ^ q * (s (i + 1)) ^ (q - p)) ^ (2 * dualW k p q i)) 0 k =
        b1 ^ (2 * q * sumSlice (dualW k p q) 0 k) *
        prodSlice (fun i => (E i * B i) ^ (2 * q * dualW k p q i)) 0 k *
        (prodSlice (fun i => (s (i + 1)) ^ (2 * q * dualW k p q (i + 1))) 0 (k - 1) *
         (s k) ^ (2 * p * dualwLeaf k p q)) := by
      have h1 :
          prodSlice (fun i => ((b1 * E i * B i) ^ q * (s (i + 1)) ^ (q - p)) ^ (2 * dualW k p q i)) 0 k =
          prodSlice (fun i => b1 ^ (2 * q * dualW k p q i)) 0 k *
          prodSlice (fun i => (E i * B i) ^ (2 * q * dualW k p q i)) 0 k *
          prodSlice (fun i => (s (i + 1)) ^ (2 * (q - p) * dualW k p q i)) 0 k := by
        rw [← prodSlice_mul, ← prodSlice_mul]
        apply prodSlice_congr; intro i _ _
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc b1 (E i) (B i), Nat.mul_pow]
        have he1 : q * (2 * dualW k p q i) = 2 * q * dualW k p q i := by grind
        have he2 : (q - p) * (2 * dualW k p q i) = 2 * (q - p) * dualW k p q i := by grind
        rw [he1, he2]
      rw [h1, prodSlice_const_pow, sumSlice_mul_left]
      congr 1
      have hk1 : k = (k - 1) + 1 := by omega
      have hsplit : prodSlice (fun i => (s (i + 1)) ^ (2 * (q - p) * dualW k p q i)) 0 k =
          prodSlice (fun i => (s (i + 1)) ^ (2 * (q - p) * dualW k p q i)) 0 (k - 1) *
          (s k) ^ (2 * (q - p) * dualW k p q (k - 1)) := by
        calc prodSlice (fun i => (s (i + 1)) ^ (2 * (q - p) * dualW k p q i)) 0 k
            = prodSlice (fun i => (s (i + 1)) ^ (2 * (q - p) * dualW k p q i)) 0 ((k - 1) + 1) := by
                rw [← hk1]
          _ = prodSlice (fun i => (s (i + 1)) ^ (2 * (q - p) * dualW k p q i)) 0 (k - 1) *
              (s (0 + (k - 1) + 1)) ^ (2 * (q - p) * dualW k p q (0 + (k - 1))) := rfl
          _ = _ := by rw [Nat.zero_add, ← hk1]
      rw [hsplit]
      congr 1
      · apply prodSlice_congr
        intro i _ hlt
        have hi : i + 1 < k := by omega
        have hr := dualW_step_ratio (k := k) (p := p) (q := q) (i := i) hi
        have : 2 * (q - p) * dualW k p q i = 2 * q * dualW k p q (i + 1) := by grind
        rw [this]
      · have hleaf_exp : 2 * (q - p) * dualW k p q (k - 1) = 2 * p * dualwLeaf k p q := by
          have h1 := dual_cancel_leaf_scale (k := k) (p := p) (q := q) hk
          have hWlast : dualW k p q (k - 1) = dualw k p q (k - 1) := by
            have hd := dualw_add_dualW_succ (k := k) (p := p) (q := q) (i := k - 1) hpq (by omega)
            have hz : dualW k p q (k - 1 + 1) = 0 := by
              have hnot : ¬ (k - 1 + 1 < k) := by omega
              unfold dualW
              simp [hnot]
            rw [hz, Nat.add_zero] at hd
            exact hd.symm
          rw [hWlast]; grind
        rw [hleaf_exp]
    rw [hL, hR] at hraw
    grind
  -- Cancel the strictly positive intermediate scale product `∏_{i=0}^{k-2} s_{i+1}^{...}`
  have hMidPos :
      0 < prodSlice (fun i => (s (i + 1)) ^ (2 * q * dualW k p q (i + 1))) 0 (k - 1) :=
    prodSlice_pos (fun i _ hlt => Nat.pow_pos (hs_pos i (by omega)))
  have hEpochClean :
      a1 ^ (2 * q * sumSlice (dualW k p q) 0 k) * T ^ (2 * q * dualW k p q 0) ≤
      b1 ^ (2 * q * sumSlice (dualW k p q) 0 k) *
      prodSlice (fun i => (E i * B i) ^ (2 * q * dualW k p q i)) 0 k *
      (s k) ^ (2 * p * dualwLeaf k p q) := by
    rw [hs0] at hEpochProd
    have hrearr :
        a1 ^ (2 * q * sumSlice (dualW k p q) 0 k) * T ^ (2 * q * dualW k p q 0) *
        prodSlice (fun i => (s (i + 1)) ^ (2 * q * dualW k p q (i + 1))) 0 (k - 1) ≤
        (b1 ^ (2 * q * sumSlice (dualW k p q) 0 k) *
         prodSlice (fun i => (E i * B i) ^ (2 * q * dualW k p q i)) 0 k *
         (s k) ^ (2 * p * dualwLeaf k p q)) *
        prodSlice (fun i => (s (i + 1)) ^ (2 * q * dualW k p q (i + 1))) 0 (k - 1) := by
      calc _ ≤ _ := hEpochProd
        _ = _ := by grind
    exact Nat.le_of_mul_le_mul_right hrearr hMidPos
  -- 5. Substitute Leaf bound `s_k ^ (2 p w_leaf) ≤ S ^ (2 q w_leaf)` and `hEB`
  have hLeafPow : (s k) ^ (2 * p * dualwLeaf k p q) ≤ S ^ (2 * q * dualwLeaf k p q) := by
    have h1 := Nat.pow_le_pow_left hLeaf (2 * dualwLeaf k p q)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
    have he1 : p * (2 * dualwLeaf k p q) = 2 * p * dualwLeaf k p q := by grind
    have he2 : q * (2 * dualwLeaf k p q) = 2 * q * dualwLeaf k p q := by grind
    rwa [he1, he2] at h1
  have hCombined :
      a1 ^ (2 * q * sumSlice (dualW k p q) 0 k) *
      T ^ (2 * q * dualW k p q 0) *
      ell ^ (q * dualW k p q 0) ≤
      b1 ^ (2 * q * sumSlice (dualW k p q) 0 k) *
      S ^ (2 * q * dualLHS k p q) := by
    have hstep1 := Nat.mul_le_mul_right (ell ^ (q * dualW k p q 0)) hEpochClean
    have hstep2 :
        b1 ^ (2 * q * sumSlice (dualW k p q) 0 k) *
        prodSlice (fun i => (E i * B i) ^ (2 * q * dualW k p q i)) 0 k *
        (s k) ^ (2 * p * dualwLeaf k p q) *
        ell ^ (q * dualW k p q 0) ≤
        b1 ^ (2 * q * sumSlice (dualW k p q) 0 k) *
        S ^ (2 * q * sumSlice (dualc k p q) 0 k + 2 * q * sumSlice (dualw k p q) 0 k) *
        S ^ (2 * q * dualwLeaf k p q) := by
      have hre1 :
          b1 ^ (2 * q * sumSlice (dualW k p q) 0 k) *
          prodSlice (fun i => (E i * B i) ^ (2 * q * dualW k p q i)) 0 k *
          (s k) ^ (2 * p * dualwLeaf k p q) *
          ell ^ (q * dualW k p q 0) =
          b1 ^ (2 * q * sumSlice (dualW k p q) 0 k) *
          (prodSlice (fun i => (E i * B i) ^ (2 * q * dualW k p q i)) 0 k *
           ell ^ (q * dualW k p q 0)) *
          (s k) ^ (2 * p * dualwLeaf k p q) := by grind
      rw [hre1]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul_left _ hEB) hLeafPow
    have hSexp :
        S ^ (2 * q * sumSlice (dualc k p q) 0 k + 2 * q * sumSlice (dualw k p q) 0 k) *
        S ^ (2 * q * dualwLeaf k p q) =
        S ^ (2 * q * dualLHS k p q) := by
      rw [← Nat.pow_add]
      congr 1
      unfold dualLHS
      grind
    calc _ ≤ _ := hstep1
      _ ≤ _ := hstep2
      _ = _ := by rw [Nat.mul_assoc, hSexp]
  -- 6. Pad `a1 ≤ b1` by the exact positive gap `2 * (q - p)^k` so `sumW + gap = 2 * q^k`,
  --    then cancel the common positive exponent `2 * q^k`!
  have hPad := Nat.pow_le_pow_left ha1 (2 * q * (2 * (q - p) ^ k))
  have hPadded := Nat.mul_le_mul hPad hCombined
  have hsumW := sumSlice_dualW_add_leaf (k := k) (p := p) (q := q) hpq k 0 (by omega)
  simp only [Nat.pow_zero, Nat.mul_one] at hsumW
  have hW0 : dualW k p q 0 = 2 * p * q ^ (k - 1) := by
    have hk0 : 0 < k := by omega
    unfold dualW
    simp [hk0]
  have hLHS := dualLHS_exact (k := k) (p := p) (q := q) hk hpq
  have hqk : q * q ^ (k - 1) = q ^ k := by
    have hk1 : k = (k - 1) + 1 := by omega
    calc q * q ^ (k - 1) = q ^ (k - 1) * q := Nat.mul_comm _ _
      _ = q ^ ((k - 1) + 1) := (Nat.pow_succ _ _).symm
      _ = q ^ k := by rw [← hk1]
  have hLeftEq :
      a1 ^ (2 * q * (2 * (q - p) ^ k)) *
      (a1 ^ (2 * q * sumSlice (dualW k p q) 0 k) *
       T ^ (2 * q * dualW k p q 0) * ell ^ (q * dualW k p q 0)) =
      (a1 ^ (2 * q) * T ^ (2 * p) * ell ^ p) ^ (2 * q ^ k) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, Nat.mul_pow, Nat.mul_pow,
        ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, hW0]
    have ha_exp : 2 * q * (2 * (q - p) ^ k) + 2 * q * sumSlice (dualW k p q) 0 k =
        2 * q * (2 * q ^ k) := by rw [← Nat.mul_add, Nat.add_comm, hsumW]
    have hT_exp : 2 * q * (2 * p * q ^ (k - 1)) = 2 * p * (2 * q ^ k) := by rw [← hqk]; grind
    have hL_exp : q * (2 * p * q ^ (k - 1)) = p * (2 * q ^ k) := by rw [← hqk]; grind
    rw [ha_exp, hT_exp, hL_exp]
  have hRightEq :
      b1 ^ (2 * q * (2 * (q - p) ^ k)) *
      (b1 ^ (2 * q * sumSlice (dualW k p q) 0 k) * S ^ (2 * q * dualLHS k p q)) =
      (b1 ^ (2 * q) * S ^ (2 * q + p)) ^ (2 * q ^ k) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, hLHS]
    have hb_exp : 2 * q * (2 * (q - p) ^ k) + 2 * q * sumSlice (dualW k p q) 0 k =
        2 * q * (2 * q ^ k) := by rw [← Nat.mul_add, Nat.add_comm, hsumW]
    have hS_exp : 2 * q * ((2 * q + p) * q ^ (k - 1)) = (2 * q + p) * (2 * q ^ k) := by
      rw [← hqk]; grind
    rw [hb_exp, hS_exp]
  rw [hLeftEq, hRightEq] at hPadded
  exact nat_le_of_pow_le_pow (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hPadded

/-- **Flagship Theorem 4 (`k_level_telescoping_dual_conservation` -- Paper 14, Thm. 4.2):**
    Parametrically for EVERY nesting depth `k ≥ 1` and EVERY rational separator exponent
    `γ = p / q ∈ (0, 1)` (`0 < p < q`):
    (1) Exact cancellation of all intermediate scales `s_1, ..., s_{k-1}`, the leaf scale `s_k`,
        and all bank widths `B_1, ..., B_k`;
    (2) Exact LHS sum `dualLHS k p q = (2 q + p) · q^{k - 1}` giving exact exponent ratios
        `T_exp / LHS = 2p / (2q + p) = 2γ / (2 + γ)` and `ℓ_exp / LHS = p / (2q + p) = γ / (2 + γ)`
        (specializing identically to `2/5` and `1/5` at `p = 1, q = 2` for ALL `k ≥ 1`!);
    (3) Exact `k`-independent bound `∑_{j=1}^k j · w_j < W_1 / γ` (`p · ∑ j w_j < q · W_1`);
    (4) Full multiplicative `k`-level conservation inequality:
        `a1 ^ (2 q) · T ^ (2 p) · ell ^ p ≤ b1 ^ (2 q) · S ^ (2 q + p)` (with `k`-independent
        exponent on `c_1 = a1 / b1`!). -/
theorem k_level_telescoping_dual_conservation
    {k p q : Nat} (hk : 1 ≤ k) (hp : 0 < p) (hpq : p < q) :
    (∀ i, i + 1 < k → (q - p) * dualw k p q i = p * sumSlice (dualw k p q) (i + 1) (k - (i + 1))) ∧
    ((q - p) * dualw k p q (k - 1) = p * dualwLeaf k p q) ∧
    (∀ i, i < k → 2 * dualc k p q i = dualw k p q i + 2 * sumSlice (dualw k p q) (i + 1) (k - (i + 1))) ∧
    (dualLHS k p q = (2 * q + p) * q ^ (k - 1) ∧
     sumSlice (dualw k p q) 0 k * (2 * q + p) = dualLHS k p q * (2 * p) ∧
     sumSlice (dualwHalf k p q) 0 k * (2 * q + p) = dualLHS k p q * p ∧
     (p = 1 → q = 2 →
       sumSlice (dualw k p q) 0 k * 5 = dualLHS k p q * 2 ∧
       sumSlice (dualwHalf k p q) 0 k * 5 = dualLHS k p q * 1)) ∧
    (p * sumSlice (fun j => (j + 1) * dualw k p q j) 0 k + 2 * p * (q - p) ^ k = q * dualW k p q 0 ∧
     p * sumSlice (fun j => (j + 1) * dualw k p q j) 0 k < q * dualW k p q 0) ∧
    (∀ {S T ell a1 b1 : Nat} (s B E : Nat → Nat),
      a1 ≤ b1 → s 0 = T →
      (∀ i, i + 1 < k → 0 < s (i + 1)) →
      (∀ i, i < k → B i ≤ S) →
      (s k) ^ p ≤ S ^ q →
      (∀ i, i < k → (a1 * s i) ^ q ≤ (b1 * E i * B i) ^ q * (s (i + 1)) ^ (q - p)) →
      (∀ j, j < k → (prodSlice E 0 (j + 1)) ^ 2 * B j * ell ≤ S ^ 2) →
      a1 ^ (2 * q) * T ^ (2 * p) * ell ^ p ≤ b1 ^ (2 * q) * S ^ (2 * q + p)) := by
  have hLHS := dualLHS_exact (k := k) (p := p) (q := q) hk hpq
  have hW0 : dualW k p q 0 = 2 * p * q ^ (k - 1) := by
    have hk0 : 0 < k := by omega
    unfold dualW
    simp [hk0]
  have hsumw : sumSlice (dualw k p q) 0 k = 2 * p * q ^ (k - 1) := by
    rw [sumSlice_dualw_eq_dualW hpq k 0 (by omega), hW0]
  have hsumHalf : sumSlice (dualwHalf k p q) 0 k = p * q ^ (k - 1) := by
    have h2 : 2 * sumSlice (dualwHalf k p q) 0 k = 2 * (p * q ^ (k - 1)) := by
      rw [← sumSlice_mul_left, ← Nat.mul_assoc]; exact hsumw
    omega
  refine ⟨fun i hi => dual_cancel_intermediate_scale hpq hi,
          dual_cancel_leaf_scale hk,
          fun i hi => dual_cancel_bank_width hpq hi,
          ⟨hLHS, ?_, ?_, fun hp1 hq2 => ?_⟩,
          dual_k_independent_weighted_sum hk hp hpq,
          fun s B E ha1 hs0 hsp hBank hLeaf hEpoch hStack =>
            k_level_multiplicative_conservation hk hp hpq ha1 s B E hs0 hsp hBank hLeaf hEpoch hStack⟩
  · rw [hsumw, hLHS]; grind
  · rw [hsumHalf, hLHS]; grind
  · subst hp1; subst hq2
    rw [hsumw, hsumHalf, hLHS]
    constructor <;> grind

end TelescopingDualConservation

-- ============================================================================
-- Section 5: Hamiltonian-Path DAG Quotient Acyclicity ↔ Contiguous Intervals
--            (Paper 14, Theorem 4.3)
-- ============================================================================

section HamiltonianIntervals

/-- Nonempty directed reachability (transitive closure of a relation `R`). -/
inductive DirReach {α : Type u} (R : α → α → Prop) : α → α → Prop where
  | single {a b : α} : R a b → DirReach R a b
  | trans  {a b c : α} : DirReach R a b → DirReach R b c → DirReach R a c

/-- A directed graph is a DAG iff it has no nonempty directed cycle. -/
def IsDAG {α : Type u} (adj : α → α → Prop) : Prop :=
  ∀ x : α, ¬ DirReach adj x x

/-- Quotient region edge relation `r₁ → r₂` (`r₁ ≠ r₂`) induced by partition `π : Fin T → Fin m`. -/
def quotientEdge {T m : Nat} (adj : Fin T → Fin T → Prop) (π : Fin T → Fin m)
    (r1 r2 : Fin m) : Prop :=
  r1 ≠ r2 ∧ ∃ u v : Fin T, π u = r1 ∧ π v = r2 ∧ adj u v

/-- A partition `π` has an acyclic quotient region DAG iff `quotientEdge` has no directed cycle. -/
def IsAcyclicQuotient {T m : Nat} (adj : Fin T → Fin T → Prop) (π : Fin T → Fin m) : Prop :=
  IsDAG (quotientEdge adj π)

/-- Convexity of every fiber of `π`: if `u ≤ v ≤ w` and `π u = π w`, then `π v = π u`. -/
def FibersConvex {T m : Nat} (π : Fin T → Fin m) : Prop :=
  ∀ u v w : Fin T, u.val ≤ v.val → v.val ≤ w.val → π u = π w → π v = π u

/-- Explicit contiguous-interval characterization: every nonempty fiber `π⁻¹(r)` equals `[a, b]`. -/
def FibersExplicitIntervals {T m : Nat} (π : Fin T → Fin m) : Prop :=
  ∀ r : Fin m, (∃ x : Fin T, π x = r) →
    ∃ a b : Fin T, ∀ x : Fin T, π x = r ↔ (a.val ≤ x.val ∧ x.val ≤ b.val)

/-- Hamiltonian directed path `0 → 1 → ... → T - 1` inside `adj`. -/
def HasHamPath {T : Nat} (adj : Fin T → Fin T → Prop) : Prop :=
  ∀ (i : Nat) (hi : i + 1 < T), adj ⟨i, by omega⟩ ⟨i + 1, hi⟩

/-- Along a Hamiltonian path, `u < v` implies directed reachability `u ⇝ v`. -/
theorem hamPath_reach {T : Nat} {adj : Fin T → Fin T → Prop} (hHam : HasHamPath adj)
    {u v : Fin T} (huv : u.val < v.val) : DirReach adj u v := by
  have hgen : ∀ d (a b : Fin T), b.val = a.val + d + 1 → DirReach adj a b := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have heq1 : (⟨a.val, a.isLt⟩ : Fin T) = a := rfl
      have heq2 : (⟨a.val + 1, by omega⟩ : Fin T) = b := Fin.ext (by dsimp; omega)
      rw [← heq1, ← heq2]
      exact .single (hHam a.val (by omega))
    | succ d ih =>
      intro a b hab
      let mid : Fin T := ⟨a.val + d + 1, by omega⟩
      have h1 : DirReach adj a mid := ih a mid rfl
      have h2 : adj mid b := by
        have heq : (⟨a.val + d + 1 + 1, by omega⟩ : Fin T) = b := Fin.ext (by dsimp; omega)
        rw [← heq]
        exact hHam (a.val + d + 1) (by omega)
      exact .trans h1 (.single h2)
  exact hgen (v.val - u.val - 1) u v (by omega)

/-- In ANY DAG containing the Hamiltonian path `0 → ... → T - 1`, every edge goes strictly forward. -/
theorem dag_hamPath_edges_forward {T : Nat} {adj : Fin T → Fin T → Prop}
    (hDAG : IsDAG adj) (hHam : HasHamPath adj) {u v : Fin T} (huv : adj u v) :
    u.val < v.val := by
  by_cases hlt : u.val < v.val
  · exact hlt
  · exfalso
    by_cases heq : u.val = v.val
    · have : u = v := Fin.ext heq
      subst this
      exact hDAG u (.single huv)
    · have hback : v.val < u.val := by omega
      exact hDAG u (.trans (.single huv) (hamPath_reach hHam hback))

/-- Along a Hamiltonian path, for any `u ≤ v`, either `π u = π v` or `π u ⇝ π v` in the quotient. -/
theorem hamPath_quotient_reach {T m : Nat} {adj : Fin T → Fin T → Prop} (hHam : HasHamPath adj)
    (π : Fin T → Fin m) {u v : Fin T} (huv : u.val ≤ v.val) :
    π u = π v ∨ DirReach (quotientEdge adj π) (π u) (π v) := by
  have hgen : ∀ d (a b : Fin T), b.val = a.val + d →
      π a = π b ∨ DirReach (quotientEdge adj π) (π a) (π b) := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      left; exact congrArg π (Fin.ext (by omega))
    | succ d ih =>
      intro a b hab
      let prev : Fin T := ⟨a.val + d, by omega⟩
      have hstep : adj prev b := by
        have heq : (⟨a.val + d + 1, by omega⟩ : Fin T) = b := Fin.ext (by dsimp; omega)
        rw [← heq]
        exact hHam (a.val + d) (by omega)
      cases ih a prev rfl with
      | inl heq =>
        by_cases hpb : π prev = π b
        · left; exact heq.trans hpb
        · right
          rw [heq]
          exact .single ⟨hpb, prev, b, rfl, rfl, hstep⟩
      | inr hreach =>
        by_cases hpb : π prev = π b
        · right; rw [← hpb]; exact hreach
        · right; exact .trans hreach (.single ⟨hpb, prev, b, rfl, rfl, hstep⟩)
  exact hgen (v.val - u.val) u v (by omega)

/-- Constructive minimum element of a nonempty decidable subset of `Fin T`. -/
def findMinFin {T : Nat} (p : Fin T → Bool) : (n : Nat) → n ≤ T → Option (Fin T)
  | 0, _ => none
  | n + 1, hn =>
    match findMinFin p n (Nat.le_of_succ_le hn) with
    | some x => some x
    | none => if p ⟨n, hn⟩ then some ⟨n, hn⟩ else none

/-- Constructive maximum element of a nonempty decidable subset of `Fin T`. -/
def findMaxFin {T : Nat} (p : Fin T → Bool) : (n : Nat) → n ≤ T → Option (Fin T)
  | 0, _ => none
  | n + 1, hn =>
    if p ⟨n, hn⟩ then some ⟨n, hn⟩
    else findMaxFin p n (Nat.le_of_succ_le hn)

theorem findMinFin_spec {T : Nat} (p : Fin T → Bool) :
    ∀ (n : Nat) (hn : n ≤ T),
      (∀ x : Fin T, x.val < n → p x = true →
        ∃ a : Fin T, findMinFin p n hn = some a ∧ a.val < n ∧ p a = true ∧
          ∀ y : Fin T, y.val < n → p y = true → a.val ≤ y.val) := by
  intro n
  induction n with
  | zero => intro _ _ hx; omega
  | succ n ih =>
    intro hn x hxn hpx
    by_cases hex : ∃ z : Fin T, z.val < n ∧ p z = true
    · obtain ⟨z, hzn, hpz⟩ := hex
      obtain ⟨a, hfind, han, hpa, hmin⟩ := ih (Nat.le_of_succ_le hn) z hzn hpz
      refine ⟨a, ?_, by omega, hpa, fun y hyn hpy => ?_⟩
      · simp [findMinFin, hfind]
      · by_cases hylt : y.val < n
        · exact hmin y hylt hpy
        · omega
    · have hnone : findMinFin p n (Nat.le_of_succ_le hn) = none := by
        cases hf : findMinFin p n (Nat.le_of_succ_le hn) with
        | none => rfl
        | some a =>
          -- impossible since findMinFin only returns elements satisfying p with val < n
          exfalso
          have hsound : ∀ (k : Nat) (hk : k ≤ T) (u : Fin T),
              findMinFin p k hk = some u → u.val < k ∧ p u = true := by
            intro k
            induction k with
            | zero => intro _ _ h; simp [findMinFin] at h
            | succ k ihk =>
              intro hk u hu
              simp only [findMinFin] at hu
              cases hf' : findMinFin p k (Nat.le_of_succ_le hk) with
              | some v =>
                rw [hf'] at hu
                injection hu with huv
                subst huv
                have ⟨h1, h2⟩ := ihk (Nat.le_of_succ_le hk) v hf'
                exact ⟨by omega, h2⟩
              | none =>
                rw [hf'] at hu
                by_cases hpk : p ⟨k, hk⟩ = true
                · simp only [hpk] at hu
                  injection hu with huv
                  subst huv
                  exact ⟨by dsimp; omega, hpk⟩
                · simp only [hpk] at hu
                  cases hu
          have ⟨ha1, ha2⟩ := hsound n (Nat.le_of_succ_le hn) a hf
          exact hex ⟨a, ha1, ha2⟩
      have hxn_eq : x.val = n := by
        by_cases hlt : x.val < n
        · exact False.elim (hex ⟨x, hlt, hpx⟩)
        · omega
      have hx_eq : x = ⟨n, hn⟩ := Fin.ext hxn_eq
      subst hx_eq
      refine ⟨⟨n, hn⟩, ?_, by dsimp; omega, hpx, fun y hyn hpy => ?_⟩
      · simp [findMinFin, hnone, hpx]
      · by_cases hlt : y.val < n
        · exact False.elim (hex ⟨y, hlt, hpy⟩)
        · dsimp; omega

theorem findMaxFin_spec {T : Nat} (p : Fin T → Bool) :
    ∀ (n : Nat) (hn : n ≤ T),
      (∀ x : Fin T, x.val < n → p x = true →
        ∃ b : Fin T, findMaxFin p n hn = some b ∧ b.val < n ∧ p b = true ∧
          ∀ y : Fin T, y.val < n → p y = true → y.val ≤ b.val) := by
  intro n
  induction n with
  | zero => intro _ _ hx; omega
  | succ n ih =>
    intro hn x hxn hpx
    by_cases hpn : p ⟨n, hn⟩ = true
    · refine ⟨⟨n, hn⟩, ?_, by dsimp; omega, hpn, fun y hyn _ => by dsimp; omega⟩
      simp [findMaxFin, hpn]
    · have hxn_lt : x.val < n := by
        by_cases heq : x.val = n
        · have : x = ⟨n, hn⟩ := Fin.ext heq
          subst this; exact False.elim (hpn hpx)
        · omega
      obtain ⟨b, hfind, hbn, hpb, hmax⟩ := ih (Nat.le_of_succ_le hn) x hxn_lt hpx
      refine ⟨b, ?_, by omega, hpb, fun y hyn hpy => ?_⟩
      · simp [findMaxFin, hpn, hfind]
      · by_cases heq : y.val = n
        · have : y = ⟨n, hn⟩ := Fin.ext heq
          subst this; exact False.elim (hpn hpy)
        · exact hmax y (by omega) hpy

/-- Constructive equivalence: fiber convexity ↔ every nonempty fiber is an explicit `[a, b]`. -/
theorem fibersConvex_iff_explicitIntervals {T m : Nat} (π : Fin T → Fin m) :
    FibersConvex π ↔ FibersExplicitIntervals π := by
  constructor
  · intro hconv r ⟨x, hxr⟩
    let p : Fin T → Bool := fun z => decide (π z = r)
    have hpx : p x = true := by simp [p, hxr]
    obtain ⟨a, _, _, hpa, hmin⟩ := findMinFin_spec p T (Nat.le_refl T) x x.isLt hpx
    obtain ⟨b, _, _, hpb, hmax⟩ := findMaxFin_spec p T (Nat.le_refl T) x x.isLt hpx
    have har : π a = r := by simpa [p] using hpa
    have hbr : π b = r := by simpa [p] using hpb
    refine ⟨a, b, fun z => ⟨fun hzr => ?_, fun ⟨haz, hzb⟩ => ?_⟩⟩
    · have hpz : p z = true := by simp [p, hzr]
      exact ⟨hmin z z.isLt hpz, hmax z z.isLt hpz⟩
    · have := hconv a z b haz hzb (har.trans hbr.symm)
      exact this.trans har
  · intro hint u v w huv hvw huw
    obtain ⟨a, b, hab⟩ := hint (π u) ⟨u, rfl⟩
    have ⟨hau, _⟩ := (hab u).mp rfl
    have ⟨_, hwb⟩ := (hab w).mp huw.symm
    exact (hab v).mpr ⟨Nat.le_trans hau huv, Nat.le_trans hvw hwb⟩

/-- **Flagship Theorem 5 (`hamiltonian_acyclic_region_iff_interval` -- Paper 14, Thm. 4.3):**
    For ANY finite DAG `(Fin T, adj)` containing the Hamiltonian directed path `0 → 1 → ... → T - 1`
    and ANY region partition `π : Fin T → Fin m`:
    (1) Every edge of `adj` goes strictly forward (`u.val < v.val`);
    (2) `IsAcyclicQuotient adj π ↔ FibersConvex π`;
    (3) `IsAcyclicQuotient adj π ↔ FibersExplicitIntervals π` (every nonempty fiber `π⁻¹(r)`
        is a literal contiguous interval `[a, b] ⊆ Fin T`). -/
theorem hamiltonian_acyclic_region_iff_interval
    {T m : Nat} (adj : Fin T → Fin T → Prop) (hDAG : IsDAG adj) (hHam : HasHamPath adj)
    (π : Fin T → Fin m) :
    (∀ u v, adj u v → u.val < v.val) ∧
    (IsAcyclicQuotient adj π ↔ FibersConvex π) ∧
    (IsAcyclicQuotient adj π ↔ FibersExplicitIntervals π) := by
  have hfwd : ∀ u v, adj u v → u.val < v.val :=
    fun _ _ huv => dag_hamPath_edges_forward hDAG hHam huv
  have hiff : IsAcyclicQuotient adj π ↔ FibersConvex π := by
    constructor
    · intro hacyc u v w huv hvw huw
      by_cases hvu : π v = π u
      · exact hvu
      · exfalso
        have h1 : DirReach (quotientEdge adj π) (π u) (π v) := by
          cases hamPath_quotient_reach hHam π huv with
          | inl heq => exact False.elim (hvu heq.symm)
          | inr hr => exact hr
        have h2 : DirReach (quotientEdge adj π) (π v) (π u) := by
          rw [huw]
          cases hamPath_quotient_reach hHam π hvw with
          | inl heq => exact False.elim (hvu (heq.trans huw.symm))
          | inr hr => exact hr
        exact hacyc (π u) (.trans h1 h2)
    · intro hconv r hcyc
      -- Every quotient edge `r1 → r2` strictly separates ALL of `π⁻¹(r1)` below ALL of `π⁻¹(r2)`
      have hedge_sep : ∀ {r1 r2 : Fin m}, quotientEdge adj π r1 r2 →
          (∃ x, π x = r1) ∧ (∃ y, π y = r2) ∧
          (∀ x y : Fin T, π x = r1 → π y = r2 → x.val < y.val) := by
        rintro r1 r2 ⟨hne, u, v, hu, hv, huv⟩
        have huv_lt : u.val < v.val := hfwd u v huv
        refine ⟨⟨u, hu⟩, ⟨v, hv⟩, fun x y hx hy => ?_⟩
        by_cases hxy : x.val < y.val
        · exact hxy
        · exfalso
          by_cases huy : u.val < y.val
          · have hpy := hconv u y x (by omega) (by omega) (hu.trans hx.symm)
            exact hne (hu.symm.trans (hpy.symm.trans hy))
          · have hpu := hconv y u v (by omega) (by omega) (hy.trans hv.symm)
            exact hne (hu.symm.trans (hpu.trans hy))
      -- Induct on `DirReach` to extend strict fiber separation along any directed path
      have hreach_sep : ∀ {r1 r2 : Fin m}, DirReach (quotientEdge adj π) r1 r2 →
          (∃ x, π x = r1) ∧ (∀ x y : Fin T, π x = r1 → π y = r2 → x.val < y.val) := by
        intro r1 r2 hr
        induction hr with
        | single he =>
          have ⟨hx, _, hsep⟩ := hedge_sep he
          exact ⟨hx, hsep⟩
        | @trans a b c hab hbc iha ihb =>
          obtain ⟨⟨xa, hxa⟩, hsepA⟩ := iha
          obtain ⟨⟨xb, hxb⟩, hsepB⟩ := ihb
          refine ⟨⟨xa, hxa⟩, fun x z hx hz => ?_⟩
          exact Nat.lt_trans (hsepA x xb hx hxb) (hsepB xb z hxb hz)
      obtain ⟨⟨x, hx⟩, hsep⟩ := hreach_sep hcyc
      exact Nat.lt_irrefl x.val (hsep x x hx hx)
  exact ⟨hfwd, hiff, hiff.trans (fibersConvex_iff_explicitIntervals π)⟩

end HamiltonianIntervals

-- ============================================================================
-- Section 6: Blocker-Graph Greedy Sweep & Exact Pathwidth `pw(H) ≤ h - 1`
--            for Proper `h`-Level Planar Graphs (Paper 14, Lemma 4.5)
-- ============================================================================

section BlockerGraphPathwidth

/-- Vertex of a proper `h`-level graph with layer widths `w : Fin h → Nat`. -/
abbrev LVertex {h : Nat} (w : Fin h → Nat) := (t : Fin h) × Fin (w t)

/-- Duplicate-free list predicate (pure core, zero Mathlib). -/
inductive ListNodup {α : Type u} : List α → Prop where
  | nil : ListNodup []
  | cons {a : α} {l : List α} : a ∉ l → ListNodup l → ListNodup (a :: l)

/-- Computable Boolean existential quantifier over `Fin n`. -/
def anyFinPrefix (n : Nat) (p : Fin n → Bool) : (m : Nat) → m ≤ n → Bool
  | 0, _ => false
  | m + 1, hm => anyFinPrefix n p m (Nat.le_of_succ_le hm) || p ⟨m, hm⟩

def anyFin (n : Nat) (p : Fin n → Bool) : Bool :=
  anyFinPrefix n p n (Nat.le_refl n)

theorem anyFinPrefix_eq_true_iff (n : Nat) (p : Fin n → Bool) :
    ∀ (m : Nat) (hm : m ≤ n),
      anyFinPrefix n p m hm = true ↔ ∃ i : Fin n, i.val < m ∧ p i = true := by
  intro m
  induction m with
  | zero =>
    intro _
    constructor
    · intro h; simp [anyFinPrefix] at h
    · rintro ⟨i, hi, _⟩; omega
  | succ m ih =>
    intro hm
    simp only [anyFinPrefix, Bool.or_eq_true, ih (Nat.le_of_succ_le hm)]
    constructor
    · rintro (⟨i, hi, hpi⟩ | hpm)
      · exact ⟨i, by omega, hpi⟩
      · exact ⟨⟨m, hm⟩, by dsimp; omega, hpm⟩
    · rintro ⟨i, hi, hpi⟩
      by_cases hlt : i.val < m
      · exact Or.inl ⟨i, hlt, hpi⟩
      · have heq : i = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
        subst heq
        exact Or.inr hpi

theorem anyFin_eq_true_iff (n : Nat) (p : Fin n → Bool) :
    anyFin n p = true ↔ ∃ i : Fin n, p i = true := by
  unfold anyFin
  rw [anyFinPrefix_eq_true_iff]
  constructor
  · rintro ⟨i, _, hpi⟩; exact ⟨i, hpi⟩
  · rintro ⟨i, hpi⟩; exact ⟨i, i.isLt, hpi⟩

/-- Sum of `f : Fin h → Nat` over `[0, m)`. -/
def sumFinPrefix {h : Nat} (f : Fin h → Nat) : (m : Nat) → m ≤ h → Nat
  | 0, _ => 0
  | m + 1, hm => sumFinPrefix f m (Nat.le_of_succ_le hm) + f ⟨m, hm⟩

def sumFin {h : Nat} (f : Fin h → Nat) : Nat :=
  sumFinPrefix f h (Nat.le_refl h)

/-- Pointwise update of `c : Fin h → Nat` at level `t0`. -/
def updateFin {h : Nat} (c : Fin h → Nat) (t0 : Fin h) (v : Nat) (t : Fin h) : Nat :=
  if t = t0 then v else c t

theorem sumFinPrefix_zero {h : Nat} :
    ∀ (m : Nat) (hm : m ≤ h), sumFinPrefix (fun _ : Fin h => 0) m hm = 0 := by
  intro m; induction m with
  | zero => intro _; rfl
  | succ m ih => intro hm; simp [sumFinPrefix, ih (Nat.le_of_succ_le hm)]

theorem sumFin_zero {h : Nat} : sumFin (fun _ : Fin h => 0) = 0 :=
  sumFinPrefix_zero h (Nat.le_refl h)

theorem sumFinPrefix_le {h : Nat} {f g : Fin h → Nat} (hle : ∀ t, f t ≤ g t) :
    ∀ (m : Nat) (hm : m ≤ h), sumFinPrefix f m hm ≤ sumFinPrefix g m hm := by
  intro m; induction m with
  | zero => intro _; exact Nat.le_refl 0
  | succ m ih =>
    intro hm
    simp only [sumFinPrefix]
    exact Nat.add_le_add (ih (Nat.le_of_succ_le hm)) (hle ⟨m, hm⟩)

theorem sumFin_le {h : Nat} {f g : Fin h → Nat} (hle : ∀ t, f t ≤ g t) :
    sumFin f ≤ sumFin g :=
  sumFinPrefix_le hle h (Nat.le_refl h)

theorem sumFinPrefix_lt_of_exists_lt {h : Nat} {f g : Fin h → Nat} (hle : ∀ t, f t ≤ g t) :
    ∀ (m : Nat) (hm : m ≤ h) (t : Fin h), t.val < m → f t < g t →
      sumFinPrefix f m hm < sumFinPrefix g m hm := by
  intro m
  induction m with
  | zero => intro _ _ ht; omega
  | succ m ih =>
    intro hm t ht hlt
    simp only [sumFinPrefix]
    by_cases htm : t.val < m
    · have h1 := ih (Nat.le_of_succ_le hm) t htm hlt
      have h2 := hle ⟨m, hm⟩
      omega
    · have heq : t = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
      subst heq
      have h1 := sumFinPrefix_le hle m (Nat.le_of_succ_le hm)
      omega

theorem sumFin_lt_of_exists_lt {h : Nat} {f g : Fin h → Nat} (hle : ∀ t, f t ≤ g t)
    {t : Fin h} (hlt : f t < g t) : sumFin f < sumFin g :=
  sumFinPrefix_lt_of_exists_lt hle h (Nat.le_refl h) t t.isLt hlt

theorem exists_lt_of_sumFinPrefix_lt {h : Nat} {f g : Fin h → Nat} :
    ∀ (m : Nat) (hm : m ≤ h),
      sumFinPrefix f m hm < sumFinPrefix g m hm → ∃ t : Fin h, t.val < m ∧ f t < g t := by
  intro m
  induction m with
  | zero => intro _ hlt; simp [sumFinPrefix] at hlt
  | succ m ih =>
    intro hm hlt
    simp only [sumFinPrefix] at hlt
    by_cases hcur : f ⟨m, hm⟩ < g ⟨m, hm⟩
    · exact ⟨⟨m, hm⟩, by dsimp; omega, hcur⟩
    · have hprev : sumFinPrefix f m (Nat.le_of_succ_le hm) <
                   sumFinPrefix g m (Nat.le_of_succ_le hm) := by omega
      obtain ⟨t, htm, hft⟩ := ih (Nat.le_of_succ_le hm) hprev
      exact ⟨t, by omega, hft⟩

theorem exists_lt_of_sumFin_lt {h : Nat} {f g : Fin h → Nat}
    (hlt : sumFin f < sumFin g) : ∃ t : Fin h, f t < g t := by
  obtain ⟨t, _, hft⟩ := exists_lt_of_sumFinPrefix_lt h (Nat.le_refl h) hlt
  exact ⟨t, hft⟩

theorem sumFin_eq_implies_eq {h : Nat} {f g : Fin h → Nat}
    (hle : ∀ t, f t ≤ g t) (heq : sumFin f = sumFin g) : ∀ t, f t = g t := by
  intro t
  by_cases hlt : f t < g t
  · have := sumFin_lt_of_exists_lt hle hlt
    omega
  · have := hle t; omega

theorem sumFinPrefix_update_succ {h : Nat} (c : Fin h → Nat) (t0 : Fin h) :
    ∀ (m : Nat) (hm : m ≤ h),
      sumFinPrefix (updateFin c t0 (c t0 + 1)) m hm =
        sumFinPrefix c m hm + if t0.val < m then 1 else 0 := by
  intro m
  induction m with
  | zero => intro _; simp [sumFinPrefix]
  | succ m ih =>
    intro hm
    simp only [sumFinPrefix, ih (Nat.le_of_succ_le hm), updateFin]
    by_cases htm : t0.val < m
    · have hne : (⟨m, hm⟩ : Fin h) ≠ t0 := by
        intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      have htm1 : t0.val < m + 1 := by omega
      simp only [hne, htm, htm1, ↓reduceIte]
      omega
    · by_cases heq : t0.val = m
      · have hfeq : (⟨m, hm⟩ : Fin h) = t0 := Fin.ext heq.symm
        have htm1 : t0.val < m + 1 := by omega
        simp only [hfeq, htm, htm1, ↓reduceIte]
        omega
      · have hne : (⟨m, hm⟩ : Fin h) ≠ t0 := by
          intro h; apply heq; exact (congrArg Fin.val h).symm
        have htm1 : ¬ (t0.val < m + 1) := by omega
        simp only [hne, htm, htm1, ↓reduceIte]
        omega

theorem sumFin_update_succ {h : Nat} (c : Fin h → Nat) (t0 : Fin h) :
    sumFin (updateFin c t0 (c t0 + 1)) = sumFin c + 1 := by
  unfold sumFin
  rw [sumFinPrefix_update_succ]
  simp only [t0.isLt, ↓reduceIte]

/-- Non-crossing monotonicity condition for a proper `h`-level planar graph:
    for all consecutive layers `t, t+1`, `i₁ < i₂ → j₁ ≤ j₂`. -/
def NonCrossing {h : Nat} (w : Fin h → Nat)
    (adj : (t : Nat) → (ht : t + 1 < h) → Fin (w ⟨t, by omega⟩) → Fin (w ⟨t + 1, ht⟩) → Bool) : Prop :=
  ∀ (t : Nat) (ht : t + 1 < h)
    (i1 i2 : Fin (w ⟨t, by omega⟩)) (j1 j2 : Fin (w ⟨t + 1, ht⟩)),
    adj t ht i1 j1 = true → adj t ht i2 j2 = true →
    i1.val < i2.val → j1.val ≤ j2.val

/-- Valid frontier state `c : Fin h → Nat`: every cursor stays within `[0, w t]`. -/
def ValidState {h : Nat} (w : Fin h → Nat) (c : Fin h → Nat) : Prop :=
  ∀ t : Fin h, c t ≤ w t

/-- Active level `t` is blocked upward (`t → t + 1`) iff `v_{t, c_t}` connects to some `v_{t+1, j}`
    with `j > c_{t+1}`. -/
def blockedUp {h : Nat} (w : Fin h → Nat)
    (adj : (t : Nat) → (ht : t + 1 < h) → Fin (w ⟨t, by omega⟩) → Fin (w ⟨t + 1, ht⟩) → Bool)
    (c : Fin h → Nat) (t : Fin h) : Bool :=
  if hlt : c t < w t then
    if ht : t.val + 1 < h then
      anyFin (w ⟨t.val + 1, ht⟩) (fun j =>
        decide (c ⟨t.val + 1, ht⟩ < j.val) && adj t.val ht ⟨c t, hlt⟩ j)
    else false
  else false

/-- Active level `t` is blocked downward (`t → t - 1`) iff `v_{t, c_t}` connects to some `v_{t-1, i}`
    with `i > c_{t-1}`. -/
def blockedDown {h : Nat} (w : Fin h → Nat)
    (adj : (t : Nat) → (ht : t + 1 < h) → Fin (w ⟨t, by omega⟩) → Fin (w ⟨t + 1, ht⟩) → Bool)
    (c : Fin h → Nat) (t : Fin h) : Bool :=
  if hlt : c t < w t then
    if h0 : 0 < t.val then
      let t' : Nat := t.val - 1
      have ht' : t' + 1 < h := by omega
      have hteq : (⟨t' + 1, ht'⟩ : Fin h) = t := Fin.ext (by dsimp [t']; omega)
      anyFin (w ⟨t', by omega⟩) (fun i =>
        decide (c ⟨t', by omega⟩ < i.val) &&
        adj t' ht' i ⟨c ⟨t' + 1, ht'⟩, by rw [hteq]; exact hlt⟩)
    else false
  else false

/-- Computable predicate: `t` is an active unblocked sink of the Blocker Graph. -/
def isSink {h : Nat} (w : Fin h → Nat)
    (adj : (t : Nat) → (ht : t + 1 < h) → Fin (w ⟨t, by omega⟩) → Fin (w ⟨t + 1, ht⟩) → Bool)
    (c : Fin h → Nat) (t : Fin h) : Bool :=
  decide (c t < w t) && !blockedUp w adj c t && !blockedDown w adj c t

/-- Characterization of `blockedUp = true`. -/
theorem blockedUp_eq_true_iff {h : Nat} (w : Fin h → Nat)
    (adj : (t : Nat) → (ht : t + 1 < h) → Fin (w ⟨t, by omega⟩) → Fin (w ⟨t + 1, ht⟩) → Bool)
    (c : Fin h → Nat) (t : Fin h) :
    blockedUp w adj c t = true ↔
      ∃ (hlt : c t < w t) (ht : t.val + 1 < h) (j : Fin (w ⟨t.val + 1, ht⟩)),
        c ⟨t.val + 1, ht⟩ < j.val ∧ adj t.val ht ⟨c t, hlt⟩ j = true := by
  by_cases hlt : c t < w t
  · by_cases ht : t.val + 1 < h
    · have hL : blockedUp w adj c t =
          anyFin (w ⟨t.val + 1, ht⟩) (fun j =>
            decide (c ⟨t.val + 1, ht⟩ < j.val) && adj t.val ht ⟨c t, hlt⟩ j) := by
        unfold blockedUp
        simp only [hlt, ht, ↓reduceDIte]
      rw [hL, anyFin_eq_true_iff]
      constructor
      · rintro ⟨j, hj⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
        exact ⟨hlt, ht, j, hj.1, hj.2⟩
      · rintro ⟨_, _, j, hcj, hadj⟩
        refine ⟨j, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hcj, hadj⟩
    · have hL : blockedUp w adj c t = false := by
        unfold blockedUp
        simp only [hlt, ht, ↓reduceDIte]
      rw [hL]
      constructor
      · intro h; cases h
      · rintro ⟨_, ht', _⟩; exact False.elim (ht ht')
  · have hL : blockedUp w adj c t = false := by
      unfold blockedUp
      simp only [hlt, ↓reduceDIte]
    rw [hL]
    constructor
    · intro h; cases h
    · rintro ⟨hlt', _⟩; exact False.elim (hlt hlt')

/-- Characterization of `blockedDown = true` at level `t + 1`. -/
theorem blockedDown_succ_eq_true_iff {h : Nat} (w : Fin h → Nat)
    (adj : (t : Nat) → (ht : t + 1 < h) → Fin (w ⟨t, by omega⟩) → Fin (w ⟨t + 1, ht⟩) → Bool)
    (c : Fin h → Nat) (t : Nat) (ht : t + 1 < h) :
    blockedDown w adj c ⟨t + 1, ht⟩ = true ↔
      ∃ (hlt : c ⟨t + 1, ht⟩ < w ⟨t + 1, ht⟩) (i : Fin (w ⟨t, by omega⟩)),
        c ⟨t, by omega⟩ < i.val ∧ adj t ht i ⟨c ⟨t + 1, ht⟩, hlt⟩ = true := by
  by_cases hlt : c ⟨t + 1, ht⟩ < w ⟨t + 1, ht⟩
  · have h0 : 0 < (⟨t + 1, ht⟩ : Fin h).val := by dsimp; omega
    have hL : blockedDown w adj c ⟨t + 1, ht⟩ =
        anyFin (w ⟨t, by omega⟩) (fun i =>
          decide (c ⟨t, by omega⟩ < i.val) && adj t ht i ⟨c ⟨t + 1, ht⟩, hlt⟩) := by
      unfold blockedDown
      simp only [hlt, h0, ↓reduceDIte]
      rfl
    rw [hL, anyFin_eq_true_iff]
    constructor
    · rintro ⟨i, hi⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨hlt, i, hi.1, hi.2⟩
    · rintro ⟨_, i, hci, hadj⟩
      refine ⟨i, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hci, hadj⟩
  · have hL : blockedDown w adj c ⟨t + 1, ht⟩ = false := by
      unfold blockedDown
      simp only [hlt, ↓reduceDIte]
    rw [hL]
    constructor
    · intro h; cases h
    · rintro ⟨hlt', _⟩; exact False.elim (hlt hlt')

/-- **No 2-Cycles Lemma (Paper 14, Lemma 4.5 core):** Non-crossing monotonicity forbids
    simultaneous blocking `t → t + 1` and `t + 1 → t`! -/
theorem blocker_no_two_cycle {h : Nat} (w : Fin h → Nat)
    (adj : (t : Nat) → (ht : t + 1 < h) → Fin (w ⟨t, by omega⟩) → Fin (w ⟨t + 1, ht⟩) → Bool)
    (hnc : NonCrossing w adj) (c : Fin h → Nat) (t : Nat) (ht : t + 1 < h) :
    ¬ (blockedUp w adj c ⟨t, by omega⟩ = true ∧ blockedDown w adj c ⟨t + 1, ht⟩ = true) := by
  rintro ⟨hup, hdown⟩
  obtain ⟨hlt1, ht1, j1, hcj1, hadj1⟩ := (blockedUp_eq_true_iff w adj c ⟨t, by omega⟩).mp hup
  obtain ⟨hlt2, i2, hci2, hadj2⟩ := (blockedDown_succ_eq_true_iff w adj c t ht).mp hdown
  have hle := hnc t ht ⟨c ⟨t, by omega⟩, hlt1⟩ i2 j1 ⟨c ⟨t + 1, ht⟩, hlt2⟩ hadj1 hadj2 hci2
  dsimp at hcj1 hle
  omega

/-- Find the first `t : Fin h` satisfying `p t = true`. -/
def findFirstFinPrefix {h : Nat} (p : Fin h → Bool) : (m : Nat) → m ≤ h → Option (Fin h)
  | 0, _ => none
  | m + 1, hm =>
    match findFirstFinPrefix p m (Nat.le_of_succ_le hm) with
    | some t => some t
    | none => if p ⟨m, hm⟩ then some ⟨m, hm⟩ else none

def findFirstFin {h : Nat} (p : Fin h → Bool) : Option (Fin h) :=
  findFirstFinPrefix p h (Nat.le_refl h)

theorem findFirstFinPrefix_some {h : Nat} (p : Fin h → Bool) :
    ∀ (m : Nat) (hm : m ≤ h) (t : Fin h),
      findFirstFinPrefix p m hm = some t →
      t.val < m ∧ p t = true ∧ ∀ t' : Fin h, t'.val < t.val → p t' = false := by
  intro m
  induction m with
  | zero => intro _ _ h; simp [findFirstFinPrefix] at h
  | succ m ih =>
    intro hm t ht
    simp only [findFirstFinPrefix] at ht
    cases hf : findFirstFinPrefix p m (Nat.le_of_succ_le hm) with
    | some u =>
      rw [hf] at ht
      injection ht with hut
      subst hut
      have ⟨h1, h2, h3⟩ := ih (Nat.le_of_succ_le hm) u hf
      exact ⟨by omega, h2, h3⟩
    | none =>
      rw [hf] at ht
      by_cases hpm : p ⟨m, hm⟩ = true
      · simp only [hpm] at ht
        injection ht with hmt
        subst hmt
        refine ⟨by dsimp; omega, hpm, fun t' ht' => ?_⟩
        -- show p t' = false since findFirstFinPrefix p m = none
        have hnone_all : ∀ (k : Nat) (hk : k ≤ h),
            findFirstFinPrefix p k hk = none → ∀ z : Fin h, z.val < k → p z = false := by
          intro k
          induction k with
          | zero => intro _ _ _ hz; omega
          | succ k ihk =>
            intro hk hkn z hz
            simp only [findFirstFinPrefix] at hkn
            cases hfk : findFirstFinPrefix p k (Nat.le_of_succ_le hk) with
            | some _ => rw [hfk] at hkn; cases hkn
            | none =>
              rw [hfk] at hkn
              by_cases hpk : p ⟨k, hk⟩ = true
              · simp only [hpk] at hkn; cases hkn
              · by_cases hzk : z.val < k
                · exact ihk (Nat.le_of_succ_le hk) hfk z hzk
                · have : z = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
                  subst this
                  cases hval : p ⟨k, hk⟩ with
                  | false => rfl
                  | true => exact False.elim (hpk hval)
        exact hnone_all m (Nat.le_of_succ_le hm) hf t' (by dsimp at ht'; exact ht')
      · simp only [hpm] at ht; cases ht

theorem findFirstFinPrefix_exists {h : Nat} (p : Fin h → Bool) :
    ∀ (m : Nat) (hm : m ≤ h) (t : Fin h), t.val < m → p t = true →
      ∃ t0 : Fin h, findFirstFinPrefix p m hm = some t0 := by
  intro m
  induction m with
  | zero => intro _ _ ht; omega
  | succ m ih =>
    intro hm t ht hpt
    simp only [findFirstFinPrefix]
    cases hf : findFirstFinPrefix p m (Nat.le_of_succ_le hm) with
    | some u => exact ⟨u, rfl⟩
    | none =>
      by_cases htm : t.val < m
      · obtain ⟨u, hu⟩ := ih (Nat.le_of_succ_le hm) t htm hpt
        rw [hf] at hu; cases hu
      · have heq : t = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
        subst heq
        exact ⟨⟨m, hm⟩, by simp [hpt]⟩

/-- Computable sink selector for the Blocker Graph. -/
def findSink {h : Nat} (w : Fin h → Nat)
    (adj : (t : Nat) → (ht : t + 1 < h) → Fin (w ⟨t, by omega⟩) → Fin (w ⟨t + 1, ht⟩) → Bool)
    (c : Fin h → Nat) : Option (Fin h) :=
  findFirstFin (isSink w adj c)

/-- **Constructive Sink Existence Lemma:** Whenever `sumFin c < sumFin w` (at least one active
    level exists), the acyclic Blocker Graph admits an active unblocked sink, so `findSink`
    always returns `some t*` with `isSink w adj c t* = true`. -/
theorem findSink_exists {h : Nat} (w : Fin h → Nat)
    (adj : (t : Nat) → (ht : t + 1 < h) → Fin (w ⟨t, by omega⟩) → Fin (w ⟨t + 1, ht⟩) → Bool)
    (hnc : NonCrossing w adj) (c : Fin h → Nat)
    (hact : ∃ t : Fin h, c t < w t) :
    ∃ tstar : Fin h, findSink w adj c = some tstar ∧
      c tstar < w tstar ∧
      blockedUp w adj c tstar = false ∧
      blockedDown w adj c tstar = false := by
  -- 1. Find the smallest active level `t0`; its `blockedDown` MUST be `false`.
  obtain ⟨t_any, ht_any⟩ := hact
  obtain ⟨t0, ht0_find⟩ :=
    findFirstFinPrefix_exists (fun t => decide (c t < w t)) h (Nat.le_refl h) t_any t_any.isLt
      (by simp [ht_any])
  have ⟨_, ht0_act_b, ht0_min⟩ :=
    findFirstFinPrefix_some (fun t => decide (c t < w t)) h (Nat.le_refl h) t0 ht0_find
  have ht0_act : c t0 < w t0 := by simpa using ht0_act_b
  have ht0_down : blockedDown w adj c t0 = false := by
    cases hd : blockedDown w adj c t0 with
    | false => rfl
    | true =>
      exfalso
      cases h0 : t0.val with
      | zero =>
        unfold blockedDown at hd
        have hn0 : ¬ (0 < t0.val) := by omega
        simp only [ht0_act, hn0, ↓reduceDIte] at hd
        cases hd
      | succ prev =>
        have hprev : prev + 1 < h := by omega
        have heq : t0 = ⟨prev + 1, hprev⟩ := Fin.ext h0
        rw [heq] at hd
        obtain ⟨_, i, hci, _⟩ := (blockedDown_succ_eq_true_iff w adj c prev hprev).mp hd
        have hprev_act : c ⟨prev, by omega⟩ < w ⟨prev, by omega⟩ := Nat.lt_trans hci i.isLt
        have hmin := ht0_min ⟨prev, by omega⟩ (by dsimp; omega)
        simp [hprev_act] at hmin
  -- 2. Walk upward along `blockedUp` edges; by No-2-Cycles, `blockedDown` stays `false`!
  have hwalk : ∀ (rem : Nat) (t : Fin h), h - 1 - t.val ≤ rem →
      c t < w t → blockedDown w adj c t = false →
      ∃ ts : Fin h, isSink w adj c ts = true := by
    intro rem
    induction rem with
    | zero =>
      intro t hrem hct hdn
      have hup : blockedUp w adj c t = false := by
        unfold blockedUp
        have hn1 : ¬ (t.val + 1 < h) := by omega
        simp only [hct, hn1, ↓reduceDIte]
      refine ⟨t, ?_⟩
      simp [isSink, hct, hup, hdn]
    | succ rem ih =>
      intro t hrem hct hdn
      cases hup : blockedUp w adj c t with
      | false =>
        exact ⟨t, by simp [isSink, hct, hup, hdn]⟩
      | true =>
        obtain ⟨_, ht1, j, hcj, _⟩ := (blockedUp_eq_true_iff w adj c t).mp hup
        have hnext_act : c ⟨t.val + 1, ht1⟩ < w ⟨t.val + 1, ht1⟩ := Nat.lt_trans hcj j.isLt
        have hnext_dn : blockedDown w adj c ⟨t.val + 1, ht1⟩ = false := by
          cases hdn1 : blockedDown w adj c ⟨t.val + 1, ht1⟩ with
          | false => rfl
          | true =>
            exact False.elim (blocker_no_two_cycle w adj hnc c t.val ht1 ⟨hup, hdn1⟩)
        exact ih ⟨t.val + 1, ht1⟩ (by dsimp; omega) hnext_act hnext_dn
  obtain ⟨ts, hts⟩ := hwalk (h - 1 - t0.val) t0 (Nat.le_refl _) ht0_act ht0_down
  obtain ⟨tstar, hfind⟩ :=
    findFirstFinPrefix_exists (isSink w adj c) h (Nat.le_refl h) ts ts.isLt hts
  have ⟨_, hsink, _⟩ :=
    findFirstFinPrefix_some (isSink w adj c) h (Nat.le_refl h) tstar hfind
  simp only [isSink, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsink
  exact ⟨tstar, hfind, hsink.1.1, hsink.1.2, hsink.2⟩

/-- One step of the canonical Blocker-Graph greedy sweep. -/
def sweepStep {h : Nat} (w : Fin h → Nat)
    (adj : (t : Nat) → (ht : t + 1 < h) → Fin (w ⟨t, by omega⟩) → Fin (w ⟨t + 1, ht⟩) → Bool)
    (c : Fin h → Nat) : Fin h → Nat :=
  match findSink w adj c with
  | some tstar => updateFin c tstar (c tstar + 1)
  | none => c

/-- State vector `c^{(r)}` after `r` steps of the greedy sweep. -/
def sweepState {h : Nat} (w : Fin h → Nat)
    (adj : (t : Nat) → (ht : t + 1 < h) → Fin (w ⟨t, by omega⟩) → Fin (w ⟨t + 1, ht⟩) → Bool) :
    Nat → (Fin h → Nat)
  | 0 => fun _ => 0
  | r + 1 => sweepStep w adj (sweepState w adj r)

/-- Exact invariant of the greedy sweep for all `r ≤ N = sumFin w`. -/
theorem sweepState_invariant {h : Nat} (w : Fin h → Nat)
    (adj : (t : Nat) → (ht : t + 1 < h) → Fin (w ⟨t, by omega⟩) → Fin (w ⟨t + 1, ht⟩) → Bool)
    (hnc : NonCrossing w adj) :
    ∀ r, r ≤ sumFin w →
      ValidState w (sweepState w adj r) ∧ sumFin (sweepState w adj r) = r := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨fun _ => Nat.zero_le _, sumFin_zero⟩
  | succ r ih =>
    intro hr
    have ⟨hval, hsum⟩ := ih (Nat.le_of_succ_le hr)
    have hlt : sumFin (sweepState w adj r) < sumFin w := by omega
    have hact := exists_lt_of_sumFin_lt hlt
    obtain ⟨tstar, hfind, hct, _, _⟩ := findSink_exists w adj hnc (sweepState w adj r) hact
    have hstep : sweepState w adj (r + 1) =
        updateFin (sweepState w adj r) tstar (sweepState w adj r tstar + 1) := by
      simp [sweepState, sweepStep, hfind]
    rw [hstep]
    refine ⟨fun t => ?_, ?_⟩
    · unfold updateFin
      by_cases heq : t = tstar
      · simp only [heq, ↓reduceIte]; omega
      · simp only [heq, ↓reduceIte]; exact hval t
    · rw [sumFin_update_succ, hsum]

/-- Monotonicity of each cursor across sweep steps. -/
theorem sweepState_mono {h : Nat} (w : Fin h → Nat)
    (adj : (t : Nat) → (ht : t + 1 < h) → Fin (w ⟨t, by omega⟩) → Fin (w ⟨t + 1, ht⟩) → Bool)
    {r1 r2 : Nat} (h12 : r1 ≤ r2) (t : Fin h) :
    sweepState w adj r1 t ≤ sweepState w adj r2 t := by
  have hgen : ∀ d, sweepState w adj r1 t ≤ sweepState w adj (r1 + d) t := by
    intro d
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      refine Nat.le_trans ih ?_
      simp only [sweepState, sweepStep]
      cases findSink w adj (sweepState w adj (r1 + d)) with
      | none => exact Nat.le_refl _
      | some ts =>
        dsimp only [updateFin]
        by_cases heq : t = ts
        · subst heq; simp only [↓reduceIte]; exact Nat.le_succ _
        · simp only [heq, ↓reduceIte]; exact Nat.le_refl _
  have hr2 : r1 + (r2 - r1) = r2 := by omega
  rw [← hr2]
  exact hgen (r2 - r1)

/-- Each step increments every cursor by at most `1`. -/
theorem sweepState_step_le_succ {h : Nat} (w : Fin h → Nat)
    (adj : (t : Nat) → (ht : t + 1 < h) → Fin (w ⟨t, by omega⟩) → Fin (w ⟨t + 1, ht⟩) → Bool)
    (r : Nat) (t : Fin h) :
    sweepState w adj (r + 1) t ≤ sweepState w adj r t + 1 := by
  simp only [sweepState, sweepStep]
  cases findSink w adj (sweepState w adj r) with
  | none => dsimp only; omega
  | some ts =>
    dsimp only [updateFin]
    by_cases heq : t = ts
    · simp only [heq, ↓reduceIte]; omega
    · simp only [heq, ↓reduceIte]; omega

/-- If level `t` strictly advances at step `r`, then `t` is the exact chosen sink at step `r`
    (hence unblocked both upward and downward at step `r`!). -/
theorem sweepState_strict_step_is_sink {h : Nat} (w : Fin h → Nat)
    (adj : (t : Nat) → (ht : t + 1 < h) → Fin (w ⟨t, by omega⟩) → Fin (w ⟨t + 1, ht⟩) → Bool)
    {r : Nat} {t : Fin h}
    (hadv : sweepState w adj r t < sweepState w adj (r + 1) t) :
    findSink w adj (sweepState w adj r) = some t ∧
    blockedUp w adj (sweepState w adj r) t = false ∧
    blockedDown w adj (sweepState w adj r) t = false := by
  simp only [sweepState, sweepStep] at hadv
  cases hf : findSink w adj (sweepState w adj r) with
  | none => rw [hf] at hadv; dsimp only at hadv; omega
  | some ts =>
    rw [hf] at hadv
    dsimp only [updateFin] at hadv
    by_cases heq : t = ts
    · subst heq
      have ⟨_, hsink, _⟩ :=
        findFirstFinPrefix_some (isSink w adj (sweepState w adj r)) h (Nat.le_refl h) t hf
      simp only [isSink, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsink
      exact ⟨rfl, hsink.1.2, hsink.2⟩
    · simp only [heq, ↓reduceIte] at hadv; omega

/-- Discrete Intermediate Value Theorem: if `f 0 = 0`, `f N = target_hi > v`, and `f (r+1) ≤ f r + 1`,
    then there exists an advance step `r < N` with `f r = v` and `f (r + 1) = v + 1`. -/
theorem discrete_advance_step (f : Nat → Nat) (N v : Nat)
    (h0 : f 0 = 0) (hmono : ∀ r, f r ≤ f (r + 1)) (hstep : ∀ r, f (r + 1) ≤ f r + 1)
    (hv : v < f N) :
    ∃ r, r < N ∧ f r = v ∧ f (r + 1) = v + 1 := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hprev : v < f N
    · obtain ⟨r, hrN, hr1, hr2⟩ := ih hprev
      exact ⟨r, by omega, hr1, hr2⟩
    · have h1 := hmono N
      have h2 := hstep N
      have hfN : f N = v := by omega
      have hfN1 : f (N + 1) = v + 1 := by omega
      exact ⟨N, by omega, hfN, hfN1⟩

/-- Frontier bag `F(c) = {v_{t, c_t} : c_t < w_t}` built as a duplicate-free list of length `≤ h`. -/
def frontierListPrefix {h : Nat} (w : Fin h → Nat) (c : Fin h → Nat) :
    (m : Nat) → m ≤ h → List (LVertex w)
  | 0, _ => []
  | m + 1, hm =>
    let rest := frontierListPrefix w c m (Nat.le_of_succ_le hm)
    if hlt : c ⟨m, hm⟩ < w ⟨m, hm⟩ then
      ⟨⟨m, hm⟩, ⟨c ⟨m, hm⟩, hlt⟩⟩ :: rest
    else rest

def frontierList {h : Nat} (w : Fin h → Nat) (c : Fin h → Nat) : List (LVertex w) :=
  frontierListPrefix w c h (Nat.le_refl h)

/-- Path-decomposition bag `X_r := F(c^{(r)})`. -/
def sweepBag {h : Nat} (w : Fin h → Nat)
    (adj : (t : Nat) → (ht : t + 1 < h) → Fin (w ⟨t, by omega⟩) → Fin (w ⟨t + 1, ht⟩) → Bool)
    (r : Nat) : List (LVertex w) :=
  frontierList w (sweepState w adj r)

theorem frontierListPrefix_length_le {h : Nat} (w : Fin h → Nat) (c : Fin h → Nat) :
    ∀ (m : Nat) (hm : m ≤ h), (frontierListPrefix w c m hm).length ≤ m := by
  intro m; induction m with
  | zero => intro _; exact Nat.le_refl 0
  | succ m ih =>
    intro hm
    simp only [frontierListPrefix]
    split
    · have := ih (Nat.le_of_succ_le hm); simp; omega
    · have := ih (Nat.le_of_succ_le hm); omega

theorem frontierList_length_le {h : Nat} (w : Fin h → Nat) (c : Fin h → Nat) :
    (frontierList w c).length ≤ h :=
  frontierListPrefix_length_le w c h (Nat.le_refl h)

theorem frontierListPrefix_mem_iff {h : Nat} (w : Fin h → Nat) (c : Fin h → Nat) :
    ∀ (m : Nat) (hm : m ≤ h) (v : LVertex w),
      v ∈ frontierListPrefix w c m hm ↔ v.1.val < m ∧ c v.1 = v.2.val := by
  intro m
  induction m with
  | zero =>
    intro _ v
    simp only [frontierListPrefix, List.not_mem_nil, false_iff]
    rintro ⟨h0, _⟩; omega
  | succ m ih =>
    intro hm v
    simp only [frontierListPrefix]
    by_cases hlt : c ⟨m, hm⟩ < w ⟨m, hm⟩
    · simp only [hlt, ↓reduceDIte, List.mem_cons, ih (Nat.le_of_succ_le hm) v]
      constructor
      · rintro (heq | ⟨hvm, hcv⟩)
        · subst heq; exact ⟨by dsimp; omega, rfl⟩
        · exact ⟨by omega, hcv⟩
      · rintro ⟨hvm, hcv⟩
        by_cases hltm : v.1.val < m
        · exact Or.inr ⟨hltm, hcv⟩
        · left
          cases v with
          | mk vt vi =>
            dsimp at hvm hltm hcv
            have hteq : vt = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
            subst hteq
            have hieq : vi = ⟨c ⟨m, hm⟩, hlt⟩ := Fin.ext hcv.symm
            subst hieq
            rfl
    · simp only [hlt, ↓reduceDIte, ih (Nat.le_of_succ_le hm) v]
      constructor
      · rintro ⟨hvm, hcv⟩; exact ⟨by omega, hcv⟩
      · rintro ⟨hvm, hcv⟩
        by_cases hltm : v.1.val < m
        · exact ⟨hltm, hcv⟩
        · exfalso
          cases v with
          | mk vt vi =>
            dsimp at hvm hltm hcv
            have hteq : vt = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
            subst hteq
            have hvi := vi.isLt
            omega

theorem frontierList_mem_iff {h : Nat} (w : Fin h → Nat) (c : Fin h → Nat) (v : LVertex w) :
    v ∈ frontierList w c ↔ c v.1 = v.2.val := by
  unfold frontierList
  rw [frontierListPrefix_mem_iff]
  exact ⟨fun h => h.2, fun h => ⟨v.1.isLt, h⟩⟩

theorem frontierListPrefix_nodup {h : Nat} (w : Fin h → Nat) (c : Fin h → Nat) :
    ∀ (m : Nat) (hm : m ≤ h), ListNodup (frontierListPrefix w c m hm) := by
  intro m
  induction m with
  | zero => intro _; exact .nil
  | succ m ih =>
    intro hm
    simp only [frontierListPrefix]
    by_cases hlt : c ⟨m, hm⟩ < w ⟨m, hm⟩
    · simp only [hlt, ↓reduceDIte]
      refine .cons ?_ (ih (Nat.le_of_succ_le hm))
      intro hmem
      have ⟨hvm, _⟩ := (frontierListPrefix_mem_iff w c m (Nat.le_of_succ_le hm) _).mp hmem
      dsimp at hvm
      omega
    · simp only [hlt, ↓reduceDIte]
      exact ih (Nat.le_of_succ_le hm)

theorem frontierList_nodup {h : Nat} (w : Fin h → Nat) (c : Fin h → Nat) :
    ListNodup (frontierList w c) :=
  frontierListPrefix_nodup w c h (Nat.le_refl h)

/-- **Flagship Theorem 6 (`blocker_graph_greedy_sweep_pathwidth` -- Paper 14, Lemma 4.5):**
    Parametrically for EVERY `h ≥ 1`, EVERY layer-width function `w : Fin h → Nat`, and EVERY
    proper `h`-level planar (non-crossing) graph `adj`:
    (1) **No 2-cycles:** the Blocker Graph never blocks `t → t+1` and `t+1 → t` simultaneously;
    (2) **Exact `N`-step termination (`N = sumFin w`):** at every `r < N`, `findSink` finds an
        active unblocked sink, `sumFin (sweepState r) = r`, and `sweepState N = w`;
    (3) **Bag size `≤ h` (`pw(H) ≤ h - 1`) & duplicate-free bags:** for every `r < N`,
        `(sweepBag r).length ≤ h` and `ListNodup (sweepBag r)`;
    (4) **Path-decomposition Axiom 1 (Vertex Coverage):** every vertex `v : LVertex w` lies in
        `sweepBag r` for some `r < N`;
    (5) **Path-decomposition Axiom 2 (Edge Coverage):** every edge `adj t ht i j = true` has
        BOTH endpoints in `sweepBag r` for some `r < N`;
    (6) **Path-decomposition Axiom 3 (Vertex-Interval Contiguity / Running Intersection):**
        for all `r1 ≤ r2 ≤ r3 < N`, `v ∈ sweepBag r1 → v ∈ sweepBag r3 → v ∈ sweepBag r2`;
    (7) **Balanced Frontier Separator at `r = N / 2`:** at every `r ≤ N`, NO edge connects
        strict-LEFT (`i < c_t`) to strict-RIGHT (`c_{t'} < j`), and whenever `1 ≤ N`, at
        `r = N / 2`, `sumFin (sweepState r) = N / 2` and
        `N - sumFin (sweepState r) - (sweepBag r).length ≤ N / 2`! -/
theorem blocker_graph_greedy_sweep_pathwidth
    {h : Nat} (_hh : 1 ≤ h) (w : Fin h → Nat)
    (adj : (t : Nat) → (ht : t + 1 < h) → Fin (w ⟨t, by omega⟩) → Fin (w ⟨t + 1, ht⟩) → Bool)
    (hnc : NonCrossing w adj) :
    let N := sumFin w
    (∀ (c : Fin h → Nat) (t : Nat) (ht : t + 1 < h),
      ¬ (blockedUp w adj c ⟨t, by omega⟩ = true ∧ blockedDown w adj c ⟨t + 1, ht⟩ = true)) ∧
    ((∀ r, r ≤ N → ValidState w (sweepState w adj r) ∧ sumFin (sweepState w adj r) = r) ∧
     (∀ r, r < N → ∃ tstar, findSink w adj (sweepState w adj r) = some tstar) ∧
     (∀ t, sweepState w adj N t = w t)) ∧
    (∀ r, r < N → (sweepBag w adj r).length ≤ h ∧ ListNodup (sweepBag w adj r)) ∧
    (∀ v : LVertex w, ∃ r, r < N ∧ v ∈ sweepBag w adj r) ∧
    (∀ (t : Nat) (ht : t + 1 < h)
        (i : Fin (w ⟨t, by omega⟩)) (j : Fin (w ⟨t + 1, ht⟩)),
      adj t ht i j = true →
      ∃ r, r < N ∧
        (⟨⟨t, by omega⟩, i⟩ : LVertex w) ∈ sweepBag w adj r ∧
        (⟨⟨t + 1, ht⟩, j⟩ : LVertex w) ∈ sweepBag w adj r) ∧
    (∀ (v : LVertex w) (r1 r2 r3 : Nat),
      r1 ≤ r2 → r2 ≤ r3 → r3 < N →
      v ∈ sweepBag w adj r1 → v ∈ sweepBag w adj r3 → v ∈ sweepBag w adj r2) ∧
    ((∀ (r : Nat) (_hr : r ≤ N) (t : Nat) (ht : t + 1 < h)
        (i : Fin (w ⟨t, by omega⟩)) (j : Fin (w ⟨t + 1, ht⟩)),
      adj t ht i j = true →
      ¬ (i.val < sweepState w adj r ⟨t, by omega⟩ ∧ sweepState w adj r ⟨t + 1, ht⟩ < j.val) ∧
      ¬ (j.val < sweepState w adj r ⟨t + 1, ht⟩ ∧ sweepState w adj r ⟨t, by omega⟩ < i.val)) ∧
     (1 ≤ N →
      let r := N / 2
      sumFin (sweepState w adj r) = N / 2 ∧
      N - sumFin (sweepState w adj r) - (sweepBag w adj r).length ≤ N / 2)) := by
  intro N
  have hinv := sweepState_invariant w adj hnc
  have hN_eq : ∀ t, sweepState w adj N t = w t :=
    sumFin_eq_implies_eq (hinv N (Nat.le_refl N)).1 (hinv N (Nat.le_refl N)).2
  have hadvance_exists : ∀ (t : Fin h) (i : Fin (w t)),
      ∃ r, r < N ∧ sweepState w adj r t = i.val ∧ sweepState w adj (r + 1) t = i.val + 1 := by
    intro t i
    apply discrete_advance_step (fun r => sweepState w adj r t) N i.val rfl
      (fun r => sweepState_mono w adj (Nat.le_succ r) t)
      (fun r => sweepState_step_le_succ w adj r t)
    rw [hN_eq t]
    exact i.isLt
  -- Key separation helper: when `u` advances at `r1`, `j.val ≤ c^{(r1)}_{t+1}` (and symmetrically).
  have hedge_left_le : ∀ (t : Nat) (ht : t + 1 < h)
      (i : Fin (w ⟨t, by omega⟩)) (j : Fin (w ⟨t + 1, ht⟩))
      (r1 : Nat),
      adj t ht i j = true →
      sweepState w adj r1 ⟨t, by omega⟩ = i.val →
      sweepState w adj (r1 + 1) ⟨t, by omega⟩ = i.val + 1 →
      j.val ≤ sweepState w adj r1 ⟨t + 1, ht⟩ := by
    intro t ht i j r1 hadj h1 h2
    have ⟨_, hup_false, _⟩ := sweepState_strict_step_is_sink w adj (by omega : sweepState w adj r1 ⟨t, by omega⟩ < sweepState w adj (r1 + 1) ⟨t, by omega⟩)
    by_cases hle : j.val ≤ sweepState w adj r1 ⟨t + 1, ht⟩
    · exact hle
    · exfalso
      have hlt_c : sweepState w adj r1 ⟨t, by omega⟩ < w ⟨t, by omega⟩ := by rw [h1]; exact i.isLt
      have hup_true : blockedUp w adj (sweepState w adj r1) ⟨t, by omega⟩ = true := by
        rw [blockedUp_eq_true_iff]
        refine ⟨hlt_c, ht, j, by dsimp; omega, ?_⟩
        have hieq : (⟨sweepState w adj r1 ⟨t, by omega⟩, hlt_c⟩ : Fin (w ⟨t, by omega⟩)) = i :=
          Fin.ext h1
        rw [hieq]
        exact hadj
      rw [hup_false] at hup_true
      cases hup_true
  have hedge_right_le : ∀ (t : Nat) (ht : t + 1 < h)
      (i : Fin (w ⟨t, by omega⟩)) (j : Fin (w ⟨t + 1, ht⟩))
      (r2 : Nat),
      adj t ht i j = true →
      sweepState w adj r2 ⟨t + 1, ht⟩ = j.val →
      sweepState w adj (r2 + 1) ⟨t + 1, ht⟩ = j.val + 1 →
      i.val ≤ sweepState w adj r2 ⟨t, by omega⟩ := by
    intro t ht i j r2 hadj h1 h2
    have ⟨_, _, hdn_false⟩ := sweepState_strict_step_is_sink w adj (by omega : sweepState w adj r2 ⟨t + 1, ht⟩ < sweepState w adj (r2 + 1) ⟨t + 1, ht⟩)
    by_cases hle : i.val ≤ sweepState w adj r2 ⟨t, by omega⟩
    · exact hle
    · exfalso
      have hlt_c : sweepState w adj r2 ⟨t + 1, ht⟩ < w ⟨t + 1, ht⟩ := by rw [h1]; exact j.isLt
      have hdn_true : blockedDown w adj (sweepState w adj r2) ⟨t + 1, ht⟩ = true := by
        rw [blockedDown_succ_eq_true_iff]
        refine ⟨hlt_c, i, by omega, ?_⟩
        have hjeq : (⟨sweepState w adj r2 ⟨t + 1, ht⟩, hlt_c⟩ : Fin (w ⟨t + 1, ht⟩)) = j :=
          Fin.ext h1
        rw [hjeq]
        exact hadj
      rw [hdn_false] at hdn_true
      cases hdn_true
  refine ⟨fun c t ht => blocker_no_two_cycle w adj hnc c t ht,
          ⟨hinv,
           fun r hr => by
             have hsum := (hinv r (Nat.le_of_lt hr)).2
             have hact := exists_lt_of_sumFin_lt (by omega : sumFin (sweepState w adj r) < sumFin w)
             obtain ⟨ts, hfind, _⟩ := findSink_exists w adj hnc (sweepState w adj r) hact
             exact ⟨ts, hfind⟩,
           hN_eq⟩,
          fun r _ => ⟨frontierList_length_le w _, frontierList_nodup w _⟩,
          fun v => by
            obtain ⟨r, hrN, hr1, _⟩ := hadvance_exists v.1 v.2
            exact ⟨r, hrN, (frontierList_mem_iff w _ v).mpr hr1⟩,
          fun t ht i j hadj => ?_,
          fun v r1 r2 r3 h12 h23 _ hm1 hm3 => ?_,
          ⟨fun r _ t ht i j hadj => ?_, fun hN1 => ?_⟩⟩
  -- Axiom 2: Edge coverage
  · obtain ⟨r1, hr1N, h1a, h1b⟩ := hadvance_exists ⟨t, by omega⟩ i
    obtain ⟨r2, hr2N, h2a, h2b⟩ := hadvance_exists ⟨t + 1, ht⟩ j
    by_cases h12 : r1 ≤ r2
    · have hj_le : j.val ≤ sweepState w adj r1 ⟨t + 1, ht⟩ :=
        hedge_left_le t ht i j r1 hadj h1a h1b
      have hj_ge : sweepState w adj r1 ⟨t + 1, ht⟩ ≤ j.val := by
        rw [← h2a]; exact sweepState_mono w adj h12 ⟨t + 1, ht⟩
      refine ⟨r1, hr1N,
              (frontierList_mem_iff w _ _).mpr h1a,
              (frontierList_mem_iff w _ _).mpr (by dsimp; omega)⟩
    · have h21 : r2 ≤ r1 := by omega
      have hi_le : i.val ≤ sweepState w adj r2 ⟨t, by omega⟩ :=
        hedge_right_le t ht i j r2 hadj h2a h2b
      have hi_ge : sweepState w adj r2 ⟨t, by omega⟩ ≤ i.val := by
        rw [← h1a]; exact sweepState_mono w adj h21 ⟨t, by omega⟩
      refine ⟨r2, hr2N,
              (frontierList_mem_iff w _ _).mpr (by dsimp; omega),
              (frontierList_mem_iff w _ _).mpr h2a⟩
  -- Axiom 3: Vertex-interval contiguity
  · have h1 := (frontierList_mem_iff w _ v).mp hm1
    have h3 := (frontierList_mem_iff w _ v).mp hm3
    have hm12 := sweepState_mono w adj h12 v.1
    have hm23 := sweepState_mono w adj h23 v.1
    exact (frontierList_mem_iff w _ v).mpr (by omega)
  -- Frontier separation: zero edges between strict-LEFT and strict-RIGHT
  · constructor
    · rintro ⟨hiL, hjR⟩
      obtain ⟨r1, _, h1a, h1b⟩ := hadvance_exists ⟨t, by omega⟩ i
      have hr1_lt_r : r1 < r := by
        by_cases hge : r ≤ r1
        · have := sweepState_mono w adj hge ⟨t, by omega⟩
          omega
        · omega
      have hj_le := hedge_left_le t ht i j r1 hadj h1a h1b
      have hj_mono := sweepState_mono w adj (Nat.le_of_lt hr1_lt_r) ⟨t + 1, ht⟩
      omega
    · rintro ⟨hjL, hiR⟩
      obtain ⟨r2, _, h2a, h2b⟩ := hadvance_exists ⟨t + 1, ht⟩ j
      have hr2_lt_r : r2 < r := by
        by_cases hge : r ≤ r2
        · have := sweepState_mono w adj hge ⟨t + 1, ht⟩
          omega
        · omega
      have hi_le := hedge_right_le t ht i j r2 hadj h2a h2b
      have hi_mono := sweepState_mono w adj (Nat.le_of_lt hr2_lt_r) ⟨t, by omega⟩
      omega
  -- Balanced split at r = N / 2 (when N ≥ 1)
  · dsimp only
    have hr_lt : N / 2 < N := by omega
    have hsum := (hinv (N / 2) (Nat.le_of_lt hr_lt)).2
    have hact := exists_lt_of_sumFin_lt (by omega : sumFin (sweepState w adj (N / 2)) < sumFin w)
    obtain ⟨tact, htact⟩ := hact
    have hmem : (⟨tact, ⟨sweepState w adj (N / 2) tact, htact⟩⟩ : LVertex w) ∈
        sweepBag w adj (N / 2) :=
      (frontierList_mem_iff w _ _).mpr rfl
    have hbag_pos : 1 ≤ (sweepBag w adj (N / 2)).length := by
      cases hbl : sweepBag w adj (N / 2) with
      | nil => rw [hbl] at hmem; cases hmem
      | cons _ _ => simp
    exact ⟨hsum, by omega⟩

end BlockerGraphPathwidth

end ConstructiveHolonomyAndSubTwoFifths

-- ============================================================================
-- Section 7: Kernel Axiom Audit (ALL 6 Flagship Theorems -- Standard Axioms Only)
-- ============================================================================

#print axioms ConstructiveHolonomyAndSubTwoFifths.holonomy_gauge_invariance_and_flat_iff_section
#print axioms ConstructiveHolonomyAndSubTwoFifths.joint_oracle_one_bit_summary_flatness_and_orbit_transport
#print axioms ConstructiveHolonomyAndSubTwoFifths.separating_index_commutator_identity_all_groups
#print axioms ConstructiveHolonomyAndSubTwoFifths.k_level_telescoping_dual_conservation
#print axioms ConstructiveHolonomyAndSubTwoFifths.hamiltonian_acyclic_region_iff_interval
#print axioms ConstructiveHolonomyAndSubTwoFifths.blocker_graph_greedy_sweep_pathwidth
