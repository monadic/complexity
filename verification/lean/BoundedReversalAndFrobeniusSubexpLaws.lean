/-
  BoundedReversalAndFrobeniusSubexpLaws.lean
  ==========================================
  Pure Lean 4.37.1 standalone core formalization (zero external libraries,
  fully verified proofs using only standard Lean core foundations) of the six
  core algebraic, combinatorial, modular-arithmetic, and linear-programming
  laws governing bounded-reversal multi-tape catalytic compression and
  arbitrary-wrap Frobenius composed rounds over `F_{2^k}`:

  SCOPE STATEMENT:
    This module mechanizes the exact parametric discrete, algebraic,
    modular-arithmetic, carry-conservation, number-theoretic, and
    linear-programming dual theorems underlying bounded-reversal multi-tape
    compression and arbitrary-wrap Frobenius round barriers. Asymptotic
    Turing-machine simulation semantics, online sweep controllers, and
    complex-analytic Vandermonde/Chebyshev estimates lie outside this module.

  SIX PARAMETRIC FLAGSHIP THEOREMS:
    1. `monotone_sweep_holder_aggregation_and_absorption_law`:
       Exact discrete integer Holder inequality `(∑ a_p)^5 ≤ m^3 * (∑ B_p)^2`
       for every list of sweep pairs satisfying `a_p^5 ≤ B_p^2` (proved via
       exact 5-variable AM-GM and binomial bucket decomposition), automatic
       handoff absorption `(k + 1) * L ≤ T → ((k + 1) * L)^5 ≤ (k + 1)^3 * T^2 * L^3`,
       exact sub-`sqrt(T)` and sub-`sqrt(T * L)` thresholds, and four-term
       dual cancellation `(2/5, 1/5, 1/5, 1/5)`.
    2. `two_tape_phase_orthogonality_and_serret_exponents`:
       Exact two-tape phase crossover `9 * κ < 10 * μ_2 - 6`, sub-square-root
       full-speed dominance, symmetric two-tape reversal lower-bound exponent
       `(k + 1)^3 * T^2 * L^3 ≥ (c * n)^5`, and exact multi-tape Serret
       exponent identities `η_ℓ + (1 - η_ℓ) = 1`, weighted geometric-mean
       exponent matching, and absorption iff
       `(k + 1)^(ℓ + 1) * W_1 * g_1^(2*ℓ^2 - ℓ) ≤ (D_1 + k + 1)^(ℓ + 1) * L`.
    3. `odd_cyclic_min_and_binary_carry_conservation`:
       For every `k ≥ 2` and odd `1 ≤ P ≤ 2^k - 3`, exact cyclic-minimum law
       `μ_k(P) ≥ min P (2^k / P + 1)` and `(μ_k(P) = P ∨ P * μ_k(P) > 2^k)`;
       exact binary addition carry conservation `N_A = w_H(A) + ∑ c_j` and
       zero-run length bound `Z ≤ G + N - 1` for sums of `N` powers of `2`
       with adjacent exponent gaps at most `G`.
    4. `wrap_count_identity_and_wrap_free_run_law`:
       Exact telescoping modular carry identity
       `V_{s*} = W * n + y_{N-1}(s*) + y_{N-1}(s_1) - y_0(s_1)` for
       `x = 1 + 2^u (mod 2^k - 1)`, exact bound `V_{s*} ≤ n - 1 → W ≤ 1`,
       and existence of a contiguous wrap-free run of length `M ≥ (N + 1) / 2`.
    5. `totient_square_bound_block_sum_and_chebyshev_cosh`:
       Multiplicativity of Euler's totient `totient d` and elementary bound
       `2 * (totient d)^2 ≥ d` for every `d ≥ 1` (with cyclotomic kernel
       degree bound `D_W < 2 * k^2`), prime-divisor block-sum contradiction
       `N' < d* * C_0` (and Mersenne-prime `186 * k^6 + 6 * k^3` specialization),
       and exact factorial/truncated-sum bound `4^r < 2 * (2*r)!` (`r ≥ 2`)
       underpinning `cosh(2 / sqrt(d_0)) < 1 + 2 / (d_0 - 1)`.
    6. `parametric_peak_accounting_lp_duals`:
       Exact parametric single-seam and full `N`-tile LP duals
       `S^(2*q + p) ≥ (chi * c)^q * D^(q + p) * g^(q + p)` and
       `S^(3*q + p) ≥ (W * c)^q * D^(q + p) * g^(q + p)` for every rational
       `β = p / q`, universal strict `> 1/3` tall-peak certification for all
       `p ≥ 1`, and exact tall-peak / square-trajectory instantiations across
       `β ∈ {0, 1/6, 1/4, 1/3, 1/2, 1}` (`33/95, 23/65, 9/25, 13/35, 2/5`).
-/

namespace BoundedReversalAndFrobeniusSubexpLaws

-- ============================================================================
-- Section 0: Core Elementary Nat Arithmetic & Exact 5-Variable AM-GM
-- ============================================================================

theorem nat_pow_le_pow_left {a b : Nat} (n : Nat) (h : a ≤ b) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

theorem nat_pow_lt_pow_left {a b n : Nat} (hn : n ≥ 1) (h : a < b) : a ^ n < b ^ n := by
  cases n with
  | zero => omega
  | succ k =>
    induction k with
    | zero => simpa using h
    | succ m ih =>
      have h1 : a ^ (m + 1) < b ^ (m + 1) := ih (by omega)
      have hb : 0 < b := by omega
      rw [Nat.pow_succ a (m + 1), Nat.pow_succ b (m + 1)]
      have h2 : a ^ (m + 1) * a ≤ a ^ (m + 1) * b :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt h)
      have h3 : a ^ (m + 1) * b < b ^ (m + 1) * b :=
        Nat.mul_lt_mul_of_pos_right h1 hb
      exact Nat.lt_of_le_of_lt h2 h3

theorem nat_le_of_pow_le_pow {a b n : Nat} (hn : n ≥ 1) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hlt : b < a := Nat.lt_of_not_le hle
    have hplt : b ^ n < a ^ n := nat_pow_lt_pow_left hn hlt
    omega

theorem nat_lt_of_pow_lt_pow {a b n : Nat} (h : a ^ n < b ^ n) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hle : b ≤ a := Nat.le_of_not_lt hlt
    have hple : b ^ n ≤ a ^ n := nat_pow_le_pow_left n hle
    omega

theorem nat_pow_pos {a : Nat} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih ha

theorem nat_mul_pow (a b n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]
    have : a ^ k * b ^ k * (a * b) = a ^ k * a * (b ^ k * b) := by
      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    exact this

theorem nat_pow_add (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n :=
  Nat.pow_add a m n

theorem nat_pow_mul (a m n : Nat) : a ^ (m * n) = (a ^ m) ^ n :=
  Nat.pow_mul a m n

theorem nat_le_of_mul_le_mul_right {a b c : Nat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b :=
  Nat.le_of_mul_le_mul_right h hc

theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b :=
  Nat.lt_of_mul_lt_mul_right h

theorem nat_two_mul_le_sq_add_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · have hd : (b - a) * (b - a) ≥ 0 := Nat.zero_le _
    have heq : b = a + (b - a) := (Nat.add_sub_of_le h).symm
    generalize b - a = d at heq ⊢
    subst heq
    have h1 : 2 * (a * (a + d)) = 2 * (a * a) + 2 * (a * d) := by
      rw [Nat.mul_add, Nat.mul_add]
    have h2 : a * a + (a + d) * (a + d) = 2 * (a * a) + 2 * (a * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hc : d * a = a * d := Nat.mul_comm d a
      omega
    omega
  · have h' : b ≤ a := Nat.le_of_not_le h
    have heq : a = b + (a - b) := (Nat.add_sub_of_le h').symm
    generalize a - b = d at heq ⊢
    subst heq
    have h1 : 2 * ((b + d) * b) = 2 * (b * b) + 2 * (d * b) := by
      rw [Nat.add_mul, Nat.mul_add]
    have h2 : (b + d) * (b + d) + b * b = 2 * (b * b) + 2 * (d * b) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hc : b * d = d * b := Nat.mul_comm b d
      omega
    omega

theorem am_gm_2 (a b : Nat) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  have h1 : (a + b) ^ 2 = a * a + b * b + 2 * (a * b) := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hc : b * a = a * b := Nat.mul_comm b a
    omega
  have h2 := nat_two_mul_le_sq_add_sq a b
  omega

theorem am_gm_4 (x1 x2 x3 x4 : Nat) :
    4 ^ 4 * (x1 * x2 * x3 * x4) ≤ (x1 + x2 + x3 + x4) ^ 4 := by
  have h12 : 4 * (x1 * x2) ≤ (x1 + x2) ^ 2 := am_gm_2 x1 x2
  have h34 : 4 * (x3 * x4) ≤ (x3 + x4) ^ 2 := am_gm_2 x3 x4
  have hprod : 4 * (x1 * x2) * (4 * (x3 * x4)) ≤ (x1 + x2) ^ 2 * (x3 + x4) ^ 2 :=
    Nat.mul_le_mul h12 h34
  have hl : 4 * (x1 * x2) * (4 * (x3 * x4)) = 16 * (x1 * x2 * x3 * x4) := by
    simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hr : (x1 + x2) ^ 2 * (x3 + x4) ^ 2 = ((x1 + x2) * (x3 + x4)) ^ 2 :=
    (nat_mul_pow (x1 + x2) (x3 + x4) 2).symm
  rw [hl, hr] at hprod
  have hsum : 4 * ((x1 + x2) * (x3 + x4)) ≤ (x1 + x2 + (x3 + x4)) ^ 2 :=
    am_gm_2 (x1 + x2) (x3 + x4)
  have hsum2 : (4 * ((x1 + x2) * (x3 + x4))) ^ 2 ≤ ((x1 + x2 + (x3 + x4)) ^ 2) ^ 2 :=
    nat_pow_le_pow_left 2 hsum
  rw [nat_mul_pow, ← nat_pow_mul] at hsum2
  have hstep : 16 * (16 * (x1 * x2 * x3 * x4)) ≤ 16 * ((x1 + x2) * (x3 + x4)) ^ 2 :=
    Nat.mul_le_mul_left 16 hprod
  have h16 : 4 ^ 2 = 16 := by decide
  have h256 : 16 * 16 = 4 ^ 4 := by decide
  have hadd : x1 + x2 + (x3 + x4) = x1 + x2 + x3 + x4 := by omega
  rw [h16, hadd] at hsum2
  have hmul : 16 * (16 * (x1 * x2 * x3 * x4)) = 4 ^ 4 * (x1 * x2 * x3 * x4) := by
    rw [← Nat.mul_assoc, h256]
  rw [hmul] at hstep
  exact Nat.le_trans hstep hsum2

theorem am_gm_8 (x1 x2 x3 x4 x5 x6 x7 x8 : Nat) :
    8 ^ 8 * (x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8) ≤
      (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8) ^ 8 := by
  let sA := x1 + x2 + x3 + x4
  let sB := x5 + x6 + x7 + x8
  have hA : 4 ^ 4 * (x1 * x2 * x3 * x4) ≤ sA ^ 4 := am_gm_4 x1 x2 x3 x4
  have hB : 4 ^ 4 * (x5 * x6 * x7 * x8) ≤ sB ^ 4 := am_gm_4 x5 x6 x7 x8
  have hAB : 4 ^ 4 * (x1 * x2 * x3 * x4) * (4 ^ 4 * (x5 * x6 * x7 * x8)) ≤ sA ^ 4 * sB ^ 4 :=
    Nat.mul_le_mul hA hB
  have h2 : 4 * (sA * sB) ≤ (sA + sB) ^ 2 := am_gm_2 sA sB
  have h2_4 : (4 * (sA * sB)) ^ 4 ≤ ((sA + sB) ^ 2) ^ 4 := nat_pow_le_pow_left 4 h2
  rw [nat_mul_pow, nat_mul_pow, ← nat_pow_mul] at h2_4
  have hcomb : 4 ^ 4 * (4 ^ 4 * (x1 * x2 * x3 * x4) * (4 ^ 4 * (x5 * x6 * x7 * x8))) ≤
      4 ^ 4 * (sA ^ 4 * sB ^ 4) := Nat.mul_le_mul_left (4 ^ 4) hAB
  have htrans := Nat.le_trans hcomb h2_4
  have hl : 4 ^ 4 * (4 ^ 4 * (x1 * x2 * x3 * x4) * (4 ^ 4 * (x5 * x6 * x7 * x8))) =
      8 ^ 8 * (x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8) := by
    have hc : 4 ^ 4 * 4 ^ 4 * 4 ^ 4 = 8 ^ 8 := by decide
    calc
      4 ^ 4 * (4 ^ 4 * (x1 * x2 * x3 * x4) * (4 ^ 4 * (x5 * x6 * x7 * x8)))
          = (4 ^ 4 * 4 ^ 4 * 4 ^ 4) * (x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8) := by
            simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 8 ^ 8 * (x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8) := by rw [hc]
  have hr : sA + sB = x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 := by
    simp only [sA, sB]; omega
  rw [hl, hr] at htrans
  exact htrans

/-- Exact 5-variable integer AM-GM via Cauchy backward induction from 8 variables:
    `5^5 * x1 * x2 * x3 * x4 * x5 ≤ (x1 + x2 + x3 + x4 + x5)^5`. -/
theorem am_gm_5 (x1 x2 x3 x4 x5 : Nat) :
    5 ^ 5 * (x1 * x2 * x3 * x4 * x5) ≤ (x1 + x2 + x3 + x4 + x5) ^ 5 := by
  let S := x1 + x2 + x3 + x4 + x5
  by_cases hS : S = 0
  · have h1 : x1 = 0 := by simp only [S] at hS; omega
    subst h1
    simp
  · have hSpos : 0 < S := Nat.pos_of_ne_zero hS
    have h8 := am_gm_8 (5 * x1) (5 * x2) (5 * x3) (5 * x4) (5 * x5) S S S
    have hsum : 5 * x1 + 5 * x2 + 5 * x3 + 5 * x4 + 5 * x5 + S + S + S = 8 * S := by
      simp only [S]; omega
    rw [hsum, nat_mul_pow] at h8
    have hprod : 8 ^ 8 * (5 * x1 * (5 * x2) * (5 * x3) * (5 * x4) * (5 * x5) * S * S * S) =
        5 ^ 5 * (x1 * x2 * x3 * x4 * x5) * (8 ^ 8 * S ^ 3) := by
      have h5 : 5 * 5 * 5 * 5 * 5 = 5 ^ 5 := by decide
      have hs3 : S * S * S = S ^ 3 := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
      calc
        8 ^ 8 * (5 * x1 * (5 * x2) * (5 * x3) * (5 * x4) * (5 * x5) * S * S * S)
            = (5 * 5 * 5 * 5 * 5) * (x1 * x2 * x3 * x4 * x5) * (8 ^ 8 * (S * S * S)) := by
              simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 5 ^ 5 * (x1 * x2 * x3 * x4 * x5) * (8 ^ 8 * S ^ 3) := by rw [h5, hs3]
    have hrhs : 8 ^ 8 * S ^ 8 = S ^ 5 * (8 ^ 8 * S ^ 3) := by
      have hs8 : S ^ 8 = S ^ 5 * S ^ 3 := nat_pow_add S 5 3
      rw [hs8]
      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hprod, hrhs] at h8
    have hpos : 0 < 8 ^ 8 * S ^ 3 := Nat.mul_pos (by decide) (nat_pow_pos hSpos 3)
    exact nat_le_of_mul_le_mul_right hpos h8

theorem am_gm_5_root (z x1 x2 x3 x4 x5 : Nat)
    (h : z ^ 5 ≤ x1 * x2 * x3 * x4 * x5) :
    5 * z ≤ x1 + x2 + x3 + x4 + x5 := by
  have h1 : (5 * z) ^ 5 ≤ (x1 + x2 + x3 + x4 + x5) ^ 5 := by
    rw [nat_mul_pow]
    exact Nat.le_trans (Nat.mul_le_mul_left (5 ^ 5) h) (am_gm_5 x1 x2 x3 x4 x5)
  exact nat_le_of_pow_le_pow (by omega) h1

-- ============================================================================
-- Section 1: Monotone Sweep Holder Aggregation and Absorption Law (Part 1)
-- ============================================================================

def sumFst : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => p.1 + sumFst ps

def sumSnd : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => p.2 + sumSnd ps

/-- Exact binomial expansion of `(A + a)^5`. -/
theorem nat_add_pow_5 (A a : Nat) :
    (A + a) ^ 5 =
      A ^ 5 + 5 * (A ^ 4 * a) + 10 * (A ^ 3 * a ^ 2) +
        10 * (A ^ 2 * a ^ 3) + 5 * (A * a ^ 4) + a ^ 5 := by
  have h2 : (A + a) ^ 2 = A ^ 2 + 2 * (A * a) + a ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have : a * A = A * a := Nat.mul_comm a A
    omega
  have h3 : (A + a) ^ 3 = A ^ 3 + 3 * (A ^ 2 * a) + 3 * (A * a ^ 2) + a ^ 3 := by
    rw [Nat.pow_succ, h2, Nat.mul_add]
    simp only [Nat.add_mul]
    have e1 : A ^ 2 * A = A ^ 3 := (Nat.pow_succ A 2).symm
    have e2 : a ^ 2 * a = a ^ 3 := (Nat.pow_succ a 2).symm
    have e3 : 2 * (A * a) * A = 2 * (A ^ 2 * a) := by
      rw [Nat.pow_two]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have e4 : 2 * (A * a) * a = 2 * (A * a ^ 2) := by
      rw [Nat.pow_two]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have e5 : a ^ 2 * A = A * a ^ 2 := Nat.mul_comm (a ^ 2) A
    omega
  have h4 : (A + a) ^ 4 = A ^ 4 + 4 * (A ^ 3 * a) + 6 * (A ^ 2 * a ^ 2) +
      4 * (A * a ^ 3) + a ^ 4 := by
    rw [Nat.pow_succ, h3, Nat.mul_add]
    simp only [Nat.add_mul]
    have e1 : A ^ 3 * A = A ^ 4 := (Nat.pow_succ A 3).symm
    have e2 : a ^ 3 * a = a ^ 4 := (Nat.pow_succ a 3).symm
    have e3 : 3 * (A ^ 2 * a) * A = 3 * (A ^ 3 * a) := by
      rw [Nat.pow_succ A 2]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have e4 : 3 * (A * a ^ 2) * A = 3 * (A ^ 2 * a ^ 2) := by
      rw [Nat.pow_two A]; ac_rfl
    have e5 : 3 * (A ^ 2 * a) * a = 3 * (A ^ 2 * a ^ 2) := by
      rw [Nat.pow_two a]; ac_rfl
    have e6 : 3 * (A * a ^ 2) * a = 3 * (A * a ^ 3) := by
      rw [Nat.pow_succ a 2]; ac_rfl
    have e7 : a ^ 3 * A = A * a ^ 3 := Nat.mul_comm (a ^ 3) A
    omega
  rw [Nat.pow_succ, h4, Nat.mul_add]
  simp only [Nat.add_mul]
  have e1 : A ^ 4 * A = A ^ 5 := (Nat.pow_succ A 4).symm
  have e2 : a ^ 4 * a = a ^ 5 := (Nat.pow_succ a 4).symm
  have e3 : 4 * (A ^ 3 * a) * A = 4 * (A ^ 4 * a) := by
    rw [Nat.pow_succ A 3]; ac_rfl
  have e4 : 6 * (A ^ 2 * a ^ 2) * A = 6 * (A ^ 3 * a ^ 2) := by
    rw [Nat.pow_succ A 2]; ac_rfl
  have e5 : 4 * (A * a ^ 3) * A = 4 * (A ^ 2 * a ^ 3) := by
    rw [Nat.pow_two A]; ac_rfl
  have e6 : a ^ 4 * A = A * a ^ 4 := Nat.mul_comm (a ^ 4) A
  have e7 : 4 * (A ^ 3 * a) * a = 4 * (A ^ 3 * a ^ 2) := by
    rw [Nat.pow_two a]; ac_rfl
  have e8 : 6 * (A ^ 2 * a ^ 2) * a = 6 * (A ^ 2 * a ^ 3) := by
    rw [Nat.pow_succ a 2]; ac_rfl
  have e9 : 4 * (A * a ^ 3) * a = 4 * (A * a ^ 4) := by
    rw [Nat.pow_succ a 3]; ac_rfl
  omega

/-- Exact expansion of `(m + 1)^3 * (S + c)^2` grouped by Holder bucket. -/
theorem nat_holder_rhs_expand (m S c : Nat) :
    (m + 1) ^ 3 * (S + c) ^ 2 =
      m ^ 3 * S ^ 2 +
      (3 * (m ^ 2 * S ^ 2) + 2 * (m ^ 3 * S * c)) +
      (3 * (m * S ^ 2) + 6 * (m ^ 2 * S * c) + m ^ 3 * c ^ 2) +
      (S ^ 2 + 6 * (m * S * c) + 3 * (m ^ 2 * c ^ 2)) +
      (2 * (S * c) + 3 * (m * c ^ 2)) +
      c ^ 2 := by
  have hm : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have hS : (S + c) ^ 2 = S ^ 2 + 2 * (S * c) + c ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add]
    have : c * S = S * c := Nat.mul_comm c S
    omega
  rw [hm, hS]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
  have f1 : m ^ 3 * (2 * (S * c)) = 2 * (m ^ 3 * S * c) := by ac_rfl
  have f2 : 3 * m ^ 2 * S ^ 2 = 3 * (m ^ 2 * S ^ 2) := Nat.mul_assoc 3 (m ^ 2) (S ^ 2)
  have f3 : 3 * m ^ 2 * (2 * (S * c)) = 6 * (m ^ 2 * S * c) := by
    calc
      3 * m ^ 2 * (2 * (S * c)) = 3 * 2 * (m ^ 2 * S * c) := by ac_rfl
      _ = 6 * (m ^ 2 * S * c) := rfl
  have f4 : 3 * m ^ 2 * c ^ 2 = 3 * (m ^ 2 * c ^ 2) := Nat.mul_assoc 3 (m ^ 2) (c ^ 2)
  have f5 : 3 * m * S ^ 2 = 3 * (m * S ^ 2) := Nat.mul_assoc 3 m (S ^ 2)
  have f6 : 3 * m * (2 * (S * c)) = 6 * (m * S * c) := by
    calc
      3 * m * (2 * (S * c)) = 3 * 2 * (m * S * c) := by ac_rfl
      _ = 6 * (m * S * c) := rfl
  have f7 : 3 * m * c ^ 2 = 3 * (m * c ^ 2) := Nat.mul_assoc 3 m (c ^ 2)
  omega

/-- Exact two-term induction step for discrete `(5/2, 5/3)` Holder inequality in pure `Nat`. -/
theorem holder_5_2_step {A a m S c : Nat} (hA : A ^ 5 ≤ m ^ 3 * S ^ 2) (ha : a ^ 5 ≤ c ^ 2) :
    (A + a) ^ 5 ≤ (m + 1) ^ 3 * (S + c) ^ 2 := by
  rw [nat_add_pow_5, nat_holder_rhs_expand]
  have hb4 : 5 * (A ^ 4 * a) ≤ 3 * (m ^ 2 * S ^ 2) + 2 * (m ^ 3 * S * c) := by
    have hp : (A ^ 4 * a) ^ 5 ≤
        (m ^ 2 * S ^ 2) * (m ^ 2 * S ^ 2) * (m ^ 2 * S ^ 2) *
        (m ^ 3 * S * c) * (m ^ 3 * S * c) := by
      have hlhs : (A ^ 4 * a) ^ 5 = (A ^ 5) ^ 4 * a ^ 5 := by
        rw [nat_mul_pow, ← nat_pow_mul, ← nat_pow_mul]
      have hle : (A ^ 5) ^ 4 * a ^ 5 ≤ (m ^ 3 * S ^ 2) ^ 4 * c ^ 2 :=
        Nat.mul_le_mul (nat_pow_le_pow_left 4 hA) ha
      have hrhs : (m ^ 3 * S ^ 2) ^ 4 * c ^ 2 =
          (m ^ 2 * S ^ 2) * (m ^ 2 * S ^ 2) * (m ^ 2 * S ^ 2) *
          (m ^ 3 * S * c) * (m ^ 3 * S * c) := by
        rw [nat_mul_pow, ← nat_pow_mul, ← nat_pow_mul]
        have em : m ^ (3 * 4) = m ^ 2 * m ^ 2 * m ^ 2 * m ^ 3 * m ^ 3 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        have es : S ^ (2 * 4) = S ^ 2 * S ^ 2 * S ^ 2 * S * S := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        have ec : c ^ 2 = c * c := Nat.pow_two c
        rw [em, es, ec]; ac_rfl
      rw [hlhs, ← hrhs]
      exact hle
    have h5 := am_gm_5_root (A ^ 4 * a) (m ^ 2 * S ^ 2) (m ^ 2 * S ^ 2) (m ^ 2 * S ^ 2)
      (m ^ 3 * S * c) (m ^ 3 * S * c) hp
    omega
  have hb3_1 : 5 * (A ^ 3 * a ^ 2) ≤ 4 * (m ^ 2 * S * c) + m * S ^ 2 := by
    have hp : (A ^ 3 * a ^ 2) ^ 5 ≤
        (m ^ 2 * S * c) * (m ^ 2 * S * c) * (m ^ 2 * S * c) *
        (m ^ 2 * S * c) * (m * S ^ 2) := by
      have hlhs : (A ^ 3 * a ^ 2) ^ 5 = (A ^ 5) ^ 3 * (a ^ 5) ^ 2 := by
        rw [nat_mul_pow, ← nat_pow_mul, ← nat_pow_mul, ← nat_pow_mul, ← nat_pow_mul]
      have hle : (A ^ 5) ^ 3 * (a ^ 5) ^ 2 ≤ (m ^ 3 * S ^ 2) ^ 3 * (c ^ 2) ^ 2 :=
        Nat.mul_le_mul (nat_pow_le_pow_left 3 hA) (nat_pow_le_pow_left 2 ha)
      have hrhs : (m ^ 3 * S ^ 2) ^ 3 * (c ^ 2) ^ 2 =
          (m ^ 2 * S * c) * (m ^ 2 * S * c) * (m ^ 2 * S * c) *
          (m ^ 2 * S * c) * (m * S ^ 2) := by
        rw [nat_mul_pow, ← nat_pow_mul, ← nat_pow_mul, ← nat_pow_mul]
        have em : m ^ (3 * 3) = m ^ 2 * m ^ 2 * m ^ 2 * m ^ 2 * m := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        have es : S ^ (2 * 3) = S * S * S * S * S ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        have ec : c ^ (2 * 2) = c * c * c * c := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        rw [em, es, ec]; ac_rfl
      rw [hlhs, ← hrhs]
      exact hle
    have h5 := am_gm_5_root (A ^ 3 * a ^ 2) (m ^ 2 * S * c) (m ^ 2 * S * c) (m ^ 2 * S * c)
      (m ^ 2 * S * c) (m * S ^ 2) hp
    omega
  have hb3_2 : 5 * (A ^ 3 * a ^ 2) ≤ 2 * (m ^ 2 * S * c) + 2 * (m * S ^ 2) + m ^ 3 * c ^ 2 := by
    have hp : (A ^ 3 * a ^ 2) ^ 5 ≤
        (m ^ 2 * S * c) * (m ^ 2 * S * c) * (m * S ^ 2) *
        (m * S ^ 2) * (m ^ 3 * c ^ 2) := by
      have hlhs : (A ^ 3 * a ^ 2) ^ 5 = (A ^ 5) ^ 3 * (a ^ 5) ^ 2 := by
        rw [nat_mul_pow, ← nat_pow_mul, ← nat_pow_mul, ← nat_pow_mul, ← nat_pow_mul]
      have hle : (A ^ 5) ^ 3 * (a ^ 5) ^ 2 ≤ (m ^ 3 * S ^ 2) ^ 3 * (c ^ 2) ^ 2 :=
        Nat.mul_le_mul (nat_pow_le_pow_left 3 hA) (nat_pow_le_pow_left 2 ha)
      have hrhs : (m ^ 3 * S ^ 2) ^ 3 * (c ^ 2) ^ 2 =
          (m ^ 2 * S * c) * (m ^ 2 * S * c) * (m * S ^ 2) *
          (m * S ^ 2) * (m ^ 3 * c ^ 2) := by
        rw [nat_mul_pow, ← nat_pow_mul, ← nat_pow_mul, ← nat_pow_mul]
        have em : m ^ (3 * 3) = m ^ 2 * m ^ 2 * m * m * m ^ 3 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        have es : S ^ (2 * 3) = S * S * S ^ 2 * S ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        have ec : c ^ (2 * 2) = c * c * c ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        rw [em, es, ec]; ac_rfl
      rw [hlhs, ← hrhs]
      exact hle
    have h5 := am_gm_5_root (A ^ 3 * a ^ 2) (m ^ 2 * S * c) (m ^ 2 * S * c) (m * S ^ 2)
      (m * S ^ 2) (m ^ 3 * c ^ 2) hp
    omega
  have hb2_1 : 5 * (A ^ 2 * a ^ 3) ≤ S ^ 2 + 2 * (m * S * c) + 2 * (m ^ 2 * c ^ 2) := by
    have hp : (A ^ 2 * a ^ 3) ^ 5 ≤
        S ^ 2 * (m * S * c) * (m * S * c) * (m ^ 2 * c ^ 2) * (m ^ 2 * c ^ 2) := by
      have hlhs : (A ^ 2 * a ^ 3) ^ 5 = (A ^ 5) ^ 2 * (a ^ 5) ^ 3 := by
        rw [nat_mul_pow, ← nat_pow_mul, ← nat_pow_mul, ← nat_pow_mul, ← nat_pow_mul]
      have hle : (A ^ 5) ^ 2 * (a ^ 5) ^ 3 ≤ (m ^ 3 * S ^ 2) ^ 2 * (c ^ 2) ^ 3 :=
        Nat.mul_le_mul (nat_pow_le_pow_left 2 hA) (nat_pow_le_pow_left 3 ha)
      have hrhs : (m ^ 3 * S ^ 2) ^ 2 * (c ^ 2) ^ 3 =
          S ^ 2 * (m * S * c) * (m * S * c) * (m ^ 2 * c ^ 2) * (m ^ 2 * c ^ 2) := by
        rw [nat_mul_pow, ← nat_pow_mul, ← nat_pow_mul, ← nat_pow_mul]
        have em : m ^ (3 * 2) = m * m * m ^ 2 * m ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        have es : S ^ (2 * 2) = S ^ 2 * S * S := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        have ec : c ^ (2 * 3) = c * c * c ^ 2 * c ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        rw [em, es, ec]; ac_rfl
      rw [hlhs, ← hrhs]
      exact hle
    have h5 := am_gm_5_root (A ^ 2 * a ^ 3) (S ^ 2) (m * S * c) (m * S * c)
      (m ^ 2 * c ^ 2) (m ^ 2 * c ^ 2) hp
    omega
  have hb2_2 : 5 * (A ^ 2 * a ^ 3) ≤ 4 * (m * S * c) + m ^ 2 * c ^ 2 := by
    have hp : (A ^ 2 * a ^ 3) ^ 5 ≤
        (m * S * c) * (m * S * c) * (m * S * c) * (m * S * c) * (m ^ 2 * c ^ 2) := by
      have hlhs : (A ^ 2 * a ^ 3) ^ 5 = (A ^ 5) ^ 2 * (a ^ 5) ^ 3 := by
        rw [nat_mul_pow, ← nat_pow_mul, ← nat_pow_mul, ← nat_pow_mul, ← nat_pow_mul]
      have hle : (A ^ 5) ^ 2 * (a ^ 5) ^ 3 ≤ (m ^ 3 * S ^ 2) ^ 2 * (c ^ 2) ^ 3 :=
        Nat.mul_le_mul (nat_pow_le_pow_left 2 hA) (nat_pow_le_pow_left 3 ha)
      have hrhs : (m ^ 3 * S ^ 2) ^ 2 * (c ^ 2) ^ 3 =
          (m * S * c) * (m * S * c) * (m * S * c) * (m * S * c) * (m ^ 2 * c ^ 2) := by
        rw [nat_mul_pow, ← nat_pow_mul, ← nat_pow_mul, ← nat_pow_mul]
        have em : m ^ (3 * 2) = m * m * m * m * m ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        have es : S ^ (2 * 2) = S * S * S * S := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        have ec : c ^ (2 * 3) = c * c * c * c * c ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        rw [em, es, ec]; ac_rfl
      rw [hlhs, ← hrhs]
      exact hle
    have h5 := am_gm_5_root (A ^ 2 * a ^ 3) (m * S * c) (m * S * c) (m * S * c)
      (m * S * c) (m ^ 2 * c ^ 2) hp
    omega
  have hb1 : 5 * (A * a ^ 4) ≤ 2 * (S * c) + 3 * (m * c ^ 2) := by
    have hp : (A * a ^ 4) ^ 5 ≤
        (S * c) * (S * c) * (m * c ^ 2) * (m * c ^ 2) * (m * c ^ 2) := by
      have hlhs : (A * a ^ 4) ^ 5 = A ^ 5 * (a ^ 5) ^ 4 := by
        rw [nat_mul_pow, ← nat_pow_mul, ← nat_pow_mul]
      have hle : A ^ 5 * (a ^ 5) ^ 4 ≤ (m ^ 3 * S ^ 2) * (c ^ 2) ^ 4 :=
        Nat.mul_le_mul hA (nat_pow_le_pow_left 4 ha)
      have hrhs : (m ^ 3 * S ^ 2) * (c ^ 2) ^ 4 =
          (S * c) * (S * c) * (m * c ^ 2) * (m * c ^ 2) * (m * c ^ 2) := by
        rw [← nat_pow_mul]
        have em : m ^ 3 = m * m * m := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        have es : S ^ 2 = S * S := Nat.pow_two S
        have ec : c ^ (2 * 4) = c * c * c ^ 2 * c ^ 2 * c ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        rw [em, es, ec]; ac_rfl
      rw [hlhs, ← hrhs]
      exact hle
    have h5 := am_gm_5_root (A * a ^ 4) (S * c) (S * c) (m * c ^ 2) (m * c ^ 2) (m * c ^ 2) hp
    omega
  omega

/-- Discrete `(5/2, 5/3)` Holder inequality in exact `Nat` arithmetic over any list of sweeps. -/
theorem discrete_holder_5_2 (ps : List (Nat × Nat))
    (h : ∀ p ∈ ps, p.1 ^ 5 ≤ p.2 ^ 2) :
    (sumFst ps) ^ 5 ≤ ps.length ^ 3 * (sumSnd ps) ^ 2 := by
  induction ps with
  | nil => simp [sumFst, sumSnd]
  | cons hd tl ih =>
    have hhd : hd.1 ^ 5 ≤ hd.2 ^ 2 := h hd (List.mem_cons_self ..)
    have htl : (sumFst tl) ^ 5 ≤ tl.length ^ 3 * (sumSnd tl) ^ 2 :=
      ih (fun p hp => h p (List.mem_cons_of_mem hd hp))
    simp only [sumFst, sumSnd, List.length_cons]
    have hstep := holder_5_2_step htl hhd
    have hc1 : hd.1 + sumFst tl = sumFst tl + hd.1 := Nat.add_comm _ _
    have hc2 : hd.2 + sumSnd tl = sumSnd tl + hd.2 := Nat.add_comm _ _
    rw [hc1, hc2]
    exact hstep

theorem sweep_handoff_absorption {k T L : Nat} (h : (k + 1) * L ≤ T) :
    ((k + 1) * L) ^ 5 ≤ (k + 1) ^ 3 * T ^ 2 * L ^ 3 := by
  have h1 : ((k + 1) * L) ^ 5 = (k + 1) ^ 3 * ((k + 1) * L) ^ 2 * L ^ 3 := by
    rw [nat_mul_pow, nat_mul_pow]
    have e1 : (k + 1) ^ 5 = (k + 1) ^ 3 * (k + 1) ^ 2 := nat_pow_add (k + 1) 3 2
    have e2 : L ^ 5 = L ^ 2 * L ^ 3 := nat_pow_add L 2 3
    rw [e1, e2]
    simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [h1]
  have h2 : ((k + 1) * L) ^ 2 ≤ T ^ 2 := nat_pow_le_pow_left 2 h
  exact Nat.mul_le_mul_right (L ^ 3) (Nat.mul_le_mul_left ((k + 1) ^ 3) h2)

theorem sub_sqrt_threshold_iff {k T L : Nat} (hT : 0 < T) :
    ((k + 1) ^ 3 * T ^ 2 * L ^ 3) ^ 2 < T ^ 5 ↔ ((k + 1) * L) ^ 6 < T := by
  have hL : ((k + 1) ^ 3 * T ^ 2 * L ^ 3) ^ 2 = ((k + 1) * L) ^ 6 * T ^ 4 := by
    rw [nat_mul_pow, nat_mul_pow, nat_mul_pow]
    rw [← nat_pow_mul, ← nat_pow_mul, ← nat_pow_mul]
    ac_rfl
  have hR : T ^ 5 = T * T ^ 4 := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hL, hR]
  have hT4 : 0 < T ^ 4 := nat_pow_pos hT 4
  constructor
  · intro hlt
    exact nat_lt_of_mul_lt_mul_right hlt
  · intro hlt
    exact Nat.mul_lt_mul_of_pos_right hlt hT4

theorem sub_williams_threshold_iff {k T L : Nat} (hT : 0 < T) (hL : 0 < L) :
    ((k + 1) ^ 3 * T ^ 2 * L ^ 3) ^ 2 < T ^ 5 * L ^ 5 ↔ (k + 1) ^ 6 * L < T := by
  have hLHS : ((k + 1) ^ 3 * T ^ 2 * L ^ 3) ^ 2 = ((k + 1) ^ 6 * L) * (T ^ 4 * L ^ 5) := by
    rw [nat_mul_pow, nat_mul_pow, ← nat_pow_mul, ← nat_pow_mul, ← nat_pow_mul]
    have eL : L ^ (3 * 2) = L * L ^ 5 := by
      have : 3 * 2 = 1 + 5 := by decide
      rw [this, nat_pow_add, Nat.pow_one]
    rw [eL]
    simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hRHS : T ^ 5 * L ^ 5 = T * (T ^ 4 * L ^ 5) := by
    have eT : T ^ 5 = T * T ^ 4 := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [eT, Nat.mul_assoc]
  rw [hLHS, hRHS]
  have hpos : 0 < T ^ 4 * L ^ 5 := Nat.mul_pos (nat_pow_pos hT 4) (nat_pow_pos hL 5)
  constructor
  · intro hlt; exact nat_lt_of_mul_lt_mul_right hlt
  · intro hlt; exact Nat.mul_lt_mul_of_pos_right hlt hpos

theorem four_term_dual_cancellation {S a b u B L : Nat}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (h1 : a ≤ S) (h2 : b * L ≤ S)
    (h3 : B * L ≤ S * (a * u)) (h4 : B * u * L ≤ S * (a * b)) :
    B ^ 2 * L ^ 3 ≤ S ^ 5 := by
  have h1sq : a ^ 2 ≤ S ^ 2 := nat_pow_le_pow_left 2 h1
  have h12 : a ^ 2 * (b * L) ≤ S ^ 2 * S := Nat.mul_le_mul h1sq h2
  have h34 : (B * L) * (B * u * L) ≤ (S * (a * u)) * (S * (a * b)) := Nat.mul_le_mul h3 h4
  have hall := Nat.mul_le_mul h12 h34
  have hl : a ^ 2 * (b * L) * ((B * L) * (B * u * L)) = (B ^ 2 * L ^ 3) * (a ^ 2 * b * u) := by
    have eB : B ^ 2 = B * B := Nat.pow_two B
    have eL : L ^ 3 = L * L * L := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [eB, eL]
    simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hr : S ^ 2 * S * (S * (a * u) * (S * (a * b))) = S ^ 5 * (a ^ 2 * b * u) := by
    have eS : S ^ 5 = S ^ 2 * S * S * S := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    have ea : a ^ 2 = a * a := Nat.pow_two a
    rw [eS, ea]
    simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hl, hr] at hall
  have hpos : 0 < a ^ 2 * b * u := Nat.mul_pos (Nat.mul_pos (nat_pow_pos ha 2) hb) hu
  exact nat_le_of_mul_le_mul_right hpos hall

/-- Flagship Theorem 1: Monotone Sweep Holder Aggregation and Absorption Law. -/
theorem monotone_sweep_holder_aggregation_and_absorption_law :
    (∀ ps : List (Nat × Nat), (∀ p ∈ ps, p.1 ^ 5 ≤ p.2 ^ 2) →
        (sumFst ps) ^ 5 ≤ ps.length ^ 3 * (sumSnd ps) ^ 2) ∧
    (∀ ps : List (Nat × Nat), ∀ k T : Nat,
        (∀ p ∈ ps, p.1 ^ 5 ≤ p.2 ^ 2) → ps.length ≤ k + 1 → sumSnd ps ≤ 2 * T →
        (sumFst ps) ^ 5 ≤ 4 * (k + 1) ^ 3 * T ^ 2) ∧
    (∀ k T L : Nat, (k + 1) * L ≤ T → ((k + 1) * L) ^ 5 ≤ (k + 1) ^ 3 * T ^ 2 * L ^ 3) ∧
    (∀ k T L : Nat, 0 < T →
        (((k + 1) ^ 3 * T ^ 2 * L ^ 3) ^ 2 < T ^ 5 ↔ ((k + 1) * L) ^ 6 < T)) ∧
    (∀ k T L : Nat, 0 < T → 0 < L →
        (((k + 1) ^ 3 * T ^ 2 * L ^ 3) ^ 2 < T ^ 5 * L ^ 5 ↔ (k + 1) ^ 6 * L < T)) ∧
    (∀ S a b u B L : Nat, 0 < a → 0 < b → 0 < u →
        a ≤ S → b * L ≤ S → B * L ≤ S * (a * u) → B * u * L ≤ S * (a * b) →
        B ^ 2 * L ^ 3 ≤ S ^ 5) := by
  refine ⟨discrete_holder_5_2, ?_, @sweep_handoff_absorption, @sub_sqrt_threshold_iff,
    @sub_williams_threshold_iff, @four_term_dual_cancellation⟩
  intro ps k T hp hlen hsum
  have hbase := discrete_holder_5_2 ps hp
  have h1 : ps.length ^ 3 * (sumSnd ps) ^ 2 ≤ (k + 1) ^ 3 * (2 * T) ^ 2 :=
    Nat.mul_le_mul (nat_pow_le_pow_left 3 hlen) (nat_pow_le_pow_left 2 hsum)
  have h2 : (k + 1) ^ 3 * (2 * T) ^ 2 = 4 * (k + 1) ^ 3 * T ^ 2 := by
    rw [nat_mul_pow]
    have e4 : 2 ^ 2 = 4 := by decide
    rw [e4]
    ac_rfl
  rw [h2] at h1
  exact Nat.le_trans hbase h1

-- ============================================================================
-- Section 2: Two-Tape Phase-Diagram Orthogonality & Multi-Tape Serret Exponents (Part 2)
-- ============================================================================

def serretDen (l : Nat) : Nat := 2 * l ^ 2 + l + 1
def serretEtaNum (l : Nat) : Nat := 2 * l ^ 2
def serretOneMinusEtaNum (l : Nat) : Nat := l + 1

theorem two_tape_crossover_iff (d kappaN muN : Nat) :
    3 * (2 * d + 3 * kappaN) < 5 * (2 * muN) ↔ 6 * d + 9 * kappaN < 10 * muN := by
  omega

theorem two_tape_full_speed_dominance {d kappaN muN : Nat}
    (hmu : 3 * d ≤ 4 * muN) (hkap : 6 * kappaN < d) :
    6 * d + 9 * kappaN < 10 * muN := by
  omega

theorem symmetric_two_tape_reversal_exponent {n T L k num den : Nat}
    (hTn : n ≤ T) (hnd : num ≤ den)
    (hbranch : num * n ≤ den * ((k + 1) * L) ∨
               (num * n) ^ 5 ≤ den ^ 5 * ((k + 1) ^ 3 * T ^ 2 * L ^ 3)) :
    (num * n) ^ 5 ≤ den ^ 5 * ((k + 1) ^ 3 * T ^ 2 * L ^ 3) := by
  cases hbranch with
  | inr h => exact h
  | inl h =>
    have h3 : (num * n) ^ 3 ≤ (den * ((k + 1) * L)) ^ 3 := nat_pow_le_pow_left 3 h
    have h2 : (num * n) ^ 2 ≤ (den * T) ^ 2 :=
      nat_pow_le_pow_left 2 (Nat.mul_le_mul hnd hTn)
    have h5 := Nat.mul_le_mul h3 h2
    have hl : (num * n) ^ 3 * (num * n) ^ 2 = (num * n) ^ 5 :=
      (nat_pow_add (num * n) 3 2).symm
    have hr : (den * ((k + 1) * L)) ^ 3 * (den * T) ^ 2 =
        den ^ 5 * ((k + 1) ^ 3 * T ^ 2 * L ^ 3) := by
      rw [nat_mul_pow, nat_mul_pow, nat_mul_pow]
      have ed : den ^ 3 * den ^ 2 = den ^ 5 := (nat_pow_add den 3 2).symm
      calc
        den ^ 3 * ((k + 1) ^ 3 * L ^ 3) * (den ^ 2 * T ^ 2)
            = (den ^ 3 * den ^ 2) * ((k + 1) ^ 3 * T ^ 2 * L ^ 3) := by
              simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = den ^ 5 * ((k + 1) ^ 3 * T ^ 2 * L ^ 3) := by rw [ed]
    rw [hl, hr] at h5
    exact h5

theorem serret_eta_partition (l : Nat) :
    serretEtaNum l + serretOneMinusEtaNum l = serretDen l := by
  simp only [serretEtaNum, serretOneMinusEtaNum, serretDen]
  omega

theorem serret_weighted_gmean_min {M A B l : Nat} (hA : M ≤ A) (hB : M ≤ B) :
    M ^ serretDen l ≤ A ^ serretEtaNum l * B ^ serretOneMinusEtaNum l := by
  rw [← serret_eta_partition l, nat_pow_add]
  exact Nat.mul_le_mul (nat_pow_le_pow_left _ hA) (nat_pow_le_pow_left _ hB)

theorem serret_unconditional_g1_exponent {l : Nat} (hl : 1 ≤ l) :
    2 * l ^ 2 + (2 * l ^ 2 - l) = 4 * l ^ 2 - l := by
  have hle : l ≤ 2 * l ^ 2 := by
    rw [Nat.pow_two]
    have h1 : l ≤ l * l := Nat.le_mul_of_pos_right l hl
    omega
  omega

theorem serret_absorption_iff {l K D W1 L g1 : Nat}
    (hl : 1 ≤ l) (hK : 0 < K) (hW1 : 0 < W1) (hL : 0 < L) (hg1 : 0 < g1) :
    (K ^ (l + 1) * W1 * L ^ l * g1 ^ (2 * l ^ 2 - l)) ^ (2 * l ^ 2 + l + 1) ≤
      (K ^ (l + 1) * D ^ (2 * l ^ 2) * W1 * L ^ (2 * l ^ 2 + l) *
        g1 ^ (2 * l ^ 2 - l)) ^ (l + 1) ↔
    K ^ (l + 1) * W1 * g1 ^ (2 * l ^ 2 - l) ≤ D ^ (l + 1) * L := by
  let C := K ^ ((l + 1) * (l + 1)) * W1 ^ (l + 1) *
    L ^ (l * (2 * l ^ 2 + l + 1)) * g1 ^ ((2 * l ^ 2 - l) * (l + 1))
  have hCpos : 0 < C :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (nat_pow_pos hK _) (nat_pow_pos hW1 _))
      (nat_pow_pos hL _)) (nat_pow_pos hg1 _)
  have hLHS :
      (K ^ (l + 1) * W1 * L ^ l * g1 ^ (2 * l ^ 2 - l)) ^ (2 * l ^ 2 + l + 1) =
        (K ^ (l + 1) * W1 * g1 ^ (2 * l ^ 2 - l)) ^ (2 * l ^ 2) * C := by
    simp only [C, nat_mul_pow, ← nat_pow_mul]
    have eK : (l + 1) * (2 * l ^ 2 + l + 1) = (l + 1) * (2 * l ^ 2) + (l + 1) * (l + 1) := by
      have : 2 * l ^ 2 + l + 1 = 2 * l ^ 2 + (l + 1) := by omega
      rw [this, Nat.mul_add]
    have eg : (2 * l ^ 2 - l) * (2 * l ^ 2 + l + 1) =
        (2 * l ^ 2 - l) * (2 * l ^ 2) + (2 * l ^ 2 - l) * (l + 1) := by
      have : 2 * l ^ 2 + l + 1 = 2 * l ^ 2 + (l + 1) := by omega
      rw [this, Nat.mul_add]
    have eW : 2 * l ^ 2 + l + 1 = 2 * l ^ 2 + (l + 1) := by omega
    rw [eK, eg, eW, Nat.pow_add K, Nat.pow_add W1, Nat.pow_add g1]
    ac_rfl
  have hRHS :
      (K ^ (l + 1) * D ^ (2 * l ^ 2) * W1 * L ^ (2 * l ^ 2 + l) *
        g1 ^ (2 * l ^ 2 - l)) ^ (l + 1) =
        (D ^ (l + 1) * L) ^ (2 * l ^ 2) * C := by
    simp only [C, nat_mul_pow, ← nat_pow_mul]
    have eD : 2 * l ^ 2 * (l + 1) = (l + 1) * (2 * l ^ 2) := Nat.mul_comm _ _
    have eL : (2 * l ^ 2 + l) * (l + 1) = 2 * l ^ 2 + l * (2 * l ^ 2 + l + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
      have h1 : 2 * l ^ 2 * l = l * (2 * l ^ 2) := Nat.mul_comm _ _
      have h2 : l * l = l ^ 2 := (Nat.pow_two l).symm
      omega
    rw [eD, eL, Nat.pow_add L (2 * l ^ 2) (l * (2 * l ^ 2 + l + 1))]
    ac_rfl
  rw [hLHS, hRHS]
  have h2l2 : 2 * l ^ 2 ≥ 1 := by
    have : 1 ≤ l ^ 2 := nat_pow_pos hl 2
    omega
  constructor
  · intro hle
    exact nat_le_of_pow_le_pow h2l2 (nat_le_of_mul_le_mul_right hCpos hle)
  · intro hle
    exact Nat.mul_le_mul_right C (nat_pow_le_pow_left (2 * l ^ 2) hle)

/-- Flagship Theorem 2: Two-Tape Phase-Diagram Orthogonality and Multi-Tape Serret Exponents. -/
theorem two_tape_phase_orthogonality_and_serret_exponents :
    (∀ d kappaN muN : Nat,
        3 * (2 * d + 3 * kappaN) < 5 * (2 * muN) ↔ 6 * d + 9 * kappaN < 10 * muN) ∧
    (∀ d kappaN muN : Nat, 3 * d ≤ 4 * muN → 6 * kappaN < d → 6 * d + 9 * kappaN < 10 * muN) ∧
    (∀ n T L k num den : Nat, n ≤ T → num ≤ den →
        (num * n ≤ den * ((k + 1) * L) ∨
          (num * n) ^ 5 ≤ den ^ 5 * ((k + 1) ^ 3 * T ^ 2 * L ^ 3)) →
        (num * n) ^ 5 ≤ den ^ 5 * ((k + 1) ^ 3 * T ^ 2 * L ^ 3)) ∧
    (∀ l : Nat, serretEtaNum l + serretOneMinusEtaNum l = serretDen l) ∧
    (∀ l : Nat, 1 ≤ l → 2 * l ^ 2 + (2 * l ^ 2 - l) = 4 * l ^ 2 - l) ∧
    (∀ l K D W1 L g1 : Nat, 1 ≤ l → 0 < K → 0 < W1 → 0 < L → 0 < g1 →
        ((K ^ (l + 1) * W1 * L ^ l * g1 ^ (2 * l ^ 2 - l)) ^ (2 * l ^ 2 + l + 1) ≤
          (K ^ (l + 1) * D ^ (2 * l ^ 2) * W1 * L ^ (2 * l ^ 2 + l) *
            g1 ^ (2 * l ^ 2 - l)) ^ (l + 1) ↔
          K ^ (l + 1) * W1 * g1 ^ (2 * l ^ 2 - l) ≤ D ^ (l + 1) * L)) ∧
    (serretDen 1 = 4 ∧ serretDen 2 = 11 ∧
      serretEtaNum 1 + 1 = 3 ∧ serretEtaNum 2 * 1 + 1 * 2 = 10) := by
  refine ⟨two_tape_crossover_iff, @two_tape_full_speed_dominance,
    @symmetric_two_tape_reversal_exponent, serret_eta_partition,
    @serret_unconditional_g1_exponent, @serret_absorption_iff, ?_⟩
  decide

-- ============================================================================
-- Section 3: Odd-Integer Cyclic-Minimum & Exact Binary Carry-Count Laws (Part 3)
-- ============================================================================

/-- Reduced residue representative in `{1, ..., 2^k - 1}` modulo `n = 2^k - 1`. -/
def red (k x : Nat) : Nat :=
  let n := 2 ^ k - 1
  if x % n = 0 then n else x % n

/-- Right cyclic `k`-bit rotation `rot_k(s, x) = red_k(2^(k - s mod k) * x)`. -/
def rot (k s x : Nat) : Nat :=
  red k (2 ^ (k - s % k) * x)

def cyclicMinAux (k P : Nat) : Nat → Nat
  | 0 => rot k 0 P
  | j + 1 => min (rot k j P) (cyclicMinAux k P j)

/-- Cyclic minimum `μ_k(P) = min_{0 ≤ s < k} rot_k(s, P)`. -/
def cyclicMin (k P : Nat) : Nat :=
  cyclicMinAux k P k

theorem two_pow_ge_two {k : Nat} (hk : 1 ≤ k) : 2 ≤ 2 ^ k := by
  cases k with
  | zero => omega
  | succ m =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ m := nat_pow_pos (by omega) m
    omega

theorem two_pow_ge_four {k : Nat} (hk : 2 ≤ k) : 4 ≤ 2 ^ k := by
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ r =>
      rw [Nat.pow_succ, Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ r := nat_pow_pos (by omega) r
      omega

theorem two_pow_sub_one_pos {k : Nat} (hk : 1 ≤ k) : 0 < 2 ^ k - 1 := by
  have := two_pow_ge_two hk; omega

theorem two_pow_mul_mod_mersenne (k x : Nat) (hk : 1 ≤ k) :
    (2 ^ k * x) % (2 ^ k - 1) = x % (2 ^ k - 1) := by
  have h2 := two_pow_ge_two hk
  have hsplit : 2 ^ k * x = (2 ^ k - 1) * x + x := by
    have : 2 ^ k = (2 ^ k - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.add_mul, Nat.one_mul]
  rw [hsplit, Nat.mul_add_mod]

theorem two_pow_kmul_add_mod (k q r x : Nat) (hk : 1 ≤ k) :
    (2 ^ (k * q + r) * x) % (2 ^ k - 1) = (2 ^ r * x) % (2 ^ k - 1) := by
  induction q with
  | zero => simp
  | succ m ih =>
    have hexp : k * (m + 1) + r = k + (k * m + r) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hexp, Nat.pow_add, Nat.mul_assoc, two_pow_mul_mod_mersenne k _ hk]
    exact ih

theorem two_pow_mod_shift_eq (k a b x : Nat) (hk : 1 ≤ k) (h : a % k = b % k) :
    (2 ^ a * x) % (2 ^ k - 1) = (2 ^ b * x) % (2 ^ k - 1) := by
  have ha : a = k * (a / k) + a % k := (Nat.div_add_mod a k).symm
  have hb : b = k * (b / k) + b % k := (Nat.div_add_mod b k).symm
  conv => lhs; rw [ha]
  conv => rhs; rw [hb]
  rw [two_pow_kmul_add_mod k (a / k) (a % k) x hk,
      two_pow_kmul_add_mod k (b / k) (b % k) x hk, h]

theorem two_pow_mul_mod_zero_iff (k a x : Nat) (hk : 1 ≤ k) :
    (2 ^ a * x) % (2 ^ k - 1) = 0 ↔ x % (2 ^ k - 1) = 0 := by
  constructor
  · intro h0
    have hmul : (2 ^ (k - a % k) * (2 ^ a * x)) % (2 ^ k - 1) = 0 := by
      rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
    rw [← Nat.mul_assoc, ← Nat.pow_add] at hmul
    have hmod : (k - a % k + a) % k = 0 % k := by
      have ha : a % k < k := Nat.mod_lt a (by omega)
      have heq : k - a % k + a = k * (a / k + 1) := by
        have hd := Nat.div_add_mod a k
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [heq, Nat.mul_mod_right, Nat.zero_mod]
    rw [two_pow_mod_shift_eq k _ 0 x hk hmod, Nat.pow_zero, Nat.one_mul] at hmul
    exact hmul
  · intro h0
    rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]

theorem red_bounds {k x : Nat} (hk : 1 ≤ k) : 1 ≤ red k x ∧ red k x ≤ 2 ^ k - 1 := by
  have hpos := two_pow_sub_one_pos hk
  simp only [red]
  split
  · exact ⟨hpos, Nat.le_refl _⟩
  · next hne =>
    have hlt := Nat.mod_lt x hpos
    exact ⟨Nat.pos_of_ne_zero hne, Nat.le_of_lt hlt⟩

theorem red_mod (k x : Nat) : red k x % (2 ^ k - 1) = x % (2 ^ k - 1) := by
  simp only [red]
  split
  · next h0 => rw [Nat.mod_self, h0]
  · rw [Nat.mod_mod]

theorem red_eq_self {k x : Nat} (h1 : 1 ≤ x) (h2 : x ≤ 2 ^ k - 1) : red k x = x := by
  simp only [red]
  by_cases heq : x = 2 ^ k - 1
  · subst heq; simp
  · have hlt : x < 2 ^ k - 1 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hne : x ≠ 0 := by omega
    simp [hne]

theorem rot_zero_eq_red (k x : Nat) (hk : 1 ≤ k) : rot k 0 x = red k x := by
  simp only [rot, Nat.zero_mod, Nat.sub_zero, red, two_pow_mul_mod_mersenne k x hk]

theorem rot_eq_split {k s P : Nat} (hk : 2 ≤ k) (hs : s < k)
    (hP1 : 1 ≤ P) (hP2 : P ≤ 2 ^ k - 2) :
    rot k s P = (P % 2 ^ s) * 2 ^ (k - s) + P / 2 ^ s := by
  have hk1 : 1 ≤ k := by omega
  have h2k := two_pow_ge_four hk
  let q := P % 2 ^ s
  let r := P / 2 ^ s
  have hdiv : 2 ^ s * r + q = P := Nat.div_add_mod P (2 ^ s)
  have hq_lt : q < 2 ^ s := Nat.mod_lt P (nat_pow_pos (by omega) s)
  have hpow_split : 2 ^ (k - s) * 2 ^ s = 2 ^ k := by
    rw [← Nat.pow_add]
    have : k - s + s = k := by omega
    rw [this]
  have hr_lt : r < 2 ^ (k - s) := by
    by_cases h : r < 2 ^ (k - s)
    · exact h
    · have hge : 2 ^ (k - s) ≤ r := Nat.le_of_not_lt h
      have hm : 2 ^ s * 2 ^ (k - s) ≤ 2 ^ s * r := Nat.mul_le_mul_left _ hge
      have hcomm : 2 ^ s * 2 ^ (k - s) = 2 ^ k := by rw [Nat.mul_comm, hpow_split]
      omega
  let y := q * 2 ^ (k - s) + r
  have hy_pos : 1 ≤ y := by
    dsimp only [y]
    by_cases hqr : q = 0 ∧ r = 0
    · obtain ⟨hq0, hr0⟩ := hqr
      rw [hq0, hr0, Nat.mul_zero, Nat.add_zero] at hdiv
      omega
    · by_cases hq0 : q = 0
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (fun hr0 => hqr ⟨hq0, hr0⟩)
        exact Nat.le_trans hr1 (Nat.le_add_left _ _)
      · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
        have h2p : 1 ≤ 2 ^ (k - s) := nat_pow_pos (by omega) (k - s)
        have hqm : 1 ≤ q * 2 ^ (k - s) := Nat.mul_pos hq1 h2p
        exact Nat.le_trans hqm (Nat.le_add_right _ _)
  have hy_lt_n : y < 2 ^ k - 1 := by
    dsimp only [y]
    have hq_le : q ≤ 2 ^ s - 1 := by omega
    have hr_le : r ≤ 2 ^ (k - s) - 1 := by omega
    have h2s_pos : 1 ≤ 2 ^ s := nat_pow_pos (by omega) s
    have h2ks_pos : 1 ≤ 2 ^ (k - s) := nat_pow_pos (by omega) (k - s)
    have hmul_max : (2 ^ s - 1) * 2 ^ (k - s) + (2 ^ (k - s) - 1) = 2 ^ k - 1 := by
      have h1 : (2 ^ s - 1) * 2 ^ (k - s) + 2 ^ (k - s) = 2 ^ s * 2 ^ (k - s) := by
        have : 2 ^ s = (2 ^ s - 1) + 1 := by omega
        conv => rhs; rw [this]
        rw [Nat.add_mul, Nat.one_mul]
      have h2 : 2 ^ s * 2 ^ (k - s) = 2 ^ k := by rw [Nat.mul_comm, hpow_split]
      omega
    have hyle : q * 2 ^ (k - s) + r ≤ 2 ^ k - 1 := by
      have h1 : q * 2 ^ (k - s) ≤ (2 ^ s - 1) * 2 ^ (k - s) :=
        Nat.mul_le_mul_right _ hq_le
      omega
    by_cases heq : q * 2 ^ (k - s) + r = 2 ^ k - 1
    · have hq_eq : q = 2 ^ s - 1 := by
        by_cases hqlt : q < 2 ^ s - 1
        · have h1 : q + 1 ≤ 2 ^ s - 1 := by omega
          have h2 : (q + 1) * 2 ^ (k - s) ≤ (2 ^ s - 1) * 2 ^ (k - s) :=
            Nat.mul_le_mul_right _ h1
          rw [Nat.add_mul, Nat.one_mul] at h2
          omega
        · omega
      have hr_eq : r = 2 ^ (k - s) - 1 := by
        have h1 : q * 2 ^ (k - s) = (2 ^ s - 1) * 2 ^ (k - s) := by rw [hq_eq]
        omega
      have hP_eq : P = 2 ^ k - 1 := by
        rw [← hdiv, hq_eq, hr_eq]
        have h1 : 2 ^ s * (2 ^ (k - s) - 1) + 2 ^ s = 2 ^ s * 2 ^ (k - s) := by
          have : 2 ^ (k - s) = (2 ^ (k - s) - 1) + 1 := by omega
          conv => rhs; rw [this]
          rw [Nat.mul_add, Nat.mul_one]
        have h2 : 2 ^ s * 2 ^ (k - s) = 2 ^ k := by rw [Nat.mul_comm, hpow_split]
        omega
      omega
    · omega
  have hident : 2 ^ (k - s) * P = (2 ^ k - 1) * r + y := by
    calc
      2 ^ (k - s) * P = 2 ^ (k - s) * (2 ^ s * r + q) := by rw [hdiv]
      _ = (2 ^ (k - s) * 2 ^ s) * r + q * 2 ^ (k - s) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (k - s)) q]
      _ = 2 ^ k * r + q * 2 ^ (k - s) := by rw [hpow_split]
      _ = ((2 ^ k - 1) + 1) * r + q * 2 ^ (k - s) := by
        have : 2 ^ k = (2 ^ k - 1) + 1 := by omega
        rw [← this]
      _ = (2 ^ k - 1) * r + y := by
        rw [Nat.add_mul, Nat.one_mul]; dsimp only [y]; omega
  simp only [rot, Nat.mod_eq_of_lt hs, red]
  rw [hident, Nat.mul_add_mod, Nat.mod_eq_of_lt hy_lt_n]
  have hy_ne : y ≠ 0 := by omega
  simp only [hy_ne, ↓reduceIte, y, q, r]

theorem cyclicMinAux_le_zero (k P j : Nat) : cyclicMinAux k P j ≤ rot k 0 P := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    simp only [cyclicMinAux]
    exact Nat.le_trans (Nat.min_le_right _ _) ih

theorem cyclicMinAux_le_rot (k P j s : Nat) (hs : s < j) :
    cyclicMinAux k P j ≤ rot k s P := by
  induction j with
  | zero => omega
  | succ m ih =>
    simp only [cyclicMinAux]
    by_cases hsm : s = m
    · subst hsm; exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih (by omega))

theorem cyclicMinAux_mem (k P j : Nat) :
    ∃ s, (s < j ∨ s = 0) ∧ cyclicMinAux k P j = rot k s P := by
  induction j with
  | zero => exact ⟨0, Or.inr rfl, rfl⟩
  | succ m ih =>
    obtain ⟨s, hs, hEq⟩ := ih
    simp only [cyclicMinAux]
    by_cases h : rot k m P ≤ cyclicMinAux k P m
    · rw [Nat.min_eq_left h]
      exact ⟨m, Or.inl (by omega), rfl⟩
    · have h' : cyclicMinAux k P m ≤ rot k m P := Nat.le_of_not_le h
      rw [Nat.min_eq_right h']
      exact ⟨s, by cases hs with | inl h1 => exact Or.inl (by omega) | inr h2 => exact Or.inr h2, hEq⟩

theorem cyclicMin_mem {k P : Nat} (hk : 1 ≤ k) :
    ∃ s < k, cyclicMin k P = rot k s P := by
  obtain ⟨s, hs, hEq⟩ := cyclicMinAux_mem k P k
  exact ⟨s, by cases hs with | inl h => exact h | inr h => omega, hEq⟩

/-- Lemma (Odd-integer cyclic-minimum inequality):
    For every `k ≥ 2` and odd `1 ≤ P ≤ 2^k - 3`,
    `(cyclicMin k P = P ∨ 2^k < P * cyclicMin k P)` and
    `min P (2^k / P + 1) ≤ cyclicMin k P`. -/
theorem odd_cyclic_min_law {k P : Nat} (hk : 2 ≤ k) (hodd : P % 2 = 1)
    (hP1 : 1 ≤ P) (hP2 : P ≤ 2 ^ k - 3) :
    (cyclicMin k P = P ∨ 2 ^ k < P * cyclicMin k P) ∧
    min P (2 ^ k / P + 1) ≤ cyclicMin k P := by
  have hk1 : 1 ≤ k := by omega
  have h2k := two_pow_ge_four hk
  have hP2' : P ≤ 2 ^ k - 2 := by omega
  obtain ⟨s, hs, hEq⟩ := cyclicMin_mem (P := P) hk1
  have hrot0 : rot k 0 P = P := by
    rw [rot_zero_eq_red k P hk1]
    exact red_eq_self hP1 (by omega)
  have hleP : cyclicMin k P ≤ P := by
    have h0 := cyclicMinAux_le_zero k P k
    rw [hrot0] at h0
    exact h0
  by_cases hs0 : s = 0
  · subst hs0
    have hyP : cyclicMin k P = P := by rw [hEq, hrot0]
    exact ⟨Or.inl hyP, by rw [hyP]; exact Nat.min_le_left _ _⟩
  · have hs1 : 1 ≤ s := by omega
    have hsplit := rot_eq_split hk hs hP1 hP2'
    rw [← hEq] at hsplit
    let q := P % 2 ^ s
    let r := P / 2 ^ s
    have hdiv : 2 ^ s * r + q = P := Nat.div_add_mod P (2 ^ s)
    have hpow_split : 2 ^ s * 2 ^ (k - s) = 2 ^ k := by
      rw [← Nat.pow_add]
      have : s + (k - s) = k := by omega
      rw [this]
    have hq_pos : 1 ≤ q := by
      have h2dvd : 2 ∣ 2 ^ s := by
        cases s with
        | zero => omega
        | succ m =>
          rw [Nat.pow_succ]
          exact ⟨2 ^ m, Nat.mul_comm _ _⟩
      have hqmod : q % 2 = P % 2 := Nat.mod_mod_of_dvd P h2dvd
      omega
    have hr_pos : 1 ≤ r := by
      by_cases hr0 : r = 0
      · have hPq : P = q := by rw [← hdiv, hr0, Nat.mul_zero, Nat.zero_add]
        have hks : 1 ≤ k - s := by omega
        have h2ks : 2 ≤ 2 ^ (k - s) := two_pow_ge_two hks
        have hy_gt : P < cyclicMin k P := by
          have hsplit' : cyclicMin k P = q * 2 ^ (k - s) + r := hsplit
          rw [hsplit', hr0, Nat.add_zero, hPq]
          have : q * 2 ≤ q * 2 ^ (k - s) := Nat.mul_le_mul_left q h2ks
          omega
        omega
      · exact Nat.pos_of_ne_zero hr0
    have hmul : 2 ^ k < P * cyclicMin k P := by
      have hexp : P * cyclicMin k P =
          (r * q) * 2 ^ k + q * q * 2 ^ (k - s) + r * r * 2 ^ s + r * q := by
        have hsplit' : cyclicMin k P = q * 2 ^ (k - s) + r := hsplit
        rw [hsplit']
        conv => lhs; arg 1; rw [← hdiv]
        simp only [Nat.add_mul, Nat.mul_add]
        have t1 : 2 ^ s * r * (q * 2 ^ (k - s)) = (r * q) * 2 ^ k := by
          calc
            2 ^ s * r * (q * 2 ^ (k - s)) = (r * q) * (2 ^ s * 2 ^ (k - s)) := by ac_rfl
            _ = (r * q) * 2 ^ k := by rw [hpow_split]
        have t2 : 2 ^ s * r * r = r * r * 2 ^ s := by ac_rfl
        have t3 : q * (q * 2 ^ (k - s)) = q * q * 2 ^ (k - s) := by ac_rfl
        have t4 : q * r = r * q := Nat.mul_comm q r
        rw [t1, t2, t3, t4]
        omega
      have hrq : 1 ≤ r * q := Nat.mul_pos hr_pos hq_pos
      have hterm1 : 2 ^ k ≤ (r * q) * 2 ^ k := Nat.le_mul_of_pos_left (2 ^ k) hrq
      omega
    have hdiv_lt : 2 ^ k / P + 1 ≤ cyclicMin k P := by
      have h1 : P * (2 ^ k / P) ≤ 2 ^ k := Nat.mul_div_le (2 ^ k) P
      have hlt : P * (2 ^ k / P) < P * cyclicMin k P := Nat.lt_of_le_of_lt h1 hmul
      have hlt' : 2 ^ k / P < cyclicMin k P := Nat.lt_of_mul_lt_mul_left hlt
      omega
    exact ⟨Or.inr hmul, Nat.le_trans (Nat.min_le_right _ _) hdiv_lt⟩

theorem odd_cyclic_min_of_large_P {k P : Nat} (hk : 2 ≤ k) (hodd : P % 2 = 1)
    (hP1 : 1 ≤ P) (hP2 : P ≤ 2 ^ k - 3) (hsq : 2 ^ k < P * P) :
    2 ^ k < P * cyclicMin k P := by
  have h := (odd_cyclic_min_law hk hodd hP1 hP2).1
  cases h with
  | inl heq => rw [heq]; exact hsq
  | inr hgt => exact hgt

-- ---- Exact Binary Carry-Count Conservation and Zero-Run Length Bound ----

def powSum : List Nat → Nat
  | [] => 0
  | e :: es => 2 ^ e + powSum es

def hammingWeight (n : Nat) : Nat :=
  if h : n = 0 then 0 else n % 2 + hammingWeight (n / 2)

def countAt (es : List Nat) (j : Nat) : Nat :=
  (es.filter (fun e => e == j)).length

def carryIn (es : List Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => (countAt es j + carryIn es j) / 2

def carryOut (es : List Nat) (j : Nat) : Nat :=
  (countAt es j + carryIn es j) / 2

def bitOut (es : List Nat) (j : Nat) : Nat :=
  (countAt es j + carryIn es j) % 2

def sumLow (es : List Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => sumLow es K + countAt es K * 2 ^ K

def bitVal (es : List Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => bitVal es K + bitOut es K * 2 ^ K

def weightLow (es : List Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => weightLow es K + bitOut es K

def carrySum (es : List Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => carrySum es K + carryOut es K

def countLow (es : List Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => countLow es K + countAt es K

theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

theorem sumLow_eq_bitVal_add_carry (es : List Nat) (K : Nat) :
    sumLow es K = bitVal es K + carryIn es K * 2 ^ K := by
  induction K with
  | zero => simp [sumLow, bitVal, carryIn]
  | succ k ih =>
    simp only [sumLow, bitVal, carryIn]
    rw [ih]
    have hdm : 2 * ((countAt es k + carryIn es k) / 2) +
        (countAt es k + carryIn es k) % 2 = countAt es k + carryIn es k :=
      Nat.div_add_mod _ 2
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    simp only [bitOut]
    have h1 : (carryIn es k + countAt es k) * 2 ^ k =
        ((countAt es k + carryIn es k) % 2) * 2 ^ k +
        ((countAt es k + carryIn es k) / 2) * (2 * 2 ^ k) := by
      have hc : carryIn es k + countAt es k = countAt es k + carryIn es k := Nat.add_comm _ _
      conv => lhs; rw [hc, ← hdm]
      rw [Nat.add_mul]
      have h2 : 2 * ((countAt es k + carryIn es k) / 2) * 2 ^ k =
          (countAt es k + carryIn es k) / 2 * (2 * 2 ^ k) := by ac_rfl
      omega
    have h2 : carryIn es k * 2 ^ k + countAt es k * 2 ^ k =
        (carryIn es k + countAt es k) * 2 ^ k := (Nat.add_mul _ _ _).symm
    omega

theorem countLow_eq_conservation (es : List Nat) (K : Nat) :
    countLow es K = weightLow es K + carrySum es K + carryIn es K := by
  induction K with
  | zero => simp [countLow, weightLow, carrySum, carryIn]
  | succ k ih =>
    simp only [countLow, weightLow, carrySum, carryIn, carryOut, bitOut]
    have hdm : 2 * ((countAt es k + carryIn es k) / 2) +
        (countAt es k + carryIn es k) % 2 = countAt es k + carryIn es k :=
      Nat.div_add_mod _ 2
    omega

theorem countAt_cons (hd : Nat) (tl : List Nat) (j : Nat) :
    countAt (hd :: tl) j = (if hd == j then 1 else 0) + countAt tl j := by
  by_cases h : hd = j
  · subst h; simp [countAt, List.filter, Nat.add_comm]
  · have hbeq : (hd == j) = false := beq_false_of_ne h
    simp [countAt, List.filter, hbeq]

theorem sumLow_cons (hd : Nat) (tl : List Nat) (K : Nat) :
    sumLow (hd :: tl) K = (if hd < K then 2 ^ hd else 0) + sumLow tl K := by
  induction K with
  | zero => simp [sumLow]
  | succ k ih =>
    simp only [sumLow, countAt_cons, Nat.add_mul]
    rw [ih]
    by_cases hlt : hd < k
    · have hne : (hd == k) = false := by simp; omega
      have hlt' : hd < k + 1 := by omega
      simp [hlt, hlt', hne]
      omega
    · by_cases heq : hd = k
      · subst heq
        simp
        omega
      · have hne : (hd == k) = false := by simp; omega
        have hnot : ¬(hd < k + 1) := by omega
        simp [hlt, hnot, hne]

theorem countLow_cons (hd : Nat) (tl : List Nat) (K : Nat) :
    countLow (hd :: tl) K = (if hd < K then 1 else 0) + countLow tl K := by
  induction K with
  | zero => simp [countLow]
  | succ k ih =>
    simp only [countLow, countAt_cons]
    rw [ih]
    by_cases hlt : hd < k
    · have hne : (hd == k) = false := by simp; omega
      have hlt' : hd < k + 1 := by omega
      simp [hlt, hlt', hne]
      omega
    · by_cases heq : hd = k
      · subst heq
        simp
        omega
      · have hne : (hd == k) = false := by simp; omega
        have hnot : ¬(hd < k + 1) := by omega
        simp [hlt, hnot, hne]

theorem sumLow_eq_powSum {es : List Nat} {K : Nat} (h : ∀ e ∈ es, e < K) :
    sumLow es K = powSum es := by
  induction es with
  | nil =>
    induction K with
    | zero => rfl
    | succ k ih => simp [sumLow, countAt, ih]
  | cons hd tl ih =>
    have hhd : hd < K := h hd (List.mem_cons_self ..)
    have htl := ih (fun e he => h e (List.mem_cons_of_mem hd he))
    rw [sumLow_cons]
    simp [hhd, htl, powSum]

theorem countLow_eq_length {es : List Nat} {K : Nat} (h : ∀ e ∈ es, e < K) :
    countLow es K = es.length := by
  induction es with
  | nil =>
    induction K with
    | zero => rfl
    | succ k ih => simp [countLow, countAt, ih]
  | cons hd tl ih =>
    have hhd : hd < K := h hd (List.mem_cons_self ..)
    have htl := ih (fun e he => h e (List.mem_cons_of_mem hd he))
    rw [countLow_cons]
    simp [hhd, htl]
    omega

theorem bitVal_lt_two_pow (es : List Nat) (K : Nat) : bitVal es K < 2 ^ K := by
  induction K with
  | zero => simp [bitVal]
  | succ k ih =>
    simp only [bitVal]
    have hb : bitOut es k ≤ 1 := by simp only [bitOut]; omega
    have hm : bitOut es k * 2 ^ k ≤ 2 ^ k := by
      have := Nat.mul_le_mul_right (2 ^ k) hb
      simpa using this
    rw [Nat.pow_succ]
    omega

theorem hammingWeight_add_bit_pow {v b K : Nat} (hv : v < 2 ^ K) (hb : b ≤ 1) :
    hammingWeight (v + b * 2 ^ K) = hammingWeight v + b := by
  induction K generalizing v with
  | zero =>
    have hv0 : v = 0 := by simp at hv; omega
    subst hv0
    by_cases hb0 : b = 0
    · subst hb0; simp [hammingWeight]
    · have hb1 : b = 1 := by omega
      subst hb1
      have h0 : hammingWeight 0 = 0 := by unfold hammingWeight; simp
      have h1 : hammingWeight 1 = 1 := by
        unfold hammingWeight; simp; unfold hammingWeight; simp
      simp [h0, h1]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at hv ⊢
    by_cases hv0 : v = 0
    · subst hv0
      by_cases hb0 : b = 0
      · subst hb0; simp [hammingWeight]
      · have hb1 : b = 1 := by omega
        subst hb1
        have hpos : 2 * 2 ^ k ≠ 0 := by
          have := nat_pow_pos (a := 2) (by omega) k; omega
        have hunf : hammingWeight (0 + 1 * (2 * 2 ^ k)) =
            (2 * 2 ^ k) % 2 + hammingWeight ((2 * 2 ^ k) / 2) := by
          conv => lhs; unfold hammingWeight
          simp [hpos]
        rw [hunf]
        have hmod : (2 * 2 ^ k) % 2 = 0 := Nat.mul_mod_right 2 (2 ^ k)
        have hdiv : (2 * 2 ^ k) / 2 = 0 + 1 * 2 ^ k := by
          rw [Nat.mul_div_right _ (by omega)]; simp
        rw [hmod, hdiv, Nat.zero_add, ih (nat_pow_pos (by omega) k)]
    · have hunf1 : hammingWeight (v + b * (2 * 2 ^ k)) =
          (v + b * (2 * 2 ^ k)) % 2 + hammingWeight ((v + b * (2 * 2 ^ k)) / 2) := by
        conv => lhs; unfold hammingWeight
        simp [hv0]
      have hunf2 : hammingWeight v = v % 2 + hammingWeight (v / 2) := by
        conv => lhs; unfold hammingWeight
        simp [hv0]
      have hmul2 : b * (2 * 2 ^ k) = (b * 2 ^ k) * 2 := by ac_rfl
      rw [hunf1, hunf2, hmul2, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by omega)]
      have hv2 : v / 2 < 2 ^ k := by omega
      rw [ih hv2]
      omega

theorem weightLow_eq_hammingWeight (es : List Nat) (K : Nat) :
    weightLow es K = hammingWeight (bitVal es K) := by
  induction K with
  | zero => simp [weightLow, bitVal, hammingWeight]
  | succ k ih =>
    simp only [weightLow, bitVal]
    have hb : bitOut es k ≤ 1 := by simp only [bitOut]; omega
    rw [hammingWeight_add_bit_pow (bitVal_lt_two_pow es k) hb, ih]

theorem bit_extract_bitVal (es : List Nat) (K j : Nat) (hj : j < K) :
    (bitVal es K / 2 ^ j) % 2 = bitOut es j := by
  induction K with
  | zero => omega
  | succ k ih =>
    simp only [bitVal]
    have hv : bitVal es k < 2 ^ k := bitVal_lt_two_pow es k
    have hb : bitOut es k ≤ 1 := by simp only [bitOut]; omega
    by_cases hjk : j = k
    · subst hjk
      rw [Nat.add_mul_div_right _ _ (nat_pow_pos (by omega) j),
          Nat.div_eq_of_lt hv, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    · have hlt : j < k := by omega
      have hsplit : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
        have hkEq : k = j + (k - j) := by omega
        conv => lhs; rw [hkEq]
        exact Nat.pow_add 2 j (k - j)
      have h2even : 2 ^ (k - j) = 2 * 2 ^ (k - j - 1) := by
        have : k - j = (k - j - 1) + 1 := by omega
        conv => lhs; rw [this]
        rw [Nat.pow_succ, Nat.mul_comm]
      have hmul : bitOut es k * 2 ^ k = (bitOut es k * 2 ^ (k - j)) * 2 ^ j := by
        rw [hsplit]; ac_rfl
      rw [hmul, Nat.add_mul_div_right _ _ (nat_pow_pos (by omega) j)]
      have h2mul : bitOut es k * 2 ^ (k - j) = (bitOut es k * 2 ^ (k - j - 1)) * 2 := by
        rw [h2even]; ac_rfl
      rw [h2mul, Nat.add_mul_mod_self_right]
      exact ih hlt

theorem mem_le_powSum {es : List Nat} {e : Nat} (he : e ∈ es) : 2 ^ e ≤ powSum es := by
  induction es with
  | nil => cases he
  | cons hd tl ih =>
    simp only [powSum]
    cases he with
    | head => exact Nat.le_add_right _ _
    | tail _ hmem => exact Nat.le_trans (ih hmem) (Nat.le_add_left _ _)

/-- Exact binary carry conservation: for every list `es` of power-of-2 exponents and any
    `K > powSum es`, `es.length = hammingWeight (powSum es) + carrySum es K` and every bit
    `j < K` of `powSum es` equals `bitOut es j`. -/
theorem exact_binary_carry_conservation (es : List Nat) (K : Nat) (hK : powSum es < K) :
    es.length = hammingWeight (powSum es) + carrySum es K ∧
    (∀ j < K, (powSum es / 2 ^ j) % 2 = bitOut es j) := by
  have hall : ∀ e ∈ es, e < K := fun e he => by
    have h1 : e < 2 ^ e := nat_lt_two_pow e
    have h2 : 2 ^ e ≤ powSum es := mem_le_powSum he
    omega
  have hsum := sumLow_eq_powSum hall
  have hcnt := countLow_eq_length hall
  have hval := sumLow_eq_bitVal_add_carry es K
  have hcons := countLow_eq_conservation es K
  have hKlt : powSum es < 2 ^ K := Nat.lt_trans hK (nat_lt_two_pow K)
  have hc0 : carryIn es K = 0 := by
    by_cases h : carryIn es K = 0
    · exact h
    · have hc1 : 1 ≤ carryIn es K := Nat.pos_of_ne_zero h
      have hge : 2 ^ K ≤ carryIn es K * 2 ^ K := Nat.le_mul_of_pos_left _ hc1
      have hle : carryIn es K * 2 ^ K ≤ powSum es := by
        rw [← hsum, hval]; exact Nat.le_add_left _ _
      exact False.elim (Nat.not_le_of_gt hKlt (Nat.le_trans hge hle))
  have hbv : bitVal es K = powSum es := by
    rw [hc0, Nat.zero_mul, Nat.add_zero] at hval
    rw [← hval, hsum]
  have hwt : weightLow es K = hammingWeight (powSum es) := by
    rw [weightLow_eq_hammingWeight, hbv]
  refine ⟨by omega, ?_⟩
  intro j hj
  rw [← hbv]
  exact bit_extract_bitVal es K j hj

/-- Predicate asserting a list of exponents is nondecreasing with adjacent gaps at most `G`. -/
def HasBoundedGaps (G : Nat) : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≤ b ∧ b - a ≤ G ∧ HasBoundedGaps G (b :: rest)

theorem exists_mem_in_gap {G a E : Nat} (e0 : Nat) (tl : List Nat)
    (hgaps : HasBoundedGaps G (e0 :: tl))
    (hstart : e0 ≤ a) (hE : E ∈ e0 :: tl) (haE : a + G < E) :
    ∃ e ∈ e0 :: tl, a ≤ e ∧ e ≤ a + G := by
  induction tl generalizing e0 with
  | nil =>
    cases hE with
    | head => omega
    | tail _ h => cases h
  | cons b rest ih =>
    obtain ⟨hle, hgap, hgrest⟩ := hgaps
    by_cases hba : b ≤ a
    · have hEb : E ∈ b :: rest := by
        cases hE with
        | head => omega
        | tail _ hmem => exact hmem
      obtain ⟨e, hemem, hae, heG⟩ := ih b hgrest hba hEb
      exact ⟨e, List.mem_cons_of_mem e0 hemem, hae, heG⟩
    · exact ⟨b, List.mem_cons_of_mem e0 (List.mem_cons_self ..), by omega, by omega⟩

theorem powSum_filter_mod (es : List Nat) (B : Nat) :
    powSum es % 2 ^ B = powSum (es.filter (fun e => decide (e < B))) % 2 ^ B := by
  induction es with
  | nil => rfl
  | cons hd tl ih =>
    simp only [powSum, List.filter]
    by_cases hlt : hd < B
    · simp only [hlt, decide_true, powSum]
      rw [Nat.add_mod, ih, ← Nat.add_mod]
    · simp only [hlt, decide_false]
      have hdvd : 2 ^ hd = 2 ^ B * 2 ^ (hd - B) := by
        have hhd : hd = B + (hd - B) := by omega
        conv => lhs; rw [hhd]
        exact Nat.pow_add 2 B (hd - B)
      rw [hdvd, Nat.mul_add_mod, ih]

theorem nat_mod_mul_two (P M : Nat) (hM : 0 < M) :
    P % (M * 2) = P % M + M * ((P / M) % 2) := by
  have h1 : M * (P / M) + P % M = P := Nat.div_add_mod P M
  have h2 : 2 * ((P / M) / 2) + (P / M) % 2 = P / M := Nat.div_add_mod (P / M) 2
  have hsplit : P = (M * 2) * ((P / M) / 2) + (P % M + M * ((P / M) % 2)) := by
    calc
      P = M * (P / M) + P % M := h1.symm
      _ = M * (2 * ((P / M) / 2) + (P / M) % 2) + P % M := by
        conv => lhs; arg 1; arg 2; rw [← h2]
      _ = (M * 2) * ((P / M) / 2) + (P % M + M * ((P / M) % 2)) := by
        rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  have hlt : P % M + M * ((P / M) % 2) < M * 2 := by
    have hr1 : P % M < M := Nat.mod_lt P hM
    have hr2 : (P / M) % 2 ≤ 1 := by omega
    have hm : M * ((P / M) % 2) ≤ M := by
      have := Nat.mul_le_mul_left M hr2; simpa using this
    omega
  conv => lhs; rw [hsplit]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem mod_lt_of_zero_bits {P a Z : Nat}
    (hzero : ∀ j, a ≤ j → j < a + Z → (P / 2 ^ j) % 2 = 0) :
    P % 2 ^ (a + Z) < 2 ^ a := by
  induction Z with
  | zero =>
    simp only [Nat.add_zero]
    exact Nat.mod_lt P (nat_pow_pos (by omega) a)
  | succ z ih =>
    have hrec := ih (fun j h1 h2 => hzero j h1 (by omega))
    have hbit : (P / 2 ^ (a + z)) % 2 = 0 := hzero (a + z) (by omega) (by omega)
    have hpow : 2 ^ (a + (z + 1)) = 2 ^ (a + z) * 2 := by
      have : a + (z + 1) = (a + z) + 1 := by omega
      rw [this, Nat.pow_succ]
    have hdecomp := nat_mod_mul_two P (2 ^ (a + z)) (nat_pow_pos (by omega) (a + z))
    rw [hpow, hdecomp, hbit, Nat.mul_zero, Nat.add_zero]
    exact hrec

theorem div_mod_two_of_mod_two_pow {A B j : Nat} (hj : j < B) :
    ((A % 2 ^ B) / 2 ^ j) % 2 = (A / 2 ^ j) % 2 := by
  have hsplit : 2 ^ B = 2 ^ j * 2 ^ (B - j) := by
    have hB : B = j + (B - j) := by omega
    conv => lhs; rw [hB]
    exact Nat.pow_add 2 j (B - j)
  have h2even : 2 ^ (B - j) = 2 * 2 ^ (B - j - 1) := by
    have : B - j = (B - j - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hdiv : A = 2 ^ B * (A / 2 ^ B) + A % 2 ^ B := (Nat.div_add_mod A (2 ^ B)).symm
  conv => rhs; rw [hdiv]
  have hmul : 2 ^ B * (A / 2 ^ B) = (2 ^ (B - j) * (A / 2 ^ B)) * 2 ^ j := by
    rw [hsplit]; ac_rfl
  rw [hmul, Nat.add_comm, Nat.add_mul_div_right _ _ (nat_pow_pos (by omega) j)]
  have h2mul : 2 ^ (B - j) * (A / 2 ^ B) = (2 ^ (B - j - 1) * (A / 2 ^ B)) * 2 := by
    rw [h2even]; ac_rfl
  rw [h2mul, Nat.add_mul_mod_self_right]

theorem hammingWeight_pos_of_pos {n : Nat} (hn : 0 < n) : 1 ≤ hammingWeight n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    have hne : m ≠ 0 := by omega
    have hunf : hammingWeight m = m % 2 + hammingWeight (m / 2) := by
      conv => lhs; unfold hammingWeight
      simp [hne]
    rw [hunf]
    by_cases hodd : m % 2 = 1
    · omega
    · have hdiv : 0 < m / 2 := by omega
      have hlt : m / 2 < m := by omega
      have := ih (m / 2) hlt hdiv
      omega

theorem countAt_pos_of_mem {es : List Nat} {e : Nat} (he : e ∈ es) : 1 ≤ countAt es e := by
  induction es with
  | nil => cases he
  | cons hd tl ih =>
    rw [countAt_cons]
    cases he with
    | head => simp
    | tail _ hmem => have := ih hmem; omega

theorem carrySum_ge_range (es : List Nat) (lo hi K : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ K)
    (h1 : ∀ j, lo ≤ j → j < hi → 1 ≤ carryOut es j) :
    hi - lo ≤ carrySum es K := by
  induction K with
  | zero => omega
  | succ k ih =>
    simp only [carrySum]
    by_cases hhi_le : hi ≤ k
    · have := ih hhi_le; omega
    · have hEq : hi = k + 1 := by omega
      subst hEq
      by_cases hlo_le : lo ≤ k
      · have hprev := carrySum_ge_range es lo k k hlo_le (Nat.le_refl k)
          (fun j hj1 hj2 => h1 j hj1 (by omega))
        have hlast := h1 k hlo_le (by omega)
        omega
      · omega

/-- Lemma (Exact binary carry-count zero-run bound):
    If `es` is a nonempty list of `N = es.length` exponents starting at `0`, ending at `E ∈ es`,
    with adjacent gaps at most `G`, and bits `[a, a + Z)` of `powSum es` are all `0` (`a + Z ≤ E`),
    then `Z ≤ G + es.length - 1`. -/
theorem binary_carry_zero_run_bound {G a Z E : Nat} {es : List Nat}
    (hne : 1 ≤ es.length)
    (hgaps : HasBoundedGaps G es)
    (hhead : ∀ e0 tl, es = e0 :: tl → e0 = 0)
    (hE : E ∈ es) (haZE : a + Z ≤ E)
    (hzero : ∀ j, a ≤ j → j < a + Z → (powSum es / 2 ^ j) % 2 = 0) :
    Z ≤ G + es.length - 1 := by
  by_cases hZG : Z ≤ G
  · omega
  · cases es with
    | nil => simp at hne
    | cons e0 tl =>
      have he0 : e0 = 0 := hhead e0 tl rfl
      have hstart : e0 ≤ a := by omega
      have haGE : a + G < E := by omega
      obtain ⟨r0, hr0_mem, har0, hr0G⟩ :=
        exists_mem_in_gap e0 tl hgaps hstart hE haGE
      let B := a + Z
      let esA := (e0 :: tl).filter (fun e => decide (e < B))
      have hlenA : esA.length ≤ (e0 :: tl).length := List.length_filter_le _ _
      have hr0_ltB : r0 < B := by simp only [B]; omega
      have hr0_inA : r0 ∈ esA := List.mem_filter.mpr ⟨hr0_mem, decide_eq_true hr0_ltB⟩
      have hmod_eq : powSum (e0 :: tl) % 2 ^ B = powSum esA % 2 ^ B :=
        powSum_filter_mod (e0 :: tl) B
      have hmod_lt : powSum (e0 :: tl) % 2 ^ B < 2 ^ a := mod_lt_of_zero_bits hzero
      have hAge : 2 ^ a ≤ powSum esA := by
        have h1 : 2 ^ a ≤ 2 ^ r0 := Nat.pow_le_pow_right (by omega) har0
        have h2 : 2 ^ r0 ≤ powSum esA := mem_le_powSum hr0_inA
        exact Nat.le_trans h1 h2
      have hApos : 0 < powSum esA := by
        have := nat_pow_pos (a := 2) (by omega) a; omega
      have hwtA : 1 ≤ hammingWeight (powSum esA) := hammingWeight_pos_of_pos hApos
      let K := powSum esA + B + 1
      have hK : powSum esA < K := by simp only [K]; omega
      obtain ⟨hcons, hbits⟩ := exact_binary_carry_conservation esA K hK
      have hbitA0 : ∀ j, r0 ≤ j → j < B → bitOut esA j = 0 := by
        intro j hj1 hj2
        have h1 : bitOut esA j = (powSum esA / 2 ^ j) % 2 := (hbits j (by simp only [K]; omega)).symm
        rw [h1, ← div_mod_two_of_mod_two_pow hj2, ← hmod_eq, div_mod_two_of_mod_two_pow hj2]
        exact hzero j (by omega) hj2
      have hcarry_ge : ∀ t, r0 + t < B → 1 ≤ carryOut esA (r0 + t) := by
        intro t
        induction t with
        | zero =>
          intro hlt
          simp only [Nat.add_zero]
          have hc := countAt_pos_of_mem hr0_inA
          have hb := hbitA0 r0 (Nat.le_refl r0) (by omega)
          simp only [carryOut, bitOut] at hb ⊢
          omega
        | succ m ih =>
          intro hlt
          have hprev : 1 ≤ carryOut esA (r0 + m) := ih (by omega)
          have hb := hbitA0 (r0 + (m + 1)) (by omega) hlt
          have hcin : carryIn esA (r0 + (m + 1)) = carryOut esA (r0 + m) := rfl
          simp only [carryOut, bitOut] at hb ⊢
          rw [hcin] at hb ⊢
          omega
      have hcarry_all : ∀ j, r0 ≤ j → j < B → 1 ≤ carryOut esA j := by
        intro j hj1 hj2
        have h := hcarry_ge (j - r0) (by omega)
        have heq : r0 + (j - r0) = j := by omega
        rw [heq] at h
        exact h
      have hcsum : B - r0 ≤ carrySum esA K :=
        carrySum_ge_range esA r0 B K (by omega) (by simp only [K]; omega) hcarry_all
      simp only [B] at hcsum
      omega

/-- Flagship Theorem 3: Odd-Integer Cyclic-Minimum and Exact Binary Carry-Count Laws. -/
theorem odd_cyclic_min_and_binary_carry_conservation :
    (∀ k P : Nat, 2 ≤ k → P % 2 = 1 → 1 ≤ P → P ≤ 2 ^ k - 3 →
        (cyclicMin k P = P ∨ 2 ^ k < P * cyclicMin k P) ∧
        min P (2 ^ k / P + 1) ≤ cyclicMin k P) ∧
    (∀ es : List Nat, ∀ K : Nat, powSum es < K →
        es.length = hammingWeight (powSum es) + carrySum es K ∧
        (∀ j < K, (powSum es / 2 ^ j) % 2 = bitOut es j)) ∧
    (∀ G a Z E : Nat, ∀ es : List Nat,
        1 ≤ es.length → HasBoundedGaps G es →
        (∀ e0 tl, es = e0 :: tl → e0 = 0) →
        E ∈ es → a + Z ≤ E →
        (∀ j, a ≤ j → j < a + Z → (powSum es / 2 ^ j) % 2 = 0) →
        Z ≤ G + es.length - 1) ∧
    (2 ^ 53 - 1 = 9007199254740991) := by
  refine ⟨@odd_cyclic_min_law, exact_binary_carry_conservation,
    @binary_carry_zero_run_bound, by decide⟩

-- ============================================================================
-- Section 4: Exact Wrap-Count Identity & Reduction to Wrap-Free Runs (Part 4)
-- ============================================================================

/-- Rotated geometric-progression term `y_r(s) = rot_k(s, (1 + 2^(u mod k))^r)`. -/
def yRot (k u s r : Nat) : Nat :=
  rot k s ((1 + 2 ^ (u % k)) ^ r)

/-- Total rotated weight `V_s = ∑_{r=0}^{N-1} y_r(s)`. -/
def Vsum (k u s : Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => Vsum k u s N + yRot k u s N

/-- Wrap indicator `w_r = 1[y_r(s_1) + y_r(s*) ≥ 2^k - 1]` with `s_1 = (s* + u) mod k`. -/
def wrapBit (k u sStar r : Nat) : Nat :=
  if yRot k u ((sStar + u) % k) r + yRot k u sStar r ≥ 2 ^ k - 1 then 1 else 0

/-- Total wrap count `W = ∑_{r=0}^{m-1} w_r`. -/
def wrapCount (k u sStar : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => wrapCount k u sStar m + wrapBit k u sStar m

theorem yRot_le_Vsum (k u s N r : Nat) (hr : r < N) : yRot k u s r ≤ Vsum k u s N := by
  induction N with
  | zero => omega
  | succ m ih =>
    simp only [Vsum]
    by_cases hrm : r = m
    · subst hrm; omega
    · have := ih (by omega); omega

theorem yRot_bounds_of_Vsum {k u sStar N : Nat} (hk : 2 ≤ k)
    (hV : Vsum k u sStar N ≤ 2 ^ k - 2) :
    ∀ r < N, ∀ s, 1 ≤ yRot k u s r ∧ yRot k u s r ≤ 2 ^ k - 2 := by
  have hk1 : 1 ≤ k := by omega
  have h2k := two_pow_ge_four hk
  intro r hr s
  have hle : yRot k u sStar r ≤ 2 ^ k - 2 := Nat.le_trans (yRot_le_Vsum k u sStar N r hr) hV
  have hne_mod : ((1 + 2 ^ (u % k)) ^ r) % (2 ^ k - 1) ≠ 0 := by
    intro h0
    have hrot_n : yRot k u sStar r = 2 ^ k - 1 := by
      simp only [yRot, rot, red]
      have hm0 : (2 ^ (k - sStar % k) * (1 + 2 ^ (u % k)) ^ r) % (2 ^ k - 1) = 0 :=
        (two_pow_mul_mod_zero_iff k _ _ hk1).mpr h0
      simp [hm0]
    omega
  have hrot_ne : (2 ^ (k - s % k) * (1 + 2 ^ (u % k)) ^ r) % (2 ^ k - 1) ≠ 0 := by
    intro h0
    exact hne_mod ((two_pow_mul_mod_zero_iff k _ _ hk1).mp h0)
  have hb : 1 ≤ yRot k u s r ∧ yRot k u s r ≤ 2 ^ k - 1 :=
    red_bounds (k := k) (x := 2 ^ (k - s % k) * (1 + 2 ^ (u % k)) ^ r) hk1
  have hlt_n : yRot k u s r < 2 ^ k - 1 := by
    simp only [yRot, rot, red, hrot_ne, ↓reduceIte]
    exact Nat.mod_lt _ (two_pow_sub_one_pos hk1)
  exact ⟨hb.1, by omega⟩

theorem yRot_shift_congr (k u sStar r : Nat) (hk : 1 ≤ k) :
    (2 ^ (u % k) * yRot k u ((sStar + u) % k) r) % (2 ^ k - 1) =
      yRot k u sStar r % (2 ^ k - 1) := by
  let s1 := (sStar + u) % k
  let xr := (1 + 2 ^ (u % k)) ^ r
  have h1 : (2 ^ (u % k) * yRot k u s1 r) % (2 ^ k - 1) =
      (2 ^ (u % k) * (2 ^ (k - s1 % k) * xr)) % (2 ^ k - 1) := by
    rw [Nat.mul_mod, yRot, rot, red_mod, ← Nat.mul_mod]
  rw [h1, ← Nat.mul_assoc, ← Nat.pow_add]
  have hs1mod : s1 % k = s1 := Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  have hmod_exp : (u % k + (k - s1 % k)) % k = (k - sStar % k) % k := by
    rw [hs1mod]
    have hu : u % k < k := Nat.mod_lt u (by omega)
    have hs : sStar % k < k := Nat.mod_lt sStar (by omega)
    have hs1 : s1 = (sStar % k + u % k) % k := by
      simp only [s1]; rw [Nat.add_mod]
    by_cases hsum : sStar % k + u % k < k
    · have hs1eq : s1 = sStar % k + u % k := by rw [hs1, Nat.mod_eq_of_lt hsum]
      have heq : u % k + (k - s1) = k - sStar % k := by omega
      rw [heq]
    · have hs1eq : s1 = sStar % k + u % k - k := by
        rw [hs1]
        have hlt2 : sStar % k + u % k - k < k := by omega
        have hsplit : sStar % k + u % k = k + (sStar % k + u % k - k) := by omega
        conv => lhs; rw [hsplit]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
      have heq : u % k + (k - s1) = k + (k - sStar % k) := by omega
      rw [heq, Nat.add_mod_left]
  rw [two_pow_mod_shift_eq k _ _ xr hk hmod_exp]
  simp only [yRot, rot, red_mod, xr]

theorem yRot_red_shift_eq {k u sStar N r : Nat} (hk : 2 ≤ k)
    (hV : Vsum k u sStar N ≤ 2 ^ k - 2) (hr : r < N) :
    red k (2 ^ (u % k) * yRot k u ((sStar + u) % k) r) = yRot k u sStar r := by
  have hk1 : 1 ≤ k := by omega
  have hb := yRot_bounds_of_Vsum hk hV r hr sStar
  have hcongr := yRot_shift_congr k u sStar r hk1
  have hlt : yRot k u sStar r < 2 ^ k - 1 := by omega
  rw [Nat.mod_eq_of_lt hlt] at hcongr
  simp only [red, hcongr]
  have hne : yRot k u sStar r ≠ 0 := by omega
  simp [hne]

theorem yRot_step_identity {k u sStar N r : Nat} (hk : 2 ≤ k)
    (hV : Vsum k u sStar N ≤ 2 ^ k - 2) (hr : r + 1 < N) :
    yRot k u ((sStar + u) % k) (r + 1) + wrapBit k u sStar r * (2 ^ k - 1) =
      yRot k u ((sStar + u) % k) r + yRot k u sStar r := by
  have hk1 : 1 ≤ k := by omega
  let s1 := (sStar + u) % k
  have hb_r1 := yRot_bounds_of_Vsum hk hV r (by omega) s1
  have hb_rs := yRot_bounds_of_Vsum hk hV r (by omega) sStar
  have hb_next := yRot_bounds_of_Vsum hk hV (r + 1) hr s1
  have hmod : yRot k u s1 (r + 1) % (2 ^ k - 1) =
      (yRot k u s1 r + yRot k u sStar r) % (2 ^ k - 1) := by
    have hL : yRot k u s1 (r + 1) % (2 ^ k - 1) =
        (2 ^ (k - s1 % k) * ((1 + 2 ^ (u % k)) ^ r * (1 + 2 ^ (u % k)))) % (2 ^ k - 1) := by
      simp only [yRot, rot, red_mod, Nat.pow_succ]
    rw [hL]
    have hexp : 2 ^ (k - s1 % k) * ((1 + 2 ^ (u % k)) ^ r * (1 + 2 ^ (u % k))) =
        2 ^ (k - s1 % k) * (1 + 2 ^ (u % k)) ^ r +
        2 ^ (u % k) * (2 ^ (k - s1 % k) * (1 + 2 ^ (u % k)) ^ r) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
      have h1 : 2 ^ (k - s1 % k) * ((1 + 2 ^ (u % k)) ^ r * 2 ^ (u % k)) =
          2 ^ (u % k) * (2 ^ (k - s1 % k) * (1 + 2 ^ (u % k)) ^ r) := by ac_rfl
      rw [h1]
    rw [hexp, Nat.add_mod]
    have hp1 : (2 ^ (k - s1 % k) * (1 + 2 ^ (u % k)) ^ r) % (2 ^ k - 1) =
        yRot k u s1 r % (2 ^ k - 1) := by
      simp only [yRot, rot, red_mod]
    have hp2 : (2 ^ (u % k) * (2 ^ (k - s1 % k) * (1 + 2 ^ (u % k)) ^ r)) % (2 ^ k - 1) =
        yRot k u sStar r % (2 ^ k - 1) := by
      rw [Nat.mul_mod, hp1, ← Nat.mul_mod]
      exact yRot_shift_congr k u sStar r hk1
    rw [hp1, hp2, ← Nat.add_mod]
  have hLlt : yRot k u s1 (r + 1) < 2 ^ k - 1 := by omega
  rw [Nat.mod_eq_of_lt hLlt] at hmod
  simp only [wrapBit]
  by_cases hwrap : yRot k u s1 r + yRot k u sStar r ≥ 2 ^ k - 1
  · simp only [s1] at hwrap hmod hb_r1 ⊢
    simp only [hwrap, ↓reduceIte, Nat.one_mul]
    have hsub_lt : yRot k u ((sStar + u) % k) r + yRot k u sStar r - (2 ^ k - 1) < 2 ^ k - 1 := by
      omega
    have hmod_sub : (yRot k u ((sStar + u) % k) r + yRot k u sStar r) % (2 ^ k - 1) =
        yRot k u ((sStar + u) % k) r + yRot k u sStar r - (2 ^ k - 1) := by
      have h1 : yRot k u ((sStar + u) % k) r + yRot k u sStar r =
          (2 ^ k - 1) + (yRot k u ((sStar + u) % k) r + yRot k u sStar r - (2 ^ k - 1)) := by
        omega
      conv => lhs; rw [h1]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub_lt]
    rw [hmod, hmod_sub]
    omega
  · simp only [s1] at hwrap hmod hb_r1 ⊢
    simp only [hwrap, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
    have hlt : yRot k u ((sStar + u) % k) r + yRot k u sStar r < 2 ^ k - 1 := by omega
    rw [hmod, Nat.mod_eq_of_lt hlt]

/-- Telescoping wrap-count identity in `Nat`:
    `V_{s*} + y_0(s_1) = W * n + y_{N-1}(s*) + y_{N-1}(s_1)`. -/
theorem wrap_count_telescope_nat {k u sStar N : Nat} (hk : 2 ≤ k) (hN : 1 ≤ N)
    (hV : Vsum k u sStar N ≤ 2 ^ k - 2) :
    Vsum k u sStar N + yRot k u ((sStar + u) % k) 0 =
      wrapCount k u sStar (N - 1) * (2 ^ k - 1) +
        yRot k u sStar (N - 1) + yRot k u ((sStar + u) % k) (N - 1) := by
  have hprefix : ∀ m, m < N →
      Vsum k u sStar (m + 1) + yRot k u ((sStar + u) % k) 0 =
        wrapCount k u sStar m * (2 ^ k - 1) +
          yRot k u sStar m + yRot k u ((sStar + u) % k) m := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [Vsum, wrapCount]
    | succ r ih =>
      intro hlt
      have hprev := ih (by omega)
      have hstep := yRot_step_identity hk hV hlt
      simp only [Vsum, wrapCount, Nat.add_mul] at hprev ⊢
      omega
  have h := hprefix (N - 1) (by omega)
  have hEq : N - 1 + 1 = N := by omega
  rw [hEq] at h
  exact h

/-- Telescoping wrap-count identity verbatim in `Int`:
    `V_{s*} = W * n + y_{N-1}(s*) + y_{N-1}(s_1) - y_0(s_1)`. -/
theorem wrap_count_telescope_int {k u sStar N : Nat} (hk : 2 ≤ k) (hN : 1 ≤ N)
    (hV : Vsum k u sStar N ≤ 2 ^ k - 2) :
    (Vsum k u sStar N : Int) =
      (wrapCount k u sStar (N - 1) : Int) * ((2 ^ k - 1 : Nat) : Int) +
        (yRot k u sStar (N - 1) : Int) +
        (yRot k u ((sStar + u) % k) (N - 1) : Int) -
        (yRot k u ((sStar + u) % k) 0 : Int) := by
  have hnat := wrap_count_telescope_nat hk hN hV
  omega

/-- Exact bound `V_{s*} ≤ n - 1 → W ≤ 1`. -/
theorem wrap_count_le_one {k u sStar N : Nat} (hk : 2 ≤ k) (hN : 1 ≤ N)
    (hV : Vsum k u sStar N ≤ 2 ^ k - 2) :
    wrapCount k u sStar (N - 1) ≤ 1 := by
  have htele := wrap_count_telescope_nat hk hN hV
  have h2k := two_pow_ge_four hk
  have hb_last_s := yRot_bounds_of_Vsum hk hV (N - 1) (by omega) sStar
  have hb_last_1 := yRot_bounds_of_Vsum hk hV (N - 1) (by omega) ((sStar + u) % k)
  have hb_zero_1 := yRot_bounds_of_Vsum hk hV 0 (by omega) ((sStar + u) % k)
  by_cases hW : wrapCount k u sStar (N - 1) ≤ 1
  · exact hW
  · have hge2 : 2 ≤ wrapCount k u sStar (N - 1) := by omega
    have hm : 2 * (2 ^ k - 1) ≤ wrapCount k u sStar (N - 1) * (2 ^ k - 1) :=
      Nat.mul_le_mul_right _ hge2
    omega

theorem wrapBit_zero_of_wrapCount_zero {k u sStar m r : Nat}
    (hW : wrapCount k u sStar m = 0) (hr : r < m) :
    wrapBit k u sStar r = 0 := by
  induction m with
  | zero => omega
  | succ t ih =>
    simp only [wrapCount] at hW
    by_cases hrt : r = t
    · subst hrt; omega
    · exact ih (by omega) (by omega)

theorem exists_unique_wrap_of_wrapCount_one {k u sStar m : Nat}
    (hW : wrapCount k u sStar m = 1) :
    ∃ rw < m, ∀ r < m, r ≠ rw → wrapBit k u sStar r = 0 := by
  induction m with
  | zero => simp [wrapCount] at hW
  | succ t ih =>
    simp only [wrapCount] at hW
    have hb : wrapBit k u sStar t ≤ 1 := by simp only [wrapBit]; split <;> omega
    by_cases hbt : wrapBit k u sStar t = 1
    · have hprev0 : wrapCount k u sStar t = 0 := by omega
      refine ⟨t, by omega, ?_⟩
      intro r hr hne
      exact wrapBit_zero_of_wrapCount_zero hprev0 (by omega)
    · have hbt0 : wrapBit k u sStar t = 0 := by omega
      have hprev1 : wrapCount k u sStar t = 1 := by omega
      obtain ⟨rw, hrw, hall⟩ := ih hprev1
      refine ⟨rw, by omega, ?_⟩
      intro r hr hne
      by_cases hrt : r = t
      · subst hrt; exact hbt0
      · exact hall r (by omega) hne

/-- Existence of a contiguous wrap-free run of length `M ≥ ⌈N / 2⌉` (i.e. `2 * M ≥ N` and
    `M ≥ (N + 1) / 2`) whenever `V_{s*} ≤ n - 1`. -/
theorem exists_wrap_free_run {k u sStar N : Nat} (hk : 2 ≤ k) (hN : 1 ≤ N)
    (hV : Vsum k u sStar N ≤ 2 ^ k - 2) :
    let s1 := (sStar + u) % k
    ∃ r0 M : Nat,
      r0 + M ≤ N ∧ 2 * M ≥ N ∧ M ≥ (N + 1) / 2 ∧
      (∀ j, j + 1 < M →
        yRot k u s1 (r0 + j + 1) =
          yRot k u s1 (r0 + j) + red k (2 ^ (u % k) * yRot k u s1 (r0 + j)) ∧
        yRot k u s1 (r0 + j + 1) < 2 ^ k - 1) := by
  intro s1
  have hWle := wrap_count_le_one hk hN hV
  have hstep_from_zero : ∀ r, r + 1 < N → wrapBit k u sStar r = 0 →
      yRot k u s1 (r + 1) = yRot k u s1 r + red k (2 ^ (u % k) * yRot k u s1 r) ∧
      yRot k u s1 (r + 1) < 2 ^ k - 1 := by
    intro r hr hw0
    have hid := yRot_step_identity hk hV hr
    rw [hw0, Nat.zero_mul, Nat.add_zero] at hid
    have hred := yRot_red_shift_eq (r := r) hk hV (by omega)
    have hbn := yRot_bounds_of_Vsum hk hV (r + 1) hr s1
    exact ⟨by rw [hred]; exact hid, by omega⟩
  by_cases hW0 : wrapCount k u sStar (N - 1) = 0
  · refine ⟨0, N, by omega, by omega, by omega, ?_⟩
    intro j hj
    have hw0 := wrapBit_zero_of_wrapCount_zero hW0 (r := j) (by omega)
    simpa [Nat.zero_add] using hstep_from_zero j hj hw0
  · have hW1 : wrapCount k u sStar (N - 1) = 1 := by omega
    obtain ⟨rw, hrw, hall⟩ := exists_unique_wrap_of_wrapCount_one hW1
    by_cases hleft : rw + 1 ≥ N - 1 - rw
    · refine ⟨0, rw + 1, by omega, by omega, by omega, ?_⟩
      intro j hj
      have hw0 := hall j (by omega) (by omega)
      simpa [Nat.zero_add] using hstep_from_zero j (by omega) hw0
    · refine ⟨rw + 1, N - 1 - rw, by omega, by omega, by omega, ?_⟩
      intro j hj
      have hw0 := hall (rw + 1 + j) (by omega) (by omega)
      exact hstep_from_zero (rw + 1 + j) (by omega) hw0

/-- Flagship Theorem 4: Exact Wrap-Count Identity and Reduction to Wrap-Free Runs. -/
theorem wrap_count_identity_and_wrap_free_run_law :
    (∀ k u sStar N : Nat, 2 ≤ k → 1 ≤ N → Vsum k u sStar N ≤ 2 ^ k - 2 →
        (Vsum k u sStar N : Int) =
          (wrapCount k u sStar (N - 1) : Int) * ((2 ^ k - 1 : Nat) : Int) +
            (yRot k u sStar (N - 1) : Int) +
            (yRot k u ((sStar + u) % k) (N - 1) : Int) -
            (yRot k u ((sStar + u) % k) 0 : Int)) ∧
    (∀ k u sStar N : Nat, 2 ≤ k → 1 ≤ N → Vsum k u sStar N ≤ 2 ^ k - 2 →
        wrapCount k u sStar (N - 1) ≤ 1) ∧
    (∀ k u sStar N : Nat, 2 ≤ k → 1 ≤ N → Vsum k u sStar N ≤ 2 ^ k - 2 →
        let s1 := (sStar + u) % k
        ∃ r0 M : Nat,
          r0 + M ≤ N ∧ 2 * M ≥ N ∧ M ≥ (N + 1) / 2 ∧
          (∀ j, j + 1 < M →
            yRot k u s1 (r0 + j + 1) =
              yRot k u s1 (r0 + j) + red k (2 ^ (u % k) * yRot k u s1 (r0 + j)) ∧
            yRot k u s1 (r0 + j + 1) < 2 ^ k - 1)) :=
  ⟨@wrap_count_telescope_int, @wrap_count_le_one, @exists_wrap_free_run⟩

-- ============================================================================
-- Section 5: Elementary Totient Bound, Block-Sum Contradiction, & Chebyshev cosh (Part 5)
-- ============================================================================

/-- Count of `i < n` satisfying Boolean predicate `P`. -/
def countBool (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countBool P n + if P n then 1 else 0

/-- Euler's totient function `φ(d) = #{0 ≤ m < d : gcd(m, d) = 1}`. -/
def totient (d : Nat) : Nat :=
  countBool (fun m => Nat.gcd m d == 1) d

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem bezout_int (a b : Nat) : ∃ u v : Int, u * (a : Int) + v * (b : Int) = (Nat.gcd a b : Int) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha
      refine ⟨0, 1, ?_⟩
      simp
    · have hmod : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero ha)
      obtain ⟨u, v, huv⟩ := ih (b % a) hmod a
      refine ⟨v - u * ((b / a : Nat) : Int), u, ?_⟩
      have hg : Nat.gcd a b = Nat.gcd (b % a) a := Nat.gcd_rec a b
      have hdiv : ((b % a : Nat) : Int) = (b : Int) - ((b / a : Nat) : Int) * (a : Int) := by
        have hdm : a * (b / a) + b % a = b := Nat.div_add_mod b a
        have hdmZ : (a : Int) * ((b / a : Nat) : Int) + ((b % a : Nat) : Int) = (b : Int) := by
          omega
        have hcomm : ((b / a : Nat) : Int) * (a : Int) = (a : Int) * ((b / a : Nat) : Int) :=
          Int.mul_comm _ _
        omega
      rw [hg, ← huv, hdiv]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
      omega

theorem coprime_dvd_of_dvd_mul {a b c : Nat} (hg : Nat.gcd a b = 1) (hdvd : a ∣ b * c) :
    a ∣ c := by
  by_cases ha : a = 0
  · subst ha
    have hb : b = 1 := by simpa using hg
    subst hb
    simpa using hdvd
  · obtain ⟨k, hk⟩ := hdvd
    obtain ⟨u, v, huv⟩ := bezout_int a b
    rw [hg] at huv
    let qZ : Int := u * (c : Int) + v * (k : Int)
    have hmul : (a : Int) * qZ = (c : Int) := by
      have hkZ : (b : Int) * (c : Int) = (a : Int) * (k : Int) := by
        have : ((b * c : Nat) : Int) = ((a * k : Nat) : Int) := congrArg Int.ofNat hk
        simpa [Int.natCast_mul] using this
      calc
        (a : Int) * qZ = (a : Int) * (u * (c : Int)) + (a : Int) * (v * (k : Int)) := by
          simp only [qZ, Int.mul_add]
        _ = (u * (a : Int)) * (c : Int) + v * ((a : Int) * (k : Int)) := by ac_rfl
        _ = (u * (a : Int)) * (c : Int) + v * ((b : Int) * (c : Int)) := by rw [← hkZ]
        _ = (u * (a : Int) + v * (b : Int)) * (c : Int) := by
          rw [Int.add_mul]; ac_rfl
        _ = (1 : Int) * (c : Int) := by rw [huv]; rfl
        _ = (c : Int) := Int.one_mul _
    have ha_pos : (0 : Int) < (a : Int) := by omega
    have hq_nonneg : 0 ≤ qZ := by
      by_cases hq : 0 ≤ qZ
      · exact hq
      · have hneg : qZ ≤ -1 := by omega
        have h1 : (a : Int) * qZ ≤ (a : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
        omega
    refine ⟨qZ.toNat, ?_⟩
    have hto : ((qZ.toNat : Nat) : Int) = qZ := Int.toNat_of_nonneg hq_nonneg
    have hnat : ((a * qZ.toNat : Nat) : Int) = (c : Int) := by
      rw [Int.natCast_mul, hto, hmul]
    exact (Int.ofNat.inj hnat).symm

theorem gcd_mod_left_eq (m a : Nat) : Nat.gcd (m % a) a = Nat.gcd m a :=
  (Nat.gcd_rec a m).symm.trans (Nat.gcd_comm a m)

theorem gcd_mul_right_eq_one_iff {m a b : Nat} :
    Nat.gcd m (a * b) = 1 ↔ Nat.gcd m a = 1 ∧ Nat.gcd m b = 1 := by
  constructor
  · intro h1
    constructor
    · have hd1 : Nat.gcd m a ∣ m := Nat.gcd_dvd_left m a
      have hd2 : Nat.gcd m a ∣ a * b := Nat.dvd_trans (Nat.gcd_dvd_right m a) (Nat.dvd_mul_right a b)
      have hd : Nat.gcd m a ∣ Nat.gcd m (a * b) := Nat.dvd_gcd hd1 hd2
      rw [h1] at hd
      exact Nat.eq_one_of_dvd_one hd
    · have hd1 : Nat.gcd m b ∣ m := Nat.gcd_dvd_left m b
      have hd2 : Nat.gcd m b ∣ a * b := Nat.dvd_trans (Nat.gcd_dvd_right m b) (Nat.dvd_mul_left b a)
      have hd : Nat.gcd m b ∣ Nat.gcd m (a * b) := Nat.dvd_gcd hd1 hd2
      rw [h1] at hd
      exact Nat.eq_one_of_dvd_one hd
  · rintro ⟨ha, hb⟩
    let g := Nat.gcd m (a * b)
    have hgm : g ∣ m := Nat.gcd_dvd_left m (a * b)
    have hgab : g ∣ a * b := Nat.gcd_dvd_right m (a * b)
    have hga : Nat.gcd g a = 1 := by
      have hd1 : Nat.gcd g a ∣ m := Nat.dvd_trans (Nat.gcd_dvd_left g a) hgm
      have hd2 : Nat.gcd g a ∣ a := Nat.gcd_dvd_right g a
      have hd : Nat.gcd g a ∣ Nat.gcd m a := Nat.dvd_gcd hd1 hd2
      rw [ha] at hd
      exact Nat.eq_one_of_dvd_one hd
    have hgb : g ∣ b := coprime_dvd_of_dvd_mul hga hgab
    have hd : g ∣ Nat.gcd m b := Nat.dvd_gcd hgm hgb
    rw [hb] at hd
    exact Nat.eq_one_of_dvd_one hd

theorem gcd_pow_right_eq_one {m p : Nat} (e : Nat) (h : Nat.gcd m p = 1) :
    Nat.gcd m (p ^ e) = 1 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact gcd_mul_right_eq_one_iff.mpr ⟨ih, h⟩

theorem countBool_congr {P Q : Nat → Bool} {n : Nat} (h : ∀ i < n, P i = Q i) :
    countBool P n = countBool Q n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [countBool]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem countBool_erase_one (Q : Nat → Bool) (m k : Nat) (hk : k < m) (hQ : Q k = true) :
    countBool Q m = countBool (fun j => if j == k then false else Q j) m + 1 := by
  induction m with
  | zero => omega
  | succ t ih =>
    simp only [countBool]
    by_cases hkt : k = t
    · subst hkt
      have hcongr : countBool Q k = countBool (fun j => if j == k then false else Q j) k := by
        apply countBool_congr
        intro i hi
        have hne : (i == k) = false := beq_false_of_ne (by omega)
        simp [hne]
      simp [hcongr, hQ]
    · have hlt : k < t := by omega
      have hne : (t == k) = false := beq_false_of_ne (fun heq => hkt heq.symm)
      rw [ih hlt]
      simp [hne]
      omega

theorem countBool_le_of_inj (P Q : Nat → Bool) (g : Nat → Nat) (n m : Nat)
    (hbound : ∀ i < n, g i < m)
    (hinj : ∀ i < n, ∀ j < n, g i = g j → i = j)
    (hmap : ∀ i < n, P i = true → Q (g i) = true) :
    countBool P n ≤ countBool Q m := by
  induction n generalizing Q with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    simp only [countBool]
    by_cases hPt : P t = true
    · rw [hPt]
      simp only [↓reduceIte]
      have hQt : Q (g t) = true := hmap t (by omega) hPt
      have hlt : g t < m := hbound t (by omega)
      let Q' : Nat → Bool := fun j => if j == g t then false else Q j
      have herase := countBool_erase_one Q m (g t) hlt hQt
      have hrec : countBool P t ≤ countBool Q' m := by
        apply ih Q'
        · intro i hi; exact hbound i (by omega)
        · intro i hi j hj heq; exact hinj i (by omega) j (by omega) heq
        · intro i hi hPi
          have hne : g i ≠ g t := fun heq => by
            have := hinj i (by omega) t (by omega) heq; omega
          have hbeq : (g i == g t) = false := beq_false_of_ne hne
          simp only [Q', hbeq, Bool.false_eq_true, ↓reduceIte]
          exact hmap i (by omega) hPi
      have hQ'eq : countBool Q m = countBool Q' m + 1 := herase
      omega
    · have hPf : P t = false := Bool.eq_false_iff.mpr hPt
      rw [hPf]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih Q (fun i hi => hbound i (by omega))
        (fun i hi j hj heq => hinj i (by omega) j (by omega) heq)
        (fun i hi hPi => hmap i (by omega) hPi)

theorem countBool_affine_perm {a b r : Nat} (hb : 1 ≤ b) (hg : Nat.gcd a b = 1) :
    countBool (fun q => Nat.gcd (q * a + r) b == 1) b = totient b := by
  obtain ⟨u, v, huv⟩ := bezout_int a b
  rw [hg] at huv
  let invA : Nat := ((u % (b : Int) + (b : Int)) % (b : Int)).toNat
  have hinv_congr : (a * invA) % b = 1 % b := by
    have hbZ : (0 : Int) < (b : Int) := by omega
    have hnonneg : 0 ≤ (u % (b : Int) + (b : Int)) % (b : Int) :=
      Int.emod_nonneg _ (by omega)
    have hinvZ : (invA : Int) = (u % (b : Int) + (b : Int)) % (b : Int) :=
      Int.toNat_of_nonneg hnonneg
    have hmod1 : (invA : Int) % (b : Int) = u % (b : Int) := by
      rw [hinvZ, Int.emod_emod, Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod, Int.emod_emod]
    have hmulZ : ((a : Int) * (invA : Int)) % (b : Int) = (1 : Int) % (b : Int) := by
      rw [Int.mul_emod, hmod1, ← Int.mul_emod]
      have heq : (a : Int) * u = (1 : Int) + (-v) * (b : Int) := by
        have hc : (a : Int) * u = u * (a : Int) := Int.mul_comm _ _
        have hnv : (-v) * (b : Int) = -(v * (b : Int)) := Int.neg_mul v (b : Int)
        omega
      rw [heq, Int.add_emod, Int.mul_emod_left, Int.add_zero, Int.emod_emod]
    have hnat : (((a * invA) % b : Nat) : Int) = ((1 % b : Nat) : Int) := by
      simpa [Int.natCast_emod, Int.natCast_mul] using hmulZ
    exact Int.ofNat.inj hnat
  let g : Nat → Nat := fun q => (q * a + r) % b
  let h : Nat → Nat := fun s => ((s + (b - r % b)) * invA) % b
  have hgb : ∀ q < b, g q < b := fun q _ => Nat.mod_lt _ (by omega)
  have hhb : ∀ s < b, h s < b := fun s _ => Nat.mod_lt _ (by omega)
  have hhg : ∀ q < b, h (g q) = q := by
    intro q hq
    simp only [h, g]
    have hrlt : r % b < b := Nat.mod_lt r (by omega)
    have hsum_mod : ((q * a + r) % b + (b - r % b)) % b = (q * a) % b := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : q * a + r + (b - r % b) = q * a + (r / b + 1) * b := by
        have hdm : b * (r / b) + r % b = r := Nat.div_add_mod r b
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (r / b) b]
        omega
      rw [h1, Nat.add_mul_mod_self_right]
    rw [Nat.mul_mod, hsum_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod, hinv_congr,
        ← Nat.mul_mod, Nat.mul_one, Nat.mod_eq_of_lt hq]
  have hgh : ∀ s < b, g (h s) = s := by
    intro s hs
    simp only [g, h]
    have hrlt : r % b < b := Nat.mod_lt r (by omega)
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
    have hc : invA * a = a * invA := Nat.mul_comm _ _
    rw [hc, Nat.mul_mod, hinv_congr, ← Nat.mul_mod, Nat.mul_one, ← Nat.add_mod]
    have h1 : s + (b - r % b) + r = s + (r / b + 1) * b := by
      have hdm : b * (r / b) + r % b = r := Nat.div_add_mod r b
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (r / b) b]
      omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have hle1 : countBool (fun q => Nat.gcd (q * a + r) b == 1) b ≤ totient b := by
    apply countBool_le_of_inj _ _ g b b hgb
    · intro i hi j hj heq
      have := congrArg h heq
      rw [hhg i hi, hhg j hj] at this
      exact this
    · intro i _ hgcd
      simp only [g, gcd_mod_left_eq]
      exact hgcd
  have hle2 : totient b ≤ countBool (fun q => Nat.gcd (q * a + r) b == 1) b := by
    apply countBool_le_of_inj _ _ h b b hhb
    · intro i hi j hj heq
      have := congrArg g heq
      rw [hgh i hi, hgh j hj] at this
      exact this
    · intro s hs hgcd
      have hg_eq : Nat.gcd (h s * a + r) b = Nat.gcd s b := by
        rw [← gcd_mod_left_eq, show (h s * a + r) % b = g (h s) from rfl, hgh s hs]
      simpa [hg_eq] using hgcd
  omega

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i = g i) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumRange]; rw [ih]; omega

theorem sumRange_swap (f : Nat → Nat → Nat) (m n : Nat) :
    sumRange (fun i => sumRange (fun j => f i j) n) m =
      sumRange (fun j => sumRange (fun i => f i j) m) n := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [sumRange] at ih ⊢
      rw [← ih]
  | succ t ih =>
    simp only [sumRange]
    rw [ih, ← sumRange_add]

theorem countBool_add (P : Nat → Bool) (a b : Nat) :
    countBool P (a + b) = countBool P a + sumRange (fun r => if P (a + r) then 1 else 0) b := by
  induction b with
  | zero => simp [sumRange]
  | succ t ih =>
    have : a + (t + 1) = (a + t) + 1 := by omega
    rw [this]
    simp only [countBool, sumRange]
    rw [ih]
    omega

theorem countBool_mul_eq_double_sum (P : Nat → Bool) (b a : Nat) :
    countBool P (b * a) =
      sumRange (fun q => sumRange (fun r => if P (q * a + r) then 1 else 0) a) b := by
  induction b with
  | zero => simp [countBool, sumRange]
  | succ t ih =>
    rw [Nat.add_mul, Nat.one_mul, countBool_add, ih]
    rfl

theorem countBool_eq_sumRange (P : Nat → Bool) (n : Nat) :
    countBool P n = sumRange (fun i => if P i then 1 else 0) n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [countBool, sumRange, ih]

theorem sumRange_mul_const (P : Nat → Bool) (c n : Nat) :
    sumRange (fun i => if P i then c else 0) n = countBool P n * c := by
  induction n with
  | zero => simp [sumRange, countBool]
  | succ m ih =>
    simp only [sumRange, countBool, ih]
    cases P m <;> simp [Nat.add_mul]

/-- Multiplicativity of Euler's totient function: `gcd(a, b) = 1 → φ(a * b) = φ(a) * φ(b)`. -/
theorem totient_mul_coprime {a b : Nat} (_ha : 1 ≤ a) (hb : 1 ≤ b) (hg : Nat.gcd a b = 1) :
    totient (a * b) = totient a * totient b := by
  simp only [totient]
  rw [Nat.mul_comm a b, countBool_mul_eq_double_sum, sumRange_swap]
  have hinner : ∀ r < a,
      sumRange (fun q => if (Nat.gcd (q * a + r) (b * a) == 1) then 1 else 0) b =
        if (Nat.gcd r a == 1) then totient b else 0 := by
    intro r _
    have hsplit : ∀ q < b,
        (if (Nat.gcd (q * a + r) (b * a) == 1) then 1 else 0) =
        (if (Nat.gcd r a == 1) then (if (Nat.gcd (q * a + r) b == 1) then 1 else 0) else 0) := by
      intro q _
      have hga : Nat.gcd (q * a + r) a = Nat.gcd r a := by
        rw [← gcd_mod_left_eq, Nat.mul_add_mod_self_right, gcd_mod_left_eq]
      have hiff : Nat.gcd (q * a + r) (b * a) = 1 ↔
          Nat.gcd (q * a + r) b = 1 ∧ Nat.gcd r a = 1 := by
        rw [gcd_mul_right_eq_one_iff, hga]
      by_cases hra : Nat.gcd r a = 1
      · by_cases hqb : Nat.gcd (q * a + r) b = 1
        · have hall : Nat.gcd (q * a + r) (b * a) = 1 := hiff.mpr ⟨hqb, hra⟩
          simp [hra, hqb, hall]
        · have hnot : Nat.gcd (q * a + r) (b * a) ≠ 1 := fun h => hqb (hiff.mp h).1
          simp [hra, hqb, hnot]
      · have hnot : Nat.gcd (q * a + r) (b * a) ≠ 1 := fun h => hra (hiff.mp h).2
        simp [hra, hnot]
    rw [sumRange_congr hsplit]
    by_cases hra : Nat.gcd r a = 1
    · simp only [hra, beq_self_eq_true, ↓reduceIte]
      rw [← countBool_eq_sumRange]
      exact countBool_affine_perm hb hg
    · have hbeq : (Nat.gcd r a == 1) = false := beq_false_of_ne hra
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      clear hsplit hb hg
      induction b with
      | zero => rfl
      | succ t ih => simp [sumRange, ih]
  rw [sumRange_congr hinner, sumRange_mul_const]
  rfl

/-- Totient of a prime power: `φ(p^e) = p^(e - 1) * (p - 1)` for prime `p` and `e ≥ 1`. -/
theorem totient_prime_pow {p e : Nat} (hp : IsPrime p) (he : 1 ≤ e) :
    totient (p ^ e) = p ^ (e - 1) * (p - 1) := by
  have hpe : p ^ e = p ^ (e - 1) * p := by
    have : e = (e - 1) + 1 := by omega
    conv => lhs; rw [this]
    exact Nat.pow_succ p (e - 1)
  have hiff : ∀ m, Nat.gcd m (p ^ e) = 1 ↔ m % p ≠ 0 := by
    intro m
    constructor
    · intro hg hmod
      have hdvd_m : p ∣ m := Nat.dvd_of_mod_eq_zero hmod
      have hdvd_pe : p ∣ p ^ e := by rw [hpe]; exact Nat.dvd_mul_left p _
      have hdvd_g : p ∣ Nat.gcd m (p ^ e) := Nat.dvd_gcd hdvd_m hdvd_pe
      rw [hg] at hdvd_g
      have := Nat.eq_one_of_dvd_one hdvd_g
      have := hp.1
      omega
    · intro hne
      have hgp : Nat.gcd m p = 1 := by
        cases hp.2 (Nat.gcd m p) (Nat.gcd_dvd_right m p) with
        | inl h1 => exact h1
        | inr hpEq =>
          have hd : p ∣ m := hpEq ▸ Nat.gcd_dvd_left m p
          exact False.elim (hne (Nat.mod_eq_zero_of_dvd hd))
      exact gcd_pow_right_eq_one e hgp
  simp only [totient, hpe]
  rw [countBool_mul_eq_double_sum]
  have hblock : ∀ q < p ^ (e - 1),
      sumRange (fun r => if (Nat.gcd (q * p + r) (p ^ (e - 1) * p) == 1) then 1 else 0) p = p - 1 := by
    intro q _
    have hstep : ∀ r < p,
        (if (Nat.gcd (q * p + r) (p ^ (e - 1) * p) == 1) then 1 else 0) =
        (if r = 0 then 0 else 1) := by
      intro r hr
      have hmod : (q * p + r) % p = r := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      have hg1 : Nat.gcd (q * p + r) (p ^ (e - 1) * p) = 1 ↔ r ≠ 0 := by
        rw [← hpe, hiff, hmod]
      by_cases hr0 : r = 0
      · have hnot : Nat.gcd (q * p + r) (p ^ (e - 1) * p) ≠ 1 := fun h => (hg1.mp h) hr0
        subst hr0
        simp only [Nat.add_zero] at hnot ⊢
        simp [hnot]
      · have hyes : Nat.gcd (q * p + r) (p ^ (e - 1) * p) = 1 := hg1.mpr hr0
        simp [hr0, hyes]
    rw [sumRange_congr hstep]
    have hp1 : 1 ≤ p := by have := hp.1; omega
    have hsum : ∀ t, 1 ≤ t → sumRange (fun r => if r = 0 then 0 else 1) t = t - 1 := by
      intro t ht
      induction t with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; simp [sumRange]
        · simp only [sumRange, hk0, ↓reduceIte, ih (by omega)]
          omega
    exact hsum p hp1
  rw [sumRange_congr hblock]
  have hconst : ∀ M c, sumRange (fun _ => c) M = M * c := by
    intro M c
    induction M with
    | zero => simp [sumRange]
    | succ k ih => simp [sumRange, ih, Nat.add_mul]
  exact hconst (p ^ (e - 1)) (p - 1)

theorem prime_pow_totient_sq_odd {p e : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p) (he : 1 ≤ e) :
    p ^ e ≤ (totient (p ^ e)) ^ 2 := by
  rw [totient_prime_pow hp he, nat_mul_pow]
  have hsq : p ≤ (p - 1) ^ 2 := by
    rw [Nat.pow_two]
    have h1 : p - 1 ≥ 2 := by omega
    have h2 : (p - 1) * (p - 1) ≥ 2 * (p - 1) := Nat.mul_le_mul_right (p - 1) h1
    omega
  have hpow : p ^ (e - 1) ≤ (p ^ (e - 1)) ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (nat_pow_pos (by omega) (e - 1))
  have hpe : p ^ e = p ^ (e - 1) * p := by
    have : e = (e - 1) + 1 := by omega
    conv => lhs; rw [this]
    exact Nat.pow_succ p (e - 1)
  rw [hpe]
  exact Nat.mul_le_mul hpow hsq

theorem two_pow_totient_sq (a : Nat) : 2 ^ a ≤ 2 * (totient (2 ^ a)) ^ 2 := by
  have hp2 : IsPrime 2 := by
    refine ⟨Nat.le_refl 2, ?_⟩
    intro d hd
    have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    omega
  cases a with
  | zero => decide
  | succ b =>
    rw [totient_prime_pow hp2 (by omega)]
    simp only [Nat.add_sub_cancel, show 2 - 1 = 1 from rfl, Nat.mul_one]
    rw [Nat.pow_two, Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ b := nat_pow_pos (by omega) b
    have h2 : 2 ^ b ≤ 2 ^ b * 2 ^ b := Nat.le_mul_of_pos_right _ h1
    omega

def smallestDivAux (n : Nat) (d : Nat) : Nat :=
  if h : d * d > n then n
  else if n % d = 0 then d
  else if h2 : d + 1 ≤ n then smallestDivAux n (d + 1)
  else n
termination_by n + 1 - d

theorem smallestDivAux_spec (n d : Nat) (hd : 2 ≤ d) (hn : d ≤ n)
    (hno : ∀ k, 2 ≤ k → k < d → ¬(k ∣ n)) :
    let p := smallestDivAux n d
    p ∣ n ∧ 2 ≤ p ∧ ∀ k, 2 ≤ k → k < p → ¬(k ∣ n) := by
  induction hm : n + 1 - d using Nat.strongRecOn generalizing d with
  | ind m ih =>
    unfold smallestDivAux
    by_cases hsq : d * d > n
    · simp only [hsq, ↓reduceDIte]
      refine ⟨Nat.dvd_refl n, by omega, ?_⟩
      intro k hk1 hk2 hdvd
      by_cases hkd : k < d
      · exact hno k hk1 hkd hdvd
      · obtain ⟨q, hq⟩ := hdvd
        have hq2 : 2 ≤ q := by
          by_cases hq0 : q = 0
          · subst hq0; omega
          · by_cases hq1 : q = 1
            · subst hq1; omega
            · omega
        have hq_lt : q < d := by
          by_cases hqge : d ≤ q
          · have h1 : d * d ≤ k * q := Nat.mul_le_mul (by omega) hqge
            omega
          · omega
        have hqdvd : q ∣ n := ⟨k, by rw [hq, Nat.mul_comm]⟩
        exact hno q hq2 hq_lt hqdvd
    · simp only [hsq, ↓reduceDIte]
      by_cases hdiv : n % d = 0
      · simp only [hdiv, ↓reduceIte]
        exact ⟨Nat.dvd_of_mod_eq_zero hdiv, hd, hno⟩
      · simp only [hdiv, ↓reduceIte]
        have hlt_n : d < n := by
          by_cases hdn : d = n
          · subst hdn; simp at hdiv
          · omega
        have hle_n : d + 1 ≤ n := by omega
        simp only [hle_n, ↓reduceDIte]
        apply ih (n + 1 - (d + 1)) (by omega) (d + 1) (by omega) hle_n
        · intro k hk1 hk2 hdvd
          by_cases hkd : k = d
          · subst hkd; exact hdiv (Nat.mod_eq_zero_of_dvd hdvd)
          · exact hno k hk1 (by omega) hdvd
        · rfl

theorem exists_prime_factor {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  have hspec := smallestDivAux_spec n 2 (Nat.le_refl 2) hn (fun k hk1 hk2 => by omega)
  refine ⟨smallestDivAux n 2, ⟨hspec.2.1, ?_⟩, hspec.1⟩
  intro d hd
  have hle : d ≤ smallestDivAux n 2 := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdp : d = smallestDivAux n 2
    · exact Or.inr hdp
    · exact False.elim (hspec.2.2 d (by omega) (by omega) (Nat.dvd_trans hd hspec.1))

/-- Exact prime-power extraction: `n = p^e * m` with `¬(p ∣ m)` and `gcd(p^e, m) = 1`. -/
theorem strip_prime_exact (p n : Nat) (hp : IsPrime p) (hn : 1 ≤ n) :
    ∃ e m, n = p ^ e * m ∧ 1 ≤ m ∧ ¬(p ∣ m) ∧ Nat.gcd (p ^ e) m = 1 ∧ (p ∣ n → 1 ≤ e) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hdvd : p ∣ n
    · obtain ⟨q, hq⟩ := hdvd
      have hp2 : 2 ≤ p := hp.1
      have hq_pos : 1 ≤ q := by
        by_cases hq0 : q = 0
        · subst hq0; omega
        · omega
      have hq_lt : q < n := by
        have h1 : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
        omega
      obtain ⟨e, m, hEq, hm1, hndvd, _, _⟩ := ih q hq_lt hq_pos
      have hgp : Nat.gcd m p = 1 := by
        cases hp.2 (Nat.gcd m p) (Nat.gcd_dvd_right m p) with
        | inl h1 => exact h1
        | inr hpEq => exact False.elim (hndvd (hpEq ▸ Nat.gcd_dvd_left m p))
      refine ⟨e + 1, m, ?_, hm1, hndvd, ?_, fun _ => by omega⟩
      · rw [hq, hEq, Nat.pow_succ]; ac_rfl
      · rw [Nat.gcd_comm]; exact gcd_pow_right_eq_one (e + 1) hgp
    · refine ⟨0, n, by simp, hn, hdvd, by simp, fun h => False.elim (hdvd h)⟩

theorem odd_totient_sq_ge {m : Nat} (hm1 : 1 ≤ m) (hodd : m % 2 = 1) :
    m ≤ (totient m) ^ 2 := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; decide
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨p, hp, hpdvd⟩ := exists_prime_factor hn2
      have hp3 : 3 ≤ p := by
        have hp2 := hp.1
        by_cases h2 : p = 2
        · subst h2
          have := Nat.mod_eq_zero_of_dvd hpdvd
          omega
        · omega
      obtain ⟨e, m', hEq, hm'1, _, hgcd, he1⟩ := strip_prime_exact p n hp hm1
      have he_pos : 1 ≤ e := he1 hpdvd
      have hpe_ge2 : 2 ≤ p ^ e := by
        have h1 : p ≤ p ^ e := by
          have : e = (e - 1) + 1 := by omega
          rw [this, Nat.pow_succ]
          exact Nat.le_mul_of_pos_left p (nat_pow_pos (by omega) (e - 1))
        omega
      have hm'_lt : m' < n := by
        have h1 : 2 * m' ≤ p ^ e * m' := Nat.mul_le_mul_right m' hpe_ge2
        omega
      have hm'_odd : m' % 2 = 1 := by
        have hmod : n % 2 = (p ^ e % 2 * (m' % 2)) % 2 := by
          rw [hEq, Nat.mul_mod]
        by_cases h0 : m' % 2 = 0
        · rw [h0, Nat.mul_zero, Nat.zero_mod] at hmod; omega
        · omega
      have hih := ih m' hm'_lt hm'1 hm'_odd
      have hpe := prime_pow_totient_sq_odd hp hp3 he_pos
      have hmul := totient_mul_coprime (nat_pow_pos (by omega) e) hm'1 hgcd
      rw [hEq, hmul, nat_mul_pow]
      exact Nat.mul_le_mul hpe hih

/-- Elementary Euler totient bound: `d ≤ 2 * (totient d)^2` for every `d ≥ 1`. -/
theorem totient_sq_bound {d : Nat} (hd : 1 ≤ d) : d ≤ 2 * (totient d) ^ 2 := by
  have hp2 : IsPrime 2 := by
    refine ⟨Nat.le_refl 2, ?_⟩
    intro x hx
    have hle : x ≤ 2 := Nat.le_of_dvd (by omega) hx
    have hpos : 0 < x := Nat.pos_of_dvd_of_pos hx (by omega)
    omega
  obtain ⟨a, m, hEq, hm1, hndvd, hgcd, _⟩ := strip_prime_exact 2 d hp2 hd
  have hodd : m % 2 = 1 := by
    by_cases h0 : m % 2 = 0
    · exact False.elim (hndvd (Nat.dvd_of_mod_eq_zero h0))
    · omega
  have hm := odd_totient_sq_ge hm1 hodd
  have h2a := two_pow_totient_sq a
  have hmul := totient_mul_coprime (nat_pow_pos (by omega) a) hm1 hgcd
  rw [hEq, hmul, nat_mul_pow]
  have hre : 2 * ((totient (2 ^ a)) ^ 2 * (totient m) ^ 2) =
      (2 * (totient (2 ^ a)) ^ 2) * (totient m) ^ 2 := (Nat.mul_assoc _ _ _).symm
  rw [hre]
  exact Nat.mul_le_mul h2a hm

-- ---- Cyclotomic Kernel Degree Bound D_W < 2 * k^2 ----

def sumKernelDeg : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => p.2 * (p.1 - 1) + sumKernelDeg ps

def sumWeightedTotient : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => p.2 * totient p.1 + sumWeightedTotient ps

theorem sum_e_sq_le_sq_sum (fs : List (Nat × Nat)) :
    (fs.foldr (fun p acc => p.2 * (totient p.1) ^ 2 + acc) 0) ≤ (sumWeightedTotient fs) ^ 2 := by
  induction fs with
  | nil => simp [sumWeightedTotient]
  | cons hd tl ih =>
    simp only [List.foldr, sumWeightedTotient]
    have hsq : (hd.2 * totient hd.1 + sumWeightedTotient tl) ^ 2 ≥
        (hd.2 * totient hd.1) ^ 2 + (sumWeightedTotient tl) ^ 2 := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, ← Nat.pow_two, ← Nat.pow_two]
      omega
    have h1 : hd.2 * (totient hd.1) ^ 2 ≤ (hd.2 * totient hd.1) ^ 2 := by
      rw [nat_mul_pow, Nat.pow_two hd.2]
      have hle : hd.2 ≤ hd.2 * hd.2 := by
        cases hd.2 with
        | zero => simp
        | succ k => exact Nat.le_mul_of_pos_right _ (by omega)
      exact Nat.mul_le_mul_right _ hle
    omega

theorem cyclotomic_kernel_degree_bound {k : Nat} (hk : 1 ≤ k) (fs : List (Nat × Nat))
    (hfs : ∀ p ∈ fs, 2 ≤ p.1 ∧ 1 ≤ p.2) (hdeg : sumWeightedTotient fs ≤ k - 1) :
    sumKernelDeg fs < 2 * k ^ 2 := by
  have hle : sumKernelDeg fs ≤ 2 * fs.foldr (fun p acc => p.2 * (totient p.1) ^ 2 + acc) 0 := by
    clear hdeg
    induction fs with
    | nil => simp [sumKernelDeg]
    | cons hd tl ih =>
      obtain ⟨hd1, _⟩ := hfs hd (List.mem_cons_self ..)
      have htl := ih (fun p hp => hfs p (List.mem_cons_of_mem hd hp))
      simp only [sumKernelDeg, List.foldr]
      have ht := totient_sq_bound (d := hd.1) (by omega)
      have hmul : hd.2 * (hd.1 - 1) ≤ 2 * (hd.2 * (totient hd.1) ^ 2) := by
        have h1 : hd.2 * (hd.1 - 1) ≤ hd.2 * (2 * (totient hd.1) ^ 2) :=
          Nat.mul_le_mul_left hd.2 (by omega)
        have hre : hd.2 * (2 * (totient hd.1) ^ 2) = 2 * (hd.2 * (totient hd.1) ^ 2) := by ac_rfl
        rw [hre] at h1
        exact h1
      rw [Nat.mul_add]
      omega
  have hsq := sum_e_sq_le_sq_sum fs
  have hlt : (k - 1) ^ 2 < k ^ 2 := nat_pow_lt_pow_left (by omega) (by omega)
  have hle2 : (sumWeightedTotient fs) ^ 2 ≤ (k - 1) ^ 2 := nat_pow_le_pow_left 2 hdeg
  omega

-- ---- Case 2b Prime-Divisor Block-Sum Contradiction ----

def sumSeq (b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumSeq b n + b n

def blockSum (b : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => blockSum b j d + b (j + d)

theorem sumSeq_mono (b : Nat → Nat) {m n : Nat} (h : m ≤ n) : sumSeq b m ≤ sumSeq b n := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; exact Nat.le_refl _
    · simp only [sumSeq]; have := ih (by omega); omega

theorem sumSeq_add_block (b : Nat → Nat) (a d : Nat) :
    sumSeq b (a + d) = sumSeq b a + blockSum b a d := by
  induction d with
  | zero => simp [blockSum]
  | succ k ih =>
    have : a + (k + 1) = (a + k) + 1 := by omega
    rw [this]
    simp only [sumSeq, blockSum, ih]
    omega

theorem blockSum_pos {b : Nat → Nat} {j d N' : Nat} (hd : 1 ≤ d) (hjd : j + d ≤ N')
    (hpos : ∀ i < N', 1 ≤ b i) : 1 ≤ blockSum b j d := by
  cases d with
  | zero => omega
  | succ m =>
    simp only [blockSum]
    have := hpos (j + m) (by omega)
    omega

theorem disjoint_blocks_le_sumSeq (b : Nat → Nat) (d p q : Nat)
    (hblocks : ∀ t < q, p ≤ blockSum b (t * d) d) :
    q * p ≤ sumSeq b (q * d) := by
  induction q with
  | zero => simp [sumSeq]
  | succ k ih =>
    have hprev := ih (fun t ht => hblocks t (by omega))
    have hlast := hblocks k (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul, sumSeq_add_block]
    omega

/-- Case 2b Subcase (i) & (ii): prime-divisor block-sum contradiction `N' < d* * C_0`. -/
theorem prime_divisor_block_sum_bound {n p C0 dStar N' : Nat} {b : Nat → Nat}
    (_hp : 1 ≤ p) (hd : 1 ≤ dStar) (hn : n = C0 * p)
    (hpos : ∀ j < N', 1 ≤ b j) (hsum : sumSeq b N' < n)
    (hblock_dvd : ∀ j, j + dStar ≤ N' → p ∣ blockSum b j dStar) :
    N' < dStar * C0 := by
  let q := N' / dStar
  have hqd_le : q * dStar ≤ N' := by
    have := Nat.mul_div_le N' dStar
    rw [Nat.mul_comm] at this
    exact this
  have hblocks : ∀ t < q, p ≤ blockSum b (t * dStar) dStar := by
    intro t ht
    have htd : t * dStar + dStar ≤ N' := by
      have h1 : (t + 1) * dStar ≤ q * dStar := Nat.mul_le_mul_right dStar (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    have hbp : 1 ≤ blockSum b (t * dStar) dStar := blockSum_pos hd htd hpos
    exact Nat.le_of_dvd hbp (hblock_dvd (t * dStar) htd)
  have hqp_le : q * p ≤ sumSeq b N' :=
    Nat.le_trans (disjoint_blocks_le_sumSeq b dStar p q hblocks) (sumSeq_mono b hqd_le)
  have hq_lt_C0 : q < C0 := by
    have hlt : q * p < C0 * p := by rw [← hn]; exact Nat.lt_of_le_of_lt hqp_le hsum
    exact nat_lt_of_mul_lt_mul_right hlt
  have hdm : dStar * q + N' % dStar = N' := Nat.div_add_mod N' dStar
  have hrem : N' % dStar < dStar := Nat.mod_lt N' (by omega)
  have hmul : dStar * (q + 1) ≤ dStar * C0 := Nat.mul_le_mul_left dStar (by omega)
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

theorem mersenne_small_cofactor_poly_collapse {k C0 : Nat} (hC : C0 ≤ 31 * k ^ 2) :
    2 * k ^ 2 * C0 ≤ 62 * k ^ 4 ∧
    3 * k ^ 2 * (62 * k ^ 4 + k + k) = 186 * k ^ 6 + 6 * k ^ 3 ∧
    3 * (62 * k ^ 4 + k + k) = 186 * k ^ 4 + 6 * k := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 2 * k ^ 2 * C0 ≤ 2 * k ^ 2 * (31 * k ^ 2) := Nat.mul_le_mul_left _ hC
    have h2 : 2 * k ^ 2 * (31 * k ^ 2) = 62 * k ^ 4 := by
      have ek : k ^ 2 * k ^ 2 = k ^ 4 := (Nat.pow_add k 2 2).symm
      calc
        2 * k ^ 2 * (31 * k ^ 2) = (2 * 31) * (k ^ 2 * k ^ 2) := by ac_rfl
        _ = 62 * k ^ 4 := by rw [ek]
    rw [h2] at h1
    exact h1
  · have ek6 : k ^ 2 * k ^ 4 = k ^ 6 := (Nat.pow_add k 2 4).symm
    have ek3 : k ^ 2 * k = k ^ 3 := (Nat.pow_succ k 2).symm
    rw [Nat.mul_add, Nat.mul_add]
    have t1 : 3 * k ^ 2 * (62 * k ^ 4) = 186 * k ^ 6 := by
      calc
        3 * k ^ 2 * (62 * k ^ 4) = (3 * 62) * (k ^ 2 * k ^ 4) := by ac_rfl
        _ = 186 * k ^ 6 := by rw [ek6]
    have t2 : 3 * k ^ 2 * k = 3 * k ^ 3 := by
      rw [Nat.mul_assoc, ek3]
    rw [t1, t2]; omega
  · rw [Nat.mul_add, Nat.mul_add]
    have t1 : 3 * (62 * k ^ 4) = 186 * k ^ 4 := by
      calc
        3 * (62 * k ^ 4) = (3 * 62) * k ^ 4 := (Nat.mul_assoc 3 62 (k ^ 4)).symm
        _ = 186 * k ^ 4 := rfl
    rw [t1]; omega

-- ---- Exact Factorial and Truncated-Sum Chebyshev cosh Inequality ----

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => simp [fact]
  | succ k ih => simp only [fact]; exact Nat.mul_pos (by omega) ih

theorem fact_dvd_of_le {a b : Nat} (h : a ≤ b) : fact a ∣ fact b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.dvd_refl _
  | succ k ih =>
    by_cases hak : a = k + 1
    · subst hak; exact Nat.dvd_refl _
    · simp only [fact]
      exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left (fact k) (k + 1))

theorem four_pow_eq_two_fact_two : 4 ^ 1 = 2 * fact (2 * 1) := by decide

theorem four_pow_lt_fact_two_mul {r : Nat} (hr : 2 ≤ r) : 4 ^ r < fact (2 * r) := by
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk; decide
    · have hk2 : 2 ≤ k := by omega
      have hprev := ih hk2
      have hstep : fact (2 * (k + 1)) = (2 * k + 2) * ((2 * k + 1) * fact (2 * k)) := by
        have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h1]; rfl
      rw [Nat.pow_succ, hstep]
      have h4le : 4 ≤ (2 * k + 2) * (2 * k + 1) := by
        have h1 : 2 ≤ 2 * k + 2 := by omega
        have h2 : 2 ≤ 2 * k + 1 := by omega
        exact Nat.mul_le_mul h1 h2
      have hmul1 : 4 ^ k * 4 < fact (2 * k) * 4 := Nat.mul_lt_mul_of_pos_right hprev (by omega)
      have hmul2 : fact (2 * k) * 4 ≤ fact (2 * k) * ((2 * k + 2) * (2 * k + 1)) :=
        Nat.mul_le_mul_left _ h4le
      have hcomm : fact (2 * k) * ((2 * k + 2) * (2 * k + 1)) =
          (2 * k + 2) * ((2 * k + 1) * fact (2 * k)) := by ac_rfl
      omega

theorem four_pow_lt_two_fact_two_mul {r : Nat} (hr : 2 ≤ r) : 4 ^ r < 2 * fact (2 * r) := by
  have := four_pow_lt_fact_two_mul hr; omega

/-- Cleared-denominator truncated sum `fact (2*R) * d0^R * ∑_{r=1}^m 4^r / ((2r)! * d0^r)`. -/
def coshTailNum (d0 R : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => coshTailNum d0 R r + 4 ^ (r + 1) * (fact (2 * R) / fact (2 * (r + 1))) * d0 ^ (R - (r + 1))

/-- Cleared-denominator truncated sum `d0^R * ∑_{r=1}^m 1 / d0^r`. -/
def geomTailNum (d0 R : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => geomTailNum d0 R r + d0 ^ (R - (r + 1))

theorem geomTailNum_identity {d0 R m : Nat} (hd : 2 ≤ d0) (hm : m ≤ R) :
    (d0 - 1) * geomTailNum d0 R m + d0 ^ (R - m) = d0 ^ R := by
  induction m with
  | zero => simp [geomTailNum]
  | succ k ih =>
    have hprev := ih (by omega)
    simp only [geomTailNum, Nat.mul_add]
    have hstep : (d0 - 1) * d0 ^ (R - (k + 1)) + d0 ^ (R - (k + 1)) = d0 ^ (R - k) := by
      have hexp : R - k = (R - (k + 1)) + 1 := by omega
      have h1 : (d0 - 1) * d0 ^ (R - (k + 1)) + d0 ^ (R - (k + 1)) =
          d0 * d0 ^ (R - (k + 1)) := by
        have hd1 : d0 = (d0 - 1) + 1 := by omega
        conv => rhs; arg 1; rw [hd1]
        rw [Nat.add_mul, Nat.one_mul]
      rw [h1, hexp, Nat.pow_succ, Nat.mul_comm]
    omega

theorem coshTailNum_lt_two_geom {d0 R m : Nat} (hd : 2 ≤ d0) (hm2 : 2 ≤ m) (hmR : m ≤ R) :
    coshTailNum d0 R m < 2 * fact (2 * R) * geomTailNum d0 R m := by
  induction m with
  | zero => omega
  | succ k ih =>
    have hterm_le : ∀ r, 1 ≤ r → r ≤ R →
        4 ^ r * (fact (2 * R) / fact (2 * r)) * d0 ^ (R - r) ≤
          2 * fact (2 * R) * d0 ^ (R - r) := by
      intro r hr1 hrR
      have hdvd : fact (2 * r) ∣ fact (2 * R) := fact_dvd_of_le (by omega)
      have hmul_div : fact (2 * r) * (fact (2 * R) / fact (2 * r)) = fact (2 * R) :=
        Nat.mul_div_cancel' hdvd
      have h4le : 4 ^ r ≤ 2 * fact (2 * r) := by
        by_cases h1 : r = 1
        · subst h1; exact Nat.le_of_eq four_pow_eq_two_fact_two
        · exact Nat.le_of_lt (four_pow_lt_two_fact_two_mul (by omega))
      have hm1 : 4 ^ r * (fact (2 * R) / fact (2 * r)) ≤
          2 * fact (2 * r) * (fact (2 * R) / fact (2 * r)) :=
        Nat.mul_le_mul_right _ h4le
      rw [Nat.mul_assoc, hmul_div] at hm1
      exact Nat.mul_le_mul_right _ hm1
    by_cases hk1 : k = 1
    · subst hk1
      simp only [coshTailNum, geomTailNum, Nat.zero_add]
      rw [Nat.mul_add (2 * fact (2 * R))]
      have ht1 := hterm_le 1 (by omega) (by omega)
      have hdvd2 : fact (2 * 2) ∣ fact (2 * R) := fact_dvd_of_le (by omega)
      have hmul_div2 : fact (2 * 2) * (fact (2 * R) / fact (2 * 2)) = fact (2 * R) :=
        Nat.mul_div_cancel' hdvd2
      have hq_pos : 0 < fact (2 * R) / fact (2 * 2) := by
        have hpos := fact_pos (2 * R)
        by_cases hq0 : fact (2 * R) / fact (2 * 2) = 0
        · rw [hq0, Nat.mul_zero] at hmul_div2; omega
        · exact Nat.pos_of_ne_zero hq0
      have h4lt : 4 ^ 2 < 2 * fact (2 * 2) := four_pow_lt_two_fact_two_mul (by omega)
      have ht2_1 : 4 ^ 2 * (fact (2 * R) / fact (2 * 2)) <
          2 * fact (2 * 2) * (fact (2 * R) / fact (2 * 2)) :=
        Nat.mul_lt_mul_of_pos_right h4lt hq_pos
      rw [Nat.mul_assoc, hmul_div2] at ht2_1
      have ht2 : 4 ^ 2 * (fact (2 * R) / fact (2 * 2)) * d0 ^ (R - 2) <
          2 * fact (2 * R) * d0 ^ (R - 2) :=
        Nat.mul_lt_mul_of_pos_right ht2_1 (nat_pow_pos (by omega) (R - 2))
      have h11 : (1 : Nat) + 1 = 2 := rfl
      rw [h11]
      omega
    · have hk2 : 2 ≤ k := by omega
      have hprev := ih hk2 (by omega)
      have hlast := hterm_le (k + 1) (by omega) hmR
      simp only [coshTailNum, geomTailNum]
      rw [Nat.mul_add (2 * fact (2 * R))]
      omega

/-- Cleared-denominator exact truncated-sum Chebyshev `cosh` inequality:
    `(d0 - 1) * coshTailNum d0 R R < 2 * fact (2 * R) * d0 ^ R` for all `d0 ≥ 2, R ≥ 2`. -/
theorem chebyshev_cosh_partial_sum_lt {d0 R : Nat} (hd : 2 ≤ d0) (hR : 2 ≤ R) :
    (d0 - 1) * coshTailNum d0 R R < 2 * fact (2 * R) * d0 ^ R := by
  have hlt := coshTailNum_lt_two_geom hd hR (Nat.le_refl R)
  have hmul : (d0 - 1) * coshTailNum d0 R R < (d0 - 1) * (2 * fact (2 * R) * geomTailNum d0 R R) :=
    Nat.mul_lt_mul_of_pos_left hlt (by omega)
  have hgeom := geomTailNum_identity hd (Nat.le_refl R)
  simp only [Nat.sub_self, Nat.pow_zero] at hgeom
  have hre : (d0 - 1) * (2 * fact (2 * R) * geomTailNum d0 R R) =
      2 * fact (2 * R) * ((d0 - 1) * geomTailNum d0 R R) := by ac_rfl
  rw [hre] at hmul
  have hle : 2 * fact (2 * R) * ((d0 - 1) * geomTailNum d0 R R) ≤ 2 * fact (2 * R) * d0 ^ R :=
    Nat.mul_le_mul_left _ (by omega)
  exact Nat.lt_of_lt_of_le hmul hle

/-- Flagship Theorem 5: Elementary Totient Bound, Block-Sum Contradiction, & Chebyshev cosh. -/
theorem totient_square_bound_block_sum_and_chebyshev_cosh :
    (∀ d : Nat, 1 ≤ d → d ≤ 2 * (totient d) ^ 2) ∧
    (∀ k : Nat, ∀ fs : List (Nat × Nat), 1 ≤ k →
        (∀ p ∈ fs, 2 ≤ p.1 ∧ 1 ≤ p.2) → sumWeightedTotient fs ≤ k - 1 →
        sumKernelDeg fs < 2 * k ^ 2) ∧
    (∀ n p C0 dStar N' : Nat, ∀ b : Nat → Nat,
        1 ≤ p → 1 ≤ dStar → n = C0 * p →
        (∀ j < N', 1 ≤ b j) → sumSeq b N' < n →
        (∀ j, j + dStar ≤ N' → p ∣ blockSum b j dStar) →
        N' < dStar * C0) ∧
    (∀ k C0 : Nat, C0 ≤ 31 * k ^ 2 →
        2 * k ^ 2 * C0 ≤ 62 * k ^ 4 ∧
        3 * k ^ 2 * (62 * k ^ 4 + k + k) = 186 * k ^ 6 + 6 * k ^ 3 ∧
        3 * (62 * k ^ 4 + k + k) = 186 * k ^ 4 + 6 * k) ∧
    (4 ^ 1 = 2 * fact (2 * 1) ∧ ∀ r : Nat, 2 ≤ r → 4 ^ r < fact (2 * r) ∧ 4 ^ r < 2 * fact (2 * r)) ∧
    (∀ d0 R : Nat, 2 ≤ d0 → 2 ≤ R →
        (d0 - 1) * coshTailNum d0 R R < 2 * fact (2 * R) * d0 ^ R) := by
  refine ⟨@totient_sq_bound, fun _ fs hk hfs hdeg => cyclotomic_kernel_degree_bound hk fs hfs hdeg,
    @prime_divisor_block_sum_bound, @mersenne_small_cofactor_poly_collapse, ?_,
    @chebyshev_cosh_partial_sum_lt⟩
  exact ⟨four_pow_eq_two_fact_two, fun r hr =>
    ⟨four_pow_lt_fact_two_mul hr, four_pow_lt_two_fact_two_mul hr⟩⟩

-- ============================================================================
-- Section 6: Parametric Peak-Accounting LP Duals (Part 6)
-- ============================================================================

/-- Parametric single-seam LP dual for rational `β = p / q`:
    `S^(2*q + p) ≥ (chi * c)^q * D^(q + p) * g^(q + p)`. -/
theorem single_seam_lp_dual {p q S D chi c b u g : Nat}
    (hb : 0 < b) (hu : 1 ≤ u)
    (h1 : (chi * c) ^ q * b ^ (q + p) ≤ S ^ q * u ^ p)
    (h2 : D * u * g ≤ S * b) :
    (chi * c) ^ q * D ^ (q + p) * g ^ (q + p) ≤ S ^ (2 * q + p) := by
  have h2p : (D * u * g) ^ (q + p) ≤ (S * b) ^ (q + p) := nat_pow_le_pow_left (q + p) h2
  have hprod := Nat.mul_le_mul h1 h2p
  have huq : 1 ≤ u ^ q := nat_pow_pos hu q
  have hpos : 0 < b ^ (q + p) * u ^ p :=
    Nat.mul_pos (nat_pow_pos hb (q + p)) (nat_pow_pos hu p)
  have hL : (chi * c) ^ q * D ^ (q + p) * g ^ (q + p) * (b ^ (q + p) * u ^ p) ≤
      (chi * c) ^ q * b ^ (q + p) * (D * u * g) ^ (q + p) := by
    rw [nat_mul_pow (D * u) g, nat_mul_pow D u, Nat.pow_add u q p]
    have hmul : (chi * c) ^ q * D ^ (q + p) * g ^ (q + p) * (b ^ (q + p) * u ^ p) * 1 ≤
        (chi * c) ^ q * D ^ (q + p) * g ^ (q + p) * (b ^ (q + p) * u ^ p) * u ^ q :=
      Nat.mul_le_mul_left _ huq
    rw [Nat.mul_one] at hmul
    have heq : (chi * c) ^ q * D ^ (q + p) * g ^ (q + p) * (b ^ (q + p) * u ^ p) * u ^ q =
        (chi * c) ^ q * b ^ (q + p) * (D ^ (q + p) * (u ^ q * u ^ p) * g ^ (q + p)) := by ac_rfl
    rw [heq] at hmul
    exact hmul
  have hR : S ^ q * u ^ p * (S * b) ^ (q + p) = S ^ (2 * q + p) * (b ^ (q + p) * u ^ p) := by
    rw [nat_mul_pow]
    have eS : 2 * q + p = q + (q + p) := by omega
    rw [eS, Nat.pow_add S q (q + p)]
    ac_rfl
  rw [hR] at hprod
  exact nat_le_of_mul_le_mul_right hpos (Nat.le_trans hL hprod)

/-- Parametric full `N`-tile LP dual for rational `β = p / q`:
    `S^(3*q + p) ≥ (W * c)^q * D^(q + p) * g^(q + p)`. -/
theorem full_ntile_lp_dual {p q S W D a b u c g : Nat}
    (ha : 0 < a) (hb : 0 < b) (hu : 1 ≤ u)
    (h1 : a ≤ S)
    (h2 : (W * c) ^ q * b ^ (q + p) ≤ S ^ q * a ^ q * u ^ p)
    (h3 : D * u * g ≤ S * b) :
    (W * c) ^ q * D ^ (q + p) * g ^ (q + p) ≤ S ^ (3 * q + p) := by
  have h1q : a ^ q ≤ S ^ q := nat_pow_le_pow_left q h1
  have h3p : (D * u * g) ^ (q + p) ≤ (S * b) ^ (q + p) := nat_pow_le_pow_left (q + p) h3
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul h1q h2) h3p
  have huq : 1 ≤ u ^ q := nat_pow_pos hu q
  have hpos : 0 < a ^ q * b ^ (q + p) * u ^ p :=
    Nat.mul_pos (Nat.mul_pos (nat_pow_pos ha q) (nat_pow_pos hb (q + p))) (nat_pow_pos hu p)
  have hL : (W * c) ^ q * D ^ (q + p) * g ^ (q + p) * (a ^ q * b ^ (q + p) * u ^ p) ≤
      a ^ q * ((W * c) ^ q * b ^ (q + p)) * (D * u * g) ^ (q + p) := by
    rw [nat_mul_pow (D * u) g, nat_mul_pow D u, Nat.pow_add u q p]
    have hmul : (W * c) ^ q * D ^ (q + p) * g ^ (q + p) * (a ^ q * b ^ (q + p) * u ^ p) * 1 ≤
        (W * c) ^ q * D ^ (q + p) * g ^ (q + p) * (a ^ q * b ^ (q + p) * u ^ p) * u ^ q :=
      Nat.mul_le_mul_left _ huq
    rw [Nat.mul_one] at hmul
    have heq : (W * c) ^ q * D ^ (q + p) * g ^ (q + p) * (a ^ q * b ^ (q + p) * u ^ p) * u ^ q =
        a ^ q * ((W * c) ^ q * b ^ (q + p)) * (D ^ (q + p) * (u ^ q * u ^ p) * g ^ (q + p)) := by
      ac_rfl
    rw [heq] at hmul
    exact hmul
  have hR : S ^ q * (S ^ q * a ^ q * u ^ p) * (S * b) ^ (q + p) =
      S ^ (3 * q + p) * (a ^ q * b ^ (q + p) * u ^ p) := by
    rw [nat_mul_pow]
    have eS : 3 * q + p = q + q + (q + p) := by omega
    rw [eS, Nat.pow_add S (q + q) (q + p), Nat.pow_add S q q]
    ac_rfl
  rw [hR] at hprod
  exact nat_le_of_mul_le_mul_right hpos (Nat.le_trans hL hprod)

/-- Parametric tall-peak (`W^5 ≥ T^2, D^5 ≥ T^3`) full `N`-tile floor:
    `T^(5*q + 3*p) ≤ S^(5*(3*q + p))`. -/
theorem tall_peak_full_dual {p q S W D T a b u c g : Nat}
    (ha : 0 < a) (hb : 0 < b) (hu : 1 ≤ u) (hc : 1 ≤ c) (hg : 1 ≤ g)
    (hW : T ^ 2 ≤ W ^ 5) (hD : T ^ 3 ≤ D ^ 5)
    (h1 : a ≤ S)
    (h2 : (W * c) ^ q * b ^ (q + p) ≤ S ^ q * a ^ q * u ^ p)
    (h3 : D * u * g ≤ S * b) :
    T ^ (5 * q + 3 * p) ≤ S ^ (5 * (3 * q + p)) := by
  have hbase := full_ntile_lp_dual ha hb hu h1 h2 h3
  have hdrop : W ^ q * D ^ (q + p) ≤ S ^ (3 * q + p) := by
    have hcq : 1 ≤ c ^ q := nat_pow_pos hc q
    have hgp : 1 ≤ g ^ (q + p) := nat_pow_pos hg (q + p)
    have h1' : W ^ q * D ^ (q + p) * (1 * 1) ≤ W ^ q * D ^ (q + p) * (c ^ q * g ^ (q + p)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hcq hgp)
    rw [Nat.mul_one] at h1'
    have hre : W ^ q * D ^ (q + p) * (c ^ q * g ^ (q + p)) =
        (W * c) ^ q * D ^ (q + p) * g ^ (q + p) := by
      rw [nat_mul_pow]; ac_rfl
    rw [hre] at h1'
    exact Nat.le_trans h1' hbase
  have h5 : (W ^ q * D ^ (q + p)) ^ 5 ≤ (S ^ (3 * q + p)) ^ 5 := nat_pow_le_pow_left 5 hdrop
  rw [nat_mul_pow, ← nat_pow_mul, ← nat_pow_mul, ← nat_pow_mul] at h5
  have eW : q * 5 = 5 * q := Nat.mul_comm q 5
  have eD : (q + p) * 5 = 5 * (q + p) := Nat.mul_comm _ 5
  have eS : (3 * q + p) * 5 = 5 * (3 * q + p) := Nat.mul_comm _ 5
  rw [eW, eD, eS, nat_pow_mul W 5 q, nat_pow_mul D 5 (q + p)] at h5
  have hT : T ^ (5 * q + 3 * p) ≤ (W ^ 5) ^ q * (D ^ 5) ^ (q + p) := by
    have hTW : (T ^ 2) ^ q ≤ (W ^ 5) ^ q := nat_pow_le_pow_left q hW
    have hTD : (T ^ 3) ^ (q + p) ≤ (D ^ 5) ^ (q + p) := nat_pow_le_pow_left (q + p) hD
    have hm := Nat.mul_le_mul hTW hTD
    rw [← nat_pow_mul, ← nat_pow_mul, ← Nat.pow_add] at hm
    have hexp : 2 * q + 3 * (q + p) = 5 * q + 3 * p := by omega
    rw [hexp] at hm
    exact hm
  exact Nat.le_trans hT h5

/-- Parametric square-trajectory (`W^2 ≥ T, D^2 ≥ T`) full `N`-tile floor:
    `T^(2*q + p) ≤ S^(2*(3*q + p))`. -/
theorem square_traj_full_dual {p q S W D T a b u c g : Nat}
    (ha : 0 < a) (hb : 0 < b) (hu : 1 ≤ u) (hc : 1 ≤ c) (hg : 1 ≤ g)
    (hW : T ≤ W ^ 2) (hD : T ≤ D ^ 2)
    (h1 : a ≤ S)
    (h2 : (W * c) ^ q * b ^ (q + p) ≤ S ^ q * a ^ q * u ^ p)
    (h3 : D * u * g ≤ S * b) :
    T ^ (2 * q + p) ≤ S ^ (2 * (3 * q + p)) := by
  have hbase := full_ntile_lp_dual ha hb hu h1 h2 h3
  have hdrop : W ^ q * D ^ (q + p) ≤ S ^ (3 * q + p) := by
    have hcq : 1 ≤ c ^ q := nat_pow_pos hc q
    have hgp : 1 ≤ g ^ (q + p) := nat_pow_pos hg (q + p)
    have h1' : W ^ q * D ^ (q + p) * (1 * 1) ≤ W ^ q * D ^ (q + p) * (c ^ q * g ^ (q + p)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hcq hgp)
    rw [Nat.mul_one] at h1'
    have hre : W ^ q * D ^ (q + p) * (c ^ q * g ^ (q + p)) =
        (W * c) ^ q * D ^ (q + p) * g ^ (q + p) := by
      rw [nat_mul_pow]; ac_rfl
    rw [hre] at h1'
    exact Nat.le_trans h1' hbase
  have h2pow : (W ^ q * D ^ (q + p)) ^ 2 ≤ (S ^ (3 * q + p)) ^ 2 := nat_pow_le_pow_left 2 hdrop
  rw [nat_mul_pow, ← nat_pow_mul, ← nat_pow_mul, ← nat_pow_mul] at h2pow
  have eW : q * 2 = 2 * q := Nat.mul_comm q 2
  have eD : (q + p) * 2 = 2 * (q + p) := Nat.mul_comm _ 2
  have eS : (3 * q + p) * 2 = 2 * (3 * q + p) := Nat.mul_comm _ 2
  rw [eW, eD, eS, nat_pow_mul W 2 q, nat_pow_mul D 2 (q + p)] at h2pow
  have hT : T ^ (2 * q + p) ≤ (W ^ 2) ^ q * (D ^ 2) ^ (q + p) := by
    have hm := Nat.mul_le_mul (nat_pow_le_pow_left q hW) (nat_pow_le_pow_left (q + p) hD)
    rw [← Nat.pow_add] at hm
    have hexp : q + (q + p) = 2 * q + p := by omega
    rw [hexp] at hm
    exact hm
  exact Nat.le_trans hT h2pow

/-- Universal tall-peak separation above `1/3` for every positive rational `β = p / q` (`p ≥ 1`). -/
theorem tall_peak_strictly_above_one_third {p q : Nat} (hp : 1 ≤ p) :
    5 * (3 * q + p) < 3 * (5 * q + 3 * p) := by
  omega

/-- Exact reduced tall-peak exponent specializations across `β ∈ {0, 1/6, 1/4, 1/3, 1/2, 1}`:
    `1/3, 33/95, 23/65, 9/25, 13/35, 2/5`. -/
theorem tall_peak_spectrum_instantiations {S W D T a b u c g : Nat}
    (ha : 0 < a) (hb : 0 < b) (hu : 1 ≤ u) (hc : 1 ≤ c) (hg : 1 ≤ g)
    (hW : T ^ 2 ≤ W ^ 5) (hD : T ^ 3 ≤ D ^ 5) (h1 : a ≤ S) (h3 : D * u * g ≤ S * b) :
    ((W * c) ^ 1 * b ^ 1 ≤ S ^ 1 * a ^ 1 * u ^ 0 → T ≤ S ^ 3) ∧
    ((W * c) ^ 6 * b ^ 7 ≤ S ^ 6 * a ^ 6 * u ^ 1 → T ^ 33 ≤ S ^ 95) ∧
    ((W * c) ^ 4 * b ^ 5 ≤ S ^ 4 * a ^ 4 * u ^ 1 → T ^ 23 ≤ S ^ 65) ∧
    ((W * c) ^ 3 * b ^ 4 ≤ S ^ 3 * a ^ 3 * u ^ 1 → T ^ 9 ≤ S ^ 25) ∧
    ((W * c) ^ 2 * b ^ 3 ≤ S ^ 2 * a ^ 2 * u ^ 1 → T ^ 13 ≤ S ^ 35) ∧
    ((W * c) ^ 1 * b ^ 2 ≤ S ^ 1 * a ^ 1 * u ^ 1 → T ^ 2 ≤ S ^ 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h2
    have h := tall_peak_full_dual (p := 0) (q := 1) ha hb hu hc hg hW hD h1 h2 h3
    have h' : T ^ 5 ≤ (S ^ 3) ^ 5 := by rw [← nat_pow_mul]; simpa using h
    exact nat_le_of_pow_le_pow (by omega) h'
  · intro h2
    simpa using tall_peak_full_dual (p := 1) (q := 6) ha hb hu hc hg hW hD h1 h2 h3
  · intro h2
    simpa using tall_peak_full_dual (p := 1) (q := 4) ha hb hu hc hg hW hD h1 h2 h3
  · intro h2
    have h := tall_peak_full_dual (p := 1) (q := 3) ha hb hu hc hg hW hD h1 h2 h3
    have h' : (T ^ 9) ^ 2 ≤ (S ^ 25) ^ 2 := by rw [← nat_pow_mul, ← nat_pow_mul]; simpa using h
    exact nat_le_of_pow_le_pow (by omega) h'
  · intro h2
    simpa using tall_peak_full_dual (p := 1) (q := 2) ha hb hu hc hg hW hD h1 h2 h3
  · intro h2
    have h := tall_peak_full_dual (p := 1) (q := 1) ha hb hu hc hg hW hD h1 h2 h3
    have h' : (T ^ 2) ^ 4 ≤ (S ^ 5) ^ 4 := by rw [← nat_pow_mul, ← nat_pow_mul]; simpa using h
    exact nat_le_of_pow_le_pow (by omega) h'

/-- Flagship Theorem 6: Parametric Peak-Accounting LP Duals and Tall-Peak Spectrum Certification. -/
theorem parametric_peak_accounting_lp_duals :
    (∀ p q S D chi c b u g : Nat, 0 < b → 1 ≤ u →
        (chi * c) ^ q * b ^ (q + p) ≤ S ^ q * u ^ p →
        D * u * g ≤ S * b →
        (chi * c) ^ q * D ^ (q + p) * g ^ (q + p) ≤ S ^ (2 * q + p)) ∧
    (∀ p q S W D a b u c g : Nat, 0 < a → 0 < b → 1 ≤ u →
        a ≤ S →
        (W * c) ^ q * b ^ (q + p) ≤ S ^ q * a ^ q * u ^ p →
        D * u * g ≤ S * b →
        (W * c) ^ q * D ^ (q + p) * g ^ (q + p) ≤ S ^ (3 * q + p)) ∧
    (∀ p q S W D T a b u c g : Nat, 0 < a → 0 < b → 1 ≤ u → 1 ≤ c → 1 ≤ g →
        T ^ 2 ≤ W ^ 5 → T ^ 3 ≤ D ^ 5 → a ≤ S →
        (W * c) ^ q * b ^ (q + p) ≤ S ^ q * a ^ q * u ^ p →
        D * u * g ≤ S * b →
        T ^ (5 * q + 3 * p) ≤ S ^ (5 * (3 * q + p))) ∧
    (∀ p q S W D T a b u c g : Nat, 0 < a → 0 < b → 1 ≤ u → 1 ≤ c → 1 ≤ g →
        T ≤ W ^ 2 → T ≤ D ^ 2 → a ≤ S →
        (W * c) ^ q * b ^ (q + p) ≤ S ^ q * a ^ q * u ^ p →
        D * u * g ≤ S * b →
        T ^ (2 * q + p) ≤ S ^ (2 * (3 * q + p))) ∧
    (∀ p q : Nat, 1 ≤ p → 5 * (3 * q + p) < 3 * (5 * q + 3 * p)) ∧
    (∀ S W D T a b u c g : Nat, 0 < a → 0 < b → 1 ≤ u → 1 ≤ c → 1 ≤ g →
        T ^ 2 ≤ W ^ 5 → T ^ 3 ≤ D ^ 5 → a ≤ S → D * u * g ≤ S * b →
        ((W * c) ^ 1 * b ^ 1 ≤ S ^ 1 * a ^ 1 * u ^ 0 → T ≤ S ^ 3) ∧
        ((W * c) ^ 6 * b ^ 7 ≤ S ^ 6 * a ^ 6 * u ^ 1 → T ^ 33 ≤ S ^ 95) ∧
        ((W * c) ^ 4 * b ^ 5 ≤ S ^ 4 * a ^ 4 * u ^ 1 → T ^ 23 ≤ S ^ 65) ∧
        ((W * c) ^ 3 * b ^ 4 ≤ S ^ 3 * a ^ 3 * u ^ 1 → T ^ 9 ≤ S ^ 25) ∧
        ((W * c) ^ 2 * b ^ 3 ≤ S ^ 2 * a ^ 2 * u ^ 1 → T ^ 13 ≤ S ^ 35) ∧
        ((W * c) ^ 1 * b ^ 2 ≤ S ^ 1 * a ^ 1 * u ^ 1 → T ^ 2 ≤ S ^ 5)) ∧
    (33 * 3 > 95 ∧ 23 * 3 > 65 ∧ 9 * 3 > 25 ∧ 13 * 3 > 35 ∧ 2 * 3 > 5 ∧
     13 * 3 > 38 ∧ 9 * 3 > 26 ∧ 7 * 3 > 20 ∧ 5 * 3 > 14 ∧ 3 * 3 > 8) := by
  refine ⟨@single_seam_lp_dual, @full_ntile_lp_dual, @tall_peak_full_dual,
    @square_traj_full_dual, @tall_peak_strictly_above_one_third,
    @tall_peak_spectrum_instantiations, by decide⟩

end BoundedReversalAndFrobeniusSubexpLaws

#print axioms BoundedReversalAndFrobeniusSubexpLaws.monotone_sweep_holder_aggregation_and_absorption_law
#print axioms BoundedReversalAndFrobeniusSubexpLaws.two_tape_phase_orthogonality_and_serret_exponents
#print axioms BoundedReversalAndFrobeniusSubexpLaws.odd_cyclic_min_and_binary_carry_conservation
#print axioms BoundedReversalAndFrobeniusSubexpLaws.wrap_count_identity_and_wrap_free_run_law
#print axioms BoundedReversalAndFrobeniusSubexpLaws.totient_square_bound_block_sum_and_chebyshev_cosh
#print axioms BoundedReversalAndFrobeniusSubexpLaws.parametric_peak_accounting_lp_duals
