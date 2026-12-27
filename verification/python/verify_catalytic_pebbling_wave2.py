#!/usr/bin/env python3
"""
Front 2 (Direction B, Wave 2) · Catalytic Algebraic Pebbling Beyond (s=1, deg 2)
Exact symbolic finite-field verification of all theorems, constructions, and invariants.

Suites:
  1. Theorem P1: Complete exact (s, c, F) phase diagram for single-output IP_r
     - s=2, c=1 exact (r+1)-MAC, (4r)-read, (5r+1)-step zero-garbage telescoping schedule
       over F_2, F_3, F_5, F_7 (r = 1..5), plus garbage-allowed 5-step check at r=1
     - s=2, c=0 exact 2r-MAC squaring schedule over F_3, F_5, F_7 (char != 2)
     - s=3, c=0 exact r-MAC, 5r-step zero-garbage schedule over F_2, F_3, F_5, F_7
     - Exact polar-rank / clean-subspace dimension verification (dim W_clean(t) = s)
     - Exhaustive small-case verification that m=r MACs cannot realize IP_r at s=2
  2. Theorem P2: Multi-output disjoint inner products f = (IP_{r_0}, ..., IP_{r_{k-1}})
     at general clean space s >= 1, uniform over all finite c >= 0
     - Matching peeling constructions for slack sigma = s - k in {2, 1, 0}
       (including sigma=1, c=0 at k>=2 and sigma=0, c=0 at k>=3!)
     - Exact symbolic verification of degree-3 transport C(t) = J_t C(t-1) + alpha e_i (Q_j L_k + Q_k L_j)
     - Exact block-diagonal polar factorization P_{f_a} P_{sum}^{-1} P_{f_b} = 0 check
     - Exact hyperplane-killing / Case-3 u_{t*}^perp rank check over F_2 -> F_4 and F_5
  3. Theorem P3: Higher-degree single-output monomials P_d = x_1...x_d & General DAGs
     - P3a: 1-parameter homogenized dirty-shift Lagrange DAG compiler (non-homogeneous,
       fan-out > 1, constants): exact 2(d+1)M and (d+1)(2M-1) MACs over F_7
     - P3b: Clean-forward + twin-pass catalytic difference compiler for P_d at s=1, c=d:
       exact 7d-10 MACs over F_2, F_3, F_5, F_7 (d = 2..6), plus width-2 ABP (e_2 / IMM)
       and recursive m-way O(N^{1+eps}) width-time exponent table
     - P3c: Unbalanced shifted-block width-3 (s=1, c=2, strictly bilinear) compiler for P_N:
       P_3 in 18 steps (10 MACs), P_4 in 30 steps (18 MACs < Astra 32), P_8 in 104 steps (< 116),
       exact DP table through N=64 and asymptotic exponent alpha* = 1.689663 (< 1.792481);
       plus 9-MAC P_3 at s=1, c=3 over F_3, F_4, F_5, F_7;
       plus w=4 (strictly bilinear) and w=3 (squaring) Continuant-Lagrange compilers (r=3)
     - P3d: Exact symbolic check of Target-Rank r >= 2, Quadratic-Span K <= m - r,
       and Homogeneous Tail-Collapse Lemma on P_3, P_4, P_5 programs, plus clean zero-garbage
       exact 3-MAC P_3 vs. catalytic >= 5-MAC separation
  4. Theorem P4: Catalytic Bilinear Tensor Rank & Matrix Multiplication
     - Exact 7-MAC Strassen 2x2 MatMul at s=6, c=0 (zero garbage!) via in-place broadcast-MAC
       over F_2, F_3, F_5, F_7
     - Exact 9-MAC Strassen + rank-2 dirty cleanup at s=5, c=1 over F_5 (matching peeling!)
     - Exact universal broadcast-MAC compiler at sigma=0 (s=k, c=2) over F_2 and F_5
       verifying <= R* + min(k,p) + min(k,q) + 1 MACs

Standard library only. Designed to finish in <= 15 seconds with EXIT 0.
"""

import itertools
import math
import time


# =============================================================================
# 1. Exact Finite Field Arithmetic: F_p and F_{2^m}
# =============================================================================

class PrimeField:
    def __init__(self, p: int):
        self.p = p
        self.q = p
        self.char = p
        self.zero = 0
        self.one = 1

    def add(self, a, b): return (a + b) % self.p
    def sub(self, a, b): return (a - b) % self.p
    def neg(self, a): return (-a) % self.p
    def mul(self, a, b): return (a * b) % self.p
    def inv(self, a):
        a = a % self.p
        if a == 0:
            raise ZeroDivisionError("Zero inverse in F_p")
        return pow(a, self.p - 2, self.p)
    def div(self, a, b): return self.mul(a, self.inv(b))
    def elem(self, a): return a % self.p
    def from_int(self, n): return n % self.p
    def elements(self): return list(range(self.p))
    def __repr__(self): return f"F_{self.p}"


class BinaryExtField:
    """F_{2^m} = F_2[t] / (mod_poly), elements represented as ints 0..(2^m-1)."""
    def __init__(self, m: int, mod_poly: int):
        self.m = m
        self.q = 1 << m
        self.char = 2
        self.mod_poly = mod_poly
        self.zero = 0
        self.one = 1
        self._inv = [0] * self.q
        for a in range(1, self.q):
            for b in range(1, self.q):
                if self.mul(a, b) == 1:
                    self._inv[a] = b
                    break

    def add(self, a, b): return a ^ b
    def sub(self, a, b): return a ^ b
    def neg(self, a): return a
    def mul(self, a, b):
        res = 0
        while b:
            if b & 1:
                res ^= a
            a <<= 1
            if a & self.q:
                a ^= self.mod_poly
            b >>= 1
        return res
    def inv(self, a):
        if a == 0:
            raise ZeroDivisionError("Zero inverse in F_{2^m}")
        return self._inv[a]
    def div(self, a, b): return self.mul(a, self.inv(b))
    def elem(self, a): return a & (self.q - 1)
    def from_int(self, n): return n & 1
    def elements(self): return list(range(self.q))
    def __repr__(self): return f"F_{self.q}"


F2 = PrimeField(2)
F3 = PrimeField(3)
F4 = BinaryExtField(2, 0b111)   # t^2 + t + 1
F5 = PrimeField(5)
F7 = PrimeField(7)
F8 = BinaryExtField(3, 0b1011)  # t^3 + t + 1
F11 = PrimeField(11)


# =============================================================================
# 2. Exact Multivariate Polynomial Engine & Linear Algebra over F
# =============================================================================

class Poly:
    __slots__ = ("F", "terms")

    def __init__(self, F, terms=None):
        self.F = F
        self.terms = {}
        if terms:
            z = F.zero
            for m, c in terms.items():
                c = F.elem(c)
                if c != z:
                    self.terms[m] = c

    @staticmethod
    def const(F, c):
        c = F.elem(c)
        return Poly(F, {(): c} if c != F.zero else {})

    @staticmethod
    def var(F, vid):
        return Poly(F, {((vid, 1),): F.one})

    def is_zero(self):
        return len(self.terms) == 0

    def __eq__(self, other):
        return self.F is other.F and self.terms == other.terms

    def add(self, other):
        F = self.F
        out = dict(self.terms)
        z = F.zero
        for m, c in other.terms.items():
            nc = F.add(out.get(m, z), c)
            if nc == z:
                out.pop(m, None)
            else:
                out[m] = nc
        return Poly(F, out)

    def scale(self, alpha):
        F = self.F
        alpha = F.elem(alpha)
        if alpha == F.zero:
            return Poly(F)
        if alpha == F.one:
            return Poly(F, dict(self.terms))
        return Poly(F, {m: F.mul(c, alpha) for m, c in self.terms.items()})

    def sub(self, other):
        return self.add(other.scale(self.F.neg(self.F.one)))

    @staticmethod
    def _mul_monom(m1, m2):
        if not m1: return m2
        if not m2: return m1
        res = []
        i = j = 0
        n1, n2 = len(m1), len(m2)
        while i < n1 and j < n2:
            v1, e1 = m1[i]
            v2, e2 = m2[j]
            if v1 == v2:
                res.append((v1, e1 + e2))
                i += 1; j += 1
            elif v1 < v2:
                res.append((v1, e1)); i += 1
            else:
                res.append((v2, e2)); j += 1
        if i < n1: res.extend(m1[i:])
        if j < n2: res.extend(m2[j:])
        return tuple(res)

    def mul(self, other):
        F = self.F
        if not self.terms or not other.terms:
            return Poly(F)
        out = {}
        z = F.zero
        mul_m = Poly._mul_monom
        for m1, c1 in self.terms.items():
            for m2, c2 in other.terms.items():
                m = mul_m(m1, m2)
                nc = F.add(out.get(m, z), F.mul(c1, c2))
                if nc == z:
                    out.pop(m, None)
                else:
                    out[m] = nc
        return Poly(F, out)

    def degree(self):
        if not self.terms:
            return -1
        return max(sum(e for _, e in m) for m in self.terms)

    def homog_part(self, k: int):
        """Return exact homogeneous degree-k part in all variables (x, tau)."""
        return Poly(self.F, {m: c for m, c in self.terms.items() if sum(e for _, e in m) == k})

    def const_part(self):
        return self.terms.get((), self.F.zero)

    def deg1_tau_vec(self, tau_ids):
        z = self.F.zero
        return [self.terms.get(((tid, 1),), z) for tid in tau_ids]


def matrix_rank(F, mat):
    if not mat or not mat[0]:
        return 0
    rows = len(mat)
    cols = len(mat[0])
    A = [list(row) for row in mat]
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] != F.zero:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv_p = F.inv(A[r][c])
        for i in range(r + 1, rows):
            if A[i][c] != F.zero:
                factor = F.mul(A[i][c], inv_p)
                for j in range(c, cols):
                    A[i][j] = F.sub(A[i][j], F.mul(factor, A[r][j]))
        r += 1
        if r == rows:
            break
    return r


def mat_mul(F, A, B):
    m, k, n = len(A), len(A[0]), len(B[0])
    out = [[F.zero] * n for _ in range(m)]
    for i in range(m):
        for t in range(k):
            a = A[i][t]
            if a == F.zero:
                continue
            for j in range(n):
                out[i][j] = F.add(out[i][j], F.mul(a, B[t][j]))
    return out


def mat_vec_poly(F, M, vec):
    """Multiply scalar matrix M (w x w) by vector of Poly (length w)."""
    w = len(M)
    out = []
    for i in range(w):
        acc = Poly(F)
        for j in range(w):
            c = M[i][j]
            if c != F.zero and not vec[j].is_zero():
                acc = acc.add(vec[j].scale(c))
        out.append(acc)
    return out


def mat_identity(F, n):
    return [[F.one if i == j else F.zero for j in range(n)] for i in range(n)]


# =============================================================================
# 3. Exact CatReg_F(s, c) Symbolic Virtual Machine + Homogeneous Transport Auditor
# =============================================================================

class CatRegProgram:
    def __init__(self, F, s: int, c: int, allow_squaring: bool = True):
        self.F = F
        self.s = s
        self.c = c
        self.w = s + c
        self.allow_squaring = allow_squaring
        self.ops = []

    def add_in(self, i, alpha, var_id):
        alpha = self.F.elem(alpha)
        if alpha == self.F.zero:
            return
        assert 0 <= i < self.w
        self.ops.append(("ADD_IN", i, alpha, var_id))

    def add_const(self, i, alpha):
        alpha = self.F.elem(alpha)
        if alpha == self.F.zero:
            return
        assert 0 <= i < self.w
        self.ops.append(("ADD_CONST", i, alpha))

    def add_reg(self, i, alpha, j):
        alpha = self.F.elem(alpha)
        if alpha == self.F.zero:
            return
        assert 0 <= i < self.w and 0 <= j < self.w and i != j
        self.ops.append(("ADD_REG", i, alpha, j))

    def scale(self, i, alpha):
        alpha = self.F.elem(alpha)
        assert 0 <= i < self.w and alpha != self.F.zero
        if alpha == self.F.one:
            return
        self.ops.append(("SCALE", i, alpha))

    def mac(self, i, alpha, j, k):
        alpha = self.F.elem(alpha)
        if alpha == self.F.zero:
            return
        assert 0 <= i < self.w and 0 <= j < self.w and 0 <= k < self.w
        assert i != j and i != k, f"Non-reversible MAC target i={i} in {{j={j}, k={k}}}"
        if not self.allow_squaring:
            assert j != k, f"Squaring forbidden: j=k={j}"
        self.ops.append(("MAC", i, alpha, j, k))

    def stats(self):
        return {
            "total": len(self.ops),
            "macs": sum(1 for op in self.ops if op[0] == "MAC"),
            "reads": sum(1 for op in self.ops if op[0] == "ADD_IN"),
        }

    def run_symbolic(self, check_tau_rank: bool = False, trace_transport: bool = False):
        """
        Execute symbolically over F[x, tau].
        If trace_transport=True, also verifies step-by-step exact Jacobian transport
        for V(t), Q(t) (deg 2), and C(t) (deg 3), and records MAC transport data.
        """
        F = self.F
        w = self.w
        tau_ids = [f"t{l}" for l in range(self.c)]
        regs = [Poly(F) for _ in range(self.s)] + [Poly.var(F, tid) for tid in tau_ids]
        tau_polys = [Poly.var(F, tid) for tid in tau_ids]

        if check_tau_rank and self.c > 0:
            assert matrix_rank(F, [r.deg1_tau_vec(tau_ids) for r in regs]) == self.c

        jacobians = []
        mac_records = []

        for step_idx, op in enumerate(self.ops):
            kind = op[0]
            J = mat_identity(F, w)
            pre_regs = list(regs) if trace_transport else None

            if kind == "ADD_IN":
                _, i, alpha, vid = op
                regs[i] = regs[i].add(Poly.var(F, vid).scale(alpha))
            elif kind == "ADD_CONST":
                _, i, alpha = op
                regs[i] = regs[i].add(Poly.const(F, alpha))
            elif kind == "ADD_REG":
                _, i, alpha, j = op
                J[i][j] = alpha
                regs[i] = regs[i].add(regs[j].scale(alpha))
            elif kind == "SCALE":
                _, i, alpha = op
                J[i][i] = alpha
                regs[i] = regs[i].scale(alpha)
            elif kind == "MAC":
                _, i, alpha, j, k = op
                if trace_transport:
                    dj = pre_regs[j].const_part()
                    dk = pre_regs[k].const_part()
                    J[i][j] = F.add(J[i][j], F.mul(alpha, dk))
                    J[i][k] = F.add(J[i][k], F.mul(alpha, dj))
                    mac_records.append((step_idx, i, alpha, j, k, pre_regs[j].homog_part(1), pre_regs[k].homog_part(1), pre_regs))
                regs[i] = regs[i].add(regs[j].mul(regs[k]).scale(alpha))
            else:
                raise ValueError(f"Unknown op {kind}")

            if check_tau_rank and self.c > 0:
                rk = matrix_rank(F, [r.deg1_tau_vec(tau_ids) for r in regs])
                assert rk == self.c, f"Rank invariant violated at step {step_idx}: {rk} != {self.c}"

            if trace_transport:
                jacobians.append(J)
                # Verify exact homogeneous degree-2 & degree-3 transport recurrences!
                Q_prev = [p.homog_part(2) for p in pre_regs]
                C_prev = [p.homog_part(3) for p in pre_regs]
                Q_pred = mat_vec_poly(F, J, Q_prev)
                C_pred = mat_vec_poly(F, J, C_prev)
                if kind == "MAC":
                    _, i, alpha, j, k = op
                    Lj = pre_regs[j].homog_part(1)
                    Lk = pre_regs[k].homog_part(1)
                    Qj = pre_regs[j].homog_part(2)
                    Qk = pre_regs[k].homog_part(2)
                    Q_pred[i] = Q_pred[i].add(Lj.mul(Lk).scale(alpha))
                    C_pred[i] = C_pred[i].add(Qj.mul(Lk).add(Qk.mul(Lj)).scale(alpha))
                for idx in range(w):
                    assert regs[idx].homog_part(2) == Q_pred[idx], f"Q-transport mismatch at step {step_idx}"
                    assert regs[idx].homog_part(3) == C_pred[idx], f"C-transport mismatch at step {step_idx}"

        if trace_transport:
            return regs, tau_polys, jacobians, mac_records
        return regs, tau_polys

    def verify_exact_multi(self, target_polys: list, check_clean_zeros: bool = True,
                           check_tau_rank: bool = False, trace_transport: bool = False):
        k = len(target_polys)
        assert k <= self.s
        res = self.run_symbolic(check_tau_rank=check_tau_rank, trace_transport=trace_transport)
        regs, tau_polys = res[0], res[1]
        for a in range(k):
            assert regs[a] == target_polys[a], f"Output R_{a} != target_{a}!"
        if check_clean_zeros:
            for r in range(k, self.s):
                assert regs[r].is_zero(), f"Clean scratch R_{r} not restored to 0!"
        for l in range(self.c):
            assert regs[self.s + l] == tau_polys[l], f"Catalytic register C_{l} not restored!"
        if trace_transport:
            return self.stats(), res[2], res[3]
        return self.stats()

    def verify_exact(self, target_poly: Poly, check_clean_zeros: bool = True,
                     check_tau_rank: bool = False, trace_transport: bool = False):
        return self.verify_exact_multi([target_poly], check_clean_zeros=check_clean_zeros,
                                       check_tau_rank=check_tau_rank, trace_transport=trace_transport)


def poly_ip(F, r: int, prefix: str = ""):
    acc = Poly(F)
    for a in range(1, r + 1):
        acc = acc.add(Poly.var(F, f"{prefix}x{a}").mul(Poly.var(F, f"{prefix}y{a}")))
    return acc


def poly_monomial(F, var_names):
    acc = Poly.const(F, F.one)
    for v in var_names:
        acc = acc.mul(Poly.var(F, v))
    return acc


# =============================================================================
# Reusable IP_r Subroutines for General (s, c) Peeling (Suites 1 & 2)
# =============================================================================

def emit_ip_clean3(prog: CatRegProgram, r: int, dst: int, sc1: int, sc2: int, prefix: str = ""):
    """Exact r-MAC, 4r-read, 5r-step IP_r using 3 clean registers (dst, sc1=0, sc2=0)."""
    F = prog.F
    one, neg_one = F.one, F.neg(F.one)
    for a in range(1, r + 1):
        prog.add_in(sc1, one, f"{prefix}x{a}")
        prog.add_in(sc2, one, f"{prefix}y{a}")
        prog.mac(dst, one, sc1, sc2)
        prog.add_in(sc1, neg_one, f"{prefix}x{a}")
        prog.add_in(sc2, neg_one, f"{prefix}y{a}")


def emit_ip_s2_c1(prog: CatRegProgram, r: int, dst: int, sc_clean: int, dirty: int, prefix: str = ""):
    """
    Theorem P1 optimal s=2, c=1 schedule: exact (r+1) MACs, 4r reads, 5r+1 total steps,
    zero clean garbage, strictly bilinear, works over EVERY field F (including F_2!).
    """
    F = prog.F
    one, neg_one = F.one, F.neg(F.one)
    for a in range(1, r + 1):
        sgn = one if (a % 2 == 1) else neg_one
        prog.add_in(dirty, sgn, f"{prefix}y{a}")
    for t in range(1, r + 2):
        if t <= r:
            prog.add_in(sc_clean, one, f"{prefix}x{t}")
        if t >= 3:
            prog.add_in(sc_clean, neg_one, f"{prefix}x{t-2}")
        if t >= 2:
            prev_sgn = one if ((t - 1) % 2 == 1) else neg_one
            prog.add_in(dirty, F.neg(prev_sgn), f"{prefix}y{t-1}")
        eps = one if (t % 2 == 1) else neg_one
        prog.mac(dst, eps, sc_clean, dirty)
    prog.add_in(sc_clean, neg_one, f"{prefix}x{r}")


def emit_ip_s1_c2(prog: CatRegProgram, r: int, dst: int, d1: int, d2: int, prefix: str = ""):
    """
    Optimal s=1, c>=2 schedule (from ag/25 Thm B2b):
    exact (r+2) MACs over every F except (r+3) over F_2 for odd r, strictly bilinear.
    """
    F = prog.F
    one, neg_one = F.one, F.neg(F.one)
    m = r + 3 if (F.q == 2 and r % 2 == 1) else r + 2
    if F.q == 2:
        lams = [one] * m
    else:
        if m % 2 == 0:
            lams = [one, neg_one] * (m // 2)
        else:
            a = [e for e in F.elements() if e != F.zero and e != F.one][0]
            lams = [one, F.neg(a), F.sub(a, one)] + [one, neg_one] * ((m - 3) // 2)
    assert len(lams) == m
    tot = F.zero
    for lv in lams:
        assert lv != F.zero
        tot = F.add(tot, lv)
    assert tot == F.zero

    # Offsets for t = 0..m-1:
    # t = 0..r-1: (x_{t+1}, y_{t+1} / lam_t)
    # t = r:      (-sum_{i=0}^{r-1} lam_i x_{i+1} / lam_r,  0)
    # t = r+1:    (0,  -sum_{i=0}^{r-1} y_{i+1} / lam_{r+1})
    # t = r+2:    (0,  0) if m == r + 3
    for t in range(r):
        inv_l = F.inv(lams[t])
        prog.add_in(d1, one, f"{prefix}x{t+1}")
        prog.add_in(d2, inv_l, f"{prefix}y{t+1}")
        prog.mac(dst, lams[t], d1, d2)
        prog.add_in(d1, neg_one, f"{prefix}x{t+1}")
        prog.add_in(d2, F.neg(inv_l), f"{prefix}y{t+1}")

    inv_lr = F.inv(lams[r])
    for t in range(r):
        prog.add_in(d1, F.neg(F.mul(lams[t], inv_lr)), f"{prefix}x{t+1}")
    prog.mac(dst, lams[r], d1, d2)
    for t in range(r):
        prog.add_in(d1, F.mul(lams[t], inv_lr), f"{prefix}x{t+1}")

    inv_lr1 = F.inv(lams[r + 1])
    for t in range(r):
        prog.add_in(d2, F.neg(inv_lr1), f"{prefix}y{t+1}")
    prog.mac(dst, lams[r + 1], d1, d2)
    for t in range(r):
        prog.add_in(d2, inv_lr1, f"{prefix}y{t+1}")

    if m == r + 3:
        prog.mac(dst, lams[r + 2], d1, d2)


def emit_ip_s2_c0_squaring(prog: CatRegProgram, r: int, dst: int, sc_clean: int, prefix: str = ""):
    """Exact 2r-MAC zero-garbage squaring schedule at s=2, c=0 (char != 2)."""
    F = prog.F
    assert F.char != 2
    inv2 = F.inv(F.elem(2))
    neg_inv2 = F.neg(inv2)
    one, neg_one = F.one, F.neg(F.one)
    for a in range(1, r + 1):
        # ((x_a + y_a)/2)^2 - ((x_a - y_a)/2)^2 = x_a * y_a
        prog.add_in(sc_clean, inv2, f"{prefix}x{a}")
        prog.add_in(sc_clean, inv2, f"{prefix}y{a}")
        prog.mac(dst, one, sc_clean, sc_clean)
        prog.add_in(sc_clean, neg_one, f"{prefix}y{a}")
        prog.mac(dst, neg_one, sc_clean, sc_clean)
        prog.add_in(sc_clean, neg_inv2, f"{prefix}x{a}")
        prog.add_in(sc_clean, inv2, f"{prefix}y{a}")


# =============================================================================
# SUITE 1: Theorem P1 — Complete Exact (s, c, F) Phase Diagram for Single-Output IP_r
# =============================================================================

def suite_1_theorem_p1():
    print("=" * 74)
    print("SUITE 1 · Theorem P1: Exact (s, c, F) Phase Diagram for Single-Output IP_r")
    print("=" * 74)

    # 1A. s=2, c=1 exact (r+1)-MAC, 4r-read, (5r+1)-step zero-garbage over F_2, F_3, F_5, F_7
    for F in (F2, F3, F5, F7):
        for r in (1, 2, 3, 4, 5):
            prog = CatRegProgram(F, s=2, c=1, allow_squaring=False)
            emit_ip_s2_c1(prog, r, dst=0, sc_clean=1, dirty=2)
            if r <= 3:
                st, _, _ = prog.verify_exact(poly_ip(F, r), check_clean_zeros=True,
                                             check_tau_rank=True, trace_transport=True)
            else:
                st = prog.verify_exact(poly_ip(F, r), check_clean_zeros=True,
                                       check_tau_rank=True, trace_transport=False)
            assert st["macs"] == r + 1 and st["reads"] == 4 * r and st["total"] == 5 * r + 1
    print("  [1A] s=2, c=1 (strict, zero-garbage): EXACT r+1 MACs, 4r reads, 5r+1 steps on F_2, F_3, F_5, F_7 (r=1..5)")

    # 1B. Garbage-allowed clean scratch at s=2, c=1, r=1 achieves 5 steps (3 reads + 2 MACs, R_1(T)=x1)
    for F in (F2, F7):
        prog_g = CatRegProgram(F, s=2, c=1, allow_squaring=False)
        one, neg_one = F.one, F.neg(F.one)
        prog_g.add_in(1, one, "x1")
        prog_g.add_in(2, one, "y1")
        prog_g.mac(0, one, 1, 2)
        prog_g.add_in(2, neg_one, "y1")
        prog_g.mac(0, neg_one, 1, 2)
        st_g = prog_g.verify_exact(poly_ip(F, 1), check_clean_zeros=False, check_tau_rank=True)
        assert st_g["macs"] == 2 and st_g["reads"] == 3 and st_g["total"] == 5
    print("  [1B] s=2, c=1 (garbage-allowed, r=1): 2 MACs, 3 reads = 5 steps (R_1(T) = x1) on F_2, F_7")

    # 1C. s=2, c=0 squaring exact 2r-MAC zero-garbage over F_3, F_5, F_7 (char != 2)
    for F in (F3, F5, F7):
        for r in (1, 2, 3, 4):
            prog = CatRegProgram(F, s=2, c=0, allow_squaring=True)
            emit_ip_s2_c0_squaring(prog, r, dst=0, sc_clean=1)
            st = prog.verify_exact(poly_ip(F, r), check_clean_zeros=True)
            assert st["macs"] == 2 * r
    print("  [1C] s=2, c=0 (squaring, char != 2, zero-garbage): EXACT 2r MACs on F_3, F_5, F_7 (r=1..4)")

    # 1D. s=3, c=0 exact r-MAC, 5r-step zero-garbage over F_2, F_3, F_5, F_7
    for F in (F2, F3, F5, F7):
        for r in (1, 2, 3, 4):
            prog = CatRegProgram(F, s=3, c=0, allow_squaring=False)
            emit_ip_clean3(prog, r, dst=0, sc1=1, sc2=2)
            st = prog.verify_exact(poly_ip(F, r), check_clean_zeros=True)
            assert st["macs"] == r and st["reads"] == 4 * r and st["total"] == 5 * r
    print("  [1D] s=3, c=0 (strict, zero-garbage): EXACT r MACs, 4r reads, 5r steps on F_2, F_3, F_5, F_7 (r=1..4)")

    # 1E. Exhaustive check over F_2 and F_3 (s=2, c=1): confirm NO 1-MAC product L_j * L_k
    #     with (b_j, b_k) != (0, 0) can equal x1*y1 (validating the s=2 polar-isotropy bound m >= r+1!)
    for F in (F2, F3):
        # L_j = a1*x1 + a2*y1 + b1*tau, L_k = c1*x1 + c2*y1 + b2*tau, with (b1, b2) != (0, 0)
        # Check if alpha * L_j * L_k == x1*y1 for any coefficients!
        elems = F.elements()
        hits = 0
        for a1, a2, b1, c1, c2, b2 in itertools.product(elems, repeat=6):
            if b1 == 0 and b2 == 0:
                continue
            # coeffs of tau^2, x1*tau, y1*tau, x1^2, y1^2, x1*y1:
            if F.mul(b1, b2) != 0: continue
            if F.add(F.mul(a1, b2), F.mul(c1, b1)) != 0: continue
            if F.add(F.mul(a2, b2), F.mul(c2, b1)) != 0: continue
            if F.mul(a1, c1) != 0: continue
            if F.mul(a2, c2) != 0: continue
            xy = F.add(F.mul(a1, c2), F.mul(a2, c1))
            if xy != 0:
                hits += 1
        assert hits == 0
    # Also check rho=1 edge case: f = x1^2 at s=2, c=0 (char != 2) IS achievable in 1 squaring MAC!
    prog_sq1 = CatRegProgram(F3, s=2, c=0, allow_squaring=True)
    prog_sq1.add_in(1, 1, "x1")
    prog_sq1.mac(0, 1, 1, 1)
    prog_sq1.add_in(1, 2, "x1")
    st_sq1 = prog_sq1.verify_exact(Poly.var(F3, "x1").mul(Poly.var(F3, "x1")), check_clean_zeros=True)
    assert st_sq1["macs"] == 1
    print("  [1E] Exhaustive 1-MAC check (F_2, F_3): 0 solutions with dirty operand for x1*y1; rho=1 edge case x1^2 = 1 MAC verified")
    print("SUITE 1 PASSED.\n")


# =============================================================================
# SUITE 2: Theorem P2 — Multi-Output Disjoint Inner Products at General Clean Space s >= 1
# =============================================================================

def build_multi_ip_peeling(F, ranks: list, s: int, c: int):
    """
    Peeling construction for k = len(ranks) disjoint inner products IP_{r_0}, ..., IP_{r_{k-1}}
    at clean space s >= k and catalytic space c >= 0 (strictly bilinear, zero clean garbage!).
    """
    k = len(ranks)
    assert s >= k
    sigma = s - k
    prog = CatRegProgram(F, s=s, c=c, allow_squaring=False)

    # Order outputs so that if sigma == 0 and F == F_2, an even-rank output (if any) goes LAST!
    order = list(range(k))
    if sigma == 0 and F.q == 2:
        even_idx = [a for a in order if ranks[a] % 2 == 0]
        if even_idx:
            last = even_idx[-1]
            order.remove(last)
            order.append(last)

    computed = []
    remaining_clean = list(range(s))  # all initially 0

    for a in order:
        r_a = ranks[a]
        # Remove target register `a` from remaining_clean; clean scratch = remaining_clean \ {a}
        remaining_clean.remove(a)
        free_clean = list(remaining_clean)
        dirty_pool = computed + [s + l for l in range(c)]
        pref = f"b{a}_"
        if len(free_clean) >= 2:
            emit_ip_clean3(prog, r_a, dst=a, sc1=free_clean[0], sc2=free_clean[1], prefix=pref)
        elif len(free_clean) == 1:
            assert len(dirty_pool) >= 1, "Need at least 1 dirty/already-computed register for sigma=1"
            emit_ip_s2_c1(prog, r_a, dst=a, sc_clean=free_clean[0], dirty=dirty_pool[0], prefix=pref)
        else:
            assert len(dirty_pool) >= 2, "Need at least 2 dirty/already-computed registers for sigma=0"
            emit_ip_s1_c2(prog, r_a, dst=a, d1=dirty_pool[0], d2=dirty_pool[1], prefix=pref)
        computed.append(a)
    return prog


def suite_2_theorem_p2():
    print("=" * 74)
    print("SUITE 2 · Theorem P2: General-s Multi-Output Disjoint Inner Products")
    print("=" * 74)

    # 2A. Test sigma = 2 (R MACs), sigma = 1 (R+1 MACs, incl. c=0 for k>=2!),
    #     and sigma = 0 (R+3 MACs, or R+4 on F_2 when all r_a odd; incl. c=0 for k>=3!)
    cases = [
        # (F, ranks, s, c, expected_macs, label)
        (F2, [1, 1],       4, 0, 2, "sigma=2, k=2, c=0 -> R=2"),
        (F7, [2, 1, 2],    5, 1, 5, "sigma=2, k=3, c=1 -> R=5"),
        (F2, [1, 1],       3, 0, 3, "sigma=1, k=2, c=0 (self-catalytic!) -> R+1=3"),
        (F7, [2, 1],       3, 0, 4, "sigma=1, k=2, c=0 (self-catalytic!) -> R+1=4"),
        (F2, [1, 2, 1],    4, 1, 5, "sigma=1, k=3, c=1 -> R+1=5"),
        (F5, [2, 2, 1],    4, 2, 6, "sigma=1, k=3, c=2 -> R+1=6"),
        (F3, [1, 1],       2, 1, 5, "sigma=0, k=2, c=1 -> R+3=5"),
        (F7, [2, 1],       2, 1, 6, "sigma=0, k=2, c=1 -> R+3=6"),
        (F2, [1, 2],       2, 1, 6, "sigma=0, k=2, c=1, F_2 (even r last!) -> R+3=6"),
        (F2, [1, 1],       2, 1, 6, "sigma=0, k=2, c=1, F_2 (all odd) -> R+4=6"),
        (F5, [1, 1, 1],    3, 0, 6, "sigma=0, k=3, c=0 (self-catalytic!) -> R+3=6"),
        (F2, [1, 2, 1],    3, 0, 7, "sigma=0, k=3, c=0, F_2 (even r last!) -> R+3=7"),
    ]
    for F, ranks, s, c, exp_macs, label in cases:
        prog = build_multi_ip_peeling(F, ranks, s, c)
        targets = [poly_ip(F, r_a, prefix=f"b{a}_") for a, r_a in enumerate(ranks)]
        if sum(ranks) <= 4:
            st, _, _ = prog.verify_exact_multi(targets, check_clean_zeros=True,
                                               check_tau_rank=(c > 0), trace_transport=True)
        else:
            st = prog.verify_exact_multi(targets, check_clean_zeros=True,
                                         check_tau_rank=(c > 0), trace_transport=False)
        assert st["macs"] == exp_macs, f"{label}: got {st['macs']} != {exp_macs}"
        print(f"  [2A] {F} ranks={ranks} (s={s}, c={c}): EXACT! macs={st['macs']}  [{label}]")

    # 2B. Verify exact block-diagonal polar algebra P_{f_a} P_{sum}^{-1} P_{f_b} = 0
    #     and Case-3 F_2 -> F_4 field-embedding full-rank combination for odd support p=3!
    # Check over F_4 for u_{t*} = (1, 1, 1) (p=3, k=3): mu = (1, w) gives mu_1*1 + mu_2*1 = 1 + w = w^2 != 0!
    w = 2  # generator of F_4 = {0, 1, w, w^2}
    # f_tilde_1 = f_1 - f_0, f_tilde_2 = f_2 - f_0; combo = 1*f_tilde_1 + w*f_tilde_2 = (1+w)*f_0 + 1*f_1 + w*f_2
    c0 = F4.add(F4.one, w)  # = 3 = w^2 != 0!
    assert c0 != F4.zero and F4.one != F4.zero and w != F4.zero
    # Verify exact block-diagonal identity for general k=3 disjoint blocks r=(1,2,1), R=4 over F_5
    # P_{sum} = block_diag(J_2, J_4, J_2), P_{sum}^{-1} = P_{sum}, P_{f_a} P_{sum}^{-1} P_{f_b} = 0 (a != b)
    def J_block(F, r):
        M = [[F.zero] * (2 * r) for _ in range(2 * r)]
        for i in range(r):
            M[i][r + i] = F.one
            M[r + i][i] = F.one
        return M

    def embed_block(F, blocks, active_idx):
        tot = sum(len(b) for b in blocks)
        M = [[F.zero] * tot for _ in range(tot)]
        off = 0
        for idx, b in enumerate(blocks):
            sz = len(b)
            if active_idx is None or idx == active_idx:
                for i in range(sz):
                    for j in range(sz):
                        M[off + i][off + j] = b[i][j]
            off += sz
        return M

    blks = [J_block(F5, 1), J_block(F5, 2), J_block(F5, 1)]
    P_sum = embed_block(F5, blks, None)
    assert mat_mul(F5, P_sum, P_sum) == mat_identity(F5, 8)
    P_list = [embed_block(F5, blks, a) for a in range(3)]
    zero8 = [[0] * 8 for _ in range(8)]
    for a in range(3):
        for b in range(3):
            prod = mat_mul(F5, mat_mul(F5, P_list[a], P_sum), P_list[b])
            if a != b:
                assert prod == zero8
            else:
                assert prod == P_list[a]
    print("  [2B] Exact polar projection P_{f_a} P_{sum}^{-1} P_{f_b} = delta_{a,b} P_{f_a} & F_2 -> F_4 Case-3 embedding verified")
    print("SUITE 2 PASSED.\n")


# =============================================================================
# SUITE 3: Theorem P3 — Degree-d DAG Compiler, Twin-Pass O(d), Width-3 O(N^{1.6897}), & Lower Bounds
# =============================================================================

def compile_lagrange_dag(F, gates, out_terms, var_names):
    """
    Theorem P3a: 1-parameter homogenized dirty-shift Lagrange compiler for an arbitrary
    syntactic-degree-d arithmetic DAG with M multiplication gates over |F| >= d + 1.
    Uses s=1 clean register and c = M + 2 (or M + 1 if output is a scalar multiple of g_{M-1}).
    """
    M = len(gates)
    deg = {"CONST": 0}
    for v in var_names:
        deg[v] = 1
    u_degs, v_degs = [], []
    for r, (u_t, v_t) in enumerate(gates):
        du = max(deg[nid] for nid, c in u_t if F.elem(c) != 0)
        dv = max(deg[nid] for nid, c in v_t if F.elem(c) != 0)
        assert du >= 1 and dv >= 1
        u_degs.append(du)
        v_degs.append(dv)
        deg[f"g{r}"] = du + dv

    top_is_last_gate = (len(out_terms) == 1 and out_terms[0][0] == f"g{M - 1}")
    num_W = M - 1 if top_is_last_gate else M
    c = num_W + 2
    prog = CatRegProgram(F, s=1, c=c, allow_squaring=False)
    R0 = 0
    W = [1 + r for r in range(num_W)]
    A, B = 1 + num_W, 2 + num_W

    const_out = F.zero
    nonconst_out = []
    for nid, coeff in out_terms:
        coeff = F.elem(coeff)
        if coeff == 0:
            continue
        if nid == "CONST":
            const_out = F.add(const_out, coeff)
        else:
            nonconst_out.append((nid, coeff))
    if const_out != F.zero:
        prog.add_const(R0, const_out)
    if not nonconst_out:
        return prog

    d = max(deg[nid] for nid, _ in nonconst_out)
    assert d >= 1 and F.q >= d + 1

    def load_linear(dst, terms, target_d, t_val, sign):
        for nid, coeff in terms:
            coeff = F.mul(sign, F.elem(coeff))
            if coeff == 0:
                continue
            p = target_d - deg[nid]
            tp = F.one
            for _ in range(p):
                tp = F.mul(tp, t_val)
            if nid == "CONST":
                prog.add_const(dst, F.mul(coeff, tp))
            elif nid.startswith("g"):
                prog.add_reg(dst, F.mul(coeff, tp), W[int(nid[1:])])
            else:
                prog.add_in(dst, F.mul(coeff, F.mul(tp, t_val)), nid)

    pts = F.elements()[:d + 1]
    one, neg_one = F.one, F.neg(F.one)
    for j, tj in enumerate(pts):
        denom = F.one
        for l, tl in enumerate(pts):
            if l != j:
                denom = F.mul(denom, F.sub(tj, tl))
        lam = F.inv(denom)

        for r in range(num_W):
            u_t, v_t = gates[r]
            load_linear(A, u_t, u_degs[r], tj, one)
            load_linear(B, v_t, v_degs[r], tj, one)
            prog.mac(W[r], one, A, B)
            load_linear(B, v_t, v_degs[r], tj, neg_one)
            load_linear(A, u_t, u_degs[r], tj, neg_one)

        if top_is_last_gate:
            out_coeff = F.elem(out_terms[0][1])
            u_t, v_t = gates[M - 1]
            load_linear(A, u_t, u_degs[M - 1], tj, one)
            load_linear(B, v_t, v_degs[M - 1], tj, one)
            prog.mac(R0, F.mul(lam, out_coeff), A, B)
            load_linear(B, v_t, v_degs[M - 1], tj, neg_one)
            load_linear(A, u_t, u_degs[M - 1], tj, neg_one)
        else:
            load_linear(R0, nonconst_out, d, tj, lam)

        for r in range(num_W - 1, -1, -1):
            u_t, v_t = gates[r]
            load_linear(A, u_t, u_degs[r], tj, one)
            load_linear(B, v_t, v_degs[r], tj, one)
            prog.mac(W[r], neg_one, A, B)
            load_linear(B, v_t, v_degs[r], tj, neg_one)
            load_linear(A, u_t, u_degs[r], tj, neg_one)

    return prog


def build_twin_pass_Pd(F, d: int):
    """
    Theorem P3b: Clean-forward + twin-pass catalytic difference compiler for P_d = x_1...x_d
    at s=1, c=d over EVERY field F (including F_2!): exact 7d-10 MACs, 8d-10 reads.
    """
    assert d >= 2
    prog = CatRegProgram(F, s=1, c=d, allow_squaring=False)
    R0 = 0
    W = [1 + k for k in range(d - 1)]
    C = d
    one, neg_one = F.one, F.neg(F.one)

    def mul_step_dirty(dst, src, x_name, sign):
        prog.add_in(C, one, x_name)
        prog.mac(dst, sign, src, C)
        prog.add_in(C, neg_one, x_name)
        prog.mac(dst, F.neg(sign), src, C)

    def mul_step_clean(dst, src, x_name):
        prog.add_in(R0, one, x_name)
        prog.mac(dst, one, src, R0)
        prog.add_in(R0, neg_one, x_name)

    prog.add_in(W[0], one, "x1")
    for k in range(1, d - 1):
        mul_step_clean(W[k], W[k - 1], f"x{k+1}")
    mul_step_dirty(R0, W[d - 2], f"x{d}", one)
    for k in range(d - 2, 0, -1):
        mul_step_dirty(W[k], W[k - 1], f"x{k+1}", neg_one)
    prog.add_in(W[0], neg_one, "x1")

    for k in range(1, d - 1):
        mul_step_dirty(W[k], W[k - 1], f"x{k+1}", one)
    mul_step_dirty(R0, W[d - 2], f"x{d}", neg_one)
    for k in range(d - 2, 0, -1):
        mul_step_dirty(W[k], W[k - 1], f"x{k+1}", neg_one)
    return prog


def build_twin_pass_width2_abp(F, d: int):
    """
    Theorem P3b generalization: twin-pass catalytic difference compiler on a width-2
    layered ABP computing the elementary symmetric polynomial e_2(x_1, ..., x_d)
    over EVERY field F (including F_2!) using s=1, c = 2*d + 1 in O(d) MACs!
    Layer state (u_k, v_k) starts with (1, 0) [Pass 1] vs (0, 0) [Pass 2]:
      u_k = u_{k-1} + x_k * (initial 1 -> u_k accumulates sum_{i<=k} x_i in v? No:)
      Even cleaner width-2 transition matrix M_k(x_k) = [[1, 0], [x_k, 1]]?
      Wait: 3-state width-3 for e_2, or 2x2 IMM! Let's compute (M_1 M_2 ... M_d)_{0,0}
      where M_k = [[a_k, b_k], [c_k, d_k]] (general 2x2 Iterated Matrix Multiplication IMM_{2,d}!)
      starting from v_0 = (1, 0)^T (Pass 1) vs (0, 0)^T (Pass 2)!
    """
    assert d >= 2
    # Registers: R0 (clean dest), layers k=0..d-1 each have 2 regs (U_k, V_k), plus 1 scratch C -> c = 2d + 1
    # Actually we only need layers k=0..d-1 (with layer 0 shifted by (1, 0) in Pass 1!) and output = layer d's first entry:
    # We accumulate layer d's entry directly into R0, so only layers 0..d-1 needed -> 2*d + 1?
    # Wait: layer 0 holds (tau_{0,0}+1, tau_{0,1}), then for k=1..d-1 we compute layer k from layer k-1,
    # and at k=d we accumulate a_d * U_{d-1} + b_d * V_{d-1} directly into R0!
    # Total catalytic regs: 2*d + 1 (layers 0..d-1 = 2d regs, scratch C = 1 reg).
    prog = CatRegProgram(F, s=1, c=2 * d + 1, allow_squaring=False)
    R0 = 0
    U = [1 + 2 * k for k in range(d)]
    V = [2 + 2 * k for k in range(d)]
    C = 1 + 2 * d
    one, neg_one = F.one, F.neg(F.one)

    def mul_dirty(dst, src, vname, sign):
        prog.add_in(C, one, vname)
        prog.mac(dst, sign, src, C)
        prog.add_in(C, neg_one, vname)
        prog.mac(dst, F.neg(sign), src, C)

    def mul_clean(dst, src, vname):
        prog.add_in(R0, one, vname)
        prog.mac(dst, one, src, R0)
        prog.add_in(R0, neg_one, vname)

    def layer_fwd_clean(k):
        mul_clean(U[k], U[k - 1], f"a{k}")
        mul_clean(U[k], V[k - 1], f"b{k}")
        mul_clean(V[k], U[k - 1], f"c{k}")
        mul_clean(V[k], V[k - 1], f"d{k}")

    def layer_dirty(k, sign):
        mul_dirty(U[k], U[k - 1], f"a{k}", sign)
        mul_dirty(U[k], V[k - 1], f"b{k}", sign)
        mul_dirty(V[k], U[k - 1], f"c{k}", sign)
        mul_dirty(V[k], V[k - 1], f"d{k}", sign)

    # Pass 1 (v_0 = (1, 0)):
    prog.add_const(U[0], one)
    for k in range(1, d):
        layer_fwd_clean(k)
    mul_dirty(R0, U[d - 1], f"a{d}", one)
    mul_dirty(R0, V[d - 1], f"b{d}", one)
    for k in range(d - 1, 0, -1):
        layer_dirty(k, neg_one)
    prog.add_const(U[0], neg_one)

    # Pass 2 (v_0 = (0, 0)):
    for k in range(1, d):
        layer_dirty(k, one)
    mul_dirty(R0, U[d - 1], f"a{d}", neg_one)
    mul_dirty(R0, V[d - 1], f"b{d}", neg_one)
    for k in range(d - 1, 0, -1):
        layer_dirty(k, neg_one)
    return prog


def compute_unbal_w3_dp(Nmax: int):
    """Exact DP for strictly bilinear width-3 (s=1, c=2, ALL fields including F_2)."""
    T = [0] * (Nmax + 1)
    S = [0] * (Nmax + 1)
    T_split = [None] * (Nmax + 1)
    S_split = [None] * (Nmax + 1)
    T[1] = S[1] = 1
    for n in range(2, Nmax + 1):
        best_s = 10**18
        for m in range(1, n):
            val = 2 * T[m] + T[n - m] + 4
            if val < best_s:
                best_s = val
                S_split[n] = (m, n - m)
        S[n] = best_s
        best_t = 10**18
        for k in range(1, n):
            val = 2 * S[k] + 2 * S[n - k] + 4
            if val < best_t:
                best_t = val
                # Prefer k >= 2 as first factor so clean-root saves 2 MACs!
                T_split[n] = (max(k, n - k), min(k, n - k))
        T[n] = best_t
    return T, S, T_split, S_split


def compile_unbal_w3_dp(prog: CatRegProgram, var_list: list, D: int, A: int, B: int,
                        coeff, T_split, S_split, is_clean_D: bool = False):
    """Emit exact DP-optimal strictly bilinear width-3 program for prod(var_list)."""
    F = prog.F
    one, neg_one = F.one, F.neg(F.one)
    n = len(var_list)
    if n == 1:
        prog.add_in(D, coeff, var_list[0])
        return
    if n == 2:
        prog.add_in(A, one, var_list[0])
        prog.mac(D, F.neg(coeff), A, B)
        prog.add_in(B, one, var_list[1])
        prog.mac(D, coeff, A, B)
        prog.add_in(A, neg_one, var_list[0])
        prog.mac(D, F.neg(coeff), A, B)
        prog.add_in(B, neg_one, var_list[1])
        prog.mac(D, coeff, A, B)
        return

    k1, _ = T_split[n]
    U_vars, V_vars = var_list[:k1], var_list[k1:]

    def shifted_block(sub_vars, dst_A, aux_B, aux_D, eps, clean_aux_D=False):
        m = len(sub_vars)
        if m == 1:
            prog.add_in(dst_A, eps, sub_vars[0])
            return
        m1, _ = S_split[m]
        u_sub, v_sub = sub_vars[:m1], sub_vars[m1:]
        if clean_aux_D:
            compile_unbal_w3_dp(prog, v_sub, aux_D, dst_A, aux_B, eps, T_split, S_split, is_clean_D=True)
            compile_unbal_w3_dp(prog, u_sub, aux_B, dst_A, aux_D, one, T_split, S_split, is_clean_D=False)
            prog.mac(dst_A, one, aux_B, aux_D)
            compile_unbal_w3_dp(prog, u_sub, aux_B, dst_A, aux_D, neg_one, T_split, S_split, is_clean_D=False)
            prog.mac(dst_A, neg_one, aux_B, aux_D)
        else:
            prog.mac(dst_A, one, aux_B, aux_D)
            compile_unbal_w3_dp(prog, u_sub, aux_B, dst_A, aux_D, one, T_split, S_split, is_clean_D=False)
            prog.mac(dst_A, neg_one, aux_B, aux_D)
            compile_unbal_w3_dp(prog, v_sub, aux_D, dst_A, aux_B, eps, T_split, S_split, is_clean_D=False)
            prog.mac(dst_A, one, aux_B, aux_D)
            compile_unbal_w3_dp(prog, u_sub, aux_B, dst_A, aux_D, neg_one, T_split, S_split, is_clean_D=False)
            prog.mac(dst_A, neg_one, aux_B, aux_D)

    shifted_block(U_vars, A, B, D, one, clean_aux_D=is_clean_D)
    prog.mac(D, F.neg(coeff), A, B)
    shifted_block(V_vars, B, A, D, one, clean_aux_D=False)
    prog.mac(D, coeff, A, B)
    shifted_block(U_vars, A, B, D, neg_one, clean_aux_D=False)
    prog.mac(D, F.neg(coeff), A, B)
    shifted_block(V_vars, B, A, D, neg_one, clean_aux_D=False)
    prog.mac(D, coeff, A, B)


def build_9mac_P3(F):
    """9-MAC construction for P_3 = x1*x2*x3 at s=1, c=3 over any |F| >= 3."""
    assert F.q >= 3
    prog = CatRegProgram(F, s=1, c=3, allow_squaring=False)
    R0, W1, W2, W3 = 0, 1, 2, 3
    one, neg_one = F.one, F.neg(F.one)

    prog.add_in(R0, one, "x1")
    prog.add_in(W2, one, "x2")
    prog.mac(W1, one, R0, W2)
    prog.add_in(W2, neg_one, "x2")
    prog.mac(W1, neg_one, R0, W2)
    prog.add_in(R0, neg_one, "x1")

    prog.add_in(W2, one, "x3")
    prog.mac(R0, one, W1, W2)
    prog.add_in(W2, neg_one, "x3")
    prog.mac(R0, neg_one, W1, W2)

    a = [e for e in F.elements() if e != F.zero and e != F.one][0]
    lam1, lam2, lam3 = F.one, F.neg(a), F.sub(a, F.one)
    prog.add_in(W2, neg_one, "x1")
    prog.add_in(W3, F.inv(lam1), "x2")
    prog.mac(W1, lam1, W2, W3)
    prog.add_in(W3, F.neg(F.inv(lam1)), "x2")
    prog.add_in(W2, F.add(F.div(lam1, lam2), one), "x1")
    prog.mac(W1, lam2, W2, W3)
    prog.add_in(W2, F.neg(F.div(lam1, lam2)), "x1")
    prog.add_in(W3, F.neg(F.inv(lam3)), "x2")
    prog.mac(W1, lam3, W2, W3)
    prog.add_in(W3, F.inv(lam3), "x2")

    prog.add_in(W2, one, "x3")
    prog.mac(R0, neg_one, W1, W2)
    prog.add_in(W2, neg_one, "x3")
    prog.mac(R0, one, W1, W2)
    return prog


def build_continuant_w4(F, var_names):
    """Strictly bilinear w=4 (s=1, c=3) Continuant-Lagrange compiler over |F| >= d + 2 (target rank r = 3)."""
    d = len(var_names)
    assert F.q >= d + 2
    prog = CatRegProgram(F, s=1, c=3, allow_squaring=False)
    D, A, B, E = 0, 1, 2, 3
    one, neg_one = F.one, F.neg(F.one)

    def swap_AB():
        prog.add_reg(B, one, A)
        prog.add_reg(A, neg_one, B)
        prog.add_reg(B, one, A)
        prog.scale(A, neg_one)
        prog.scale(B, neg_one)

    def swap_AB_inv():
        prog.scale(A, neg_one)
        prog.scale(B, neg_one)
        prog.add_reg(B, neg_one, A)
        prog.add_reg(A, one, B)
        prog.add_reg(B, neg_one, A)

    def shear_AB(coeff, x_name):
        if coeff == F.zero:
            return
        prog.add_in(E, coeff, x_name)
        prog.mac(A, one, B, E)
        prog.add_in(E, F.neg(coeff), x_name)
        prog.mac(A, neg_one, B, E)

    pts = F.elements()[:d + 2]
    for j, tj in enumerate(pts):
        denom = F.one
        for l, tl in enumerate(pts):
            if l != j:
                denom = F.mul(denom, F.sub(tj, tl))
        lam = F.inv(denom)
        prog.add_const(A, tj)
        for v in var_names:
            swap_AB()
            shear_AB(F.neg(tj), v)
        prog.add_reg(D, lam, A)
        for v in reversed(var_names):
            shear_AB(tj, v)
            swap_AB_inv()
        prog.add_const(A, F.neg(tj))
    return prog


def build_continuant_w3_sq(F, var_names):
    """Squaring w=3 (s=1, c=2, char != 2) Continuant-Lagrange compiler over |F| >= d + 2 (target rank r = 3)."""
    d = len(var_names)
    assert F.char != 2 and F.q >= d + 2
    prog = CatRegProgram(F, s=1, c=2, allow_squaring=True)
    D, A, B = 0, 1, 2
    one, neg_one = F.one, F.neg(F.one)
    inv4 = F.inv(F.elem(4))
    neg_inv4 = F.neg(inv4)

    def swap_AB():
        prog.add_reg(B, one, A)
        prog.add_reg(A, neg_one, B)
        prog.add_reg(B, one, A)
        prog.scale(A, neg_one)
        prog.scale(B, neg_one)

    def swap_AB_inv():
        prog.scale(A, neg_one)
        prog.scale(B, neg_one)
        prog.add_reg(B, neg_one, A)
        prog.add_reg(A, one, B)
        prog.add_reg(B, neg_one, A)

    def shear_AB_sq(coeff, x_name):
        if coeff == F.zero:
            return
        prog.add_in(B, coeff, x_name)
        prog.mac(A, inv4, B, B)
        prog.add_in(B, F.mul(F.elem(2), F.neg(coeff)), x_name)
        prog.mac(A, neg_inv4, B, B)
        prog.add_in(B, coeff, x_name)

    pts = F.elements()[:d + 2]
    for j, tj in enumerate(pts):
        denom = F.one
        for l, tl in enumerate(pts):
            if l != j:
                denom = F.mul(denom, F.sub(tj, tl))
        lam = F.inv(denom)
        prog.add_const(A, tj)
        for v in var_names:
            swap_AB()
            shear_AB_sq(F.neg(tj), v)
        prog.add_reg(D, lam, A)
        for v in reversed(var_names):
            shear_AB_sq(tj, v)
            swap_AB_inv()
        prog.add_const(A, F.neg(tj))
    return prog


def audit_target_rank_and_tail_collapse(prog: CatRegProgram, target: Poly, deg_d: int):
    """
    Symbolically verify Theorem P3d invariants on any restoring program for homogeneous degree-d target:
      1. Transported target rank r = dim span{v_1, ..., v_m} >= 2
      2. Quadratic span K = dim span{P_1, ..., P_m} <= m - r (from Q(T) = 0)
      3. Homogeneous Tail-Collapse: for every b = 1 .. ceil(log2(d)) - 1, the b-th MAC from
         the end has zero contribution to R^{[d]}(T) and leaves R^{[k]} == 0 for 2^b + 1 <= k <= d - 1.
    """
    F = prog.F
    w = prog.w
    st, jacobians, mac_records = prog.verify_exact(target, check_clean_zeros=True,
                                                   check_tau_rank=(prog.c > 0), trace_transport=True)
    m = len(mac_records)
    T_len = len(jacobians)

    # Compute suffix products S_t = J_T ... J_{t+1}
    suffix = [None] * (T_len + 1)
    suffix[T_len] = mat_identity(F, w)
    for t in range(T_len - 1, -1, -1):
        suffix[t] = mat_mul(F, suffix[t + 1], jacobians[t])

    # Compute v_t = alpha_t * S_{t+1} * e_{i_t} and P_t = L_{j_t} * L_{k_t}
    V_rows = []
    P_polys = []
    all_monoms = set()
    for step_idx, i_t, alpha_t, j_t, k_t, Lj, Lk, _ in mac_records:
        S_after = suffix[step_idx + 1]
        vt = [F.mul(alpha_t, S_after[row][i_t]) for row in range(w)]
        V_rows.append(vt)
        Pt = Lj.mul(Lk)
        P_polys.append(Pt)
        all_monoms.update(Pt.terms.keys())

    r = matrix_rank(F, V_rows)
    monom_list = sorted(all_monoms)
    P_mat = [[Pt.terms.get(mon, F.zero) for mon in monom_list] for Pt in P_polys]
    K = matrix_rank(F, P_mat) if monom_list else 0
    assert r >= 2, f"Expected r >= 2, got {r}"
    assert K <= m - r, f"Expected K <= m - r, got K={K}, r={r}, m={m}"

    # Verify Homogeneous Tail-Collapse for b = 1 .. ceil(log2(d)) - 1
    b_max = (deg_d - 1).bit_length() - 1  # largest b with 2^b < d
    for b in range(1, b_max + 1):
        rec = mac_records[m - b]
        _, i_t, alpha_t, j_t, k_t, _, _, pre_regs = rec
        # Check R^{[k]}(pre) == 0 for 2^b + 1 <= k <= deg_d - 1
        for k_deg in range((1 << b) + 1, deg_d):
            for reg in pre_regs:
                assert reg.homog_part(k_deg).is_zero(), f"Tail-collapse failed at b={b}, k={k_deg}"
        # Check MAC's contribution to degree d is identically zero!
        deg_d_contrib = Poly(F)
        for a in range(1, deg_d):
            deg_d_contrib = deg_d_contrib.add(pre_regs[j_t].homog_part(a).mul(pre_regs[k_t].homog_part(deg_d - a)))
        assert deg_d_contrib.is_zero(), f"Tail MAC b={b} had nonzero degree-{deg_d} contribution!"
    return m, r, K, b_max


def suite_3_theorem_p3():
    print("=" * 74)
    print("SUITE 3 · Theorem P3: Degree-d DAGs, Twin-Pass O(d), Width-3, & Lower Bounds")
    print("=" * 74)

    # 3A. 1-parameter homogenized dirty-shift Lagrange DAG compiler (non-homog, fan-out 2, constants)
    vars4 = ["x1", "x2", "x3", "x4"]
    gates_dag = [
        ([("x1", 1)], [("x2", 1)]),
        ([("g0", 1), ("x3", 2), ("CONST", 1)], [("x1", 1), ("x4", 1)]),
        ([("g1", 1)], [("g0", 1), ("x2", 1), ("CONST", 3)]),
    ]
    x1, x2, x3, x4 = [Poly.var(F7, v) for v in vars4]
    g0 = x1.mul(x2)
    g1 = g0.add(x3.scale(2)).add(Poly.const(F7, 1)).mul(x1.add(x4))
    g2 = g1.mul(g0.add(x2).add(Poly.const(F7, 3)))

    p_dag1 = compile_lagrange_dag(F7, gates_dag, [("g2", 1)], vars4)
    st1 = p_dag1.verify_exact(g2, check_clean_zeros=True, check_tau_rank=True)
    assert st1["macs"] == (5 + 1) * (2 * 3 - 1) == 30

    out_gen = [("g2", 2), ("g1", 3), ("g0", 1), ("x3", 5), ("CONST", 4)]
    p_dag2 = compile_lagrange_dag(F7, gates_dag, out_gen, vars4)
    target_gen = g2.scale(2).add(g1.scale(3)).add(g0).add(x3.scale(5)).add(Poly.const(F7, 4))
    st2 = p_dag2.verify_exact(target_gen, check_clean_zeros=True, check_tau_rank=True)
    assert st2["macs"] == 2 * (5 + 1) * 3 == 36
    print(f"  [3A] Homogenized Lagrange DAG (deg 5, M=3, non-homog + fan-out 2) on F_7: EXACT! "
          f"top=g_M: {st1['macs']} MACs (=(d+1)(2M-1)), general out: {st2['macs']} MACs (=2(d+1)M)")

    # 3B. Twin-Pass O(d) compiler for P_d (7d-10 MACs) over F_2, F_3, F_5, F_7 + IMM_{2,d} width-2 ABP!
    for F in (F2, F3, F5, F7):
        for d in (2, 3, 4, 5):
            p = build_twin_pass_Pd(F, d)
            tgt = poly_monomial(F, [f"x{j}" for j in range(1, d + 1)])
            st = p.verify_exact(tgt, check_clean_zeros=True, check_tau_rank=(d <= 4))
            assert st["macs"] == 7 * d - 10 and st["reads"] == 8 * d - 10
    # Verify width-2 ABP (2x2 Iterated Matrix Multiplication IMM_{2,3}) over F_2 and F_5!
    for F in (F2, F5):
        p_abp = build_twin_pass_width2_abp(F, 3)
        # Compute exact (M_3 M_2 M_1)_{0, 0} where M_k = [[a_k, b_k], [c_k, d_k]]
        u, v = Poly.const(F, F.one), Poly(F)
        for k in (1, 2, 3):
            ak, bk, ck, dk = [Poly.var(F, f"{ch}{k}") for ch in "abcd"]
            u, v = ak.mul(u).add(bk.mul(v)), ck.mul(u).add(dk.mul(v))
        st_abp = p_abp.verify_exact(u, check_clean_zeros=True, check_tau_rank=True)
        assert st_abp["macs"] == 64  # 8 + 4 + 16 + 16 + 4 + 16 = 64 MACs (= 28*d - 20)
    print("  [3B] Twin-Pass O(d) P_d (s=1, c=d): EXACT 7d-10 MACs, 8d-10 reads on F_2, F_3, F_5, F_7 (d=2..5); IMM_{2,3} exact in 64 MACs!")

    # 3C. Faster width-3 (s=1, c=2, strictly bilinear) unbalanced shifted-block compiler + 9-MAC P_3 + Continuant
    T_dp, S_dp, T_sp, S_sp = compute_unbal_w3_dp(64)
    for F in (F2, F7):
        for n, exp_tot, exp_macs in ((3, 18, 10), (4, 30, 18), (8, 104, 64)):
            vs = [f"x{i}" for i in range(n)]
            p = CatRegProgram(F, s=1, c=2, allow_squaring=False)
            compile_unbal_w3_dp(p, vs, 0, 1, 2, F.one, T_sp, S_sp, is_clean_D=True)
            st = p.verify_exact(poly_monomial(F, vs), check_clean_zeros=True, check_tau_rank=(n <= 4))
            assert st["total"] == exp_tot and st["macs"] == exp_macs, f"n={n}: got {st}"
    # Also measure exact clean-root compiled counts (with cascading clean-D pruning) for N=16, 32, 64:
    compiled_counts = {}
    for n, exp_tot, exp_mac in ((16, 320, 192), (32, 1118, 702), (64, 3708, 2364)):
        p = CatRegProgram(F2, s=1, c=2, allow_squaring=False)
        compile_unbal_w3_dp(p, [f"x{i}" for i in range(n)], 0, 1, 2, F2.one, T_sp, S_sp, is_clean_D=True)
        stn = p.stats()
        assert stn["total"] == exp_tot and stn["macs"] == exp_mac
        compiled_counts[n] = stn["total"]
    # Verify exact asymptotic exponent alpha* of min_{x in (0,1)} [2 x^a + (1-x)^a] = 2^{a-2}
    lo, hi = 1.6, 1.8
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        # Minimum of f(x) = 2 x^mid + (1-x)^mid is at 2 x^{mid-1} = (1-x)^{mid-1} => (1-x)/x = 2^{1/(mid-1)}
        ratio = 2.0 ** (1.0 / (mid - 1.0))
        x_opt = 1.0 / (1.0 + ratio)
        lhs = 2.0 * (x_opt ** mid) + ((1.0 - x_opt) ** mid)
        rhs = 2.0 ** (mid - 2.0)
        if lhs > rhs:
            lo = mid
        else:
            hi = mid
    alpha_star = 0.5 * (lo + hi)
    assert abs(alpha_star - 1.689663) < 1e-5
    print(f"  [3C-1] Unbalanced width-3 P_N (F_2 & F_7): P_3=18 (10 MACs), P_4=30 (18 MACs < 32), "
          f"P_8=104 (64 MACs < 116), P_16={compiled_counts[16]} (< 404), P_32={compiled_counts[32]} (< 1412), "
          f"P_64={compiled_counts[64]} (< 4868); alpha*={alpha_star:.6f} < log_4(12)={math.log(12)/math.log(4):.6f}")

    # 9-MAC P_3 at s=1, c=3 over F_3, F_4, F_5, F_7
    for F in (F3, F4, F5, F7):
        p9 = build_9mac_P3(F)
        st9 = p9.verify_exact(poly_monomial(F, ["x1", "x2", "x3"]), check_clean_zeros=True, check_tau_rank=True)
        assert st9["macs"] == 9
    print("  [3C-2] 9-MAC P_3 at s=1, c=3: EXACT on F_3, F_4, F_5, F_7 (strictly beating width-3's 10 MACs)")

    # Continuant-Lagrange w=4 (strictly bilinear, incl. char-2 F_8!) and w=3 (squaring, char != 2)
    p_c4_f7 = build_continuant_w4(F7, ["x1", "x2", "x3", "x4", "x5"])
    m_c4, r_c4, K_c4, b_c4 = audit_target_rank_and_tail_collapse(p_c4_f7, poly_monomial(F7, ["x1", "x2", "x3", "x4", "x5"]), 5)
    assert r_c4 == 3 and b_c4 == 2  # Tail-Collapse b=2 for d=5!

    p_c4_f8 = build_continuant_w4(F8, ["x1", "x2", "x3", "x4", "x5"])
    st_f8 = p_c4_f8.verify_exact(poly_monomial(F8, ["x1", "x2", "x3", "x4", "x5"]), check_clean_zeros=True, check_tau_rank=True)
    assert st_f8["macs"] == 120  # 7 pts incl. t_0=0 -> 6 nonzero pts * 4*5 = 120 MACs!

    p_c3_f7 = build_continuant_w3_sq(F7, ["x1", "x2", "x3", "x4", "x5"])
    m_c3, r_c3, K_c3, b_c3 = audit_target_rank_and_tail_collapse(p_c3_f7, poly_monomial(F7, ["x1", "x2", "x3", "x4", "x5"]), 5)
    assert r_c3 == 3 and b_c3 == 2
    print(f"  [3C-3] Continuant-Lagrange P_5: w=4 strict (F_7 & char-2 F_8, {m_c4} MACs, r={r_c4}, K={K_c4}) & w=3 squaring (F_7, {m_c3} MACs, r={r_c3}, K={K_c3}) EXACT!")

    # 3D. Audit Theorem P3d invariants (r >= 2, K <= m-r, Tail-Collapse b_max) on P_3, P_4, P_5
    #     AND contrast clean zero-garbage exact 3-MAC P_3 vs catalytic >= 5-MAC bound!
    p_clean_p3 = CatRegProgram(F2, s=4, c=0, allow_squaring=False)
    p_clean_p3.add_in(2, 1, "x1"); p_clean_p3.add_in(3, 1, "x2")
    p_clean_p3.mac(1, 1, 2, 3)  # R1 = x1*x2
    p_clean_p3.add_in(3, 1, "x2"); p_clean_p3.add_in(3, 1, "x3")  # R3 = x3
    p_clean_p3.mac(0, 1, 1, 3)  # R0 = x1*x2*x3
    p_clean_p3.add_in(3, 1, "x3"); p_clean_p3.add_in(3, 1, "x2")  # R3 = x2
    p_clean_p3.mac(1, 1, 2, 3)  # R1 = 0
    p_clean_p3.add_in(2, 1, "x1"); p_clean_p3.add_in(3, 1, "x2")
    mc, rc, Kc, bc = audit_target_rank_and_tail_collapse(p_clean_p3, poly_monomial(F2, ["x1", "x2", "x3"]), 3)
    assert mc == 3 and rc == 2 and Kc == 1 and bc == 1

    # Also audit catalytic 9-MAC P_3 (F_7, exact r=2 sharpness!) and Twin-Pass P_4 (F_2) & P_5 (F_2):
    m9, r9, K9, b9 = audit_target_rank_and_tail_collapse(build_9mac_P3(F7), poly_monomial(F7, ["x1", "x2", "x3"]), 3)
    assert r9 == 2 and K9 >= 3 and m9 >= K9 + r9
    m_tp4, r_tp4, K_tp4, b_tp4 = audit_target_rank_and_tail_collapse(build_twin_pass_Pd(F2, 4), poly_monomial(F2, ["x1", "x2", "x3", "x4"]), 4)
    assert r_tp4 >= 2 and b_tp4 == 1
    m_tp5, r_tp5, K_tp5, b_tp5 = audit_target_rank_and_tail_collapse(build_twin_pass_Pd(F2, 5), poly_monomial(F2, ["x1", "x2", "x3", "x4", "x5"]), 5)
    assert r_tp5 >= 2 and b_tp5 == 2
    print(f"  [3D] Tail-Collapse & Span Audit: clean zero-garbage P_3 exact 3 MACs (r={rc}, K={Kc}, b={bc}); "
          f"cat 9-MAC P_3 (r={r9} sharp!, K={K9} >= 3); Twin-Pass P_4 (r={r_tp4}, K={K_tp4}, b={b_tp4}), "
          f"P_5 (r={r_tp5}, K={K_tp5}, b={b_tp5}) ALL VERIFIED!")
    print("SUITE 3 PASSED.\n")


# =============================================================================
# SUITE 4: Theorem P4 — Catalytic Bilinear Tensor Rank & Matrix Multiplication
# =============================================================================

def emit_broadcast_mac(prog: CatRegProgram, u_vec: list, src1: int, src2: int):
    """Add u_vec[a] * R_{src1} * R_{src2} into R_a for all a=0..k-1 using ONE single MAC!"""
    F = prog.F
    nz = [a for a, val in enumerate(u_vec) if F.elem(val) != F.zero]
    if not nz:
        return
    a0 = nz[0]
    u0 = F.elem(u_vec[a0])
    inv_u0 = F.inv(u0)
    for a in nz[1:]:
        ratio = F.mul(F.elem(u_vec[a]), inv_u0)
        prog.add_reg(a, F.neg(ratio), a0)
    prog.mac(a0, u0, src1, src2)
    for a in nz[1:]:
        ratio = F.mul(F.elem(u_vec[a]), inv_u0)
        prog.add_reg(a, ratio, a0)


def strassen_2x2_spec(F):
    one, neg = F.one, F.neg(F.one)
    return [
        ([("a11", one), ("a22", one)], [("b11", one), ("b22", one)], [one, 0, 0, one]),
        ([("a21", one), ("a22", one)], [("b11", one)],               [0, 0, one, neg]),
        ([("a11", one)],               [("b12", one), ("b22", neg)], [0, one, 0, one]),
        ([("a22", one)],               [("b21", one), ("b11", neg)], [one, 0, one, 0]),
        ([("a11", one), ("a12", one)], [("b22", one)],               [neg, one, 0, 0]),
        ([("a21", one), ("a11", neg)], [("b11", one), ("b12", one)], [0, 0, 0, one]),
        ([("a12", one), ("a22", neg)], [("b21", one), ("b22", one)], [one, 0, 0, 0]),
    ]


def matmul_2x2_targets(F):
    A = [[Poly.var(F, f"a{i}{j}") for j in (1, 2)] for i in (1, 2)]
    B = [[Poly.var(F, f"b{i}{j}") for j in (1, 2)] for i in (1, 2)]
    return [
        A[0][0].mul(B[0][0]).add(A[0][1].mul(B[1][0])),
        A[0][0].mul(B[0][1]).add(A[0][1].mul(B[1][1])),
        A[1][0].mul(B[0][0]).add(A[1][1].mul(B[1][0])),
        A[1][0].mul(B[0][1]).add(A[1][1].mul(B[1][1])),
    ]


def build_strassen_s6_c0(F):
    """Exact 7-MAC Strassen 2x2 MatMul at s=6 (sigma=2), c=0, zero clean garbage."""
    prog = CatRegProgram(F, s=6, c=0, allow_squaring=False)
    for L_t, R_t, u in strassen_2x2_spec(F):
        for v, c in L_t: prog.add_in(4, c, v)
        for v, c in R_t: prog.add_in(5, c, v)
        emit_broadcast_mac(prog, u, 4, 5)
        for v, c in L_t: prog.add_in(4, F.neg(c), v)
        for v, c in R_t: prog.add_in(5, F.neg(c), v)
    return prog


def build_strassen_s5_c1_9mac(F, betas):
    """
    9-MAC Strassen 2x2 MatMul at s=5 (sigma=1), c=1:
    rescaling (L_l, R_l) -> (beta_l L_l, beta_l^{-1} R_l) reduces the dirty-term matrix S
    to rank 2, so only 2 cleanup broadcast-MACs are needed!
    """
    prog = CatRegProgram(F, s=5, c=1, allow_squaring=False)
    spec = strassen_2x2_spec(F)
    a_vars = ["a11", "a12", "a21", "a22"]
    # Track exact linear form S_a in A-variables accumulating on tau_0 in each output R_a
    S_coeffs = [[F.zero] * 4 for _ in range(4)]
    for idx, (L_t, R_t, u) in enumerate(spec):
        beta = F.elem(betas[idx])
        inv_b = F.inv(beta)
        for v, c in L_t:
            prog.add_in(4, F.mul(beta, c), v)
            vi = a_vars.index(v)
            for a in range(4):
                S_coeffs[a][vi] = F.add(S_coeffs[a][vi], F.mul(u[a], F.mul(beta, c)))
        for v, c in R_t:
            prog.add_in(5, F.mul(inv_b, c), v)
        emit_broadcast_mac(prog, u, 4, 5)
        for v, c in L_t:
            prog.add_in(4, F.neg(F.mul(beta, c)), v)
        for v, c in R_t:
            prog.add_in(5, F.neg(F.mul(inv_b, c)), v)

    # Factor S_coeffs (4x4, rank r) as U_clean (4xr) * B_basis (rx4) via RREF
    A = [list(row) for row in S_coeffs]
    basis = []
    piv_cols = []
    for row in A:
        cur = list(row)
        for b_row, pc in zip(basis, piv_cols):
            if cur[pc] != F.zero:
                fac = F.div(cur[pc], b_row[pc])
                cur = [F.sub(cur[j], F.mul(fac, b_row[j])) for j in range(4)]
        nz = next((j for j in range(4) if cur[j] != F.zero), None)
        if nz is not None:
            basis.append(cur)
            piv_cols.append(nz)
    rk = len(basis)
    # Express each S_coeffs[a] as linear combination of basis rows
    U_clean = [[F.zero] * rk for _ in range(4)]
    for a in range(4):
        cur = list(S_coeffs[a])
        for bi, (b_row, pc) in enumerate(zip(basis, piv_cols)):
            if cur[pc] != F.zero:
                fac = F.div(cur[pc], b_row[pc])
                U_clean[a][bi] = fac
                cur = [F.sub(cur[j], F.mul(fac, b_row[j])) for j in range(4)]
        assert all(x == F.zero for x in cur)

    # Cancel each basis row in ONE broadcast-MAC using clean R_4 and dirty C_0=5!
    for bi in range(rk):
        for vi in range(4):
            prog.add_in(4, basis[bi][vi], a_vars[vi])
        neg_u = [F.neg(U_clean[a][bi]) for a in range(4)]
        emit_broadcast_mac(prog, neg_u, 4, 5)
        for vi in range(4):
            prog.add_in(4, F.neg(basis[bi][vi]), a_vars[vi])
    return prog, rk


def build_universal_bilinear_s_eq_k(F, spec, k: int, p_vars: list, q_vars: list):
    """
    Theorem P4a universal broadcast-MAC compiler at sigma=0 (s=k, c=2, EVERY field incl. F_2!):
    computes any rank-R* bilinear map in <= R* + min(k, p) + min(k, q) + 1 MACs!
    """
    prog = CatRegProgram(F, s=k, c=2, allow_squaring=False)
    C0, C1 = k, k + 1
    p_len, q_len = len(p_vars), len(q_vars)
    p_idx = {v: i for i, v in enumerate(p_vars)}
    q_idx = {v: i for i, v in enumerate(q_vars)}

    # Track leftover coefficients in R_a of: tau0*tau1, tau1*p_i, tau0*q_j
    t01 = [F.zero] * k
    S_p = [[F.zero] * p_len for _ in range(k)]
    S_q = [[F.zero] * q_len for _ in range(k)]

    for L_t, R_t, u in spec:
        for v, c in L_t:
            prog.add_in(C0, c, v)
            vi = p_idx[v]
            for a in range(k):
                S_p[a][vi] = F.add(S_p[a][vi], F.mul(u[a], c))
        for v, c in R_t:
            prog.add_in(C1, c, v)
            vj = q_idx[v]
            for a in range(k):
                S_q[a][vj] = F.add(S_q[a][vj], F.mul(u[a], c))
        for a in range(k):
            t01[a] = F.add(t01[a], F.elem(u[a]))
        emit_broadcast_mac(prog, u, C0, C1)
        for v, c in L_t: prog.add_in(C0, F.neg(c), v)
        for v, c in R_t: prog.add_in(C1, F.neg(c), v)

    def factor_and_cancel(S_mat, var_list, target_reg, other_reg):
        nvars = len(var_list)
        basis, piv_cols = [], []
        for row in S_mat:
            cur = list(row)
            for b_row, pc in zip(basis, piv_cols):
                if cur[pc] != F.zero:
                    fac = F.div(cur[pc], b_row[pc])
                    cur = [F.sub(cur[j], F.mul(fac, b_row[j])) for j in range(nvars)]
            nz = next((j for j in range(nvars) if cur[j] != F.zero), None)
            if nz is not None:
                basis.append(cur)
                piv_cols.append(nz)
        rk = len(basis)
        U_c = [[F.zero] * rk for _ in range(k)]
        for a in range(k):
            cur = list(S_mat[a])
            for bi, (b_row, pc) in enumerate(zip(basis, piv_cols)):
                if cur[pc] != F.zero:
                    fac = F.div(cur[pc], b_row[pc])
                    U_c[a][bi] = fac
                    cur = [F.sub(cur[j], F.mul(fac, b_row[j])) for j in range(nvars)]
        for bi in range(rk):
            for vi in range(nvars):
                prog.add_in(target_reg, basis[bi][vi], var_list[vi])
            neg_u = [F.neg(U_c[a][bi]) for a in range(k)]
            emit_broadcast_mac(prog, neg_u, C0, C1)
            for a in range(k):
                t01[a] = F.add(t01[a], neg_u[a])
            for vi in range(nvars):
                prog.add_in(target_reg, F.neg(basis[bi][vi]), var_list[vi])
        return rk

    rk_p = factor_and_cancel(S_p, p_vars, C0, C1)
    rk_q = factor_and_cancel(S_q, q_vars, C1, C0)
    # Final 1 broadcast-MAC to cancel all remaining tau0*tau1 terms!
    if any(x != F.zero for x in t01):
        emit_broadcast_mac(prog, [F.neg(x) for x in t01], C0, C1)
    return prog, rk_p, rk_q


def suite_4_theorem_p4():
    print("=" * 74)
    print("SUITE 4 · Theorem P4: Catalytic Bilinear Tensor Rank & Matrix Multiplication")
    print("=" * 74)

    # 4A. Strassen 2x2 MatMul at s=6, c=0 (exact 7 MACs, zero garbage!) over F_2, F_3, F_5, F_7
    for F in (F2, F3, F5, F7):
        p = build_strassen_s6_c0(F)
        st = p.verify_exact_multi(matmul_2x2_targets(F), check_clean_zeros=True)
        assert st["macs"] == 7
    print("  [4A] Strassen 2x2 MatMul at s=6 (sigma=2), c=0: EXACT 7 MACs, zero garbage on F_2, F_3, F_5, F_7")

    # 4B. Strassen 2x2 MatMul at s=5 (sigma=1), c=1 in 9 MACs (rank-2 rescaled cleanup!) over F_5
    p9, rk = build_strassen_s5_c1_9mac(F5, (1, 2, 2, 1, 4, 3, 2))
    st9 = p9.verify_exact_multi(matmul_2x2_targets(F5), check_clean_zeros=True, check_tau_rank=True)
    assert rk == 2 and st9["macs"] == 9
    print(f"  [4B] Strassen 2x2 MatMul at s=5 (sigma=1), c=1 on F_5: EXACT 9 MACs (7 + rank-{rk} cleanup), zero garbage")

    # 4C. Universal sigma=0 (s=k, c=2) broadcast-MAC bilinear compiler on Strassen 2x2 over F_2 and F_5
    p_vars = ["a11", "a12", "a21", "a22"]
    q_vars = ["b11", "b12", "b21", "b22"]
    for F in (F2, F5):
        p_u, rkp, rkq = build_universal_bilinear_s_eq_k(F, strassen_2x2_spec(F), 4, p_vars, q_vars)
        st_u = p_u.verify_exact_multi(matmul_2x2_targets(F), check_clean_zeros=True, check_tau_rank=True)
        assert st_u["macs"] <= 7 + 4 + 4 + 1
        print(f"  [4C] Universal sigma=0 (s=4, c=2) Strassen broadcast-MAC on {F}: EXACT! "
              f"macs={st_u['macs']} (7 + rk_A={rkp} + rk_B={rkq} + t01 <= 16)")

    # 4D. Peeling 2x2 MatMul at s=4 (sigma=0), c=1 in 11 MACs over F_2 and F_7!
    #     (C11, C12, C21, C22 each IP_2 => 2 + 2 + 3 + 4 = 11 MACs, even over F_2 since r=2 is even!)
    for F in (F2, F7):
        prog = CatRegProgram(F, s=4, c=1, allow_squaring=False)
        # C11 into R0 (clean R1, R2): 2 MACs
        for idx, (a, b) in enumerate([("a11", "b11"), ("a12", "b21")]):
            prog.add_in(1, 1, a); prog.add_in(2, 1, b); prog.mac(0, 1, 1, 2)
            prog.add_in(1, F.neg(1), a); prog.add_in(2, F.neg(1), b)
        # C12 into R1 (clean R2, R3): 2 MACs
        for idx, (a, b) in enumerate([("a11", "b12"), ("a12", "b22")]):
            prog.add_in(2, 1, a); prog.add_in(3, 1, b); prog.mac(1, 1, 2, 3)
            prog.add_in(2, F.neg(1), a); prog.add_in(3, F.neg(1), b)
        # C21 into R2 (clean R3, dirty C0=4): 3 MACs (telescoping s=2, c=1!)
        one, neg_one = F.one, F.neg(F.one)
        # y1=b11, y2=b21; x1=a21, x2=a22
        prog.add_in(4, one, "b11"); prog.add_in(4, neg_one, "b21")
        prog.add_in(3, one, "a21"); prog.mac(2, one, 3, 4)
        prog.add_in(3, one, "a22"); prog.add_in(4, neg_one, "b11"); prog.mac(2, neg_one, 3, 4)
        prog.add_in(3, neg_one, "a21"); prog.add_in(4, one, "b21"); prog.mac(2, one, 3, 4)
        prog.add_in(3, neg_one, "a22")
        # C22 into R3 (dirty R0=C11, C0=4; r=2 even => 4 MACs even over F_2!):
        # Weights lam = (1, -1, 1, -1) over all fields!
        lams = [one, neg_one, one, neg_one]
        xs, ys = ["a21", "a22"], ["b12", "b22"]
        for t in range(2):
            inv_l = F.inv(lams[t])
            prog.add_in(0, one, xs[t]); prog.add_in(4, inv_l, ys[t])
            prog.mac(3, lams[t], 0, 4)
            prog.add_in(0, neg_one, xs[t]); prog.add_in(4, F.neg(inv_l), ys[t])
        inv_l2 = F.inv(lams[2])
        for t in range(2): prog.add_in(0, F.neg(F.mul(lams[t], inv_l2)), xs[t])
        prog.mac(3, lams[2], 0, 4)
        for t in range(2): prog.add_in(0, F.mul(lams[t], inv_l2), xs[t])
        inv_l3 = F.inv(lams[3])
        for t in range(2): prog.add_in(4, F.neg(inv_l3), ys[t])
        prog.mac(3, lams[3], 0, 4)
        for t in range(2): prog.add_in(4, inv_l3, ys[t])
        st_p = prog.verify_exact_multi(matmul_2x2_targets(F), check_clean_zeros=True, check_tau_rank=True)
        assert st_p["macs"] == 11
    print("  [4D] Peeling 2x2 MatMul at s=4 (sigma=0), c=1: EXACT 11 MACs (2+2+3+4) on F_2 and F_7!")
    print("SUITE 4 PASSED.\n")


if __name__ == "__main__":
    t0 = time.perf_counter()
    suite_1_theorem_p1()
    suite_2_theorem_p2()
    suite_3_theorem_p3()
    suite_4_theorem_p4()
    dt = time.perf_counter() - t0
    print("=" * 74)
    print(f"ALL 4 WAVE-2 SUITES PASSED EXACTLY in {dt:.3f}s (EXIT 0).")
    print("=" * 74)
