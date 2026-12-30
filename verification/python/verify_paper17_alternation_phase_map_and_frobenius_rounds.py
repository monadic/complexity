#!/usr/bin/env python3
"""Self-contained Verification Suite for Paper 17:
An Algebraic Phase Map of Alternation-Trading Calculi and Frobenius-Power
Composed Catalytic Rounds.

Zero external dependencies (Python 3 stdlib only), zero host paths.
Run with: python3 -B verify_paper17_alternation_phase_map_and_frobenius_rounds.py

Four non-tautological executable suites:
  Suite 1: B_1^+ Universal Cubic Law (All 24 Table Roots to 15 Digits, 2*cos(pi/7)) & Literal Stack-Machine Bridge
  Suite 2: S_4^+ k=3 Shortened h>=2 Identity, Corrected Sub-case 2c Certificate & m-Valid zeta-Dichotomy (+467/4150)
  Suite 3: S_4^+ Sharp Onset Phi(k,j), k>=5 Miracle Identity, 9 Positive Polynomials & Live Accepted Proofs (k=5..20, Full Tax)
  Suite 4: Frobenius Composed Rounds (Zeckendorf, O(k^2) Val_min Iff Oracle, R_half Lucas Family & 2.885k+1 Barrier)
"""
from __future__ import annotations

from fractions import Fraction
import itertools
import math
import random
import time
from typing import Dict, List, Optional, Sequence, Tuple

CHECKS_PASSED = 0
SUITE_COUNTS: Dict[str, int] = {}
_CUR_SUITE = ""


def begin_suite(name: str) -> None:
    global _CUR_SUITE
    _CUR_SUITE = name
    SUITE_COUNTS[name] = 0


def check(cond: bool, msg: str) -> None:
    global CHECKS_PASSED
    if not cond:
        raise AssertionError(f"[{_CUR_SUITE}] FAILED: {msg}")
    CHECKS_PASSED += 1
    SUITE_COUNTS[_CUR_SUITE] += 1


# ============================================================================
# Exact Rational Polynomial Helpers & B_1^+ Literal Stack-Machine / Typed Trees
# ============================================================================

def poly_mul(a: Sequence[Fraction], b: Sequence[Fraction]) -> List[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_add(a: Sequence[Fraction], b: Sequence[Fraction]) -> List[Fraction]:
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)]


def poly_shift(coeffs: Sequence[Fraction], shift: int) -> List[Fraction]:
    """Rewrite sum c_i k^i in d = k - shift (so k = d + shift)."""
    res = [Fraction(0)]
    pw = [Fraction(1)]
    lin = [Fraction(shift), Fraction(1)]
    for cf in coeffs:
        res = poly_add(res, [cf * x for x in pw])
        pw = poly_mul(pw, lin)
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def b1plus_cubic(gamma: Fraction, k: int, c: Fraction) -> Fraction:
    delta = 1 - gamma
    beta = sum((delta ** i for i in range(k)), Fraction(0))
    return c ** 3 - delta * beta * (c ** 2) - (1 + delta) * beta * c + delta * (beta ** 2)


def bisect_b1plus_root(gamma: Fraction, k: int) -> Fraction:
    delta = 1 - gamma
    beta = sum((delta ** i for i in range(k)), Fraction(0))
    lo, hi = beta, 1 + delta * beta
    check(b1plus_cubic(gamma, k, lo) < 0 < b1plus_cubic(gamma, k, hi), f"Bracket signs k={k}, gamma={gamma}")
    for _ in range(70):
        mid = (lo + hi) / 2
        if b1plus_cubic(gamma, k, mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def b1plus_stack_run(gamma: Fraction, k: int, c: Fraction, rules: Sequence[Tuple[str, object]], u0: Fraction = Fraction(0)) -> Fraction:
    """Literal B_1^+ stack machine with Invariant (H) assertion on every single line (Lemma 2.1)."""
    delta = 1 - gamma
    blocks: List[Tuple[Fraction, Fraction]] = []
    d, p = Fraction(1), u0
    for kind, arg in rules:
        if kind == "S":
            sig = arg  # type: ignore[assignment]
            check(isinstance(sig, Fraction) and 0 < sig <= d, "S(sigma) legal")
            w = d - delta * sig
            if blocks:
                am, bm = blocks[-1]
                blocks[-1] = (max(am, w), max(bm, w))
            else:
                blocks.append((w, max(u0, w)))
            blocks.append((Fraction(0), max(p, gamma * sig)))
            d = sig
        elif kind == "P":
            j = arg  # type: ignore[assignment]
            check(isinstance(j, int) and 1 <= j <= min(k, len(blocks)), "P(j) legal")
            popped = blocks[-j:]
            blocks = blocks[:-j]
            bmj = blocks[-1][1] if blocks else u0
            mx = max([d, bmj] + [x for blk in popped for x in blk])
            d, p = c * mx, bmj
        else:
            raise ValueError(kind)
        check(d > 0 and all(a <= b for a, b in blocks), "Invariant (H) a_i <= b_i, d > 0")
        if blocks:
            check(p <= blocks[-1][1] <= max(p, gamma * d), "Invariant (H) p <= b_m <= max(p, gamma*d)")
    check(not blocks, "Ended at empty line")
    return d


def b1plus_eval_tree(tree, j: int, d: Fraction, y: Fraction, gamma: Fraction, c: Fraction) -> Fraction:
    delta = 1 - gamma
    tag = tree[0]
    if tag == "pop":
        return c * max(d, y)
    if tag == "join":
        _, s, sub = tree
        sig = s * d
        yh = max(y, d - delta * sig)
        return max(b1plus_eval_tree(sub, j + 1, sig, y, gamma, c), c * yh)
    _, s, I, R = tree
    sig = s * d
    yh = max(y, d - delta * sig)
    d2 = max(b1plus_eval_tree(I, 1, sig, y, gamma, c), c * yh)
    return b1plus_eval_tree(R, j, d2, yh, gamma, c)


def b1plus_flatten(tree, j: int, d: Fraction, gamma: Fraction, c: Fraction, y: Fraction) -> Tuple[List[Tuple[str, object]], Fraction]:
    """Flatten typed tree to literal stack-machine rule list using exact intermediate kernel d."""
    delta = 1 - gamma
    tag = tree[0]
    if tag == "pop":
        return [("P", j)], c * max(d, y)
    if tag == "join":
        _, s, sub = tree
        sig = s * d
        yh = max(y, d - delta * sig)
        sub_r, d_sub = b1plus_flatten(sub, j + 1, sig, gamma, c, y)
        return [("S", sig)] + sub_r, max(d_sub, c * yh)
    _, s, I, R = tree
    sig = s * d
    yh = max(y, d - delta * sig)
    rI, dI = b1plus_flatten(I, 1, sig, gamma, c, y)
    d2 = max(dI, c * yh)
    rR, dR = b1plus_flatten(R, j, d2, gamma, c, yh)
    return [("S", sig)] + rI + rR, dR


# ============================================================================
# Suite 1: B_1^+ Universal Cubic Law (24 Roots to 15 Digits) & Literal Bridge
# ============================================================================

def run_suite_1() -> None:
    begin_suite("Suite 1: B_1^+ Universal Cubic Law (All 24 Table Roots) & Stack-Machine Bridge")
    # All 24 exact entries from Paper 17 Table 1 (6 gamma=0 roots + 18 d-D roots for d=1..6, k=1..3)
    table_24: List[Tuple[Fraction, int, str]] = [
        (Fraction(0), 1, "1.801937735804838"),
        (Fraction(0), 2, "2.903211925911553"),
        (Fraction(0), 3, "3.942820057795838"),
        (Fraction(0), 4, "4.962388608184031"),
        (Fraction(0), 5, "5.973443433235619"),
        (Fraction(0), 6, "6.980277906996817"),
        (Fraction(1, 2), 1, "1.340665321802488"), (Fraction(1, 2), 2, "1.688083721476969"), (Fraction(1, 2), 3, "1.847282176592127"),
        (Fraction(2, 3), 1, "1.208430143735876"), (Fraction(2, 3), 2, "1.408104273617563"), (Fraction(2, 3), 3, "1.469856142487589"),
        (Fraction(3, 4), 1, "1.148713983591417"), (Fraction(3, 4), 2, "1.289367584926908"), (Fraction(3, 4), 3, "1.322461440520599"),
        (Fraction(4, 5), 1, "1.115215474567713"), (Fraction(4, 5), 2, "1.224143795655672"), (Fraction(4, 5), 3, "1.244868352057021"),
        (Fraction(5, 6), 1, "1.093903223438850"), (Fraction(5, 6), 2, "1.182945297894332"), (Fraction(5, 6), 3, "1.197173533065594"),
        (Fraction(6, 7), 1, "1.079190884201469"), (Fraction(6, 7), 2, "1.154561411723305"), (Fraction(6, 7), 3, "1.164944755860489"),
    ]
    check(len(table_24) == 24, "Exact 24 Table-1 entries")
    for gamma, k, want_str in table_24:
        r = bisect_b1plus_root(gamma, k)
        want_q = Fraction(want_str)
        # Exact Fraction check: |r - want_q| < 10^{-15} (zero IEEE-754 float64 rounding!)
        check(abs(r - want_q) < Fraction(1, 10 ** 15), f"B1+ root k={k}, gamma={gamma}: diff={float(abs(r - want_q))}")
        # Check exact factorizations & endpoint signs (Theorem 2.3(1))
        delta = 1 - gamma
        beta = sum((delta ** i for i in range(k)), Fraction(0))
        check(b1plus_cubic(gamma, k, Fraction(0)) == delta * beta * beta > 0, "P_k(0) = delta*beta^2")
        check(b1plus_cubic(gamma, k, beta) == -(delta ** k) * beta * beta < 0, "P_k(beta) = -delta^k*beta^2")
        check(b1plus_cubic(gamma, k, 1 + delta * beta) == delta ** k > 0, "P_k(1 + delta*beta) = delta^k")

    # Exact cyclotomic identity for 2*cos(pi/7) at k=1, gamma=0 (Theorem 2.3(2))
    c_cos7 = 2.0 * math.cos(math.pi / 7.0)
    check(f"{c_cos7:.15f}" == "1.801937735804838", "2*cos(pi/7) matches c_1^+(0) to 15 digits")
    for z in (Fraction(2), Fraction(3, 2), Fraction(-5, 3)):
        x = (z * z + 1) / z
        lhs = (z ** 3) * b1plus_cubic(Fraction(0), 1, x)
        rhs = z**6 - z**5 + z**4 - z**3 + z**2 - z + 1
        check(lhs == rhs, f"Cyclotomic identity at z={z}")

    # Literal stack-machine <-> typed-tree bijection & two-stage lower-bound contradictions (Lemma 2.1, Thm 2.3(3))
    def build_two_stage_tree(gamma: Fraction, k: int, c: Fraction, M: int, N: int):
        delta = 1 - gamma
        betas = [sum((delta ** i for i in range(k - j + 1)), Fraction(0)) for j in range(1, k + 1)]
        base_t = ("pop",)
        for j in range(k - 1, 0, -1):
            base_t = ("join", betas[j] / betas[j - 1], base_t)
        A_z, A_v, A_t = Fraction(1), betas[0], base_t

        def compose(zo, vo, to, zi, vi, ti):
            r = vo / c
            w = min(zo, r)
            sig = r * vi
            v = w + delta * sig
            check(sig <= v, "Two-stage chain legality")
            return min(w, r * zi), v, ("chain", sig / v, ti, to)

        for _ in range(M):
            A_z, A_v, A_t = compose(A_z, A_v, A_t, Fraction(1), betas[0], base_t)
        B_z, B_v, B_t = Fraction(1), betas[0], base_t
        for _ in range(N):
            if B_v > c:
                break
            B_z, B_v, B_t = compose(A_z, A_v, A_t, B_z, B_v, B_t)
        return B_t

    for gamma, k, c_sub, M, N in (
        (Fraction(0), 1, Fraction(179, 100), 10, 14),
        (Fraction(1, 2), 1, Fraction(132, 100), 6, 8),
        (Fraction(1, 2), 2, Fraction(166, 100), 6, 8),
        (Fraction(2, 3), 2, Fraction(138, 100), 6, 8),
    ):
        tree = build_two_stage_tree(gamma, k, c_sub, M, N)
        val_t = b1plus_eval_tree(tree, 1, Fraction(1), Fraction(0), gamma, c_sub)
        rules, d_flat = b1plus_flatten(tree, 1, Fraction(1), gamma, c_sub, Fraction(0))
        d_lit = b1plus_stack_run(gamma, k, c_sub, rules, Fraction(0))
        check(val_t == d_flat == d_lit < 1, f"Literal B1+ stack-machine contradiction gamma={gamma}, k={k}, c={c_sub}")


# ============================================================================
# Literal S_4^+ Stack Machine (Definition 3.1) & Independent (H)/(F) Evaluator
# ============================================================================

class S4Machine:
    """Exact rational literal S_4^+ re-entry stack machine (Paper 17 Definition 3.1)."""

    def __init__(self, c: Fraction, tau: Fraction, e: Fraction, k: int, tax: Fraction) -> None:
        self.c, self.tau, self.e, self.k, self.tax = c, tau, e, k, tax
        self.C = c + tau
        self.stack: List[Tuple[Fraction, Fraction]] = [(e, e), (Fraction(0), e)]
        self.kern: Tuple[str, Fraction, Fraction] = ("R", self.C, e)
        self.rules: List[Tuple[str, object]] = []

    def apply(self, rule: Tuple[str, object]) -> None:
        op, arg = rule
        if op == "S":
            z = arg  # type: ignore[assignment]
            kind, t, s = self.kern
            check(kind == "R" and 0 < z < t, f"S({z}) legal")
            a, b = self.stack[-1]
            self.stack[-1] = (max(a, z + s), max(b, z + s))
            self.stack.append((Fraction(0), max(b, s)))
            self.kern = ("R", t - z, s)
        elif op in ("E", "X"):
            g = arg  # type: ignore[assignment]
            check(isinstance(g, int) and 1 <= g <= self.k and len(self.stack) - g >= 1, f"{op}({g}) legal")
            popped = self.stack[-g:]
            self.stack = self.stack[:-g]
            a_top, beta = self.stack[-1]
            dk = max(self.kern[1], self.kern[2]) if self.kern[0] == "R" else self.kern[1]
            m = max([dk, beta] + [x for blk in popped for x in blk])
            if op == "E":
                self.kern = ("D", self.c * m, Fraction(0))
            else:
                me = m * self.e
                self.stack[-1] = (max(a_top, me), max(beta, me))
                self.stack.append((Fraction(0), max(beta, me)))
                self.kern = ("R", self.C * m + self.tax * beta, me)
        else:
            raise ValueError(op)
        self.rules.append(rule)

    def result(self) -> Tuple[bool, Fraction, int]:
        dk = max(self.kern[1], self.kern[2]) if self.kern[0] == "R" else self.kern[1]
        meas = max([dk] + [x for blk in self.stack for x in blk])
        nblk = len(self.stack)
        return (nblk <= self.k and meas < 1), meas, nblk


def s4_cap(j: int, m: Fraction, s: Fraction, y: Fraction, c: Fraction, k: int) -> Optional[Fraction]:
    if m < y:
        return None
    best, pw, ss, h = None, Fraction(1), Fraction(0), 0
    while y * (c ** h) <= m:
        val = m * ((k - j) + (k * ss + pw)) - ((k - j) + k * h) * s
        if best is None or val > best:
            best = val
        pw /= c; ss += pw; h += 1
    return best


def s4_process(M: S4Machine, j: int, m: Fraction) -> bool:
    """Builder lemma (Proposition 3.1(1)): reduce top block at position j with budget m using S and E."""
    k, c = M.k, M.c
    kind, t, s = M.kern
    y = M.stack[-1][1]
    if kind != "R" or m < y:
        return False
    if t <= m:
        return True
    # Find smallest depth h with y * c^h <= m, s < m * c^{-h}, and t <= m * A_j(h) - N_j(h) * s
    pw, ss, h = Fraction(1), Fraction(0), 0
    chosen = None
    while y * (c ** h) <= m:
        Gh = k * ss + pw
        if s < m * pw and t <= m * ((k - j) + Gh) - ((k - j) + k * h) * s:
            chosen = h
            break
        pw /= c; ss += pw; h += 1
    if chosen is None:
        return False
    for _ in range(k - j):
        if M.kern[1] <= m:
            return True
        z = min(m - s, M.kern[1] - m)
        if z <= 0:
            break
        M.apply(("S", z))
    if M.kern[1] <= m:
        return True
    # Depth chosen >= 1 at position k: split by min(m/c - s, t - m/c), recurse j=1 at m/c, eliminate!
    z = min(m / c - s, M.kern[1] - m / c)
    if not (0 < z < M.kern[1]):
        return False
    n0 = len(M.stack)
    M.apply(("S", z))
    if not s4_process(M, 1, m / c):
        return False
    M.apply(("E", len(M.stack) - n0))
    return True


def s4_H_and_F(k: int, c: Fraction, tau: Fraction, e: Fraction, th: Fraction):
    """First-principles evaluation of (H1)-(H3), (F1)-(F3), Gamma, mu_F, zeta."""
    C = c + tau
    gl: List[Tuple[int, Fraction]] = []
    pw, ss, ec, h = Fraction(1), Fraction(0), e, 0
    while ec < 1:
        gl.append((h, k * ss + pw))
        pw /= c; ss += pw; ec *= c; h += 1
    gam = max((k - 2) + g - ((k - 2) + k * hh) * e for hh, g in gl)
    muF = max(((k - 2) + g - th * e) / (C + ((k - 2) + k * hh) * e) for hh, g in gl)
    zeta = max(Fraction(1) / c, muF)
    h1 = C >= gam
    h2 = all(muF * ((k - 1) + g) - ((k - 1) + k * hh) * e <= C for hh, g in gl if e * (c ** hh) < muF)
    h3 = all(zeta * (((k - 1) + g - ((k - 1) + k * hh) * e) - C) <= th * e for hh, g in gl if e * (c ** hh) < zeta)
    f1 = C < gam
    f2 = any(muF * ((k - 1) + g) - ((k - 1) + k * hh) * e > C for hh, g in gl if e * (c ** hh) < muF)
    f3 = any(((k - 1) + g - ((k - 1) + k * hh) * e) > C and th * e < muF * (((k - 1) + g - ((k - 1) + k * hh) * e) - C)
             for hh, g in gl if e * (c ** hh) < muF)
    return (h1 and h2 and h3), (f1 or f2 or f3), C, gam, muF, zeta


# ============================================================================
# Suite 2: S_4^+ k=3 Closure Certificates & m-Valid zeta-Dichotomy (+467/4150)
# ============================================================================

def run_suite_2() -> None:
    begin_suite("Suite 2: S_4^+ k=3 Shortened h>=2, Sub-case 2c & m-Valid zeta-Dichotomy")
    # 2A. Shortened h >= 2 identity & strict positivity (Paper 17 Theorem 3.3)
    for ci in range(1, 25):
        c = 1 + Fraction(ci, 10)
        for h in range(2, 10):
            u = c ** (-h)
            Gh = 3 * sum((c ** (-i) for i in range(1, h + 1)), Fraction(0)) + u
            lhs = (c + 1) * (Gh * (c + 2) - 3 * u) - 6 * (c * Gh - 1)
            rhs = 3 * c + u * (c * c - 9 * c + 5)
            check(lhs == rhs and rhs > 0, f"k=3 h>=2 identity & positivity c={c}, h={h}")
            check(3 * (c ** 3) + c * c - 9 * c + 5 == (c - 1) * (3 * c * c + 4 * c - 5) > 0, "h>=2 factorization")

    # 2B. Corrected h = 1 Sub-case 2c certificate: (4c+5)^2 * phi(e_1) = -t(135 + 803t + 616t^2 + 48t^3)
    c_t, p4c5, p21, pc4 = [Fraction(1), Fraction(1)], [Fraction(9), Fraction(4)], [Fraction(9), Fraction(-12)], [Fraction(5), Fraction(1)]
    c2_t = poly_mul(c_t, c_t)
    phi_cert = poly_add(
        poly_add(poly_mul(c2_t, poly_mul(p21, p21)), [4 * x for x in poly_mul(c2_t, poly_mul(p21, p4c5))]),
        [-x for x in poly_mul(pc4, poly_mul(p4c5, p4c5))],
    )
    check(phi_cert == [Fraction(0), Fraction(-135), Fraction(-803), Fraction(-616), Fraction(-48)], f"Sub-case 2c cert: {phi_cert}")
    check(all(x < 0 for x in phi_cert[1:]), "Sub-case 2c strictly negative for all t = c - 1 > 0")
    # Sub-case 2a & 2b polynomial checks
    for ci in range(1, 20):
        c = 1 + Fraction(ci, 10)
        e1 = (21 - 12 * c) / (4 * c + 5)
        check((3 + e1) * (4 * c + 5) == 36, "Sub-case 2a identity")
        check((4 * c * c - 5 * c + 10) - c * (21 - 12 * c) == 2 * (8 * c - 5) * (c - 1) > 0, "Sub-case 2b strict gap")

    # 2C. Exact m-valid zeta-dichotomy (Lemma 3.2): fixes naive k=5 relaxation (-1/50 -> +467/4150)!
    def Gs(k: int, c: Fraction, n: int) -> List[Fraction]:
        G = [Fraction(1)]
        for _ in range(n):
            G.append((k + G[-1]) / c)
        return G

    def slack(k: int, j: int, G: List[Fraction], h: int, hp: int, s: Fraction, nu: Fraction, z: Fraction) -> Fraction:
        cap_j = max(((k - j) + G[g]) - ((k - j) + k * g) * s for g in range(h + 1))
        return cap_j - (z + nu * ((k - 1) + G[hp]) - ((k - 1) + k * hp) * s)

    k, j, c, e, h, hp = 5, 3, Fraction(5, 4), Fraction(18, 25), 1, 0
    G = Gs(k, c, 12)
    u = c ** (-h)
    A = lambda i, g: (k - i) + G[g]
    N = lambda i, g: (k - i) + k * g
    # Naive (m-unscaled) relaxation bounds nu/m only by e*c = 9/10 at g=1 -> slack -1/50;
    # exact m-valid zeta-dichotomy tightens to max(L_1, M_1) = max(145/166, 435/542) = 145/166 -> +467/4150!
    b_naive = [Fraction(1), e * c]
    b_fixed = [Fraction(1)]
    ecg = e
    for g in range(len(G)):
        if ecg >= 1:
            break
        den_h1 = A(2, g) + (N(j + 1, h) - N(2, g)) * e
        b_naive.append(A(j + 1, h) / den_h1)
        b_fixed.append(A(j + 1, h) / den_h1)
        if g <= h - 1:
            val_loc = A(j + 1, h) / (A(1, g) + (N(j + 1, h) - N(1, g)) * e)
            b_naive.append(val_loc)
            b_fixed.append(val_loc)
        else:
            Lg = A(j + 1, h) / (A(1, g) + (N(j + 1, h) - N(1, g)) * e)
            Mg = ecg * A(j + 1, h) / (A(2, g) + (N(j + 1, h) - N(2, g)) * e * ecg)
            check(Lg == Fraction(145, 166) and Mg == Fraction(435, 542), f"L_1={Lg}, M_1={Mg}")
            b_fixed.append(max(Lg, Mg))
        ecg *= c
    nm_naive, nm_fixed = min(b_naive), min(b_fixed)
    s_lo, s_hi_n, s_hi_f = e / c, min(u, nm_naive), min(u, nm_fixed)
    s_kinks = [(k + 1 - c) * (c ** (-(g + 1))) / k for g in range(h)]
    pts_n = [s for s in [s_lo, s_hi_n, e * nm_naive] + s_kinks if s_lo <= s <= s_hi_n]
    pts_f = [s for s in [s_lo, s_hi_f, e * nm_fixed] + s_kinks if s_lo <= s <= s_hi_f]
    w_naive = min(slack(k, j, G, h, hp, s, min(nm_naive, s / e), u - s) for s in pts_n)
    w_fixed = min(slack(k, j, G, h, hp, s, min(nm_fixed, s / e), u - s) for s in pts_f)
    check(nm_naive == Fraction(9, 10) and nm_fixed == Fraction(145, 166), f"nu/m bounds: {nm_naive}, {nm_fixed}")
    check(w_naive == Fraction(-1, 50) and w_fixed == Fraction(467, 4150), f"zeta-dichotomy witness: {w_naive} -> {w_fixed}")


# ============================================================================
# Suite 3: S_4^+ Sharp Onset Phi(k,j), Miracle Identity, 9 Positive Polys & Live Proofs
# ============================================================================

def _inner_round_s4(M: S4Machine, j_in: int, m: Fraction) -> bool:
    k, c, C, e, th = M.k, M.c, M.C, M.e, M.tax
    s, y, u = M.kern[2], M.stack[-1][1], Fraction(1) / c
    if y > m * u or s >= m * u:
        return False
    G1 = Fraction(k + 1) / c
    Aj1, Nj1 = (k - j_in - 1) + G1, (k - j_in - 1) + k
    nu = min(m, (m * Aj1 - th * m * u) / (C + Nj1 * e))
    if nu < max(y, m * u):
        return False
    n_top = len(M.stack)
    for _ in range(j_in - 1):
        z = min(m - s, M.kern[1] - m)
        if z <= 0:
            break
        M.apply(("S", z))
    z_in = m * u - s
    if not (0 < z_in < M.kern[1]):
        return False
    M.apply(("S", z_in))
    n_in = len(M.stack)
    if not s4_process(M, 1, nu):
        return False
    M.apply(("X", len(M.stack) - n_in + 1))
    if not s4_process(M, j_in + 1, m):
        return False
    M.apply(("X", len(M.stack) - n_top + 1))
    return True


def _run_self_shrinking_s4(k: int, c: Fraction, tau: Fraction, e: Fraction, th: Fraction, j_in: int, rho: Fraction):
    M = S4Machine(c, tau, e, k, th)
    X_fin, den, m, rounds = Fraction(999999, 1000000), 10 ** 7, Fraction(1), 0
    while rounds < 400:
        t_cur, s_cur, y_cur = M.kern[1], M.kern[2], M.stack[-1][1]
        v2 = s4_cap(2, X_fin, s_cur, y_cur, c, k)
        if v2 is not None and v2 >= t_cur:
            check(s4_process(M, 2, X_fin), f"k={k} final finish")
            break
        m = m * rho
        m = Fraction((m.numerator * den + m.denominator - 1) // m.denominator, den)
        check(_inner_round_s4(M, j_in, m), f"k={k} round {rounds}")
        rounds += 1
    # Fresh replay from scratch on bare rule list!
    Mf = S4Machine(c, tau, e, k, th)
    for r in M.rules:
        Mf.apply(r)
    return Mf, rounds


def run_suite_3() -> None:
    begin_suite("Suite 3: S_4^+ Sharp Onset Phi(k,j), k>=5 Miracle, 9 Polys & Live Accepted Proofs")
    # 3A. Exact sharp onset polynomial Phi(k, j) = k^2*j - k*j^2 + 2*k*j - j^2 - 2*k^2 (Lemma 4.1)
    Phi = lambda k, j: k * k * j - k * j * j + 2 * k * j - j * j - 2 * k * k
    for j in range(-20, 21):
        check(5 * Phi(4, j) == -((5 * j - 12) ** 2) - 16 <= -16, f"Phi(4, {j}) < 0")
    for k in range(5, 40):
        check(Phi(k, 3) == (k - 5) * (k + 2) + 1 >= 1, f"Phi({k}, 3) >= 1")

    # 3B. Universal k >= 5 zero-tax miracle identity T_0 - T_1 = 1/10201 & all 9 positive polynomials in d = k - 5
    for k in (5, 6, 7, 10, 15, 20, 50):
        c = Fraction(101, 100)
        e = Fraction(100 * (101 * k - 1), 10201 * k)
        T0 = k - (k - 1) * e
        T1 = (k - 1) + Fraction(k + 1) / c - (2 * k - 1) * e
        check(T0 - T1 == Fraction(1, 10201), f"Miracle identity T_0 - T_1 == 1/10201 at k={k}")
    Ne = [Fraction(-100), Fraction(10100)]
    NT0 = [Fraction(-100), Fraction(10200), Fraction(101)]
    Dnu = poly_add(NT0, poly_mul([Fraction(-4), Fraction(2)], Ne))
    Nnu = [Fraction(-304), Fraction(201)]
    t1 = poly_mul([Fraction(0), Fraction(302 * 101)], Dnu)
    t2 = poly_mul([Fraction(0), Fraction(0), Fraction(0), Fraction(10201 * 101)], Nnu)
    RHSn = poly_add(NT0, poly_mul([Fraction(2), Fraction(1)], Ne))
    Dmu1 = poly_add(NT0, poly_mul([Fraction(-2), Fraction(2)], Ne))
    nine_certs = [
        poly_shift([Fraction(-10000), Fraction(-10301), Fraction(10100)], 5),
        poly_shift(Dnu, 5),
        poly_shift(poly_add(poly_add(t1, t2), [-x for x in poly_mul(RHSn, Dnu)]), 5),
        poly_shift(poly_add(poly_mul([Fraction(0), Fraction(10201)], Nnu), [-100 * x for x in Dnu]), 5),
        poly_shift(poly_add(Dnu, [-x for x in poly_mul([Fraction(0), Fraction(101)], Nnu)]), 5),
        poly_shift(poly_add(poly_mul([Fraction(0), Fraction(0), Fraction(10201)], [Fraction(-102), Fraction(201)]),
                            [-x for x in poly_mul([Fraction(-1), Fraction(101)], Dmu1)]), 5),
        poly_shift(poly_add(poly_mul([Fraction(0), Fraction(101)], poly_mul(RHSn, Dnu)),
                            [-x for x in poly_mul([Fraction(-1), Fraction(101)], poly_add(t1, t2))]), 5),
        poly_shift(poly_add(poly_add(NT0, [2 * x for x in Ne]), [Fraction(0), Fraction(-3 * 10201)]), 5),
        poly_shift(poly_add(poly_add(NT0, [3 * x for x in Ne]), [Fraction(0), Fraction(-302 * 101)]), 5),
    ]
    check(len(nine_certs) == 9, "Exactly 9 polynomial certificates")
    for idx, poly in enumerate(nine_certs, 1):
        check(all(cf > 0 for cf in poly), f"Positive polynomial certificate #{idx} in d = k - 5 >= 0")

    # 3C. Live literal S4+ stack-machine ACCEPTED proofs across k = 5, 6, 7, 8, 9, 10, 12, 15, 20 (zero tax)
    for k in (5, 6, 7, 8, 9, 10, 12, 15, 20):
        c = Fraction(101, 100)
        e = Fraction(100 * (101 * k - 1), 10201 * k)
        C = k - (k - 1) * e
        tau = C - c
        H_ok, F_ok, _, _, _, _ = s4_H_and_F(k, c, tau, e, Fraction(0))
        check(H_ok and not F_ok, f"k={k} satisfies (H1)-(H3) and fails (F1)-(F3)")
        nu_n = ((k - 4) + Fraction(k + 1) / c) / (C + (2 * k - 4) * e)
        rho_m = (C + (k + 2) * e) / (2 + Fraction(1) / c + k * nu_n)
        den = 10 ** 7
        rho = Fraction(den - max(1, int(float(1 - rho_m) * den * 0.7)), den)
        Mf, _ = _run_self_shrinking_s4(k, c, tau, e, Fraction(0), 3, rho)
        acc, meas, nb = Mf.result()
        check(acc and meas < 1 and nb == k and Mf.kern[0] == "D", f"Live S4+ ACCEPTED proof k={k}")

    # 3D. Live full-tax (theta = 1) literal ACCEPTED proofs at k = 15 (44 rules) and k = 20 (58 rules)!
    for k, tau, j_in, exp_rules in ((15, Fraction(26971, 5000), 9, 44), (20, Fraction(4884, 625), 11, 58)):
        c, e, th, mm = Fraction(9, 5), Fraction(19, 36), Fraction(1), Fraction(9999, 10000)
        H_ok, F_ok, CC, _, _, _ = s4_H_and_F(k, c, tau, e, th)
        check(H_ok and not F_ok, f"Full-tax k={k} satisfies (H1)-(H3)")
        M = S4Machine(c, tau, e, k, th)
        for _ in range(j_in - 2):
            M.apply(("S", mm - e))
        M.apply(("S", mm / c - e))
        nu = min(mm, (mm * ((k - j_in - 1) + Fraction(k + 1) / c) - th * (mm / c)) / (CC + ((k - j_in - 1) + k) * e))
        nb = len(M.stack)
        check(s4_process(M, 1, nu), f"Full-tax k={k} inner process")
        M.apply(("X", len(M.stack) - nb + 1))
        check(s4_process(M, j_in + 1, mm), f"Full-tax k={k} watch process")
        Mf = S4Machine(c, tau, e, k, th)
        for r in M.rules:
            Mf.apply(r)
        acc, meas, nblk = Mf.result()
        check(acc and meas == mm < 1 and nblk == k and len(Mf.rules) == exp_rules, f"Full-tax k={k} ({len(Mf.rules)} rules)")

    # 3E. tau = theta = 0 dichotomy (Theorem 3.4): (H1)-(H3) forces e*c >= 1 or c >= k - 1 for all k >= 2
    rng = random.Random(20261703)
    for _ in range(250):
        k = rng.randint(2, 15)
        c = Fraction(rng.randint(101, 100 * (k - 1) - 1), 100) if k >= 3 else Fraction(101, 100)
        if c < k - 1:
            e = (Fraction(1) / c) * Fraction(rng.randint(1, 999), 1000)
            H_ok, F_ok, _, _, _, _ = s4_H_and_F(k, c, Fraction(0), e, Fraction(0))
            check((not H_ok) and F_ok, f"tau=theta=0 closure k={k}, c={c}, e={e}")


# ============================================================================
# Suite 4: Frobenius Composed Rounds (Zeckendorf, Val_min Iff, R_half, 2.885k+1)
# ============================================================================

class GF2kFrob:
    """Self-contained exact GF(2^k) arithmetic with Frobenius endomorphism x -> x^{2^s}."""
    POLYS = {2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011, 7: 0b10001001, 8: 0b100011101}

    def __init__(self, k: int) -> None:
        self.k, self.q, self.n, poly = k, 1 << k, (1 << k) - 1, self.POLYS[k]
        # Build multiplication via primitive generator
        def raw_mul(a: int, b: int) -> int:
            r = 0
            while b:
                if b & 1:
                    r ^= a
                a <<= 1
                if a & self.q:
                    a ^= poly
                b >>= 1
            return r

        def raw_pow(a: int, e: int) -> int:
            r, b = 1, a
            while e:
                if e & 1:
                    r = raw_mul(r, b)
                b = raw_mul(b, b)
                e >>= 1
            return r

        facs, tmp, d = [], self.n, 2
        while d * d <= tmp:
            if tmp % d == 0:
                facs.append(d)
                while tmp % d == 0:
                    tmp //= d
            d += 1
        if tmp > 1:
            facs.append(tmp)
        g = next(c for c in range(2, self.q) if all(raw_pow(c, self.n // f) != 1 for f in facs))
        self.exp_t, self.log_t = [0] * (2 * self.n), [-1] * self.q
        x = 1
        for i in range(self.n):
            self.exp_t[i] = self.exp_t[i + self.n] = x
            self.log_t[x] = i
            x = raw_mul(x, g)

    def mul(self, a: int, b: int) -> int:
        return 0 if (a == 0 or b == 0) else self.exp_t[self.log_t[a] + self.log_t[b]]

    def frob(self, x: int, sh: int) -> int:
        sh %= self.k
        if x <= 1 or sh == 0:
            return x
        return self.exp_t[(self.log_t[x] * (1 << sh)) % self.n]


def frob_val_min(exps: Sequence[int], k: int) -> int:
    """Exact O(k^2) cyclic-value oracle Val_min(E) (Paper 17 Theorem 5.3 & Cor. 5.4)."""
    n, c = (1 << k) - 1, [0] * k
    for e in exps:
        if e:
            e = (e % n) or n
            for j in range(k):
                if (e >> j) & 1:
                    c[j] += 1
    v = sum(c[j] << j for j in range(k))
    vm = v
    for s in range(k - 1):
        v = (v + n * c[s]) >> 1
        if v < vm:
            vm = v
    return vm


def frob_unsafe_dp(exps: Sequence[int], k: int) -> bool:
    """Reference O(2^k) bit-submask DP: True iff some nonempty bit-submask sums to 0 (mod 2^k - 1)."""
    n = (1 << k) - 1
    reach = 1
    mask_all = (1 << n) - 1
    for e in exps:
        if not e:
            continue
        e = (e % n) or n
        if e == n:
            return True
        for j in range(k):
            if (e >> j) & 1:
                sh = (1 << j) % n
                rot = ((reach << sh) | (reach >> (n - sh))) & mask_all
                if rot & 1:
                    return True
                reach |= rot
    return False


def eval_rhalf_live(gf: GF2kFrob, R: int, ops: Sequence[str], tz: Sequence[int], ty: Sequence[int]) -> List[int]:
    """Live GF(2^k) catalytic sum over lambda in GF(2^k) of R_half composed-round evaluator."""
    L = R - 2
    a_sh = lambda r, q: 0 if (r < L or r == L or q == r) else -1
    b_sh = lambda r, s: 0 if r < L else ((-1 if s == r - 1 else 0) if r == L else (0 if s == r - 1 else -1))
    sums = [0] * R
    for lam in range(gf.q):
        vals = [0] * R
        for r in range(R):
            # Sender of row r reads content cells q <= r (q == r mod 2) and history cells s < r (s != r mod 2)
            p = 1
            for q in range(r % 2, r + 1, 2):
                zq = 1 ^ gf.mul(lam, tz[q])
                p = gf.mul(p, gf.frob(zq, a_sh(r, q)))
            for s in range(1 - (r % 2), r, 2):
                ys = vals[s] ^ gf.mul(lam, ty[s])
                if ops[s] == "A":
                    p = gf.mul(p, gf.frob(ys, b_sh(r, s)))
                elif ops[s] == "X":
                    # X resets earlier content/history accumulation along the chain
                    p = gf.mul(gf.frob(1 ^ gf.mul(lam, tz[r]), a_sh(r, r)), gf.frob(ys, b_sh(r, s)))
            vals[r] = p
            sums[r] ^= p
    return sums


def run_suite_4() -> None:
    begin_suite("Suite 4: Frobenius Composed Rounds (Zeckendorf, Val_min, R_half & 2.885k+1)")
    rng = random.Random(20261704)
    fib, luc = [0, 1, 1], [2, 1]
    while len(fib) < 320:
        fib.append(fib[-1] + fib[-2])
        luc.append(luc[-1] + luc[-2])
    rstar = lambda k: next(r for r in range(1, 300) if fib[r + 3] >= (1 << k))

    # 4A. Plain Zeckendorf necessity 2^k > F_{R+2} (Theorem 5.2) & O(k^2) Val_min iff oracle (Theorem 5.3)
    for k in range(2, 9):
        n, rs = (1 << k) - 1, rstar(k)
        plain_ok = [fib[i] for i in range(1, rs + 1)]
        plain_fail = [fib[i] for i in range(1, rs + 2)]
        check(sum(plain_ok) == fib[rs + 2] - 1 <= n - 1 and sum(plain_fail) == fib[rs + 3] - 1 >= n, f"Zeckendorf k={k}")
        check((not frob_unsafe_dp(plain_ok, k)) and frob_unsafe_dp(plain_fail, k), f"Plain cap r*({k})={rs}")
        for _ in range(120):
            exps = [rng.randint(0, 3 * n) for _ in range(rng.randint(1, 2 * k + 3))]
            check((frob_val_min(exps, k) >= n) == frob_unsafe_dp(exps, k), f"Val_min iff DP k={k}")
        for x in range(1, min(n, 64)):
            for s in range(k):
                q, rem = divmod(x, 1 << s)
                rot = q + (rem << (k - s))
                check(rot * (1 << s) == x + n * rem and rot * (1 << s) >= x, f"2-adic rotation k={k}")

    # 4B. Closed-form Lucas family R_half: exact 32/96 clean-history winners in [5..100] & 31/32 under +2 threshold
    winners = [k for k in range(5, 101) if luc[rstar(k) + 1] + 1 <= (1 << k) - 2]
    winners_p2 = [k for k in range(5, 101) if luc[rstar(k) + 1] + 2 <= (1 << k) - 2]
    check(len(winners) == 32 and winners[:7] == [5, 7, 12, 14, 16, 21, 23], f"32/96 winners: {winners[:7]}")
    check(len(winners_p2) == 31 and winners_p2 == winners[1:], "31/32 winners satisfy +2 threshold (all k>=7)")

    # 4C. Live GF(32) simultaneously-dirty counterexample at k=5 vs 0/200 failures at k=7 under +2 threshold!
    gf5, gf7 = GF2kFrob(5), GF2kFrob(7)
    # Clean-history exactness at k=5 (R=7 > r*(5)=6) on all_A and random AXI schedules
    for _ in range(15):
        tz = [rng.randrange(gf5.q) for _ in range(7)]
        check(all(v == 0 for v in eval_rhalf_live(gf5, 7, ["A"] * 7, tz, [0] * 7)), "k=5 R_half clean-history exact")
    # Explicit simultaneously-dirty counterexample at k=5: tau_0..tau_6 = 1, tau'_4 = 1 -> sum != 0!
    sums_ce = eval_rhalf_live(gf5, 7, ["A"] * 7, [1] * 7, [0, 0, 0, 0, 1, 0, 0])
    check(sums_ce[6] == 1, f"Live GF(32) simultaneously-dirty k=5 counterexample (got {sums_ce[6]})")
    # At k=7 (R=10 > r*(7)=9, L_10+2 = 125 <= 126): 0/200 failures under simultaneously dirty content AND history!
    fails_k7 = 0
    for _ in range(200):
        ops7 = [rng.choice(("A", "X", "I")) for _ in range(10)]
        tz7 = [rng.randrange(gf7.q) for _ in range(10)]
        ty7 = [rng.randrange(gf7.q) for _ in range(10)]
        if any(v != 0 for v in eval_rhalf_live(gf7, 10, ops7, tz7, ty7)):
            fails_k7 += 1
    check(fails_k7 == 0, f"k=7 simultaneously-dirty R_half: {fails_k7}/200 failures (expected 0/200)")

    # 4D. Unconditional non-wrapping upper bound R < 2.885*k + 1 (Theorem 5.6)
    for k in range(2, 101):
        lim = (1 << (k - 1)) * ((1 << k) - 2)
        R = 0
        while fib[R + 2] - 1 <= lim:
            R += 1
        R -= 1
        check(1000 * R < 2885 * k + 1000 and R < 3 * k and 9 * R <= 26 * k + 87, f"Non-wrapping bound k={k}, R={R}")


def main() -> None:
    t0 = time.perf_counter()
    print("=" * 76)
    print("PAPER 17 VERIFICATION SUITE: Alternation-Trading Phase Map & Frobenius Rounds")
    print("=" * 76)
    for fn in (run_suite_1, run_suite_2, run_suite_3, run_suite_4):
        ts = time.perf_counter()
        fn()
        print(f"  [PASS] {_CUR_SUITE} ({SUITE_COUNTS[_CUR_SUITE]} checks, {time.perf_counter() - ts:.2f}s)")
    print("-" * 76)
    print(f"ALL 4 SUITES PASSED: {CHECKS_PASSED} checks in {time.perf_counter() - t0:.2f}s (EXIT 0)")
    print("=" * 76)


if __name__ == "__main__":
    main()
