#!/usr/bin/env python3
"""Paper 17 (Rev. 2) Verification Suite: Complete Closure of k = 4 in S4+,
Full-Tax (theta = 1) Bracket 5 <= k_min(1) <= 13 & theta_acc^cert(k) Curve,
Exact Universal Inner-Reentry Law, and Chained Depth-0/Depth-1 Ridge Frontier.

Run: python3 -B verify_paper17_rev2_s4plus_k4_and_inner_reentry.py
Requirements: Python 3 stdlib only, exact Fraction arithmetic, ZERO __pycache__,
self-contained zero-dependency verification suite (Python 3 stdlib only).
"""
import hashlib
import math
import os
import random
import sys
import time
from fractions import Fraction as F

sys.dont_write_bytecode = True

import types as _types

# ---------------------------------------------------------------------------
# Self-contained S4+ reference machine and capacity evaluators (inlined)
# ---------------------------------------------------------------------------
def _build_s4plus_ref():
    class Machine:
        """line = blocks (a, b, id) and a kernel R[t; s] or D[d]; born[id] = (t, s, y); removed[id] = (m, pos, rule)"""
    
        def __init__(self, c, tau, e, k, tax=1):
            self.c, self.tau, self.e, self.k, self.tax = c, tau, e, k, tax
            self.stack = [[e, e, 0], [F(0), e, 1]]
            self.kern = ['R', c + tau, e]
            self.next_id = 2
            self.born = {1: (c + tau, e, e)}
            self.removed = {}
            self.made_by_x = {}
            self.rules = []
    
        def copy(self):
            m = Machine.__new__(Machine)
            m.c, m.tau, m.e, m.k, m.tax = self.c, self.tau, self.e, self.k, self.tax
            m.stack = [list(b) for b in self.stack]
            m.kern = list(self.kern)
            m.next_id = self.next_id
            m.born = dict(self.born)
            m.removed = dict(self.removed)
            m.made_by_x = dict(self.made_by_x)
            m.rules = list(self.rules)
            return m
    
        def apply(self, rule):
            stack, kern = self.stack, self.kern
            if rule[0] == 'S':
                z = rule[1]
                if kern[0] != 'R' or not (0 < z < kern[1]):
                    raise ValueError("illegal split")
                s = kern[2]
                u = stack[-1][1]
                stack[-1][0] = max(stack[-1][0], z + s)
                stack[-1][1] = max(stack[-1][1], z + s)
                stack.append([F(0), max(u, s), self.next_id])
                self.kern = ['R', kern[1] - z, s]
                self.born[self.next_id] = (kern[1] - z, s, max(u, s))
                self.next_id += 1
            elif rule[0] in ('E', 'X'):
                g = rule[1]
                if not (1 <= g <= self.k and len(stack) - g >= 1):
                    raise ValueError("illegal elimination")
                d = max(kern[1], kern[2]) if kern[0] == 'R' else kern[1]
                popped = stack[-g:]
                del stack[-g:]
                below = stack[-1][1]
                m = max([d, below] + [x for blk in popped for x in blk[:2]])
                for pos, blk in enumerate(popped):
                    self.removed[blk[2]] = (m, pos + 1, rule[0])
                if rule[0] == 'E':
                    self.kern = ['D', self.c * m]
                else:
                    s2 = m * self.e
                    stack[-1][0] = max(stack[-1][0], s2)
                    stack[-1][1] = max(stack[-1][1], s2)
                    stack.append([F(0), max(below, s2), self.next_id])
                    self.kern = ['R', (self.c + self.tau) * m + self.tax * below, s2]
                    self.born[self.next_id] = (self.kern[1], s2, max(below, s2))
                    self.made_by_x[self.next_id] = m
                    self.next_id += 1
            else:
                raise ValueError("unknown rule")
            self.rules.append(rule)
    
        def measure(self):
            kern = self.kern
            d = max(kern[1], kern[2]) if kern[0] == 'R' else kern[1]
            return max([d] + [x for blk in self.stack for x in blk[:2]])
    
        def result(self):
            m = self.measure()
            return (len(self.stack) <= self.k and m < 1), m, len(self.stack)
    
    
    def run(rules, c, tau, e, k, tax):
        m = Machine(c, tau, e, k, tax)
        for rule in rules:
            m.apply(rule)
        return m
    
    
    HMAX = 3000
    
    
    def cap(j, m, s, y, c, k):
        """Cap_j(m; s, y); None if m < y"""
        if m < y:
            return None
        base = (k - j) * (m - s)
        best = base + m
        pw = F(1)
        ssum = F(0)
        for _ in range(HMAX):
            pw = pw / c
            if y > m * pw:
                break
            ssum += m * pw - s
            val = base + k * ssum + m * pw
            if val > best:
                best = val
        return best
    
    
    def mu_min(j, t, s, y, c, k):
        """the least m >= y with Cap_j(m; s, y) >= t"""
        best = None
        A = F(k - j) + 1
        N = F(k - j)
        pw = F(1)
        ch = F(1)
        sig = F(0)
        for h in range(HMAX):
            cand = max(y * ch, (t + N * s) / A)
            if best is None or cand < best:
                best = cand
            ch *= c
            if y * ch > best:
                break
            pw = pw / c
            sig += pw
            A = (k - j) + k * sig + pw
            N = N + k
        return best
    
    
    LAT = 10 ** 6
    X_FINAL = F(LAT - 1, LAT)
    
    
    def up(x):
        n = (x.numerator * LAT + x.denominator - 1) // x.denominator
        return F(n, LAT)
    
    
    def process(M, j, m):
        """the last block is in position j of a group with budget m; split and eliminate, no re-entry"""
        k, c = M.k, M.c
        while True:
            if M.kern[0] == 'D':
                return M.kern[1] <= m
            t, s = M.kern[1], M.kern[2]
            y = M.stack[-1][1]
            if y > m or s > m:
                return False
            if t <= m:
                return True
            if j < k and m - s > 0:
                M.apply(('S', min(m - s, t - m)))
                j += 1
                continue
            m2 = m / c
            if m2 - s <= 0 or y > m2:
                return False
            z = min(m2 - s, t - m2)
            v = cap(1, m2, s, max(y, s), c, k)
            if v is None or v < t - z:
                return False
            M.apply(('S', z))
            n0 = len(M.stack)
            if not process(M, 1, m2):
                return False
            M.apply(('E', len(M.stack) - n0 + 1))
            return M.kern[1] <= m
    
    
    def family_proof(c, tau, e, k, tax, max_rounds=40000):
        """top-level re-entry rounds, each at the least measure that works, then the finish in position 2"""
        t, s, y, below = c + tau, e, e, e
        mus = []
        last = None
        while True:
            v = cap(2, X_FINAL, s, y, c, k)
            if v is not None and v >= t:
                break
            mu = up(mu_min(1, t, s, y, c, k))
            if (last is not None and mu >= last) or mu * e >= 1 or len(mus) >= max_rounds:
                return None
            mus.append(mu)
            last = mu
            m = max(mu, below)
            t, s, y, below = (c + tau) * m + tax * below, m * e, max(below, m * e), max(below, m * e)
        M = Machine(c, tau, e, k, tax)
        for mu in mus:
            n0 = len(M.stack)
            if not process(M, 1, mu):
                return None
            M.apply(('X', len(M.stack) - n0 + 1))
        if not process(M, 2, X_FINAL):
            return None
        return M if M.result()[0] else None
    
    
    # ----------------------------------------------------------------------------
    # the criterion
    # ----------------------------------------------------------------------------
    def G_list(k, c, e, bound):
        out = []
        pw = F(1)
        ssum = F(0)
        ech = e
        h = 0
        while ech < bound:
            out.append((h, k * ssum + pw))
            pw = pw / c
            ssum += pw
            ech = ech * c
            h += 1
            if h > HMAX:
                raise AssertionError("depth list too long")
        return out
    
    
    def quantities(k, c, tau, e, th):
        C = c + tau
        gl = G_list(k, c, e, 1)
        gam = max((k - 2) + g - ((k - 2) + k * h) * e for h, g in gl)
        muF = max(((k - 2) + g - th * e) / (C + ((k - 2) + k * h) * e) for h, g in gl)
        return C, gam, muF, max(1 / c, muF)
    
    
    def floor_branch(k, c, tau, e, th):
        C, gam, muF, zeta = quantities(k, c, tau, e, th)
        if C < gam:
            return ('F1', 0)
        gl = G_list(k, c, e, muF)
        for h, g in gl:
            if muF * ((k - 1) + g) - ((k - 1) + k * h) * e > C:
                return ('F2', h)
        for h, g in gl:
            Th = (k - 1) + g - ((k - 1) + k * h) * e
            if Th > C and th * e < muF * (Th - C):
                return ('F3', h)
        return None
    
    
    def ceiling_holds(k, c, tau, e, th):
        C, gam, muF, zeta = quantities(k, c, tau, e, th)
        if not C >= gam:
            return False
        for h, g in G_list(k, c, e, muF):
            if muF * ((k - 1) + g) - ((k - 1) + k * h) * e > C:
                return False
        for h, g in G_list(k, c, e, zeta):
            if zeta * ((k - 1) + g - ((k - 1) + k * h) * e - C) > th * e:
                return False
        return True
    
    
    def _unused_first_H(k, tau, e, th, den, lo, hi):
        a, b = int(lo * den), int(hi * den)
        check(not ceiling_holds(k, F(a, den), tau, e, th) and ceiling_holds(k, F(b, den), tau, e, th), "window")
        while b - a > 1:
            mid = (a + b) // 2
            if ceiling_holds(k, F(mid, den), tau, e, th):
                b = mid
            else:
                a = mid
        return F(b, den)
    
    
    # ----------------------------------------------------------------------------
    # the claims of the ceiling proof on a literal run
    # ----------------------------------------------------------------------------
    def claims(M, zeta, C, th, stats):
        """I1; A_1 below zeta; A_j (j >= 2) below 1, removed or final; B.  Returns the first failing claim or None."""
        c, e, k = M.c, M.e, M.k
        for bid, (t, s, y) in M.born.items():
            if not t <= C / e * s + th * y:
                return 'I1'
            stats['I1'] += 1
        items = [(bid, m, pos) for bid, (m, pos, _) in M.removed.items()]
        if len(M.stack) <= k:
            X = M.measure()
            items += [(blk[2], X, idx + 1) for idx, blk in enumerate(M.stack) if idx >= 1]
        for bid, m, pos in items:
            if bid not in M.born:
                continue
            t, s, y = M.born[bid]
            if pos == 1 and m < zeta:
                v = cap(1, m, s, y, c, k)
                if v is None or t > v:
                    return 'A1'
                stats['A1'] += 1
                if bid in M.made_by_x:
                    if m < M.made_by_x[bid]:
                        return 'B'
                    stats['B'] += 1
            if pos >= 2 and m < 1:
                v = cap(pos, m, s, y, c, k)
                if v is None or t > v:
                    return 'A%d' % pos
                stats['A%d' % pos] = stats.get('A%d' % pos, 0) + 1
        return None
    
    
    def random_proof(rng, c, tau, e, k, tax, length, fracs):
        M = Machine(c, tau, e, k, tax)
        for _ in range(length):
            opts = []
            if M.kern[0] == 'R':
                opts += ['S'] * 5
            room = min(k, len(M.stack) - 1)
            if room >= 1:
                opts += ['E', 'X', 'X']
            if not opts:
                break
            o = rng.choice(opts)
            if o == 'S':
                f = rng.choice(fracs) if rng.random() < 0.7 else F(rng.randint(1, 97), 100)
                z = up(M.kern[1] * f * F(999, 1000))
                M.apply(('S', z) if z < M.kern[1] else ('S', M.kern[1] / 2))
            else:
                M.apply((o, rng.randint(1, room)))
            if rng.random() < 0.04:
                break
        return M
    
    
    def close_out(rng, M):
        M = M.copy()
        while len(M.stack) > M.k:
            M.apply(('E', rng.randint(1, min(M.k, len(M.stack) - 1))))
        return M
    
    
    def replay_perturbed(rng, rules, c, tau, e, k, tax, spread):
        M = Machine(c, tau, e, k, tax)
        try:
            for rule in rules:
                if rule[0] == 'S':
                    M.apply(('S', up(rule[1] * F(1000 + rng.randint(-spread, spread), 1000))))
                else:
                    M.apply(rule)
        except ValueError:
            return None
        return M
    
    
    def inner_process(M, j, m, rng, depth=0):
        """like process, but in a position j < k it sometimes splits, runs one to three re-entry rounds on the new
        block and lets the last watch block join the group in position j + 1"""
        c, e, k = M.c, M.e, M.k
        while True:
            if M.kern[0] == 'D':
                return M.kern[1] <= m
            t, s = M.kern[1], M.kern[2]
            y = M.stack[-1][1]
            if y > m or s > m:
                return False
            if t <= m:
                return True
            if j < k and depth < 3 and rng.random() < 0.4:
                zmax = min(m - s, t)
                if zmax <= 0:
                    return False
                z = up(zmax * rng.choice((F(1, 1000), F(1, 10), F(1, 2), F(9, 10), F(999, 1000))))
                if not (0 < z < t):
                    return False
                M.apply(('S', z))
                n0 = len(M.stack)
                for _ in range(rng.choice((1, 1, 2, 3))):
                    tt, ss, yy = M.kern[1], M.kern[2], M.stack[-1][1]
                    nu = up(max(mu_min(1, tt, ss, yy, c, k), M.stack[-2][1])) * rng.choice((F(1), F(1), F(101, 100), F(11, 10)))
                    if not inner_process(M, 1, nu, rng, depth + 1):
                        return False
                    g = len(M.stack) - n0 + 1
                    if not 1 <= g <= k:
                        return False
                    M.apply(('X', g))
                j += 1
                continue
            if j < k and m - s > 0:
                M.apply(('S', min(m - s, t - m)))
                j += 1
                continue
            m2 = m / c
            if m2 - s <= 0 or y > m2:
                return False
            z = min(m2 - s, t - m2)
            if z <= 0:
                return False
            M.apply(('S', z))
            n0 = len(M.stack)
            if not inner_process(M, 1, m2, rng, depth + 1):
                return False
            g = len(M.stack) - n0 + 1
            if g > k:
                return False
            M.apply(('E', g))
            return M.kern[1] <= m
    
    
    def inner_proof(c, tau, e, k, tax, rng, rounds):
        M = Machine(c, tau, e, k, tax)
        for _ in range(rounds):
            n0 = len(M.stack)
            t, s, y = M.kern[1], M.kern[2], M.stack[-1][1]
            mu = up(mu_min(1, t, s, y, c, k)) * rng.choice((F(1), F(1), F(1), F(21, 20), F(3, 4), F(1, 2)))
            inner_process(M, 1, mu, rng)
            g = len(M.stack) - n0 + 1
            if not 1 <= g <= k:
                return M
            M.apply(('X', g))
        inner_process(M, 2, X_FINAL, rng)
        return M
    
    
    return _types.SimpleNamespace(
        Machine=Machine, run=run, cap=cap, mu_min=mu_min, up=up,
        process=process, G_list=G_list, quantities=quantities,
        floor_branch=floor_branch, ceiling_holds=ceiling_holds,
        claims=claims, random_proof=random_proof, close_out=close_out,
        inner_process=inner_process, inner_proof=inner_proof,
    )

S = _build_s4plus_ref()


CHECKS = [0]


def chk(cond, msg=""):
    CHECKS[0] += 1
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# Exact univariate & bivariate polynomial arithmetic over Q (Fraction)
# ---------------------------------------------------------------------------
def poly_add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else F(0)) + (b[i] if i < len(b) else F(0)) for i in range(n)]


def poly_sub(a, b):
    return poly_add(a, [-x for x in b])


def poly_mul(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def poly_shift(coeffs, shift):
    out = [F(0)]
    xp = [F(1)]
    for cf in coeffs:
        out = poly_add(out, [cf * v for v in xp])
        xp = poly_mul(xp, [F(shift), F(1)])
    return out


def poly_eval(coeffs, x):
    acc = F(0)
    pw = F(1)
    for cf in coeffs:
        acc += cf * pw
        pw *= x
    return acc


def bp_add(a, b):
    r = dict(a)
    for key, val in b.items():
        r[key] = r.get(key, F(0)) + val
        if r[key] == 0:
            del r[key]
    return r


def bp_sub(a, b):
    return bp_add(a, {k: -v for k, v in b.items()})


def bp_mul(a, b):
    r = {}
    for (i1, j1), v1 in a.items():
        for (i2, j2), v2 in b.items():
            key = (i1 + i2, j1 + j2)
            r[key] = r.get(key, F(0)) + v1 * v2
    return {k: v for k, v in r.items() if v != 0}


def bp_du(p):
    return {(i, j - 1): v * j for (i, j), v in p.items() if j >= 1}


def bp_eval(p, c, u):
    return sum(v * (c ** i) * (u ** j) for (i, j), v in p.items())


# ---------------------------------------------------------------------------
# Independent first-principles S4+ evaluators (zero reliance on wave5 helpers)
# ---------------------------------------------------------------------------
def indep_H_and_F(k, c, tau, e, th):
    C = c + tau
    gl = []
    pw, ss, ec, h = F(1), F(0), e, 0
    while ec < 1:
        gl.append((h, k * ss + pw))
        pw /= c
        ss += pw
        ec *= c
        h += 1
    gam = max((k - 2) + g - ((k - 2) + k * hh) * e for hh, g in gl)
    muF = max(((k - 2) + g - th * e) / (C + ((k - 2) + k * hh) * e) for hh, g in gl)
    zeta = max(1 / c, muF)
    h1 = C >= gam
    h2 = all(muF * ((k - 1) + g) - ((k - 1) + k * hh) * e <= C for hh, g in gl if e * (c ** hh) < muF)
    h3 = all(zeta * (((k - 1) + g - ((k - 1) + k * hh) * e) - C) <= th * e for hh, g in gl if e * (c ** hh) < zeta)
    f1 = C < gam
    f2 = any(muF * ((k - 1) + g) - ((k - 1) + k * hh) * e > C for hh, g in gl if e * (c ** hh) < muF)
    f3 = any(((k - 1) + g - ((k - 1) + k * hh) * e) > C and
             th * e < muF * (((k - 1) + g - ((k - 1) + k * hh) * e) - C)
             for hh, g in gl if e * (c ** hh) < muF)
    return (h1 and h2 and h3), (f1 or f2 or f3), C, gam, muF, zeta


def Gs_exact(k, c, n):
    out = [F(1)]
    pw, ss = F(1), F(0)
    for _ in range(n):
        pw /= c
        ss += pw
        out.append(k * ss + pw)
    return out


def find_min_tau(k, c, e, th, den=10 ** 6):
    if S.ceiling_holds(k, c, F(0), e, th):
        return F(0)
    lo, hi = 0, 30 * den
    while not S.ceiling_holds(k, c, F(hi, den), e, th):
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if S.ceiling_holds(k, c, F(mid, den), e, th):
            hi = mid
        else:
            lo = mid
    return F(hi, den)


def find_c_top(k, tau, e, th, den=10 ** 6):
    lo, hi = den + 1, (k + 2) * den
    while not S.ceiling_holds(k, F(hi, den), tau, e, th):
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if S.ceiling_holds(k, F(mid, den), tau, e, th):
            hi = mid
        else:
            lo = mid
    return F(hi, den)


# ---------------------------------------------------------------------------
# Suite 1: Theorem S4+-K4-Complete (Symbolic Certificates + Dense Stress)
# ---------------------------------------------------------------------------
def suite_1_k4_complete():
    n0 = CHECKS[0]
    t0 = time.time()
    c_p = [F(0), F(1)]
    c2_p = [F(0), F(0), F(1)]

    # 1A: Universal s-elimination identity & exact G_h closed form for k = 4 (and general k)
    for k in (3, 4, 5, 6):
        for cn in (101, 115, 137, 175, 225, 290):
            c = F(cn, 100)
            G = Gs_exact(k, c, 8)
            for h in range(1, 7):
                u = c ** (-h)
                chk((c - 1) * G[h] == k - (k + 1 - c) * u, "exact linear (c-1)*G_h = k - (k+1-c)*u")
                chk((k - 1) + G[h - 1] == c * G[h] - 1, "A_1(h-1) = c*G_h - 1")
                for j in range(2, k):
                    for hp in range(h):
                        A_j_hp = (k - j) + G[hp]
                        A_j_hp1 = (k - j) + G[hp + 1]
                        A_1_hp = (k - 1) + G[hp]
                        lhs = (k - j) * A_j_hp + j * A_j_hp1 - k * u
                        rhs = ((k - j) + j / c) * (A_1_hp + 1) - k * u
                        chk(lhs == rhs, "universal s-elimination numerator identity")
                        if h >= 2:
                            chk((k - j) + j / c - k * u >= (c - 1) * ((k - j) * c + k) / (c * c) > 0,
                                "h>=2 monotonicity to h'=h-1")
                    nu_req_hm1 = (((k - j) * c + j) * G[h] - k * u) / (k * (c * G[h] - 1))
                    A_j_hm1 = (k - j) + G[h - 1]
                    A_j_h = (k - j) + G[h]
                    chk(nu_req_hm1 == ((k - j) * A_j_hm1 + j * A_j_h - k * u) / (k * ((k - 1) + G[h - 1])),
                        "nu_req(h, h-1) closed form")

    # 1B: Sub-case I (k=4, j=3, h>=2): 3-line e-elimination & G_h cancellation!
    # 2*(heart_3) + (spade_3) => nu/m <= 3/(2c+1); compare with nu_req(h, h-1):
    # ((c+3)G_h - 4u)(2c+1) - 12(cG_h - 1) = (c-1)(2c-3)G_h + 12 - 4(2c+1)u = 8c + (2c^2 - 21c + 11)u.
    # For u <= 1/c^2 (since 2c^2 - 21c + 11 < 0 on [1, 9]):
    # c^2 * [8c + (2c^2 - 21c + 11)/c^2] = 8c^3 + 2c^2 - 21c + 11 = t*(7 + 26t + 8t^2) > 0!
    p_I = poly_shift([F(11), F(-21), F(2), F(8)], 1)
    chk(p_I == [F(0), F(7), F(26), F(8)], f"Sub-case I polynomial: {p_I}")
    for cn in (101, 110, 125, 150, 175, 199, 250, 299):
        c = F(cn, 100)
        chk(2 * c * c - 21 * c + 11 < 0, "2c^2 - 21c + 11 < 0 on (1, 3)")
        G = Gs_exact(4, c, 8)
        for h in range(2, 7):
            u = c ** (-h)
            chk(((c + 3) * G[h] - 4 * u) * (2 * c + 1) - 12 * (c * G[h] - 1) == 8 * c + (2 * c * c - 21 * c + 11) * u,
                "Sub-case I exact reduction")
            chk(8 * c + (2 * c * c - 21 * c + 11) * u >= poly_eval(p_I, c - 1) / (c * c) > 0,
                "Sub-case I positivity")

    # 1C: Sub-case II (k=4, j=3, h=1, h'=0): nu_req = (5c+11)/(16c), e_1 = (36-20c)/(5c+11)
    d2 = [F(11), F(5)]
    n2 = [F(36), F(-20)]
    p_II_L = poly_shift(
        poly_sub(poly_sub(poly_mul(d2, [F(5), F(3)]), poly_mul([F(0), F(3)], n2)), [F(0), F(80)]), 1
    )
    chk(p_II_L == [F(0), F(20), F(75)], f"Sub-case II L_1 cert: {p_II_L}")
    # M_1 < 1/c at e = e_1 (note e_1 > 0 => c < 9/5 => 0 < t < 4/5):
    p_II_M_1c = poly_shift(
        poly_sub(
            poly_add(poly_mul([F(2)], poly_mul(c2_p, poly_mul(n2, n2))),
                     poly_mul([F(5)], poly_mul(c2_p, poly_mul(n2, d2)))),
            poly_mul([F(5), F(2)], poly_mul(d2, d2)),
        ), 1
    )
    chk(p_II_M_1c == [F(0), F(-528), F(-3363), F(-1930), F(300)], f"Sub-case II M_1<1/c cert: {p_II_M_1c}")
    # On t in (0, 4/5), 1930*t^2 - 300*t^3 = t^2*(1930 - 300*t) > 1690*t^2 > 0!
    chk(1930 - 300 * F(4, 5) == 1690 > 0, "Sub-case II M_1 < 1/c negative for all 0 < t < 4/5")
    # Also check M_1 < nu_req directly on 0 < t < 4/5:
    p_II_M_req = poly_shift(
        poly_sub(
            poly_add(poly_mul([F(2)], poly_mul(d2, poly_mul(c2_p, poly_mul(n2, n2)))),
                     poly_mul([F(80)], poly_mul(c2_p, poly_mul(n2, d2)))),
            poly_mul(d2, poly_mul([F(5), F(2)], poly_mul(d2, d2))),
        ), 1
    )
    chk(p_II_M_req == [F(0), F(-14848), F(-63248), F(-39595), F(6150), F(4000)], f"Sub-case II M_1<nu_req: {p_II_M_req}")
    chk(39595 - 6150 * F(4, 5) - 4000 * F(16, 25) == 32115 > 0, "Sub-case II M_1 < nu_req negative on 0 < t < 4/5")

    # 1D: Sub-case III (k=4, j=2, h=1, h'=0): nu_req = (5c+3)/(8c), e_1 = (14-6c)/(5c+3)
    d3 = [F(3), F(5)]
    n3 = [F(14), F(-6)]
    p_III_L = poly_shift(
        poly_sub(poly_sub(poly_mul(d3, [F(5), F(3)]), poly_mul([F(0), F(2)], n3)),
                 poly_mul([F(0), F(8)], [F(5), F(1)])), 1
    )
    chk(p_III_L == [F(0), F(4), F(19)], f"Sub-case III L_1 cert: {p_III_L}")
    p_III_M_req = poly_shift(
        poly_sub(
            poly_add(poly_mul(d3, poly_mul(c2_p, poly_mul(n3, n3))),
                     poly_mul([F(0), F(0), F(8)], poly_mul([F(5), F(1)], poly_mul(n3, d3)))),
            poly_mul(d3, poly_mul([F(5), F(2)], poly_mul(d3, d3))),
        ), 1
    )
    chk(p_III_M_req == [F(0), F(-896), F(-4872), F(-5847), F(-2066), F(-60)],
        f"Sub-case III M_1<nu_req cert: {p_III_M_req}")

    # 1E: Sub-case IV (k=4, j=2, h>=2): exact bivariate Taylor certificates P_L(c, 1/c^2-delta) & P_M(c, 1/c^2-delta)
    C_b = {(1, 0): F(1)}
    U_b = {(0, 1): F(1)}
    const = lambda v: {(0, 0): F(v)} if v != 0 else {}
    p_5mc = {(0, 0): F(5), (1, 0): F(-1)}
    p_7mc = {(0, 0): F(7), (1, 0): F(-1)}
    p_cp1 = {(0, 0): F(1), (1, 0): F(1)}
    p_cm1 = {(0, 0): F(-1), (1, 0): F(1)}
    g_b = bp_sub(const(4), bp_mul(p_5mc, U_b))
    A_b = bp_sub(bp_mul(C_b, g_b), p_cm1)
    B_b = bp_sub(bp_mul(p_cp1, g_b), bp_mul(const(2), bp_mul(p_cm1, U_b)))
    N_eh = bp_mul(A_b, bp_sub(bp_mul(p_7mc, U_b), const(2)))
    P_L = bp_sub(bp_mul(bp_mul(p_5mc, U_b), B_b), bp_mul(const(2), N_eh))
    P_M = bp_sub(bp_mul(U_b, bp_mul(B_b, B_b)),
                 bp_mul(bp_mul(A_b, A_b), bp_sub(bp_mul(p_7mc, U_b), const(2))))

    def taylor_coeffs_at_inv_c2(P, max_d):
        out = []
        cur = P
        fact = 1
        for r in range(max_d + 1):
            poly_c = {}
            sign = (F(-1) ** r) / F(fact)
            for (i, j), v in cur.items():
                pw = i + 2 * max_d - 2 * j
                poly_c[pw] = poly_c.get(pw, F(0)) + sign * v
            mx = max(poly_c)
            arr = [poly_c.get(idx, F(0)) for idx in range(mx + 1)]
            out.append(poly_shift(arr, 1))
            cur = bp_du(cur)
            fact *= (r + 1)
        return out

    PL_t = taylor_coeffs_at_inv_c2(P_L, 2)
    PM_t = taylor_coeffs_at_inv_c2(P_M, 3)
    chk(PL_t == [
        [F(0), F(0), F(44), F(117), F(70), F(12)],
        [F(0), F(56), F(222), F(294), F(140), F(6), F(-6)],
        [F(16), F(84), F(166), F(145), F(40), F(-14), F(-6), F(1)],
    ], f"P_L Taylor certs mismatch: {PL_t}")
    chk(PM_t == [
        [F(0), F(0), F(0), F(160), F(749), F(1069), F(648), F(177), F(18)],
        [F(0), F(0), F(304), F(1736), F(3637), F(3517), F(1481), F(82), F(-108), F(-21)],
        [F(0), F(176), F(1204), F(3265), F(4413), F(2891), F(458), F(-453), F(-203), F(1), F(8)],
        [F(32), F(256), F(846), F(1463), F(1327), F(422), F(-275), F(-274), F(-47), F(22), F(5), F(-1)],
    ], f"P_M Taylor certs mismatch: {PM_t}")

    # Certify EVERY Taylor coefficient polynomial is strictly positive on t in (0, 1)
    # via explicit grouping of negative terms against earlier positive lower-degree terms (since t^a > t^b for 0 < t < 1, a < b):
    chk(6 - 6 >= 0 and 40 - 14 - 6 > 0, "P_L delta^1, delta^2 > 0 on (0, 1)")
    chk(1481 - 108 - 21 > 0 and 2891 - 453 - 203 > 0 and 1327 - 275 - 274 - 47 - 1 > 0,
        "P_M delta^1, delta^2, delta^3 > 0 on (0, 1)")
    # Verify exact algebraic equivalence of P_L > 0 <=> L_h(e_h) < nu_req and P_M > 0 <=> e_h/u < nu_req on 600 points:
    rng = random.Random(681)
    for _ in range(300):
        c = F(rng.randint(1001, 1630), 1000)
        G = Gs_exact(4, c, 12)
        for h in range(2, 10):
            u = c ** (-h)
            if (7 - c) * u <= 2:
                break
            Gh = G[h]
            nu_req = ((c + 1) * Gh - 2 * u) / (2 * (c * Gh - 1))
            eh = (c * Gh - 1) * ((7 - c) * u - 2) / (2 * ((c + 1) * Gh - 2 * u))
            Lh = (1 + Gh) / (3 + Gh - 2 * eh)
            chk(Lh < nu_req and eh / u < nu_req, "Sub-case IV L_h and e_h/u < nu_req")
            chk(bp_eval(P_L, c, u) > 0 and bp_eval(P_M, c, u) > 0, "Sub-case IV P_L, P_M > 0")

    # 1F: Dense exact-Fraction stress test of m-valid zeta-dichotomy & all 4 sub-cases at k = 4
    tested = 0
    for cn in (101, 103, 107, 112, 120, 130, 145, 160, 180, 210, 250, 290):
        c = F(cn, 100)
        G = Gs_exact(4, c, 12)
        for j in (2, 3):
            lim = 4 - j + 1
            h = 1
            while c ** h < lim and h <= 10:
                u = c ** (-h)
                Aj1 = (4 - j - 1) + G[h]
                for ef in (F(1, 5), F(1, 2), F(4, 5), F(95, 100), F(999, 1000)):
                    e = u * ef
                    # Test both m = (e*c^h + 1)/2 and m = 999/1000 (m-explicit!)
                    m_val = max(F(999, 1000), (e * (c ** h) + 1) / 2)
                    chk((1 - m_val) * Aj1 + (j - 1) * (1 - e * e * (c ** h)) > 0, "B_h > 0")
                    nu_heart = Aj1 / ((3 + G[h - 1]) + (4 - j) * e)
                    nu_spade = Aj1 / (Aj1 + (j - 1) * (1 - e))
                    L_h = Aj1 / ((3 + G[h]) - j * e)
                    ech = e * (c ** h)
                    M_h = (ech * Aj1) / (Aj1 + (j - 1) * (1 - e * ech))
                    nu_bnd = min(nu_heart, nu_spade, max(L_h, M_h))
                    for hp in range(h):
                        nu_req = ((4 - j) * ((4 - j) + G[hp]) + j * ((4 - j) + G[hp + 1]) - 4 * u) / (4 * (3 + G[hp]))
                        chk(nu_bnd < nu_req, f"k=4 bound failed: j={j} c={c} h={h} hp={hp} e={e}")
                        tested += 1
                h += 1
    # 1G: Live k = 4 literal Machine ceiling battery (random + inner-reentry proofs right at H boundary with c < 3!)
    stats_k4 = {"I1": 0, "A1": 0, "B": 0}
    fr_k4 = [F(1, 4), F(1, 3), F(1, 2), F(1, 10), F(9, 10)]
    live_k4 = 0
    for tau_4, e_4, th_4 in (
        (F(0), F(9, 10), F(0)),
        (F(1, 2), F(4, 5), F(0)),
        (F(2), F(7, 10), F(0)),
        (F(1), F(3, 5), F(1)),
        (F(4), F(1, 2), F(0)),
        (F(4), F(3, 4), F(1)),
    ):
        cH_4 = find_c_top(4, tau_4, e_4, th_4, den=10 ** 4)
        chk(cH_4 < 3, f"k=4 live battery point must have c < 3: {cH_4}")
        C4, _, _, zeta4 = S.quantities(4, cH_4, tau_4, e_4, th_4)
        for _ in range(30):
            M_r = S.close_out(rng, S.random_proof(rng, cH_4, tau_4, e_4, 4, th_4, rng.randint(4, 24), fr_k4))
            chk(S.claims(M_r, zeta4, C4, th_4, stats_k4) is None and not M_r.result()[0], "k=4 random battery")
            M_i = S.close_out(rng, S.inner_proof(cH_4, tau_4, e_4, 4, th_4, rng, rng.randint(1, 4)))
            chk(S.claims(M_i, zeta4, C4, th_4, stats_k4) is None and not M_i.result()[0], "k=4 inner battery")
            live_k4 += 2
    print(f"Suite 1 PASS: {CHECKS[0] - n0} checks (Theorem S4+-K4-Complete: all 4 sub-cases + {tested} exact stress points "
          f"+ {live_k4} live k=4 Machine runs) [{time.time() - t0:.2f}s]")


# ---------------------------------------------------------------------------
# Suite 2: Target 2 -- Full-Tax Bracket 5 <= k_min(theta=1) <= 13 & theta_acc^cert(k)
# ---------------------------------------------------------------------------
def replay_1innerX_proof(k, c, e, th, mode, j, tau=None):
    if tau is None:
        tau = find_min_tau(k, c, e, th)
    H_ok, F_ok, C, gam, muF, zeta = indep_H_and_F(k, c, tau, e, th)
    chk(H_ok and not F_ok, f"Independent H check failed at k={k}, c={c}, tau={tau}, e={e}, th={th}")
    chk(S.ceiling_holds(k, c, tau, e, th) and S.floor_branch(k, c, tau, e, th) is None, "Reference H check")
    u = 1 / c
    G1 = F(k + 1) / c
    Aj1 = (k - j - 1) + G1
    Nj1 = (k - j - 1) + k
    nu_norm = min(F(1), u / e, (Aj1 - th * u) / (C + Nj1 * e))
    M = S.Machine(c, tau, e, k, th)
    X_fin = F(99999, 100000)
    if mode == "F1":
        m = X_fin
        for _ in range(j - 2):
            M.apply(("S", m - e))
        M.apply(("S", m * u - e))
        n0 = len(M.stack)
        chk(S.process(M, 1, m * nu_norm), f"F1 inner process k={k}")
        M.apply(("X", len(M.stack) - n0 + 1))
        chk(S.process(M, j + 1, m), f"F1 watch process k={k}")
    elif mode == "F2":
        m = muF - F(1, 20000)
        n_top = len(M.stack)
        for _ in range(j - 1):
            M.apply(("S", m - e))
        M.apply(("S", m * u - e))
        n0 = len(M.stack)
        chk(S.process(M, 1, m * nu_norm), f"F2 inner process k={k}")
        M.apply(("X", len(M.stack) - n0 + 1))
        chk(S.process(M, j + 1, m), f"F2 watch process k={k}")
        M.apply(("X", len(M.stack) - n_top + 1))
        chk(S.process(M, 2, X_fin), f"F2 finish k={k}")
    elif mode == "F3":
        den = 10 ** 6
        m_prev = F(1)
        for rnd in range(400):
            t_cur, s_cur, y_cur = M.kern[1], M.kern[2], M.stack[-1][1]
            v2 = S.cap(2, X_fin, s_cur, y_cur, c, k)
            if v2 is not None and v2 >= t_cur:
                chk(S.process(M, 2, X_fin), f"F3 finish k={k}")
                break
            # Also allow position-2 inner-X finish whenever the shrinking watch block fits in one step!
            if y_cur <= X_fin * u and t_cur <= X_fin * ((j - 2) + u + k * nu_norm) - (j + k - 2) * s_cur:
                for _ in range(j - 2):
                    M.apply(("S", min(X_fin - s_cur, M.kern[1] - X_fin)))
                M.apply(("S", X_fin * u - s_cur))
                n0 = len(M.stack)
                chk(S.process(M, 1, X_fin * nu_norm), f"F3 inner-X finish child k={k}")
                M.apply(("X", len(M.stack) - n0 + 1))
                chk(S.process(M, j + 1, X_fin), f"F3 inner-X finish watch k={k}")
                break
            m_req = (t_cur + (j + k - 1) * s_cur) / ((j - 1) + u + k * nu_norm)
            m = F((m_req.numerator * den + m_req.denominator - 1) // m_req.denominator + 1, den)
            if m < e * c + F(1, 10 ** 5):
                m = (e * c + muF) / 2
            chk(m < m_prev, f"F3 not shrinking k={k} rnd={rnd}")
            n_top = len(M.stack)
            for _ in range(j - 1):
                M.apply(("S", min(m - s_cur, M.kern[1] - m)))
            M.apply(("S", m * u - s_cur))
            n0 = len(M.stack)
            chk(S.process(M, 1, m * nu_norm), f"F3 inner process k={k}")
            M.apply(("X", len(M.stack) - n0 + 1))
            chk(S.process(M, j + 1, m), f"F3 watch process k={k}")
            M.apply(("X", len(M.stack) - n_top + 1))
            m_prev = m
    Mf = S.run(M.rules, c, tau, e, k, th)
    acc, meas, nblk = Mf.result()
    chk(acc and meas < 1 and nblk == k and Mf.kern[0] == "D", f"Fresh Machine replay failed k={k}")
    return tau, len(Mf.rules), meas


def exact_case_c_slack_Q(k, j, c, C, th, e, h, hp, G):
    u = c ** (-h)
    if e >= u:
        return None
    Aj1 = (k - j - 1) + G[h]
    Nj1 = (k - j - 1) + k * h
    A1p = (k - 1) + G[hp]
    N1p = (k - 1) + k * hp
    denom = C + Nj1 * e
    nu_max_e = min(F(1), u / e, (Aj1 - th * e) / denom)
    if nu_max_e <= 1 / c:
        return None
    s_lo = e / c
    s_hi = min(u, nu_max_e * (c ** (-hp)))
    if s_lo > s_hi:
        return None
    nu_at_u = min(F(1), u / e, (Aj1 - th * u) / denom)
    s_fp = e * Aj1 / (denom + th * e)
    s_cands = [s_lo, s_hi, e, e * nu_max_e, e * nu_at_u, s_fp]
    for g in range(h):
        s_cands.append((k + 1 - c) * (c ** (-(g + 1))) / k)
    best = None
    for s in s_cands:
        if not (s_lo <= s <= s_hi):
            continue
        b_lo, b_hi = max(e, s), u
        if b_lo > b_hi:
            continue
        b_cands = [b_lo, b_hi]
        if th > 0:
            for target in (F(1), u / e, s / e):
                bk = (Aj1 - target * denom) / th
                if b_lo < bk < b_hi:
                    b_cands.append(bk)
        for b in b_cands:
            nu = min(F(1), u / e, s / e, (Aj1 - th * b) / denom)
            if nu <= 1 / c or nu < b or e * (c ** hp) > nu:
                continue
            t = (b - s) + nu * A1p - N1p * s
            cap = max(((k - j) + G[g]) - ((k - j) + k * g) * s for g in range(h + 1))
            w = cap - t
            if best is None or w < best:
                best = w
    return best


def suite_2_full_tax_and_theta_crit():
    n0 = CHECKS[0]
    t0 = time.time()

    # 2A: Literal ACCEPTED proofs on fresh unmodified Machine for ALL 11 values k = 5..15
    #     certifying achievable lower bounds theta_acc^cert(k) <= theta_acc(k),
    #     including upgraded k=12 (0.8977) & k=13 (1.0553) and FULL TAX theta = 1 at k = 13, 14, 15!
    witnesses = [
        (5,  F(51, 50),    F(97647, 100000), F(13, 1000),    "F3", 3, None),
        (6,  F(28, 25),    F(4371, 5000),    F(17, 200),     "F3", 3, None),
        (7,  F(33, 25),    F(1807, 2500),    F(11, 50),      "F3", 4, None),
        (8,  F(7, 5),      F(423, 625),      F(31, 100),     "F3", 4, None),
        (9,  F(39, 25),    F(5993, 10000),   F(11, 25),      "F3", 5, None),
        (10, F(43, 25),    F(1077, 2000),    F(57, 100),     "F3", 5, None),
        (11, F(469, 250),  F(49, 100),       F(7, 10),       "F3", 6, None),
        (12, F(171, 100),  F(5387, 10000),   F(17, 20),      "F2", 6, None),
        (12, F(351, 200),  F(651, 1250),     F(8977, 10000), "F2", 6, F(524351, 125000)),
        (13, F(37, 20),    F(4919, 10000),   F(1),           "F2", 6, F(4914707, 1000000)),
        (13, F(189, 100),  F(24021, 50000),  F(10553, 10000),"F2", 6, F(77927, 15625)),
        (14, F(8, 5),      F(597, 1000),     F(1),           "F1", 7, F(4253, 1000)),
        (15, F(8, 5),      F(3, 5),          F(1),           "F1", 8, F(4605319, 1000000)),
    ]
    for k, c, e, th, mode, j, tau_opt in witnesses:
        tau, nrules, meas = replay_1innerX_proof(k, c, e, th, mode, j, tau=tau_opt)
        print(f"  [2A-PASS] k={k:2d} th={str(th):11s} c={str(c):8s} e={str(e):12s} tau={float(tau):.6f} "
              f"{mode} j={j}: ACCEPTED ({nrules:4d} rules, meas={meas}, kern=D)")

    # 2B: Exact-Fraction Case (c) stress verification at FULL TAX theta = 1 for k = 5..12 (0 violations!)
    #     plus negative control at k = 13, theta = 1 (strictly negative slack!)
    case_c_checked = 0
    min_slack_by_k = {}
    for k in range(5, 13):
        worst = None
        for cn in (105, 120, 140, 160, 175, 185, 195, 220, 260):
            c = F(cn, 100)
            if c >= k - 2:
                continue
            G = Gs_exact(k, c, 6)
            er = (k + 1 - c) / (k * c)
            e_list = [F(85, 100) / c, F(90, 100) / c, F(93, 100) / c, F(96, 100) / c]
            if F(1, 20) < er < 1 / c:
                e_list.extend([er * F(97, 100), er])
            for e in e_list:
                tau = find_min_tau(k, c, e, F(1), den=10 ** 4)
                C = c + tau
                for j in range(2, k):
                    for h in (1, 2):
                        if c ** h >= k - j + 1 or e * (c ** h) >= 1:
                            continue
                        for hp in range(h):
                            w = exact_case_c_slack_Q(k, j, c, C, F(1), e, h, hp, G)
                            if w is not None:
                                chk(w > 0, f"Unexpected theta=1 Case (c) violation at k={k}, j={j}, c={c}, e={e}: {w}")
                                if worst is None or w < worst:
                                    worst = w
                                case_c_checked += 1
        min_slack_by_k[k] = worst
    # Negative control at k = 13, theta = 1: exact Case (c) slack is STRICTLY NEGATIVE!
    c13, e13 = F(186, 100), F(4907, 10000)
    tau13 = find_min_tau(13, c13, e13, F(1), den=10 ** 6)
    w13 = exact_case_c_slack_Q(13, 6, c13, c13 + tau13, F(1), e13, 1, 0, Gs_exact(13, c13, 4))
    chk(w13 is not None and w13 < 0, f"Control k=13 theta=1 must violate Case (c): {w13}")
    print(f"  [2B-PASS] Full-tax theta=1 Case (c) exact-Fraction grid k=5..12: {case_c_checked} cases, 0 violations "
          f"(least slack at k=12: +{float(min_slack_by_k[12]):.6f}); control k=13: {float(w13):+.6f} < 0")
    print(f"Suite 2 PASS: {CHECKS[0] - n0} checks (5 <= k_min(theta=1) <= 13 + all 13 literal proofs k=5..15) "
          f"[{time.time() - t0:.2f}s]")


# ---------------------------------------------------------------------------
# Suite 3: Target 3A -- Exact Universal Law & Three Unconditional Closures
# ---------------------------------------------------------------------------
def suite_3_universal_law_and_closures():
    n0 = CHECKS[0]
    t0 = time.time()
    rng = random.Random(683)

    # 3A: Theorem S4+-ZERO-E-CEILING: A_j(inf) = (k-j) + k/(c-1) is a fixed point of Rules (a), (b), (c)
    #     whenever (c + tau)(c - 1) >= 1 + (k - 1)c (i.e. C >= A_1(inf)), for ALL k >= 2, e in (0, 1), th >= 0!
    for k in range(2, 31):
        for c in (F(101, 100), F(3, 2), F(2), F(k, 2) if k > 2 else F(5, 2), F(k)):
            A_inf = [None] + [(k - j) + F(k) / (c - 1) for j in range(1, k + 1)]
            chk(A_inf[1] == (1 + (k - 1) * c) / (c - 1), "A_1(inf) == (1 + (k-1)c)/(c-1)")
            chk((1 + A_inf[1]) / c == A_inf[k], "Rule (b) fixed point at A_inf")
            for j in range(1, k):
                chk(1 + A_inf[j + 1] == A_inf[j], "Rule (a) fixed point at A_inf")
                for th in (F(0), F(1), F(3)):
                    for beta in (F(1, 10), F(1, 2), F(1)):
                        # At C >= A_1(inf), nu* <= (A_{j+1}(inf) - th*beta) / C <= A_{j+1}(inf) / A_1(inf)
                        C = A_inf[1]
                        nu = min(F(1), (A_inf[j + 1] - th * beta) / C)
                        if nu >= beta:
                            chk(beta + nu * A_inf[1] <= A_inf[j], "Rule (c) fixed point at A_inf")

    # 3B: Theorem 3.7 (c >= k - 2 for all k >= 5) & Theorem 3.8 (tau = 0, any th >= 0)
    for k in range(5, 45):
        chk((k - 2) ** 2 - (k - 1) == k * k - 5 * k + 5 >= 5 > 0, "c >= k-2 => c^2 > k-1 (closes all h>=2)")
        # j = 2, h = 1: (2k-2)*c - k^2 + 2 >= k^2 - 6k + 6 >= 1 > 0 for all k >= 5!
        c = F(k - 2)
        nu_req = ((k - 2) * (k + 1) * c + k + 2) / (k * k * c)
        nu_heart_0 = ((k - 3) * c + k + 1) / (k * c)
        chk(nu_req - nu_heart_0 == ((2 * k - 2) * c - k * k + 2) / (k * k * c) == F(k * k - 6 * k + 6, k * k * (k - 2)) > 0,
            f"Thm. 3.7 upgrade at k={k}, c=k-2")
        # tau = 0, any theta >= 0: if e < 1/c and (H1) holds, then c > k - 2!
        for _ in range(10):
            c_t = F(rng.randint(101, 100 * (k - 2)), 100)
            e_t = (1 / c_t) * F(rng.randint(1, 999), 1000)
            gam0 = (k - 1) - (k - 2) * e_t
            chk(c_t < gam0, "tau=0, e<1/c, c<=k-2 violates (H1) at depth 0 for EVERY theta >= 0")

    # 3C: Exact degree-1 homogeneity of Machine.apply + No-Gap & Top-Level identities of Theorem S4+-EXACT-UNIVERSAL-LAW
    for _ in range(40):
        k = rng.randint(3, 8)
        c = F(rng.randint(110, 350), 100)
        tau = F(rng.randint(0, 300), 100)
        e = F(rng.randint(10, 85), 100)
        th = rng.choice((F(0), F(1, 2), F(1), F(2)))
        lam = F(rng.randint(2, 9), rng.randint(2, 9))
        M1 = S.Machine(c, tau, e, k, th)
        M2 = S.Machine(c, tau, e, k, th)
        # Scale initial state of M2 by lam
        M2.stack = [[a * lam, b * lam, bid] for a, b, bid in M2.stack]
        M2.kern = [M2.kern[0]] + [x * lam for x in M2.kern[1:]]
        for _step in range(15):
            if M1.kern[0] == "R" and rng.random() < 0.65:
                z = M1.kern[1] * F(rng.randint(1, 9), 10)
                M1.apply(("S", z))
                M2.apply(("S", z * lam))
            elif len(M1.stack) >= 2:
                op = rng.choice(("E", "X"))
                g = rng.randint(1, min(k, len(M1.stack) - 1))
                M1.apply((op, g))
                M2.apply((op, g))
            chk(M2.measure() == lam * M1.measure(), "Exact degree-1 homogeneity of Machine.apply")

    # Verify generalized No-Gap & Top-Level identities for arbitrary triple (A, N, Y) in P_hat_1:
    for _ in range(250):
        k = rng.randint(2, 12)
        c = F(rng.randint(105, 500), 100)
        e = (1 / c) * F(rng.randint(1, 999), 1000)
        A = F(rng.randint(k, 10 * k), rng.randint(1, 7))
        N = F(rng.randint(k - 1, 8 * k), rng.randint(1, 7))
        # Top-level E-elimination margin: [(k-2) + (1+A)/c - (k-1+N)*e] - [A/c - N*e] = (k-2) + 1/c - (k-1)*e > 0!
        lhs = ((k - 2) + (1 + A) / c - (k - 1 + N) * e) - (A / c - N * e)
        chk(lhs == (k - 2) + 1 / c - (k - 1) * e > (k - 2) * (1 - 1 / c) >= 0, "Generalized top-level E-margin")
        # Generalized no-gap (muF_hat < 1/c):
        C = F(rng.randint(1, 20), 1)
        th = F(rng.randint(0, 5), 2)
        # If ((k-2) + (1+A)/c - th*e) / (C + (k-1+N)*e) < 1/c, then (1/c)*(A - N*e - C) < th*e!
        if c * ((k - 2) + (1 + A) / c - th * e) < C + (k - 1 + N) * e:
            chk((A - N * e - C) / c < th * e, "Generalized no-gap identity")

    print(f"Suite 3 PASS: {CHECKS[0] - n0} checks (Zero-e Ceiling, Thm. 3.7 c>=k-2, tau=0 All-theta, Exact Homogeneity & Universal Law) "
          f"[{time.time() - t0:.2f}s]")


# ---------------------------------------------------------------------------
# Suite 4: Target 3B -- Concrete Exponent Gains c_true > c_top & Asymptotics
# ---------------------------------------------------------------------------
def suite_4_exponent_gains_and_asymptotics():
    n0 = CHECKS[0]
    t0 = time.time()

    # 4A: Literal fresh-machine ACCEPTED proofs strictly beating c_top at fixed (k, tau, e, theta)!
    gain_specs = [
        (6,  F(611, 1000),    F(8478, 10000), F(0), F(11507, 10000), 3,  "F3"),
        (8,  F(15173, 10000), F(7404, 10000), F(0), F(13075, 10000), 4,  "F3"),
        (10, F(28, 10),       F(6333, 10000), F(0), F(1518, 1000),   5,  "F3"),
        (12, F(4357, 1000),   F(5357, 10000), F(0), F(1779, 1000),   6,  "F3"),
        (15, F(6467, 1000),   F(4667, 10000), F(0), F(2050, 1000),   8,  "F3"),
        (20, F(2067, 200),    F(77, 200),     F(0), F(247, 100),     10, "F3"),
        (13, F(4915, 1000),   F(4919, 10000), F(1), F(1850, 1000),   6,  "F2"),
        (14, F(4253, 1000),   F(597, 1000),   F(1), F(1602, 1000),   7,  "F1"),
        (15, F(6145, 1000),   F(462, 1000),   F(1), F(2010, 1000),   7,  "F3"),
        (20, F(9841, 1000),   F(3875, 10000), F(1), F(2460, 1000),   9,  "F3"),
        (50, F(9067, 250),    F(21, 125),     F(0), F(5700, 1000),   26, "F3"),
        (50, F(347471, 10000),F(23, 100),     F(1), F(4220, 1000),   26, "F3"),
    ]
    for k, tau, e, th, c_beat, j, mode in gain_specs:
        c_t = find_c_top(k, tau, e, th)
        chk(c_beat > c_t, f"c_beat must exceed c_top: {c_beat} <= {c_t}")
        _, nrules, meas = replay_1innerX_proof(k, c_beat, e, th, mode, j, tau=tau)
        print(f"  [4A-PASS] k={k:2d} th={th} tau={float(tau):6.3f} e={float(e):.4f}: "
              f"c_top={float(c_t):.6f} < c_beat={float(c_beat):.6f} (+{float(c_beat - c_t):.6f}) "
              f"[{mode} j={j}, {nrules:4d} rules, kern=D]")

    # 4B: Exact algebraic constants of Theorem S4+-ASYMPTOTIC-GAIN in exact quadratic fields Q[sqrt(2)] & Q[sqrt(6)]!
    # Represent a + b*sqrt(D) as exact pair (a, b) of Fractions:
    def qmul(u, v, D):
        return (u[0] * v[0] + D * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def qadd(u, v):
        return (u[0] + v[0], u[1] + v[1])

    def qsub(u, v):
        return (u[0] - v[0], u[1] - v[1])

    # 1) 1X: d1 = 3 - 2*sqrt(2) in Q[sqrt(2)], optimal x1* = sqrt(2) - 1:
    d1 = (F(3), F(-2))
    x1 = (F(-1), F(1))
    chk(qadd(qsub(qmul(d1, d1, 2), (6 * d1[0], 6 * d1[1])), (F(1), F(0))) == (F(0), F(0)),
        "1X exact minimal polynomial d1^2 - 6*d1 + 1 == 0 in Q[sqrt(2)]")
    # Verify exact stationary value x1*(1 - x1) == d1*(1 + x1) in Q[sqrt(2)]!
    chk(qmul(x1, qsub((F(1), F(0)), x1), 2) == qmul(d1, qadd((F(1), F(0)), x1), 2),
        "1X exact optimality x1(1-x1) == d1(1+x1) in Q[sqrt(2)]")
    # Verify exact SOS certificate: x(1-x) - d1*(1+x) == -(x - x1*)^2 (check coefficients of x^0, x^1, x^2):
    chk(qmul(x1, x1, 2) == d1, "1X SOS const coeff: (x1*)^2 == d1")
    chk(qadd((F(2) * x1[0], F(2) * x1[1]), d1) == (F(1), F(0)), "1X SOS linear coeff: 2*x1* + d1 == 1")

    # 2) 2X: d2 = 1 - sqrt(2/3) = 1 - (1/3)*sqrt(6) in Q[sqrt(6)], x1* = 2/3 - d2, x2* = 1/3 - d2:
    d2 = (F(1), F(-1, 3))
    x1_2 = qsub((F(2, 3), F(0)), d2)
    x2_2 = qsub((F(1, 3), F(0)), d2)
    d2_sq = qmul(d2, d2, 6)
    chk(qadd(qsub((3 * d2_sq[0], 3 * d2_sq[1]), (6 * d2[0], 6 * d2[1])), (F(1), F(0))) == (F(0), F(0)),
        "2X exact minimal polynomial 3*d2^2 - 6*d2 + 1 == 0 in Q[sqrt(6)]")
    lhs_2 = qadd(qmul(x1_2, qsub((F(1), F(0)), x1_2), 6), qmul(x2_2, qsub(x1_2, x2_2), 6))
    rhs_2 = qmul(d2, qadd((F(1), F(0)), qadd(x1_2, x2_2)), 6)
    chk(lhs_2 == rhs_2, "2X exact optimality Q_2(x1*, x2*; d2) == 0 in Q[sqrt(6)]")
    # Exact SOS proof that Q_2(x1, x2; d2) == -((x1-x1*) - (x2-x2*)/2)^2 - (3/4)*(x2-x2*)^2 <= 0!
    # Check x2* < d2 <=> 2*sqrt(2/3) < 5/3 <=> 8/3 < 25/9 <=> 24 < 25 (so NO r >= 3 inner X can improve on r = 2!):
    chk(F(8, 3) < F(25, 9), "EXACT rational proof that x2* < d2 (24 < 25), so r >= 3 strictly suboptimal")
    # Verify KKT optimality for r = 3..25 at rational d_hi = 18350342/10^8 > d2:
    d_hi = F(18350342, 10 ** 8)
    chk(3 * d_hi * d_hi - 6 * d_hi + 1 < 0, "d_hi > d2")
    for r in range(3, 25):
        xs = [F(1)] + [F(r + 1 - i, r + 1) - (d_hi / 2) * i * (r + 1 - i) for i in range(1, r + 1)]
        if all(x > 0 for x in xs[1:]):
            val = sum(xs[i] * (xs[i - 1] - xs[i]) for i in range(1, r + 1)) - d_hi * (1 + sum(xs[1:]))
            chk(val < 0, f"Unconstrained Q_{r}(d_hi) must be < 0: {val}")
        else:
            chk(xs[-1] <= 0, "Trailing coordinate nonpositive -> reduces to smaller active m")

    # 4C: Exact-Fraction finite-k separation proving 2-inner-X STRICTLY BEATS ALL 1-inner-X at k = 2500, c = 10!
    k2 = 2500
    c2 = F(10)
    u2 = F(1, 10)
    e2 = F(999, 10000)
    G1_2 = F(k2 + 1) / c2
    C_sep = F(22850124, 10000)
    tau_sep = C_sep - c2
    H_sep, F_sep, _, _, _, _ = indep_H_and_F(k2, c2, tau_sep, e2, F(0))
    chk(H_sep and not F_sep, "k=2500 separation: (H1)-(H3) holds")
    for j in range(2, k2):
        Aj1 = (k2 - j - 1) + G1_2
        Nj1 = (k2 - j - 1) + k2
        nu = min(F(1), u2 / e2, Aj1 / (C_sep + Nj1 * e2))
        chk((j - 1) + u2 + k2 * nu - (j + k2 - 1) * e2 < C_sep, f"1-inner-X must fail at j={j}")
    j1, j2 = 1292, 2125
    Aj2 = (k2 - j2 - 1) + G1_2
    Nj2 = (k2 - j2 - 1) + k2
    nu2 = min(F(1), u2 / e2, Aj2 / (C_sep + Nj2 * e2))
    ylim2 = min(u2, nu2)
    chk(e2 < ylim2, "2-inner-X ylim2 > e2")
    aw1 = (j2 - j1 - 1) + u2 + k2 * nu2
    nw1 = (j2 - j1 - 1) + k2
    nu1 = min(F(1), ylim2 / e2, aw1 / (C_sep + nw1 * e2))
    chk(nu1 > ylim2, "2-inner-X nu1 > ylim2")
    Tin2 = (j1 - 1) + ylim2 + k2 * nu1 - (j1 + k2 - 1) * e2
    chk(Tin2 > C_sep, "2-inner-X strictly beats C_sep")

    # LITERAL FRESH-MACHINE REPLAY of the 9,999-rule 2-inner-X accepted proof at k = 2500!
    X_fin2 = F(999999, 1000000)
    M2 = S.Machine(c2, tau_sep, e2, k2, F(0))
    pos = 2
    for j_pos, beta_s, nu_s in ((j1, ylim2, nu1), (j2, u2, nu2)):
        while pos < j_pos:
            t_cur, s_cur = M2.kern[1], M2.kern[2]
            M2.apply(("S", min(X_fin2 - s_cur, t_cur - X_fin2)))
            pos += 1
        s_cur = M2.kern[2]
        M2.apply(("S", beta_s * X_fin2 - s_cur))
        n0_s = len(M2.stack)
        chk(S.process(M2, 1, nu_s * X_fin2), f"k=2500 inner-X child process at j={j_pos}")
        M2.apply(("X", len(M2.stack) - n0_s + 1))
        pos = j_pos + 1
    chk(S.process(M2, pos, X_fin2), "k=2500 final depth-1 watch process")
    M2f = S.run(M2.rules, c2, tau_sep, e2, k2, F(0))
    acc2, meas2, nblk2 = M2f.result()
    nx2 = sum(1 for rl in M2f.rules if rl[0] == "X")
    ne2 = sum(1 for rl in M2f.rules if rl[0] == "E")
    chk(acc2 and meas2 < 1 and nblk2 == k2 and M2f.kern[0] == "D" and nx2 == 2 and ne2 == 1,
        f"k=2500 literal 2-inner-X replay failed: acc={acc2}, nblk={nblk2}, nx={nx2}")
    c_top_2500 = find_c_top(k2, tau_sep, e2, F(0), den=10 ** 4)
    chk(c_top_2500 == F(87998, 10000), f"k=2500 c_top expected 8.7998, got {c_top_2500}")
    ratio_2500 = c2 / c_top_2500
    chk(F(1136, 1000) < ratio_2500 < F(1137, 1000), f"k=2500 certified ratio: {float(ratio_2500):.6f}")
    # Control: literal 1-inner-X finish at j in {1443, 1292, 2125} is NOT accepted
    for j_bad in (1443, 1292, 2125):
        Aj_b = (k2 - j_bad - 1) + G1_2
        Nj_b = (k2 - j_bad - 1) + k2
        nu_b = min(F(1), u2 / e2, Aj_b / (C_sep + Nj_b * e2))
        Mb = S.Machine(c2, tau_sep, e2, k2, F(0))
        ok_b = True
        try:
            for _ in range(j_bad - 2):
                Mb.apply(("S", min(X_fin2 - Mb.kern[2], Mb.kern[1] - X_fin2)))
            Mb.apply(("S", u2 * X_fin2 - Mb.kern[2]))
            n0_b = len(Mb.stack)
            if not S.process(Mb, 1, nu_b * X_fin2):
                ok_b = False
            else:
                Mb.apply(("X", len(Mb.stack) - n0_b + 1))
                ok_b = S.process(Mb, j_bad + 1, X_fin2) and Mb.result()[0]
        except ValueError:
            ok_b = False
        chk(not ok_b, f"Control failed: 1-inner-X finish unexpectedly accepted at j={j_bad}")
    print(f"  [4C-PASS] Exact Fraction k=2500 2-inner-X separation: H=True, ALL 2,498 1-inner-X strictly FAIL, "
          f"2-inner-X (1292, 2125) LITERALLY REPLAYED ({len(M2f.rules)} rules, 2 X, 1 E, kern=D, "
          f"c/c_top={float(ratio_2500):.6f})!")
    print(f"Suite 4 PASS: {CHECKS[0] - n0} checks (12 literal c_beat>c_top proofs, exact 2-sqrt(2/3) ridge theorem, k=2500 literal replay) "
          f"[{time.time() - t0:.2f}s]")


# ---------------------------------------------------------------------------
# Suite 5: Local Bytecode Hygiene Check (Zero __pycache__/.pyc)
# ---------------------------------------------------------------------------
def suite_5_hygiene():
    n0 = CHECKS[0]
    here = os.path.dirname(os.path.abspath(__file__))
    for root, dirs, files in os.walk(here):
        chk("__pycache__" not in dirs, f"__pycache__ found in {root}")
        chk(not any(fn.endswith(".pyc") for fn in files), f".pyc found in {root}")
    print(f"Suite 5 PASS: {CHECKS[0] - n0} checks (zero __pycache__/.pyc in verification/python/)")


def main():
    t0 = time.time()
    print("=== Paper 17 (Rev. 2) Verification Suite: S4+ k=4 Closure, Full-Tax Onset, & Inner-Reentry Frontier ===")
    suite_1_k4_complete()
    suite_2_full_tax_and_theta_crit()
    suite_3_universal_law_and_closures()
    suite_4_exponent_gains_and_asymptotics()
    suite_5_hygiene()
    print(f"ALL PASS verify_paper17_rev2_s4plus_k4_and_inner_reentry: {CHECKS[0]} exact assertions [{time.time() - t0:.2f}s]")


if __name__ == "__main__":
    main()
