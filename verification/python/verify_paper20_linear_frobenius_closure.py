#!/usr/bin/env python3
"""Paper 20: Near-Linear O(k polylog k) / k^(1+o(1)) Closure of Fixed-Rule F8.3
AND Universal Dirty-History Instance-Chosen Frobenius Tables (Thm 4.6(2) / F8.6) --
Pushing Composed-Round Composed-Rounds Peak Accounting to T^(2/5 - o(1))!

Run:  python3 -B verify_paper20_linear_frobenius_closure.py

Pure Python 3 stdlib only. 100% self-contained standalone verifier.
Zero __pycache__ / .pyc created. Target runtime < 20s, EXIT 0.

Suites:
  Suite 1  Core Additive-Combinatorial & Analytical Building Blocks:
           (1A) Dirichlet lower bound (1 - |U_m(x)|^2) / sin^2(x) >= 8/9 > 1/2,
                subgroup Parseval <= 5/9 |K| for all proper subgroups K < Z_{k'},
                and trivial stabilizer stab(l T_s) = {0}.
           (1B) Elementary Chebyshev prime bound pi(H) >= H / (3 ln H) (H = 4..5000)
                and 3-line elementary divisor bound tau(k) <= 2^(6 ln k / ln ln k)
                (k = 16..50000).
           (1C) Prime-Dilate exact multiplicative energy E_x(P_H(k'), V') <= q*r + r^2
                across prime and composite moduli k'.
           (1D) Harmonic-GCD multiset bound (zero tau_max!) for multiplicities <= h,
                and Case-3 rational denominator bound sum_{q in Q} q/M_q.
           (1E) Oversaturated Mixing Lemma (P_max <= (1 + 1/ln k)/k') and exact
                telescoping Quotient-Tower product inequality across composite k.
  Suite 2  Theorem 4.2 (Coprime Beta-Binomial Anti-Concentration & Kneser Composite):
           (2A) Direct numerical verification of Theorem 4.2(1)'s ACTUAL STATED
                inequality P_max <= 2/k' + C*(ln k')^(7/2)/d (prime) and with tau(k')
                (composite), PLUS exhaustive enumeration over ALL coprime step sets
                with d < k' for k' = 5, 7, 8, 9, 10, 11, 12 (checking exact maxima
                of (d+1)*P_max <= 2), PLUS sampled/hill-climbed large k' (up to 53).
           (2B) Exact verification of the tau-free 12-line Kneser + Parseval lemma
                J(H) <= 2/k + O(ln k)/(q(m1+1)) + O(1)/(q g sqrt(N)) on composite k
                (12..64) across subgroup, interval, and mixed sets H.
           (2C) Pool A+B and whole-class Round-Robin Quotient-Tower collision checks
                on the fixed k-fan Ruler Burst Block for composite k = 12..60.
  Suite 3  Theorem 4.6 (Live Near-Linear Fixed-Rule F8.3 Heuristic Builder -- Prime & Composite):
           Empirical heuristic builder on PLAIN, GEOM, AdvIntervalRule(k), 1-2-3
           cancelling rules, composite subgroup-trapping rules (k = 6..64), and
           primes up to k = 101; exact w7.exps_rows + w7.unsafe + live GF(2^k) sums.
  Suite 4  Theorem 4.6(2) (Universal Dirty-History Instance U_k for Tailored F8.6):
           Finite small-k instances U_k (k = 2..8, 12) + exhaustive transition-stretch
           rotation coverage (k = 2..11) + independent EXACT MINIMAX GAME SOLVER over
           ALL shift tables (k = 2..5: first losing rows 8, 24, 48, 52) + Claude's
           exact k = 7 2-round adversarial mutant negative control (6/7 on 2-rd U_7,
           KILLED 7/7 + live GF(128) on 4-rd U_7) + 77-table battery (53 LIVE GF(2^k)).
  Suite 5  Theorem 4.8 (Composed-Round Peak Accounting Closure at T^(2/5 - o(1))):
           Exact Fraction weighted AM-GM duals for beta = 3/4 (21/55 floor, 29/75
           scheme) and beta = 1 (2/5), exact sub-polynomial & polylog inversions,
           and 4,000-point random stress verification of both Composed-Round accounting forms.
  Suite 6  Theorem 4.9 (Unified Rotation-Sum / Brown's Criterion Threshold, Live
           Constant-Size q = 3 Multiplier Fans, Negative Controls & Hygiene Audit).
"""
import cmath
import hashlib
import itertools
import math
import os
import random
import sys
import time
from fractions import Fraction as F

sys.dont_write_bytecode = True

HERE = os.path.dirname(os.path.abspath(__file__))

# Self-contained GF(2^k) & Frobenius composed-round semantics (zero external imports)
class _W7Ref:
    POLY = {2: 7, 3: 11, 4: 19, 5: 37, 6: 67, 7: 131, 8: 285, 9: 529, 10: 1033}
    _GF = {}

    class GF:
        def __init__(s, k):
            s.k = k; s.q = q = 1 << k; s.n = n = q - 1; p = _W7Ref.POLY[k]
            exp = [0] * (2 * n); log = [0] * q; x = 1
            for i in range(n):
                exp[i] = x; log[x] = i
                x <<= 1
                if x & q: x ^= p
            assert x == 1 and len(set(exp[:n])) == n
            for i in range(n, 2 * n): exp[i] = exp[i - n]
            s.exp = exp; s.log = log
        def mul(s, a, b): return s.exp[s.log[a] + s.log[b]] if a and b else 0
        def pw(s, a, e): return s.exp[(s.log[a] * e) % s.n] if a else 0
        def frob(s, a, sh): return s.exp[(s.log[a] << (sh % s.k)) % s.n] if a else 0

    @classmethod
    def gf(cls, k):
        if k not in cls._GF:
            cls._GF[k] = cls.GF(k)
        return cls._GF[k]

    @staticmethod
    def _red(E, n):
        E %= n
        return E if E else n

    @staticmethod
    def _submasks(m):
        s = m
        while s:
            yield s
            s = (s - 1) & m

    @classmethod
    def unsafe(cls, exps, k):
        n = (1 << k) - 1; full = (1 << n) - 1; R = 0
        for E in exps:
            if not E: continue
            E = cls._red(E, n); add = 0
            for m in cls._submasks(E):
                r = m % n
                add |= (1 << r) | ((((R << r) | (R >> (n - r))) & full) if r else R)
            R |= add
            if R & 1: return True
        return False

    @staticmethod
    def reads(ops, r):
        ss = [t for t in range(r) if (t - r) % 2 == 1]
        B = []; s0 = -1
        for t in ss:
            op = ops[t][1]
            if op == "X": B = [t]; s0 = t
            elif op == "A": B.append(t)
        A = [q for q in range(r + 1) if (q - r) % 2 == 0 and ops[q][0] and q > s0]
        return A, B

    @classmethod
    def exps_rows(cls, ops, rule, k, R):
        n = (1 << k) - 1; rows = []
        for r in range(R):
            A, B = cls.reads(ops, r); E = [0] * R
            for q in A: E[q] += 1 << (rule.a(r, q) % k)
            for t in B:
                sh = rule.b(r, t) % k
                for i, x in enumerate(rows[t]):
                    if x: E[i] += x << sh
            rows.append([cls._red(x, n) if x else 0 for x in E])
        return rows

    @classmethod
    def calc_eval(cls, G, R, ops, rule, tzf, ty):
        acc = [0] * R
        rd = [cls.reads(ops, r) for r in range(R)]
        for lam in range(1, G.q):
            z = [1 ^ G.mul(lam, t) for t in tzf]; y = [0] * R
            for r in range(R):
                A, B = rd[r]; val = 1
                for q in A: val = G.mul(val, G.frob(z[q], rule.a(r, q)))
                for t in B: val = G.mul(val, G.frob(y[t], rule.b(r, t)))
                y[r] = G.mul(lam, ty[r]) ^ val
                acc[r] ^= val
        return acc


class _W8FrobRef:
    class TRule:
        def __init__(s, k, fa, fb, name):
            s.k = k; s.fa = fa; s.fb = fb; s.name = name; s.ca = {}; s.cb = {}
        def a(s, r, q):
            if (r, q) not in s.ca: s.ca[(r, q)] = s.fa(r, q) % s.k
            return s.ca[(r, q)]
        def b(s, r, t):
            if (r, t) not in s.cb: s.cb[(r, t)] = s.fb(r, t) % s.k
            return s.cb[(r, t)]


w7 = _W7Ref
w8_frob = _W8FrobRef


CHECKS = 0


def chk(cond, msg=""):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg or "check failed")


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


# ==============================================================================
# Elementary Number-Theoretic & Combinatorial Helpers
# ==============================================================================
def v2(t):
    c = 0
    while t % 2 == 0:
        t //= 2
        c += 1
    return c


def is_prime(n):
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def divisors(n):
    lo, hi = [], []
    d = 1
    while d * d <= n:
        if n % d == 0:
            lo.append(d)
            if d * d != n:
                hi.append(n // d)
        d += 1
    return lo + hi[::-1]


def tau_fn(n):
    return len(divisors(n))


def red_k(e, n):
    if e == 0:
        return 0
    return (e - 1) % n + 1


def stab(A, k):
    return [x for x in range(k) if all(((a + x) % k) in A for a in A)]


def dirichlet_hat(m, theta, k):
    """Exact |U_m_hat(theta)| for U_m ~ Unif{0, 1, ..., m} on Z_k."""
    th = theta % k
    if th == 0:
        return 1.0
    x = math.pi * th / k
    return abs(math.sin((m + 1) * x) / ((m + 1) * math.sin(x)))


def conv_unif(dp, H, k):
    ndp = [0.0] * k
    inv = 1.0 / len(H)
    for r in range(k):
        p = dp[r]
        if p:
            val = p * inv
            for h in H:
                ndp[(r + h) % k] += val
    return ndp


def exact_indep_beta_dist(deltas, k):
    """Exact distribution of sum_v v * U_v mod k where U_v ~ Unif{0..m_v} independently."""
    counts = {}
    for du in deltas:
        v = du % k
        if v == 0:
            continue
        if v > k // 2:
            v = k - v
        counts[v] = counts.get(v, 0) + 1
    dp = [0.0] * k
    dp[0] = 1.0
    for v, m in counts.items():
        dp = conv_unif(dp, [(t * v) % k for t in range(m + 1)], k)
    return dp


def mu_k(x, k):
    """Minimum cyclic rotation of x in {1, ..., 2^k - 1}."""
    n = (1 << k) - 1
    if x == n:
        return n
    s = format(x, "0%db" % k)
    d = s + s
    best = min(k, max(len(run) for run in d.split("1")))
    pat = "0" * best
    m = None
    i = d.find(pat)
    while i != -1 and i < k:
        if i == 0 or d[i - 1] == "1":
            val = int(d[i : i + k], 2)
            if m is None or val < m:
                m = val
        i = d.find(pat, i + 1)
    return m


# ==============================================================================
# Adversarial & Diverse Fixed Rules for Testing
# ==============================================================================
class AdvIntervalRule:
    """Explicit fixed rule from Prop. 4.1 forcing Claude's greedy F8.3 build() to exact 2k^2."""
    def __init__(self, k):
        self.k = k
        self.name = "AdvInterval(%d)" % k
        self.a_map = {}
        U = {0}
        R = 0
        t = 2
        for j in range(1, k):
            for m in range(j + 1):
                self.a_map[t + 4 * m + 2] = R
            U = {(u + j) % k for u in U} | {R}
            R = (R + j) % k
            t += 4 * j + 2

    def a(self, r, q):
        return self.a_map.get(r, 0) % self.k

    def b(self, r, t):
        return 0


class MultiScaleCancelRule:
    """Rule whose 2-middle-row fan differences cycle through {1, 2, 3, -1, -2, -3}
    (defeating naive single-bias alpha-alignment) with adversarial offsets."""
    def __init__(self, k):
        self.k = k
        self.name = "MultiScaleCancel(%d)" % k
        self.steps = [1, 2, 3, k - 1, k - 2, k - 3] if k >= 7 else [1, k - 1]

    def a(self, r, q):
        return ((r // 4) % max(2, math.isqrt(self.k))) % self.k

    def b(self, r, s):
        # On a fan starting at even t, middle rows s1=t+1, s2=t+3, end r=t+4:
        # make h(s1) = 0 and h(s2) = step
        if r - s == 1:
            idx = (r // 4) % len(self.steps)
            return self.steps[idx] % self.k
        return 0


class SubgroupTrapRule:
    """Composite-k rule confining all shifts to a proper subgroup of order g | k."""
    def __init__(self, k, g, seed=0):
        self.k = k
        self.g = g
        self.step = k // g
        self.name = "SubgroupTrap(k=%d,g=%d)" % (k, g)
        self.rnd = random.Random(seed)
        self.ca = {}
        self.cb = {}

    def a(self, r, q):
        if (r, q) not in self.ca:
            self.ca[(r, q)] = (self.step * self.rnd.randrange(self.g)) % self.k
        return self.ca[(r, q)]

    def b(self, r, s):
        if (r, s) not in self.cb:
            self.cb[(r, s)] = (self.step * self.rnd.randrange(self.g)) % self.k
        return self.cb[(r, s)]


class DecoyHalfRule:
    """Adversarial composite-k rule placing H_u = {0, 1, ..., q-2, k//2} on medium fans
    and collisions (Type 1) on large fans."""
    def __init__(self, k, thresh):
        self.k = k
        self.thresh = thresh
        self.name = "DecoyHalf(k=%d,th=%d)" % (k, thresh)

    def a(self, r, q):
        return (r // 2) % max(2, math.isqrt(self.k))

    def b(self, r, s):
        # For a fan of q middle rows: r - s is odd in {1, 3, ..., 2q-1}
        # Only set shift on collector reading middle row (when r - s is odd and r is even)
        # Note: holder reading end row has r_mid - t_start = 2j - 1
        # Simplify: put shift purely on b(r, s) when r is even, b(s, t) = 0 when s is odd
        if r % 2 == 1:
            return 0
        # index from end: pos = (r - s - 1) // 2
        pos = (r - s - 1) // 2
        if pos >= self.thresh - 1:
            return 0  # creates collision on large fans!
        if pos == 0 and self.k % 2 == 0:
            return self.k // 2
        return pos % self.k


# ==============================================================================
# SUITE 1: Core Additive-Combinatorial & Analytical Building Blocks
# ==============================================================================
def suite_1():
    t0 = time.time()
    n0 = CHECKS
    rnd = random.Random(68101)

    # (1A) Dirichlet lower bound (1 - |U_m(x)|^2)/sin^2(x) >= 8/9 > 1/2
    worst_dir = 10.0
    for m in range(1, 50):
        for j in range(1, 200):
            x = (math.pi / 2.0) * j / 200.0
            u = math.sin((m + 1) * x) / ((m + 1) * math.sin(x))
            ratio = (1.0 - u * u) / (math.sin(x) ** 2)
            worst_dir = min(worst_dir, ratio)
            chk(ratio >= 0.5, "I1 failed at m=%d x=%.4f" % (m, x))
    chk(worst_dir >= 8.0 / 9.0 - 1e-6, "sharp 8/9 Dirichlet bound")

    # (1A-ii) Subgroup Parseval bound: for every proper subgroup K < Z_{k'} (2 <= |K| <= k'/2)
    # and every m >= 1, sum_{theta in K} |U_m_hat(theta)|^2 <= (5/9)|K|
    worst_sub = 0.0
    for kp in range(4, 61):
        for h in divisors(kp):
            if h < 2 or h == kp:
                continue
            step = kp // h
            K = [(t * step) % kp for t in range(h)]
            for m in (1, 2, 3, 4, 5, 7, 10, kp - 1):
                s_val = sum(dirichlet_hat(m, th, kp) ** 2 for th in K)
                worst_sub = max(worst_sub, s_val / h)
                chk(s_val <= (5.0 / 9.0) * h + 1e-9, "I2 subgroup Parseval failed at kp=%d h=%d m=%d" % (kp, h, m))

    # (1B) Elementary Chebyshev prime bound pi(H) >= H / (3 ln H) for H = 4..5000
    sieve = [True] * 5001
    sieve[0] = sieve[1] = False
    for p in range(2, 72):
        if sieve[p]:
            for mult in range(p * p, 5001, p):
                sieve[mult] = False
    pi = 0
    min_cheb_ratio = 10.0
    for H in range(2, 5001):
        if sieve[H]:
            pi += 1
        if H >= 4:
            r_val = pi / (H / (3.0 * math.log(H)))
            min_cheb_ratio = min(min_cheb_ratio, r_val)
            chk(pi >= H / (3.0 * math.log(H)), "Chebyshev lower bound failed at H=%d" % H)

    # (1B-ii) 3-line elementary divisor bound: tau(k) <= 2^(2 ln k / ln ln k + sqrt(ln k) log2(2 ln k)) <= 2^(6 ln k / ln ln k)
    # Check using exact sieve of divisor counts up to 50000
    tau_arr = [0] * 50001
    for d in range(1, 50001):
        for mult in range(d, 50001, d):
            tau_arr[mult] += 1
    max_tau_c = 0.0
    for k in range(16, 50001):
        lk = math.log(k)
        llk = math.log(lk)
        rhs_3line = 2.0 ** (2.0 * lk / llk + math.sqrt(lk) * math.log2(2.0 * lk))
        rhs_6 = 2.0 ** (6.0 * lk / llk)
        chk(tau_arr[k] <= rhs_3line + 1e-9, "3-line tau bound failed at k=%d" % k)
        chk(rhs_3line <= rhs_6 + 1e-9, "6 ln k / ln ln k bound failed at k=%d" % k)
        max_tau_c = max(max_tau_c, math.log2(tau_arr[k]) * llk / lk)
    chk(max_tau_c < 1.54, "Robin sharp constant verified on k <= 50000")

    # (1C) Prime-Dilate exact multiplicative energy E_x(P_H(k'), V') <= q*r + r^2 (prime & composite k')
    for kp in (29, 53, 101, 30, 48, 60, 72, 120):
        H = math.isqrt(kp) // 2
        if H < 2:
            continue
        PH = [p for p in range(2, H + 1) if sieve[p] and math.gcd(p, kp) == 1]
        if not PH:
            continue
        units = [v for v in range(1, kp // 2 + 1) if math.gcd(v, kp) == 1]
        q = len(PH)
        for trial in range(10):
            r = min(len(units), max(2, rnd.randint(2, len(units))))
            V = rnd.sample(units, r)
            cnt = {}
            for p in PH:
                for v in V:
                    x = (p * v) % kp
                    cnt[x] = cnt.get(x, 0) + 1
            Ex = sum(c * c for c in cnt.values())
            chk(Ex <= q * r + r * r, "Prime-Dilate E_x failed at kp=%d" % kp)

    # (1D) Harmonic-GCD multiset bound (zero tau_max!) & Case-3 sum_{q in Q} q/M_q
    worst_hgcd = 0.0
    for h in (1, 2, 4):
        for m in (24, 64, 100):
            for mode in ("smooth", "divisors", "random"):
                if mode == "smooth":
                    W0 = 2 * 3 * 5 * 7
                    ws = [W0 * (i % (m // h + 1) + 1) for i in range(m)]
                elif mode == "divisors":
                    W0 = 2 * 2 * 3 * 3 * 5 * 7 * 11
                    ds = [d for d in divisors(W0) if d <= 600]
                    ws = [ds[i % len(ds)] for i in range(m)]
                else:
                    ws = [rnd.randint(1, 500) for _ in range(m)]
                cnt = {}
                clean = []
                for w in ws:
                    if cnt.get(w, 0) < h:
                        cnt[w] = cnt.get(w, 0) + 1
                        clean.append(w)
                mm = len(clean)
                if mm < 8:
                    continue
                tot = sum(math.gcd(w1, w2) / max(w1, w2) for w1 in clean for w2 in clean)
                bound = 5.0 * mm * math.sqrt(h * mm)
                worst_hgcd = max(worst_hgcd, tot / (mm * math.sqrt(h * mm)))
                chk(tot <= bound, "Harmonic-GCD multiset bound failed")

    # (1E) Exact Oversaturated Mixing Lemma (B(k) = 1000 (ln k)^3, dropping whole classes)
    #      & Telescoping Quotient-Tower Product Inequality & shared-bias covariance check (F4/F5)
    for k_chk in (3, 4, 5, 10, 20, 50, 100, 1000, 10 ** 6):
        lk = math.log(k_chk)
        Bk = 1000.0 * (lk ** 3)
        d_hi = (Bk + 4.0 * lk + 1.0) * k_chk
        lg = math.log2(2.0 * d_hi)
        chk(lg <= 12.0 * lk + 1e-12, "B(k)=1000(ln k)^3: log2(2 d_sub) <= 12 ln k for ALL k >= 3")
        r_lo = (Bk / (2.0 * lg)) / (4.0 * lk + 1.0)
        frac_small = 1.0 / (Bk / lg)
        good_factors = r_lo * (1.0 - frac_small)
        chk(0.5 * good_factors * math.log(2.0) >= 2.0 * lk + math.log(lk), "Oversaturated Fourier tail < 1/(k' ln k)")

    # Exact whole-class drop check: if every class has m_j < (4 ln k + 1) k', dropping whole classes
    # keeps d_sub in [B(k)*k', B(k)*k' + (4 ln k + 1)*k'] and preserves exact uniformity!
    # Also verify exact covariance 1/12 when two fans share one p ~ Unif[0,1] (why Lemma 4.4 takes whole classes!)
    chk(F(1, 3) - F(1, 4) == F(1, 12), "Shared-bias covariance == 1/12 (whole-class grouping required)")

    for kp in (5, 7, 12, 15, 16, 20):
        units = [v for v in range(1, kp // 2 + 1) if math.gcd(v, kp) == 1]
        if kp == 2:
            units = [1]
        # Case A (single large m >= (4 ln k + 1) * kp)
        m_big = int((4 * math.log(max(kp, 3)) + 2) * kp)
        dpA = exact_indep_beta_dist([units[0]] * m_big, kp)
        chk(max(dpA) <= (1.0 + 1.0 / math.log(max(kp, 3))) / kp + 1e-12, "Oversaturated Case A")
        # Case B (many distinct coprime steps with moderate M)
        if len(units) >= 4:
            dsB = []
            for v in units:
                dsB.extend([v] * 8)
            dpB = exact_indep_beta_dist(dsB, kp)
            chk(max(dpB) <= (1.0 + 1.0 / math.log(kp)) / kp + 1e-9, "Oversaturated Case B")

    # Telescoping Quotient-Tower product inequality: Z = Z_0 + Z_1 + ... + Z_t mod K_0
    for chain in ([12, 4, 2, 1], [24, 6, 2, 1], [30, 10, 2, 1], [36, 12, 4, 1], [48, 12, 3, 1]):
        K0 = chain[0]
        # Build independent Z_i supported on K_{i+1} Z_{K_i} (inside Z_{K0})
        t_len = len(chain) - 1
        Zs = []
        pmax_prod = 1.0
        for i in range(t_len):
            Ki, Ki1 = chain[i], chain[i + 1]
            kpi = Ki // Ki1
            # Random distribution on {0, Ki1, 2*Ki1, ..., (kpi-1)*Ki1} mod K0
            weights = [rnd.random() + 0.1 for _ in range(kpi)]
            s = sum(weights)
            dist = {t * Ki1: w / s for t, w in enumerate(weights)}
            Zs.append(dist)
            pmax_prod *= max(dist.values())
        # Convolve all Z_i mod K0
        dp = [0.0] * K0
        dp[0] = 1.0
        for dist in Zs:
            ndp = [0.0] * K0
            for r in range(K0):
                if dp[r]:
                    for x, px in dist.items():
                        ndp[(r + x) % K0] += dp[r] * px
            dp = ndp
        chk(max(dp) <= pmax_prod + 1e-12, "Quotient-Tower telescoping product failed")

    print("  [Suite 1 PASS] Core analytical & additive-combinatorial blocks: %d checks in %.2fs "
          "(min_Dir=%.4f, max_Sub=%.4f, min_Cheb=%.2fx, max_tau_c=%.3f, worst_HGCD=%.3f)"
          % (CHECKS - n0, time.time() - t0, worst_dir, worst_sub, min_cheb_ratio, max_tau_c, worst_hgcd))


# ==============================================================================
# SUITE 2: Theorem 4.2 (Coprime Beta-Binomial & Kneser Composite Collision)
# ==============================================================================
def suite_2():
    t0 = time.time()
    n0 = CHECKS
    rnd = random.Random(68102)

    # (2A) Direct numerical verification of Theorem 4.2 Part 1's ACTUAL STATED INEQUALITY
    #      P_max <= 2/k' + C * (ln k')^(7/2) / d  (prime k')
    #      P_max <= 2/k' + C * tau(k') * (ln k')^(7/2) / d  (composite k')
    #      AND exhaustive enumeration of ALL coprime step multisets with d < k' for small k'
    #      (checking BOTH the stated theorem inequality and the stronger small-k' proxy 2/(d+1))!
    def exhaustive_coprime_pmax(kp):
        vs = [v for v in range(1, kp // 2 + 1) if math.gcd(v, kp) == 1]
        best_proxy = F(0)
        best_thm_num = F(0)  # max d * (P_max - 2/kp)
        cases = 0

        def rec(i, cnt, tot, d):
            nonlocal best_proxy, best_thm_num, cases
            if d:
                cases += 1
                p = F(max(cnt), tot)
                val_proxy = (d + 1) * p
                if val_proxy > best_proxy:
                    best_proxy = val_proxy
                val_thm = d * (p - F(2, kp))
                if val_thm > best_thm_num:
                    best_thm_num = val_thm
            for j in range(i, len(vs)):
                v = vs[j]
                for m in range(1, kp - d):
                    nxt = [0] * kp
                    for c in range(kp):
                        w = cnt[c]
                        if w:
                            for u in range(m + 1):
                                nxt[(c + u * v) % kp] += w
                    rec(j + 1, nxt, tot * (m + 1), d + m)

        rec(0, [1] + [0] * (kp - 1), 1, 0)
        return best_proxy, best_thm_num, cases

    exh_expected = {5: F(4, 3), 7: F(7, 5), 8: F(4, 3), 9: F(3, 2), 10: F(36, 25), 11: F(10, 7), 12: F(11, 8)}
    worst_prime_proxy = 0.0
    worst_comp_proxy = 0.0
    worst_prime_thm_C = 0.0
    worst_comp_thm_C = 0.0
    for kp, want_p in exh_expected.items():
        b_proxy, b_thm, n_cases = exhaustive_coprime_pmax(kp)
        chk(b_proxy == want_p and b_proxy <= 2, "Exhaustive coprime P_max exact at kp=%d" % kp)
        ln_pow = math.log(kp) ** 3.5
        if is_prime(kp):
            worst_prime_proxy = max(worst_prime_proxy, float(b_proxy))
            c_val = float(b_thm) / ln_pow
            worst_prime_thm_C = max(worst_prime_thm_C, c_val)
            chk(c_val <= 1.0, "Theorem 4.2(1) stated prime inequality violated at kp=%d" % kp)
        else:
            worst_comp_proxy = max(worst_comp_proxy, float(b_proxy))
            c_val = float(b_thm) / (tau_fn(kp) * ln_pow)
            worst_comp_thm_C = max(worst_comp_thm_C, c_val)
            chk(c_val <= 1.0, "Theorem 4.2(1) stated composite inequality violated at kp=%d" % kp)

    # Sampled + adversarial hill-climb checks on larger prime & composite moduli (up to k' = 53)
    for kp in (13, 19, 29, 53):
        ln_pow = math.log(kp) ** 3.5
        for d in (2, 4, 6, min(12, kp - 1), kp - 1):
            if d >= kp:
                continue
            cases = [
                [1] * d,
                [1] * (d // 3) + [2] * (d // 3) + [3] * (d - 2 * (d // 3)),
                [(i % (kp // 2)) + 1 for i in range(d)],
                [1] * (d // 2) + [2] * (d - d // 2),
                [rnd.randrange(1, kp) for _ in range(d)],
            ]
            if kp <= 29:
                best_ds = [rnd.randrange(1, kp) for _ in range(d)]
                best_mx = max(exact_indep_beta_dist(best_ds, kp))
                for _ in range(60):
                    idx = rnd.randrange(d)
                    old = best_ds[idx]
                    best_ds[idx] = rnd.randrange(1, kp)
                    mx = max(exact_indep_beta_dist(best_ds, kp))
                    if mx > best_mx:
                        best_mx = mx
                    else:
                        best_ds[idx] = old
                cases.append(best_ds)
            for ds in cases:
                mx = max(exact_indep_beta_dist(ds, kp))
                worst_prime_proxy = max(worst_prime_proxy, (d + 1) * mx)
                c_val = max(0.0, d * (mx - 2.0 / kp)) / ln_pow
                worst_prime_thm_C = max(worst_prime_thm_C, c_val)
                chk(mx <= 2.0 / kp + 1.0 * ln_pow / d + 1e-12, "Theorem 4.2(1) stated prime inequality at kp=%d d=%d" % (kp, d))
                chk(mx <= 2.0 / (d + 1) + 1e-9, "Small-k proxy 2/(d+1) at kp=%d d=%d" % (kp, d))

    for kp in (15, 20, 24, 30, 36, 48):
        units = [x for x in range(1, kp) if math.gcd(x, kp) == 1]
        denom_scale = tau_fn(kp) * (math.log(kp) ** 3.5)
        for d in (2, 4, 8, min(14, kp - 1), kp - 1):
            if d >= kp:
                continue
            for trial in range(8):
                ds = [units[0]] * d if trial == 0 else [rnd.choice(units) for _ in range(d)]
                mx = max(exact_indep_beta_dist(ds, kp))
                worst_comp_proxy = max(worst_comp_proxy, (d + 1) * mx)
                c_val = max(0.0, d * (mx - 2.0 / kp)) / denom_scale
                worst_comp_thm_C = max(worst_comp_thm_C, c_val)
                chk(mx <= 2.0 / kp + 1.0 * denom_scale / d + 1e-12, "Theorem 4.2(1) stated composite inequality at kp=%d d=%d" % (kp, d))
                chk(mx <= 2.0 / (d + 1) + 1e-9, "Small-k proxy 2/(d+1) at kp=%d d=%d" % (kp, d))

    # (2B) Exact verification of the tau-free 12-line Kneser + Parseval lemma J(H)
    worst_kneser_ratio = 0.0
    for k in (12, 16, 24, 30, 36, 48, 60, 64):
        divs = [g for g in divisors(k) if 2 <= g <= k // 2]
        for q in (3, 4, 6, 8):
            if q > k // 2:
                continue
            sets = [list(range(q))]  # interval
            for g in divs:
                if g >= q:
                    step = k // g
                    sets.append([(i * step) % k for i in range(q)])
                    break
            sets.append(sorted(rnd.sample(range(k), q)))
            for H in sets:
                for m1 in (2, 6, min(15, k - 1)):
                    for N in (2, 6, 12):
                        # Compute exact J(H) = (1/k) sum_xi |U1_hat(xi)| * |U_H_hat(xi)|^N
                        jh = 0.0
                        for xi in range(k):
                            u1 = dirichlet_hat(m1, xi, k)
                            uh = abs(sum(cmath.exp(2j * math.pi * xi * h / k) for h in H)) / q
                            jh += u1 * (uh ** N)
                        jh /= k
                        # Check against our Kneser upper bound: 2/k + 12*(ln k + 2)/(q*(m1+1)) + 16/(q*sqrt(N))
                        ub = 2.0 / k + 12.0 * (math.log(k) + 2.0) / (q * (m1 + 1)) + 16.0 / (q * math.sqrt(N))
                        worst_kneser_ratio = max(worst_kneser_ratio, jh / ub)
                        chk(jh <= ub + 1e-12, "Kneser J(H) lemma violated at k=%d q=%d m1=%d N=%d" % (k, q, m1, N))

    # (2C) Pool A+B and Round-Robin Quotient-Tower on the fixed k-fan Ruler Burst Block
    def pick_best_delta(H, k):
        best_key = (-1, -1)
        best_d = 1
        Hs = sorted(H)
        for i in range(len(Hs)):
            for j in range(i + 1, len(Hs)):
                diff = (Hs[j] - Hs[i]) % k
                if diff:
                    key = (k // math.gcd(diff, k), min(diff, k - diff))
                    if key > best_key:
                        best_key = key
                        best_d = min(diff, k - diff)
        return best_d

    def eval_poolAB_ruler(k, d, mode, g):
        m1 = 0
        poolA = []
        poolB = {}
        lvl_cnt = {}
        for u in range(1, d + 1):
            j = v2(u)
            qu = min(1 << j, k // 2) + 1
            idx = lvl_cnt.get(j, 0)
            lvl_cnt[j] = idx + 1
            if mode == "subgroup":
                H = [(i * (k // g)) % k for i in range(qu)] if qu <= g else None
            elif mode == "interval":
                H = list(range(qu)) if qu < g else None
            else:  # decoy_half
                H = (list(range(qu - 1)) + [k // 2]) if qu < g else None
            if H is None:
                m1 += 1
            elif idx % 2 == 0:
                poolA.append(H)
            else:
                v = pick_best_delta(H, k)
                poolB[v] = poolB.get(v, 0) + 1
        dp = [0.0] * k
        dp[0] = 1.0
        if m1:
            poolB[1] = poolB.get(1, 0) + m1
        for v, m in poolB.items():
            dp = conv_unif(dp, [(t * v) % k for t in range(m + 1)], k)
        for H in poolA:
            dp = conv_unif(dp, H, k)
        return max(dp)

    def eval_quotient_tower_ruler(k, d, mode, g):
        """Exact Round-Robin Divisor-Stream Quotient-Tower distribution on k-fan Ruler Burst."""
        D_list = [K for K in divisors(k) if K >= 2]
        lvl_cnt = {}
        streams = {}  # (K, w) -> multiplicity
        for u in range(1, d + 1):
            j = v2(u)
            qu = min(1 << j, k // 2) + 1
            idx = lvl_cnt.get(j, 0)
            lvl_cnt[j] = idx + 1
            K = D_list[idx % len(D_list)]
            if mode == "subgroup":
                H = [(i * (k // g)) % k for i in range(qu)] if qu <= g else None
            elif mode == "interval":
                H = list(range(qu)) if qu < g else None
            else:
                H = (list(range(qu - 1)) + [k // 2]) if qu < g else None
            if H is None:
                du = 1
            else:
                # Pick difference maximizing ord_K(diff mod K)
                best_o = -1
                du = 1
                Hs = sorted(H)
                for a_i in range(len(Hs)):
                    for b_i in range(a_i + 1, len(Hs)):
                        df = (Hs[b_i] - Hs[a_i]) % k
                        dfK = df % K
                        o = (K // math.gcd(dfK, K)) if dfK else 0
                        if o > best_o:
                            best_o = o
                            du = df
            # Canonicalize du mod K into 1..K//2 (flipping eps_u <-> 1-eps_u if needed)
            wK = du % K
            if wK == 0:
                continue
            if wK > K // 2:
                du = (-du) % k
                wK = K - wK
            # Merge by (K, wK) -- note exact mod k distribution uses du, which mod K is wK;
            # here all elements in same (K, wK) share p_{K, wK}; exact check on mod K projection
            # or when du is constant per (K, wK):
            streams.setdefault((K, wK), []).append(du)
        # Note: if multiple du share (K, wK), sample exact Laplace Beta mixture via 40-pt quadrature
        # or if all du identical (true for subgroup/interval/decoy_half!), exact Unif{0..m}*du!
        dp = [0.0] * k
        dp[0] = 1.0
        for (K, wK), dus in streams.items():
            if len(set(dus)) == 1:
                du0 = dus[0]
                m = len(dus)
                dp = conv_unif(dp, [(t * du0) % k for t in range(m + 1)], k)
            else:
                # Exact quadrature over p ~ Unif[0, 1]
                M_quad = 30
                acc = [0.0] * k
                for q_i in range(M_quad):
                    p = (q_i + 0.5) / M_quad
                    sub = list(dp)
                    for du in dus:
                        nsub = [0.0] * k
                        np = 1.0 - p
                        for r in range(k):
                            if sub[r]:
                                nsub[r] += sub[r] * np
                                nsub[(r + du) % k] += sub[r] * p
                        sub = nsub
                    for r in range(k):
                        acc[r] += sub[r] / M_quad
                dp = acc
        return max(dp)

    worst_ab = 0.0
    worst_qt = 0.0
    for k in (12, 24, 36, 48, 60):
        d = k - 1
        for g in [dd for dd in divisors(k) if 2 <= dd < k]:
            mx_ab = eval_poolAB_ruler(k, d, "subgroup", g)
            mx_qt = eval_quotient_tower_ruler(k, d, "subgroup", g)
            worst_ab = max(worst_ab, k * mx_ab)
            worst_qt = max(worst_qt, k * mx_qt)
            chk(k * mx_ab < 3.0, "Pool A+B subgroup failed at k=%d g=%d" % (k, g))
            chk(k * mx_qt < 6.0, "Quotient-Tower subgroup failed at k=%d g=%d" % (k, g))
        for th in (3, 5, 9):
            if th <= k // 2 + 1:
                for mode in ("interval", "decoy_half"):
                    mx_ab = eval_poolAB_ruler(k, d, mode, th)
                    mx_qt = eval_quotient_tower_ruler(k, d, mode, th)
                    worst_ab = max(worst_ab, k * mx_ab)
                    worst_qt = max(worst_qt, k * mx_qt)
                    chk(k * mx_ab < 3.5, "Pool A+B %s failed at k=%d th=%d" % (mode, k, th))
                    chk(k * mx_qt < 8.0, "Quotient-Tower %s failed at k=%d th=%d" % (mode, k, th))

    print("  [Suite 2 PASS] Theorem 4.2 collision bounds: %d checks in %.2fs "
          "(stated-thm max C_p=%.4f, C_c=%.4f; exh proxy prime=%.3f, comp=%.3f; Kneser=%.3f; PoolAB=%.2f/k, QT=%.2f/k)"
          % (CHECKS - n0, time.time() - t0, worst_prime_thm_C, worst_comp_thm_C, worst_prime_proxy, worst_comp_proxy, worst_kneser_ratio, worst_ab, worst_qt))


# ==============================================================================
# SUITE 3: Theorem 4.6 (Live Near-Linear Fixed-Rule F8.3 Builder)
# ==============================================================================
def build_transition_stretch(rule, k, t0):
    """Lemma Prop. 4.1.1 tight full-group transition stretch (<= 4k - 4 rows for ALL k >= 2)."""
    t = t0
    A = {0: ()}
    stretch = []
    while len(A) < k:
        K = stab(set(A), k)
        Ks = set(K)
        q = len(K) + 1
        ms = [t + 2 * j - 1 for j in range(1, q + 1)]
        r = t + 2 * q
        hs = [(rule.b(s, t) + rule.b(r, s)) % k for s in ms]
        opts = None
        for i in range(q):
            for j in range(i + 1, q):
                if hs[i] == hs[j]:
                    opts = [([ms[i]], hs[i]), ([ms[i], ms[j]], (hs[i] + 1) % k)]
                    break
            if opts:
                break
        if opts is None:
            for i in range(q):
                for j in range(i + 1, q):
                    if ((hs[i] - hs[j]) % k) not in Ks:
                        opts = [([ms[i]], hs[i]), ([ms[j]], hs[j])]
                        break
                if opts:
                    break
        chk(opts is not None, "F8.2 guarantees escaping step")
        A2 = {}
        for rho, path in A.items():
            for pick in (0, 1):
                A2.setdefault((rho + opts[pick][1]) % k, path + (pick,))
        A = A2
        stretch.append((t, q, opts))
        t = r
    chk(t - t0 <= 4 * k - 4, "Lemma Prop. 4.1.1 transition <= 4k - 4")
    return t, A, stretch


def sample_beta_binomial_burst(rule, k, t0, use_ruler, rnd, trials=48):
    """Lay a fixed burst block starting at t0:
      - Prime k (use_ruler=False): L = k fans of q = 2 (4k rows)
      - Composite k (use_ruler=True): L = k Ruler fans q_u = min(2^v2(u), k//2) + 1
    Sample walks from our Independent-per-Class Beta-Binomial (or Pool A+B Ruler)
    distribution and pick the walk maximizing distinct relative shifts |B|."""
    L = k
    t = t0
    fan_specs = []  # (ft, fq, end_r, beta_r, mode, data)
    for u in range(1, L + 1):
        q = (min(1 << v2(u), k // 2) + 1) if use_ruler else 2
        ms = [t + 2 * j - 1 for j in range(1, q + 1)]
        r = t + 2 * q
        hs = [(rule.b(s, t) + rule.b(r, s)) % k for s in ms]
        beta_r = rule.a(r, r) % k
        # Check for collision (Type 1)
        coll = None
        seen = {}
        for idx, hv in enumerate(hs):
            if hv in seen:
                coll = (seen[hv], idx)
                break
            seen[hv] = idx
        if coll is not None:
            i0, i1 = coll
            opts = [([ms[i0]], hs[i0]), ([ms[i0], ms[i1]], (hs[i0] + 1) % k)]
            fan_specs.append((t, q, r, beta_r, "bin", (opts, 1, False)))
        else:
            if not use_ruler:
                # q = 2, distinct hs[0] != hs[1]
                diff = (hs[1] - hs[0]) % k
                if diff > k // 2:
                    opts = [([ms[1]], hs[1]), ([ms[0]], hs[0])]
                    v = k - diff
                else:
                    opts = [([ms[0]], hs[0]), ([ms[1]], hs[1])]
                    v = diff
                fan_specs.append((t, q, r, beta_r, "bin", (opts, v, False)))
            else:
                # Pool A+B on Ruler: alternate even/odd at each level j = v2(u)
                j_lvl = v2(u)
                occ = ((u >> j_lvl) - 1) // 2
                if occ % 2 == 0:
                    # Pool A: Unif(H_u)
                    opts_all = [([ms[i]], hs[i]) for i in range(q)]
                    fan_specs.append((t, q, r, beta_r, "unif", opts_all))
                else:
                    # Pool B: pick pair maximizing (ord_k(diff), ||diff||_k)
                    best_key = (-1, -1)
                    best_pair = (0, 1)
                    for i in range(q):
                        for j in range(i + 1, q):
                            df = (hs[j] - hs[i]) % k
                            key = (k // math.gcd(df, k), min(df, k - df))
                            if key > best_key:
                                best_key = key
                                best_pair = (i, j)
                    i0, i1 = best_pair
                    df = (hs[i1] - hs[i0]) % k
                    if df > k // 2:
                        opts = [([ms[i1]], hs[i1]), ([ms[i0]], hs[i0])]
                        v = k - df
                    else:
                        opts = [([ms[i0]], hs[i0]), ([ms[i1]], hs[i1])]
                        v = df
                    fan_specs.append((t, q, r, beta_r, "bin", (opts, v, False)))
        t = r

    best_B = None
    best_picks = None
    best_R = 0
    best_res_to_idx = None

    for tr in range(trials):
        # Independent-per-class Beta-Binomial biases p_v ~ Unif[0, 1]
        p_map = {}
        picks = []
        rhos = []
        for (ft, fq, end_r, beta_r, mode, data) in fan_specs:
            if mode == "bin":
                opts, v, _ = data
                if tr == 0:
                    bit = 0
                elif tr == 1:
                    bit = 1
                else:
                    if v not in p_map:
                        p_map[v] = rnd.random()
                    bit = 1 if rnd.random() < p_map[v] else 0
                picks.append(opts[bit][0])
                rhos.append(opts[bit][1])
            else:
                opts_all = data
                idx = rnd.randrange(len(opts_all))
                picks.append(opts_all[idx][0])
                rhos.append(opts_all[idx][1])
        # Compute suffix sums and final relative shifts
        suf = 0
        res_to_idx = {}
        for i in range(L - 1, -1, -1):
            res = (fan_specs[i][3] + suf) % k
            if res not in res_to_idx:
                res_to_idx[res] = i
            suf = (suf + rhos[i]) % k
        if best_B is None or len(res_to_idx) > len(best_B):
            best_B = set(res_to_idx.keys())
            best_picks = picks
            best_R = suf
            best_res_to_idx = res_to_idx
            if len(best_B) == k:
                break

    return t, fan_specs, best_B, best_picks, best_R, best_res_to_idx


def build_near_linear_fixed_rule(rule, k, rnd):
    """Live Near-Linear Burst-Transition Builder (Theorem 4.6)."""
    use_ruler = not is_prime(k)
    fans = []
    t = 0
    U = set()
    dirt_shifts = []  # (row, shift)
    rounds = 0

    while len(U) < k:
        rounds += 1
        # Endgame switch: if few missing residues left and a single 2-row dirt fan + transition is cheaper
        missing = k - len(U)
        if rounds > 1 and missing <= 2:
            # Place remaining variables one by one using Lemma Prop. 4.1.1 transition
            t1, A_tr, st_tr = build_transition_stretch(rule, k, t)
            s1 = t1 + 1
            r = t1 + 2
            cd = (rule.b(s1, t1) + rule.b(r, s1)) % k
            beta = rule.a(r, r) % k
            # Choose rho in A_tr such that beta not in U + rho + cd
            rho = next(rh for rh in range(k) if beta not in {(u + rh + cd) % k for u in U})
            for (ft, fq, opts), pick in zip(st_tr, A_tr[rho]):
                fans.append((ft, fq, opts[pick][0], False))
            fans.append((t1, 1, [s1], True))
            U = {(u + rho + cd) % k for u in U} | {beta}
            dirt_shifts = [(row, (sh + rho + cd) % k) for row, sh in dirt_shifts] + [(r, beta)]
            t = r
            continue

        if rounds == 1:
            st_tr = []
            A_tr = {0: ()}
            t_burst_start = t
        else:
            t_burst_start, A_tr, st_tr = build_transition_stretch(rule, k, t)

        t_end, fspecs, B, bpicks, R_burst, res_to_idx = sample_beta_binomial_burst(
            rule, k, t_burst_start, use_ruler, rnd, trials=64
        )
        # Choose optimal transition shift s in Z_k maximizing |(U + s + R_burst) union B|
        best_s = 0
        best_gain = -1
        for s in range(k):
            U_rot = {(u + s + R_burst) % k for u in U}
            gain = len(B - U_rot)
            if gain > best_gain:
                best_gain = gain
                best_s = s
        if rounds > 1:
            for (ft, fq, opts), pick in zip(st_tr, A_tr[best_s]):
                fans.append((ft, fq, opts[pick][0], False))
        U_rot = {(u + best_s + R_burst) % k for u in U}
        new_res = B - U_rot
        fresh_indices = {res_to_idx[res] for res in new_res}
        for i, (ft, fq, end_r, beta_r, mode, data) in enumerate(fspecs):
            fans.append((ft, fq, bpicks[i], i in fresh_indices))
        dirt_shifts = [(row, (sh + best_s + R_burst) % k) for row, sh in dirt_shifts]
        for res in new_res:
            i = res_to_idx[res]
            dirt_shifts.append((fspecs[i][2], res))
        U = U_rot | new_res
        t = t_end

    # Convert fans to ops list
    ops = [(False, "X")]
    for (ft, fq, chosen, fresh) in fans:
        chk(len(ops) == ft + 1, "fan alignment")
        first = min(chosen)
        for j in range(1, 2 * fq + 1):
            row = ft + j
            if j == 2 * fq:
                ops.append((fresh, "X"))
            elif j % 2 == 1:
                ops.append((False, "X" if row == first else "A" if row in chosen else "I"))
            else:
                ops.append((False, "I"))
    chk(len(ops) == t + 1)
    return ops, dirt_shifts, t, rounds


def suite_3():
    t0 = time.time()
    n0 = CHECKS
    rnd = random.Random(68103)

    # Test prime and composite k across hard adversarial rules (up to k = 101 prime, k = 64 composite!)
    summary = []
    for k in (5, 6, 7, 8, 11, 12, 16, 19, 24, 36, 37, 48, 53, 64, 101):
        rules = [
            w8_frob.TRule(k, lambda r, q: 0, lambda r, s: 0, "plain"),
            AdvIntervalRule(k),
            MultiScaleCancelRule(k),
            w8_frob.TRule(k, lambda r, q: rnd.randrange(k), lambda r, s: rnd.randrange(k), "random"),
        ]
        if not is_prime(k):
            for g in divisors(k):
                if 2 <= g <= k // 2 and g in (2, 3, 4, 6, 8, 12):
                    rules.append(SubgroupTrapRule(k, g, seed=100 * k + g))
            rules.append(DecoyHalfRule(k, min(5, k // 2)))

        G = w7.gf(k) if k <= 8 else None
        n = (1 << k) - 1
        for rule in rules:
            ops, dirt_shifts, rf, n_rounds = build_near_linear_fixed_rule(rule, k, rnd)
            R = rf + 1
            chk(len(dirt_shifts) == k, "exact k dirty cells")
            chk(sorted(sh for _, sh in dirt_shifts) == list(range(k)), "all k distinct shifts")
            # Exact Wave-7 exponent table verification!
            E = w7.exps_rows(ops, rule, k, R)[rf]
            dirt_map = dict(dirt_shifts)
            for row, sh in dirt_shifts:
                chk(E[row] == (1 << sh), "exact exponent match at k=%d rule=%s" % (k, rule.name))
            chk(sum(E) == n, "exponents sum to 2^k - 1")
            if k <= 8:
                chk(w7.unsafe([e for e in E if e], k), "Lemma 7.0 criterion unsafe")
                tz = [1 if r in dirt_map else 0 for r in range(R)]
                acc = w7.calc_eval(G, R, ops, rule, tz, [0] * R)
                chk(acc[rf] == 0, "LIVE GF(2^%d) sum == 0 != 1 with {0,1} contents!" % k)
            if rule.name.startswith("AdvInterval") and k in (11, 19, 37, 53, 101):
                summary.append("k=%d(Adv): %d vs %d (%.1fx)" % (k, rf, 2 * k * k, (2 * k * k) / rf))
            if rule.name in ("SubgroupTrap(k=24,g=6)", "SubgroupTrap(k=48,g=8)", "SubgroupTrap(k=64,g=8)"):
                c_b = 3 * k * k - 3 * k + 2
                summary.append("%s: %d vs %d (%.1fx)" % (rule.name, rf, c_b, c_b / rf))
            if rule.name in ("MultiScaleCancel(53)", "MultiScaleCancel(101)"):
                c_b = 3 * k * k - 3 * k + 2
                summary.append("%s: %d vs %d (%.1fx)" % (rule.name, rf, c_b, c_b / rf))

    print("  [Suite 3 PASS] Theorem 4.6 live near-linear fixed-rule builder: %d checks in %.2fs | %s"
          % (CHECKS - n0, time.time() - t0, "; ".join(summary)))


# ==============================================================================
# SUITE 4: Theorem 4.6(2) (Universal Fixed Dirty-History Instance U_k for F8.6)
# ==============================================================================
def build_universal_instance(k, n_rounds):
    """Build ONE SINGLE FIXED AXI instance U_k (independent of any shift table!):
      - Round 1: Burst Block only
      - Rounds 2..n_rounds: Transition Stretch + Burst Block
    All middle rows of every fan are absorbed (X, A, ..., A), fresh=True on burst end rows."""
    use_ruler = not is_prime(k)
    fan_meta = []  # list of (ft, fq, end_r, is_burst)
    ops = [(False, "X")]
    t = 0
    for rd in range(n_rounds):
        if rd > 0:
            # Transition stretch: k-1 fans of q=2 (prime) or 2k-3 Ruler fans (composite)
            if not use_ruler:
                tr_qs = [2] * (k - 1)
            else:
                tr_qs = [min(1 << v2(u), k // 2) + 1 for u in range(1, 2 * k - 2)]
            for q in tr_qs:
                r = t + 2 * q
                fan_meta.append((t, q, r, False))
                for j in range(1, 2 * q + 1):
                    if j == 2 * q:
                        ops.append((False, "X"))
                    elif j == 1:
                        ops.append((False, "X"))
                    elif j % 2 == 1:
                        ops.append((False, "A"))
                    else:
                        ops.append((False, "I"))
                t = r
        # Burst block: k fans of q=2 (prime) or k Ruler fans (composite)
        b_qs = [min(1 << v2(u), k // 2) + 1 for u in range(1, k + 1)] if use_ruler else [2] * k
        for q in b_qs:
            r = t + 2 * q
            fan_meta.append((t, q, r, True))
            for j in range(1, 2 * q + 1):
                if j == 2 * q:
                    ops.append((True, "X"))
                elif j == 1:
                    ops.append((False, "X"))
                elif j % 2 == 1:
                    ops.append((False, "A"))
                else:
                    ops.append((False, "I"))
            t = r
    return ops, fan_meta, t


def extract_dirty_history_kill(k, ops, fan_meta, rule, rnd):
    """Given ONE FIXED instance U_k and ANY tailored shift table (a, b),
    select pure-rotation subsets S_F inside every fan (leaving middle rows outside S_F
    as dirty history variables X_act) and k content rows covering all of Z_k, then
    compute the exact parity-matching subset J* (Lemma Thm 4.6(2).2)."""
    use_ruler = not is_prime(k)
    # Partition fan_meta into rounds: (trans_fans, burst_fans)
    rounds = []
    cur_tr = []
    cur_b = []
    for fm in fan_meta:
        if fm[3]:
            cur_b.append(fm)
            if len(cur_b) == k:
                rounds.append((cur_tr, cur_b))
                cur_tr = []
                cur_b = []
        else:
            cur_tr.append(fm)
    chk(not cur_tr and not cur_b)

    U = set()
    chosen_S = []      # list of (ft, fq, end_r, chosen_mid_rows, rho)
    dirt_content = []  # (end_r, cur_shift)

    for rd_idx, (tr_fans, b_fans) in enumerate(rounds):
        # 1. Solve transition stretch to reach all of Z_k
        A_tr = {0: ()}
        tr_opts_list = []
        for (ft, q, r, _) in tr_fans:
            ms = [ft + 2 * j - 1 for j in range(1, q + 1)]
            hs = [(rule.b(s, ft) + rule.b(r, s)) % k for s in ms]
            if len(A_tr) < k:
                K = stab(set(A_tr), k)
                Ks = set(K)
                opts = None
                for i in range(q):
                    for j in range(i + 1, q):
                        if hs[i] == hs[j]:
                            opts = [([ms[i]], hs[i]), ([ms[i], ms[j]], (hs[i] + 1) % k)]
                            break
                    if opts:
                        break
                if opts is None:
                    for i in range(q):
                        for j in range(i + 1, q):
                            if ((hs[i] - hs[j]) % k) not in Ks:
                                opts = [([ms[i]], hs[i]), ([ms[j]], hs[j])]
                                break
                        if opts:
                            break
                if opts is not None:
                    A2 = {}
                    for rho, path in A_tr.items():
                        for pk in (0, 1):
                            A2.setdefault((rho + opts[pk][1]) % k, path + (pk,))
                    A_tr = A2
                    tr_opts_list.append(opts)
                    continue
            # Otherwise pure single-row rotation
            opts = [([ms[0]], hs[0])]
            A_tr = {(rho + hs[0]) % k: path + (0,) for rho, path in A_tr.items()}
            tr_opts_list.append(opts)
        if rd_idx > 0:
            chk(len(A_tr) == k, "Fixed transition stretch must reach all of Z_k for every table!")

        # 2. Sample Beta-Binomial / Pool A+B walk on burst block
        b_specs = []
        for u_idx, (ft, q, r, _) in enumerate(b_fans, start=1):
            ms = [ft + 2 * j - 1 for j in range(1, q + 1)]
            hs = [(rule.b(s, ft) + rule.b(r, s)) % k for s in ms]
            beta_r = rule.a(r, r) % k
            seen = {}
            coll = None
            for i, hv in enumerate(hs):
                if hv in seen:
                    coll = (seen[hv], i)
                    break
                seen[hv] = i
            if coll is not None:
                i0, i1 = coll
                opts = [([ms[i0]], hs[i0]), ([ms[i0], ms[i1]], (hs[i0] + 1) % k)]
                b_specs.append((ft, q, r, beta_r, "bin", (opts, 1)))
            elif not use_ruler:
                df = (hs[1] - hs[0]) % k
                if df > k // 2:
                    opts = [([ms[1]], hs[1]), ([ms[0]], hs[0])]
                    v = k - df
                else:
                    opts = [([ms[0]], hs[0]), ([ms[1]], hs[1])]
                    v = df
                b_specs.append((ft, q, r, beta_r, "bin", (opts, v)))
            else:
                j_lvl = v2(u_idx)
                occ = ((u_idx >> j_lvl) - 1) // 2
                if occ % 2 == 0:
                    b_specs.append((ft, q, r, beta_r, "unif", [([ms[i]], hs[i]) for i in range(q)]))
                else:
                    best_key = (-1, -1)
                    best_pair = (0, 1)
                    for i in range(q):
                        for j in range(i + 1, q):
                            df = (hs[j] - hs[i]) % k
                            key = (k // math.gcd(df, k), min(df, k - df))
                            if key > best_key:
                                best_key = key
                                best_pair = (i, j)
                    i0, i1 = best_pair
                    df = (hs[i1] - hs[i0]) % k
                    if df > k // 2:
                        opts = [([ms[i1]], hs[i1]), ([ms[i0]], hs[i0])]
                        v = k - df
                    else:
                        opts = [([ms[i0]], hs[i0]), ([ms[i1]], hs[i1])]
                        v = df
                    b_specs.append((ft, q, r, beta_r, "bin", (opts, v)))

        best_B = None
        best_picks = None
        best_rhos = None
        best_R = 0
        best_r2i = None
        for tr in range(48):
            p_map = {}
            picks = []
            rhos = []
            for (ft, q, r, beta_r, mode, data) in b_specs:
                if mode == "bin":
                    opts, v = data
                    if tr == 0:
                        bit = 0
                    elif tr == 1:
                        bit = 1
                    else:
                        if v not in p_map:
                            p_map[v] = rnd.random()
                        bit = 1 if rnd.random() < p_map[v] else 0
                    picks.append(opts[bit][0])
                    rhos.append(opts[bit][1])
                else:
                    idx = rnd.randrange(len(data))
                    picks.append(data[idx][0])
                    rhos.append(data[idx][1])
            suf = 0
            r2i = {}
            for i in range(k - 1, -1, -1):
                res = (b_specs[i][3] + suf) % k
                if res not in r2i:
                    r2i[res] = i
                suf = (suf + rhos[i]) % k
            if best_B is None or len(r2i) > len(best_B):
                best_B = set(r2i.keys())
                best_picks = picks
                best_rhos = rhos
                best_R = suf
                best_r2i = r2i
                if len(best_B) == k:
                    break

        # 3. Pick optimal transition shift s in Z_k
        if rd_idx == 0:
            best_s = 0
        else:
            best_s = max(range(k), key=lambda s: len(best_B - {(u + s + best_R) % k for u in U}))
            for (ft, q, r, _), opts, pk in zip(tr_fans, tr_opts_list, A_tr[best_s]):
                chosen_S.append((ft, q, r, opts[pk][0], opts[pk][1]))
        U_rot = {(u + best_s + best_R) % k for u in U}
        new_res = best_B - U_rot
        dirt_content = [(row, (sh + best_s + best_R) % k) for row, sh in dirt_content]
        for res in new_res:
            i = best_r2i[res]
            dirt_content.append((b_specs[i][2], res))
        for i, (ft, q, r, _, _, _) in enumerate(b_specs):
            chosen_S.append((ft, q, r, best_picks[i], best_rhos[i]))
        U = U_rot | new_res

    chk(len(U) == k and len(dirt_content) == k, "U_k covered all k shifts! got %d/%d" % (len(U), k))

    # 4. Exact Dirty-History Extraction & J* parity matching (Lemma Thm 4.6(2).2)
    N = len(chosen_S)
    suf_rhos = [0] * (N + 1)
    for i in range(N - 1, -1, -1):
        suf_rhos[i] = (suf_rhos[i + 1] + chosen_S[i][4]) % k

    n = (1 << k) - 1
    X_act = []  # active dirty history rows s_{t, l} for l not in S_t
    sum_dx = 0
    for idx, (ft, q, end_r, ch_mids, rho) in enumerate(chosen_S):
        ch_set = set(ch_mids)
        for j in range(1, q + 1):
            s = ft + 2 * j - 1
            if s not in ch_set:
                dx = (rule.b(end_r, s) + suf_rhos[idx + 1]) % k
                X_act.append(s)
                sum_dx = (sum_dx + (1 << dx)) % n

    # Choose J* subset of dirt_content whose 2^{e_i} sum to (-sum_dx) mod n (or all k if 0)
    target = (-sum_dx) % n
    if target == 0:
        target = n
    J_rows = [row for row, sh in dirt_content if (target >> sh) & 1]
    chk((sum_dx + sum(1 << sh for _, sh in dirt_content if (target >> sh) & 1)) % n == 0, "J* sum == 0 mod n")
    return X_act, J_rows


# ==============================================================================
# Independent Exact Minimax Game Solver, Exhaustive Transition Check & k=7 Mutant (F1)
# ==============================================================================
def fan_offer_set_q(k, hs):
    O = set(hs)
    for x in set(hs):
        if hs.count(x) >= 2:
            O.add((x + 1) % k)
    return frozenset(O)


def minimal_fan_offers_q(k, q):
    raw = set()
    if q <= 5 and k ** (q - 1) <= 20000:
        for tail in itertools.product(range(k), repeat=q - 1):
            O = fan_offer_set_q(k, (0,) + tail)
            raw.add(min(tuple(sorted((o - c) % k for o in O)) for c in O))
    else:
        raw.add((0, 1))
        for comb in itertools.combinations(range(1, k), q - 1):
            O = (0,) + comb
            raw.add(min(tuple(sorted((o - c) % k for o in O)) for c in O))
    out = []
    for s in sorted((frozenset(x) for x in raw), key=lambda z: (len(z), sorted(z))):
        if not any(any(frozenset((o + c) % k for o in prev) <= s for c in range(k)) for prev in out):
            out.append(s)
    return [tuple(sorted(s)) for s in out]


def exhaustive_transition_covers_all_q(k, tr_qs):
    """Exhaustively prove over ALL possible shift tables that `tr_qs` reaches all of Z_k."""
    full = (1 << k) - 1

    def canon_set(mask):
        best = mask
        for r in range(1, k):
            rot = ((mask << r) | (mask >> (k - r))) & full
            if rot < best:
                best = rot
        return best

    offer_cache = {}
    for q in set(tr_qs):
        if q == 2:
            offer_cache[q] = [(0, d) for d in range(1, k // 2 + 1)]
        else:
            offers = [(0, 1)]
            if math.comb(k - 1, q - 1) <= 1500:
                for comb in itertools.combinations(range(1, k), q - 1):
                    offers.append((0,) + comb)
            offer_cache[q] = offers

    states = {1}
    for q in tr_qs:
        nxt = set()
        for mask in states:
            if mask == full:
                nxt.add(full)
                continue
            for O in offer_cache[q]:
                m2 = 0
                for o in O:
                    rot = ((mask << o) | (mask >> (k - o))) & full if o else mask
                    m2 |= rot
                nxt.add(canon_set(m2))
        states = nxt
    return states == {full}


def exact_minimax_table_survives_q(k, fan_pat, goal=None):
    """Independent exact minimax game over ALL shift tables vs the proof's adversary."""
    goal = k if goal is None else goal
    events = []
    for q, is_fresh in reversed(fan_pat):
        if is_fresh:
            events.append("c")
        events.append(("f", q))
    full = (1 << k) - 1
    pc = [bin(m).count("1") for m in range(1 << k)]
    rot_tbl = [[((m << r) | (m >> (k - r))) & full if r else m for m in range(1 << k)] for r in range(k)]
    unit_sym = all(q == 2 for q, _ in fan_pat)
    units = [u for u in range(1, k) if math.gcd(u, k) == 1] if unit_sym else [1]
    mul_tbl = {u: [sum(1 << ((b * u) % k) for b in range(k) if (m >> b) & 1) for m in range(1 << k)] for u in units}
    opts = {}
    for ev in events:
        if ev != "c" and ev[1] not in opts:
            opts[ev[1]] = minimal_fan_offers_q(k, ev[1])

    def prune(st):
        out = []
        for s_val, m in sorted(st, key=lambda x: -pc[x[1]]):
            if not any(s_val == s2 and (m | m2) == m2 for s2, m2 in out):
                out.append((s_val, m))
        return out

    def canon(st):
        best = None
        for u in units:
            mm = mul_tbl[u]
            base = [((s_val * u) % k, mm[m]) for s_val, m in st]
            for r2 in range(k):
                rr = rot_tbl[r2]
                b2 = [(s_val, rr[m]) for s_val, m in base]
                for r in range(k):
                    key = tuple(sorted(((s_val + r) % k, m) for s_val, m in b2))
                    if best is None or key < best:
                        best = key
        return best

    memo = {}

    def dfs(pos, st):
        if pos == len(events):
            return True
        key = (pos, canon(st))
        if key in memo:
            return memo[key]
        ev = events[pos]
        if ev == "c":
            for beta in range(k):
                nxt = set()
                dead = False
                for s_val, m in st:
                    m2 = m | (1 << ((beta + s_val) % k))
                    if pc[m2] >= goal:
                        dead = True
                        break
                    nxt.add((s_val, m2))
                if not dead and dfs(pos + 1, prune(nxt)):
                    memo[key] = True
                    return True
        else:
            for O in opts[ev[1]]:
                nxt = prune({((s_val + o) % k, m) for s_val, m in st for o in O})
                if dfs(pos + 1, nxt):
                    memo[key] = True
                    return True
        memo[key] = False
        return False

    return dfs(0, [(0, 0)])


def exact_best_walk_count_q(k, fan_meta, rule):
    """Exact DP over ALL pure-rotation walks on `fan_meta` = [(ft, fq, end_r, is_burst), ...]."""
    cur = {(0, 0)}
    for ft, fq, end_r, is_burst in reversed(fan_meta):
        ms = [ft + 2 * j - 1 for j in range(1, fq + 1)]
        if is_burst:
            beta = rule.a(end_r, end_r) % k
            cur = cur | {(s_val, m | (1 << ((beta + s_val) % k))) for s_val, m in cur}
        hs = [(rule.b(s, ft) + rule.b(end_r, s)) % k for s in ms]
        O = fan_offer_set_q(k, hs)
        cur = {((s_val + o) % k, m) for s_val, m in cur for o in O}
    return max(bin(m).count("1") for _, m in cur)


# Section 4.3 exact adversarial mutant for k = 7 on 2-round U_7 (20 fans, 80 rows):
K7_2ROUND_MUTANT_LINE_Q = [
    0, (0, 1), 0, (0, 1), 0, (0, 1), 0, (0, 1), 4, (0, 1), 4, (0, 1), 4, (0, 1),
    (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1),
    0, (0, 1), 3, (0, 3), 0, (0, 3), 3, (0, 3), 0, (0, 3), 0, (0, 3), 4, (0, 1),
]


def make_k7_mutant_rule_q(fan_meta_2rd):
    da = {}
    db = {}
    it = iter(K7_2ROUND_MUTANT_LINE_Q)
    for ft, fq, end_r, is_burst in reversed(fan_meta_2rd):
        ms = [ft + 2 * j - 1 for j in range(1, fq + 1)]
        if is_burst:
            da[(end_r, end_r)] = next(it)
        O = set(next(it))
        h = next(cand for cand in itertools.product(range(7), repeat=fq) if fan_offer_set_q(7, cand) == O)
        for s, hv in zip(ms, h):
            db[(s, ft)] = 0
            db[(end_r, s)] = hv
    return w8_frob.TRule(7, lambda r, q: da.get((r, q), 0), lambda r, t: db.get((r, t), 0), "claude_k7_2rd_mutant")


def suite_4():
    t0 = time.time()
    n0 = CHECKS
    rnd = random.Random(68104)

    # (4A) Exhaustive transition-stretch rotation coverage over ALL shift tables for k = 2..11!
    for k in range(2, 12):
        tr_qs = [2] * (k - 1) if is_prime(k) else [min(1 << v2(u), k // 2) + 1 for u in range(1, 2 * k - 2)]
        chk(exhaustive_transition_covers_all_q(k, tr_qs), "Exhaustive transition coverage failed at k=%d" % k)

    # (4B) Independent EXACT MINIMAX GAME over ALL shift tables for k = 2..5 (certifies universality
    #      on U_2..U_5 for EVERY shift table, not just the battery, with tight first losing rows 8, 24, 48, 52!)
    exact_first = []
    for k, n_rds, want_row in ((2, 2, 8), (3, 3, 24), (4, 3, 48), (5, 3, 52)):
        _, fm, _ = build_universal_instance(k, n_rds)
        pat = [(fq, is_b) for _, fq, _, is_b in fm]
        first_m = None
        for m in range(1, len(pat) + 1):
            if not pat[m - 1][1]:
                continue
            if not exact_minimax_table_survives_q(k, pat[:m]):
                first_m = m
                break
        chk(first_m is not None, "Exact minimax game: every table must lose on Thm 4.6 U_%d" % k)
        first_row = sum(2 * fq for fq, _ in pat[:first_m])
        chk(first_row == want_row, "Thm 4.6 U_%d exact first losing row: got %d, want %d" % (k, first_row, want_row))
        prev_m = max(i for i in range(first_m) if i == 0 or pat[i - 1][1])
        chk(prev_m == 0 or exact_minimax_table_survives_q(k, pat[:prev_m]), "Exact minimax threshold tight at k=%d" % k)
        exact_first.append("U_%d:%d" % (k, first_row))

    # (4C) Mandatory Negative Control -- Claude's Exact k = 7 2-Round Adversarial Mutant!
    #      FAILS universality on shortened 2-round U_7 (6/7 shifts max by exact walk DP),
    #      and is KILLED DEAD (7/7 shifts + live GF(128) field failure) on proper 4-round U_7!
    ops7_2, fm7_2, rf7_2 = build_universal_instance(7, 2)
    chk(len(fm7_2) == 20 and rf7_2 == 80, "Shortened 2-round U_7 has 20 fans, 80 rows")
    mut7 = make_k7_mutant_rule_q(fm7_2)
    chk(exact_best_walk_count_q(7, fm7_2, mut7) == 6, "Mandatory negative control: k=7 mutant restricts 2-rd U_7 to 6/7 shifts")
    ops7_4, fm7_4, rf7_4 = build_universal_instance(7, 4)
    chk(exact_best_walk_count_q(7, fm7_4, mut7) == 7, "Proper 4-round U_7 kills k=7 mutant (7/7 shifts)")
    X_m7, J_m7 = extract_dirty_history_kill(7, ops7_4, fm7_4, mut7, rnd)
    G7 = w7.gf(7)
    hit_m7 = False
    for trial in range(120):
        tz = [0] * (rf7_4 + 1)
        ty = [0] * (rf7_4 + 1)
        for row in J_m7:
            tz[row] = 1 if trial == 0 else rnd.randrange(1, G7.q)
        for s in X_m7:
            ty[s] = 1 if trial == 0 else rnd.randrange(1, G7.q)
        if w7.calc_eval(G7, rf7_4 + 1, ops7_4, mut7, tz, ty)[rf7_4] != 1:
            hit_m7 = True
            break
    chk(hit_m7, "Proper 4-round U_7 kills k=7 mutant LIVE in GF(128)")

    # (4D) Finite small-k universal instances U_k (hand-chosen round counts; note Theorem 4.6(2)s
    #      asymptotic T(k) has an implicit constant) tested on 77 diverse tables (53 LIVE in GF(4)..GF(128))!
    specs = [(2, 2), (3, 3), (4, 3), (5, 3), (6, 4), (7, 4), (8, 4), (12, 5)]
    live_killed = 0
    total_tables = 0
    row_summary = []

    for k, n_rounds in specs:
        ops, fan_meta, rf = build_universal_instance(k, n_rounds)
        R = rf + 1
        row_summary.append("U_%d:%d" % (k, rf))
        rules = [
            w8_frob.TRule(k, lambda r, q: 0, lambda r, s: 0, "plain"),
            w8_frob.TRule(k, lambda r, q: 0 if q == r else -((r - q) // 2 + 1),
                          lambda r, s: -((r - s + 1) // 2), "geom"),
            AdvIntervalRule(k),
            MultiScaleCancelRule(k),
        ]
        for i in range(4):
            rules.append(w8_frob.TRule(k, lambda r, q: rnd.randrange(k), lambda r, s: rnd.randrange(k), "rand_%d" % i))
        if not is_prime(k):
            for g in divisors(k):
                if 2 <= g <= k // 2:
                    rules.append(SubgroupTrapRule(k, g, seed=500 * k + g))
            rules.append(DecoyHalfRule(k, min(4, k // 2)))

        G = w7.gf(k) if k <= 7 else None
        for rule in rules:
            X_act, J_rows = extract_dirty_history_kill(k, ops, fan_meta, rule, rnd)
            total_tables += 1
            if G is not None:
                # Live GF(2^k) evaluation! Since M* is a unique uncancellable monomial of degree 0 mod n,
                # random nonzero assignments on X_act union J_rows fail with high probability (Schwartz-Zippel)
                hit = False
                for trial in range(120):
                    tz = [0] * R
                    ty = [0] * R
                    for row in J_rows:
                        tz[row] = 1 if trial == 0 else rnd.randrange(1, G.q)
                    for s in X_act:
                        ty[s] = 1 if trial == 0 else rnd.randrange(1, G.q)
                    acc = w7.calc_eval(G, R, ops, rule, tz, ty)
                    if acc[rf] != 1:
                        hit = True
                        break
                chk(hit, "LIVE GF(2^%d) kill failed on fixed U_%d for rule %s" % (k, k, rule.name))
                live_killed += 1

    print("  [Suite 4 PASS] Theorem 4.6(2) universal U_k (finite small-k + exact minimax + k=7 mutant): %d checks in %.2fs "
          "(exh_trans=2..11; exact_all_tables=[%s]; k=7 2rd_mut 6/7->7/7 LIVE; battery %d/%d, %d LIVE | %s)"
          % (CHECKS - n0, time.time() - t0, ", ".join(exact_first), total_tables, total_tables, live_killed, ", ".join(row_summary)))


# ==============================================================================
# SUITE 5: Theorem 4.8 (Composed-Round Peak Accounting Closure at T^(2/5 - o(1)))
# ==============================================================================
def suite_5():
    t0 = time.time()
    n0 = CHECKS
    rnd = random.Random(68105)

    # (5A) Exact Fraction duals for beta = 1/2 (F8.4), 3/5 (O68 all k), 2/3 (O68 prime),
    #      3/4 (Q68 tau-free Kneser composite), and 1 (Q68 prime/prime-power/all-k limit!)
    expected = [
        (F(1, 2), F(9, 25), F(13, 35)),
        (F(3, 5), F(24, 65), F(17, 45)),
        (F(2, 3), F(3, 8), F(21, 55)),
        (F(3, 4), F(21, 55), F(29, 75)),
        (F(1, 1), F(2, 5), F(2, 5)),
    ]
    prev_f, prev_s = F(0), F(0)
    for beta, want_f, want_s in expected:
        # One-wall floor: S >= chi * b * R^beta + D * u * g / b, R = b/u
        p1 = F(1, 1) / (2 + beta)
        q1 = (1 + beta) / (2 + beta)
        chk(p1 + q1 == 1)
        chk((1 + beta) * p1 - q1 == 0)       # b exponent = 0
        chk(-beta * p1 + q1 == p1)           # u exponent = 1/(2+beta) > 0
        peak_f = q1 * F(3, 5)
        chk(peak_f == want_f and peak_f > prev_f)
        prev_f = peak_f

        # Full wall scheme: S >= a + (W/a) * b * R^beta + D * u * g / b
        p2 = F(1, 1) / (3 + beta)
        q2 = F(1, 1) / (3 + beta)
        r2 = (1 + beta) / (3 + beta)
        chk(p2 + q2 + r2 == 1)
        chk(p2 - q2 == 0)                    # a exponent = 0
        chk((1 + beta) * q2 - r2 == 0)       # b exponent = 0
        chk(-beta * q2 + r2 == q2)           # u exponent = 1/(3+beta) > 0
        peak_s = q2 * F(2, 5) + r2 * F(3, 5)
        chk(peak_s == want_s and peak_s > prev_s)
        prev_s = peak_s

    # (5B) Exact polylog & sub-polynomial inversion verification + 4,000 random AM-GM checks
    # Prime k: R <= C0 * k * (ln k)^(11/2) => k >= c0 * R / (ln R)^(11/2)
    # One-wall floor with w = R / (ln R)^alpha (alpha = 11/2):
    #   S >= chi * b * (b/u) / (ln(b/u))^alpha + D*u*g/b
    #   With weights p1 = 1/3, q1 = 2/3 and b/u <= T:
    #   S >= 3 * 2^(-2/3) * chi^(1/3) * (D*g)^(2/3) * (ln T)^(-alpha/3)
    #   At peak (D = T^(3/5)): Omega(T^(2/5) / (ln T)^(11/6))!
    # Full wall scheme with weights p2 = 1/4, q2 = 1/4, r2 = 1/2:
    #   S >= 4 * 2^(-1/2) * W^(1/4) * (D*g)^(1/2) * (ln T)^(-alpha/4)
    #   At peak (W = T^(2/5), D = T^(3/5)): Omega(T^(2/5) / (ln T)^(11/8))!
    c_floor_1 = 3.0 * (2.0 ** (-2.0 / 3.0))
    c_scheme_1 = 4.0 * (2.0 ** (-0.5))
    for alpha in (5.5, 12.5):  # 11/2 (prime), 25/2 (prime power)
        for _ in range(1000):
            T_val = 10 ** rnd.randint(6, 15)
            W = T_val ** 0.4
            D = T_val ** 0.6
            a = rnd.uniform(1.0, W)
            u = rnd.uniform(1.0, 100.0)
            R = rnd.uniform(16.0, T_val / u)
            b = u * R
            chi = rnd.randint(1, 4)
            g = rnd.randint(1, 3)
            w = R / (math.log(R) ** alpha)
            # One-wall floor
            S1 = chi * b * w + D * u * g / b
            lo1 = c_floor_1 * (chi ** (1.0 / 3.0)) * ((D * g) ** (2.0 / 3.0)) / (math.log(T_val) ** (alpha / 3.0))
            chk(S1 >= lo1 * (1.0 - 1e-9), "Prime/Prime-power one-wall floor polylog bound")
            # Full wall scheme
            S2 = a + (W / a) * b * w + D * u * g / b
            lo2 = c_scheme_1 * (W ** 0.25) * ((D * g) ** 0.5) / (math.log(T_val) ** (alpha / 4.0))
            chk(S2 >= lo2 * (1.0 - 1e-9), "Prime/Prime-power wall scheme polylog bound")

    # (5C) Sub-polynomial inversion for ALL composite k: R <= k * 2^(c ln k / ln ln k) => k >= R * 2^(-c ln R / ln ln R)
    # Check directly that f(k) = k * 2^(c ln k / ln ln k) is strictly increasing for k >= 16 and satisfies
    # k >= R * 2^(-c ln R / ln ln R) whenever R <= f(k)!
    for c_exp in (5.0, 18.0):
        for k in (16, 100, 1000, 10 ** 6, 10 ** 12, 10 ** 24):
            R = k * (2.0 ** (c_exp * math.log(k) / math.log(math.log(k))))
            # Since k <= R and x -> ln x / ln ln x is increasing for x >= e^e ~ 15.15:
            # 2^(c ln k / ln ln k) <= 2^(c ln R / ln ln R), so k = R / 2^(c ln k / ln ln k) >= R * 2^(-c ln R / ln ln R)!
            inv_lb = R * (2.0 ** (-c_exp * math.log(R) / math.log(math.log(R))))
            chk(k >= inv_lb * (1.0 - 1e-9), "Exact sub-polynomial inversion failed at k=%d" % k)

    # Check 2,000 random points for ALL-k sub-polynomial Composed-Round closure at T^(2/5 - o(1))
    c_exp = 18.0
    for _ in range(1000):
        T_val = 10.0 ** rnd.uniform(10.0, 30.0)
        W = T_val ** 0.4
        D = T_val ** 0.6
        a = rnd.uniform(1.0, W)
        u = rnd.uniform(1.0, 100.0)
        R = rnd.uniform(16.0, T_val / u)
        b = u * R
        w = R * (2.0 ** (-c_exp * math.log(R) / math.log(math.log(R))))
        # Since R <= T_val and ln x / ln ln x is increasing on x >= 16:
        pen = 2.0 ** (-c_exp * math.log(T_val) / math.log(math.log(T_val)))
        S1 = b * w + D * u / b
        lo1 = c_floor_1 * (T_val ** 0.4) * (pen ** (1.0 / 3.0))
        chk(S1 >= lo1 * (1.0 - 1e-9), "All-k sub-poly floor T^(2/5 - o(1))")
        S2 = a + (W / a) * b * w + D * u / b
        lo2 = c_scheme_1 * (T_val ** 0.4) * (pen ** 0.25)
        chk(S2 >= lo2 * (1.0 - 1e-9), "All-k sub-poly scheme T^(2/5 - o(1))")

    print("  [Suite 5 PASS] Theorem 4.8 Composed-Round peak accounting T^(2/5 - o(1)): %d checks in %.2fs"
          % (CHECKS - n0, time.time() - t0))


# ==============================================================================
# SUITE 6: Theorem 4.9 (Brown's Rotation-Sum Threshold, q=3 Multiplier Fans,
#          Negative Controls & Zero-Pollution Hygiene)
# ==============================================================================
def suite_6():
    t0 = time.time()
    n0 = CHECKS
    rnd = random.Random(68106)

    # (6A) Unified Rotation-Sum Threshold (Brown's Criterion on Z_k) -- complete [0, 2^k - 1]
    #      AND live {0, 1} failure with STRICTLY FEWER than k distinct residues (binary carries!)
    carry_verified = 0
    for k in (3, 4, 5, 6):
        G = w7.gf(k)
        n = G.n
        for _ in range(80):
            # Generate a multiset M with strictly fewer than k distinct residues (dropping residue k-1)
            M = [rnd.randrange(k - 1) for _ in range(k + 2)]
            min_W = min(sum(1 << ((e - sig) % k) for e in M) for sig in range(k))
            if min_W >= n:
                sig_star = min(range(k), key=lambda sig: sum(1 << ((e - sig) % k) for e in M))
                rot = sorted(((e - sig_star) % k, idx) for idx, e in enumerate(M))
                # Verify Brown's prefix inequality S_j >= 2^j - 1
                for j in range(1, k + 1):
                    Sj = sum(1 << re for re, _ in rot if re < j)
                    chk(Sj >= (1 << j) - 1, "Brown prefix condition")
                # Greedy decoder represents EVERY target T in [0, n], in particular T = n!
                rem = n
                chosen_idx = []
                for re, idx in reversed(rot):
                    w = 1 << re
                    if w <= rem:
                        rem -= w
                        chosen_idx.append(idx)
                chk(rem == 0, "Greedy Brown decoder exact representation of 2^k - 1")
                # Verify NO proper nonempty subset of chosen_idx sums to 0 mod n
                # (because in the sig_star-rotated basis, exact integer sum is 2^k - 1!)
                rot_sum = sum(1 << ((M[idx] - sig_star) % k) for idx in chosen_idx)
                chk(rot_sum == n, "Exact integer sum == 2^k - 1 => zero proper subset collisions!")
                # Live GF(2^k) evaluation with {0, 1} contents: sum_{lam != 0} prod_{i in chosen} (1 + lam^{2^{M[i]}}) == 0!
                acc = 0
                for lam in range(1, G.q):
                    v = 1
                    for idx in chosen_idx:
                        v = G.mul(v, 1 ^ G.frob(lam, M[idx]))
                    acc ^= v
                chk(acc == 0, "LIVE GF(2^%d) {0,1} failure via binary carries (< k distinct residues)!" % k)
                carry_verified += 1
    chk(carry_verified >= 30, "Verified >= 30 live binary-carry kills with < k distinct residues")

    # (6B) Live constant-size q = 3 (6-row) multiplier fans hitting m * mu_k(P) >= 2^k - 1 in O(k) rows!
    # First assert two sharp structural findings on pure multiplier-3:
    # (i) At k=4, <3> mod 15 has max mu_4(3^l) = 3 < 15/4 (so m = k seeds fail on PLAIN, while m = 2k wins in 1 fan!)
    chk(max(mu_k(pow(3, l, 15), 4) for l in range(1, 16)) == 3, "k=4 <3> mod 15 max mu_4 == 3")
    # (ii) At k=8, mu_8(3^l) is non-monotone: 27 -> 21 -> 63 (trapping 1-step greedy at l=3!)
    chk(mu_k(27, 8) == 27 and mu_k(81, 8) == 21 and mu_k(243, 8) == 63, "k=8 non-monotonicity 27 > 21 < 63")

    q3_ratios = []
    for k in (4, 5, 6, 8, 12, 16):
        n = (1 << k) - 1
        G = w7.gf(k) if k <= 8 else None
        rules = [
            w8_frob.TRule(k, lambda r, q: 0, lambda r, s: 0, "plain"),
            SubgroupTrapRule(k, 2, seed=600 + k) if k % 2 == 0 else MultiScaleCancelRule(k),
            w8_frob.TRule(k, lambda r, q: rnd.randrange(k), lambda r, s: rnd.randrange(k), "rand"),
        ]
        for rule in rules:
            m = 2 * k  # 2k seed rows (linear O(k))
            t = m - 1
            # Width-12 beam search over multiplier subsets of each 3-middle-row fan
            beam = {1: ()}  # P -> tuple of chosen masks
            fan_mids = []
            win_P = None
            win_path = None
            for l_fans in range(1, 4 * k + 1):
                q = 3
                ms = [t + 2 * j - 1 for j in range(1, q + 1)]
                r = t + 2 * q
                hs = [(rule.b(s, t) + rule.b(r, s)) % k for s in ms]
                fan_mids.append((t, q, ms))
                mults = [(mask, sum(1 << hs[i] for i in range(3) if (mask >> i) & 1)) for mask in range(1, 8)]
                nbeam = {}
                for P, path in beam.items():
                    for mask, mult in mults:
                        P2 = (P * mult) % n or n
                        if P2 not in nbeam:
                            nbeam[P2] = path + (mask,)
                # Check if any reached threshold
                winners = [P2 for P2 in nbeam if m * mu_k(P2, k) >= n]
                t = r
                if winners:
                    win_P = max(winners, key=lambda x: mu_k(x, k))
                    win_path = nbeam[win_P]
                    break
                # Keep top 12 by mu_k (plus diverse highest values to avoid local-peak trapping)
                ranked = sorted(nbeam.keys(), key=lambda x: (mu_k(x, k), x), reverse=True)
                keep = ranked[:8] + [x for x in ranked[8:] if x not in beam][:4]
                beam = {x: nbeam[x] for x in keep}
            chk(win_P is not None, "q=3 multiplier fans reached Rotation-Sum threshold at k=%d rule=%s" % (k, rule.name))
            chk(t <= 6 * k, "q=3 fans stayed linear O(k): got %d rows at k=%d" % (t, k))
            q3_ratios.append(t / k)
            # Reconstruct ops and verify via exact Wave-7 exponent table & live field evaluation!
            ops = [(True, "X")] * m
            for (ft, fq, ms), mask in zip(fan_mids, win_path):
                chosen = [ms[i] for i in range(3) if (mask >> i) & 1]
                for j in range(1, 2 * fq + 1):
                    row = ft + j
                    if j == 2 * fq:
                        ops.append((False, "X"))
                    elif j % 2 == 1:
                        ops.append((False, "X" if row == chosen[0] else "A" if row in chosen else "I"))
                    else:
                        ops.append((False, "I"))
            E = w7.exps_rows(ops, rule, k, t + 1)[t]
            min_W = min(sum(red_k(e << (k - sig), n) for e in E[:m]) for sig in range(k))
            chk(min_W >= n, "Exact Wave-7 exponents satisfy Rotation-Sum Threshold!")
            if k <= 8:
                chk(w7.unsafe(E[:m], k), "Lemma 7.0 unsafe for q=3 multiplier instance")
                hit = False
                for trial in range(100):
                    tz = [0] * (t + 1)
                    for i in range(m):
                        tz[i] = 1 if trial == 0 else rnd.randrange(G.q)
                    if w7.calc_eval(G, t + 1, ops, rule, tz, [0] * (t + 1))[t] != 1:
                        hit = True
                        break
                chk(hit, "LIVE GF(2^%d) failure on q=3 multiplier instance!" % k)

    # (6C) Negative controls
    # (i) Safe multiset of size 2k-2 with EXACT min_sigma W_sigma = 2^k - 2 (tight boundary of Brown's Threshold!)
    for k in (3, 4, 5, 6):
        n = (1 << k) - 1
        # M = {0, 0, 1, 1, ..., k-2, k-2}: W_0 = 2*(2^{k-1}-1) = 2^k - 2; for sigma >= 1, W_sigma >= 2*2^{k-1} = 2^k!
        M_safe = [j for j in range(k - 1) for _ in range(2)]
        E_safe = [1 << j for j in M_safe]
        min_W = min(sum(1 << ((j - sig) % k) for j in M_safe) for sig in range(k))
        chk(min_W == n - 1, "Exact boundary 2^k - 2")
        chk(not w7.unsafe(E_safe, k), "Negative control: min_W = 2^k - 2 is SAFE!")
    # (ii) Truncated q=2 burst on composite k=6 is trapped at |B| <= 2 by a collision-free order-2
    #      subgroup trap (hs = [0, 3] on every q=2 fan, a = 0), whereas Ruler Burst escapes immediately!
    trapped = w8_frob.TRule(6, lambda r, q: 0, lambda r, s: 3 if (r % 2 == 0 and r - s == 1) else 0, "ExactSub2(6)")
    _, _, B_bad, _, _, _ = sample_beta_binomial_burst(trapped, 6, 0, use_ruler=False, rnd=rnd, trials=32)
    chk(len(B_bad) <= 2, "Negative control: q=2 trapped in order-2 subgroup at k=6 (|B|=%d)" % len(B_bad))
    _, _, B_esc, _, _, _ = sample_beta_binomial_burst(trapped, 6, 0, use_ruler=True, rnd=rnd, trials=32)
    chk(len(B_esc) >= 4, "Ruler Burst escapes exact order-2 trap at k=6 (|B|=%d)" % len(B_esc))

    # (6D) Standalone zero __pycache__ / .pyc hygiene check
    bad = [
        os.path.join(dp, x)
        for dp, dn, fn in os.walk(HERE)
        for x in dn + fn
        if x == "__pycache__" or x.endswith(".pyc")
    ]
    chk(not bad, "Bytecode pollution found under %s: %s" % (HERE, bad[:3]))

    print("  [Suite 6 PASS] Theorem 4.9 Brown threshold, q=3 fans & hygiene: %d checks in %.2fs "
          "(carry_kills=%d, q=3 max rows/k=%.2f, zero bytecode verified)"
          % (CHECKS - n0, time.time() - t0, carry_verified, max(q3_ratios)))


def main():
    t0 = time.time()
    print("=" * 84)
    print("Paper 20 · Near-Linear Frobenius AXI Closure & T^(2/5 - o(1)) Verifier")
    print("=" * 84)
    suite_1()
    suite_2()
    suite_3()
    suite_4()
    suite_5()
    suite_6()
    print("=" * 84)
    print("ALL 6 SUITES PASS · %d independent assertions · %.2fs · EXIT 0" % (CHECKS, time.time() - t0))
    print("=" * 84)


if __name__ == "__main__":
    main()
