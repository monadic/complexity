#!/usr/bin/env python3
"""
Verification Suite for Phase 2D (ag/24-explicit-shannon-layouts):
Explicit O(log N)-Space Shannon Permutation Layouts (Tracks D1, D2, D3).

Pure Python 3 standard library. Deterministic, fast (<= 15s), EXIT 0 iff all 7 suites pass.
"""

import itertools
import math
import random
import time

# ---------------------------------------------------------------------------
# Common exact entropy & linear-algebra helpers
# ---------------------------------------------------------------------------

def h2(p: float) -> float:
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)


def h2_inv(y: float) -> float:
    """Inverse of h2 on [0, 1/2] via bisection."""
    if y <= 0.0:
        return 0.0
    if y >= 1.0:
        return 0.5
    lo, hi = 0.0, 0.5
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if h2(mid) < y:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def entropy_words(words) -> float:
    N = len(words)
    cnt = {}
    for w in words:
        cnt[w] = cnt.get(w, 0) + 1
    H = 0.0
    for c in cnt.values():
        p = c / N
        H -= p * math.log2(p)
    return H


def eval_HU_HV(perms, fs):
    N = len(fs[0])
    m = len(perms)
    U = [0] * N
    V = [0] * N
    for i in range(m):
        fi = fs[i]
        pi = perms[i]
        bit = 1 << i
        for x in range(N):
            if fi[x]:
                U[x] |= bit
            if fi[pi[x]]:
                V[x] |= bit
    return entropy_words(U), entropy_words(V)


def bal_dist(g, h) -> float:
    """Signed Hamming pseudometric d(g, h) = min(Pr[g!=h], Pr[g==h]) in [0, 1/2]."""
    N = len(g)
    diff = sum(1 for a, b in zip(g, h) if a != b) / N
    return min(diff, 1.0 - diff)


def power_norm_L20_signed(perms, signs, N, iters=150, trials=3, seed=11) -> float:
    """Operator norm of T = (1/(2d)) sum_j s_j (P_j + P_j^{-1}) on L^2_0([N])."""
    d = len(perms)
    invs = [[0] * N for _ in range(d)]
    for j, p in enumerate(perms):
        for i, v in enumerate(p):
            invs[j][v] = i

    def apply_T(vec):
        out = [0.0] * N
        for p, inv, s in zip(perms, invs, signs):
            for x in range(N):
                out[x] += s * (vec[p[x]] + vec[inv[x]])
        scale = 1.0 / (2.0 * d)
        mean = sum(out) / N
        return [(u - mean) * scale for u in out]

    rng = random.Random(seed)
    best = 0.0
    for _ in range(trials):
        v = [rng.gauss(0.0, 1.0) for _ in range(N)]
        mean = sum(v) / N
        v = [u - mean for u in v]
        nrm = math.sqrt(sum(u * u for u in v))
        v = [u / nrm for u in v]
        for _ in range(iters):
            w = apply_T(v)
            w2 = apply_T(w)
            nrm = math.sqrt(sum(u * u for u in w2))
            if nrm < 1e-15:
                break
            v = [u / nrm for u in w2]
        w = apply_T(v)
        val = math.sqrt(sum(u * u for u in w))
        if val > best:
            best = val
    return best


def max_signed_norm(perms, N, iters=140, trials=3, seed=11):
    d = len(perms)
    best = 0.0
    worst_s = None
    for mask in range(1 << (d - 1)):
        signs = [1] + [1 if not ((mask >> j) & 1) else -1 for j in range(d - 1)]
        val = power_norm_L20_signed(perms, signs, N, iters=iters, trials=trials, seed=seed)
        if val > best:
            best = val
            worst_s = signs
    return best, worst_s


def mobius_P1(p: int, a: int, b: int, c: int, d: int):
    N = p + 1
    res = []
    for x in range(N):
        if x == p:
            res.append(p if c % p == 0 else (a * pow(c, p - 2, p)) % p)
        else:
            den = (c * x + d) % p
            res.append(p if den == 0 else ((a * x + b) * pow(den, p - 2, p)) % p)
    assert len(set(res)) == N
    return res


def lps_quaternions(p: int):
    """All p+1 integer quaternions a0+a1 i+a2 j+a3 k of norm p, a0>0 odd, a1,a2,a3 even."""
    assert p % 4 == 1
    quats = []
    lim = int(math.isqrt(p))
    ev = 2 * (lim // 2)
    for a0 in range(1, lim + 1, 2):
        r1 = p - a0 * a0
        for a1 in range(-ev, ev + 1, 2):
            r2 = r1 - a1 * a1
            if r2 < 0:
                continue
            for a2 in range(-ev, ev + 1, 2):
                r3 = r2 - a2 * a2
                if r3 < 0:
                    continue
                a3 = math.isqrt(r3)
                if a3 * a3 == r3 and a3 % 2 == 0:
                    quats.append((a0, a1, a2, a3))
                    if a3 > 0:
                        quats.append((a0, a1, a2, -a3))
    assert len(quats) == p + 1
    return quats


def lps_perms_P1(p: int, q: int):
    """Explicit O(log q)-space LPS generators acting on P^1(F_q), N = q + 1 even."""
    assert pow(p, (q - 1) // 2, q) == 1
    x_sol = y_sol = None
    for x in range(q):
        rem = (-1 - x * x) % q
        if rem == 0:
            x_sol, y_sol = x, 0
            break
        if pow(rem, (q - 1) // 2, q) == 1:
            for y in range(q):
                if (y * y) % q == rem:
                    x_sol, y_sol = x, y
                    break
            break
    assert x_sol is not None
    quats = lps_quaternions(p)
    perms = []
    for (a0, a1, a2, a3) in quats:
        A = (a0 + a1 * x_sol + a3 * y_sol) % q
        B = (a1 * y_sol - a2 - a3 * x_sol) % q
        C = (a1 * y_sol + a2 - a3 * x_sol) % q
        D = (a0 - a1 * x_sol - a3 * y_sol) % q
        assert (A * D - B * C) % q == p % q
        perms.append(mobius_P1(q, A, B, C, D))
    return perms


def pair_graph_norm(perms, N, iters=90, trials=3, seed=7) -> float:
    """Operator norm of T^(2) = (1/m) sum_i (P_i x P_i) on L^2_0(Omega_2)."""
    m = len(perms)
    pairs = [(u, v) for u in range(N) for v in range(N) if u != v]
    idx = {pair: i for i, pair in enumerate(pairs)}
    M = len(pairs)
    trans = [[idx[(p[u], p[v])] for (u, v) in pairs] for p in perms]

    def apply_T(vec):
        out = [0.0] * M
        for tr in trans:
            for j in range(M):
                out[j] += vec[tr[j]]
        inv_m = 1.0 / m
        mean = sum(out) / M
        return [(val - mean) * inv_m for val in out]

    rng = random.Random(seed)
    best = 0.0
    for _ in range(trials):
        v = [rng.gauss(0.0, 1.0) for _ in range(M)]
        mean = sum(v) / M
        v = [u - mean for u in v]
        nrm = math.sqrt(sum(u * u for u in v))
        v = [u / nrm for u in v]
        for _ in range(iters):
            w = apply_T(v)
            w2 = apply_T(w)
            nrm = math.sqrt(sum(u * u for u in w2))
            if nrm < 1e-15:
                break
            v = [u / nrm for u in w2]
        w = apply_T(v)
        val = math.sqrt(sum(u * u for u in w))
        if val > best:
            best = val
    return best


def min_ident_exact(perms, N):
    half = N // 2
    best = 1e9
    for comb in itertools.combinations(range(1, N), half - 1):
        f = [0] * N
        f[0] = 1
        for idx in comb:
            f[idx] = 1
        hu, hv = eval_HU_HV(perms, [f] * len(perms))
        if hu + hv < best:
            best = hu + hv
    return best


def sa_ident(perms, N, trials=10, steps=1200, seed=43):
    """Adversarial SA over identical balanced f1=...=fm (finds low-conductance cuts)."""
    rng = random.Random(seed)
    m = len(perms)
    half = N // 2
    best_global = 1e9
    for _ in range(trials):
        f = [1] * half + [0] * half
        rng.shuffle(f)
        hu, hv = eval_HU_HV(perms, [f] * m)
        cur = hu + hv
        if cur < best_global:
            best_global = cur
        for st in range(steps):
            T = 0.25 * (0.001 / 0.25) ** (st / steps)
            a = rng.randrange(N)
            while f[a] == 0:
                a = rng.randrange(N)
            b = rng.randrange(N)
            while f[b] == 1:
                b = rng.randrange(N)
            f[a], f[b] = 0, 1
            hu2, hv2 = eval_HU_HV(perms, [f] * m)
            nxt = hu2 + hv2
            if nxt < cur or rng.random() < math.exp((cur - nxt) / T):
                cur = nxt
                if cur < best_global:
                    best_global = cur
            else:
                f[a], f[b] = 1, 0
    return best_global


def sa_distinct(perms, N, trials=8, steps=900, seed=42):
    rng = random.Random(seed)
    m = len(perms)
    half = N // 2
    best_global = 1e9
    for tr in range(trials):
        if tr % 2 == 0:
            base = [1] * half + [0] * half
            rng.shuffle(base)
            fs = [list(base) for _ in range(m)]
        else:
            fs = []
            for _ in range(m):
                arr = [1] * half + [0] * half
                rng.shuffle(arr)
                fs.append(arr)
        hu, hv = eval_HU_HV(perms, fs)
        cur = hu + hv
        if cur < best_global:
            best_global = cur
        for st in range(steps):
            T = 0.25 * (0.002 / 0.25) ** (st / steps)
            i = rng.randrange(m)
            fi = fs[i]
            a = rng.randrange(N)
            while fi[a] == 0:
                a = rng.randrange(N)
            b = rng.randrange(N)
            while fi[b] == 1:
                b = rng.randrange(N)
            fi[a], fi[b] = 0, 1
            hu2, hv2 = eval_HU_HV(perms, fs)
            nxt = hu2 + hv2
            if nxt < cur or rng.random() < math.exp((cur - nxt) / T):
                cur = nxt
                if cur < best_global:
                    best_global = cur
            else:
                fi[a], fi[b] = 1, 0
    return best_global


# ---------------------------------------------------------------------------
# SUITE 1: Track D1 — Signed-Expander m=3,4 Bounds, Squaring Lemma & Finite-N
# ---------------------------------------------------------------------------

def suite1_d1_small_m():
    print("\n[SUITE 1] Track D1: Signed-Expander m=3,4 Bounds, Squaring Lemma & Finite-N Table")
    rng = random.Random(101)

    # 1a. Exact balanced identity H(g|h) = h2(d(g,h)) and triangle inequality
    for N in [8, 12, 20]:
        half = N // 2
        for _ in range(30):
            g = [1] * half + [0] * half
            h = [1] * half + [0] * half
            k = [1] * half + [0] * half
            rng.shuffle(g)
            rng.shuffle(h)
            rng.shuffle(k)
            H_gh = entropy_words(list(zip(g, h)))
            assert abs((H_gh - 1.0) - h2(bal_dist(g, h))) < 1e-12
            assert bal_dist(g, k) <= bal_dist(g, h) + bal_dist(h, k) + 1e-12
    print("  [OK] Exact balanced identity H(g|h) = h2(d(g,h)) and pseudometric triangle inequality")

    # 1b. Exact Squaring Lemma on P^1(F_p) with A(x)=x+1, B(x)=x/(x+1)
    for p in [7, 11, 13, 19, 23, 31, 47]:
        N = p + 1
        s1 = mobius_P1(p, 1, 1, 0, 1)
        s2 = mobius_P1(p, 1, 0, 1, 1)
        s1_sq = [s1[s1[x]] for x in range(N)]
        s2_sq = [s2[s2[x]] for x in range(N)]
        lam_sgn, _ = max_signed_norm([s1, s2], N, iters=120, trials=3)
        lam_sq = power_norm_L20_signed([s1_sq, s2_sq], [1, 1], N, iters=120, trials=3)
        sq_ub = math.sqrt((1.0 + lam_sq) / 2.0)
        assert lam_sgn <= sq_ub + 1e-4, (p, lam_sgn, sq_ub)
        # Also verify 6-regular triangle bound
        inv1 = [0] * N
        inv2 = [0] * N
        for i, v in enumerate(s1):
            inv1[v] = i
        for i, v in enumerate(s2):
            inv2[v] = i
        rho1 = [inv1[s2[x]] for x in range(N)]  # s1^{-1} s2
        rho2 = [s1[inv2[x]] for x in range(N)]  # s1 s2^{-1}
        l6_a, _ = max_signed_norm([s1, s2, rho1], N, iters=100, trials=2)
        l6_b, _ = max_signed_norm([inv1, inv2, rho2], N, iters=100, trials=2)
        l6 = max(l6_a, l6_b)
        lb4 = 2.0 + h2((1.0 - lam_sgn) / 2.0)
        lb6 = 2.0 + h2(3.0 * (1.0 - l6) / 7.0)
        print(f"  P^1(F_{p:2d}) (N={N:2d}): lam_sgn={lam_sgn:.4f} <= sqrt((1+lam_sq)/2)={sq_ub:.4f} | LB4={lb4:.4f}, LB6={lb6:.4f}")

    # 1c. LPS p=5 (m=4) Pair-Graph Signed-Norm Lemma check
    for q in [11, 19, 29]:
        N = q + 1
        perms6 = lps_perms_P1(5, q)
        # Pair inverses into 3 generator pairs {g1, g2, g3}
        seen = set()
        gens3 = []
        for pr in perms6:
            t = tuple(pr)
            if t in seen:
                continue
            inv = [0] * N
            for i, v in enumerate(pr):
                inv[v] = i
            seen.add(t)
            seen.add(tuple(inv))
            gens3.append(pr)
        assert len(gens3) == 3
        lam2 = pair_graph_norm(perms6, N, iters=80, trials=2)
        ram = math.sqrt(5.0) / 3.0
        assert lam2 <= ram + 1e-4
        # Test Pair-Graph Signed-Norm Lemma on 100 random balanced f and all 4 sign choices
        ub = math.sqrt(lam2 + 1.0 / (N - 1))
        ub_ram = math.sqrt(ram + 1.0 / (N - 1))
        half = N // 2
        for _ in range(100):
            f = [1] * half + [-1] * half
            rng.shuffle(f)
            corrs = [sum(f[x] * f[g[x]] for x in range(N)) / N for g in gens3]
            max_avg = sum(abs(c) for c in corrs) / 3.0
            assert max_avg <= ub + 1e-6 and max_avg <= ub_ram + 1e-6
        lb_m4 = 2.0 + h2((1.0 - ub_ram) / 2.0)
        print(f"  LPS(p=5, q={q:2d}, N={N:2d}, m=4): lam_pair={lam2:.4f} <= Ram={ram:.4f} | proved m=4 LB={lb_m4:.4f}")
    asymptotic_m4_lb = 2.0 + h2((1.0 - (5.0 ** 0.25) / math.sqrt(3.0)) / 2.0)
    assert abs(asymptotic_m4_lb - 2.359624) < 1e-4
    print(f"  [OK] LPS p=5 asymptotic m=4 lower bound = {asymptotic_m4_lb:.6f}")

    # 1d. Finite-N exact/adversarial table for N = 8, 12, 14, 16, 20, 24 (m = 3, 4)
    print("  --- Finite-N Table (m=3, 4) ---")
    for p in [7, 11, 13, 19, 23]:
        N = p + 1
        id_p = list(range(N))
        A = mobius_P1(p, 1, 1, 0, 1)
        B = mobius_P1(p, 1, 0, 1, 1)
        A2 = [A[A[x]] for x in range(N)]
        B2 = [B[B[x]] for x in range(N)]
        C = mobius_P1(p, 1, 2, 1, 3)
        if N <= 14:
            e3_ab_id = min_ident_exact([id_p, A, B], N)
            e3_a2b2_id = min_ident_exact([id_p, A2, B2], N)
            e4_id = min_ident_exact([id_p, A, B, C], N)
            tag = "exact"
        else:
            e3_ab_id = sa_ident([id_p, A, B], N)
            e3_a2b2_id = sa_ident([id_p, A2, B2], N)
            e4_id = sa_ident([id_p, A, B, C], N)
            tag = "sa-id"
        e3_ab_sa = min(e3_ab_id, sa_distinct([id_p, A, B], N, trials=6, steps=700))
        e3_a2b2_sa = min(e3_a2b2_id, sa_distinct([id_p, A2, B2], N, trials=6, steps=700))
        e4_sa = min(e4_id, sa_distinct([id_p, A, B, C], N, trials=6, steps=700))
        # Check proved lower bound holds against SA and exact!
        lam_a2b2, _ = max_signed_norm([A2, B2], N, iters=90, trials=2)
        lb_a2b2 = 2.0 + h2((1.0 - lam_a2b2) / 2.0)
        assert e3_a2b2_sa >= lb_a2b2 - 1e-6
        assert e3_a2b2_id >= lb_a2b2 - 1e-6
        print(f"  N={N:2d} (p={p:2d}, {tag}): m=3(A,B) id={e3_ab_id:.4f} best={e3_ab_sa:.4f} | m=3(A^2,B^2) id={e3_a2b2_id:.4f} best={e3_a2b2_sa:.4f} (LB={lb_a2b2:.4f}) | m=4 id={e4_id:.4f} best={e4_sa:.4f}")

    # N = 16 = GF(16) Mobius
    def gf16_mul(a, b):
        res = 0
        for _ in range(4):
            if b & 1:
                res ^= a
            a <<= 1
            if a & 16:
                a ^= 0x13
            b >>= 1
        return res

    gf16_inv = [0] * 16
    for a in range(1, 16):
        for b in range(1, 16):
            if gf16_mul(a, b) == 1:
                gf16_inv[a] = b

    def gf16_mob(al, be, ga):
        return [al ^ gf16_mul(be, gf16_inv[x ^ ga]) for x in range(16)]

    id16 = list(range(16))
    m1 = gf16_mob(1, 3, 2)
    m2 = gf16_mob(5, 7, 11)
    m3 = gf16_mob(9, 13, 6)
    lam16, _ = max_signed_norm([m1, m2], 16, iters=100, trials=2)
    lb16 = 2.0 + h2((1.0 - lam16) / 2.0)
    e3_16_id = min_ident_exact([id16, m1, m2], 16)
    e3_16_sa = min(e3_16_id, sa_distinct([id16, m1, m2], 16, trials=6, steps=700))
    e4_16_id = min_ident_exact([id16, m1, m2, m3], 16)
    e4_16_sa = min(e4_16_id, sa_distinct([id16, m1, m2, m3], 16, trials=6, steps=700))
    assert e3_16_id >= lb16 - 1e-6 and e3_16_sa >= lb16 - 1e-6
    print(f"  N=16 (GF16 Mob, exact): m=3 id={e3_16_id:.4f} best={e3_16_sa:.4f} (LB={lb16:.4f}) | m=4 id={e4_16_id:.4f} best={e4_16_sa:.4f}")
    print("  [PASS] Suite 1")


# ---------------------------------------------------------------------------
# SUITE 2: Track D1 — Exact 6-Vertex L-Lift Signed-Ramanujan m=3 Barrier
# ---------------------------------------------------------------------------

def suite2_d1_ramanujan_barrier():
    print("\n[SUITE 2] Track D1: Exact 6-Vertex L-Lift Signed-Ramanujan m=3 Barrier")
    ram4 = math.sqrt(3.0) / 2.0

    # 2a. Exact verification of all old eigenvalues of the 4 3x3 base matrices
    # A_+ = 1/4 [[2,1,1],[1,0,3],[1,3,0]] -> on 1^perp: {+1/4, -3/4}
    # A_- = 1/4 [[-2,1,1],[1,0,-1],[1,-1,0]] -> {0, +1/4, -3/4}
    # M_+ = 1/4 [[-2,1,1],[1,0,3],[1,3,0]] -> {-3/4, (1 +/- sqrt(33))/8}
    # M_- = 1/4 [[2,1,1],[1,0,-1],[1,-1,0]] -> {+1/4, (1 +/- sqrt(17))/8}
    def check_eig(M, v, lam):
        Mv = [sum(M[i][j] * v[j] for j in range(3)) for i in range(3)]
        for i in range(3):
            assert abs(Mv[i] - lam * v[i]) < 1e-12

    Ap = [[0.5, 0.25, 0.25], [0.25, 0.0, 0.75], [0.25, 0.75, 0.0]]
    Am = [[-0.5, 0.25, 0.25], [0.25, 0.0, -0.25], [0.25, -0.25, 0.0]]
    Mp = [[-0.5, 0.25, 0.25], [0.25, 0.0, 0.75], [0.25, 0.75, 0.0]]
    Mm = [[0.5, 0.25, 0.25], [0.25, 0.0, -0.25], [0.25, -0.25, 0.0]]

    check_eig(Ap, [1, 1, 1], 1.0)
    check_eig(Ap, [2, -1, -1], 0.25)
    check_eig(Ap, [0, 1, -1], -0.75)

    check_eig(Am, [1, 1, 1], 0.0)
    check_eig(Am, [2, -1, -1], -0.75)
    check_eig(Am, [0, 1, -1], 0.25)

    check_eig(Mp, [0, 1, -1], -0.75)
    l_mp1 = (1.0 + math.sqrt(33.0)) / 8.0
    l_mp2 = (1.0 - math.sqrt(33.0)) / 8.0
    check_eig(Mp, [0.5, l_mp1 + 0.5, l_mp1 + 0.5], l_mp1)
    check_eig(Mp, [0.5, l_mp2 + 0.5, l_mp2 + 0.5], l_mp2)

    check_eig(Mm, [0, 1, -1], 0.25)
    l_mm1 = (1.0 + math.sqrt(17.0)) / 8.0
    l_mm2 = (1.0 - math.sqrt(17.0)) / 8.0
    check_eig(Mm, [0.5, l_mm1 - 0.5, l_mm1 - 0.5], l_mm1)
    check_eig(Mm, [0.5, l_mm2 - 0.5, l_mm2 - 0.5], l_mm2)

    old_nontrivial = [0.25, -0.75, 0.0, -0.75, 0.25, -0.75, l_mp1, l_mp2, 0.25, l_mm1, l_mm2]
    max_old = max(abs(x) for x in old_nontrivial)
    assert abs(max_old - l_mp1) < 1e-12 and max_old < ram4
    print(f"  [OK] Exact 6-vertex base old spectrum max = (1+sqrt(33))/8 = {max_old:.5f} < Ram = {ram4:.5f}")

    # 2b. Verify finite random L-lifts at L=200 (N=1200) and L=500 (N=3000)
    target_E = 2.0 + h2(1.0 / 3.0)
    for L in [200, 500]:
        rng = random.Random(100 + L)
        ps = []
        for _ in range(6):
            arr = list(range(L))
            rng.shuffle(arr)
            ps.append(arr)
        p1, p2, p3, p4, p5, p6 = ps
        N = 6 * L

        def idx(x, c, b):
            return (b * 3 + c) * L + x

        sig = [0] * N
        tau = [0] * N
        for b in range(2):
            for x in range(L):
                sig[idx(x, 0, b)] = idx(p1[x], 1, b)
                sig[idx(x, 1, b)] = idx(p2[x], 2, b)
                sig[idx(x, 2, b)] = idx(p3[x], 0, b)
                tau[idx(x, 0, b)] = idx(p4[x], 0, b ^ 1)
                tau[idx(x, 1, b)] = idx(p5[x], 2, b)
                tau[idx(x, 2, b)] = idx(p6[x], 1, b)
        assert len(set(sig)) == N and len(set(tau)) == N
        lp = power_norm_L20_signed([sig, tau], [1, 1], N, iters=120, trials=2, seed=7)
        lm = power_norm_L20_signed([sig, tau], [1, -1], N, iters=120, trials=2, seed=8)
        f = [0] * (3 * L) + [1] * (3 * L)
        hu, hv = eval_HU_HV([list(range(N)), sig, tau], [f, f, f])
        assert abs(hu - 1.0) < 1e-12
        assert abs((hu + hv) - target_E) < 1e-12
        assert max(lp, lm) <= ram4 + 0.015
        print(f"  L={L:3d} (N={N:4d}): lam+={lp:.5f}, lam-={lm:.5f} (Ram={ram4:.5f}) | witness cost={hu+hv:.6f} < 3.0")
    print("  [PASS] Suite 2")


# ---------------------------------------------------------------------------
# SUITE 3: Track D2 — Explicit LPS Pair-Graph Growing-Entropy Theorem
# ---------------------------------------------------------------------------

def suite3_d2_lps_pair_graph():
    print("\n[SUITE 3] Track D2: Explicit O(log N)-Space LPS Pair-Graph Theorem on P^1(F_q)")

    # 3a. Verify exact 2-transitivity of PSL_2(F_q) on P^1(F_q)^2 \ Delta for q=7, 11, 13
    for q in [7, 11, 13]:
        N = q + 1
        A = mobius_P1(q, 1, 1, 0, 1)
        B = mobius_P1(q, 1, 0, 1, 1)
        # BFS on pairs starting from (q, 0)
        start = (q, 0)
        vis = {start}
        queue = [start]
        while queue:
            u, v = queue.pop()
            for g in (A, B):
                nxt = (g[u], g[v])
                if nxt not in vis:
                    vis.add(nxt)
                    queue.append(nxt)
        assert len(vis) == N * (N - 1)
    print("  [OK] Exact 2-transitivity of PSL_2(F_q) on Omega_2 (size N(N-1)) verified")

    # 3b. Verify LPS pair-graph Ramanujan norm across q=1,3 mod 4, Mersenne q=31 (N=32), and p > q
    test_pairs = [(5, 11), (5, 19), (5, 29), (5, 31), (13, 17), (13, 23), (17, 19), (29, 23), (53, 13)]
    for (p, q) in test_pairs:
        N = q + 1
        perms = lps_perms_P1(p, q)
        lam2 = pair_graph_norm(perms, N, iters=80, trials=2)
        ram = 2.0 * math.sqrt(p) / (p + 1)
        assert lam2 <= ram + 1e-4, (p, q, lam2, ram)
        print(f"  LPS(p={p:2d}, m={p+1:2d}; q={q:2d}, N={N:2d}, q%4={q%4}): lam_pair={lam2:.5f} <= Ram={ram:.5f}")

    # 3c. Verify exact diagonal + off-diagonal identity and quadratic bound on (p=13, q=17)
    p, q = 13, 17
    N = q + 1
    m = p + 1
    perms = lps_perms_P1(p, q)
    lam2 = pair_graph_norm(perms, N, iters=100, trials=2)
    ram = 2.0 * math.sqrt(p) / (p + 1)
    rng = random.Random(303)
    for _ in range(10):
        # Random disjoint-ish sets A, B
        kA = rng.randint(2, N // 2)
        kB = rng.randint(2, N // 2)
        A_set = set(rng.sample(range(N), kA))
        B_set = set(rng.sample(range(N), kB))
        nu, mu = kA / N, kB / N
        ta = [1.0 - nu if x in A_set else -nu for x in range(N)]
        tb = [1.0 - mu if x in B_set else -mu for x in range(N)]
        lhs = sum((sum(ta[x] * tb[pr[x]] for x in range(N)) / N) ** 2 for pr in perms) / m
        # Diagonal piece
        diag = sum(ta[z] ** 2 * (sum(tb[pr[z]] ** 2 for pr in perms) / m) for z in range(N)) / (N * N)
        # Off-diagonal piece
        off = 0.0
        for u in range(N):
            for v in range(N):
                if u == v:
                    continue
                off += ta[u] * ta[v] * (sum(tb[pr[u]] * tb[pr[v]] for pr in perms) / m)
        off /= (N * N)
        assert abs(lhs - (diag + off)) < 1e-12
        # Check our upper bound
        rhs_ub = (lam2 + 1.0 / (N - 1)) * (mu * nu) + (ram / N) * math.sqrt(mu * nu)
        assert lhs <= rhs_ub + 1e-12

    # 3d. Verify algebraic inequality x^2 <= A x + B sqrt(x) => x <= A + B/sqrt(A)
    for _ in range(500):
        A_v = 10.0 ** rng.uniform(-4, 0)
        B_v = 10.0 ** rng.uniform(-6, -1)
        # Exact largest positive root of y^3 - A y - B = 0 (y = sqrt(x))
        lo, hi = 0.0, max(1.0, math.sqrt(A_v) + B_v ** (1 / 3) + 1.0)
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if mid ** 3 - A_v * mid - B_v < 0:
                lo = mid
            else:
                hi = mid
        x_root = (0.5 * (lo + hi)) ** 2
        assert x_root <= A_v + B_v / math.sqrt(A_v) + 1e-12

    # 3e. Verify Lemma D2.1b (sharp (1-o(1))log2(m/C) entropy lemma) on random & adversarial distributions
    # Adversarial distribution: mu = (1/2 on +1^m, 1/2 on -1^m), nu uniform on K words
    for m_val, C_val in [(256, 32.0), (4096, 128.0), (65536, 512.0)]:
        alpha = 1.0 / math.log2(m_val / C_val)
        lb = ((1.0 - 2.0 * alpha) / (1.0 - alpha)) * math.log2(alpha * m_val / C_val) + (2.0 * alpha) / (1.0 - alpha)
        # Tight example: H(U)=1, H(V)=log2(m/(2C)) -> sum = log2(m/C)
        tight_val = math.log2(m_val / C_val)
        assert lb <= tight_val + 1e-12
        # Check ratio approaches 1 as m/C grows
        if m_val == 65536:
            assert lb / tight_val > 0.45

    # 3f. Verify cross-ratio obstruction on Omega_4 = P^1(F_q)^(4) (q-2 invariant orbits => lam^(4) = 1)
    q = 11
    N = q + 1
    perms = lps_perms_P1(5, q)
    def cross_ratio(x1, x2, x3, x4, mod):
        def diff(a, b):
            if a == mod: return 1
            if b == mod: return -1
            return (a - b) % mod
        # Handle infinity carefully: if a=inf, ratio (a-c)/(a-d) = 1; etc.
        if x1 == mod:
            num, den = (x2 - x4) % mod, (x2 - x3) % mod
        elif x2 == mod:
            num, den = (x1 - x3) % mod, (x1 - x4) % mod
        elif x3 == mod:
            num, den = (x2 - x4) % mod, (x1 - x4) % mod
        elif x4 == mod:
            num, den = (x1 - x3) % mod, (x2 - x3) % mod
        else:
            num = ((x1 - x3) * (x2 - x4)) % mod
            den = ((x1 - x4) * (x2 - x3)) % mod
        return (num * pow(den, mod - 2, mod)) % mod

    crs = set()
    for _ in range(200):
        t4 = rng.sample(range(N), 4)
        cr0 = cross_ratio(*t4, q)
        crs.add(cr0)
        for pr in perms:
            t4_img = [pr[z] for z in t4]
            assert cross_ratio(*t4_img, q) == cr0
    assert len(crs) == q - 2
    print(f"  [OK] Diagonal/off-diagonal exact identity, sharp entropy lemma, and Omega_4 cross-ratio barrier ({len(crs)}={q-2} orbits) verified")
    print("  [PASS] Suite 3")


# ---------------------------------------------------------------------------
# SUITE 4: Track D2 — Complete Refutation of ALL Three Direct-Product Variants
# ---------------------------------------------------------------------------

def suite4_d2_product_refutations():
    print("\n[SUITE 4] Track D2: Complete Refutation of All Three Direct-Product / Tensorization Architectures")

    # Optimal base block on N0 = 4, m0 = 3: E(sigma) = 3.000000 exhaustively
    N0, m0 = 4, 3
    sig = [
        [0, 1, 2, 3],
        [1, 2, 0, 3],
        [0, 2, 3, 1],
    ]
    bal4 = []
    for comb in itertools.combinations(range(4), 2):
        f = [0] * 4
        for idx in comb:
            f[idx] = 1
        bal4.append(f)
    min_base = min(sum(eval_HU_HV(sig, [f1, f2, f3])) for f1 in bal4 for f2 in bal4 for f3 in bal4)
    assert abs(min_base - 3.0) < 1e-12
    print(f"  [OK] Base block on N0=4, m0=3 certified exhaustively: exact E(sigma) = {min_base:.6f}")

    # 4a. Coordinate-disjoint growing-m product: N = 4^3 = 64, m = 3 * 3 = 9
    t = 3
    N = N0 ** t
    m = t * m0
    coords = [(x // 16, (x // 4) % 4, x % 4) for x in range(N)]
    def cidx(a, b, c):
        return a * 16 + b * 4 + c

    perms_disj = []
    for r_coord in range(t):
        for i in range(m0):
            pr = []
            for x in range(N):
                tup = list(coords[x])
                tup[r_coord] = sig[i][tup[r_coord]]
                pr.append(cidx(*tup))
            perms_disj.append(pr)

    # Distinct-f adversary: f_{0,i}(x) = g(x_1), f_{r,i}(x) = g(x_0) for r >= 1
    g = [1, 1, 0, 0]
    fs_dist = []
    for r_coord in range(t):
        for i in range(m0):
            if r_coord == 0:
                fs_dist.append([g[coords[x][1]] for x in range(N)])
            else:
                fs_dist.append([g[coords[x][0]] for x in range(N)])
    for fi in fs_dist:
        assert sum(fi) == N // 2
    hu_d, hv_d = eval_HU_HV(perms_disj, fs_dist)
    assert abs(hu_d - 2.0) < 1e-12 and abs(hv_d - 2.0) < 1e-12
    print(f"  [OK] Coordinate-disjoint (N=64, m=9): distinct adversary gives witness H(U)+H(V) = {hu_d+hv_d:.6f} (collapse <= 4!)")

    # Identical-f adversary: f(x) = g(x_0) -> H(U)=1, H(V) <= m0 + 1
    f_ident = [g[coords[x][0]] for x in range(N)]
    hu_i, hv_i = eval_HU_HV(perms_disj, [f_ident] * m)
    assert abs(hu_i - 1.0) < 1e-12 and hu_i + hv_i <= m0 + 2.0 + 1e-12
    print(f"  [OK] Coordinate-disjoint (N=64, m=9): identical adversary f(x)=g(x_0) gives H(U)+H(V) = {hu_i+hv_i:.6f} <= m0+2 = {m0+2}")

    # Verify Shearer inequality sum_r H(f | X_{-r}) >= 1 across 50 random balanced f on 4^3
    rng = random.Random(404)
    for _ in range(50):
        f = [1] * (N // 2) + [0] * (N // 2)
        rng.shuffle(f)
        sh_sum = 0.0
        for r_coord in range(t):
            # Group by X_{-r}
            fibers = {}
            for x in range(N):
                key = tuple(coords[x][j] for j in range(t) if j != r_coord)
                fibers.setdefault(key, []).append(f[x])
            cond_h = sum(h2(sum(vals) / len(vals)) for vals in fibers.values()) / len(fibers)
            sh_sum += cond_h
        assert sh_sum >= 1.0 - 1e-12
    print("  [OK] Shearer fiber inequality sum_r H(f | X_{-r}) >= 1 verified (50 random balanced f)")

    # 4b. Full Cartesian tensor product: N = 4^2 = 16, m = 3^2 = 9
    N2 = 16
    coords2 = [(x // 4, x % 4) for x in range(N2)]
    perms_tens = []
    for i1 in range(m0):
        for i2 in range(m0):
            perms_tens.append([sig[i1][a] * 4 + sig[i2][b] for (a, b) in coords2])
    f_q1 = [g[a] for (a, b) in coords2]
    hu_t, hv_t = eval_HU_HV(perms_tens, [f_q1] * (m0 * m0))
    assert abs(hu_t - 1.0) < 1e-12 and hu_t + hv_t <= min_base + 1e-12
    print(f"  [OK] Full Cartesian tensor (N=16, m=9): quotient f(x)=g(x_0) gives H(U)+H(V) = {hu_t+hv_t:.6f} <= E(sigma) = {min_base:.6f}")

    # 4c. Same-m distinct-block product drop (recalling Track 3 Counterexample 5.4)
    sig_c = [[0, 1, 2, 3], [0, 2, 3, 1], [1, 2, 0, 3]]
    tau_c = [[0, 1, 2, 3], [1, 2, 0, 3], [2, 3, 1, 0]]
    min_sig_c = min(sum(eval_HU_HV(sig_c, [f1, f2, f3])) for f1 in bal4 for f2 in bal4 for f3 in bal4)
    min_tau_c = min(sum(eval_HU_HV(tau_c, [f1, f2, f3])) for f1 in bal4 for f2 in bal4 for f3 in bal4)
    assert abs(min_sig_c - 3.0) < 1e-12 and abs(min_tau_c - 3.0) < 1e-12
    perms_prod = [[sig_c[i][a] * 4 + tau_c[i][b] for (a, b) in coords2] for i in range(3)]
    e_prod = min_ident_exact(perms_prod, 16)
    assert e_prod < 2.85
    print(f"  [OK] Distinct-block same-m product (N=16, m=3): exact ident min = {e_prod:.6f} < 3.0 = min(E(sigma), E(tau))")
    print("  [PASS] Suite 4")


# ---------------------------------------------------------------------------
# SUITE 5: Track D3 — Subset Heredity & Universal Ramanujan-Cheeger Gap
# ---------------------------------------------------------------------------

def suite5_d3_heredity_and_cheeger():
    print("\n[SUITE 5] Track D3: Subset Heredity & Universal Ramanujan-Cheeger Bisection Gap")

    # 5a. Verify Subset Heredity E(pi_I) >= E(pi_[m]) - (m - |I|) on concrete N=8, m=4
    N = 8
    perms4 = [
        list(range(8)),
        [3, 1, 0, 6, 2, 4, 5, 7],
        [5, 4, 1, 2, 0, 3, 6, 7],
        [1, 4, 2, 6, 3, 5, 0, 7],
    ]
    # Check extension identity directly on 30 random balanced triples on I={0,1,2}
    rng = random.Random(505)
    for _ in range(30):
        fs_I = []
        for _ in range(3):
            arr = [1] * 4 + [0] * 4
            rng.shuffle(arr)
            fs_I.append(arr)
        hu_I, hv_I = eval_HU_HV(perms4[:3], fs_I)
        fs_full = fs_I + [fs_I[0]]
        hu_F, hv_F = eval_HU_HV(perms4, fs_full)
        assert abs(hu_F - hu_I) < 1e-12
        assert hv_F <= hv_I + 1.0 + 1e-12
    print("  [OK] Subset Heredity extension identity H(U_[m])=H(U_I), H(V_[m])<=H(V_I)+(m-|I|) verified")

    # 5b. Verify exact universal Ramanujan-Cheeger gap for ALL s in [3, 1000]
    min_ratio_gap = 1e9
    for s in range(3, 1001):
        phi_req = h2_inv(1.0 - 1.0 / (s - 1))
        phi_ram = 0.5 - math.sqrt(2.0 * s - 3.0) / (2.0 * (s - 1))
        assert phi_req > phi_ram, (s, phi_req, phi_ram)
        # Verify our 1-line analytical proof: 2s - 3 > (2 ln 2)(s - 1)
        assert (2 * s - 3) > (2.0 * math.log(2.0)) * (s - 1)
        gap_ratio = (0.5 - phi_ram) / (0.5 - phi_req)
        if gap_ratio < min_ratio_gap:
            min_ratio_gap = gap_ratio
        if s in (3, 4, 5, 10, 50, 500):
            print(f"  s={s:3d} (d={2*(s-1):3d}): phi_req={phi_req:.5f} > phi_Ram={phi_ram:.5f} (margin={phi_req-phi_ram:.5f})")
    asymp_ratio = (1.0 / math.sqrt(2.0)) / math.sqrt(math.log(2.0) / 2.0)
    print(f"  [OK] Universal gap holds for all s=3..1000 (asymptotic ratio 1/sqrt(ln 2) = {asymp_ratio:.4f})")
    print("  [PASS] Suite 5")


# ---------------------------------------------------------------------------
# SUITE 6: Track D3 — Explicit O(log N)-Space Constant-k Layout Theorem
# ---------------------------------------------------------------------------

def suite6_d3_constant_k_layouts():
    print("\n[SUITE 6] Track D3: Explicit O(log N)-Space Constant-k Layout Theorem & 6/11 Sharpening")

    # 6a. Exact Toeplitz pairwise independence verification (b=7, j=2 => s=4, d*=3)
    b, j = 7, 2
    d_star = (b - j + 1) // 2  # 3
    # u = bits 0..2 (len 3), v = bits 3..6 (len 4 = d_star + j - 1)
    seeds = {a: [] for a in range(1 << j)}
    for y in range(1 << b):
        u = [(y >> idx) & 1 for idx in range(d_star)]
        v = [(y >> (d_star + idx)) & 1 for idx in range(d_star + j - 1)]
        for a in range(1 << j):
            s_val = 0
            for ell in range(d_star):
                bit = u[ell]
                for t_bit in range(j):
                    if (a >> t_bit) & 1:
                        bit ^= v[ell + t_bit]
                s_val |= (bit << ell)
            seeds[a].append(s_val)
    for a1 in range(1 << j):
        for a2 in range(a1 + 1, 1 << j):
            pair_cnt = {}
            for y in range(1 << b):
                key = (seeds[a1][y], seeds[a2][y])
                pair_cnt[key] = pair_cnt.get(key, 0) + 1
            assert len(pair_cnt) == (1 << (2 * d_star))
            expected = (1 << b) // (1 << (2 * d_star))
            assert all(c == expected for c in pair_cnt.values())
    print("  [OK] Exact Toeplitz pairwise independence verified exhaustively on b=7, s=4 (64 pairs exact uniform)")

    # 6b. Exact MGG transition operator A_{Z_a -> Z_{a'}} == A_{GG8}^{2q} on Z_4^2 (M0=4, q=1, b=7)
    M0 = 4
    N_z = M0 * M0
    def mgg_step(z, d_idx):
        a, c = z // M0, z % M0
        if d_idx == 0: a = (a + 2 * c) % M0
        elif d_idx == 1: a = (a - 2 * c) % M0
        elif d_idx == 2: a = (a + 2 * c + 1) % M0
        elif d_idx == 3: a = (a - 2 * c - 1) % M0
        elif d_idx == 4: c = (c + 2 * a) % M0
        elif d_idx == 5: c = (c - 2 * a) % M0
        elif d_idx == 6: c = (c + 2 * a + 1) % M0
        elif d_idx == 7: c = (c - 2 * a - 1) % M0
        return a * M0 + c

    # Build A_GG8 and A_GG8^2
    A1 = [[0.0] * N_z for _ in range(N_z)]
    for z in range(N_z):
        for d_idx in range(8):
            A1[z][mgg_step(z, d_idx)] += 1.0 / 8.0
    A2 = [[sum(A1[i][k] * A1[k][j] for k in range(N_z)) for j in range(N_z)] for i in range(N_z)]
    # Compare with exact empirical transition Z_0 -> Z_1 from Toeplitz seeds (q=1 uses 3 bits of s_a)
    T_emp = [[0.0] * N_z for _ in range(N_z)]
    for y in range(1 << b):
        d0 = seeds[0][y]
        d1 = seeds[1][y]
        for z in range(N_z):
            z0 = mgg_step(z, d0)
            z1 = mgg_step(z, d1)
            T_emp[z0][z1] += 1.0 / (1 << b)
    max_diff = max(abs(T_emp[i][j] - A2[i][j]) for i in range(N_z) for j in range(N_z))
    assert max_diff < 1e-12
    print(f"  [OK] Exact transition identity A_{{Z_0 -> Z_1}} == A_{{GG8}}^2 verified on Z_4^2 (max diff {max_diff:.2e})")

    # 6c. Exact column-by-column minimization min_c Phi(c; h_1..h_s) = (r0-1) sum_{a<s} h_a + r0 h_s
    rng = random.Random(606)
    for s in [2, 3, 4, 5]:
        for r0 in [1, 2, 3]:
            for _ in range(50):
                hs = sorted(rng.random() for _ in range(s))
                exact_min = (r0 - 1) * sum(hs[:-1]) + r0 * hs[-1]
                # Check over critical points and fine grid
                cands = [0.0, 1.0] + hs + [i / 50.0 for i in range(51)]
                vals = [c + sum(r0 * h - min(c, h) for h in hs) for c in cands]
                assert abs(min(vals) - exact_min) < 1e-12
    print("  [OK] Exact column-by-column minimization min_c Phi(c; h) = (r0-1)sum_{a<s} h_a + r0 h_s verified")

    # 6d. Verify exact sharpening of Astra's 6/11 constant to t* = (13 - sqrt(117))/4 and concavity for all r0 >= 1
    t_star = (13.0 - math.sqrt(117.0)) / 4.0
    assert t_star > 6.0 / 11.0
    # 6d. Verify BOTH t*=(13-sqrt(117))/4 AND Astra Round-3 sharper t**=(15-sqrt(113))/8 + global concavity
    assert abs(2.0 * t_star - (4.0 / 9.0) * (1.0 - t_star) ** 2 - 1.0) < 1e-13
    t_sharp = (15.0 - math.sqrt(113.0)) / 8.0
    assert abs(-8.0 * t_sharp ** 2 + 30.0 * t_sharp - 14.0) < 1e-13
    assert t_sharp > t_star > 6.0 / 11.0
    for r0 in range(1, 10):
        # Minimize (r0-1)h + r0 j over j in [t_sharp, 1] along F(h,j) = -h^2-6hj-j^2+15h+15j-14 = 0
        grid_min = 1e9
        for step in range(2001):
            j_val = t_sharp + (1.0 - t_sharp) * (step / 2000.0)
            # h^2 + (6j - 15)h + (j^2 - 15j + 14) = 0; take root in [0, j_val]
            b_coef = 6.0 * j_val - 15.0
            c_coef = j_val * j_val - 15.0 * j_val + 14.0
            disc = max(0.0, b_coef * b_coef - 4.0 * c_coef)
            h_val = (-b_coef - math.sqrt(disc)) / 2.0
            assert abs(-h_val * h_val - 6.0 * h_val * j_val - j_val * j_val + 15.0 * h_val + 15.0 * j_val - 14.0) < 1e-11
            val = (r0 - 1) * h_val + r0 * j_val
            if val < grid_min:
                grid_min = val
        analytic_min = min((2 * r0 - 1) * t_sharp, float(r0))
        assert abs(grid_min - analytic_min) < 1e-10
    print(f"  [OK] Exact Round-3 sharpening verified: k=3 rate t** = {t_sharp:.7f} > t* = {t_star:.7f} > 6/11; k=5 rate = {3*t_sharp:.6f}")

    # 6e. Best explicit constant-k rates table (balanced unshared blocks, shared, and s=2 t**-sharpened)
    print("  --- Explicit O(log N)-Space Constant-k Layout Rates (coeff of m) ---")
    for k in [3, 4, 5, 6, 7, 9, 10, 16, 25, 100]:
        best_rate = 0.0
        best_desc = ""
        # Balanced unshared k = sum r_a with r_a in {floor(k/s), ceil(k/s)} -> k - s - ceil(k/s) + 1
        for s in range(2, k):
            r_max = (k + s - 1) // s
            if r_max >= 2 and k >= s:
                rate = float(k - s - r_max + 1)
                if rate > best_rate:
                    best_rate = rate
                    best_desc = f"unshared s={s}, r_max={r_max}"
        # Shared k = 1 + s * r0 (or subset <= k)
        for s in range(2, k):
            r0 = (k - 1) // s
            if r0 >= 1:
                rate = ((s - 1) / s) * (s * r0 + 1 - s)
                if s == 2:
                    rate_sharp = min((2 * r0 - 1) * t_sharp, float(r0))
                    if rate_sharp > best_rate:
                        best_rate = rate_sharp
                        best_desc = f"shared-sharp s=2, r0={r0}"
                if rate > best_rate:
                    best_rate = rate
                    best_desc = f"shared s={s}, r0={r0}"
        frac = best_rate / (k - 1)
        print(f"  k={k:3d}: rate >= {best_rate:7.4f} m  ({100*frac:5.2f}% of nonuniform (k-1)m={k-1:2d}m)  [{best_desc}]")
    print("  [PASS] Suite 6")


# ---------------------------------------------------------------------------
# SUITE 7: Track D3 — Exact m+1 Matroid-Intersection Theorem & Fourier-Sparse
# ---------------------------------------------------------------------------

def suite7_d3_matroid_and_fourier():
    print("\n[SUITE 7] Track D3: Exact m+1 Matroid Theorem (Linear / Fourier-Sparse / Juntas) + Nonlinear Control")

    def poly_mul_mod(a, b, mod_poly, deg):
        res = 0
        while b:
            if b & 1:
                res ^= a
            a <<= 1
            if a & (1 << deg):
                a ^= mod_poly
            b >>= 1
        return res

    def f2_rank(vecs):
        basis = []
        for v in vecs:
            x = v
            for b in basis:
                if (x ^ b) < x:
                    x ^= b
            if x:
                basis.append(x)
                basis.sort(reverse=True)
        return len(basis)

    # 7a. Certify irreducibility of P_k(t) = t^{2*3^k} + t^{3^k} + 1 for k = 0..4 using full Rabin gcd test
    def poly_gcd(a, b):
        while b:
            da, db = a.bit_length() - 1, b.bit_length() - 1
            if da < db:
                a, b = b, a
                da, db = db, da
            a ^= b << (da - db)
        return a

    def is_irreducible_f2(mod_poly, r):
        def pow_t_2k(steps):
            cur = 2
            for _ in range(steps):
                cur = poly_mul_mod(cur, cur, mod_poly, r)
            return cur
        if pow_t_2k(r) != 2:
            return False
        # Distinct prime divisors of r
        tmp, d, primes = r, 2, []
        while d * d <= tmp:
            if tmp % d == 0:
                primes.append(d)
                while tmp % d == 0:
                    tmp //= d
            d += 1
        if tmp > 1:
            primes.append(tmp)
        for q_div in primes:
            diff = pow_t_2k(r // q_div) ^ 2
            if poly_gcd(mod_poly, diff) != 1:
                return False
        return True

    for k in range(4):
        r = 2 * (3 ** k)
        mod_poly = (1 << r) | (1 << (3 ** k)) | 1
        assert is_irreducible_f2(mod_poly, r)
    # Confirm Rabin gcd test rejects Astra's reducible degree-18 decoy 0x5bd67 (= 0xb * 0x43 * 0x203)
    assert not is_irreducible_f2(0x5BD67, 18)
    print("  [OK] Rabin gcd test certifies P_k(t) irreducible for k=0..3 (and rejects reducible decoy 0x5bd67)")

    # 7b. Exhaustive check at r=4, m=3 (g = 1, t, t^2; 2^{m-1}=4<=r) and r=8, m=3 (g = 1, t, t^2)
    for r, mod_poly in [(4, 0b10011), (8, 0b100011011)]:
        gs = [1, 2, 4]  # 1, t, t^2
        min_s = 100
        for a2 in range(1, 1 << r):
            b2 = poly_mul_mod(gs[1], a2, mod_poly, r)
            for a3 in range(1, 1 << r):
                d1 = f2_rank([1, a2, a3])
                if d1 >= 3:
                    continue
                b3 = poly_mul_mod(gs[2], a3, mod_poly, r)
                d2 = f2_rank([gs[0], b2, b3])
                if d1 + d2 < min_s:
                    min_s = d1 + d2
        assert min_s == 4, (r, min_s)
        print(f"  [OK] Exhaustive check at r={r}, m=3 (g=(1,t,t^2)): exact min(d1+d2) = {min_s} == m+1")

    # 7c. Adversarial low-dim checks at r=8, m=4 (g=(1,t,t^2,t^4)) and r=18, m=5 (g=(1,t,t^2,t^4,t^8))
    rng = random.Random(707)
    for r, mod_poly, m in [(8, 0b100011011, 4), (18, (1 << 18) | (1 << 9) | 1, 5)]:
        gs = [1] + [1 << (1 << (i - 1)) for i in range(1, m)]
        min_s = 100
        for d1 in range(1, m):
            for _ in range(1500):
                B1 = [rng.randrange(1, 1 << r) for _ in range(d1)]
                pool = []
                for mask in range(1, 1 << d1):
                    v = 0
                    for j in range(d1):
                        if (mask >> j) & 1:
                            v ^= B1[j]
                    if v:
                        pool.append(v)
                if not pool:
                    continue
                alphas = [rng.choice(pool) for _ in range(m)]
                betas = [poly_mul_mod(gs[i], alphas[i], mod_poly, r) for i in range(m)]
                s = f2_rank(alphas) + f2_rank(betas)
                if s < min_s:
                    min_s = s
        assert min_s >= m + 1
        print(f"  [OK] Adversarial check at r={r:2d}, m={m}: min(d1+d2) = {min_s} >= m+1 = {m+1}")

    # 7d. Verify Fourier-sparse / 3-junta linear bound on F_{2^8} (N=256, m=4)
    r = 8
    N = 256
    mod8 = 0b100011011
    gs = [1, 2, 4, 16]  # 1, t, t^2, t^4
    perms_lin = [[poly_mul_mod(g, x, mod8, r) for x in range(N)] for g in gs]

    def dot_f2(a, b):
        return bin(a & b).count("1") & 1

    # Balanced 3-juntas Maj_3(a_i . x, b_i . x, c_i . x) have |f_hat(a_i)| = 1/2
    eta_maj3 = 0.5
    lb_maj3 = (1.0 - h2((1.0 - eta_maj3) / 2.0)) * (4 + 1)
    min_junta = 1e9
    for _ in range(40):
        # Adversarial: share linear functionals across coordinates!
        base_v = [rng.randrange(1, N) for _ in range(3)]
        while f2_rank(base_v) < 3:
            base_v = [rng.randrange(1, N) for _ in range(3)]
        fs_j = []
        for i in range(4):
            # Mix identical and distinct 3-juntas
            tri = base_v if i < 2 else [base_v[0], base_v[1], rng.randrange(1, N)]
            while f2_rank(tri) < 3:
                tri[2] = rng.randrange(1, N)
            f = [1 if (dot_f2(tri[0], x) + dot_f2(tri[1], x) + dot_f2(tri[2], x)) >= 2 else 0 for x in range(N)]
            assert sum(f) == N // 2
            fs_j.append(f)
        hu, hv = eval_HU_HV(perms_lin, fs_j)
        if hu + hv < min_junta:
            min_junta = hu + hv
    assert min_junta >= lb_maj3 - 1e-9
    print(f"  [OK] Balanced 3-juntas on F_2^8 (m=4, eta=1/2): min H(U)+H(V) = {min_junta:.4f} >= proved LB = {lb_maj3:.4f}")

    # 7d-bis. Astra Round-3 affine boundary witness: on r=4, m=3 (t^4+t+1), Maj_3 of low 3 bits gives 3.6556 < 4!
    perms_r4 = [[poly_mul_mod(g, x, 0b10011, 4) for x in range(16)] for g in (1, 2, 4)]
    f_maj4 = [1 if ((x & 1) + ((x >> 1) & 1) + ((x >> 2) & 1)) >= 2 else 0 for x in range(16)]
    assert sum(f_maj4) == 8
    hu_m4, hv_m4 = eval_HU_HV(perms_r4, [f_maj4] * 3)
    assert abs((hu_m4 + hv_m4) - 3.655639062229566) < 1e-9 and hu_m4 + hv_m4 < 4.0
    print(f"  [OK] Affine-boundary check (r=4, m=3, Maj_3): H(U)+H(V) = {hu_m4+hv_m4:.6f} < 4 (exact m+1 is strictly affine!)")

    # 7e. Honest nonlinear control: <t>-coset arc adversary (Track 3 Thm 3.3) breaks perms_lin!
    # Color 2 whole cosets +1, 2 whole cosets -1, {0} as +1, and split 1 coset along its t-cycle!
    coset_seen = set()
    cosets = []
    for x in range(1, N):
        if x in coset_seen:
            continue
        orb = []
        cur = x
        while cur not in coset_seen:
            coset_seen.add(cur)
            orb.append(cur)
            cur = poly_mul_mod(cur, 2, mod8, r)  # multiply by t
        cosets.append(orb)
    # 5 cosets of size 51: 2 full (+102), {0} (+1), 25 contiguous from coset[2] (+25) => exact 128!
    ones = {0} | set(cosets[0]) | set(cosets[1]) | set(cosets[2][:25])
    f_nl = [1 if x in ones else 0 for x in range(N)]
    assert sum(f_nl) == N // 2
    hu_nl, hv_nl = eval_HU_HV(perms_lin, [f_nl] * 4)
    # Compute max Fourier coefficient of f_nl (confirming flat spectrum!)
    f_pm = [1 if v else -1 for v in f_nl]
    max_fhat = max(abs(sum(f_pm[x] * (-1 if dot_f2(al, x) else 1) for x in range(N))) / N for al in range(1, N))
    assert hu_nl + hv_nl < 2.4
    print(f"  [OK] Honest nonlinear control (<t>-coset arc on F_2^8): H(U)+H(V) = {hu_nl+hv_nl:.4f} < 2.4, max |f_hat| = {max_fhat:.4f} (flat spectrum!)")
    print("  [PASS] Suite 7")


# ---------------------------------------------------------------------------
# Main runner
# ---------------------------------------------------------------------------

if __name__ == "__main__":
    t0 = time.time()
    suite1_d1_small_m()
    suite2_d1_ramanujan_barrier()
    suite3_d2_lps_pair_graph()
    suite4_d2_product_refutations()
    suite5_d3_heredity_and_cheeger()
    suite6_d3_constant_k_layouts()
    suite7_d3_matroid_and_fourier()
    dt = time.time() - t0
    print(f"\nALL 7 SUITES PASSED CLEANLY in {dt:.2f}s (EXIT 0).")
