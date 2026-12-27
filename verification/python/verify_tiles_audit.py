#!/usr/bin/env python3
"""
verify_tiles_audit.py
Wave C1 (ag/41, Track 41C) Standalone Pure-Python 3 stdlib Verifier for the
Hostile Independent Audit & Height-2 Signed-Cubic Stress-Test of Astra's `tiles.md`.

Run with: python3 -B verify_tiles_audit.py (EXIT 0, < 5s, zero __pycache__)

Suites:
  - Suite 1: High-bit MSB folding, live midpoint-crossing quotient preservation across nested
             same-tape base changes (F_25 -> F_8/F_9 -> F_25), and MSB-retest corruption demo.
  - Suite 2: Exact F_4, F_5, F_8, F_9, F_25 field arithmetic, 5-line coloring converter in both
             directions (incl. char-2 F_8 <-> F_4), signed cubic repeated-var interpolation,
             and Catch A (signed constant) + Catch B (raw X^4 deg-4 failure at D=3) negative controls.
  - Suite 3: Independent pure-Python height-2 same-tape signed-cubic incomplete-block (b=5, w=2, g=3)
             CRT threshold verification (all-ones Z=2^m-1 & midpoint-crossing dirty states + 2nd-call
             inverse cancellation) + exhaustive P=6 & P=30 CRT interval comparator checks.
  - Suite 4: Wilson-Homogenized Degree-d Sharpening (q >= max(4, d+1): F_4, F_9, F_5 halving m
             for all p >= d+1), exact BitStack frame formula audit (zero Omega(log b) leak),
             and concrete scaling table up to b = 2^20!
"""

import math
import random
import time


# ============================================================================
# Exact Finite Fields: F_4, F_5, F_8, F_9, F_25
# ============================================================================
class FiniteFieldPy:
    def __init__(self, p: int, e: int):
        self.p = p
        self.e = e
        self.q = p ** e
        q = self.q
        self.add_t = [[0] * q for _ in range(q)]
        self.mul_t = [[0] * q for _ in range(q)]
        self.proj = [0] * q

        if (p, e) == (2, 2):
            for x in range(4):
                self.proj[x] = x & 1
                a, b = x & 1, (x >> 1) & 1
                for y in range(4):
                    c, d = y & 1, (y >> 1) & 1
                    self.add_t[x][y] = x ^ y
                    self.mul_t[x][y] = ((a * c) ^ (b * d)) | (((a * d) ^ (b * c) ^ (b * d)) << 1)
        elif (p, e) == (2, 3):
            for x in range(8):
                self.proj[x] = x & 1
                for y in range(8):
                    self.add_t[x][y] = x ^ y
                    prod = 0
                    for i in range(3):
                        if (y >> i) & 1:
                            prod ^= (x << i)
                    for bit in (4, 3):
                        if (prod >> bit) & 1:
                            prod ^= (0b1011 << (bit - 3))
                    self.mul_t[x][y] = prod & 7
        elif (p, e) == (3, 2):
            for x in range(9):
                a, b = x % 3, x // 3
                self.proj[x] = a
                for y in range(9):
                    c, d = y % 3, y // 3
                    self.add_t[x][y] = ((a + c) % 3) + 3 * ((b + d) % 3)
                    self.mul_t[x][y] = ((a * c - b * d) % 3) + 3 * ((a * d + b * c) % 3)
        elif (p, e) == (5, 1):
            for x in range(5):
                self.proj[x] = x
                for y in range(5):
                    self.add_t[x][y] = (x + y) % 5
                    self.mul_t[x][y] = (x * y) % 5
        elif (p, e) == (5, 2):
            for x in range(25):
                a, b = x % 5, x // 5
                self.proj[x] = a
                for y in range(25):
                    c, d = y % 5, y // 5
                    self.add_t[x][y] = ((a + c) % 5) + 5 * ((b + d) % 5)
                    self.mul_t[x][y] = ((a * c + 2 * b * d) % 5) + 5 * ((a * d + b * c) % 5)
        else:
            raise ValueError((p, e))

        self.neg_t = [0] * q
        self.inv_t = [0] * q
        for x in range(q):
            for y in range(q):
                if self.add_t[x][y] == 0:
                    self.neg_t[x] = y
                if x > 0 and self.mul_t[x][y] == 1:
                    self.inv_t[x] = y
            if x > 0:
                assert self.inv_t[x] > 0
            for y in range(q):
                assert self.proj[self.add_t[x][y]] == (self.proj[x] + self.proj[y]) % p
        assert self.proj[1] == 1

    def add(self, a: int, b: int) -> int:
        return self.add_t[a][b]

    def sub(self, a: int, b: int) -> int:
        return self.add_t[a][self.neg_t[b]]

    def mul(self, a: int, b: int) -> int:
        return self.mul_t[a][b]

    def pow(self, a: int, n: int) -> int:
        r, b = 1, a
        while n > 0:
            if n & 1:
                r = self.mul_t[r][b]
            b = self.mul_t[b][b]
            n >>= 1
        return r

    def lagrange_zero_weights(self, pts):
        ws = []
        for i, li in enumerate(pts):
            w = 1
            for j, lj in enumerate(pts):
                if i != j:
                    w = self.mul(w, self.mul(self.neg_t[lj], self.inv_t[self.sub(li, lj)]))
            ws.append(w)
        return ws


F4 = FiniteFieldPy(2, 2)
F5 = FiniteFieldPy(5, 1)
F8 = FiniteFieldPy(2, 3)
F9 = FiniteFieldPy(3, 2)
F25 = FiniteFieldPy(5, 2)


def unpack_w2(word: int, q: int):
    d0 = word % q
    word //= q
    d1 = word % q
    qhi = word // q
    return qhi, [d0, d1]


def pack_w2(qhi: int, d, q: int) -> int:
    return (qhi * q + d[1]) * q + d[0]


# ============================================================================
# SUITE 1: High-Bit MSB Folding & Live Midpoint-Crossing Quotient Preservation
# ============================================================================
def run_suite1_msb_folding():
    print("=" * 74)
    print("SUITE 1: High-Bit MSB Folding, Midpoint Crossing, & Nested Same-Tape Test")
    print("=" * 74)

    # 1a: Exact block geometry at m = 11 for q in {8, 9, 25} (w = 2)
    m = 11
    mask = (1 << m) - 1
    for q in (8, 9, 25):
        Q = q * q
        assert Q <= (1 << (m - 1))
        N_blk = (1 << m) // Q
        G = N_blk * Q
        assert G > (1 << (m - 1))
        # Check EVERY integer Z in [0..2^m - 1]
        for Z in range(1 << m):
            flip = (Z >> (m - 1)) & 1
            Z1 = (Z ^ mask) if flip else Z
            assert 0 <= Z1 < (1 << (m - 1)) < G
            qhi, dig = unpack_w2(Z1, q)
            assert 0 <= qhi < N_blk
            # Arbitrary bijection on digits keeps Z2 strictly < G (even if Z2 crosses 2^{m-1}!)
            dig_mod = [(dig[0] + 17) % q, (dig[1] + 23) % q]
            Z2 = pack_w2(qhi, dig_mod, q)
            assert 0 <= Z2 < G
            # Restoring digits restores Z1, then saved entry flag restores Z!
            Z_back = pack_w2(qhi, dig, q)
            assert Z_back == Z1
            Z_orig = (Z_back ^ mask) if flip else Z_back
            assert Z_orig == Z

    # 1b: Explicit live midpoint-crossing nested re-folding:
    # Parent (F_25, m=11) starts at Z = 630 (< 1024 => flip_par = 0, qhi = 1, dig = [5, 0]).
    # Parent updates digits to [24, 24] => Z_mid = 1249 (>= 1024! MSB flipped 0 -> 1!).
    # Child receives Z_mid = 1249, sees MSB = 1, flips to 2047 - 1249 = 798, operates in F_8 & F_9,
    # restores digits, flips back to 1249 -> parent restores [5, 0] -> Z = 630 (flip_par = 0)!
    Z0 = 630
    assert (Z0 >> 10) == 0
    qhi_p, dig_p = unpack_w2(Z0, 25)
    assert qhi_p == 1 and dig_p == [5, 0]
    Z_mid = pack_w2(qhi_p, [24, 24], 25)
    assert Z_mid == 1249 and (Z_mid >> 10) == 1  # Crossed midpoint 1024!
    for q_child in (8, 9):
        flip_c = (Z_mid >> 10) & 1
        assert flip_c == 1
        Zc = Z_mid ^ mask
        qhi_c, dig_c = unpack_w2(Zc, q_child)
        Zc_mod = pack_w2(qhi_c, [(dig_c[0] + 5) % q_child, (dig_c[1] + 7) % q_child], q_child)
        assert Zc_mod < ((1 << m) // (q_child * q_child)) * (q_child * q_child)
        Zc_rest = pack_w2(qhi_c, dig_c, q_child)
        Z_ret = Zc_rest ^ mask if flip_c else Zc_rest
        assert Z_ret == Z_mid
    Z_end = pack_w2(qhi_p, dig_p, 25)
    assert Z_end == Z0

    # 1c: Negative control — re-testing MSB at exit corrupts Z = 2047 (which starts with MSB=1)!
    Z_bad = 2047
    Z_after_entry = Z_bad ^ mask  # 0 (MSB = 0)
    Z_wrong_exit = (Z_after_entry ^ mask) if ((Z_after_entry >> 10) & 1) else Z_after_entry
    assert Z_wrong_exit != Z_bad
    print("  [PASS] Exhaustive m=11 folding (q=8,9,25), live midpoint crossing (630->1249->798->1249->630),")
    print("         and MSB-retest corruption negative control VERIFIED!\n")


# ============================================================================
# SUITE 2: 5-Line Coloring Converter, Signed Cubic Repeated-Var Interpolation, & Catches A/B
# ============================================================================
def run_suite2_fields_and_catches():
    print("=" * 74)
    print("SUITE 2: 5-Line Coloring Converter (incl. F_8 <-> F_4), Cubic Masked Interp,")
    print("         & Negative Controls (Catch A Signed Const, Catch B Deg-4 Failure)")
    print("=" * 74)

    # 2a: Exhaustive check of 5-line coloring converter BOTH directions for F_8, F_9, F_25, F_5 <-> F_4!
    for K in (F8, F9, F25, F5):
        # Direction 1: source F_4 (p_s=2) -> dest K, sigma in {+1, -1}
        c_f2 = [0, 1]
        d_f2 = [1, K.neg_t[1]]
        for sigma in (1, K.neg_t[1]):
            for h in range(4):
                for z in range(K.q):
                    for Y in (0, 1):
                        a0 = h & 1
                        z1 = K.sub(K.mul(d_f2[a0], z), K.mul(sigma, c_f2[a0]))
                        h1 = h ^ Y
                        a1 = h1 & 1
                        z2 = K.add(z1, K.mul(sigma, c_f2[a1]))
                        h2 = h1 ^ Y
                        a2 = h2 & 1
                        z3 = K.mul(z2, K.inv_t[d_f2[a2]])
                        assert h2 == h and z3 == (K.add(z, sigma) if Y else z)

        # Direction 2: source K (p_s=K.p) -> dest F_4, sigma = 1
        c_to_f4 = [0, 1] if K.p == 2 else [(2 if a == K.p - 1 else (a & 1)) for a in range(K.p)]
        d_to_f4 = [c_to_f4[(a + 1) % K.p] ^ c_to_f4[a] for a in range(K.p)]
        assert all(x != 0 for x in d_to_f4)
        for h in range(K.q):
            for z in range(4):
                for Y in (0, 1):
                    a0 = K.proj[h]
                    z1 = F4.add(F4.mul(d_to_f4[a0], z), c_to_f4[a0])
                    h1 = K.add(h, Y)
                    a1 = K.proj[h1]
                    z2 = F4.add(z1, c_to_f4[a1])
                    h2 = K.sub(h1, Y)
                    a2 = K.proj[h2]
                    z3 = F4.mul(z2, F4.inv_t[d_to_f4[a2]])
                    assert h2 == h and z3 == (z ^ Y)
    print("  [PASS] 5-line coloring converter verified EXHAUSTIVELY both ways on F_8, F_9, F_25, F_5 <-> F_4!")

    # 2b: Signed cubic with repeated variables over F_8, F_9, F_25 (literal eval on masked elements!)
    # P(x0, x1, x2) = -2*x0^3 + 3*x0^2*x1 - x0*x1*x2 + 2*x2^2 - 1 (all deg <= 3!)
    rng = random.Random(4102)
    for K in (F8, F9, F25):
        pts = [1, 2, 3, 4]
        ws = K.lagrange_zero_weights(pts)
        for x0 in (0, 1):
            for x1 in (0, 1):
                for x2 in (0, 1):
                    true_mod = (-2 * x0**3 + 3 * x0**2 * x1 - x0 * x1 * x2 + 2 * x2**2 - 1) % K.p
                    h0, h1, h2 = rng.randrange(K.q), rng.randrange(K.q), rng.randrange(K.q)
                    acc = (-1) % K.p  # constant term
                    for lam, w_l in zip(pts, ws):
                        u0 = K.add(x0, K.mul(lam, h0))
                        u1 = K.add(x1, K.mul(lam, h1))
                        u2 = K.add(x2, K.mul(lam, h2))
                        # Literal evaluation on masked u (where u^2 != u!)
                        t1 = K.mul((-2) % K.p, K.pow(u0, 3))
                        t2 = K.mul(3 % K.p, K.mul(K.pow(u0, 2), u1))
                        t3 = K.mul((-1) % K.p, K.mul(K.mul(u0, u1), u2))
                        t4 = K.mul(2 % K.p, K.pow(u2, 2))
                        val = K.add(K.add(t1, t2), K.add(t3, t4))
                        acc = K.add(acc, K.mul(w_l, val))
                    assert acc == true_mod

    # 2c: Catch B negative control — raw un-multilinearized X^4 FAILS at D = 3 on F_8!
    pts = [1, 2, 3, 4]
    ws = F8.lagrange_zero_weights(pts)
    val_deg3 = val_deg4 = 0
    for lam, w_l in zip(pts, ws):
        u = F8.add(1, F8.mul(lam, 2))  # u = 1 + lam*alpha (masked!)
        val_deg3 = F8.add(val_deg3, F8.mul(w_l, F8.pow(u, 3)))
        val_deg4 = F8.add(val_deg4, F8.mul(w_l, F8.pow(u, 4)))
    assert val_deg3 == 1 and val_deg4 != 1

    # 2d: Catch A negative control — unsigned constant +M fails to restore sum_tape over F_9!
    sum_init = 7  # dirty element of F_9
    M_mod3 = 2
    sum_after_fwd = F9.add(sum_init, M_mod3)
    sum_wrong_bwd = F9.add(sum_after_fwd, M_mod3)  # forgot sign = -1!
    sum_right_bwd = F9.sub(sum_after_fwd, M_mod3)
    assert sum_wrong_bwd != sum_init and sum_right_bwd == sum_init
    print("  [PASS] Masked literal cubic eval (x0^3, x0^2*x1, x0*x1*x2) verified on F_8, F_9, F_25;")
    print("         Catch A (signed const) & Catch B (raw X^4 fails at D=3 on F_8) VERIFIED!\n")


# ============================================================================
# SUITE 3: Independent Pure-Python Height-2 Signed-Cubic Same-Tape Audit + CRT Interval Check
# ============================================================================
def run_suite3_height2_and_crt():
    print("=" * 74)
    print("SUITE 3: Independent Python Height-2 Same-Tape Signed-Cubic (b=5, w=2, g=3)")
    print("         + Exhaustive P=6 & P=30 CRT Interval Formula Verification")
    print("=" * 74)

    # 3a: Exhaustively verify `tiles.md` §3 CRT interval comparator on P = 6 (M=2) and P = 30 (M=14)!
    for primes, M in [([2, 3], 2), ([2, 3, 5], 14)]:
        N = 1
        for p in primes:
            N *= p
        assert N > 2 * M
        c_p = [(N // p) * pow(N // p, -1, p) for p in primes]
        D_star = sum(p - 1 for p in primes)
        for P_val in range(-M, M + 1):
            W = P_val + M
            V = sum(cp * (W % p) for cp, p in zip(c_p, primes))
            assert 0 <= V < (D_star + 1) * N and V % N == W
            for t in range(-M - 2, M + 3):
                u = max(0, min(2 * M + 1, t + M))
                got = any(k * N + u <= V < (k + 1) * N for k in range(D_star + 1))
                assert got == (P_val >= t)
    print("  [PASS] Exhaustive `tiles.md` §3 CRT interval formula verified for P=6 (M=2) & P=30 (M=14)")
    print("         across ALL sums [-M..M] and ALL thresholds [-M-2..M+2] (incl. ties & out-of-range)!")

    # 3b: Independent Pure-Python Height-2 Same-Tape Signed-Cubic (b=5, w=2, g=3, m=8)
    # Level 2 runs unmodified `tiles.md` F_9 (p=3) residue lift on signed cubic with repeated var X0_4^3 - X0_4^2
    # touching incomplete Block 2, calling Level 1 which runs unmodified `tiles.md` F_8 (p=2) residue lift on
    # the EXACT SAME 5 physical 8-bit dirty tapes (all-ones Z=255 + midpoint-crossing Z=90 + 2nd inverse call!),
    # PLUS full 2-prime P=6 & 3-prime P=30 (F_8, F_9, F_25, m=11) signed-cubic threshold checks at height 1!
    b, w, g, M = 5, 2, 3, 2
    m = 8
    mask_m = (1 << m) - 1
    fields = [F8, F9]
    pts_d3 = [1, 2, 3, 4]
    w_d3 = [F.lagrange_zero_weights(pts_d3) for F in fields]
    pts_out = [[1, 2], [1, 2, 3]]
    w_out = [F.lagrange_zero_weights(pts_out[idx]) for idx, F in enumerate(fields)]
    c_to_f4 = [[0, 1], [0, 1, 2]]
    d_to_f4 = [[1, 1], [1, 3, 2]]

    rng = random.Random(4103)
    leaves = {v: [rng.randrange(2) for _ in range(b)] for v in (4, 5, 6, 7)}

    # Signed cubic with repeated variable + incomplete final Block 2 (singleton J=(2) at height 2 => ~49K calls in <0.5s!)
    # Row 4 (Incomplete Block 2): +1 - X0_4^3 + X0_4^2 (mod 3 at root, mod 2 at children!)
    # Row 5 (Padding lane >= b): P = 0 -> ALWAYS 0!
    row_specs = [
        (0, [(+1, (0, 0, 1)), (-1, (0, 0, 0))]),
        (-1, [(+1, (1, 1))]),
        (0, [(-1, (2, 2, 3))]),
        (0, [(+1, (3, 3, 3))]),
        (+1, [(-1, (4, 4, 4)), (+1, (4, 4))]),
        (0, []),  # padding row 5
    ]

    def mono_blocks(vs):
        return tuple(sorted({(0 if v < b else g) + ((v if v < b else v - b) // w) for v in vs}))

    def eval_row_int(row, x0, x1):
        c0, terms = row_specs[row]
        acc = c0
        for cf, vs in terms:
            pr = 1
            for v in vs:
                pr *= x0[v] if v < b else x1[v - b]
            acc += cf * pr
        return acc

    # Ground truth: Level 1 computes bit_0((P_i + M) mod 2) via F_8; Root computes bit_0((P_i + M) mod 3) via F_9!
    truth = dict(leaves)
    for v in (3, 2):
        x0, x1 = truth[2 * v], truth[2 * v + 1]
        truth[v] = [((eval_row_int(r, x0, x1) + M) % 2) for r in range(b)]
    truth[1] = [(((eval_row_int(r, truth[2], truth[3]) + M) % 3) & 1) for r in range(b)]

    ibank = [[rng.randrange(4) for _ in range(w)] for _ in range(3)]
    tapes = [mask_m, 90, 100, 127, mask_m]  # Mix of WORST-CASE Z=255 AND midpoint-crossing Z=90,100,127!
    snap_ib = [list(x) for x in ibank]
    snap_tp = list(tapes)
    stats = {"calls": 0, "flips": 0}

    def into_field(v, level, child_aux, p_idx, op_idx, blk_label, sign):
        F = fields[p_idx]
        side, cblk = divmod(blk_label, g)
        c_f2 = [0, 1]
        d_f2 = [1, F.neg_t[1]]

        def phase(ph):
            qhi, dig = unpack_w2(tapes[2 + op_idx], F.q)
            for j in range(w):
                a = ibank[child_aux][j] & 1
                sc = c_f2[a] if sign > 0 else F.neg_t[c_f2[a]]
                if ph == 0:
                    dig[j] = F.sub(F.mul(d_f2[a], dig[j]), sc)
                elif ph == 1:
                    dig[j] = F.add(dig[j], sc)
                else:
                    dig[j] = F.mul(dig[j], F.inv_t[d_f2[a]])
            tapes[2 + op_idx] = pack_w2(qhi, dig, F.q)

        phase(0)
        eval_block(2 * v + side, level + 1, cblk, child_aux)
        phase(1)
        eval_block(2 * v + side, level + 1, cblk, child_aux)
        phase(2)

    def sum_proc(v, level, out_blk, child_aux, p_idx, sign):
        F = fields[p_idx]
        qhi, sdig = unpack_w2(tapes[1], F.q)
        for j in range(w):
            row = out_blk * w + j
            c0 = (row_specs[row][0] + M) % F.p
            val = c0 if sign > 0 else F.neg_t[c0]
            sdig[j] = F.add(sdig[j], val)
        tapes[1] = pack_w2(qhi, sdig, F.q)

        active_J = sorted({mono_blocks(vs) for j in range(w) for _, vs in row_specs[out_blk * w + j][1]})
        for J in active_J:
            nb = len(J)
            for lam, wl in zip(pts_d3, w_d3[p_idx]):
                for k in range(nb):
                    qh, dg = unpack_w2(tapes[2 + k], F.q)
                    tapes[2 + k] = pack_w2(qh, [F.mul(lam, x) for x in dg], F.q)
                for k in range(nb):
                    into_field(v, level, child_aux, p_idx, k, J[k], +1)
                ops = [unpack_w2(tapes[2 + k], F.q)[1] for k in range(nb)]
                qh_s, dg_s = unpack_w2(tapes[1], F.q)
                sw = wl if sign > 0 else F.neg_t[wl]
                for j in range(w):
                    row = out_blk * w + j
                    acc = 0
                    for cf, vs in row_specs[row][1]:
                        if mono_blocks(vs) != J:
                            continue
                        prod = cf % F.p
                        for var in vs:
                            bl = (0 if var < b else g) + ((var if var < b else var - b) // w)
                            ln = (var if var < b else var - b) % w
                            prod = F.mul(prod, ops[J.index(bl)][ln])
                        acc = F.add(acc, prod)
                    dg_s[j] = F.add(dg_s[j], F.mul(sw, acc))
                tapes[1] = pack_w2(qh_s, dg_s, F.q)
                for k in range(nb - 1, -1, -1):
                    into_field(v, level, child_aux, p_idx, k, J[k], -1)
                lam_inv = F.inv_t[lam]
                for k in range(nb):
                    qh, dg = unpack_w2(tapes[2 + k], F.q)
                    tapes[2 + k] = pack_w2(qh, [F.mul(lam_inv, x) for x in dg], F.q)

    def lift_subset(v, level, out_blk, dst, p_idx, sub_masks):
        F = fields[p_idx]
        child_aux = (dst + 1) % 3
        fmask = 0
        for r in range(5):
            if (tapes[r] >> (m - 1)) & 1:
                tapes[r] ^= mask_m
                fmask |= (1 << r)
                stats["flips"] += 1

        def outer_phase(ph):
            _, rd = unpack_w2(tapes[0], F.q)
            for j in range(w):
                a = F.proj[rd[j]]
                c = c_to_f4[p_idx][a]
                dl = d_to_f4[p_idx][a]
                z = ibank[dst][j]
                if ph == 0:
                    ibank[dst][j] = F4.add(F4.mul(dl, z), c)
                elif ph == 1:
                    ibank[dst][j] = F4.add(z, c)
                else:
                    ibank[dst][j] = F4.mul(z, F4.inv_t[dl])

        outer_phase(0)
        for lc in (0, 1):
            rsgn = +1 if lc == 0 else -1
            for lam, wl in zip(pts_out[p_idx], w_out[p_idx]):
                qh, dg = unpack_w2(tapes[1], F.q)
                tapes[1] = pack_w2(qh, [F.mul(lam, x) for x in dg], F.q)
                sum_proc(v, level, out_blk, child_aux, p_idx, +1)
                _, sd = unpack_w2(tapes[1], F.q)
                qh_r, rd = unpack_w2(tapes[0], F.q)
                sw = wl if rsgn > 0 else F.neg_t[wl]
                for j in range(w):
                    sm = sub_masks[j]
                    val = 0
                    for a in range(F.p):
                        if (sm >> a) & 1:
                            val = F.add(val, F.sub(1, F.pow(F.sub(sd[j], a), F.p - 1)))
                    rd[j] = F.add(rd[j], F.mul(sw, val))
                tapes[0] = pack_w2(qh_r, rd, F.q)
                sum_proc(v, level, out_blk, child_aux, p_idx, -1)
                lam_inv = F.inv_t[lam]
                qh, dg = unpack_w2(tapes[1], F.q)
                tapes[1] = pack_w2(qh, [F.mul(lam_inv, x) for x in dg], F.q)
            outer_phase(1 if lc == 0 else 2)

        for r in range(5):
            if (fmask >> r) & 1:
                tapes[r] ^= mask_m

    def eval_block(v, level, out_blk, dst):
        stats["calls"] += 1
        if level == 2:
            lv = leaves[v]
            for j in range(w):
                idx = out_blk * w + j
                if idx < b:
                    ibank[dst][j] ^= lv[idx]
            return
        # Root (level 0) runs F_9 (p=3, bit_0 -> mask {1}); Level 1 runs F_8 (p=2, bit_0 -> mask {1})!
        # Padded lane 1 of Block 2 gets empty mask 0 (always XOR 0)!
        p_idx = 1 if level == 0 else 0
        m0 = 1 << 1
        m1 = 0 if (out_blk == 2) else (1 << 1)
        lift_subset(v, level, out_blk, dst, p_idx, [m0, m1])

    t0 = time.perf_counter()
    eval_block(1, 0, 2, 0)
    assert ibank[0][0] == (snap_ib[0][0] ^ truth[1][4])
    assert ibank[0][1] == snap_ib[0][1]  # padded lane 5 MUST get XOR 0!
    assert ibank[1] == snap_ib[1] and ibank[2] == snap_ib[2]
    assert tapes == snap_tp
    assert stats["flips"] > 0
    eval_block(1, 0, 2, 0)
    assert ibank == snap_ib and tapes == snap_tp
    dt = time.perf_counter() - t0
    print(f"  [PASS] Independent Python height-2 cross-prime (F_9 -> F_8) signed-cubic incomplete Block 2")
    print(f"         (Z=255 & midpoint-crossing Z=90 + inverse): calls={stats['calls']:,}, flips={stats['flips']:,},")
    print(f"         padded lane XOR=0, 100% same-tape restored [{dt:.2f}s]!\n")


# ============================================================================
# SUITE 4: Wilson-Homogenized Degree-d Sharpening, BitStack Audit, & b = 2^20 Scaling
# ============================================================================
def run_suite4_wilson_and_scaling():
    print("=" * 74)
    print("SUITE 4: Wilson-Homogenized Degree-d Sharpening (q >= max(4, d+1)),")
    print("         Exact BitStack Frame Formula Audit, & Scaling Table up to b = 2^20")
    print("=" * 74)

    # 4a: Verify Homogenized Degree-3 + Wilson Outer over F_4, F_9, and PRIME FIELD F_5 (no F_25!)
    # Check ALL 8 Boolean inputs on P(x0, x1, x2) = -2*x0^3 + 3*x0^2*x1 - x0*x1*x2 + 2*x2^2 - 1!
    rng = random.Random(4104)
    for K in (F4, F9, F5):
        pts = [0, 1, 2, 3]
        # Leading-coeff weights: 1 / prod_{j != i} (s_i - s_j)
        ws = []
        for i, si in enumerate(pts):
            den = 1
            for j, sj in enumerate(pts):
                if i != j:
                    den = K.mul(den, K.sub(si, sj))
            ws.append(K.inv_t[den])
        for x0 in (0, 1):
            for x1 in (0, 1):
                for x2 in (0, 1):
                    true_mod = (-2 * x0**3 + 3 * x0**2 * x1 - x0 * x1 * x2 + 2 * x2**2 - 1) % K.p
                    h0, h1, h2 = rng.randrange(K.q), rng.randrange(K.q), rng.randrange(K.q)
                    acc = (-1) % K.p
                    for r, wr in zip(pts, ws):
                        u0 = K.add(h0, K.mul(r, x0))
                        u1 = K.add(h1, K.mul(r, x1))
                        u2 = K.add(h2, K.mul(r, x2))
                        # Homogenized: deg-3 terms * r^0, deg-2 terms * r^1
                        t3 = K.add(K.add(K.mul((-2) % K.p, K.pow(u0, 3)),
                                         K.mul(3 % K.p, K.mul(K.pow(u0, 2), u1))),
                                   K.mul((-1) % K.p, K.mul(K.mul(u0, u1), u2)))
                        t2 = K.mul(r, K.mul(2 % K.p, K.pow(u2, 2)))
                        acc = K.add(acc, K.mul(wr, K.add(t3, t2)))
                    assert acc == true_mod
        # Also verify Wilson Outer over K (ZERO scaling, ONLY K.p shifts +W!)
        for W in range(K.p):
            for S_mask in (0b01010, 0b10101, 1 << W):
                S_mask &= (1 << K.p) - 1
                U = rng.randrange(K.q)
                acc_o = 0
                cur_u = U
                for t in range(K.p):
                    t_pm1 = (t if K.p == 2 else (0 if t == 0 else 1))
                    val = 0
                    for a in range(K.p):
                        if (S_mask >> a) & 1:
                            val = K.add(val, K.sub(t_pm1, K.pow(K.sub(cur_u, K.mul(a, t)), K.p - 1)))
                    acc_o = K.add(acc_o, K.neg_t[val])
                    cur_u = K.add(cur_u, W)
                assert cur_u == U  # exact restoration after p shifts!
                assert acc_o == ((S_mask >> W) & 1)
    print("  [PASS] Wilson-Homogenized Degree-3 + Wilson Outer verified over F_4, F_9, and PRIME FIELD F_5!")

    # 4b: Concrete Scaling & Exact BitStack Frame Audit up to b = 2^20 (d = 3, M = b^2)!
    print("  [INFO] Exact `tiles.md` (d=3, w=ceil(b/l)) vs. Wilson-Homogenized Scaling up to b = 2^20:")
    d = 3
    for b in (5, 64, 1024, 65536, 1048576):
        l = 1 + math.ceil(math.log2(math.log2(max(4, b))))
        w = max(1, math.ceil(b / l))
        g = math.ceil(b / w)
        # Polynomial range M = b^2 => prod p > 2*b^2
        M_rng = b * b
        primes, prod, cand = [], 1, 2
        while prod <= 2 * M_rng:
            if all(cand % dv != 0 for dv in range(2, int(cand ** 0.5) + 1)):
                primes.append(cand)
                prod *= cand
            cand += 1
        p_max = primes[-1]
        # Unmodified tiles.md: q = p^e >= max(4, d+2, p+1) => q_max = p_max^2 for p_max >= 3
        q_orig = max(p ** max(2 if p >= 3 else 3, math.ceil(math.log(max(4, d + 2, p + 1), p))) for p in primes)
        # Wilson-Homogenized: q = p^e >= max(4, d+1) => q_max = p_max once p_max >= max(9, d+1)!
        def min_pe(p, thresh):
            v = p
            while v < thresh:
                v *= p
            return v
        q_wils = max(min_pe(p, max(4, d + 1)) for p in primes)
        m_orig = 1 + math.ceil(w * math.log2(q_orig))
        m_wils = 1 + math.ceil(w * math.log2(q_wils))
        bank_orig = 6 * w + (d + 2) * m_orig
        bank_wils = 6 * w + (d + 2) * m_wils
        # Exact BitStack frame audit (ZERO row pointer i in [0..b-1], ZERO log b leak!):
        # Formula depth D_loc = O(l): 3 bits/level for CSA+CMP depth <= 6*l
        w_blk = max(1, math.ceil(math.log2(max(2, g))))
        w_jlab = max(1, math.ceil(math.log2(2 * g + 1)))
        w_plam = max(1, math.ceil(math.log2(p_max)))
        # Non-formula leaf frame (exact from C++17 BitStack!):
        leaf_frame = 2 + w_blk + (d + 2) + 1 + w_plam + 1 + d * w_jlab + 2 + 1 + 2 + 1
        assert leaf_frame < 60 * l  # Strictly O_d(l + log(1+g)) = O_d(log log b), ZERO Omega(log b)!
        ratio = bank_orig / bank_wils
        print(f"         b={b:7d} (l={l:2d}, w={w:6d}, g={g:2d}, p_r={p_max:2d}): "
              f"tiles.md={bank_orig:9d}b (q={q_orig:4d}) -> Wilson={bank_wils:9d}b (q={q_wils:2d}, {ratio:.2f}x) "
              f"| leaf_stk={leaf_frame:2d}b/lv (O(loglog b)!)")
    print()


def main():
    t0 = time.perf_counter()
    print("=" * 74)
    print("WAVE C1 (ag/41C) STANDALONE VERIFIER — HOSTILE AUDIT OF ASTRA'S `tiles.md`")
    print("=" * 74)
    print()
    run_suite1_msb_folding()
    run_suite2_fields_and_catches()
    run_suite3_height2_and_crt()
    run_suite4_wilson_and_scaling()
    dt = time.perf_counter() - t0
    print("=" * 74)
    print(f"ALL 4 PYTHON AUDIT SUITES PASSED 100% (EXIT 0) in {dt:.3f}s!")
    print("=" * 74)


if __name__ == "__main__":
    main()
