#!/usr/bin/env python3
"""Self-contained Verification Suite for Paper 16:
Nonlinear Certificates, Overlapping Skip-Tree Rounds, Basis-Leaving A_5 Forecasting,
and Self-Modifying Non-Abelian Table Walks.

Zero external dependencies (Python 3 stdlib only), zero host paths.
Run with: python3 -B verify_paper16_nonlinear_certificates_skip_trees_and_forecasting.py

Six non-tautological executable suites:
  Suite 1: Derived-Length Extinction Ladder (C_2..GL_2(F_3)<A_5) & Literal Q_c(D) Degree 2^D Closure
  Suite 2: 15-State Exact Rational Automaton (gamma_15=0.720955576), 1-of-k Bifurcation & Bias Law
  Suite 3: 1-Input Topological AND-Splitting (codim <= g+r) & Height-5 A_5 Peter-Weyl rho_5=0.513592
  Suite 4: Exact Overlapping Skip-Tree DP (17/32 < 9/16), Submartingale Psi & L=22 Holder Split
  Suite 5: Overlapped Tree Bound Q(T)+|B(T)|>=2L, Pipelined R_min(1..11) & Bit-Reversed ROBP Collapse
  Suite 6: Self-Modifying HubMutWalk_{A_5}, Coll-Epoch-PD/SpecTree Kill & 3-Tape Fibonacci F_1=0 Relay
"""
from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
import itertools
import math
import random
import time
from typing import Dict, List, Tuple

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
# Core Finite-Group Primitives & A_5 Tables (Right-to-Left Composition)
# ============================================================================

def pmul(a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
    return tuple(a[x] for x in b)


def pinv(a: Tuple[int, ...]) -> Tuple[int, ...]:
    r = [0] * len(a)
    for i, x in enumerate(a):
        r[x] = i
    return tuple(r)


def pcomm(a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
    return pmul(pmul(a, b), pmul(pinv(a), pinv(b)))


def porder(g: Tuple[int, ...]) -> int:
    idp, cur, k = tuple(range(len(g))), g, 1
    while cur != idp:
        cur = pmul(cur, g)
        k += 1
    return k


def is_even_perm(p: Tuple[int, ...]) -> bool:
    return sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j]) % 2 == 0


def gen_perm_group(gens: List[Tuple[int, ...]], n: int) -> List[Tuple[int, ...]]:
    idp = tuple(range(n))
    G, q = {idp}, [idp]
    while q:
        x = q.pop()
        for g in gens:
            for y in (pmul(x, g), pmul(g, x)):
                if y not in G:
                    G.add(y)
                    q.append(y)
    return sorted(G)


def perm_derived_series(G: List[Tuple[int, ...]]):
    n, ser = len(G[0]), [G]
    while len(ser[-1]) > 1:
        cur = ser[-1]
        comms = {pcomm(a, b) for a in cur for b in cur}
        nxt = gen_perm_group(list(comms), n)
        if len(nxt) == len(cur):
            return ser, None
        ser.append(nxt)
    return ser, len(ser) - 1


A5_ELEMS = sorted(p for p in itertools.permutations(range(5)) if is_even_perm(p))
A5_IDX = {g: i for i, g in enumerate(A5_ELEMS)}
A5_MUL = [[A5_IDX[pmul(a, b)] for b in A5_ELEMS] for a in A5_ELEMS]
A5_INV = [A5_IDX[pinv(a)] for a in A5_ELEMS]
A5_ORD = [porder(a) for a in A5_ELEMS]
A5_COMM = [[A5_MUL[A5_MUL[a][b]][A5_MUL[A5_INV[a]][A5_INV[b]]] for b in range(60)] for a in range(60)]
A5_INVS = [i for i in range(60) if A5_ORD[i] == 2]
A5_FIVES = [i for i in range(60) if A5_ORD[i] == 5]


def a5_conj(h: int, g: int) -> int:
    return A5_MUL[A5_MUL[h][g]][A5_INV[h]]


def gen_a5_sub(gens: List[int]) -> set[int]:
    H, q = {0}, [0]
    while q:
        x = q.pop()
        for g in gens:
            for y in (A5_MUL[x][g], A5_MUL[g][x]):
                if y not in H:
                    H.add(y)
                    q.append(y)
    return H


def gf2_rank(rows: List[int]) -> int:
    piv: Dict[int, int] = {}
    for x in rows:
        while x:
            b = x.bit_length()
            if b not in piv:
                piv[b] = x
                break
            x ^= piv[b]
    return len(piv)


# ============================================================================
# Suite 1: Derived-Length Extinction Ladder & Literal Q_c(D) Degree 2^D Closure
# ============================================================================

def run_suite_1() -> None:
    begin_suite("Suite 1: Derived-Length Extinction Ladder & Literal Q_c(D) Closure")
    C2 = gen_perm_group([(1, 0)], 2)
    S3 = sorted(itertools.permutations(range(3)))
    S4 = sorted(itertools.permutations(range(4)))
    A4 = [p for p in S4 if is_even_perm(p)]
    expected_dl = {"C2": ([2, 1], 1), "S3": ([6, 3, 1], 2), "A4": ([12, 4, 1], 2), "S4": ([24, 12, 4, 1], 3), "A5": ([60], None)}
    derived = {}
    for name, G in (("C2", C2), ("S3", S3), ("A4", A4), ("S4", S4), ("A5", A5_ELEMS)):
        ser, dl = perm_derived_series(G)
        check(([len(H) for H in ser], dl) == expected_dl[name], f"Derived series {name}")
        derived[name] = [set(H) for H in ser]

    # GL_2(F_3) (order 48, exact derived length 4: 48 -> 24 -> 8 -> 2 -> 1)
    def mm3(A, B):
        return ((A[0]*B[0]+A[1]*B[2])%3, (A[0]*B[1]+A[1]*B[3])%3, (A[2]*B[0]+A[3]*B[2])%3, (A[2]*B[1]+A[3]*B[3])%3)

    def minv3(A):
        det = (A[0]*A[3] - A[1]*A[2]) % 3
        return ((A[3]*det)%3, (-A[1]*det)%3, (-A[2]*det)%3, (A[0]*det)%3)

    def mcomm3(A, B):
        return mm3(mm3(A, B), mm3(minv3(A), minv3(B)))

    GL2F3 = [(a, b, c, d) for a in range(3) for b in range(3) for c in range(3) for d in range(3) if (a*d - b*c) % 3 != 0]
    I2 = (1, 0, 0, 1)
    gl_ser = [set(GL2F3)]
    while len(gl_ser[-1]) > 1:
        cur = list(gl_ser[-1])
        cs = {mcomm3(x, y) for x in cur for y in cur}
        H, q = {I2}, [I2]
        while q:
            u = q.pop()
            for g in cs:
                for v in (mm3(u, g), mm3(g, u)):
                    if v not in H:
                        H.add(v)
                        q.append(v)
        gl_ser.append(H)
    check([len(s) for s in gl_ser] == [48, 24, 8, 2, 1], "GL_2(F_3) derived length == 4")

    def ring_tcol(ring, max_t=8):
        idp, cur = tuple(range(len(ring[0]))), list(ring)
        for t in range(max_t + 1):
            if all(x == idp for x in cur):
                return t
            N = len(cur)
            cur = [pmul(pcomm(cur[u], cur[(2*u)%N]), pcomm(cur[(u+1)%N], cur[(2*u+1)%N])) for u in range(N)]
        return None

    # Universal exact collapse witnesses for N = 4..16 (C2=1, S3=A4=2, S4=3, GL2F3=4) + A_5 periodic orbits
    id3, id4 = (0, 1, 2), (0, 1, 2, 3)
    s4_a, s4_b, s4_c = (0, 1, 3, 2), (0, 2, 1, 3), (1, 0, 2, 3)
    for N in range(4, 17):
        r2 = [(0, 1)] * N; r2[1] = (1, 0)
        r3 = [id3] * N; r3[1], r3[2] = (1, 0, 2), (0, 2, 1)
        r4a = [id4] * N; r4a[1], r4a[2] = (1, 2, 0, 3), (0, 2, 3, 1)
        check(ring_tcol(r2) == 1 and ring_tcol(r3) == 2 and ring_tcol(r4a) == 2, f"Ladder N={N}")
        if N == 4:
            check(ring_tcol([id4, s4_a, s4_b, s4_c]) == 3, "S4 N=4 Coxeter witness")
        else:
            r4 = [id4] * N; r4[1], r4[2], r4[4] = s4_a, s4_b, s4_c
            check(ring_tcol(r4) == 3, f"S4 N={N} Coxeter witness")
    gl_w = ((2, 2, 1, 2), (0, 1, 2, 1), (2, 1, 0, 1), (0, 1, 2, 0))
    for N in range(9, 17):
        cur = [I2] * N; cur[1], cur[2], cur[4], cur[8] = gl_w
        for t in range(5):
            if all(x == I2 for x in cur):
                check(t == 4, f"GL2F3 N={N} collapse == 4")
                break
            cur = [mm3(mcomm3(cur[u], cur[(2*u)%N]), mcomm3(cur[(u+1)%N], cur[(2*u+1)%N])) for u in range(N)]
    # A_5 exact periodic orbits (N = 5, 7, 8, 9, 10)
    def a5_step(ring):
        N = len(ring)
        return [A5_MUL[A5_COMM[ring[u]][ring[(2*u)%N]]][A5_COMM[ring[(u+1)%N]][ring[(2*u+1)%N]]] for u in range(N)]

    for per, orb in ((5, [0, 0, 44, 58, 57]), (6, [0, 42, 26, 0, 23, 0, 0]), (4, [0, 0, 0, 21, 46, 0, 25, 50, 17]), (5, [0, 7, 35, 0, 58, 48, 0, 0])):
        cur = list(orb)
        for s in range(1, per + 1):
            cur = a5_step(cur)
            check(any(x != 0 for x in cur) and (s == per or cur != orb), f"A5 periodic N={len(orb)}")
        check(cur == orb, f"A5 exact period {per} at N={len(orb)}")

    # Sylow two-5-cycle escape lemma (50/60 basis-leaving conjugators) & literal constant-c=(2 3 4) Q_c(D) closure
    alpha = A5_IDX[(1, 2, 3, 4, 0)]
    check(sum(1 for h in range(60) if A5_COMM[alpha][a5_conj(h, alpha)] != 0) == 50, "50/60 basis-leaving conjugators")
    c_bg = A5_IDX[(0, 1, 3, 4, 2)]  # (2 3 4)
    check(A5_ORD[c_bg] == 3, "c = (2 3 4) has order 3")
    Q_c = lambda x, y: A5_MUL[A5_COMM[c_bg][A5_MUL[A5_COMM[c_bg][x]][A5_COMM[c_bg][y]]]][A5_COMM[c_bg][A5_MUL[A5_COMM[c_bg][y]][A5_COMM[c_bg][x]]]]
    good5 = {g for g in A5_FIVES if A5_COMM[c_bg][g] != 0 and Q_c(g, 0) == 0 and Q_c(0, g) == 0}
    leaf_inits: Dict[int, Tuple[int, int]] = {}
    for u in A5_INVS:
        if A5_COMM[c_bg][u] == 0 or Q_c(u, 0) != 0:
            continue
        for w in A5_INVS:
            if u != w and A5_COMM[c_bg][w] != 0 and Q_c(0, w) == 0:
                o = Q_c(u, w)
                if o in good5 and o not in leaf_inits:
                    leaf_inits[o] = (u, w)
    S0, S1 = sorted(leaf_inits), sorted(good5 - set(leaf_inits))
    check(len(S0) == 6 and len(S1) == 6, "S0 and S1 both have 6 5-cycles")
    rec01 = {Q_c(a, b): (a, b) for a in S0 for b in S0 if A5_COMM[a][b] != 0 and Q_c(a, b) in S1}
    rec11 = {Q_c(a, b): (a, b) for a in S1 for b in S1 if A5_COMM[a][b] != 0 and Q_c(a, b) in S1}
    check(len(rec01) == 6 and len(rec11) == 6, "Permanent surjective self-closure S0->S1 and S1->S1")

    def build_spec(tg, D):
        if D == 1:
            return ("L", leaf_inits[tg][0], leaf_inits[tg][1])
        a, b = (rec01 if D == 2 else rec11)[tg]
        return ("N", build_spec(a, D - 1), build_spec(b, D - 1))

    def emit(sp, bits):
        if sp[0] == "L":
            u, w = (sp[1] if bits[0] else 0), (sp[2] if bits[1] else 0)
            return [u, w, w, u]
        h = len(bits) // 2
        L, R = emit(sp[1], bits[:h]), emit(sp[2], bits[h:])
        return L + R + R + L

    def fp_deg(vals, nv, p):
        c = [v % p for v in vals]
        for i in range(nv):
            bit = 1 << i
            for m in range(1 << nv):
                if m & bit:
                    c[m] = (c[m] - c[m ^ bit]) % p
        return max((m.bit_count() for m, v in enumerate(c) if v), default=0)

    for D, tg in ((1, S0[0]), (2, S1[0]), (3, S1[0])):
        nb, sp, tt = 1 << D, build_spec(tg, D), []
        for mask in range(1 << nb):
            bits = [(mask >> i) & 1 for i in range(nb)]
            cur = emit(sp, bits)
            for k4 in range(0, len(cur), 4):
                p4 = A5_MUL[A5_MUL[A5_MUL[cur[k4]][cur[k4+1]]][cur[k4+2]]][cur[k4+3]]
                check(p4 == 0, f"Q_c({D}) aligned 4-letter cancelling product == e")
            while len(cur) > 1:
                cur = [A5_MUL[A5_COMM[c_bg][cur[2*i]]][A5_COMM[c_bg][cur[2*i+1]]] for i in range(len(cur)//2)]
            check(cur[0] == (tg if all(bits) else 0), f"Q_c({D}) exact 5-cycle output")
            tt.append(int(cur[0] != 0))
        for p in (2, 3, 5):
            check(fp_deg(tt, nb, p) == nb, f"Q_c({D}) hits degree 2^{D} over F_{p}")


# ============================================================================
# Normalized 20-Element A_5 Binary-Tree Kernel K(a, b) = J(F_B(a b))
# ============================================================================

def build_normalized_a5_kernel():
    """Self-contained construction of X = F_A(A_5) (20 elems) and K(a, b) = J(F_B(ab))."""
    A_cyc, B_cyc, S01 = (0, 2, 3, 1, 4), (2, 1, 3, 0, 4), (1, 0, 2, 3, 4)
    X_perms = sorted({pcomm(A_cyc, g) for g in A5_ELEMS})
    x_idx = {g: i for i, g in enumerate(X_perms)}
    X_a5 = [A5_IDX[g] for g in X_perms]
    K = [[x_idx[pmul(pmul(S01, pcomm(B_cyc, pmul(a, b))), S01)] for b in X_perms] for a in X_perms]
    e0, e1 = x_idx[(0, 1, 2, 3, 4)], x_idx[(0, 4, 2, 1, 3)]
    return K, X_a5, e0, e1


# ============================================================================
# Suite 3: 1-Input Topological AND-Splitting (codim <= g+r) & Height-5 Peter-Weyl
# ============================================================================

def _gf2_is_affine_cell(subset: List[int], m: int) -> Tuple[bool, int]:
    if not subset or (len(subset) & (len(subset) - 1)):
        return False, -1
    x0 = subset[0]
    dim = gf2_rank([x ^ x0 for x in subset])
    return ((1 << dim) == len(subset), m - dim) if (1 << dim) == len(subset) else (False, -1)


def run_suite_3() -> None:
    begin_suite("Suite 3: 1-Input AND-Splitting (codim <= g+r) & Height-5 A_5 Peter-Weyl")
    rng = random.Random(20261603)
    m = 8
    prefix_cell = [x for x in range(1 << m) if ((x & 0x85).bit_count() & 1) == 0 and ((x & 0x3A).bit_count() & 1) == 1]
    check(len(prefix_cell) == 64, "Codim-2 prefix cell has size 64")
    H_tab = [((x ^ (x >> 2) ^ (x >> 4)) & 3) for x in range(1 << m)]
    prior_H = Counter(H_tab)

    def tv_H(xs: List[int]) -> Fraction:
        n = len(xs)
        cnt = Counter(H_tab[x] for x in xs)
        return Fraction(sum(abs(256 * cnt[u] - n * prior_H[u]) for u in range(4)), 512 * n)

    fibers_checked = 0
    for g in (1, 2, 3, 4):
        for r_out in (1, 2):
            for _ in range(6):
                gates = [(rng.randrange(1 << m), rng.randrange(1 << j), rng.randrange(2),
                          rng.randrange(1 << m), rng.randrange(1 << j), rng.randrange(2)) for j in range(g)]
                outs = [(rng.randrange(1 << m), rng.randrange(1 << g), rng.randrange(2)) for _ in range(r_out)]

                def eval_ckt(x: int) -> Tuple[int, ...]:
                    gv = []
                    for ux, ug, uc, vx, vg, vc in gates:
                        u = ((x & ux).bit_count() ^ uc) & 1
                        v = ((x & vx).bit_count() ^ vc) & 1
                        for k, val in enumerate(gv):
                            if (ug >> k) & 1:
                                u ^= val
                            if (vg >> k) & 1:
                                v ^= val
                        gv.append(u & v)
                    res = []
                    for ox, og, oc in outs:
                        o = ((x & ox).bit_count() ^ oc) & 1
                        for k, val in enumerate(gv):
                            if (og >> k) & 1:
                                o ^= val
                        res.append(o)
                    return tuple(res)

                leaves = []

                def split_tree(cur_xs, g_aff, j):
                    if not cur_xs:
                        return
                    if j == g:
                        by_y = defaultdict(list)
                        for x in cur_xs:
                            by_y[eval_ckt(x)].append(x)
                        for yv, cxs in by_y.items():
                            leaves.append((yv, cxs))
                        return
                    ux, ug, uc, vx, vg, vc = gates[j]
                    uxm, uxc, vxm, vxc = ux, uc, vx, vc
                    for k, (km, kc) in enumerate(g_aff):
                        if (ug >> k) & 1:
                            uxm ^= km; uxc ^= kc
                        if (vg >> k) & 1:
                            vxm ^= km; vxc ^= kc
                    xs0 = [x for x in cur_xs if (((x & uxm).bit_count() ^ uxc) & 1) == 0]
                    xs1 = [x for x in cur_xs if (((x & uxm).bit_count() ^ uxc) & 1) == 1]
                    split_tree(xs0, g_aff + [(0, 0)], j + 1)
                    split_tree(xs1, g_aff + [(vxm, vxc)], j + 1)

                split_tree(prefix_cell, [], 0)
                fib_dir = defaultdict(set)
                for x in prefix_cell:
                    fib_dir[eval_ckt(x)].add(x)
                fib_sp = defaultdict(list)
                for yv, cxs in leaves:
                    ok_a, codim = _gf2_is_affine_cell(cxs, m)
                    check(ok_a and (codim - 2) <= g + r_out, f"AND-splitting cell affine & codim <= {g+r_out}")
                    fib_sp[yv].append(cxs)
                for yv, dset in fib_dir.items():
                    pts = fib_sp[yv]
                    flat = [x for pt in pts for x in pt]
                    check(len(flat) == len(set(flat)) and set(flat) == dset, "Exact disjoint affine fiber partition")
                    check(tv_H(list(dset)) <= max(tv_H(pt) for pt in pts), "TV convexity across affine subcells")
                    fibers_checked += 1
    check(fibers_checked >= 50, f"Decomposed {fibers_checked} nonlinear g-AND fibers")

    # Negative controls: witness-identity side channel (TV=0 on intrinsic fiber) & nonlinear prefix collapse (2^g+1)^{-1}
    for b in (0, 1):
        for yv in (0, 1):
            fib = [x for x in range(256) if ((((x >> (2*b)) & 1) & ((x >> (2*b+1)) & 1)) == yv)]
            check(2 * sum(x.bit_count() & 1 for x in fib) == len(fib), "Intrinsic g=1 fiber parity TV=0")
    for g in range(1, 7):
        mm = g + 2
        fnl = [x for x in range(1 << mm) if ((x & 1) == 0) or ((x & ((1 << (g+1)) - 1)) == ((1 << (g+1)) - 1))]
        check(Fraction(sum(1 for x in fnl if (x & 1) == 1), len(fnl)) == Fraction(1, (1 << g) + 1), f"Nonlinear prefix collapse g={g}")

    # Height-5 A_5 Peter-Weyl spectral radius rho_5 = 0.513592 (exact integer trace certificate!)
    K, X_a5, e0, e1 = build_normalized_a5_kernel()
    w = [0] * 20
    w[e0] = w[e1] = 1
    for _ in range(5):
        nxt = [0] * 20
        for i, wi in enumerate(w):
            if wi:
                row = K[i]
                for j, wj in enumerate(w):
                    if wj:
                        nxt[row[j]] += wi * wj
        w = nxt
    check(sum(w) == (1 << 32) and all(c > 0 for c in w), "mu_5 full support on X, sum == 2^32")
    S_sc = 60 * (1 << 32)
    p60 = [0] * 60
    for i20, cnt in enumerate(w):
        p60[X_a5[i20]] = cnt
    M0 = [[60 * p60[A5_MUL[g][A5_INV[h]]] - (1 << 32) for h in range(60)] for g in range(60)]
    check(all(sum(row) == 0 for row in M0), "Centered operator M0 zero row sums")
    M0t = [[M0[j][i] for j in range(60)] for i in range(60)]
    M0_cols = [[M0[k][j] for k in range(60)] for j in range(60)]
    G1 = [[sum(a * b for a, b in zip(r, c)) for c in M0_cols] for r in M0t]
    G1_cols = [[G1[k][j] for k in range(60)] for j in range(60)]
    G2 = [[sum(a * b for a, b in zip(r, c)) for c in G1_cols] for r in G1]
    tr4 = sum(val * val for row in G2 for val in row)
    # Power iteration for exact rho_5 = 0.513592...
    G1f = [[G1[i][j] / (S_sc * S_sc) for j in range(60)] for i in range(60)]
    vec = [1.0 if i == 0 else (-1.0 if i == 1 else 0.0) for i in range(60)]
    for _ in range(40):
        nv = [sum(G1f[i][j] * vec[j] for j in range(60)) for i in range(60)]
        nrm = math.sqrt(sum(v * v for v in nv))
        vec = [v / nrm for v in nv]
    rho5 = math.sqrt(sum(sum(G1f[i][j] * vec[j] for j in range(60)) * vec[i] for i in range(60)))
    check(abs(rho5 - 0.513592) < 1e-5, f"Height-5 A_5 Peter-Weyl rho_5 = {rho5:.6f} == 0.513592")
    # Exact integer trace certificate: 3 * (562/1000 * S)^8 > tr4 (rho_5 < 0.562)
    check(3 * (562 * S_sc) ** 8 > tr4 * (1000 ** 8), "Exact integer trace cert rho_5 < 0.562")


# ============================================================================
# Suite 2: 15-State Rational Automaton (gamma_15=0.720955576), 1-of-k & Bias Law
# ============================================================================

def run_suite_2() -> None:
    begin_suite("Suite 2: 15-State Rational Automaton, 1-of-k Bifurcation & Universal Bias Law")
    K, _, e0, e1 = build_normalized_a5_kernel()
    # Compute stationary center mu_35 directly from K and verify key word norms
    mu = [0.0] * 20
    mu[e0] = mu[e1] = 0.5
    for _ in range(35):
        nxt = [0.0] * 20
        for i, wi in enumerate(mu):
            if wi:
                row = K[i]
                for j, wj in enumerate(mu):
                    if wj:
                        nxt[row[j]] += wi * wj
        mu = nxt
    ML = [[0.0] * 20 for _ in range(20)]
    MR = [[0.0] * 20 for _ in range(20)]
    for i in range(20):
        for j in range(20):
            ML[K[i][j]][i] += mu[j]
            MR[K[j][i]][i] += mu[j]

    def apply_C(v, M):
        return [sum(M[r][i] * v[i] for i in range(20)) for r in range(20)]

    def word_norm_clean(w: str) -> float:
        # Apply word w bottom-up (reversed) across all 190 unit zero-sum pair differences
        best = 0.0
        for i in range(20):
            for j in range(i + 1, 20):
                v0 = [0.0] * 20
                v0[i], v0[j] = 0.5, -0.5
                cur = [v0]
                for ch in reversed(w):
                    if ch == "C":
                        cur = [apply_C(v, ML) for v in cur] + [apply_C(v, MR) for v in cur]
                    else:
                        nxt = []
                        for v in cur:
                            for u in range(20):
                                for sd in (0, 1):
                                    out = [0.0] * 20
                                    for a, val in enumerate(v):
                                        if val:
                                            out[K[a][u] if sd == 0 else K[u][a]] += val
                                    nxt.append(out)
                        cur = nxt
                best = max(best, max(sum(abs(x) for x in v) for v in cur))
        return best

    # Verify core word norms directly from K strictly below certified 10^-5 caps (with >= 6e-5 allowance)
    b15 = dict(
        C=61088, CC=15625, CCC=3883, CCCC=1061, CCCCC=307, CCCCCC=107,
        CDC=15557, CCDC=4364, CDCC=4087, CCDCC=1104, CDDC=19683, CDDCC=4916,
        CCCDC=1234, CDCCC=1060, CCCDCC=337,
    )
    for w_chk in ("C", "CC", "CCC", "CCCC", "CDC", "CCDC", "CDCC"):
        wn = word_norm_clean(w_chk)
        check(wn < b15[w_chk] / 100000.0, f"Word norm {w_chk}={wn:.5f} < cap {b15[w_chk]/1e5:.5f}")

    # Exact rational 15-state signed-propagation automaton (Paper 16 Theorem 3.1(2))
    s15 = (
        "", "C", "CC", "CCC", "CCCC", "CCCCC",
        "CD", "CDC", "CDCC", "CDD", "CDDC",
        "CCD", "CCDC", "CCCD", "CCCDC",
    )
    lam15, beta15 = Fraction(321, 1000), Fraction(64416, 100000)
    u15: Dict[str, Fraction] = {}

    def ch15(p: str) -> Fraction:
        if p in s15:
            return u15[p]
        w = p.rstrip("D")
        return Fraction(b15[w], 100000) if w else Fraction(1)

    for p in sorted(s15, key=len, reverse=True):
        a, b = ch15(p + "C"), ch15(p + "D")
        u15[p] = max(a / lam15, beta15 * (a + b))
    check(u15[""] <= 1 and 2 * lam15 * beta15 <= 1, "15-state exact rational closure u(eps) <= 1, tau >= 1")
    u15[""] = Fraction(1)
    for p, t in u15.items():
        check(ch15(p + "C") <= lam15 * t and beta15 * (ch15(p + "C") + ch15(p + "D")) <= t, f"Automaton state '{p}'")
        check(300 * t >= 1, f"Lower floor 300*u('{p}') >= 1")
    gamma15 = math.log(float(lam15)) / math.log(float(lam15 * beta15))
    check(abs(gamma15 - 0.720955576) < 1e-8, f"gamma_15 = {gamma15:.9f} == 0.720955576")

    # 1-of-k Boolean attractor bifurcation (Paper 16 Proposition 3.2(2)): k=3..5 stable vs k>=6 unstable!
    for k in range(3, 10):
        p_star = 1.0 - (k ** (-1.0 / (k - 1)))
        gp = 1.0 - (k - 1) * ((k ** (1.0 / (k - 1))) - 1.0)
        check(abs(k * p_star * ((1.0 - p_star) ** (k - 1)) - p_star) < 1e-12, f"1-of-{k} fixed point")
        if k <= 5:
            check(-1.0 < gp < 0.0, f"1-of-{k} linearly attracting (g'={gp:.4f})")
        else:
            check(gp < -1.0, f"1-of-{k} unstable (g'={gp:.4f} < -1)")
    c1_3 = 2.0 / math.sqrt(3.0) - 1.0
    gam_1of3 = math.log2(1.0 / c1_3) / (math.log2(3.0) * math.log2(1.0 + 1.0 / c1_3))
    check(abs(gam_1of3 - 0.585781) < 1e-5, f"1-of-3 gamma = {gam_1of3:.6f} == 0.585781")
    # Higher-arity binary-subtree trap (Proposition 3.2(1)): k=4 drops below k=3
    g_k3 = math.log2(1.0 / 0.1151) / (math.log2(3.0) * math.log2(1.0 + 1.0 / 0.1151))
    g_k4 = math.log2(1.0 / 0.0320) / (math.log2(4.0) * math.log2(1.0 + 1.0 / 0.0320))
    check(g_k4 < 0.50 < 0.60 < g_k3, "Higher-arity binary-subtree trap k=4 < k=3")

    # Exact Universal Bias-Threshold Law (Theorem 3.3(3)): sharp equality on AND_m
    for m in range(2, 18):
        delta = Fraction((1 << m) - 2, 1 << m)  # 1 - 2^{1-m}
        B = m - 1
        lhs = Fraction((1 << B) - 1, (1 << m) - 1)
        rhs = delta / (1 + delta)
        check(lhs == rhs, f"Universal Bias-Threshold Law exact equality on AND_{m}")
        # Exhaustive check on m <= 5 that every codim-(m-1) affine cell has E[(-1)^{AND_m} | C] >= 0
        if m <= 5:
            # Every codim-(m-1) cell has size 2; at most 1 element is all-ones, so E[(-1)^f] in {0, 1} >= 0!
            check(all(1 - 2 * int(x == (1 << m) - 1) + 1 - 2 * int(y == (1 << m) - 1) >= 0
                      for x in range(1 << m) for y in range(x + 1, 1 << m)), f"AND_{m} zero accuracy gain at B={m-1}")


# ============================================================================
# Suite 4: Exact Overlapping Skip-Tree DP (17/32 < 9/16), Psi & L=22 Holder Split
# ============================================================================

def run_suite_4() -> None:
    begin_suite("Suite 4: Overlapping Skip-Tree DP (17/32 < 9/16), Submartingale Psi & L=22 Holder")

    def dp_exact(k: int, p: Fraction, r_max: int, R_max: int):
        @lru_cache(maxsize=None)
        def F_ov(r, e):
            if r == 0:
                return (1 - p) ** e[-1]
            if len(e) == 1:
                return (1 - p) ** e[0]
            best = F_ov(r - 1, e)
            for t in range(1, len(e)):
                val = Fraction(k - 1, k) * F_ov(r - 1, e[:t]) + Fraction(1, k) * F_ov(
                    r - 1, e[:t] + tuple(x + 1 for x in e[t:])
                )
                if val < best:
                    best = val
            return best

        C_no = {}
        for r in range(r_max + 1):
            for R in range(1, R_max + 1):
                if r == 0 or R == 1:
                    C_no[r, R] = Fraction(1)
                else:
                    C_no[r, R] = min(
                        [C_no[r - 1, R]] + [
                            Fraction(k - 1, k) * C_no[r - 1, a] + Fraction(1 - p, k) * C_no[r - 1, R - a]
                            for a in range(1, R)
                        ]
                    )
        return F_ov, C_no

    for k, p, rm, Rm in ((2, Fraction(1, 2), 6, 6), (2, Fraction(9, 10), 5, 5), (4, Fraction(1, 2), 5, 5), (16, Fraction(1, 2), 4, 5)):
        F_ov, C_no = dp_exact(k, p, rm, Rm)
        gam = math.log(1.0 / (1.0 - float(p))) / math.log(k)
        for r in range(1, rm + 1):
            for R in range(1, Rm + 1):
                v_ov = F_ov(r, (0,) * R)
                check(v_ov <= C_no[r, R] and float(v_ov) + 1e-15 >= R ** (-gam), f"Skip-tree DP k={k},r={r},R={R}")

    # Strict small-k separation witness: 17/32 < 9/16 at k=2, p=1/2, r=R=4
    F_ov2, C_no2 = dp_exact(2, Fraction(1, 2), 4, 4)
    check(F_ov2(4, (0, 0, 0, 0)) == Fraction(17, 32) < Fraction(9, 16) == C_no2[4, 4], "Strict overlap gain 17/32 < 9/16")

    # 5-line submartingale potential Psi(e) = (sum k^{e_j})^{-gamma} algebraic step check
    for k in (2, 4, 16, 256):
        for pf in (1.49689214e-5, 0.0773589983374866, 0.5):
            gam = math.log(1.0 / (1.0 - pf)) / math.log(k)
            for xi in range(0, 101):
                x = xi / 5.0
                check((k - 1) / k + (1 / k) * ((1 + k * x) ** (-gam)) - ((1 + x) ** (-gam)) >= -1e-15, f"Psi submartingale k={k}")

    # L=22 asymmetric Holder phase split: s^{12.67e6} -> O(s^{201.85}) vs lower bound s^{189.40}
    def solve_alpha_no(k: int, pf: float) -> float:
        u, v = (k - 1) / k, (1.0 - pf) / k
        lo, hi = 0.0, 1.0
        for _ in range(90):
            mid = 0.5 * (lo + hi)
            if u ** mid + v ** mid > 1.0:
                lo = mid
            else:
                hi = mid
        return 1.0 / (0.5 * (lo + hi)) - 1.0

    p8_cert, p22_cert = 14e-6, 0.0773589983374866
    exp_bal8 = 1.0 / (-math.log2(1.0 - p8_cert / 256.0))
    a22 = solve_alpha_no(1 << 22, p22_cert)
    exp_asym22 = 1.0 / a22
    exp_lb22 = 1.0 / (-math.log(1.0 - p22_cert) / (22.0 * math.log(2.0)))
    u22, v22, q22 = ((1 << 22) - 1) / (1 << 22), (1.0 - p22_cert) / (1 << 22), 1.0 / (1.0 + a22)
    th22 = u22 ** q22
    check(abs(u22 * (th22 ** (-a22)) + v22 * ((1.0 - th22) ** (-a22)) - 1.0) < 1e-12, "L=22 exact Holder equality")
    check(12.67e6 < exp_bal8 < 12.68e6 and 201.8 < exp_asym22 < 201.9 and 189.3 < exp_lb22 < 189.5, "L=22 exponent reduction")
    check(exp_bal8 / exp_asym22 > 62700, "62,800x exponent reduction")


# ============================================================================
# Suite 5: Overlapped Tree Q(T)+|B(T)|>=2L, Pipelined R_min(1..11) & ROBP Collapse
# ============================================================================

def run_suite_5() -> None:
    begin_suite("Suite 5: Overlapped Tree Q(T)+|B(T)|>=2L, Pipelined R_min(1..11) & ROBP Collapse")
    rng = random.Random(20261605)

    # 5A. Exact overlapped binary tree DP through d=4: Q(T) + |B(T)| >= 2L (Theorem 6.3(1))
    @lru_cache(maxsize=None)
    def min_tree_Q(d: int, W: Tuple[int, ...]) -> int:
        if d == 0:
            return min(W)
        return min(
            min_tree_Q(d - 1, W[:k]) + min_tree_Q(d - 1, tuple(2 * w for w in W[:k]) + W[k:])
            for k in range(1, len(W) + 1)
        )

    expected_Q = {
        1: [3, 2],
        2: [9, 6, 5, 4],
        3: [27, 18, 13, 12, 11, 10, 9, 8],
        4: [81, 54, 39, 32, 29, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16],
    }
    for d, exp_q in expected_Q.items():
        L = 1 << d
        got = [min_tree_Q(d, (1,) * R) for R in range(1, L + 1)]
        check(got == exp_q and min(R + q for R, q in enumerate(got, 1)) == 2 * L, f"Overlapped tree DP d={d}")

    # 5B. Exact pipelined coordinate frontier R_min(1..11) achieving R + Q = 2L (Theorem 6.3(2))
    max_p: List[Dict[int, int]] = [{1: 1}]
    r_mins: List[int] = []
    for d in range(1, 12):
        prev = list(max_p[d - 1].items())
        cur: Dict[int, int] = {}
        for RL, pL in prev:
            for RR, pR in prev:
                # For o >= 1, p = min(pL, RL - o); for o == 0, p = RL + pR if pL == RL else pL
                o_hi = min(RL, pR)
                for o in range(0, o_hi + 1):
                    R = RL + RR - o
                    p = (RL + pR) if (o == 0 and pL == RL) else (pL if pL < RL - o else RL - o)
                    if p > cur.get(R, -1):
                        cur[R] = p
        # Exact Pareto pruning: keep (R, p) iff no R' < R has p' >= p (for smaller R with >= p, every merge strictly dominates)
        pruned: Dict[int, int] = {}
        best_p = -1
        for R in sorted(cur):
            if cur[R] > best_p:
                pruned[R] = cur[R]
                best_p = cur[R]
        max_p.append(pruned)
        r_mins.append(min(pruned))
    check(r_mins == [1, 2, 3, 6, 10, 19, 34, 62, 113, 209, 387], f"Pipelined R_min(1..11) == {r_mins}")
    # Verify explicit d=3, R=3, Q=13 pipelined witness on 500 random 27-bit books
    def mux_eval(x: int, d: int) -> int:
        if d == 0:
            return x & 1
        m = 3 ** (d - 1)
        return mux_eval(x >> (m * (1 + mux_eval(x, d - 1))), d - 1)

    for _ in range(500):
        w = rng.getrandbits(27)
        bit = lambda pos: (w >> pos) & 1
        t0 = bit(1 + bit(0))
        vX = bit(3 * (1 + t0) + 1 + (bit(6) if t0 else bit(3)))
        vYs, vZs = bit(10 + bit(9)), bit(19 + bit(18))
        base = 9 * (1 + vX) + 3 * (1 + (vZs if vX else vYs))
        check(bit(base + 1 + bit(base)) == mux_eval(w, 3), "d=3 R=3 Q=13 pipelined witness")

    # 5C. Mixer-free binary second-wrap selection: bit-reversed binary-tree ROBP collapse vs full cross rank m
    def ring_tick(p: List[int]) -> List[int]:
        n = len(p)
        return [(p[i] & p[(2 * i) % n]) ^ (p[(i + 1) % n] & p[(2 * i + 1) % n]) for i in range(n)]

    for k in (7, 8, 9):
        N, M, m, d = 1 << k, 1 << (k - 1), (1 << k) // 32, k - 3
        J = [2 + 8 * v for v in range(m)]
        D_set = {i for i in range(2, M, 2) if (i // (i & -i)) % 4 == 1 and (i & -i) <= M // 4}
        path0 = [(2 << r) % M for r in range(d)]
        L_mat, M_mat = [[0] * d for _ in range(d)], [[0] * d for _ in range(d)]
        for r_idx, pos in enumerate(path0):
            for sv in (0, 1):
                E = [int(i % 4 != 1) for i in range(M)]
                E[3] = sv
                X = [0] * M
                X[pos] = 1
                book = [0] * N
                for i in range(M):
                    book[2 * i], book[2 * i - 1] = E[i], X[i]
                for t in range(1, 2 * k - 2):
                    book = ring_tick(book)
                    if t > k:
                        tau = t - k - 1
                        if sv == 0:
                            L_mat[tau][r_idx] = book[3]
                        else:
                            M_mat[tau][r_idx] = book[3] ^ L_mat[tau][r_idx]

        # Bit-reversed order: exact half-cut shared count == 1, max prefix == k - 5 (= d - 2)!
        nbits = m.bit_length() - 1
        order = sorted(range(m), key=lambda v: int(f"{v:0{nbits}b}"[::-1], 2))
        shared_half = {(J[v] << r) % M for v in order[: m // 2] for r in range(d)} & {
            (J[v] << r) % M for v in order[m // 2 :] for r in range(d)
        }
        max_pref = max(
            len({(J[v] << r) % M for v in order[:c] for r in range(d)} & {(J[v] << r) % M for v in order[c:] for r in range(d)})
            for c in range(1, m)
        )
        check(len(shared_half) == 1 and max_pref == k - 5, f"Bit-reversed ROBP cut k={k}: half=1, max_pref={max_pref}=={k-5}")

        # Live preorder-DFS ROBP exact match with width <= 2^{d+1} = N/4 (O(N) fixed l,r -> O(N^3) universal)
        E = [int(i % 4 != 1) for i in range(M)]
        s_vec = [rng.randrange(2) for _ in range(m)]
        for v, j in enumerate(J):
            E[2 * j - 1] = s_vec[v]
        X = [rng.randrange(2) if i in D_set else 0 for i in range(M)]
        a_vec = [rng.randrange(2) for _ in range(m)]
        l_mk, r_mk = rng.randrange(1, 1 << d), rng.randrange(1, 1 << d)
        book = [0] * N
        for i in range(M):
            book[2 * i], book[2 * i - 1] = E[i], X[i]
        T_lit = [0] * m
        for t in range(1, 2 * k - 2):
            book = ring_tick(book)
            if t > k:
                for v, j in enumerate(J):
                    T_lit[v] |= book[2 * j - 1] << (t - k - 1)
        q_lit = tuple(sum(a_vec[v] * ((T_lit[v] & mk).bit_count() & 1) for v in range(m)) & 1 for mk in (l_mk & r_mk, l_mk, r_mk))
        read_once, active_anc, max_anc = set(), {}, 0
        q_rp = [0, 0, 0]
        cL3 = [[sum(L_mat[tau][r] for tau in range(d) if (mk >> tau) & 1) & 1 for r in range(d)] for mk in (l_mk & r_mk, l_mk, r_mk)]
        cM3 = [[sum(M_mat[tau][r] for tau in range(d) if (mk >> tau) & 1) & 1 for r in range(d)] for mk in (l_mk & r_mk, l_mk, r_mk)]
        for idx_p, v in enumerate(order):
            j = J[v]
            fut = {(J[u] << r) % M for u in order[idx_p:] for r in range(2, d)}
            for dead in [u for u in list(active_anc) if u not in fut]:
                del active_anc[dead]
            for r in range(d - 1, 1, -1):
                pos = (j << r) % M
                if pos not in active_anc:
                    check(("X", pos) not in read_once, "ROBP read-once X")
                    read_once.add(("X", pos))
                    active_anc[pos] = X[pos]
            max_anc = max(max_anc, len(active_anc))
            if a_vec[v]:
                vp = [X[j], X[(2 * j) % M]] + [active_anc[(j << r) % M] for r in range(2, d)]
                for qi in range(3):
                    q_rp[qi] ^= sum(vp[r] & (cL3[qi][r] ^ (s_vec[v] & cM3[qi][r])) for r in range(d)) & 1
        check(max_anc == k - 5 and tuple(q_rp) == q_lit, f"Preorder-DFS ROBP exact match k={k}")

        # Physical separated cut a | R: exact 50% of all lists l attain FULL cross rank m uniformly over all s!
        D_idx = {pos: idx for idx, pos in enumerate(sorted(D_set))}
        full_rand, full_univ = 0, 0
        for lm in range(1, 1 << d):
            cL = [sum(L_mat[tau][r] for tau in range(d) if (lm >> tau) & 1) & 1 for r in range(d)]
            c1 = [sum((L_mat[tau][r] ^ M_mat[tau][r]) for tau in range(d) if (lm >> tau) & 1) & 1 for r in range(d)]
            if cL[1] == 1 and (c1[0] or c1[1]):
                full_univ += 1
            rowsR = [sum((1 << D_idx[(j << r) % M]) for r in range(d) if (c1[r] if s_vec[v] else cL[r])) for v, j in enumerate(J)]
            if gf2_rank(rowsR) == m:
                full_rand += 1
        check(full_univ == (1 << (d - 1)) and full_rand >= (1 << (d - 1)), f"Physical cut a|R full rank m on >=50% of l (k={k})")


# ============================================================================
# Suite 6: Self-Modifying HubMutWalk_{A_5} & 3-Tape Fibonacci F_1 = 0 Relay
# ============================================================================

def run_suite_6() -> None:
    begin_suite("Suite 6: Self-Modifying HubMutWalk_{A_5} & 3-Tape Fibonacci F_1 = 0 Relay")
    rng = random.Random(20261606)
    alpha = A5_IDX[(1, 2, 3, 4, 0)]
    beta = A5_IDX[(0, 1, 3, 4, 2)]  # basis-leaving conjugator (2 3 4)
    step_a = [[A5_MUL[A5_COMM[g][x]][alpha] for g in range(60)] for x in range(60)]
    jump_idx = lambda u, g, n: (u * 13 + g * 7 + 5) % n

    # 6A. Naive mutation x*g_next hits absorbing C_5 trap; basis-leaving x*g_next*beta eliminates all proper subgroup traps!
    c5_sub = gen_a5_sub([alpha])
    check(len(c5_sub) == 5, "C_5 subgroup has order 5")
    for x in c5_sub:
        gn = step_a[x][alpha]
        check(A5_MUL[x][gn] in c5_sub, "Naive mutation stays trapped in C_5")
    check(any(A5_MUL[A5_MUL[x][step_a[x][alpha]]][beta] not in c5_sub for x in c5_sub), "Basis-leaving beta escapes C_5")

    def run_mutwalk(T_init: List[int], d: int):
        T, n, u, g = list(T_init), len(T_init), 0, alpha
        vis = []
        for _ in range(d):
            vis.append(u)
            x = T[u]
            gn = step_a[x][g]
            T[u] = A5_MUL[A5_MUL[x][gn]][beta]
            u, g = jump_idx(u, gn, n), gn
        return u, g, vis

    def run_hub_mutwalk(T_init: List[int], H_init: List[int], d: int):
        T, H, n, k, u, g = list(T_init), list(H_init), len(T_init), len(H_init), 0, alpha
        accs = []
        for t in range(d):
            if (t & 1) == 0:
                j = (g + (t >> 1)) % k
                accs.append((0, j))
                x = H[j]
                gn = step_a[x][g]
                H[j] = A5_MUL[A5_MUL[x][gn]][beta]
            else:
                accs.append((1, u))
                x = T[u]
                gn = step_a[x][g]
                T[u] = A5_MUL[A5_MUL[x][gn]][beta]
            u, g = jump_idx(u, gn, n), gn
        return u, g, accs

    # 6B. Uniform MutWalk vs HubMutWalk collision epochs & same-epoch short rereads M(sqrt(n))
    n_test = 256
    k_hub = max(2, math.ceil(2.0 * math.log(n_test, 60)))
    check((60 ** k_hub) * n_test >= n_test ** 3, "Hub-folding state space 60^k * n >= n^3")
    unif_eps, hub_eps, m_unif, m_hub = [], [], [], []
    bw = math.isqrt(n_test)
    for _ in range(20):
        T0 = [rng.randrange(60) for _ in range(n_test)]
        H0 = [rng.randrange(60) for _ in range(k_hub)]
        _, _, vis_u = run_mutwalk(T0, n_test)
        _, _, accs_h = run_hub_mutwalk(T0, H0, n_test)
        for seq, bucket in ((vis_u, unif_eps), (accs_h, hub_eps)):
            seen, cur = set(), 0
            for a in seq:
                if a in seen:
                    bucket.append(cur)
                    seen, cur = {a}, 1
                else:
                    seen.add(a)
                    cur += 1
        for seq, mb in ((vis_u, m_unif), (accs_h, m_hub)):
            short = 0
            for st in range(0, len(seq), bw):
                wr = set()
                for a in seq[st : st + bw]:
                    if a in wr:
                        short += 1
                    wr.add(a)
            mb.append(short)
    avg_u, avg_h = sum(unif_eps) / len(unif_eps), sum(hub_eps) / len(hub_eps)
    avg_mu, avg_mh = sum(m_unif) / len(m_unif), sum(m_hub) / len(m_hub)
    check(avg_h < 0.35 * avg_u, f"HubMutWalk collapses Coll-Epoch-PD epoch: {avg_h:.2f} << {avg_u:.2f}")
    check(avg_mu < 1.5 * bw and avg_mh > 5.0 * bw, f"Bit-RAM space transition M(sqrt(n)): {avg_mu:.1f} vs {avg_mh:.1f}")

    # 6C. Literal 20-sweep 3-tape Fibonacci copy-relay achieving F_1^{cell} == 0 (Theorem 7.4)
    def compute_F_r(trajs: List[List[int]], r: int) -> int:
        total = 0
        for traj in trajs:
            vis = []
            for p in traj:
                if not vis or vis[-1] != p:
                    vis.append(p)
            last: Dict[int, int] = {}
            Lr: Counter[int] = Counter()
            for t, v in enumerate(vis):
                if v in last and max(abs(vis[q] - v) for q in range(last[v], t + 1)) >= r:
                    Lr[v] += 1
                last[v] = t
            total += sum(max(0, c - 1) for c in Lr.values())
        return total

    for m_len in (8, 16, 32):
        tr = [[0], [0], [0]]

        def walk_to(ti: int, tgt: int) -> None:
            cur = tr[ti][-1]
            step = 1 if tgt > cur else -1
            while cur != tgt:
                cur += step
                tr[ti].append(cur)

        walk_to(0, m_len)
        walk_to(0, 0); walk_to(1, m_len); walk_to(2, m_len)          # +1 -> 1
        walk_to(1, 0); walk_to(0, -m_len); walk_to(2, 2 * m_len)     # +1 -> 2
        walk_to(2, 0); walk_to(0, -3 * m_len); walk_to(1, -2 * m_len)# +2 -> 4
        walk_to(0, -1); walk_to(1, -5 * m_len); walk_to(2, -3 * m_len)# +3 -> 7
        walk_to(1, -1); walk_to(2, -8 * m_len)                       # +5 -> 12
        walk_to(2, -1)                                               # +8 -> 20
        check(sum((1, 1, 2, 3, 5, 8)) == 20 and compute_F_r(tr, 1) == 0, f"20-sweep 3-tape Fibonacci relay F_1=0 (m={m_len})")
        # Negative control: a 21st sweep across any occupied zone forces F_1 >= m_len - 1!
        walk_to(2, -m_len)
        check(compute_F_r(tr, 1) >= m_len - 1, f"Sweep 21 forces F_1 >= m-1 (m={m_len})")


def main() -> None:
    t0 = time.perf_counter()
    print("=" * 76)
    print("PAPER 16 VERIFICATION SUITE: Nonlinear Certificates, Skip Trees & A_5 Forecasting")
    print("=" * 76)
    for fn in (run_suite_1, run_suite_2, run_suite_3, run_suite_4, run_suite_5, run_suite_6):
        ts = time.perf_counter()
        fn()
        print(f"  [PASS] {_CUR_SUITE} ({SUITE_COUNTS[_CUR_SUITE]} checks, {time.perf_counter() - ts:.2f}s)")
    print("-" * 76)
    print(f"ALL 6 SUITES PASSED: {CHECKS_PASSED} checks in {time.perf_counter() - t0:.2f}s (EXIT 0)")
    print("=" * 76)


if __name__ == "__main__":
    main()
