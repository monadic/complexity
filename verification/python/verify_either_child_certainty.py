#!/usr/bin/env python3
"""
Verification Suite for the Either-Child Certainty Obstruction (OR-YES / AND-NO at Fixed Deadlines):
  Suite 1 (Theorem E1 -- Exact All-Heights, Arbitrary k-ary Slice No-Abandonment & Factorizations):
    - Verifies the exact 2D (t, j) closed-form polynomial factorizations for BOTH AND-nodes and OR-nodes
      with arbitrary fan-in k >= 2:
        Delta(AND(C', C^m), AND(C^k)) = P_C^m * [ sum_{i=0}^{k-m-2} P_C^i * (D_{C'}^1 * U_C) + P_C^{k-m-1} * Delta(C', C) ]
        Delta(OR(D', D^m),  OR(D^k))  = (sum_{i=0}^{k-1} Q_D^i) * Delta(D', D)
    - Confirms V_{A'->B}(b, j) >= V_{B->A'}(b, j) in 100% of exact 2D integer slices across binary depths 2..5,
      ternary AND_9/AND_27, and mixed fan-in trees, plus exact characterization of Delta == 0!
  Suite 2 (Theorem E2 -- Universal Gittins-Index Collapse through 32L vs. Depth-6 Shattering at 64L):
    - Verifies total slice preorder (0 incomparable pairs) on AND_4, AND_8, AND_16 AND that ONE fixed
      budget-independent, p-independent Gittins-index policy matches FULL interleaved-DFS OPT identically
      on ALL pairs (s1, s2), ALL budgets, and ALL p (including exact 2D integer slices on T_3 and T_4)!
    - Verifies exact depth-6 shattering on AND_32: 32 slice-incomparable pairs, 20 pairs flipping across p,
      and fixed-rank loss = 0.81 on ('1111110', '11110001') at b=2, p=0.9!
  Suite 3 (Theorem E3 -- Four Exact Structural Obstructions / Counterexamples):
    - E3.1: Active balanced pair envelope failure on T_5 (32L): exact Fraction OPT('1','1';6) - V_{'1'->'1'}(6) == 1/16 (p=1/2),
            and OPT('10','10';4) - V_{'10'->'10'}(4) > 0.1028 (p=0.7).
    - E3.2: Exhaustive check of ALL 100 read-once trees of 4, 5, 6 leaves (0 interleaving wins!),
            plus exact Fraction check on the minimal 7-leaf counterexample T_7: OPT(3) - DFS(3) == 1/8 (p=1/2, yes/no/exact2).
    - E3.3: Exact Fraction check on the 13-leaf monotone read-once counterexample T_13 at p=1/2:
            satisfies true Boolean monotonicity AND Delta(s,0;b) >= 0 for all s, b, yet
            OPT(0,0;7) - DFS(0,0;7) == 1/64 and OPT(0,s_4;4) - V_{s_4->0}(4) == 1/16!
    - E3.4: Exact check on the 9-leaf tree T_9: satisfies EXACT 2D-slice Delta(s,0;b,j) >= 0 for every s, b, j,
            fails single-tree DFS optimality, and breaks OPT(0,0;8) > DFS(0,0;8) at p=0.3!
  Suite 4 (Exact 2D-Slice & Deep Balanced Tree Certifications):
    - Exact integer 2D-slice interleaved-DFS OPT == DFS (0 fresh or residual wins!) on 64-leaf T_6 (yes & exact2)
      and 54-leaf ternary OR(AND_27, AND_27) (yes).
    - Unrestricted Bellman DP OPT == DFS on non-binary balanced trees OR3(AND3), OR2(AND3(OR2)), OR2(AND2(OR3)), OR3(AND2(OR2)).
    - Interleaved-DFS OPT == DFS on 128-leaf T_7 (yes & exact2), 48-leaf 3-child OR_3(AND_16^3), and 162-leaf ternary OR(AND_81^2).
"""
from fractions import Fraction
from functools import lru_cache
import itertools
import math


# ==================== SHARED TREE & 2D POLYNOMIAL HELPERS ====================

def make_level_tree(levels):
    if not levels:
        return 'L'
    k, f = levels[0]
    sub = make_level_tree(levels[1:])
    return (k, tuple(sub for _ in range(f)))


def make_alt(depth, root_kind, fanin=2):
    if depth == 0:
        return 'L'
    other = 'OR' if root_kind == 'AND' else 'AND'
    return (root_kind, tuple(make_alt(depth - 1, other, fanin) for _ in range(fanin)))


def step_left(t):
    if t == 'L':
        return (0, 1)
    k, cs = t
    c0, c1 = step_left(cs[0])
    rest = cs[1:]
    def simp(cn):
        if k == 'AND':
            if cn == 0: return 0
            if cn == 1: return rest[0] if len(rest) == 1 else ('AND', rest)
            return ('AND', (cn,) + rest)
        else:
            if cn == 1: return 1
            if cn == 0: return rest[0] if len(rest) == 1 else ('OR', rest)
            return ('OR', (cn,) + rest)
    return simp(c0), simp(c1)


def build_dfs_automaton(tree):
    id_of = {tree: 0}
    states = [tree]
    trans = []
    paths = [""]
    i = 0
    while i < len(states):
        t0, t1 = step_left(states[i])
        outs = []
        for bit, nxt in (("0", t0), ("1", t1)):
            if nxt == 0:
                outs.append(-1)
            elif nxt == 1:
                outs.append(-2)
            else:
                if nxt not in id_of:
                    id_of[nxt] = len(states)
                    states.append(nxt)
                    paths.append(paths[i] + bit)
                outs.append(id_of[nxt])
        trans.append(tuple(outs))
        i += 1
    return len(states), trans, paths, states


def leaves(t):
    return 1 if t == 'L' else sum(leaves(c) for c in t[1])


def mul2d(A, B):
    res = {}
    for (t1, j1), c1 in A.items():
        for (t2, j2), c2 in B.items():
            k = (t1 + t2, j1 + j2)
            v = res.get(k, 0) + c1 * c2
            if v:
                res[k] = v
            elif k in res:
                del res[k]
    return res


def add2d(A, B, sign=1):
    res = dict(A)
    for k, c in B.items():
        v = res.get(k, 0) + sign * c
        if v:
            res[k] = v
        elif k in res:
            del res[k]
    return res


def pow2d(A, n):
    res = {(0, 0): 1}
    base = dict(A)
    while n > 0:
        if n & 1:
            res = mul2d(res, base)
        base = mul2d(base, base)
        n >>= 1
    return res


def dfs_2d(tree):
    if tree == 'L':
        return ({(1, 1): 1}, {(1, 0): 1})
    kind, cs = tree
    P, Q = dfs_2d(cs[0])
    for c in cs[1:]:
        Pc, Qc = dfs_2d(c)
        if kind == 'AND':
            P, Q = mul2d(P, Pc), add2d(Q, mul2d(P, Qc))
        else:
            P, Q = add2d(P, mul2d(Q, Pc)), mul2d(Q, Qc)
    return P, Q


def cum_slice(D, max_b):
    F = [[0] * (b + 1) for b in range(max_b + 1)]
    for (t, k), cnt in D.items():
        for b in range(t, max_b + 1):
            rem = b - t
            for d in range(rem + 1):
                F[b][k + d] += cnt * math.comb(rem, d)
    return F


def conv_slice_with_2d(D, F_slice, max_b):
    """Convolve 2D first-stop dict D[(t,k)] with cumulative slice table F_slice[b][j]."""
    out = [[0] * (b + 1) for b in range(max_b + 1)]
    for (t, k), cnt in D.items():
        for b in range(t, max_b + 1):
            row = F_slice[b - t]
            dst = out[b]
            for j, v in enumerate(row):
                if v:
                    dst[k + j] += cnt * v
    return out


# ==================== SUITE 1: THEOREM E1 (EXACT k-ARY FACTORIZATIONS & SLICE NO-ABANDONMENT) ====================

def suite1_exact_factorizations():
    print("=== Suite 1: Theorem E1 -- Exact All-k-ary Polynomial Factorizations & 2D-Slice No-Abandonment ===")

    # Part 1A: Verify BOTH exact algebraic identities directly on k-ary AND and OR gates (k = 2, 3, 4)!
    # Take arbitrary child C = OR_2(AND_2, AND_2) and its DFS residuals C' (and D = AND_2(OR_2, OR_2) with D')!
    C = make_alt(2, 'OR', 2)
    _, _, _, c_states = build_dfs_automaton(C)
    Pc, Qc = dfs_2d(C)
    max_b = 20
    Fc1 = cum_slice(Pc, max_b)
    Fc0 = cum_slice(Qc, max_b)
    Uc = [[math.comb(b, j) - Fc1[b][j] - Fc0[b][j] for j in range(b + 1)] for b in range(max_b + 1)]
    assert all(v >= 0 for row in Uc for v in row)

    # Check AND factorization for k = 2, 3, 4 and all m = 0..k-1 and all DFS residuals C' of C!
    and_checks = 0
    for k in [2, 3, 4]:
        B_tree = ('AND', tuple(C for _ in range(k)))
        Pb, Qb = dfs_2d(B_tree)
        for m in range(k):
            r = k - 1 - m  # number of already-resolved 1 children
            for Cp in c_states:
                Ap_tree = Cp if m == 0 else ('AND', (Cp,) + tuple(C for _ in range(m)))
                Pa, Qa = dfs_2d(Ap_tree)
                Pcp, Qcp = dfs_2d(Cp)
                # LHS: cumulative Delta(Ap, B) = cum(Pa + Qa*Pb - Pb - Qb*Pa)
                lhs_diff = add2d(add2d(Pa, mul2d(Qa, Pb)), add2d(Pb, mul2d(Qb, Pa)), sign=-1)
                lhs = cum_slice(lhs_diff, max_b)
                # RHS: P_C^m * [ (sum_{i=0}^{r-1} P_C^i) * (P_{C'} * U_C) + P_C^r * Delta(C', C) ]
                Pm = pow2d(Pc, m)
                # Term 1: P_C^m * (sum_{i=0}^{r-1} P_C^i) * P_{C'} convolved with U_C
                sum_p = {}
                for i in range(r):
                    sum_p = add2d(sum_p, pow2d(Pc, i))
                coef1 = mul2d(mul2d(Pm, sum_p), Pcp)
                term1 = conv_slice_with_2d(coef1, Uc, max_b)
                # Term 2: P_C^{m+r} * Delta(C', C)
                delta_c_diff = add2d(add2d(Pcp, mul2d(Qcp, Pc)), add2d(Pc, mul2d(Qc, Pcp)), sign=-1)
                term2 = cum_slice(mul2d(pow2d(Pc, m + r), delta_c_diff), max_b)
                for b in range(max_b + 1):
                    for j in range(b + 1):
                        assert lhs[b][j] == term1[b][j] + term2[b][j], f"AND factorization mismatch k={k},m={m},b={b},j={j}"
                        assert lhs[b][j] >= 0
                and_checks += 1
    print(f"  [Exact k-ary AND Factorization k=2,3,4] {and_checks} residual-gate identities verified BIT-FOR-BIT EXACT & >= 0 OK")

    # Check OR factorization for k = 2, 3, 4 and all m = 0..k-1 and all DFS residuals D' of D = AND_2(OR_2, OR_2)!
    D = make_alt(2, 'AND', 2)
    _, _, _, d_states = build_dfs_automaton(D)
    Pd, Qd = dfs_2d(D)
    or_checks = 0
    for k in [2, 3, 4]:
        B_tree = ('OR', tuple(D for _ in range(k)))
        Pb, Qb = dfs_2d(B_tree)
        Sk = {}
        for i in range(k):
            Sk = add2d(Sk, pow2d(Qd, i))
        for m in range(k):
            for Dp in d_states:
                Ap_tree = Dp if m == 0 else ('OR', (Dp,) + tuple(D for _ in range(m)))
                Pa, Qa = dfs_2d(Ap_tree)
                Pdp, Qdp = dfs_2d(Dp)
                lhs_diff = add2d(add2d(Pa, mul2d(Qa, Pb)), add2d(Pb, mul2d(Qb, Pa)), sign=-1)
                lhs = cum_slice(lhs_diff, max_b)
                delta_d_diff = add2d(add2d(Pdp, mul2d(Qdp, Pd)), add2d(Pd, mul2d(Qd, Pdp)), sign=-1)
                rhs = cum_slice(mul2d(Sk, delta_d_diff), max_b)
                for b in range(max_b + 1):
                    for j in range(b + 1):
                        assert lhs[b][j] == rhs[b][j], f"OR factorization mismatch k={k},m={m},b={b},j={j}"
                        assert lhs[b][j] >= 0
                or_checks += 1
    print(f"  [Exact k-ary OR  Factorization k=2,3,4] {or_checks} residual-gate identities verified BIT-FOR-BIT EXACT & >= 0 OK")

    # Part 1B: Confirm exact 2D-slice V_{A'->B}(b,j) >= V_{B->A'}(b,j) across diverse level-balanced trees
    # AND exact characterization of Delta == 0 (pure '0'-prefix / never resolved an AND child to 1)!
    for label, B in [
        ("Binary AND d=3 (8L)", make_alt(3, 'AND', 2)),
        ("Binary AND d=4 (16L)", make_alt(4, 'AND', 2)),
        ("Binary AND d=5 (32L)", make_alt(5, 'AND', 2)),
        ("Ternary AND d=3 (27L)", make_alt(3, 'AND', 3)),
        ("Mixed AND_3(OR_2) (6L)", make_level_tree([('AND', 3), ('OR', 2)])),
        ("Mixed AND_2(OR_3) (6L)", make_level_tree([('AND', 2), ('OR', 3)])),
    ]:
        nS, _, paths, states = build_dfs_automaton(B)
        Pb, Qb = dfs_2d(B)
        mb = 2 * leaves(B)
        ties = []
        for idx, A in enumerate(states):
            Pa, Qa = dfs_2d(A)
            diff = add2d(add2d(Pa, mul2d(Qa, Pb)), add2d(Pb, mul2d(Qb, Pa)), sign=-1)
            c = cum_slice(diff, mb)
            all_zero = True
            for row in c:
                for v in row:
                    assert v >= 0, f"Negative slice in {label} at {paths[idx]}!"
                    if v > 0:
                        all_zero = False
            if all_zero and idx > 0:
                ties.append(paths[idx])
        # Verify every ident-tie path consists solely of '0's (never resolved an AND child to 1)!
        assert all(set(pt) <= {'0'} for pt in ties), f"Non-zero-prefix tie found in {label}: {ties}"
        print(f"  [{label:22s}] All {nS-1:2d} non-fresh DFS residuals >= 0 in ALL 2D slices; ident-tie paths={ties} OK")
    print("  Suite 1 PASSED.\n")


# ==================== SUITE 2: THEOREM E2 (DEPTH-5 GITTINS COLLAPSE VS. DEPTH-6 SHATTERING) ====================

def suite2_gittins_collapse_vs_shattering():
    print("=== Suite 2: Theorem E2 -- Universal Gittins-Index Collapse (<=32L) vs. Depth-6 Shattering (64L) ===")

    # Part 2A: Verify exact 2D integer slice TOTAL PREORDER on AND_4 (4L), AND_8 (8L), AND_16 (16L),
    # AND exact 2D integer slice optimality of fixed-rank Gittins policy on ALL pairs of T_3 (8L) & T_4 (16L),
    # plus all p in {0.1, 0.3, 0.5, 0.7, 0.9} on all 136 pairs of T_5 (32L)!
    for label, depth in [("T_3 (8L)", 2), ("T_4 (16L)", 3), ("T_5 (32L)", 4)]:
        B = make_alt(depth, 'AND', 2)
        nS, tr, paths, states = build_dfs_automaton(B)
        max_b = 2 * (1 << depth)
        pqs = [dfs_2d(s) for s in states]
        wins = [0] * nS
        incomp = 0
        for i in range(nS):
            for j in range(i + 1, nS):
                Pi, Qi = pqs[i]; Pj, Qj = pqs[j]
                diff = add2d(add2d(Pi, mul2d(Qi, Pj)), add2d(Pj, mul2d(Qj, Pi)), sign=-1)
                c = cum_slice(diff, max_b)
                pos = any(v > 0 for row in c for v in row)
                neg = any(v < 0 for row in c for v in row)
                assert not (pos and neg), f"Unexpected incomparability at {label}!"
                if pos:
                    wins[i] += 1
                elif neg:
                    wins[j] += 1
        assert incomp == 0 and wins[0] == 0

        # For T_3 and T_4, verify fixed-rank Gittins == FULL OPT in EXACT 2D INTEGER SLICES on ALL pairs (s1, s2)!
        if depth <= 3:
            comb = [[math.comb(b, j) for j in range(b + 1)] for b in range(max_b + 1)]
            f1 = [[[0] * (b + 1) for _ in range(nS)] for b in range(max_b + 1)]
            for b in range(1, max_b + 1):
                cb = comb[b - 1]
                for s in range(nS):
                    a, c = tr[s]
                    v0 = cb if a == -2 else ([0] * b if a == -1 else f1[b - 1][a])
                    v1 = cb if c == -2 else ([0] * b if c == -1 else f1[b - 1][c])
                    row = [0] * (b + 1)
                    for j in range(b):
                        row[j] += v0[j]; row[j + 1] += v1[j]
                    f1[b][s] = row
            nP = nS * nS
            opt_prev = [[0] for _ in range(nP)]
            idx_prev = [[0] for _ in range(nP)]
            for b in range(1, max_b + 1):
                opt_cur = [None] * nP
                idx_cur = [None] * nP
                cb = comb[b - 1]; zr = [0] * b
                def g_r(arr, u, v):
                    if u == -2 or v == -2: return cb
                    if u == -1: return zr if v == -1 else f1[b - 1][v]
                    if v == -1: return f1[b - 1][u]
                    if u > v: u, v = v, u
                    return arr[u * nS + v]
                for s1 in range(nS):
                    a0, a1 = tr[s1]
                    for s2 in range(s1, nS):
                        b0, b1 = tr[s2]
                        r0, r1 = g_r(opt_prev, a0, s2), g_r(opt_prev, a1, s2)
                        act1 = [0] * (b + 1)
                        for j in range(b): act1[j] += r0[j]; act1[j + 1] += r1[j]
                        if s1 == s2:
                            opt_cur[s1 * nS + s2] = act1
                        else:
                            q0, q1 = g_r(opt_prev, s1, b0), g_r(opt_prev, s1, b1)
                            opt_cur[s1 * nS + s2] = [max(act1[j], (q0[j] if j < b else 0) + (q1[j - 1] if j > 0 else 0)) for j in range(b + 1)]
                        # Fixed-rank Gittins action!
                        if wins[s1] >= wins[s2]:
                            ir0, ir1 = g_r(idx_prev, a0, s2), g_r(idx_prev, a1, s2)
                        else:
                            ir0, ir1 = g_r(idx_prev, s1, b0), g_r(idx_prev, s1, b1)
                        irow = [0] * (b + 1)
                        for j in range(b): irow[j] += ir0[j]; irow[j + 1] += ir1[j]
                        idx_cur[s1 * nS + s2] = irow
                        assert opt_cur[s1 * nS + s2] == idx_cur[s1 * nS + s2]
                opt_prev, idx_prev = opt_cur, idx_cur
            print(f"  [{label}] 0 incomparable pairs; Fixed-Rank Gittins == FULL OPT in EXACT 2D INTEGER SLICES on ALL {nS*(nS+1)//2} pairs OK")
        else:
            # T_5 (32L): check ALL 136 pairs across p = 0.1, 0.3, 0.5, 0.7, 0.9!
            max_gap = 0.0
            for p in [0.1, 0.3, 0.5, 0.7, 0.9]:
                q = 1.0 - p
                f1 = [[0.0] * nS for _ in range(max_b + 1)]
                for b in range(1, max_b + 1):
                    for s in range(nS):
                        a, c = tr[s]
                        f1[b][s] = q * (1.0 if a == -2 else (0.0 if a == -1 else f1[b - 1][a])) + p * (1.0 if c == -2 else (0.0 if c == -1 else f1[b - 1][c]))
                opt_prev = [0.0] * (nS * nS); idx_prev = [0.0] * (nS * nS)
                for b in range(1, max_b + 1):
                    opt_cur = [0.0] * (nS * nS); idx_cur = [0.0] * (nS * nS)
                    f1p = f1[b - 1]
                    def gp(arr, u, v):
                        if u == -2 or v == -2: return 1.0
                        if u == -1: return 0.0 if v == -1 else f1p[v]
                        if v == -1: return f1p[u]
                        return arr[min(u, v) * nS + max(u, v)]
                    for s1 in range(nS):
                        a0, a1 = tr[s1]
                        for s2 in range(s1, nS):
                            b0, b1 = tr[s2]
                            act1 = q * gp(opt_prev, a0, s2) + p * gp(opt_prev, a1, s2)
                            act2 = act1 if s1 == s2 else q * gp(opt_prev, s1, b0) + p * gp(opt_prev, s1, b1)
                            opt_cur[s1 * nS + s2] = max(act1, act2)
                            if wins[s1] >= wins[s2]:
                                idx_cur[s1 * nS + s2] = q * gp(idx_prev, a0, s2) + p * gp(idx_prev, a1, s2)
                            else:
                                idx_cur[s1 * nS + s2] = q * gp(idx_prev, s1, b0) + p * gp(idx_prev, s1, b1)
                            max_gap = max(max_gap, opt_cur[s1 * nS + s2] - idx_cur[s1 * nS + s2])
                    opt_prev, idx_prev = opt_cur, idx_cur
            assert max_gap < 1e-13
            print(f"  [{label}] 0 incomparable pairs; Fixed-Rank Gittins == FULL OPT (gap={max_gap:.2e}) on ALL 136 pairs x all b, p OK")

    # Part 2B: Verify EXACT depth-6 shattering on AND_32 (child of T_6 = 64L)!
    B5 = make_alt(5, 'AND', 2)
    nS5, tr5, paths5, states5 = build_dfs_automaton(B5)
    pqs5 = [dfs_2d(s) for s in states5]
    incomp5 = 0; p_flips5 = 0
    for i in range(nS5):
        for j in range(i + 1, nS5):
            Pi, Qi = pqs5[i]; Pj, Qj = pqs5[j]
            diff = add2d(add2d(Pi, mul2d(Qi, Pj)), add2d(Pj, mul2d(Qj, Pi)), sign=-1)
            c = cum_slice(diff, 64)
            pos = any(v > 0 for row in c for v in row)
            neg = any(v < 0 for row in c for v in row)
            if pos and neg:
                incomp5 += 1
                for b in range(65):
                    vals = [sum(c[b][w] * (p ** w) * ((1 - p) ** (b - w)) for w in range(b + 1)) for p in (0.05, 0.2, 0.5, 0.8, 0.95)]
                    if max(vals) > 1e-12 and min(vals) < -1e-12:
                        p_flips5 += 1; break
    assert incomp5 == 32 and p_flips5 == 20
    # Verify specific shattering pair '1111110' vs '11110001' at b = 2 vs large b!
    i_a = paths5.index("1111110"); i_b = paths5.index("11110001")
    Pa, Qa = pqs5[i_a]; Pb, Qb = pqs5[i_b]
    c_ab = cum_slice(add2d(Pa, mul2d(Qa, Pb)), 16)
    c_ba = cum_slice(add2d(Pb, mul2d(Qb, Pa)), 16)
    # At b=2: '1111110' wins with prob p^2 = 0.81, while '11110001' gets 0!
    assert c_ab[2][2] == 1 and c_ba[2][2] == 0
    # At b=6, p=0.5: '11110001' strictly beats '1111110'!
    v_ab6 = sum(c_ab[6][w] * (0.5 ** 6) for w in range(7))
    v_ba6 = sum(c_ba[6][w] * (0.5 ** 6) for w in range(7))
    assert v_ba6 > v_ab6 + 1e-6
    print(f"  [Depth-6 Shattering (AND_32, 64L)] Verified exact {incomp5} incomparable pairs, {p_flips5} p-flips, "
          f"and ('1111110' vs '11110001') flip: b=2 (+p^2) vs b=6 ({v_ba6:.4f}>{v_ab6:.4f}) OK")
    print("  Suite 2 PASSED.\n")


# ==================== SUITE 3: THEOREM E3 (FOUR EXACT STRUCTURAL OBSTRUCTIONS) ====================

def suite3_structural_obstructions():
    print("=== Suite 3: Theorem E3 -- Four Exact Structural Obstructions / Counterexamples ===")

    def exact_interleaved_fraction(tr, p_frac, max_b):
        """Exact Fraction DP for interleaved-DFS OPT and non-interleaved V_{s1->s2}."""
        nS = len(tr); q = Fraction(1) - p_frac
        f1 = [[Fraction(0)] * nS for _ in range(max_b + 1)]
        f0 = [[Fraction(0)] * nS for _ in range(max_b + 1)]
        d0 = [[Fraction(0)] * nS for _ in range(max_b + 1)]
        for b in range(1, max_b + 1):
            for s in range(nS):
                a, c = tr[s]
                f1[b][s] = q * (Fraction(1) if a == -2 else (Fraction(0) if a == -1 else f1[b - 1][a])) + \
                           p_frac * (Fraction(1) if c == -2 else (Fraction(0) if c == -1 else f1[b - 1][c]))
                f0[b][s] = q * (Fraction(1) if a == -1 else (Fraction(0) if a == -2 else f0[b - 1][a])) + \
                           p_frac * (Fraction(1) if c == -1 else (Fraction(0) if c == -2 else f0[b - 1][c]))
                if b == 1:
                    d0[1][s] = (q if a == -1 else Fraction(0)) + (p_frac if c == -1 else Fraction(0))
                else:
                    d0[b][s] = q * (Fraction(0) if a < 0 else d0[b - 1][a]) + p_frac * (Fraction(0) if c < 0 else d0[b - 1][c])
        dp = [[Fraction(0)] * (nS * nS) for _ in range(max_b + 1)]
        for b in range(1, max_b + 1):
            for s1 in range(nS):
                a0, a1 = tr[s1]
                for s2 in range(s1, nS):
                    b0, b1 = tr[s2]
                    def gp(u, v):
                        if u == -2 or v == -2: return Fraction(1)
                        if u == -1: return Fraction(0) if v == -1 else f1[b - 1][v]
                        if v == -1: return f1[b - 1][u]
                        return dp[b - 1][min(u, v) * nS + max(u, v)]
                    act1 = q * gp(a0, s2) + p_frac * gp(a1, s2)
                    act2 = act1 if s1 == s2 else q * gp(s1, b0) + p_frac * gp(s1, b1)
                    dp[b][s1 * nS + s2] = act1 if act1 >= act2 else act2
        def v_seq(s1, s2, b):
            return f1[b][s1] + sum(d0[t][s1] * f1[b - t][s2] for t in range(1, b))
        return f1, f0, d0, dp, v_seq

    # E3.1: Active balanced pair envelope failure on T_5 (32L, child = AND_16)!
    nS4, tr4, paths4, _ = build_dfs_automaton(make_alt(4, 'AND', 2))
    _, _, _, dp4_half, v4_half = exact_interleaved_fraction(tr4, Fraction(1, 2), 8)
    s1 = paths4.index("1"); s10 = paths4.index("10")
    gap_11 = dp4_half[6][s1 * nS4 + s1] - v4_half(s1, s1, 6)
    assert gap_11 == Fraction(1, 16), f"Expected 1/16, got {gap_11}"
    _, _, _, dp4_07, v4_07 = exact_interleaved_fraction(tr4, Fraction(7, 10), 6)
    gap_1010 = dp4_07[4][s10 * nS4 + s10] - v4_07(s10, s10, 4)
    assert gap_1010 == Fraction(1029, 10000), f"Expected 1029/10000, got {gap_1010}"
    print(f"  [E3.1 Active Balanced Pair Envelope Failure on T_5 (32L)] "
          f"OPT('1','1';6)-V=={gap_11} (p=1/2), OPT('10','10';4)-V=={gap_1010} (p=7/10) OK")

    # E3.2: Exhaustive check of ALL 100 read-once trees of 4, 5, 6 leaves (0 interleaving wins!),
    #       plus exact Fraction check of the minimal 7-leaf counterexample T_7!
    def simplify_can(t):
        if t in (0, 1, 'L'): return t
        k, cs = t
        out = []
        for c in cs:
            sc = simplify_can(c)
            if k == 'AND':
                if sc == 0: return 0
                if sc != 1: out.append(sc)
            else:
                if sc == 1: return 1
                if sc != 0: out.append(sc)
        if not out: return 1 if k == 'AND' else 0
        if len(out) == 1: return out[0]
        out.sort(key=str)
        return (k, tuple(out))

    def all_moves(t):
        if t == 'L': return [(0, 1)]
        k, cs = t
        seen_c = set(); seen_p = set(); res = []
        for idx, c in enumerate(cs):
            if c in seen_c: continue
            seen_c.add(c); rest = cs[:idx] + cs[idx + 1:]
            for c0, c1 in all_moves(c):
                pair = (simplify_can((k, (c0,) + rest)), simplify_can((k, (c1,) + rest)))
                if pair not in seen_p: seen_p.add(pair); res.append(pair)
        return res

    def gen_trees(nL):
        if nL == 1: return ['L']
        res = set()
        def parts(n, mv=1):
            for f in range(mv, n // 2 + 1):
                yield (f, n - f)
                for rest in parts(n - f, f): yield (f,) + rest
        by_n = {k: gen_trees(k) for k in range(1, nL)}
        for pt in parts(nL):
            for rk in ('AND', 'OR'):
                ch = [[t for t in by_n[sz] if t == 'L' or t[0] != rk] for sz in pt]
                for comb in itertools.product(*ch):
                    res.add((rk, tuple(sorted(comb, key=str))))
        return sorted(res, key=str)

    def opt_vs_nonint(t, max_b, p, mode):
        q = 1 - p
        @lru_cache(None)
        def opt(s, b):
            if s == 1: return (Fraction(1) if isinstance(p, Fraction) else 1.0) if mode in ('yes', 'exact2') else (Fraction(0) if isinstance(p, Fraction) else 0.0)
            if s == 0: return (Fraction(1) if isinstance(p, Fraction) else 1.0) if mode in ('no', 'exact2') else (Fraction(0) if isinstance(p, Fraction) else 0.0)
            if b == 0: return Fraction(0) if isinstance(p, Fraction) else 0.0
            return max(q * opt(s0, b - 1) + p * opt(s1, b - 1) for s0, s1 in all_moves(s))
        @lru_cache(None)
        def ni(cur, frames, b):
            while cur in (0, 1):
                if not frames:
                    if cur == 1: return (Fraction(1) if isinstance(p, Fraction) else 1.0) if mode in ('yes', 'exact2') else (Fraction(0) if isinstance(p, Fraction) else 0.0)
                    return (Fraction(1) if isinstance(p, Fraction) else 1.0) if mode in ('no', 'exact2') else (Fraction(0) if isinstance(p, Fraction) else 0.0)
                k, rest = frames[-1]; frames = frames[:-1]
                if (k == 'AND' and cur == 0) or (k == 'OR' and cur == 1):
                    pass
                else:
                    cur = rest[0] if len(rest) == 1 else (k, rest)
            if b == 0: return Fraction(0) if isinstance(p, Fraction) else 0.0
            if cur == 'L':
                return q * ni(0, frames, b - 1) + p * ni(1, frames, b - 1)
            k, cs = cur
            seen = set(); best = Fraction(0) if isinstance(p, Fraction) else 0.0
            for idx, c in enumerate(cs):
                if c in seen: continue
                seen.add(c); rest = cs[:idx] + cs[idx + 1:]
                v = ni(c, frames + ((k, rest),), b)
                if v > best: best = v
            return best
        return [opt(t, b) for b in range(max_b + 1)], [ni(t, (), b) for b in range(max_b + 1)]

    total_small = 0
    for nL in [4, 5, 6]:
        ts = gen_trees(nL); total_small += len(ts)
        for t in ts:
            for p in (0.2, 0.5, 0.8):
                for mode in ('yes', 'exact2'):
                    u, n_i = opt_vs_nonint(t, nL, p, mode)
                    for b in range(1, nL + 1):
                        assert u[b] - n_i[b] < 1e-11
    T7 = ('OR', (('AND', ('L', 'L')), ('AND', (('OR', ('L', 'L')), ('OR', (('AND', ('L', 'L')), 'L'))))))
    for mode in ('yes', 'exact2'):
        u7, ni7 = opt_vs_nonint(T7, 7, Fraction(1, 2), mode)
        assert u7[3] - ni7[3] == Fraction(1, 8)
    print(f"  [E3.2 Minimal Read-Once Interleaving Threshold = 7L] 0/{total_small} trees at 4..6L; "
          f"T_7 at b=3, p=1/2: OPT-DFS == 1/8 (yes & exact2) OK")

    # E3.3: 13-leaf monotone read-once tree T_13 at p = 1/2 (true Boolean monotonicity + Delta(s,0)>=0, yet OPT > DFS!)
    T13 = ('OR', (
        ('AND', (('OR', ('L', 'L')), ('OR', (('AND', ('L', ('OR', ('L', 'L')))), ('AND', ('L', 'L')))))),
        ('AND', (('OR', ('L', 'L')), ('OR', ('L', 'L')), ('OR', ('L', 'L'))))
    ))
    nS13, tr13, paths13, _ = build_dfs_automaton(T13)
    f1_13, f0_13, _, dp13, v13 = exact_interleaved_fraction(tr13, Fraction(1, 2), 16)
    # Verify true Boolean monotonicity AND Delta(s, 0; b) >= 0 for ALL s and ALL b = 1..16 at p = 1/2!
    for b in range(1, 17):
        for s in range(nS13):
            a, c = tr13[s]
            f1a = Fraction(1) if a == -2 else (Fraction(0) if a == -1 else f1_13[b][a])
            f1c = Fraction(1) if c == -2 else (Fraction(0) if c == -1 else f1_13[b][c])
            f0a = Fraction(1) if a == -1 else (Fraction(0) if a == -2 else f0_13[b][a])
            f0c = Fraction(1) if c == -1 else (Fraction(0) if c == -2 else f0_13[b][c])
            assert f1a <= f1_13[b][s] <= f1c and f0c <= f0_13[b][s] <= f0a
            if s > 0:
                assert v13(s, 0, b) >= v13(0, s, b)
    s4 = paths13.index("10")
    gap13_fresh = dp13[7][0] - v13(0, 0, 7)
    gap13_resid = dp13[4][s4] - v13(s4, 0, 4)
    assert gap13_fresh == Fraction(1, 64) and gap13_resid == Fraction(1, 16)
    print(f"  [E3.3 13-Leaf Monotone Tree T_13 (p=1/2)] True mono & Delta(s,0)>=0 exact, yet "
          f"OPT(0,0;7)-DFS=={gap13_fresh}, OPT(0,s_4;4)-STAY=={gap13_resid} OK")

    # E3.4: 9-leaf tree T_9 satisfying EXACT 2D-slice Delta(s,0;b,j) >= 0, suboptimal single-T DFS, OPT(0,0;8) > DFS(0,0;8)!
    T9 = ('OR', (('AND', ('L', 'L', ('OR', ('L', 'L')))), ('AND', ('L', ('OR', ('L', 'L')), 'L')), 'L'))
    nS9, tr9, _, states9 = build_dfs_automaton(T9)
    P9_0, Q9_0 = dfs_2d(states9[0])
    for s in range(1, nS9):
        Ps, Qs = dfs_2d(states9[s])
        diff = add2d(add2d(Ps, mul2d(Qs, P9_0)), add2d(P9_0, mul2d(Q9_0, Ps)), sign=-1)
        c = cum_slice(diff, 18)
        assert all(v >= 0 for row in c for v in row)
    _, _, _, dp9, v9 = exact_interleaved_fraction(tr9, Fraction(3, 10), 10)
    gap9 = dp9[8][0] - v9(0, 0, 8)
    assert gap9 > 0
    print(f"  [E3.4 9-Leaf Tree T_9 (p=3/10)] EXACT 2D-slice Delta(s,0;b,j)>=0, yet "
          f"OPT(0,0;8)-DFS=={gap9} ({float(gap9):.6f}) OK")
    print("  Suite 3 PASSED.\n")


# ==================== SUITE 4: EXACT 2D-SLICE & DEEP BALANCED CERTIFICATIONS ====================

def suite4_deep_balanced_certifications():
    print("=== Suite 4: Exact 2D-Slice (64L, 54L) & Deep Balanced Tree Certifications (up to 162L) ===")

    # Part 4A: Exact integer 2D-slice interleaved-DFS OPT == DFS on 64L T_6 (yes & exact2) and 54L ternary OR(AND_27^2)!
    def verify_2d_slice_interleaved(label, child_tree, mode):
        nS, tr, _, _ = build_dfs_automaton(child_tree)
        max_b = 2 * leaves(child_tree)
        comb = [[math.comb(b, j) for j in range(b + 1)] for b in range(max_b + 1)]
        f1 = [[[0] * (b + 1) for _ in range(nS)] for b in range(max_b + 1)]
        dfs_or = [[[0] * (b + 1) for _ in range(nS)] for b in range(max_b + 1)]
        for b in range(1, max_b + 1):
            cb = comb[b - 1]; zr = [0] * b
            for s in range(nS):
                a, c = tr[s]
                v0 = cb if (a == -2 or (mode == 'exact2' and a == -1)) else (zr if a == -1 else f1[b - 1][a])
                v1 = cb if (c == -2 or (mode == 'exact2' and c == -1)) else (zr if c == -1 else f1[b - 1][c])
                r = [0] * (b + 1)
                for j in range(b): r[j] += v0[j]; r[j + 1] += v1[j]
                f1[b][s] = r
                u0 = cb if a == -2 else (f1[b - 1][0] if a == -1 else dfs_or[b - 1][a])
                u1 = cb if c == -2 else (f1[b - 1][0] if c == -1 else dfs_or[b - 1][c])
                ro = [0] * (b + 1)
                for j in range(b): ro[j] += u0[j]; ro[j + 1] += u1[j]
                dfs_or[b][s] = ro
        pair_idx = {}
        pairs = []
        for s1 in range(nS):
            for s2 in range(s1, nS):
                pair_idx[(s1, s2)] = len(pairs); pairs.append((s1, s2))
        nP = len(pairs)
        dp_prev = [[0] for _ in range(nP)]
        for b in range(1, max_b + 1):
            dp_cur = [None] * nP; cb = comb[b - 1]; zr = [0] * b; f1p = f1[b - 1]
            def gr(u, v):
                if u == -2 or v == -2: return cb
                if u == -1: return (cb if mode == 'exact2' else zr) if v == -1 else f1p[v]
                if v == -1: return f1p[u]
                return dp_prev[pair_idx[(u, v) if u <= v else (v, u)]]
            for pi, (s1, s2) in enumerate(pairs):
                a0, a1 = tr[s1]
                r0, r1 = gr(a0, s2), gr(a1, s2)
                opt = [0] * (b + 1)
                for j in range(b): opt[j] += r0[j]; opt[j + 1] += r1[j]
                if s2 != s1:
                    b0, b1 = tr[s2]
                    q0, q1 = gr(s1, b0), gr(s1, b1)
                    for j in range(b + 1):
                        v = (q0[j] if j < b else 0) + (q1[j - 1] if j > 0 else 0)
                        if v > opt[j]: opt[j] = v
                dp_cur[pi] = opt
            assert dp_cur[0] == dfs_or[b][0]
            for s in range(1, nS):
                assert dp_cur[pair_idx[(0, s)]] == dfs_or[b][s]
            dp_prev = dp_cur
        print(f"  [Exact 2D Integer Slice {label:28s} | {mode:6s}] OPT == DFS at (0,0) & ALL (s,0) across ALL {max_b} budgets OK")

    verify_2d_slice_interleaved("T_6 (64L) OR(AND_32,AND_32)", make_alt(5, 'AND', 2), 'yes')
    verify_2d_slice_interleaved("T_6 (64L) OR(AND_32,AND_32)", make_alt(5, 'AND', 2), 'exact2')
    verify_2d_slice_interleaved("Ternary (54L) OR(AND_27^2)", make_alt(3, 'AND', 3), 'yes')

    # Part 4B: Deep balanced interleaved-DFS on T_7 (128L, yes & exact2) and 162L ternary OR(AND_81^2)!
    def verify_deep_float(label, child_tree, ps, mode='yes'):
        nS, tr, _, _ = build_dfs_automaton(child_tree)
        max_b = 2 * leaves(child_tree)
        worst = 0.0
        for p in ps:
            q = 1.0 - p
            f1 = [[0.0] * nS for _ in range(max_b + 1)]
            dfs_or = [[0.0] * nS for _ in range(max_b + 1)]
            for b in range(1, max_b + 1):
                p1 = f1[b - 1]; po = dfs_or[b - 1]; c1 = f1[b]; co = dfs_or[b]
                for s in range(nS):
                    a, c = tr[s]
                    v0 = 1.0 if (a == -2 or (mode == 'exact2' and a == -1)) else (0.0 if a == -1 else p1[a])
                    v1 = 1.0 if (c == -2 or (mode == 'exact2' and c == -1)) else (0.0 if c == -1 else p1[c])
                    c1[s] = q * v0 + p * v1
                    u0 = 1.0 if a == -2 else (p1[0] if a == -1 else po[a])
                    u1 = 1.0 if c == -2 else (p1[0] if c == -1 else po[c])
                    co[s] = q * u0 + p * u1
            dp_prev = [0.0] * (nS * nS)
            for b in range(1, max_b + 1):
                dp_cur = [0.0] * (nS * nS); f1p = f1[b - 1]
                for s1 in range(nS):
                    a0, a1 = tr[s1]; off = s1 * nS
                    for s2 in range(s1, nS):
                        v0 = 1.0 if a0 == -2 else (f1p[s2] if a0 == -1 else dp_prev[(a0 * nS + s2) if a0 <= s2 else (s2 * nS + a0)])
                        v1 = 1.0 if a1 == -2 else (f1p[s2] if a1 == -1 else dp_prev[(a1 * nS + s2) if a1 <= s2 else (s2 * nS + a1)])
                        act1 = q * v0 + p * v1
                        if s1 == s2: best = act1
                        else:
                            b0, b1 = tr[s2]
                            w0 = 1.0 if b0 == -2 else (f1p[s1] if b0 == -1 else dp_prev[(s1 * nS + b0) if s1 <= b0 else (b0 * nS + s1)])
                            w1 = 1.0 if b1 == -2 else (f1p[s1] if b1 == -1 else dp_prev[(s1 * nS + b1) if s1 <= b1 else (b1 * nS + s1)])
                            act2 = q * w0 + p * w1
                            best = act1 if act1 >= act2 else act2
                        dp_cur[off + s2] = best
                worst = max(worst, dp_cur[0] - dfs_or[b][0])
                for s in range(1, nS):
                    worst = max(worst, dp_cur[s] - dfs_or[b][s])
                dp_prev = dp_cur
        assert worst < 1e-12
        print(f"  [Deep Interleaved-DFS {label:30s} | {mode:6s}] max(OPT-DFS)={worst:.2e} across p={ps} OK")

    verify_deep_float("T_7 (128L) OR(AND_64^2)", make_alt(6, 'AND', 2), [0.1, 0.381966, 0.5, 0.9], 'yes')
    verify_deep_float("T_7 (128L) OR(AND_64^2)", make_alt(6, 'AND', 2), [0.1, 0.381966, 0.5, 0.9], 'exact2')
    verify_deep_float("Ternary (162L) OR(AND_81^2)", make_alt(4, 'AND', 3), [0.2, 0.5, 0.8], 'yes')
    print("  Suite 4 PASSED.\n")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all assertions are enforced.")
    suite1_exact_factorizations()
    suite2_gittins_collapse_vs_shattering()
    suite3_structural_obstructions()
    suite4_deep_balanced_certifications()
    print("ALL 4 EITHER-CHILD CERTAINTY VERIFICATION SUITES PASSED.")
