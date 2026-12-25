#!/usr/bin/env python3
"""
Phase 2C Verification Suite (ag/23-unrestricted-splitting-depth6)
Exact integer 2D-slice and exact scaled-integer rational verification for Paper 1 Open Problem #1:
Unrestricted internal splitting (OPT_U) vs. DFS on level-balanced alternating trees.

Standard library Python 3 ONLY. Zero floating-point tolerances anywhere.
Suites:
  1. Exact 2D-slice OPT_U == DFS across 44 balanced alternating trees (depths 2-4, binary & mixed
     arities, both AND-root and OR-root, YES / NO / TWO-SIDED).
  2. Exact rational (scaled-integer) FULL UNRESTRICTED 32-leaf binary T_5 (20,806 states, 13 direct
     root/prior/objective combinations covering all 30 cases by 0/1 duality & addition, b <= 32).
  3. Theorem U2 verification: exact generating-function identities + Max-Partner Priority (YES, NO,
     and TWO-SIDED per Round-3 audit) across 100 random unbalanced disjunctions of AND-of-two-ORs.
  4. Theorem U3 verification: 8L bad tie-break (p^2(1-p)), exact 12L O(2,3,2) & 16L O(2,2,2,2)
     shattering thresholds, 6-leaf witness O(A2, A(L,L,O2)) (p^3(1-p)), & OR(L,L) split penalties.
  5. Depth-6 64-leaf T_6 = OR(AND_32, AND_32):
     (5a) 4-grandchild splitting (11,782 states): FULL b <= 64 EXACT 2D INTEGER SLICES (2,145 slices)
          for YES and exact scaled-integer rational check (p in {1/10, 1/2, 9/10}) for BOTH, plus
          exact 2nd-step split-vs-abandonment assertions (0 vs 36 losing slices, first (7,7)).
     (5b) Asymmetric 4-block splitting on Child 1 (1,036 split AND_32 x 34 DFS AND_32 = 35,224
          allocated pairs, 33,916 reachable): exact rational check (p in {1/10, 1/2, 9/10}, b <= 64, YES).
"""

import random
import time
from fractions import Fraction
from math import comb


# ============================================================================
# Core Canonical State Space & Exact DFS First-Stopping Polynomials
# ============================================================================

class StateSpace:
    """Canonical symmetry-reduced state space of monotone read-once residuals."""

    def __init__(self):
        # 0 = const 0, 1 = const 1, 2 = unread leaf L
        self.id_of = {0: 0, 1: 1, 2: 2}
        self.node_of = [0, 1, 2]
        self.moves_of = [(), (), ((0, 1),)]
        self.leaves_of = [0, 0, 1]

    def intern_gate(self, op, children):
        decisive = 0 if op == 'A' else 1
        neutral = 1 - decisive
        flat = []
        for cid in children:
            if cid == decisive:
                return decisive
            if cid == neutral:
                continue
            node = self.node_of[cid]
            if isinstance(node, tuple) and node[0] == op:
                flat.extend(node[1])
            else:
                flat.append(cid)
        if not flat:
            return neutral
        if len(flat) == 1:
            return flat[0]
        flat.sort()
        key = (op, tuple(flat))
        sid = self.id_of.get(key)
        if sid is not None:
            return sid
        sid = len(self.node_of)
        self.id_of[key] = sid
        self.node_of.append(key)
        self.leaves_of.append(sum(self.leaves_of[c] for c in flat))
        self.moves_of.append(())
        moves = set()
        seen_c = set()
        for idx, cid in enumerate(flat):
            if cid in seen_c:
                continue
            seen_c.add(cid)
            rest = flat[:idx] + flat[idx + 1:]
            for u0, u1 in self.moves_of[cid]:
                n0 = self.intern_gate(op, rest + [u0])
                n1 = self.intern_gate(op, rest + [u1])
                moves.add((n0, n1))
        self.moves_of[sid] = tuple(sorted(moves))
        return sid

    def build_balanced(self, root_op, arities):
        if not arities:
            return 2
        child_op = 'O' if root_op == 'A' else 'A'
        c = self.build_balanced(child_op, arities[1:])
        return self.intern_gate(root_op, [c] * arities[0])

    def reachable(self, root_id):
        visited = set()
        stack = [root_id]
        while stack:
            s = stack.pop()
            if s in visited:
                continue
            visited.add(s)
            for u0, u1 in self.moves_of[s]:
                if u0 not in visited:
                    stack.append(u0)
                if u1 not in visited:
                    stack.append(u1)
        return sorted(visited)

    def fmt(self, sid):
        node = self.node_of[sid]
        if node == 0:
            return '0'
        if node == 1:
            return '1'
        if node == 2:
            return 'L'
        op, ch = node
        if all(c == 2 for c in ch):
            return f"{op}{len(ch)}"
        return f"{op}(" + ",".join(self.fmt(c) for c in ch) + ")"

    def rank1(self, sid):
        node = self.node_of[sid]
        if node == 1:
            return 0
        if node == 0:
            return 10**9
        if node == 2:
            return 1
        op, ch = node
        if op == 'A':
            return sum(self.rank1(c) for c in ch)
        return min(self.rank1(c) for c in ch)


def poly_mul(p, q):
    res = {}
    for (t1, j1), c1 in p.items():
        for (t2, j2), c2 in q.items():
            k = (t1 + t2, j1 + j2)
            nv = res.get(k, 0) + c1 * c2
            if nv == 0:
                res.pop(k, None)
            else:
                res[k] = nv
    return res


def poly_add(p, q):
    res = dict(p)
    for k, v in q.items():
        nv = res.get(k, 0) + v
        if nv == 0:
            res.pop(k, None)
        else:
            res[k] = nv
    return res


def dfs_first_stopping(root_op, arities):
    """Exact first-stopping (t, j) polynomials (D0, D1) of left-first DFS."""
    if not arities:
        return {(1, 0): 1}, {(1, 1): 1}
    child_op = 'O' if root_op == 'A' else 'A'
    c0, c1 = dfs_first_stopping(child_op, arities[1:])
    k = arities[0]
    d0, d1 = dict(c0), dict(c1)
    if root_op == 'A':
        for _ in range(k - 1):
            d0 = poly_add(d0, poly_mul(d1, c0))
            d1 = poly_mul(d1, c1)
    else:
        for _ in range(k - 1):
            d1 = poly_add(d1, poly_mul(d0, c1))
            d0 = poly_mul(d0, c0)
    return d0, d1


def dfs_cumulative(D, max_b):
    """Cumulative padded 2D-slice counts F[b][j] for 0 <= b <= max_b."""
    F = [[0]]
    for b in range(1, max_b + 1):
        prev = F[b - 1]
        cur = [0] * (b + 1)
        for j in range(b):
            pj = prev[j]
            cur[j] += pj
            cur[j + 1] += pj
        for (t, j), c in D.items():
            if t == b:
                cur[j] += c
        F.append(cur)
    return F


def eval_scaled_dfs(F, b, num, den):
    """Exact integer value den^b * sum_j F[b][j] (num/den)^j ((den-num)/den)^(b-j)."""
    q = den - num
    row = F[b]
    p_pow = [1] * (b + 1)
    q_pow = [1] * (b + 1)
    for k in range(1, b + 1):
        p_pow[k] = p_pow[k - 1] * num
        q_pow[k] = q_pow[k - 1] * q
    total = 0
    for j in range(b + 1):
        if row[j]:
            total += row[j] * p_pow[j] * q_pow[b - j]
    return total


def full_slice_dp(ss, root_id, max_b, target_set, include_dummy=True, keep_all=False):
    """Exact 2D integer slice Bellman DP (announced weight j, dummy probes allowed)."""
    states = ss.reachable(root_id)
    idx_of = {s: i for i, s in enumerate(states)}
    n = len(states)
    trans = []
    for s in states:
        if s in (0, 1):
            trans.append(())
        else:
            tr = [(idx_of[u0], idx_of[u1]) for u0, u1 in ss.moves_of[s]]
            if include_dummy:
                tr.append((idx_of[s], idx_of[s]))
            trans.append(tuple(tr))

    prev = [[0] for _ in range(n)]
    i0 = idx_of.get(0)
    i1 = idx_of.get(1)
    if i0 is not None and 0 in target_set:
        prev[i0] = [1]
    if i1 is not None and 1 in target_set:
        prev[i1] = [1]

    root_idx = idx_of[root_id]
    root_rows = [list(prev[root_idx])]
    all_V = [prev] if keep_all else None

    for b in range(1, max_b + 1):
        cur = [None] * n
        if i0 is not None:
            cur[i0] = [comb(b, j) for j in range(b + 1)] if 0 in target_set else [0] * (b + 1)
        if i1 is not None:
            cur[i1] = [comb(b, j) for j in range(b + 1)] if 1 in target_set else [0] * (b + 1)
        for i in range(n):
            if cur[i] is not None:
                continue
            tr = trans[i]
            u0, u1 = tr[0]
            p0, p1 = prev[u0], prev[u1]
            best = [p0[0]] + [p0[j] + p1[j - 1] for j in range(1, b)] + [p1[b - 1]]
            for u0, u1 in tr[1:]:
                p0, p1 = prev[u0], prev[u1]
                if p0[0] > best[0]:
                    best[0] = p0[0]
                for j in range(1, b):
                    v = p0[j] + p1[j - 1]
                    if v > best[j]:
                        best[j] = v
                if p1[b - 1] > best[b]:
                    best[b] = p1[b - 1]
            cur[i] = best
        prev = cur
        root_rows.append(list(prev[root_idx]))
        if keep_all:
            all_V.append(cur)

    if keep_all:
        return states, idx_of, all_V
    return root_rows, n


def build_dfs_automaton(root_op, arities):
    """Exact local-DFS automaton: 0=const0, 1=const1, s>=2 -> (next_on_0, next_on_1)."""
    id_of = {0: 0, 1: 1}
    node_of = [0, 1]
    trans = [None, None]

    def fresh_node(op, ars):
        if not ars:
            return 'L'
        cop = 'O' if op == 'A' else 'A'
        return (op, fresh_node(cop, ars[1:]), ars[0] - 1, ars[1:])

    def step(node, bit):
        if node == 'L':
            return bit
        op, active, rem, sub_ars = node
        nxt = step(active, bit)
        decisive = 0 if op == 'A' else 1
        neutral = 1 - decisive
        if nxt == decisive:
            return decisive
        if nxt == neutral:
            if rem == 0:
                return neutral
            cop = 'O' if op == 'A' else 'A'
            return (op, fresh_node(cop, sub_ars), rem - 1, sub_ars)
        return (op, nxt, rem, sub_ars)

    def intern(node):
        sid = id_of.get(node)
        if sid is not None:
            return sid
        sid = len(node_of)
        id_of[node] = sid
        node_of.append(node)
        trans.append(None)
        u0 = intern(step(node, 0))
        u1 = intern(step(node, 1))
        trans[sid] = (u0, u1)
        return sid

    root = intern(fresh_node(root_op, arities))
    return len(node_of), root, trans


# ============================================================================
# Suite 1: Exact 2D-Slice OPT_U == DFS Across 44 Level-Balanced Trees
# ============================================================================

def run_suite_1():
    t0 = time.time()
    print("[Suite 1] Exact 2D-slice OPT_U == DFS across 44 level-balanced alternating trees:")
    arities_list = [
        # Depth 2 (all arities)
        (2, 2), (3, 2), (2, 3), (3, 3), (4, 2), (2, 4),
        # Depth 3 (binary, (f1, 2, f3), and f2 >= 3)
        (2, 2, 2), (2, 2, 3), (2, 3, 2), (3, 2, 2),
        (2, 2, 4), (2, 4, 2), (4, 2, 2),
        (2, 3, 3), (3, 2, 3), (3, 3, 2), (3, 3, 3),
        # Depth 4 (binary + mixed 24L)
        (2, 2, 2, 2), (2, 2, 2, 3), (2, 2, 3, 2), (2, 3, 2, 2), (3, 2, 2, 2),
    ]
    total_trees = 0
    total_slices = 0
    for ar in arities_list:
        for root_op in ('O', 'A'):
            ss = StateSpace()
            root = ss.build_balanced(root_op, ar)
            nleaves = ss.leaves_of[root]
            # Include oversized horizon (+2) on trees <= 16L to verify dummy invariance too
            max_b = nleaves + 2 if nleaves <= 16 else nleaves
            d0, d1 = dfs_first_stopping(root_op, ar)
            f0 = dfs_cumulative(d0, max_b)
            f1 = dfs_cumulative(d1, max_b)
            f01 = [[f0[b][j] + f1[b][j] for j in range(b + 1)] for b in range(max_b + 1)]
            for mode, tset, fdfs in (('YES', {1}, f1), ('NO', {0}, f0), ('BOTH', {0, 1}, f01)):
                opt, nst = full_slice_dp(ss, root, max_b, tset, include_dummy=True)
                assert opt == fdfs, f"MISMATCH on {root_op}{ar} [{mode}]"
                total_slices += (max_b + 1) * (max_b + 2) // 2
            total_trees += 1
    print(f"  PASS: {total_trees}/44 trees ({total_slices:,} exact 2D slices checked across YES/NO/BOTH) [{time.time() - t0:.2f}s]")


# ============================================================================
# Suite 2: Full Unrestricted 32L Binary T_5 (20,806 States) Exact Rational Check
# ============================================================================

def run_suite_2():
    t0 = time.time()
    print("[Suite 2] Full unrestricted 32-leaf binary T_5 (20,806 states, exact scaled-integer rational DP):")
    # Test O(2^5) across {1/10, 1/2, 9/10} for YES, NO & BOTH, and A(2^5) at {1/5, 4/5} for NO & BOTH
    # (covering BOTH roots, ALL 3 modes, and 5 distinct exact rational priors {1/10, 1/5, 1/2, 4/5, 9/10}).
    specs = [
        ('O', [(1, 10), (1, 2), (9, 10)], ('YES', 'NO', 'BOTH')),
        ('A', [(1, 5), (4, 5)], ('NO', 'BOTH')),
    ]
    cache = {}
    for root_op, priors, mode_names in specs:
        if root_op not in cache:
            ss = StateSpace()
            root = ss.build_balanced(root_op, (2, 2, 2, 2, 2))
            states = ss.reachable(root)
            n = len(states)
            assert n == 20806, f"Expected 20806 states for 32L, got {n}"
            idx_of = {s: i for i, s in enumerate(states)}
            i0, i1, ir = idx_of[0], idx_of[1], idx_of[root]
            moves = [tuple((idx_of[u0], idx_of[u1]) for u0, u1 in ss.moves_of[s]) if s not in (0, 1) else () for s in states]
            d0, d1 = dfs_first_stopping(root_op, (2, 2, 2, 2, 2))
            f0 = dfs_cumulative(d0, 32)
            f1 = dfs_cumulative(d1, 32)
            f01 = [[f0[b][j] + f1[b][j] for j in range(b + 1)] for b in range(33)]
            cache[root_op] = (n, i0, i1, ir, moves, {'YES': ({1}, f1), 'NO': ({0}, f0), 'BOTH': ({0, 1}, f01)})
        n, i0, i1, ir, moves, mode_map = cache[root_op]

        for mode in mode_names:
            tset, fdfs = mode_map[mode]
            has0 = 0 in tset
            has1 = 1 in tset
            for num, den in priors:
                q = den - num
                V = [0] * n
                if has0:
                    V[i0] = 1
                if has1:
                    V[i1] = 1
                den_pow = 1
                is_half = (num == 1 and den == 2)
                for b in range(1, 33):
                    den_pow *= den
                    nxt = [0] * n
                    if has0:
                        nxt[i0] = den_pow
                    if has1:
                        nxt[i1] = den_pow
                    if is_half:
                        for i in range(n):
                            mvs = moves[i]
                            if not mvs:
                                continue
                            best = V[i] << 1
                            for u0, u1 in mvs:
                                val = V[u0] + V[u1]
                                if val > best:
                                    best = val
                            nxt[i] = best
                    else:
                        for i in range(n):
                            mvs = moves[i]
                            if not mvs:
                                continue
                            best = den * V[i]
                            for u0, u1 in mvs:
                                val = q * V[u0] + num * V[u1]
                                if val > best:
                                    best = val
                            nxt[i] = best
                    V = nxt
                    ref = eval_scaled_dfs(fdfs, b, num, den)
                    assert V[ir] == ref, f"32L {root_op} [{mode}] p={num}/{den} b={b}: {V[ir]} != {ref}"
    print(f"  PASS: 32L O(2^5) & A(2^5) (20,806 states each), YES/NO/BOTH, 5 exact rational priors, b<=32 [{time.time() - t0:.2f}s]")


# ============================================================================
# Suite 3: Theorem U2 Verification (Identities + 100 Unbalanced 2-CNF-of-ORs)
# ============================================================================

def run_suite_3():
    t0 = time.time()
    print("[Suite 3] Theorem U2 (Max-Partner Priority) algebraic identities & 100 unbalanced 2-CNF-of-ORs:")

    # 3a. Exact polynomial identities for all 1 <= y < c <= 10 and 1 <= a < c <= 10
    def W_poly(k):
        return {(r + 2, 2): 1 for r in range(k)}

    def U_poly(k):
        p = {(0, 0): 1}
        for s in range(k):
            p[(s + 1, 1)] = 1
        return p

    def E_poly(k):
        return {(1, 0): 1, (k + 1, 1): 1}

    def shift_t(p):
        return {(t + 1, j): c for (t, j), c in p.items()}

    def poly_sub(p, q):
        res = dict(p)
        for k, v in q.items():
            nv = res.get(k, 0) - v
            if nv == 0:
                res.pop(k, None)
            else:
                res[k] = nv
        return res

    one_minus_t1z = {(0, 0): 1, (1, 0): -1, (1, 1): -1}
    for c in range(2, 11):
        Wc, Uc, Ec = W_poly(c), U_poly(c), E_poly(c)
        # Verify 1 - Ec - Wc == (1 - t(1+z)) * Uc
        lhs = poly_sub(poly_sub({(0, 0): 1}, Ec), Wc)
        rhs = poly_mul(one_minus_t1z, Uc)
        assert lhs == rhs, f"Undecided factorization failed at c={c}"
        for y in range(1, c):
            Wy, Uy, Ey = W_poly(y), U_poly(y), E_poly(y)
            # Subcase 2a identity: Wc*Uy - Wy*Uc == Wc - Wy == sum_{r=y}^{c-1} t^{r+2} z^2
            diff = poly_sub(poly_mul(Wc, Uy), poly_mul(Wy, Uc))
            expected = {(r + 2, 2): 1 for r in range(y, c)}
            assert diff == expected, f"Subcase 2a identity failed for y={y}, c={c}"
            # Also verify (Wc + Ec*Wy) - (Wy + Ey*Wc) == (1 - t(1+z)) * expected
            pq_minus_pp = poly_sub(poly_add(Wc, poly_mul(Ec, Wy)), poly_add(Wy, poly_mul(Ey, Wc)))
            assert pq_minus_pp == poly_mul(one_minus_t1z, expected)
            # Subcase 2b identity: Wc + t*W_{y-1} == Wy + t*W_{c-1} (with W_0 = 0)
            lhs_2b = poly_add(Wc, shift_t(W_poly(y - 1)))
            rhs_2b = poly_add(Wy, shift_t(W_poly(c - 1)))
            assert lhs_2b == rhs_2b, f"Subcase 2b identity failed for a={y}, c={c}"

    # 3b. 100 random unbalanced 2-CNF-of-ORs formulas (including oversized horizons b = |S| + 2)
    rng = random.Random(20261224)
    tested = 0
    while tested < 100:
        ss = StateSpace()
        s_lone = rng.randint(0, 2)
        q = rng.randint(1, 4)
        boxes = []
        tot = s_lone
        for _ in range(q):
            a = rng.randint(1, 3)
            c = rng.randint(a, 4)
            if tot + a + c > 13:
                break
            boxes.append((a, c))
            tot += a + c
        if not boxes and s_lone == 0:
            continue
        children = [2] * s_lone
        for a, c in boxes:
            oa = 2 if a == 1 else ss.intern_gate('O', [2] * a)
            oc = 2 if c == 1 else ss.intern_gate('O', [2] * c)
            children.append(ss.intern_gate('A', [oa, oc]))
        root = ss.intern_gate('O', children)
        max_b = ss.leaves_of[root] + 2
        _, idx_of, V = full_slice_dp(ss, root, max_b, {1}, include_dummy=True, keep_all=True)

        if s_lone >= 1:
            rest = [2] * (s_lone - 1) + children[s_lone:]
            pred = [(ss.intern_gate('O', rest), 1)]
        else:
            c_max = max(c for _, c in boxes)
            pred = []
            for idx, (a, c) in enumerate(boxes):
                if c == c_max:
                    rest = children[:idx] + children[idx + 1:]
                    oc = 2 if c == 1 else ss.intern_gate('O', [2] * c)
                    if a == 1:
                        u0 = ss.intern_gate('O', rest)
                    else:
                        oa1 = 2 if a - 1 == 1 else ss.intern_gate('O', [2] * (a - 1))
                        u0 = ss.intern_gate('O', rest + [ss.intern_gate('A', [oa1, oc])])
                    u1 = ss.intern_gate('O', rest + [oc])
                    pred.append((u0, u1))

        ir = idx_of[root]
        # Verify YES, NO, and TWO-SIDED optimality of every U2 move (Round-3 Astra strengthening!)
        _, idx_no, V_no = full_slice_dp(ss, root, max_b, {0}, include_dummy=True, keep_all=True)
        _, idx_both, V_both = full_slice_dp(ss, root, max_b, {0, 1}, include_dummy=True, keep_all=True)
        ir_no = idx_no[root]
        ir_both = idx_both[root]
        for u0, u1 in pred:
            iu0, iu1 = idx_of[u0], idx_of[u1]
            iu0_no, iu1_no = idx_no[u0], idx_no[u1]
            iu0_b, iu1_b = idx_both[u0], idx_both[u1]
            for b in range(1, max_b + 1):
                for j in range(b + 1):
                    v = (V[b - 1][iu0][j] if j < b else 0) + (V[b - 1][iu1][j - 1] if j > 0 else 0)
                    assert v == V[b][ir][j], f"Max-Partner YES failed on boxes={boxes}, s={s_lone}"
                    v_no = (V_no[b - 1][iu0_no][j] if j < b else 0) + (V_no[b - 1][iu1_no][j - 1] if j > 0 else 0)
                    assert v_no == V_no[b][ir_no][j], f"Max-Partner NO failed on boxes={boxes}, s={s_lone}"
                    v_b = (V_both[b - 1][iu0_b][j] if j < b else 0) + (V_both[b - 1][iu1_b][j - 1] if j > 0 else 0)
                    assert v_b == V_both[b][ir_both][j], f"Max-Partner BOTH failed on boxes={boxes}, s={s_lone}"
        tested += 1
    print(f"  PASS: All algebraic identities (c<=10) & {tested}/100 random unbalanced U2 formulas (YES/NO/BOTH) [{time.time() - t0:.2f}s]")


# ============================================================================
# Suite 4: Theorem U3 (Minimum-Rank Shattering & OR(L,L) Split-Setup Penalty)
# ============================================================================

def run_suite_4():
    t0 = time.time()
    print("[Suite 4] Theorem U3 (Min-rank shattering threshold & exact OR(L,L) split-setup penalties):")

    # 4a. Verify exact 6-leaf witness O(A2, A(L, L, O2)) in both 12L O(2,3,2) and 16L O(2,2,2,2)
    def count_min_rank_failures(root_op, arities):
        ss = StateSpace()
        root = ss.build_balanced(root_op, arities)
        nleaves = ss.leaves_of[root]
        states, idx_of, V = full_slice_dp(ss, root, nleaves, {1}, True, keep_all=True)
        fails = []
        for s in states:
            node = ss.node_of[s]
            if not isinstance(node, tuple) or node[0] != 'O':
                continue
            ch = node[1]
            rmin = min(ss.rank1(c) for c in ch)
            min_moves = set()
            for idx, cid in enumerate(ch):
                if ss.rank1(cid) == rmin:
                    rest = list(ch[:idx] + ch[idx + 1:])
                    for m0, m1 in ss.moves_of[cid]:
                        min_moves.add((ss.intern_gate('O', rest + [m0]), ss.intern_gate('O', rest + [m1])))
            i = idx_of[s]
            for b in range(1, nleaves + 1):
                for j in range(b + 1):
                    best_mr = max(
                        (V[b - 1][idx_of[u0]][j] if j < b else 0) + (V[b - 1][idx_of[u1]][j - 1] if j > 0 else 0)
                        for u0, u1 in min_moves
                    )
                    if best_mr < V[b][i][j]:
                        fails.append((ss.fmt(s), b, j, best_mr, V[b][i][j]))
                        break
                else:
                    continue
                break
        return ss, root, states, idx_of, V, fails

    for ar in ((2, 2), (3, 2), (2, 3), (3, 3), (2, 2, 2), (2, 2, 3), (3, 2, 2), (2, 2, 4)):
        _, _, _, _, _, fails = count_min_rank_failures('O', ar)
        assert len(fails) == 0, f"Unexpected min-rank failure on O{ar}: {fails}"

    # 4a-0. Verify 8-leaf O(2,2,2) bad min-rank tie-break witness O(A2, A(L, O2)) at b=3 (gap p^2(1-p))
    ss8, _, _, id8, V8, fails8 = count_min_rank_failures('O', (2, 2, 2))
    assert len(fails8) == 0
    A2_8 = ss8.intern_gate('A', [2, 2])
    O2_8 = ss8.intern_gate('O', [2, 2])
    ALO2_8 = ss8.intern_gate('A', [2, O2_8])
    S_tie8 = ss8.intern_gate('O', [A2_8, ALO2_8])
    assert S_tie8 in id8 and ss8.rank1(A2_8) == 2 and ss8.rank1(ALO2_8) == 2
    m8_bad = (ALO2_8, ss8.intern_gate('O', [2, ALO2_8]))
    m8_good = (A2_8, ss8.intern_gate('O', [A2_8, O2_8]))
    row8_bad = [(V8[2][id8[m8_bad[0]]][j] if j < 3 else 0) + (V8[2][id8[m8_bad[1]]][j - 1] if j > 0 else 0) for j in range(4)]
    row8_good = [(V8[2][id8[m8_good[0]]][j] if j < 3 else 0) + (V8[2][id8[m8_good[1]]][j - 1] if j > 0 else 0) for j in range(4)]
    assert row8_bad == [0, 0, 2, 1] and row8_good == [0, 0, 3, 1]

    ss12, _, st12, id12, V12, fails12 = count_min_rank_failures('O', (2, 3, 2))
    assert len(fails12) == 3
    ss16, r16, st16, id16, V16, fails16 = count_min_rank_failures('O', (2, 2, 2, 2))
    assert len(fails16) == 4

    # Construct the exact 6-leaf witness S_split = O(A2, A(L, L, O2)) inside BOTH ss12 and ss16
    for label, ss, st, id_, V in (("12L O(2,3,2)", ss12, st12, id12, V12),
                                   ("16L O(2,2,2,2)", ss16, st16, id16, V16)):
        A2 = ss.intern_gate('A', [2, 2])
        O2 = ss.intern_gate('O', [2, 2])
        ALLLO2 = ss.intern_gate('A', [2, 2, O2])
        S_split = ss.intern_gate('O', [A2, ALLLO2])
        assert S_split in id_, f"S_split not reachable in {label}"
        assert ss.rank1(A2) == 2 and ss.rank1(ALLLO2) == 3

        # Action 1: probe rank-2 A2 -> 0: ALLLO2, 1: O(L, ALLLO2)
        m_r2 = (ALLLO2, ss.intern_gate('O', [2, ALLLO2]))
        # Action 2: probe L in rank-3 ALLLO2 -> 0: A2, 1: O(A2, A(L, O2))
        m_r3 = (A2, ss.intern_gate('O', [A2, ss.intern_gate('A', [2, O2])]))

        def action_row(move, b):
            u0, u1 = id_[move[0]], id_[move[1]]
            return [(V[b - 1][u0][j] if j < b else 0) + (V[b - 1][u1][j - 1] if j > 0 else 0)
                    for j in range(b + 1)]

        # At b=2: rank-2 gives [0,0,1], rank-3 gives [0,0,0]
        assert action_row(m_r2, 2) == [0, 0, 1]
        assert action_row(m_r3, 2) == [0, 0, 0]
        # At b=4: rank-2 gives [0,0,1,3,1], rank-3 gives [0,0,1,4,1] -> exact gap p^3(1-p) for ALL p in (0,1)!
        row_r2 = action_row(m_r2, 4)
        row_r3 = action_row(m_r3, 4)
        assert row_r2 == [0, 0, 1, 3, 1], row_r2
        assert row_r3 == [0, 0, 1, 4, 1], row_r3
        for p in (Fraction(1, 10), Fraction(3, 10), Fraction(1, 2), Fraction(7, 10), Fraction(9, 10)):
            q = 1 - p
            val_r2 = sum(row_r2[j] * (p ** j) * (q ** (4 - j)) for j in range(5))
            val_r3 = sum(row_r3[j] * (p ** j) * (q ** (4 - j)) for j in range(5))
            assert val_r3 - val_r2 == (p ** 3) * q

    # 4b. Verify exact OR(L, L) split-setup penalties in 4L O(2,2), 8L A(2,2,2), 16L O(2,2,2,2)
    # 4L O(2,2): mid-tree bonus of O(L, L) at b=2 vs L is 2-1=1 in slice (2,1) (p(1-p));
    # creating O(L, L) from O(L, A2) loses 1 in slice (1,1) (p at b=1) and 0 for all b>=2.
    ss4 = StateSpace()
    r4 = ss4.build_balanced('O', (2, 2))
    _, id4, V4 = full_slice_dp(ss4, r4, 4, {1}, True, keep_all=True)
    O2_4 = ss4.intern_gate('O', [2, 2])
    assert V4[2][id4[O2_4]] == [0, 2, 1] and V4[2][id4[2]] == [0, 1, 1]  # 3/4 vs 1/2 at p=1/2
    st_after_1 = ss4.moves_of[r4][0][1]  # O(L, A2)
    # Move probing A2 inside O(L, A2) -> (L, O2)
    split_m4 = (2, O2_4)
    losses_4 = []
    for b in range(1, 5):
        for j in range(b + 1):
            vm = (V4[b - 1][id4[split_m4[0]]][j] if j < b else 0) + (V4[b - 1][id4[split_m4[1]]][j - 1] if j > 0 else 0)
            if vm < V4[b][id4[st_after_1]][j]:
                losses_4.append((b, j, V4[b][id4[st_after_1]][j] - vm))
    assert losses_4 == [(1, 1, 1)], losses_4

    # 16L O(2,2,2,2): after 1st bit = 1, state is O(A_8, A(O(A2,A2), O(L,A2)))
    st16_after_1 = ss16.moves_of[r16][0][1]
    A2_16 = ss16.intern_gate('A', [2, 2])
    O2_16 = ss16.intern_gate('O', [2, 2])
    OA22 = ss16.intern_gate('O', [A2_16, A2_16])
    OLA2 = ss16.intern_gate('O', [2, A2_16])
    A8 = ss16.intern_gate('A', [OA22, OA22])
    # Forced bottom OR(L, L) split: -> 0: O(A8, A(L, OA22)), 1: O(A8, A(OA22, O2))
    m_or_split = (ss16.intern_gate('O', [A8, ss16.intern_gate('A', [2, OA22])]),
                  ss16.intern_gate('O', [A8, ss16.intern_gate('A', [OA22, O2_16])]))
    # Outer AND split: -> 0: O(A8, A(L, L, OLA2)), 1: O(A8, A(OLA2, OLA2))
    m_and_split = (ss16.intern_gate('O', [A8, ss16.intern_gate('A', [2, 2, OLA2])]),
                   ss16.intern_gate('O', [A8, ss16.intern_gate('A', [OLA2, OLA2])]))
    or_losses, and_losses = 0, 0
    max_or_loss_half = Fraction(0)
    for b in range(1, 16):
        row_loss = 0
        for j in range(b + 1):
            opt_v = V16[b][id16[st16_after_1]][j]
            v_or = (V16[b - 1][id16[m_or_split[0]]][j] if j < b else 0) + (V16[b - 1][id16[m_or_split[1]]][j - 1] if j > 0 else 0)
            v_and = (V16[b - 1][id16[m_and_split[0]]][j] if j < b else 0) + (V16[b - 1][id16[m_and_split[1]]][j - 1] if j > 0 else 0)
            if v_or < opt_v:
                or_losses += 1
                row_loss += (opt_v - v_or)
            if v_and < opt_v:
                and_losses += 1
        max_or_loss_half = max(max_or_loss_half, Fraction(row_loss, 1 << b))
    assert or_losses == 12 and max_or_loss_half == Fraction(1, 8), (or_losses, max_or_loss_half)
    assert and_losses == 0, and_losses
    print(f"  PASS: Min-rank threshold 12L/16L (gap p^3(1-p)), 16L OR-split loss={or_losses} slices (1/8 at b=3), AND-split loss=0 [{time.time() - t0:.2f}s]")


# ============================================================================
# Suite 5: Depth-6 64-Leaf T_6 = OR(AND_32, AND_32) Exact Probes
# ============================================================================

def run_suite_5():
    t0 = time.time()
    print("[Suite 5] Depth-6 64-leaf T_6 = OR(AND_32, AND_32) exact integer probes:")
    d0, d1 = dfs_first_stopping('O', (2, 2, 2, 2, 2, 2))
    f0 = dfs_cumulative(d0, 64)
    f1 = dfs_cumulative(d1, 64)
    f01 = [[f0[b][j] + f1[b][j] for j in range(b + 1)] for b in range(65)]

    # --- 5a. 4-grandchild splitting (each of four OR_16 grandchildren in local DFS -> 11,782 states) ---
    nG, freshG, transG = build_dfs_automaton('O', (2, 2, 2, 2))
    and_id = {0: 0, 1: 1}
    and_moves = [(), ()]

    def intern_and(gs):
        live = []
        for g in gs:
            if g == 0:
                return 0
            if g == 1:
                continue
            live.append(g)
        if not live:
            return 1
        live.sort()
        key = tuple(live)
        sid = and_id.get(key)
        if sid is not None:
            return sid
        sid = len(and_moves)
        and_id[key] = sid
        and_moves.append(())
        moves = set()
        seen = set()
        for i, g in enumerate(live):
            if g in seen:
                continue
            seen.add(g)
            rest = live[:i] + live[i + 1:]
            g0, g1 = transG[g]
            moves.add((intern_and(rest + [g0]), intern_and(rest + [g1])))
        and_moves[sid] = tuple(sorted(moves))
        return sid

    freshA = intern_and([freshG, freshG])

    or_id = {0: 0, 1: 1}
    or_moves = [(), ()]

    def intern_or(as_):
        live = []
        for a in as_:
            if a == 1:
                return 1
            if a == 0:
                continue
            live.append(a)
        if not live:
            return 0
        live.sort()
        key = tuple(live)
        sid = or_id.get(key)
        if sid is not None:
            return sid
        sid = len(or_moves)
        or_id[key] = sid
        or_moves.append(())
        moves = set()
        seen = set()
        for i, a in enumerate(live):
            if a in seen:
                continue
            seen.add(a)
            rest = live[:i] + live[i + 1:]
            for u0, u1 in and_moves[a]:
                moves.add((intern_or(rest + [u0]), intern_or(rest + [u1])))
        or_moves[sid] = tuple(sorted(moves))
        return sid

    freshO = intern_or([freshA, freshA])
    nO = len(or_moves)
    assert nO == 11782, nO

    # FULL b <= 64 EXACT 2D INTEGER SLICES for YES (all 2,145 slices!), plus track exact 64L 2nd-move
    # split-setup penalties (DFS vs. sibling-OR_16 split vs. abandoning to 2nd AND_32) after 1st bit = 1!
    t5a = time.time()
    # Identify the 3 distinct moves from the state reached after 1st probe = 1 on fresh 64L OR(AND_32, AND_32)
    g0, g1 = transG[freshG]  # fresh OR_16 after 0 or 1
    a_after_1 = intern_and([g1, freshG])
    st64_after_1 = intern_or([a_after_1, freshA])
    # Move 1 (DFS): continue active OR_16 (g1) inside a_after_1
    g10, g11 = transG[g1]
    m64_dfs = (intern_or([intern_and([g10, freshG]), freshA]), intern_or([intern_and([g11, freshG]), freshA]))
    # Move 2 (AND-sibling split): probe fresh OR_16 sibling inside the SAME AND_32!
    m64_sib = (intern_or([intern_and([g1, g0]), freshA]), intern_or([intern_and([g1, g1]), freshA]))
    # Move 3 (Abandon): probe fresh second AND_32!
    m64_abn = (intern_or([a_after_1, intern_and([g0, freshG])]), intern_or([a_after_1, intern_and([g1, freshG])]))
    assert set((m64_dfs, m64_sib, m64_abn)) == set(or_moves[st64_after_1])

    dfs_losses = sib_losses = abn_losses = 0
    first_abn_loss = None
    prev = [[0] for _ in range(nO)]
    prev[1] = [1]
    for b in range(1, 65):
        # Check the 3 moves at st64_after_1 using prev (budget b-1) vs cur[st64_after_1] (budget b)
        cur = [None] * nO
        cur[0] = [0] * (b + 1)
        cur[1] = [comb(b, j) for j in range(b + 1)]
        for s in range(2, nO):
            ps = prev[s]
            best = [ps[0]] + [ps[j] + ps[j - 1] for j in range(1, b)] + [ps[b - 1]]
            for u0, u1 in or_moves[s]:
                p0, p1 = prev[u0], prev[u1]
                if p0[0] > best[0]:
                    best[0] = p0[0]
                for j in range(1, b):
                    v = p0[j] + p1[j - 1]
                    if v > best[j]:
                        best[j] = v
                if p1[b - 1] > best[b]:
                    best[b] = p1[b - 1]
            cur[s] = best
        opt_row = cur[st64_after_1]
        for tag, mv in (('dfs', m64_dfs), ('sib', m64_sib), ('abn', m64_abn)):
            p0, p1 = prev[mv[0]], prev[mv[1]]
            for j in range(b + 1):
                v = (p0[j] if j < b else 0) + (p1[j - 1] if j > 0 else 0)
                if v < opt_row[j]:
                    if tag == 'dfs':
                        dfs_losses += 1
                    elif tag == 'sib':
                        sib_losses += 1
                    else:
                        abn_losses += 1
                        if first_abn_loss is None:
                            first_abn_loss = (b, j, opt_row[j] - v)
        prev = cur
        assert prev[freshO] == f1[b], f"64L 4-grandchild YES mismatch at b={b}"
    assert dfs_losses == 0 and sib_losses == 0 and abn_losses == 36 and first_abn_loss == (7, 7, 1)
    print(f"  (5a-i)  64L 4-grandchild ({nO} states) YES FULL b<=64 EXACT 2D SLICES (2,145 slices): 0 mismatches [{time.time() - t5a:.2f}s]")
    print(f"          64L 2nd-step after '1': DFS losses={dfs_losses}, sibling-OR16 AND-split losses={sib_losses}, abandon losses={abn_losses} slices (first={first_abn_loss})")

    # Exact scaled-integer rational check for BOTH (YES+NO) on 4-grandchild across 3 extreme+fair priors, b <= 64
    t5b = time.time()
    for num, den in ((1, 10), (1, 2), (9, 10)):
        q = den - num
        is_half = (num == 1 and den == 2)
        V = [0] * nO
        V[0] = 1
        V[1] = 1
        den_pow = 1
        for b in range(1, 65):
            den_pow *= den
            nxt = [0] * nO
            nxt[0] = den_pow
            nxt[1] = den_pow
            if is_half:
                for s in range(2, nO):
                    best = V[s] << 1
                    for u0, u1 in or_moves[s]:
                        val = V[u0] + V[u1]
                        if val > best:
                            best = val
                    nxt[s] = best
            else:
                for s in range(2, nO):
                    best = den * V[s]
                    for u0, u1 in or_moves[s]:
                        val = q * V[u0] + num * V[u1]
                        if val > best:
                            best = val
                    nxt[s] = best
            V = nxt
            assert V[freshO] == eval_scaled_dfs(f01, b, num, den), f"64L 4-grandchild BOTH mismatch p={num}/{den} b={b}"
    print(f"  (5a-ii) 64L 4-grandchild ({nO} states) BOTH exact rational (3 priors, b<=64): 0 mismatches [{time.time() - t5b:.2f}s]")

    # --- 5b. 8-great-grandchild one-sided splitting (1,036 split AND_32 x 34 DFS AND_32 = 35,224 pairs) ---
    t5c = time.time()
    nH, freshH, transH = build_dfs_automaton('A', (2, 2, 2))
    o16_id = {0: 0, 1: 1}
    o16_moves = [(), ()]

    def intern_o16(hs):
        live = []
        for h in hs:
            if h == 1:
                return 1
            if h == 0:
                continue
            live.append(h)
        if not live:
            return 0
        live.sort()
        key = tuple(live)
        sid = o16_id.get(key)
        if sid is not None:
            return sid
        sid = len(o16_moves)
        o16_id[key] = sid
        o16_moves.append(())
        moves = set()
        seen = set()
        for i, h in enumerate(live):
            if h in seen:
                continue
            seen.add(h)
            rest = live[:i] + live[i + 1:]
            h0, h1 = transH[h]
            moves.add((intern_o16(rest + [h0]), intern_o16(rest + [h1])))
        o16_moves[sid] = tuple(sorted(moves))
        return sid

    freshO16 = intern_o16([freshH, freshH])
    a32_id = {0: 0, 1: 1}
    a32_moves = [(), ()]

    def intern_a32(os_):
        live = []
        for o in os_:
            if o == 0:
                return 0
            if o == 1:
                continue
            live.append(o)
        if not live:
            return 1
        live.sort()
        key = tuple(live)
        sid = a32_id.get(key)
        if sid is not None:
            return sid
        sid = len(a32_moves)
        a32_id[key] = sid
        a32_moves.append(())
        moves = set()
        seen = set()
        for i, o in enumerate(live):
            if o in seen:
                continue
            seen.add(o)
            rest = live[:i] + live[i + 1:]
            for u0, u1 in o16_moves[o]:
                moves.add((intern_a32(rest + [u0]), intern_a32(rest + [u1])))
        a32_moves[sid] = tuple(sorted(moves))
        return sid

    freshA32 = intern_a32([freshO16, freshO16])
    nA32 = len(a32_moves)
    assert nA32 == 1036, nA32
    nD32, freshD32, transD32 = build_dfs_automaton('A', (2, 2, 2, 2, 2))
    assert nD32 == 34, nD32

    N = nA32 * nD32
    a32_shifted = [tuple((u0 * nD32, u1 * nD32) for u0, u1 in m) for m in a32_moves]
    d_list = list(range(2, nD32))
    for num, den in ((1, 10), (1, 2), (9, 10)):
        q = den - num
        is_half = (num == 1 and den == 2)
        V = [0] * N
        for a in range(nA32):
            V[a * nD32 + 1] = 1
        for d in range(nD32):
            V[nD32 + d] = 1
        den_pow = 1
        root_pair = freshA32 * nD32 + freshD32
        for b in range(1, 65):
            den_pow *= den
            nxt = [0] * N
            for a in range(nA32):
                nxt[a * nD32 + 1] = den_pow
            for d in range(nD32):
                nxt[nD32 + d] = den_pow
            # a == 0, d >= 2
            for d in d_list:
                d0n, d1n = transD32[d]
                best = (V[d] << 1) if is_half else (den * V[d])
                val = (V[d0n] + V[d1n]) if is_half else (q * V[d0n] + num * V[d1n])
                nxt[d] = val if val > best else best
            for a in range(2, nA32):
                base = a * nD32
                mA = a32_shifted[a]
                # d == 0
                best = (V[base] << 1) if is_half else (den * V[base])
                if is_half:
                    for s0, s1 in mA:
                        val = V[s0] + V[s1]
                        if val > best:
                            best = val
                else:
                    for s0, s1 in mA:
                        val = q * V[s0] + num * V[s1]
                        if val > best:
                            best = val
                nxt[base] = best
                # d >= 2
                if is_half:
                    for d in d_list:
                        idx = base + d
                        best = V[idx] << 1
                        for s0, s1 in mA:
                            val = V[s0 + d] + V[s1 + d]
                            if val > best:
                                best = val
                        d0n, d1n = transD32[d]
                        val = V[base + d0n] + V[base + d1n]
                        if val > best:
                            best = val
                        nxt[idx] = best
                else:
                    for d in d_list:
                        idx = base + d
                        best = den * V[idx]
                        for s0, s1 in mA:
                            val = q * V[s0 + d] + num * V[s1 + d]
                            if val > best:
                                best = val
                        d0n, d1n = transD32[d]
                        val = q * V[base + d0n] + num * V[base + d1n]
                        if val > best:
                            best = val
                        nxt[idx] = best
            V = nxt
            assert V[root_pair] == eval_scaled_dfs(f1, b, num, den), (
                f"64L 8gg mismatch p={num}/{den} b={b}"
            )
    print(f"  (5b)    64L 8-great-grandchild ({nA32}x{nD32}={N:,} pairs) YES exact rational (3 priors, b<=64): 0 mismatches [{time.time() - t5c:.2f}s]")
    print(f"  PASS: Suite 5 complete [{time.time() - t0:.2f}s]")


def main():
    t_start = time.time()
    print("=" * 78)
    print("Phase 2C Verification Suite · Unrestricted Internal Splitting (Open Problem #1)")
    print("=" * 78)
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_suite_5()
    print("=" * 78)
    print(f"ALL 5 SUITES PASSED (EXACT INTEGER/RATIONAL ARITHMETIC, EXIT 0) [{time.time() - t_start:.2f}s]")
    print("=" * 78)


if __name__ == '__main__':
    main()
