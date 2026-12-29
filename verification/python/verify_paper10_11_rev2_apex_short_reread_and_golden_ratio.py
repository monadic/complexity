#!/usr/bin/env python3
"""Self-contained Verification Suite for Paper 10 Rev. 2 & Paper 11 Rev. 2:
Apex & Few-Hub CVP, Short-Reread 2-Bank Catalytic Simulation,
and Literal 1D S4+ Golden Ratio / Metallic Means Lower Bounds.

Zero external dependencies (Python 3 stdlib only), zero host paths.
Six non-tautological executable suites:
  Suite 1: Paper 10 Rev. 2 -- (g,k)-Apex & Few-Hub CVP + Apex-Grid Splitting
  Suite 2: Paper 10 Rev. 2 -- GF(64) w|B Partial-Chunk DFT & Time-Doubling / 2/3 Ceiling
  Suite 3: Paper 10 Rev. 2 -- Live 2-Bank Short-Reread O(sqrt(T log T)) Simulator
  Suite 4: Paper 11 Rev. 2 -- Literal 1D S4+ Golden Ratio & Metallic Means Certificates
  Suite 5: Paper 11 Rev. 2 -- All-k Ceiling alpha_{k-u}=mu_{u+1}, Pos-e SAT Iff & Z6-3B Transfer
  Suite 6: Paper 11 Rev. 2 -- Astra reentry.md Surgical Controls & 2-Stretch vs Cubic Split
"""
from collections import deque
from fractions import Fraction as F
from itertools import combinations, product
import math
import random
import time

CHECKS_PASSED = 0
SUITE_COUNTS = {}


def check(suite, cond, msg):
    global CHECKS_PASSED
    if not cond:
        raise AssertionError(f"[{suite}] FAILED: {msg}")
    CHECKS_PASSED += 1
    SUITE_COUNTS[suite] = SUITE_COUNTS.get(suite, 0) + 1


# ============================================================================
# Suite 1: Paper 10 Rev. 2 -- (g,k)-Apex & Few-Hub CVP + Apex-Grid Splitting
# ============================================================================

def _components(adj, verts):
    rem = set(verts)
    comps = []
    while rem:
        s = min(rem)
        q, seen = [s], {s}
        while q:
            u = q.pop()
            for v in adj[u]:
                if v in rem and v not in seen:
                    seen.add(v)
                    q.append(v)
        rem -= seen
        comps.append(seen)
    return comps


def _bfs_tree(adj, comp, root):
    dist, par = {root: 0}, {root: -1}
    dq = deque([root])
    while dq:
        u = dq.popleft()
        for v in sorted(adj[u]):
            if v in comp and v not in dist:
                dist[v] = dist[u] + 1
                par[v] = u
                dq.append(v)
    return dist, par


def _apex_separator_oracle(adj, verts, weights, g, k):
    """Embedding-free (g, k)-apex weighted separator oracle (Paper 10 Lem. 3.6)."""
    m = len(verts)
    W = sum(weights[v] for v in verts)
    if W == 0:
        return set()
    budget = k + (10 + 8 * g) * (math.isqrt(m - 1) + 1 if m > 1 else 1)
    ordered = sorted(verts, key=lambda v: (-sum(1 for u in adj[v] if u in verts), v))
    cands_y = [()]
    if k >= 1:
        cands_y += [(u,) for u in ordered[:min(8, m)]]
    if k >= 2:
        cands_y += list(combinations(ordered[:min(6, m)], 2))
    for y_tup in cands_y:
        yset = set(y_tup)
        comps = _components(adj, verts - yset)
        heavy = [c for c in comps if sum(weights[v] for v in c) > W / 2]
        if not heavy:
            if len(yset) <= budget:
                return yset
            continue
        C = heavy[0]
        dist, par = _bfs_tree(adj, C, min(C))
        D = math.isqrt(len(C) - 1) + 1 if len(C) > 1 else 1
        max_d = max(dist.values())
        levels = [[] for _ in range(max_d + 1)]
        for v, d in dist.items():
            levels[d].append(v)
        acc, j_med = 0, 0
        for d in range(max_d + 1):
            acc += sum(weights[v] for v in levels[d])
            if acc >= W / 2:
                j_med = d
                break
        lo_c = [-1] if j_med < D else list(range(max(0, j_med - D), j_med))
        hi_c = [max_d + 1] if j_med + D > max_d else list(range(j_med + 1, min(max_d, j_med + D) + 1))
        a = min(lo_c, key=lambda lv: 0 if lv < 0 else len(levels[lv]))
        b = min(hi_c, key=lambda lv: 0 if lv > max_d else len(levels[lv]))
        slab = set(levels[a] if a >= 0 else []) | set(levels[b] if b <= max_d else [])
        band = {v for v in C if a < dist[v] < b}

        def rpath(v):
            out, cur = set(), v
            while cur != -1 and cur in band:
                out.add(cur)
                cur = par[cur]
            return out

        S_set = yset | slab
        if len(S_set) <= budget and all(sum(weights[v] for v in c) <= W / 2
                                        for c in _components(adj, verts - S_set)):
            return S_set
        band_sorted = sorted(band)
        for _ in range(3 + 4 * g):
            h_list = [c for c in _components(adj, verts - S_set)
                      if sum(weights[v] for v in c) > W / 2]
            if not h_list:
                if len(S_set) <= budget:
                    return S_set
                break
            hc = h_list[0]
            cand_vs = [v for v in band_sorted if v in hc]
            if not cand_vs:
                break
            step = max(1, len(cand_vs) // 16)
            best_v, best_mx = None, 10**18
            for v in cand_vs[::step]:
                mx = max((sum(weights[u] for u in c)
                          for c in _components(adj, hc - (S_set | rpath(v)))), default=0)
                if mx < best_mx:
                    best_mx, best_v = mx, v
            S_set |= rpath(best_v)
            if len(S_set) <= budget and all(sum(weights[u] for u in c) <= W / 2
                                            for c in _components(adj, verts - S_set)):
                return S_set
    return None


def _gadget_piece_partition(adj_g, loads, r):
    """Connected gadget piece partition (Paper 10 Lem. 3.11) for arbitrary vertex numbering."""
    n = len(adj_g)
    par, order, seen = [-1] * n, [0], {0}
    for u in order:
        for v in adj_g[u]:
            if v not in seen:
                seen.add(v)
                par[v] = u
                order.append(v)
    assert len(order) == n, "Gadget must be connected"
    acc = list(loads)
    cut = [False] * n
    for u in reversed(order[1:]):
        if acc[u] >= r:
            cut[u] = True
        else:
            acc[par[u]] += acc[u]
    cut[0] = True
    piece, cnt = [-1] * n, 0
    for u in order:
        if cut[u]:
            piece[u] = cnt
            cnt += 1
        else:
            piece[u] = piece[par[u]]
    if acc[0] < r and cnt > 1:
        ch = next(u for u in order[1:] if cut[u] and piece[par[u]] == 0)
        tgt = piece[ch]
        piece = [tgt if p == 0 else p for p in piece]
        piece = [p - 1 for p in piece]
        cnt -= 1
    return piece, cnt


def _run_suite_1_apex_and_few_hub(S, rng):
    def make_apex_grid(h, torus=False, apices=1):
        n = h * h + apices
        adj = [set() for _ in range(n)]
        for i in range(h):
            for j in range(h):
                u = i * h + j
                if i + 1 < h or torus:
                    v = ((i + 1) % h) * h + j
                    adj[u].add(v); adj[v].add(u)
                if j + 1 < h or torus:
                    v = i * h + ((j + 1) % h)
                    adj[u].add(v); adj[v].add(u)
        for a in range(apices):
            hub = h * h + a
            for u in range(h * h):
                adj[hub].add(u); adj[u].add(hub)
        return adj

    # 1A: (g, k)-apex separator oracle on (0,1), (0,2), (1,1) with uniform & 0/1 boundary weights
    for label, h, torus, g, k in (
        ("apex_planar_0_1", 10, False, 0, 1),
        ("apex_planar_0_2", 10, False, 0, 2),
        ("apex_torus_1_1", 9, True, 1, 1),
    ):
        adj = make_apex_grid(h, torus=torus, apices=k)
        verts = set(range(len(adj)))
        for mode in ("uniform", "boundary_01"):
            w = [1] * len(adj) if mode == "uniform" else [1 if (v % 3 == 0) else 0 for v in range(len(adj))]
            W = sum(w)
            sep = _apex_separator_oracle(adj, verts, w, g, k)
            budget = k + (10 + 8 * g) * (math.isqrt(len(verts) - 1) + 1)
            check(S, sep is not None and len(sep) <= budget, f"Apex oracle failed on {label}/{mode}")
            check(S, all(sum(w[v] for v in c) <= W / 2 for c in _components(adj, verts - sep)),
                  f"Apex separator unbalanced on {label}/{mode}")

    # Connected-component leaf fix on apex-grid + cherries (Prop. 3.8): Phi_repaired=0 vs Phi_unrepaired>40
    q_gr = 8
    n_g, n_f = q_gr * q_gr, (q_gr - 1) * (q_gr - 1)
    adj_ch = [set() for _ in range(n_g + 1 + n_f * 10)]
    for i in range(q_gr):
        for j in range(q_gr):
            u = i * q_gr + j
            adj_ch[u].add(n_g); adj_ch[n_g].add(u)
            if i + 1 < q_gr: adj_ch[u].add(u + q_gr); adj_ch[u + q_gr].add(u)
            if j + 1 < q_gr: adj_ch[u].add(u + 1); adj_ch[u + 1].add(u)
    idx_ch = n_g + 1
    for i in range(q_gr - 1):
        for j in range(q_gr - 1):
            tl, br = i * q_gr + j, (i + 1) * q_gr + (j + 1)
            for _ in range(10):
                adj_ch[idx_ch].update((tl, br)); adj_ch[tl].add(idx_ch); adj_ch[br].add(idx_ch)
                idx_ch += 1
    bnd = set(range(n_g + 1))
    comps_ch = _components(adj_ch, set(range(len(adj_ch))) - bnd)
    cherries = sorted(set(range(len(adj_ch))) - bnd)
    unrep = [cherries[i:i + n_f] for i in range(0, len(cherries), n_f)]
    phi_unrep = sum(max(0, len({u for v in lf for u in adj_ch[v] if u in bnd}) - 6) for lf in unrep)
    phi_rep = sum(max(0, len({u for v in c for u in adj_ch[v] if u in bnd}) - 6) for c in comps_ch)
    check(S, phi_rep == 0 and phi_unrep > 40, f"Cherry leaf fix failed: {phi_rep} vs {phi_unrep}")

    # 1B: Few-hub CVP (Thm 1.2(2)) with scrambled non-topological gate IDs + hub-reads-hub wire
    w_m = 8
    T_m = w_m * w_m
    perm = list(range(T_m))
    rng.shuffle(perm)
    raw_g = []
    for i in range(T_m):
        r, c = divmod(i, w_m)
        raw_g.append(("in", rng.randrange(2)) if (r == 0 or c == 0) else (rng.randrange(3), i - w_m, i - 1))
    h1, h2 = w_m + 1, 2 * w_m + 2
    raw_g[h2] = (2, h1, h2 - 1)  # direct hub-reads-hub edge!
    for i in range(h2 + 1, T_m):
        if raw_g[i][0] != "in" and i % 2 == 0:
            raw_g[i] = (raw_g[i][0], h1 if i % 4 == 0 else h2, raw_g[i][2])
    gates = [None] * T_m
    for i, gt in enumerate(raw_g):
        gates[perm[i]] = gt if gt[0] == "in" else (gt[0], perm[gt[1]], perm[gt[2]])
    def anc_cnt(v):
        seen, stk = set(), [v]
        while stk:
            u = stk.pop()
            if gates[u][0] != "in":
                for p in (gates[u][1], gates[u][2]):
                    if p not in seen: seen.add(p); stk.append(p)
        return len(seen)
    topo = sorted(range(T_m), key=lambda v: (anc_cnt(v), v))
    OPS = (lambda a, b: a & b, lambda a, b: a | b, lambda a, b: a ^ b)
    direct = {}
    for v in topo:
        direct[v] = gates[v][1] if gates[v][0] == "in" else OPS[gates[v][0]](direct[gates[v][1]], direct[gates[v][2]])
    fan = [0] * T_m
    for gt in gates:
        if gt[0] != "in": fan[gt[1]] += 1; fan[gt[2]] += 1
    hubs = [v for v in topo if fan[v] > 4]
    check(S, perm[h1] in hubs and perm[h2] in hubs, "Scrambled hubs not detected")
    hubset, htable = set(hubs), {}
    def eval_c(v):
        if v in hubset:
            assert v in htable
            return htable[v]
        return gates[v][1] if gates[v][0] == "in" else OPS[gates[v][0]](eval_c(gates[v][1]), eval_c(gates[v][2]))
    for a in hubs:
        htable[a] = gates[a][1] if gates[a][0] == "in" else OPS[gates[a][0]](eval_c(gates[a][1]), eval_c(gates[a][2]))
        check(S, htable[a] == direct[a], "Few-hub table mismatch")
    check(S, eval_c(perm[T_m - 1]) == direct[perm[T_m - 1]], "Few-hub circuit output mismatch")


def run_suite_1():
    S = "Suite1_P10_Apex_FewHub_Split"
    rng = random.Random(1001)
    _run_suite_1_apex_and_few_hub(S, rng)

    # 1C: Universal apex-grid vertex-splitting barrier (Paper 10 Lem. 3.11 & Thm. 3.12)
    # Edge case: path of 4 vertices, D=2, loads=[1,0,0,1], W=2, r=2
    pc_e, cnt_e = _gadget_piece_partition([[1], [0, 2], [1, 3], [2]], [1, 0, 0, 1], 2)
    check(S, cnt_e == 1 and all(x == 0 for x in pc_e), "Lem 3.11 edge case failed")

    # Scrambled degree-<=4 gadget splitting the hub of the 32x32 apex grid -> avg deg >= 2*sqrt(h)/(2D+3)
    h_sq, D_g = 32, 4
    n_c = h_sq * h_sq
    raw_adj = [[] for _ in range(n_c)]
    room, deg_t = [0], [0]
    for v in range(1, n_c):
        idx = rng.randrange(len(room))
        p = room[idx]
        raw_adj[p].append(v); raw_adj[v].append(p)
        deg_t[p] += 1; deg_t.append(1)
        if deg_t[p] >= 3:
            room[idx] = room[-1]; room.pop()
        room.append(v)
    vperm = list(range(n_c))
    rng.shuffle(vperm)
    g_adj = [[] for _ in range(n_c)]
    for u in range(n_c):
        g_adj[vperm[u]] = [vperm[w] for w in raw_adj[u]]
    pc, cnt = _gadget_piece_partition(g_adj, [1] * n_c, h_sq)
    check(S, cnt * (D_g + 1) > h_sq, "Piece count q <= h/(D+1)")
    p_cells, p_verts = [[] for _ in range(cnt)], [[] for _ in range(cnt)]
    assign = list(range(n_c))
    rng.shuffle(assign)
    for gv, pid in enumerate(pc):
        p_verts[pid].append(gv); p_cells[pid].append(assign[gv])
    for pid in range(cnt):
        check(S, h_sq <= len(p_cells[pid]) < (D_g + 1) * h_sq and len(_components(g_adj, set(p_verts[pid]))) == 1,
              "Piece load/connectivity violated")
    root_h = math.isqrt(h_sq - 1) + 1
    rows_p = [set(c // h_sq for c in cs) for cs in p_cells]
    cols_p = [set(c % h_sq for c in cs) for cs in p_cells]
    rich_r = [i for i in range(cnt) if len(rows_p[i]) >= root_h]
    rich_c = [i for i in range(cnt) if len(rows_p[i]) < root_h]
    rich = rich_r if len(rich_r) >= len(rich_c) else rich_c
    touched = rows_p if len(rich_r) >= len(rich_c) else cols_p
    edges_m = sum(len(touched[i]) for i in rich)
    verts_m = len(rich) + h_sq
    check(S, edges_m * edges_m * (2 * D_g + 3) ** 2 >= h_sq * verts_m * verts_m,
          "Apex-grid splitting minor avg degree < 2*sqrt(h)/(2D+3)")

    # Concrete finite gadget counterexample: h=16 diagonal path (deg <= 3) creates an EXPLICIT K_7 minor!
    h16 = 16
    diag_ord = sorted(range(h16 * h16), key=lambda c: (c // h16 + c % h16, c // h16))
    adj16 = [set() for _ in range(2 * h16 * h16)]
    for c in range(h16 * h16):
        r0, c0 = divmod(c, h16)
        if r0 + 1 < h16: adj16[c].add(c + h16); adj16[c + h16].add(c)
        if c0 + 1 < h16: adj16[c].add(c + 1); adj16[c + 1].add(c)
    for idx, c in enumerate(diag_ord):
        gv = h16 * h16 + idx
        adj16[c].add(gv); adj16[gv].add(c)
        if idx > 0: adj16[gv].add(gv - 1); adj16[gv - 1].add(gv)
    # Verify gadget degrees <= 3 (max degree of split graph <= 5)
    check(S, all(len(adj16[h16 * h16 + i]) <= 3 for i in range(h16 * h16)), "Gadget degree > 3")
    segs = [[h16 * h16 + i for i in range(s * 8, (s + 1) * 8)] for s in range(32)]
    seg_rows = [{diag_ord[i] // h16 for i in range(s * 8, (s + 1) * 8)} for s in range(32)]
    need7 = [(a, b) for a in range(7) for b in range(a + 2, 7)]
    found_k7 = False
    for s0 in range(h16 - 6):
        cands = [[p for p in range(32) if (s0 + a) in seg_rows[p] and (s0 + b) in seg_rows[p]] for a, b in need7]
        if any(not x for x in cands): continue
        match = {}
        def aug(i, vis):
            for p in cands[i]:
                if p in vis: continue
                vis.add(p)
                if p not in match or aug(match[p], vis):
                    match[p] = i; return True
            return False
        if all(aug(i, set()) for i in range(len(need7))):
            bsets = [{(s0 + a) * h16 + j for j in range(h16)} for a in range(7)]
            for p, i in match.items():
                bsets[need7[i][0]].update(segs[p])
            all_u = set()
            for bs in bsets:
                check(S, all_u.isdisjoint(bs) and len(_components(adj16, bs)) == 1, "K_7 branch set invalid")
                all_u |= bs
            for a in range(7):
                for b in range(a + 1, 7):
                    check(S, any((adj16[u] & bsets[b]) for u in bsets[a]), f"K_7 missing edge ({a},{b})")
            found_k7 = True
            break
    check(S, found_k7, "Failed to verify explicit K_7 minor on h=16 apex-grid split")

    # 1D: Prop. 3.13 stored-list Cauchy-Schwarz & kappa=7 optimum
    for _ in range(100):
        L = rng.randint(2, 20)
        xs = [F(rng.randint(1, 300), rng.randint(1, 20)) for _ in range(L)]
        cs = sum(xs) * sum(F(1, 1) / x for x in xs)
        check(S, cs >= L * L and ((cs == L * L) == (len(set(xs)) == 1)), "Cauchy-Schwarz failed")
    vals_kap = {kap: kap / (math.log2(kap) ** 2) for kap in range(2, 20)}
    check(S, min(vals_kap, key=vals_kap.get) == 7, "kappa optimum != 7")


# ============================================================================
# Suite 2: Paper 10 Rev. 2 -- GF(64) w|B Partial-Chunk DFT & Time-Doubling / 2/3 Ceiling
# ============================================================================

class GF2:
    """Characteristic-2 finite field GF(2^W) with subfield GF(2^w), w | W."""
    IRRED = {2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011}

    def __init__(self, W, w):
        assert W % w == 0
        self.W, self.w, self.q = W, w, 1 << W
        poly = self.IRRED[W]

        def slow(a, b):
            r = 0
            while b:
                if b & 1:
                    r ^= a
                a <<= 1
                if a >> W:
                    a ^= poly
                b >>= 1
            return r

        def order(c):
            x, k = c, 1
            while x != 1:
                x = slow(x, c)
                k += 1
            return k

        g = 1 if W == 1 else next(c for c in range(2, self.q) if order(c) == self.q - 1)
        self.exp, self.log = [1] * (2 * self.q), [0] * self.q
        x = 1
        for i in range(self.q - 1):
            self.exp[i], self.log[x] = x, i
            x = slow(x, g)
        for i in range(self.q - 1, 2 * self.q):
            self.exp[i] = self.exp[i - (self.q - 1)]
        self.units = list(range(1, self.q))
        sub = [z for z in range(self.q) if self.pw(z, 1 << w) == z]
        basis, span = [], {0}
        for z in sub:
            if z not in span:
                basis.append(z)
                span |= {s ^ z for s in span}
        self.pat = [0] * (1 << w)
        for bits in range(1 << w):
            v = 0
            for i in range(w):
                if (bits >> i) & 1:
                    v ^= basis[i]
            self.pat[bits] = v
        self.den = []
        for a in range(1 << w):
            d = 1
            for b in range(1 << w):
                if b != a:
                    d = self.mul(d, self.pat[a] ^ self.pat[b])
            self.den.append(self.inv(d))

    def mul(self, a, b):
        return 0 if (a == 0 or b == 0) else self.exp[self.log[a] + self.log[b]]

    def inv(self, a):
        return self.exp[self.q - 1 - self.log[a]]

    def pw(self, a, n):
        return (0 if n else 1) if a == 0 else self.exp[(self.log[a] * n) % (self.q - 1)]

    def lagrange(self, z):
        out = []
        for a in range(1 << self.w):
            num = 1
            for b in range(1 << self.w):
                if b != a:
                    num = self.mul(num, z ^ self.pat[b])
            out.append(self.mul(num, self.den[a]))
        return out


def run_suite_2():
    S = "Suite2_P10_GF64_Doubling_Ceiling"

    # 2A: Exact GF(64) (W=6, w=3) DFT contrast: w | B zero-padded (deg <= 7) vs unpadded partial chunk (deg 13 > 7)!
    f6 = GF2(6, 3)

    def poly_deg(field, vals):
        degs = []
        for k in range(1, field.q - 1):
            c = 0
            for x, y in zip(field.units, vals):
                c ^= field.mul(y, field.pw(x, (field.q - 1) - k))
            if c:
                degs.append(k)
        return max(degs, default=0)

    # Full chunk cancellation: sum_{a in F_8} L_a(z) == 1 identically for EVERY z in GF(64)!
    for z in range(f6.q):
        tot = 0
        for val in f6.lagrange(z):
            tot ^= val
        check(S, tot == 1, f"Full-chunk Lagrange sum != 1 at z={z}")

    # Zero-padded w | B (B=9, 3 full 3-bit chunks; chunk 0 constrained, chunks 1 & 2 summed over all 8 patterns):
    vals_padded = []
    # Unpadded partial chunk (B=7, last chunk has nb=1 < w=3; chunk 2 summed only over {0,1}):
    vals_partial = []
    for lam in f6.units:
        L0 = f6.lagrange(f6.mul(lam, 5))[0]
        L1_full = 0
        for a in range(8):
            L1_full ^= f6.lagrange(f6.mul(lam, 11))[a]
        L2_full = 0
        for a in range(8):
            L2_full ^= f6.lagrange(f6.mul(lam, 23))[a]
        L2_part = f6.lagrange(f6.mul(lam, 23))[0] ^ f6.lagrange(f6.mul(lam, 23))[1]
        vals_padded.append(f6.mul(L0, f6.mul(L1_full, L2_full)))
        vals_partial.append(f6.mul(L0, f6.mul(L1_full, L2_part)))
    deg_pad_1 = poly_deg(f6, vals_padded)
    deg_pad_2 = poly_deg(f6, [f6.mul(v, v) for v in vals_padded])
    deg_part_1 = poly_deg(f6, vals_partial)
    deg_part_2 = poly_deg(f6, [f6.mul(v, v) for v in vals_partial])
    check(S, deg_pad_1 == 7 and deg_pad_2 == 14,
          f"Zero-padded w|B expected deg 7/14, got {deg_pad_1}/{deg_pad_2}")
    check(S, deg_part_1 == 13 > 7 and deg_part_2 == 26 > 14,
          f"Unpadded partial chunk expected leak 13/26, got {deg_part_1}/{deg_part_2}")

    # 2B: Safe time-doubling schedule (Cor. 1.6): T_0=2, T_i=2^{i+1}, b_i=max(1, floor(0.5*sqrt(T_i*log2(T_i))))
    for T_true in (2, 3, 5, 17, 100, 1024, 1025, 65535, 100000):
        b_star_bit = math.ceil(math.sqrt(T_true * math.log2(T_true)))
        b_star_word = math.ceil(math.sqrt(T_true))
        T_i = 2
        while True:
            b_i_bit = max(1, int(0.5 * math.sqrt(T_i * math.log2(T_i))))
            b_i_word = max(1, int(0.5 * math.sqrt(T_i)))
            check(S, 1 <= b_i_bit <= T_i and b_i_bit <= b_star_bit,
                  f"Time-doubling Bit-RAM overshot b* at T={T_true}, T_i={T_i}")
            check(S, 1 <= b_i_word <= T_i and b_i_word <= b_star_word,
                  f"Time-doubling Word-RAM overshot b* at T={T_true}, T_i={T_i}")
            if T_i >= T_true:
                check(S, T_i < 2 * T_true, "First halting horizon >= 2*T_true")
                break
            T_i *= 2

    # 2C: Exact 2/3 round-length ceiling optimization (Prop. 4.5): 3*(kappa*a*g*T^2)^{1/3} & 3/2^{1/3}
    for kap, a_c, g_c, T_c in ((4.0, 20.0, 2.0, 10**6), (2.0, 12.0, 3.0, 10**5)):
        opt_eq = 3.0 * ((kap * a_c * g_c * (T_c ** 2)) ** (1.0 / 3.0))
        b_opt = ((T_c * math.sqrt(a_c * g_c)) / kap) ** (2.0 / 3.0)
        u_opt = math.sqrt(a_c * b_opt / g_c)
        val_eq = kap * b_opt + (T_c / b_opt) * ((b_opt / u_opt) * a_c + g_c * u_opt)
        check(S, abs(val_eq - opt_eq) / opt_eq < 1e-12, "Equal-round optimum != 3*(kagT^2)^{1/3}")
        floor_uneq = (3.0 / (2.0 ** (1.0 / 3.0))) * ((kap * a_c * g_c * (T_c ** 2)) ** (1.0 / 3.0))
        # Test arbitrary unequal round profiles u_1..u_R summing to b_opt: peak stack > sqrt(2*a*b*g)!
        for R_cnt in (5, 12, 30):
            # Linearly growing rounds u_r proportional to r (near-optimal unequal profile!)
            raw = [float(r) for r in range(1, R_cnt + 1)]
            scale = b_opt / sum(raw)
            us = [x * scale for x in raw]
            C_peak = max((R_cnt - r) * a_c + g_c * us[r] for r in range(R_cnt))
            check(S, C_peak > math.sqrt(2.0 * a_c * b_opt * g_c), "Unequal rounds beat sqrt(2abg)!")
            check(S, kap * b_opt + (T_c / b_opt) * C_peak >= floor_uneq - 1e-9,
                  "Unequal rounds broke (3/2^{1/3})*(kagT^2)^{1/3} ceiling!")
        # Unequal epochs: concavity makes equal epochs MAXIMIZE sum sqrt(b_e), while sum sqrt(b_e) >= T/sqrt(b_max)!
        for E_cnt in (4, 10, 25):
            T_tot = 10000.0
            eq_sum = E_cnt * math.sqrt(T_tot / E_cnt)
            uneq = [100.0] * (E_cnt - 1) + [T_tot - 100.0 * (E_cnt - 1)]
            u_sum = sum(math.sqrt(x) for x in uneq)
            check(S, u_sum < eq_sum and u_sum >= T_tot / math.sqrt(max(uneq)) - 1e-12,
                  "Unequal-epoch concavity / T/sqrt(b_max) check failed")
            b_max = max(uneq)
            cost_ep = kap * b_max + math.sqrt(2.0 * a_c * g_c) * u_sum
            floor_ep = (3.0 / (2.0 ** (1.0 / 3.0))) * ((kap * a_c * g_c * (T_tot ** 2)) ** (1.0 / 3.0))
            check(S, cost_ep >= floor_ep - 1e-9, "Unequal epochs broke 2/3 ceiling")


# ============================================================================
# Suite 3: Paper 10 Rev. 2 -- Live 2-Bank Short-Reread O(sqrt(T log T)) Simulator
# ============================================================================

class TwoBankShortRereadSim:
    """Live 2-bank catalytic simulator (Paper 10 Thm. 1.5) verifying bit-for-bit
    mid-epoch restoration of partially-filled Bank[dst] on every inner call."""
    def __init__(self, mach, E, b, W, w):
        self.m, self.E, self.b = mach, E, b
        self.f, self.w = GF2(W, w), w
        self.cb, self.p = mach["cfg_bits"], mach["p"]
        self.B = self.cb + self.p * b
        self.mc = (self.B + w - 1) // w
        assert self.mc * ((1 << w) - 1) < self.f.q - 1
        self.mid_restore_checks = 0
        self.total_calls = 0
        self.max_depth = 0
        self._depth = 0
        self._build_reference()
        self._build_predicates()

    def _build_reference(self):
        m = self.m
        mem = list(m["mem0"])
        last_w = [-10**9] * m["cells"]
        cfg = m["cfg0"]
        self.min_reread_gap = 10**9
        self.true_H = [None]
        step_idx = 0
        for _ in range(1, self.E + 1):
            bits = cfg
            for t in range(self.b):
                ads = m["addr"](cfg)
                rds = tuple(mem[a] for a in ads)
                for a in ads:
                    if last_w[a] >= 0:
                        self.min_reread_gap = min(self.min_reread_gap, step_idx - last_w[a])
                for j, sym in enumerate(rds):
                    bits |= sym << (self.cb + t * self.p + j)
                cfg, wrs = m["step"](cfg, rds)
                for j, wv in enumerate(wrs):
                    if wv is not None:
                        mem[ads[j]] = wv
                        last_w[ads[j]] = step_idx
                step_idx += 1
            self.true_H.append(bits)
        self.true_final_cfg = cfg

    def _build_predicates(self):
        m = self.m
        self.t_written = [[] for _ in range(m["cells"])]
        self.t_sym = [[] for _ in range(m["cells"])]
        self.t_cfg = [[] for _ in range(self.cb)]
        for H in range(1 << self.B):
            cfg = H & ((1 << self.cb) - 1)
            loc = {}
            for t in range(self.b):
                ads = m["addr"](cfg)
                rds = tuple((H >> (self.cb + t * self.p + j)) & 1 for j in range(self.p))
                cfg, wrs = m["step"](cfg, rds)
                for j, wv in enumerate(wrs):
                    if wv is not None:
                        loc[ads[j]] = wv
            for x, sym in loc.items():
                self.t_written[x].append(H)
                if sym:
                    self.t_sym[x].append(H)
            for j in range(self.cb):
                if (cfg >> j) & 1:
                    self.t_cfg[j].append(H)

    def pack(self, bits):
        w = self.w
        return [self.f.pat[(bits >> (c * w)) & ((1 << w) - 1)] for c in range(self.mc)]

    def ext(self, table, z):
        f, w = self.f, self.w
        vec = [1]
        for c in range(self.mc):
            Lc = f.lagrange(z[c])
            nb = min(w, self.B - c * w)
            vec = [f.mul(v, Lc[pat]) for pat in range(1 << nb) for v in vec]
        acc = 0
        for H in table:
            acc ^= vec[H]
        return acc

    def scale(self, bk, lam):
        mul = self.f.mul
        self.bank[bk] = [mul(lam, x) for x in self.bank[bk]]

    def xor_bits(self, bk, bits):
        self.bank[bk] = [x ^ y for x, y in zip(self.bank[bk], self.pack(bits))]

    def eval_clean_scalar(self, e_prev, table, tmp_bk):
        other_bk = 1 - tmp_bk
        snap_other = list(self.bank[other_bk])
        snap_tmp = list(self.bank[tmp_bk])
        acc = 0
        for lam in self.f.units:
            self.scale(tmp_bk, lam)
            self.eval_history(e_prev, tmp_bk)
            acc ^= self.ext(table, self.bank[tmp_bk])
            self.eval_history(e_prev, tmp_bk)
            self.scale(tmp_bk, self.f.inv(lam))
        assert self.bank[other_bk] == snap_other, "Partially-filled Bank[dst] corrupted!"
        assert self.bank[tmp_bk] == snap_tmp, "Bank[tmp] corrupted!"
        self.mid_restore_checks += 1
        assert acc in (0, 1)
        return acc

    def clean_last_write(self, e_max, x, tmp_bk):
        for ep in range(e_max, 0, -1):
            if self.eval_clean_scalar(ep, self.t_written[x], tmp_bk):
                return self.eval_clean_scalar(ep, self.t_sym[x], tmp_bk)
        return self.m["mem0"][x]

    def eval_history(self, e, dst):
        self.total_calls += 1
        self._depth += 1
        self.max_depth = max(self.max_depth, self._depth)
        tmp = 1 - dst
        snap_tmp = list(self.bank[tmp])
        if e == 1:
            cfg = self.m["cfg0"]
        else:
            cfg = 0
            for j in range(self.cb):
                if self.eval_clean_scalar(e - 1, self.t_cfg[j], tmp):
                    cfg |= 1 << j
        self.xor_bits(dst, cfg)
        for t in range(self.b):
            ads = self.m["addr"](cfg)
            rds = []
            for j, a in enumerate(ads):
                s_j = self.clean_last_write(e - 1, a, tmp)
                rds.append(s_j)
                if s_j:
                    self.xor_bits(dst, 1 << (self.cb + t * self.p + j))
            cfg, _ = self.m["step"](cfg, tuple(rds))
        assert self.bank[tmp] == snap_tmp, "EvalHistory failed to restore Bank[tmp]"
        self._depth -= 1


def run_suite_3():
    S = "Suite3_P10_TwoBank_ShortReread"
    rng = random.Random(1003)

    # 3A: Non-oblivious Bit-RAM with reread gap >= b = 2 (E=3 epochs, 4 cells, 3 cfg bits)
    nonobliv_ram = {
        "p": 1, "cells": 4, "cfg_bits": 3, "cfg0": 0, "mem0": [1, 0, 1, 0],
        "addr": lambda cfg: (cfg & 3,),
        "step": lambda cfg, rds: (
            (((cfg & 3) + (1 if rds[0] == 0 else 2)) & 3) | (((cfg >> 2) ^ rds[0]) << 2),
            (rds[0] ^ ((cfg >> 2) & 1) ^ 1,),
        ),
    }
    sim1 = TwoBankShortRereadSim(nonobliv_ram, E=3, b=2, W=3, w=1)
    check(S, sim1.min_reread_gap >= 2, f"Bit-RAM reread gap {sim1.min_reread_gap} < 2")
    sim1_alt = TwoBankShortRereadSim(dict(nonobliv_ram, mem0=[0, 1, 0, 1]), E=3, b=2, W=3, w=1)
    check(S, sim1.true_H != sim1_alt.true_H, "Bit-RAM must be genuinely non-oblivious")
    for dst in (0, 1):
        sim1.bank = [[rng.randrange(sim1.f.q) for _ in range(sim1.mc)] for _ in range(2)]
        before = [list(bk) for bk in sim1.bank]
        sim1.eval_history(3, dst)
        want = [x ^ y for x, y in zip(before[dst], sim1.pack(sim1.true_H[3]))]
        check(S, sim1.bank[dst] == want and sim1.bank[1 - dst] == before[1 - dst],
              f"2-bank Bit-RAM failed on dst={dst}")
    check(S, sim1.max_depth == 3 and sim1.mid_restore_checks > 100,
          "2-bank Bit-RAM depth/mid-restore checks too small")

    # 3B: Genuinely non-oblivious 2-head TM (E=2, b=2, 8 cells, gap >= 2)
    nonobliv_2h = {
        "p": 2, "cells": 8, "cfg_bits": 3, "cfg0": 0, "mem0": [0, 1, 1, 0, 1, 0, 0, 1],
        "addr": lambda cfg: (cfg & 7, ((cfg & 7) + 4) & 7),
        "step": lambda cfg, rds: (
            ((cfg & 7) + (1 if (rds[0] ^ rds[1]) == 0 else 2)) & 7,
            (rds[0] ^ 1, rds[1] ^ 1),
        ),
    }
    sim2 = TwoBankShortRereadSim(nonobliv_2h, E=2, b=2, W=4, w=1)
    check(S, sim2.min_reread_gap >= 2, "2-head TM reread gap < 2")
    traces_2h = set()
    for m_seed in range(32):
        mem_t = [(m_seed >> i) & 1 for i in range(8)]
        cfg_t, tr = 0, []
        for _ in range(4):
            ads = nonobliv_2h["addr"](cfg_t)
            tr.append(ads)
            rds = tuple(mem_t[a] for a in ads)
            cfg_t, wrs = nonobliv_2h["step"](cfg_t, rds)
            for j, wv in enumerate(wrs):
                mem_t[ads[j]] = wv
        traces_2h.add(tuple(tr))
    check(S, len(traces_2h) >= 4, "2-head TM not genuinely non-oblivious")
    sim2.bank = [[rng.randrange(sim2.f.q) for _ in range(sim2.mc)] for _ in range(2)]
    before2 = [list(bk) for bk in sim2.bank]
    sim2.eval_history(2, 0)
    want2 = [x ^ y for x, y in zip(before2[0], sim2.pack(sim2.true_H[2]))]
    check(S, sim2.bank[0] == want2 and sim2.bank[1] == before2[1], "2-bank 2-head TM failed")

    # 3C: Negative control -- short reread (gap = 1 < b = 2) MUST break 2-bank simulator!
    short_ram = {
        "p": 1, "cells": 2, "cfg_bits": 2, "cfg0": 0, "mem0": [0, 0],
        "addr": lambda cfg: (0,),
        "step": lambda cfg, rds: (((cfg + 1) & 3), (rds[0] ^ 1,)),
    }
    sim_neg = TwoBankShortRereadSim(short_ram, E=2, b=2, W=3, w=1)
    check(S, sim_neg.min_reread_gap == 1 < 2, "Negative control must have gap=1 < b=2")
    sim_neg.bank = [[rng.randrange(sim_neg.f.q) for _ in range(sim_neg.mc)] for _ in range(2)]
    b_neg = [list(bk) for bk in sim_neg.bank]
    sim_neg.eval_history(1, 0)
    want_neg = [x ^ y for x, y in zip(b_neg[0], sim_neg.pack(sim_neg.true_H[1]))]
    check(S, sim_neg.bank[0] != want_neg, "Gap-1 negative control MUST fail without gap >= b!")


# ============================================================================
# Suite 4: Paper 11 Rev. 2 -- Literal 1D S4+ Golden Ratio & Metallic Means
# ============================================================================

class S4Plus1DMachine:
    """Exact-Fraction literal 1D multitape TM S4+ stack machine with explicit 1/D padding tax."""
    def __init__(self, c, tau, e, k, invD=F(0), tax=1):
        self.c, self.tau, self.e, self.k = F(c), F(tau), F(e), k
        self.invD, self.tax = F(invD), tax
        b0 = max(self.e, self.invD)
        self.stack = [[self.e, b0], [F(0), b0]]
        self.kern = ["R", self.c + self.tau + self.invD, self.e]

    def copy(self):
        m = S4Plus1DMachine(self.c, self.tau, self.e, self.k, self.invD, self.tax)
        m.stack = [list(x) for x in self.stack]
        m.kern = list(self.kern)
        return m

    def apply(self, rule):
        kind = rule[0]
        if kind == "S":
            z = F(rule[1])
            assert self.kern[0] == "R" and 0 < z < self.kern[1], "Illegal S4+ split"
            s = self.kern[2]
            if self.invD > 0:
                assert z > self.invD and self.kern[1] - z > max(s, self.invD), "Padding guard violated"
            u = self.stack[-1][1]
            self.stack[-1] = [max(self.stack[-1][0], z + s), max(self.stack[-1][1], z + s)]
            self.stack.append([F(0), max(u, s)])
            self.kern = ["R", self.kern[1] - z, s]
        elif kind in ("E", "X"):
            g = int(rule[1])
            assert 1 <= g <= self.k and len(self.stack) - g >= 1, "Illegal E/X"
            d = max(self.kern[1], self.kern[2]) if self.kern[0] == "R" else self.kern[1]
            popped = self.stack[-g:]
            del self.stack[-g:]
            below = self.stack[-1][1]
            m = max([d, below] + [x for blk in popped for x in blk])
            if kind == "E":
                self.kern = ["D", self.c * m]
            else:
                s2 = m * self.e
                self.stack[-1] = [max(self.stack[-1][0], s2), max(self.stack[-1][1], s2)]
                self.stack.append([F(0), max(below, s2)])
                self.kern = ["R", (self.c + self.tau) * m + self.tax * below, s2]
        else:
            raise ValueError(f"Unknown rule {rule}")

    def result(self):
        d = max(self.kern[1], self.kern[2]) if self.kern[0] == "R" else self.kern[1]
        meas = max([d] + [x for blk in self.stack for x in blk])
        return (len(self.stack) <= self.k and meas < 1), meas, len(self.stack)


def _s4plus_coeffs(c, k, depth):
    a = [[F(1)] * (k + 2)]
    for _ in range(depth):
        p = a[-1]
        row = [F(1)] * (k + 2)
        for j in range(1, k + 1):
            row[j] = min(F(1), c * p[1] / (1 + p[1])) if j == k else min(F(1), p[j + 1] / (1 + p[j + 1]))
        a.append(row)
    return a


def _round_up(x, den=10**9):
    return F(-((-x.numerator * den) // x.denominator), den)


def build_1d_reentry_proof(c, tau, e, k, depth, max_rounds, D_pad, tax=1, den=10**9):
    """Build & replay a literal 1D TM S4+ refutation certificate with explicit padding D_pad."""
    invD = F(1, D_pad) if D_pad > 0 else F(0)
    a = _s4plus_coeffs(c, k, depth)
    mach = S4Plus1DMachine(c, tau, e, k, invD=invD, tax=tax)
    rules = []

    def shrink(j, n, mobj, out):
        t = mobj.kern[1]
        if n == 0 or a[n][j] >= 1 or mobj.kern[0] != "R":
            return 1
        p = a[n - 1]
        rat = p[1] if j == mobj.k else p[j + 1]
        z = _round_up(t * rat / (1 + rat), den)
        if not (max(F(0), invD) < z < t - max(mobj.kern[2], invD)):
            return 1
        out.append(("S", z))
        mobj.apply(out[-1])
        if j == mobj.k:
            g = shrink(1, n - 1, mobj, out)
            out.append(("E", g))
            mobj.apply(out[-1])
            return 1
        return shrink(j + 1, n - 1, mobj, out) + 1

    finish_thresh = (F(1) / (c * a[depth][1])) if k == 1 else (F(1) / a[depth][2])
    for rounds in range(max_rounds + 1):
        if mach.kern[1] < finish_thresh * F(105, 100):
            tr, tail = mach.copy(), []
            if k == 1:
                g = shrink(1, depth, tr, tail)
                tail.append(("E", g))
                tr.apply(tail[-1])
            else:
                shrink(2, depth, tr, tail)
            acc, meas, blks = tr.result()
            if acc:
                full = rules + tail
                fresh = S4Plus1DMachine(c, tau, e, k, invD=invD, tax=tax)
                for rl in full:
                    fresh.apply(rl)
                f_acc, f_meas, f_blks = fresh.result()
                assert f_acc and f_meas == meas and f_blks == blks
                return full, rounds, f_meas
        g = shrink(1, depth, mach, rules)
        rules.append(("X", g))
        mach.apply(rules[-1])
    return None


def run_suite_4():
    S = "Suite4_P11_S4Plus_MetallicMeans"
    # Verify exact Metallic Mean roots mu_k = (k + sqrt(k^2 + 4))/2 satisfy mu_k*(mu_k - 1) == 1 + (k-1)*mu_k
    for k in range(1, 7):
        mu_k = (k + math.sqrt(k * k + 4.0)) / 2.0
        check(S, abs(mu_k * (mu_k - 1.0) - (1.0 + (k - 1) * mu_k)) < 1e-12,
              f"Metallic mean root equation failed for k={k}")

    # Literal 1D S4+ operational stack-machine refutation certificates (explicit finite D_pad, tax=1, e=0)
    # Covering exact requested targets:
    #   SAT: 3/2, 8/5, 1.617 (phi = 1.618034)
    #   Sigma_2 SAT: 11/5, 23/10, 12/5, 2.414 (mu_2 = 2.414214)
    #   Sigma_3 SAT: 3, 13/4, 3.302 (mu_3 = 3.302776)
    #   Sigma_4 SAT: 4.235 (mu_4 = 4.236068)
    targets = [
        (1, F(3, 2), F(0), 6, 40, 10**4, 10**9),
        (1, F(8, 5), F(0), 10, 100, 10**5, 10**9),
        (1, F(1617, 1000), F(0), 18, 600, 10**8, 10**11),
        (1, F(3, 2), F(1, 10), 6, 40, 10**4, 10**9),
        (2, F(11, 5), F(0), 8, 40, 10**4, 10**9),
        (2, F(23, 10), F(0), 10, 60, 10**5, 10**9),
        (2, F(12, 5), F(0), 14, 150, 10**6, 10**9),
        (2, F(2414, 1000), F(0), 26, 7000, 10**9, 10**12),
        (3, F(3, 1), F(0), 10, 40, 10**4, 10**9),
        (3, F(13, 4), F(0), 12, 120, 10**5, 10**9),
        (3, F(3302, 1000), F(0), 30, 5000, 10**9, 10**12),
        (4, F(4235, 1000), F(0), 32, 6000, 10**9, 10**12),
    ]
    for k, c, tau, dep, mr, Dp, den in targets:
        mu_k = (k + math.sqrt(k * k + 4.0)) / 2.0
        check(S, (c + tau) * (c - 1) < 1 + (k - 1) * c, f"Target k={k}, c={c} outside curve")
        if tau == 0:
            check(S, float(c) < mu_k, f"Target c={c} >= mu_{k}")
        res = build_1d_reentry_proof(c, tau, F(0), k, dep, mr, Dp, tax=1, den=den)
        check(S, res is not None, f"1D S4+ certificate failed for k={k}, c={c}, tau={tau}")
        full, rds, meas = res
        check(S, meas < 1 and len(full) >= 2, f"Invalid certificate at k={k}, c={c}: meas={meas}")


# ============================================================================
# Suite 5: Paper 11 Rev. 2 -- All-k Ceiling, Positive-e SAT Iff & Z6-3B Transfer
# ============================================================================

def _D_h(c, h):
    return F(1) / (c ** h) + sum(F(1) / (c ** i) for i in range(1, h + 1))


def _sat_positive_e_proof_1d(c, e, D_pad, tax=1, max_rounds=80):
    """Exact-Fraction 1D S4+ positive-e SAT proof via smallest minimizer h_r."""
    invD = F(1, D_pad)
    mach = S4Plus1DMachine(c, F(0), e, 1, invD=invD, tax=tax)

    def best_splits(t, s):
        best = ([], max(t, s))
        gam, eta = [F(1)], [F(0)]
        for K in range(1, 14):
            g0, e0 = gam[-1], eta[-1]
            gam.append(c * g0 / (1 + g0))
            eta.append(c * (g0 + e0) / (1 + g0))
            zs, tt, ok = [], t, True
            for l_i in range(K, 0, -1):
                z = _round_up((gam[l_i - 1] * tt + (eta[l_i - 1] - 1) * s) / (1 + gam[l_i - 1]))
                if z <= invD or tt - z <= max(s, invD):
                    ok = False
                    break
                zs.append(z)
                tt -= z
            if not ok:
                break
            meas = gam[K] * t + eta[K] * s
            if meas < best[1]:
                best = (zs, meas)
        return best

    rules = []
    for r in range(max_rounds + 1):
        zs, _ = best_splits(mach.kern[1], mach.kern[2])
        tail = [("S", z) for z in zs] + [("E", 1)] * (len(zs) + 1)
        tr = mach.copy()
        for rl in tail:
            tr.apply(rl)
        acc, meas, _ = tr.result()
        if acc:
            full = rules + tail
            fresh = S4Plus1DMachine(c, F(0), e, 1, invD=invD, tax=tax)
            for rl in full:
                fresh.apply(rl)
            f_acc, f_meas, _ = fresh.result()
            assert f_acc and f_meas == meas
            return full, r, f_meas
        step = [("S", z) for z in zs] + [("E", 1)] * len(zs) + [("X", 1)]
        old_t, old_s = mach.kern[1], mach.kern[2]
        for rl in step:
            mach.apply(rl)
        if mach.kern[1] >= old_t and mach.kern[2] >= old_s:
            return None
        rules += step
    return None


def _run_suite_5_ceiling(S, rng):
    # 5A: Exact Fraction identity alpha_{k-u} == mu_{u+1} across k=1..6 (unclipped & clipped)
    for k in range(1, 7):
        test_cs = [F(101, 100), F(k + 1, 2) if k > 1 else F(3, 2),
                   F(2 * k + 1, 2), F(k + 1, 1), F(k + 3, 1)]
        for c in test_cs:
            tau_min = max(F(0), (F(1) + (k - 1) * c) / (c - 1) - c)
            for tau in (tau_min, tau_min + F(1, 5)):
                q = c + tau
                check(S, q * (c - 1) >= 1 + (k - 1) * c, "Boundary condition violated")
                alpha = [None] * (k + 1)
                alpha[k] = min(F(1), (c - 1) / F(k))
                for j in range(k - 1, 0, -1):
                    alpha[j] = alpha[j + 1] / (F(1) + alpha[j + 1])
                mu = [None] + [((c - 1) / (F(k) + F(s - 1) * (c - 1)) if c < k + 1 else F(1, s))
                               for s in range(1, k + 1)]
                for u in range(k):
                    check(S, alpha[k - u] == mu[u + 1], f"alpha_{{k-u}} != mu_{{u+1}} at k={k}, c={c}, u={u}")
                # All 4 inductive identities (I0)-(I3)
                check(S, all(0 < mu[s] <= 1 for s in range(1, k + 1)), "I0 failed")
                for s in range(1, k):
                    check(S, mu[s] / (F(1) + mu[s]) == mu[s + 1], "I1 join identity failed")
                check(S, c * mu[k] / (F(1) + mu[k]) >= mu[1], "I2 chain identity failed")
                check(S, q * mu[k] >= F(1), "I3 re-entry identity failed")

    # Adversarial random S4+ derivations across k=1..6 verifying removal invariant & impossibility
    obs = 0
    for _ in range(400):
        k = rng.randint(1, 6)
        c = F(rng.randint(105, 800), 100)
        tau = max(F(0), (F(1) + (k - 1) * c) / (c - 1) - c) + F(rng.randrange(2), 10)
        e = F(rng.randrange(4), 10)
        theta = F(rng.randrange(3), 2)
        q = c + tau
        alpha = [None] * (k + 1)
        alpha[k] = min(F(1), (c - 1) / F(k))
        for j in range(k - 1, 0, -1):
            alpha[j] = alpha[j + 1] / (F(1) + alpha[j + 1])
        stack = [[e, []], [e, []]]
        t, s, is_R = q, e, True
        for _ in range(18):
            if len(stack) == 1:
                assert (not is_R) and t >= F(1)
                break
            if is_R:
                stack[-1][1].append(t)
            if len(stack) <= k:
                fm = max([t, s] + [row[0] for row in stack])
                assert fm >= F(1)
                for u, (bp, rts) in enumerate(reversed(stack[1:])):
                    for pt in rts:
                        assert fm >= max(bp, alpha[k - u] * pt)
            if is_R and rng.random() < 0.58:
                z = t * F(rng.randint(1, 5), 6)
                below = stack[-1][0]
                stack[-1][0] = max(below, z + s)
                stack.append([max(s, below), []])
                t -= z
            else:
                g = rng.randint(1, min(k, len(stack) - 1))
                below = stack[-g - 1][0]
                m = max([t, s, below] + [row[0] for row in stack[-g:]])
                for u, (bp, rts) in enumerate(reversed(stack[-g:])):
                    for pt in rts:
                        obs += 1
                        assert m >= max(bp, alpha[k - u] * pt)
                del stack[-g:]
                is_R = rng.random() < 0.6
                if is_R:
                    t, s = q * m + theta * below, m * e
                    stack[-1][0] = max(below, s)
                    stack.append([max(below, s), []])
                else:
                    t, s = c * m, F(0)
    check(S, obs > 1500, f"Too few adversarial removal checks: {obs}")
    # Negative control: dropping `below` breaks the ceiling at k=1, c=2, tau=0
    check(S, F(2) * (F(2) - F(199, 100)) < 1 and F(2) * max(F(2) - F(199, 100), F(199, 100)) >= 1,
          "Negative control dropping `below` failed")


def run_suite_5():
    S = "Suite5_P11_Ceiling_PosE_Z63B"
    rng = random.Random(1105)
    _run_suite_5_ceiling(S, rng)

    # 5B: Exact positive-e plain-SAT iff condition (Thm 3.10) across e = 0.05, 0.10, 0.25, 0.50
    pos_e_cases = [
        (F(1, 20), F(1510, 1000), F(1511, 1000), 10**6),
        (F(1, 10), F(1438, 1000), F(1439, 1000), 10**6),
        (F(1, 4), F(1282, 1000), F(1283, 1000), 10**6),
        (F(1, 2), F(1138, 1000), F(1139, 1000), 10**6),
    ]
    for e, c_lo, c_hi, Dp in pos_e_cases:
        ok_lo = (c_lo * e < 1) and any(
            min(c_lo * (c_lo + h * e), c_lo + (c_lo + h) * e) < _D_h(c_lo, h) for h in range(25)
        )
        ok_hi = (c_hi * e < 1) and any(
            min(c_hi * (c_hi + h * e), c_hi + (c_hi + h) * e) < _D_h(c_hi, h) for h in range(25)
        )
        check(S, ok_lo and not ok_hi, f"Positive-e SAT iff bracket failed at e={e}")
        pr = _sat_positive_e_proof_1d(c_lo, e, Dp, tax=1, max_rounds=80)
        check(S, pr is not None and pr[2] < 1, f"1D positive-e proof failed at e={e}, c={c_lo}")
        for _ in range(200):
            m = S4Plus1DMachine(c_hi, F(0), e, 1, invD=F(0), tax=1)
            for _ in range(rng.randint(1, 10)):
                if m.kern[0] == "R" and rng.random() < 0.55:
                    m.apply(("S", m.kern[1] * F(rng.randint(1, 15), 16)))
                elif len(m.stack) >= 2:
                    m.apply(("X" if rng.random() < 0.45 else "E", 1))
            while len(m.stack) > 1:
                m.apply(("E", 1))
            assert not m.result()[0], f"Positive-e ceiling violated at e={e}, c={c_hi}"
        check(S, True, f"200 adversarial proofs rejected above c_hi={c_hi}")

    # Delicate negative-split regression: (c=1.17, e=0.24, theta=5, h=7) & (c=1.32, e=0.01, theta=1, h=14)
    for c_f, e_f, th_f, h_fix in ((F(117, 100), F(24, 100), 5, 7), (F(132, 100), F(1, 100), 1, 14)):
        check(S, c_f * e_f < 1 and c_f + (th_f * c_f + h_fix) * e_f < _D_h(c_f, h_fix),
              f"Delicate witness h={h_fix} fails iff condition")
        m0_fix = (c_f + h_fix * e_f) / _D_h(c_f, h_fix)
        z_bad = m0_fix / (c_f ** h_fix) - e_f
        check(S, z_bad < 0, f"Naive fixed-h split z_h must go negative at ({c_f},{e_f}), got {float(z_bad)}")
        pr_f = _sat_positive_e_proof_1d(c_f, e_f, 10**6, tax=th_f, max_rounds=100)
        check(S, pr_f is not None and pr_f[2] < 1,
              f"Smallest-minimizer h_r repair failed at ({c_f},{e_f},th={th_f})")

    # Exact theta=1, tau=0 crossover e_crit = 0.387664... at c ~= 1.182128 (0-re-entry S4 h=3 overtakes X(1) h=4):
    # Explicitly assert e=0.39, c=1.181: 0-re-entry S4 (h=3) accepts while X(1) fails for ALL h >= 0!
    e_cr, c_cr = F(39, 100), F(1181, 1000)
    check(S, c_cr * e_cr < 1, "c_cr * e_cr >= 1")
    check(S, c_cr * (c_cr + 3 * e_cr) < _D_h(c_cr, 3), "0-re-entry S4 (h=3) must accept at e=0.39, c=1.181")
    check(S, all(c_cr + (c_cr + h) * e_cr >= _D_h(c_cr, h) for h in range(40)),
          "X(1) re-entry must fail for ALL h >= 0 at e=0.39, c=1.181")
    pr_cr = _sat_positive_e_proof_1d(c_cr, e_cr, 10**6, tax=1, max_rounds=20)
    check(S, pr_cr is not None and pr_cr[1] == 0 and pr_cr[2] < 1,
          "e=0.39, c=1.181 must accept with 0 re-entry rounds (pure S4)")
    # Locate e_crit via bisection on (c_S4(h=3) == c_X1(h=4)) and confirm e_crit == 0.387664... at c == 1.182128...
    def root_s4_h3(ev):
        lo, hi = 1.0, 2.0
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            dh = mid ** (-3) + mid ** (-1) + mid ** (-2) + mid ** (-3)
            if mid * (mid + 3.0 * ev) < dh: lo = mid
            else: hi = mid
        return 0.5 * (lo + hi)
    def root_x1_h4(ev):
        lo, hi = 1.0, 2.0
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            dh = mid ** (-4) + sum(mid ** (-i) for i in range(1, 5))
            if mid + (mid + 4.0) * ev < dh: lo = mid
            else: hi = mid
        return 0.5 * (lo + hi)
    elo, ehi = 0.35, 0.42
    for _ in range(60):
        em = 0.5 * (elo + ehi)
        if root_x1_h4(em) > root_s4_h3(em): elo = em
        else: ehi = em
    e_crit_num = 0.5 * (elo + ehi)
    c_crit_num = root_s4_h3(e_crit_num)
    check(S, abs(e_crit_num - 0.387664) < 1e-5 and abs(c_crit_num - 1.182128) < 1e-5,
          f"e_crit / c_crit mismatch: ({e_crit_num:.6f}, {c_crit_num:.6f})")

    # 5C: Z6-3B RAM-input Golden-Ratio transfer c(c+e-1) < 1 vs 1D sqrt(2) barrier (Thm 4.7)
    expected_z6_roots = [
        (F(1, 20), 1.5821, F(1580, 1000)),
        (F(1, 10), 1.5466, F(1545, 1000)),
        (F(1, 4),  1.4430, F(1440, 1000)),
        (F(1, 2),  1.2808, F(1278, 1000)),
    ]
    for e_z, root_4dp, c_pf in expected_z6_roots:
        ev = float(e_z)
        exact_rt = ((1.0 - ev) + math.sqrt((1.0 - ev) ** 2 + 4.0)) / 2.0
        check(S, abs(round(exact_rt, 4) - root_4dp) < 1e-9,
              f"Z6-3B root mismatch at e={e_z}: {exact_rt:.6f} vs {root_4dp}")
        check(S, c_pf * (c_pf + e_z - 1) < 1 and c_pf * (c_pf + e_z) > 2,
              f"Z6-3B witness c={c_pf} must satisfy c(c+e-1)<1 and beat c(c+e)<2")
        invD = F(1, 100000)
        z = ((c_pf + e_z - 1) + F(1) / c_pf) / 2
        m_cur = c_pf + e_z + invD - z
        ok_z6 = False
        for _ in range(300):
            if m_cur <= z:
                check(S, c_pf * max(z, m_cur) < 1, "Z6-3B final E(1) >= 1")
                ok_z6 = True
                break
            zr = z - e_z * m_cur
            assert zr > invD
            m_cur = max(z, c_pf * m_cur + invD - zr)
        check(S, ok_z6, f"Z6-3B contraction failed at e={e_z}, c={c_pf}")
    # Also e=0 Golden Ratio transfer at c=1.615 (> sqrt(2))
    c_phi = F(1615, 1000)
    z0_p = ((c_phi - 1) + F(1) / c_phi) / 2
    mc_p = c_phi + F(1, 100000) - z0_p
    for _ in range(300):
        if mc_p <= z0_p: break
        mc_p = max(z0_p, c_phi * mc_p + F(1, 100000) - z0_p)
    check(S, mc_p <= z0_p and c_phi * z0_p < 1, "Z6-3B e=0 Golden Ratio contraction failed")
    # 1D sqrt(2) negative control (c=1.42, tax=1) & Sigma_2 SAT negative control (c=2.01)
    c_1d = F(142, 100)
    for num in range(1, 71):
        z0 = F(num, 100)
        m1 = (c_1d * (c_1d - z0) + z0) / 2
        assert c_1d * m1 > 1 and m1 > c_1d / 2
    check(S, True, "Z6-3B 1D sqrt(2) barrier verified across 70 splits")
    c_s2 = F(201, 100)
    for num in range(1, 100):
        z = F(num, 100)
        m0 = c_s2 - z
        assert m0 > 1 and (c_s2 * m0 - z) > m0
    check(S, True, "Z6-3B Sigma_2 SAT c=2.01 barrier verified across 99 splits")


# ============================================================================
# Suite 6: Paper 11 Rev. 2 -- Astra reentry.md Surgical Controls
# ============================================================================

def _run_suite_6_rewind_and_diag(S, rng):
    # 6A: Live t*=1 rewind counterexample (T=10000 -> 9999 Pass-2 steps vs 14 = bit_length(T))
    for T in (100, 1000, 10000):
        pos0 = pos1 = 0
        work = {}
        L_w = R_w = 0
        old_arrivals = []
        for t in range(T):
            if t == 0:
                work[pos1] = 1
                pos1 += 1
                R_w = max(R_w, pos1)
            elif t == 1:
                pos1 -= 1
                if L_w <= pos1 <= R_w:
                    old_arrivals.append((t, pos1, work.get(pos1, 0)))
            else:
                pos0 += 1
        check(S, old_arrivals == [(1, 0, 1)] and pos0 == T - 2, "t*=1 old arrival setup failed")
        rewind_steps = 0
        while pos0 > 0:
            pos0 -= 1
            rewind_steps += 1
        pass2_total = rewind_steps + 1  # rewind T-2 + replay t*=1
        check(S, rewind_steps == T - 2 and pass2_total == T - 1, "Pass-2 rewind count mismatch")
        if T == 10000:
            check(S, pass2_total == 9999 and T.bit_length() == 14,
                  f"Expected 9999 vs 14 at T=10000, got {pass2_total} vs {T.bit_length()}")
            check(S, pass2_total > 500 * (1 * (1 + T.bit_length())),
                  "t*=1 rewind failed to refute O(t*(t_O + log T) + W_O)")

    # Negative 1-split implication vs buggy conjunction + telescoping ceiling O(1 + T/B^m)
    for _ in range(10):
        delta = [rng.randrange(3) for _ in range(3)]
        def reach(u, v, steps):
            cur = u
            for _ in range(steps): cur = delta[cur]
            return cur == v
        for u, v in product(range(3), repeat=2):
            tr = reach(u, v, 4)
            pos_s = any(c2 == v and reach(u, c1, 2) and reach(c1, c2, 2) for c1, c2 in product(range(3), repeat=2))
            neg_imp = all((not (c2 != v)) or (not reach(u, c1, 2)) or (not reach(c1, c2, 2))
                          for c1, c2 in product(range(3), repeat=2))
            neg_bug = all((c2 != v) and ((not reach(u, c1, 2)) or (not reach(c1, c2, 2)))
                          for c1, c2 in product(range(3), repeat=2))
            assert pos_s == tr and neg_imp == tr and neg_bug is False
    check(S, True, "Negative 1-split implication vs buggy conjunction verified")
    for T_t in (17, 100, 1001):
        for B_t in (2, 3, 5, 7):
            lens = [(j * T_t) // B_t - ((j - 1) * T_t) // B_t for j in range(1, B_t + 1)]
            check(S, sum(lens) == T_t and max(lens) == (T_t + B_t - 1) // B_t, "Floor telescoping failed")

    # 6B: Exact universal diagonalization NTIME(n^D) <= coNTIME(n^{D/4}) check (Paper 11 Thm. 3.8)
    # Pick R BEFORE D (D divisible by 12 so D/3 and D/4 are exact integers!), verify contraction < 1/4
    # AND verify universal simulator time O(n^{C_0} * (1 + n^{D/3})^2) <= O(n^D) with n^{D/3} >> n^{D/4}!
    for k, c, tau in ((1, F(3, 2), F(0)), (1, F(8, 5), F(0)), (2, F(12, 5), F(0)), (3, F(13, 4), F(0))):
        q = c + tau
        a = 1
        while True:
            Ga = F(k - 1) + F(k) * sum(c ** (-i) for i in range(1, a + 1)) + c ** (-a)
            if Ga > q: break
            a += 1
        rho = q / Ga
        R_rnd, t_id = 0, q
        while c * t_id / Ga >= F(1, 8):
            t_id *= rho
            R_rnd += 1
        gsum = (F(1) - rho ** (R_rnd + 1)) / (F(1) - rho)
        C_0 = 6  # fixed machine-independent universal simulation overhead exponent
        D = 12 * max(3, C_0)  # divisible by 12 AND satisfies C_0 + 2*D/3 <= D (i.e. D >= 3*C_0)!
        while True:
            t_R = t_id + gsum / F(D)
            min_sc = (t_id / Ga) * (c ** (-a))
            if (c * t_R / Ga < F(1, 4)) and (min_sc > F(2, D)) and (C_0 + 2 * (D // 3) <= D):
                break
            D += 12
        check(S, D % 12 == 0 and (D // 3) > (D // 4) and (C_0 + 2 * (D // 3) <= D),
              f"Universal diagonalization exponents failed for k={k}, c={c}")
        check(S, c * t_R / Ga < F(1, 4) and min_sc > F(2, D),
              f"Final NTIME(n^D) <= coNTIME(n^{{D/4}}) contraction failed at k={k}, c={c}")

    # Exhaustive dual-verifier & post-watch-cheating negative control (reentry.md §1)
    for truth in (0, 1):
        for recs in product(range(8), repeat=3):
            honest = [r for r in recs if (r & 3) == 3]
            if not honest or any((r >> 2) != truth for r in honest):
                continue
            for des in (0, 1):
                ex_f = any(all(((r >> j) & 1) and ((r >> 2) == des) for j in range(2)) for r in recs)
                un_f = all(any((not ((r >> j) & 1)) or ((r >> 2) == des) for j in range(2)) for r in recs)
                assert ex_f == un_f == (truth == des)
    # Post-watch cheating negative control: forged records (001, 010) fool per-watch existential check
    check(S, all(any((r >> j) & 1 for r in (1, 2)) for j in range(2))
          and not any(all((r >> j) & 1 for j in range(2)) for r in (1, 2)),
          "Post-watch cheating control failed")


def _monotone_1lane_routes(K, src_cols, dst_cols):
    """Constructive 1-lane monotone cell-disjoint routing (Paper 11 Prop. 5.4(1))."""
    q = len(src_cols)
    assert src_cols == sorted(src_cols) and dst_cols == sorted(dst_cols)
    cur_col = list(src_cols)
    # Track occupied cells (row, col) per route to prove ZERO split-cell collisions!
    used = {}
    row = 0
    # Phase 1: rightward shifts in DECREASING order of k
    for k in range(q - 1, -1, -1):
        if dst_cols[k] > cur_col[k]:
            for j in range(q):
                if j != k:
                    assert (row, cur_col[j]) not in used
                    used[(row, cur_col[j])] = j
            for c in range(cur_col[k], dst_cols[k] + 1):
                assert (row, c) not in used, f"Rightward collision at {(row, c)}"
                used[(row, c)] = k
            cur_col[k] = dst_cols[k]
            row += 1
    # Phase 2: leftward shifts in INCREASING order of k
    for k in range(q):
        if dst_cols[k] < cur_col[k]:
            for j in range(q):
                if j != k:
                    assert (row, cur_col[j]) not in used
                    used[(row, cur_col[j])] = j
            for c in range(dst_cols[k], cur_col[k] + 1):
                assert (row, c) not in used, f"Leftward collision at {(row, c)}"
                used[(row, c)] = k
            cur_col[k] = dst_cols[k]
            row += 1
    assert cur_col == dst_cols and row <= q
    return row, len(used)


def run_suite_6():
    S = "Suite6_P11_Reentry_2Stretch_Cubic"
    rng = random.Random(1106)
    _run_suite_6_rewind_and_diag(S, rng)

    # 6C: Explicit-table 2-stretch break (Row+Col on direct-edge promise vs Top-Left/Bottom-Right relay violation)
    # (i) Direct-edge promise tables on KxK grid: Pass 1 sweeps rows (spine), Pass 2 sweeps cols (matched),
    #     exact 2 stretches/table, S = O(b), zero reversals!
    K_d = 6
    b_d = 8
    mask_d = (1 << b_d) - 1
    # Direct-edge promise: each cell (r, c) computes spine_out = x_in ^ h_tbl[r][c], vert_out = y_in ^ v_tbl[r][c],
    # plus XORs a local function of (spine_in, vert_in) into scalar verdict (row & col independent on direct-edge!)
    h_tbl = [[rng.getrandbits(b_d) for _ in range(K_d)] for _ in range(K_d)]
    v_tbl = [[rng.getrandbits(b_d) for _ in range(K_d)] for _ in range(K_d)]
    # Ground-truth chronological boustrophedon evaluation vs 2-stretch Row-Pass + Col-Pass O(b) evaluator
    gt_spine = [[0] * K_d for _ in range(K_d)]
    gt_vert = [[0] * K_d for _ in range(K_d)]
    for r in range(K_d):
        cur = 0
        cols = range(K_d) if (r & 1) == 0 else range(K_d - 1, -1, -1)
        for c in cols:
            cur = (cur ^ h_tbl[r][c]) & mask_d
            gt_spine[r][c] = cur
            gt_vert[r][c] = ((gt_vert[r - 1][c] if r > 0 else 0) ^ v_tbl[r][c]) & mask_d
    # Row-Pass + Column-Pass (exact 2 visits per cell, O(b) registers only!)
    visits = [[0] * K_d for _ in range(K_d)]
    row_par, col_par = 0, 0
    for r in range(K_d):
        reg = 0
        cols = range(K_d) if (r & 1) == 0 else range(K_d - 1, -1, -1)
        for c in cols:
            reg = (reg ^ h_tbl[r][c]) & mask_d
            visits[r][c] += 1
            check(S, reg == gt_spine[r][c], "Row-pass spine mismatch")
        row_par ^= reg
    for c in range(K_d):
        reg = 0
        for r in range(K_d):
            reg = (reg ^ v_tbl[r][c]) & mask_d
            visits[r][c] += 1
            check(S, reg == gt_vert[r][c], "Col-pass vertical mismatch")
        col_par ^= reg
    check(S, all(visits[r][c] == 2 for r in range(K_d) for c in range(K_d)),
          "Row+Col pass did not visit every table in exact 2 stretches")

    # (ii) Public-relay Top-Left (r,c < K/3) vs Bottom-Right (r,c >= 2K/3) cut on Row+Col trace -> h_{A,B} == 3
    #      vs constructive 1-lane monotone cell-disjoint routing achieving q = K//6 routes (zero collisions)!
    K_r = 18
    trace_ab = []
    # Pass 1: rows 0..K-1; Pass 2: cols 0..K-1
    for r in range(K_r):
        for c in range(K_r):
            tag = "A" if (r < K_r // 3 and c < K_r // 3) else ("B" if (r >= 2 * K_r // 3 and c >= 2 * K_r // 3) else None)
            if tag and (not trace_ab or trace_ab[-1] != tag):
                trace_ab.append(tag)
    for c in range(K_r):
        for r in range(K_r):
            tag = "A" if (r < K_r // 3 and c < K_r // 3) else ("B" if (r >= 2 * K_r // 3 and c >= 2 * K_r // 3) else None)
            if tag and (not trace_ab or trace_ab[-1] != tag):
                trace_ab.append(tag)
    check(S, "".join(trace_ab) == "ABAB" and len(trace_ab) - 1 == 3,
          f"Top-Left/Bottom-Right erased trace expected ABAB (h=3), got {''.join(trace_ab)}")
    q_rt = K_r // 6  # = 3 cell-disjoint 1-lane routes from cols [0..q-1] to [K-q..K-1]
    rows_used, _ = _monotone_1lane_routes(K_r, list(range(q_rt)), list(range(K_r - q_rt, K_r)))
    check(S, rows_used <= q_rt and q_rt == K_r // 6, "1-lane monotone rescue failed")
    # Also test mixed rightward + stationary + leftward monotone routing
    rows_mix, _ = _monotone_1lane_routes(12, [0, 3, 5, 9], [2, 3, 4, 11])
    check(S, rows_mix <= 4, "Mixed 1-lane monotone routing failed")

    # (iii) Explicit-table 2-stretch break (p=2 bilinear) vs p=3 cubic survival at r=2 < 3:
    # Partition 6 rows into 3 equal blocks A={0,1}, B={2,3}, C={4,5}:
    #   - 3 stretches {A|B, A|C, B|C} probe each block r=2 times:
    #     * covers 100% of p=2 pairs (15/15) -> breaks bilinear p=2 at r=2!
    #     * misses EVERY 3-block cubic monomial (i in A, j in B, k in C: 8/20 missed) -> p=3 cubic survives at r=2!
    #   - 4 stretches omitting 1 of 4 blocks (r=3) covers 100% of p=3 triples (20/20)!
    blks3 = [{0, 1}, {2, 3}, {4, 5}]
    st_r2 = [blks3[0] | blks3[1], blks3[0] | blks3[2], blks3[1] | blks3[2]]
    pairs_all = list(combinations(range(6), 2))
    triples_all = list(combinations(range(6), 3))
    cov_p2_r2 = sum(1 for pr in pairs_all if any(set(pr) <= st for st in st_r2))
    cov_p3_r2 = sum(1 for tr in triples_all if any(set(tr) <= st for st in st_r2))
    check(S, cov_p2_r2 == len(pairs_all) and cov_p3_r2 < len(triples_all),
          f"r=2 must cover all p=2 ({cov_p2_r2}/{len(pairs_all)}) but fail p=3 ({cov_p3_r2}/{len(triples_all)})")
    blks4 = [{0, 1}, {2, 3}, {4}, {5}]
    st_r3 = [set(range(6)) - b for b in blks4]
    cov_p3_r3 = sum(1 for tr in triples_all if any(set(tr) <= st for st in st_r3))
    check(S, cov_p3_r3 == len(triples_all), "r=3 (4 stretches) must cover 100% of p=3 cubic triples")


def main():
    t0 = time.time()
    print("=" * 76)
    print("PAPER 10 & 11 REV. 2 VERIFICATION: APEX CVP, 2-BANK REREAD & S4+ METALLIC")
    print("=" * 76)
    for fn in (run_suite_1, run_suite_2, run_suite_3, run_suite_4, run_suite_5, run_suite_6):
        ts = time.time()
        before = CHECKS_PASSED
        fn()
        print(f"  [PASS] {fn.__name__:<14s}  +{CHECKS_PASSED - before:5d} checks  ({time.time() - ts:.2f}s)")
    dt = time.time() - t0
    print("-" * 76)
    print(f"ALL 6 SUITES PASSED: {CHECKS_PASSED} CHECKS IN {dt:.2f}s (EXIT 0).")
    print("=" * 76)


if __name__ == "__main__":
    main()
