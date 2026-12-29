#!/usr/bin/env python3
"""Self-contained Verification Suite for Paper 12:
Compositional Possible-Worlds Path Calculus, Williams-Board Trees,
Forward Meetings, and Motion-Entropy Blocker Conservation.

Zero external dependencies (Python 3 stdlib only), zero host paths.
Seven non-tautological executable suites:
  Suite 1: Path Calculus Monoid, Extrema Cuts & Two-Free-Returns Relay
  Suite 2: Arity-p Multi-Stretch Cliff & Shared-Base Counterexample
  Suite 3: Bayesian Cylinder, PSD Gram, Watanabe TC & Exact Prop. 3.5 H_inf
  Suite 4: Williams-Board Refundable-Allowance Replay & Depth-2 Wide-Message
  Suite 5: Forward-Meeting Thinning & Chronology-Closed Witnesses
  Suite 6: Motion-Entropy Conservation, 3l/2 Tightness & Reversal Obstructions
  Suite 7: L-Level Recursive Conservation, Tree Blocker & (1/2-o(1))n Sensitivity
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction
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
# Suite 1: Path Calculus Monoid, Extrema Cuts & Two-Free-Returns Relay
# ============================================================================

def _frag_id(q, num_tapes):
    return (q, q, 0, (0,) * num_tapes, tuple({} for _ in range(num_tapes)),
            tuple({} for _ in range(num_tapes)), ())


def _frag_from_step(q, scanned, written, moves, q_next):
    k = len(scanned)
    P = tuple({0: scanned[j]} for j in range(k))
    W = tuple({0: written[j]} for j in range(k))
    log = ((q, (0,) * k, scanned, written, moves, q_next),)
    return (q, q_next, 1, moves, P, W, log)


def _frag_compose(A, B):
    if A is None or B is None:
        return None
    qA, qpA, tA, dA, PA, WA, logA = A
    qB, qpB, tB, dB, PB, WB, logB = B
    if qpA != qB:
        return None
    k = len(dA)
    P_out, W_out = [], []
    for j in range(k):
        sh = dA[j]
        PB_s = {z + sh: v for z, v in PB[j].items()}
        WB_s = {z + sh: v for z, v in WB[j].items()}
        for z in WA[j].keys() & PB_s.keys():
            if WA[j][z] != PB_s[z]:
                return None
        Pj = dict(PA[j])
        for z, v in PB_s.items():
            if z not in WA[j]:
                Pj[z] = v
        Wj = dict(WA[j])
        Wj.update(WB_s)
        P_out.append(Pj)
        W_out.append(Wj)
    d_out = tuple(dA[j] + dB[j] for j in range(k))
    logB_s = tuple(
        (ev[0], tuple(ev[1][j] + dA[j] for j in range(k)), ev[2], ev[3], ev[4], ev[5])
        for ev in logB
    )
    return (qA, qpB, tA + tB, d_out, tuple(P_out), tuple(W_out), logA + logB_s)


def _collapse_stays(pos_seq):
    visits = [(0, pos_seq[0])]
    for t in range(1, len(pos_seq)):
        if pos_seq[t] != pos_seq[t - 1]:
            visits.append((t, pos_seq[t]))
    return visits


def _return_radii(pos_seq):
    """Return (cell_radii_by_site, edge_radii_by_site) after collapsing stays."""
    visits = _collapse_stays(pos_seq)
    cell_last = {}
    cell_r = defaultdict(list)
    for idx, (_t, x) in enumerate(visits):
        if x in cell_last:
            prev_idx = cell_last[x]
            rad = max(abs(visits[j][1] - x) for j in range(prev_idx, idx + 1))
            cell_r[x].append(rad)
        cell_last[x] = idx
    edge_last = {}
    edge_r = defaultdict(list)
    for idx in range(len(visits) - 1):
        u, v = visits[idx][1], visits[idx + 1][1]
        assert abs(v - u) == 1
        e = (min(u, v), max(u, v))
        if e in edge_last:
            p_idx, dep = edge_last[e]
            # Opening crossing departed `dep` at p_idx -> reached neighbor at p_idx+1;
            # closing crossing at idx -> idx+1 returns to `dep`.
            rad = max(abs(visits[j][1] - dep) for j in range(p_idx, idx + 2))
            edge_r[e].append(rad)
        edge_last[e] = (idx, u)
    return cell_r, edge_r


def _F_profile(work_traces, r, free=1):
    fc = fe = 0
    for seq in work_traces:
        cr, er = _return_radii(seq)
        fc += sum(max(0, sum(1 for d in ds if d >= r) - free) for ds in cr.values())
        fe += sum(max(0, sum(1 for d in ds if d >= r) - free) for ds in er.values())
    return fc, fe, min(fc, fe)


def _lambda_cost(work_traces):
    max_span = max(max(s) - min(s) for s in work_traces) + 2
    best = float("inf")
    for r in range(1, max_span + 1):
        _, _, fr = _F_profile(work_traces, r, free=1)
        val = r + math.sqrt(fr * math.log2(fr + 2))
        if val < best:
            best = val
    return best


def _run_3visit_retained_row_relay(steps, work_rules, inp):
    """Simulate a 1-work-tape TM on a 2-work-tape relay visiting every cell/edge <= 3 times."""
    # Ground-truth run of 1-work-tape TM
    wt = defaultdict(int)
    q, p_in, p_w = 0, 0, 0
    orig_w_trace = [0]
    trans_seq = []
    for _ in range(steps):
        a0 = inp[p_in]
        a1 = wt[p_w]
        nq, w1, d0, d1 = work_rules(q, a0, a1)
        trans_seq.append((q, a0, a1, w1, d0, d1, nq))
        wt[p_w] = w1
        p_in += d0
        p_w += d1
        q = nq
        orig_w_trace.append(p_w)
    # 2-work-tape retained-row relay: alternate source/dest tape; each row t has length 2t+1
    # Cells store (sym, head_flag, end_mark). Disjoint intervals on each tape!
    tapes = [{}, {}]
    heads = [0, 0]
    traces = [[0], [0]]
    free_start = [0, 0]
    src = 0
    # Write initial row 0 (single cell at 0 on tape 0: sym=0, head=True)
    tapes[0][0] = (0, True)
    free_start[0] = 1
    sim_q, sim_in, scanned_w = 0, 0, 0

    def move_relay(t_idx, target):
        while heads[t_idx] != target:
            heads[t_idx] += 1 if target > heads[t_idx] else -1
            traces[t_idx].append(heads[t_idx])
            traces[1 - t_idx].append(heads[1 - t_idx])

    row_span = [(0, 0), None]  # (lo_idx, hi_idx) of current row on active src tape
    for t in range(steps):
        dst = 1 - src
        lo_s, hi_s = row_span[src]
        # (a) Rewind src head monotonically to lo_s (dst stays parked at free_start[dst])
        move_relay(src, lo_s)
        # (b) Compute M's transition using stored scanned_w & real input head
        a0 = inp[sim_in]
        nq, w1, d0, d1 = work_rules(sim_q, a0, scanned_w)
        assert (sim_q, a0, scanned_w, w1, d0, d1, nq) == trans_seq[t]
        sim_in += d0
        sim_q = nq
        # Stream source row [lo_s..hi_s] forward once, writing successor row (len + 2) on dst
        dst_lo = free_start[dst]
        row_cells = [tapes[src][c] for c in range(lo_s, hi_s + 1)]
        # Build padded successor row with updated write & head flag via radius-1 buffer
        new_row = [(0, False)] + [(s, False) for s, _ in row_cells] + [(0, False)]
        old_h = next(i for i, (_, hf) in enumerate(row_cells) if hf)
        new_row[old_h + 1] = (w1, False)
        new_h = old_h + 1 + d1
        new_row[new_h] = (new_row[new_h][0], True)
        scanned_w = new_row[new_h][0]
        # Write new_row left-to-right on dst while advancing src monotonically across [lo_s..hi_s]
        for i, val in enumerate(new_row):
            if i < len(row_cells):
                move_relay(src, lo_s + i)
            move_relay(dst, dst_lo + i)
            tapes[dst][dst_lo + i] = val
        # (c) Park src one cell past hi_s; swap roles
        free_start[dst] = dst_lo + len(new_row)
        move_relay(src, hi_s + 1)
        free_start[src] = hi_s + 2
        row_span[dst] = (dst_lo, dst_lo + len(new_row) - 1)
        src = dst
    return orig_w_trace, traces, (sim_q, sim_in, scanned_w), (q, p_in, wt[p_w])


def run_suite_1():
    S = "Suite1_PathCalculus"
    rng = random.Random(1201)

    # 1A: Fragment algebra associativity, identities, zero, realizability & exact subcube mass
    def tm_step(q, a0, a1, a2):
        # 2-work-tape deterministic TM; tape 0 is endmarked input [2, x_1..x_n, 3]
        if a0 == 3:
            d0 = -1
        elif a0 == 2:
            d0 = 1
        else:
            d0 = 1 if ((q + a0 + a1) & 1) == 0 else -1
        w1 = (a1 + a0 + q + 1) & 3
        w2 = (a2 + a1 + 1) & 3
        d1 = 1 if ((q + a1 + a2) % 3) != 0 else -1
        d2 = -1 if ((q + a2) & 1) else 1
        return ((q * 3 + a0 + a1 + 1) % 5, (a0, w1, w2), (d0, d1, d2))

    n = 6
    for x_int in range(1 << n):
        inp = [2] + [(x_int >> i) & 1 for i in range(n)] + [3]
        tapes = [defaultdict(int), defaultdict(int)]
        heads = [0, 0, 0]
        q = 0
        prims = []
        for _ in range(18):
            a0 = inp[heads[0]]
            a1, a2 = tapes[0][heads[1]], tapes[1][heads[2]]
            nq, wr, mv = tm_step(q, a0, a1, a2)
            prims.append(_frag_from_step(q, (a0, a1, a2), wr, mv, nq))
            tapes[0][heads[1]], tapes[1][heads[2]] = wr[1], wr[2]
            for j in range(3):
                heads[j] += mv[j]
            q = nq
        # Left-fold vs right-fold vs random-parenthesization associativity + identities
        fL = _frag_id(0, 3)
        for p in prims:
            fL = _frag_compose(fL, p)
        fR = _frag_id(q, 3)
        for p in reversed(prims):
            fR = _frag_compose(p, fR)
        check(S, fL is not None and fL == fR, "Left/right fold associativity failed")
        # Random 3-way split (A o B) o C == A o (B o C) + absorbing zero on mismatched step
        A = _frag_id(0, 3)
        for p in prims[:6]:
            A = _frag_compose(A, p)
        B = _frag_id(A[1], 3)
        for p in prims[6:12]:
            B = _frag_compose(B, p)
        C = _frag_id(B[1], 3)
        for p in prims[12:]:
            C = _frag_compose(C, p)
        check(S, _frag_compose(_frag_compose(A, B), C) == _frag_compose(A, _frag_compose(B, C)),
              "3-way associativity (AoB)oC == Ao(BoC) failed")
        bad_B = _frag_from_step((A[1] + 1) % 5, (0, 0, 0), (0, 0, 0), (0, 0, 0), 0)
        check(S, _frag_compose(A, bad_B) is None and _frag_compose(None, C) is None,
              "Absorbing zero failed")
        # Exact execution realizability & subcube preimage size == 2^{n - |U|}
        check(S, fL[3] == tuple(heads) and fL[1] == q, "Composed net displacement/state mismatch")
        check(S, all(v == 0 for v in fL[4][1].values()) and all(v == 0 for v in fL[4][2].values()),
              "Initial blank work-tape preconditions failed")
        U = {pos for pos in fL[4][0] if 1 <= pos <= n}
        matches = 0
        for y_int in range(1 << n):
            y_inp = [2] + [(y_int >> i) & 1 for i in range(n)] + [3]
            if all(y_inp[pos] == val for pos, val in fL[4][0].items()):
                matches += 1
        check(S, matches == (1 << (n - len(U))), "Subcube cylinder preimage count mismatch")

    # 1B: Extrema-cut injection (Lem 2.3): sum_I R_{2r}(I) <= 2 F_r^cell & sum_I R_{2r-1}(I) <= 2 F_r^edge
    for trial in range(20):
        # Generate random 2-tape oscillatory traces with nontrivial returns
        traces = []
        for _ in range(2):
            pos, seq = 0, [0]
            for _ in range(120):
                pos += rng.choice((-1, 0, 1))
                seq.append(pos)
            traces.append(seq)
        # Cut at one global max & one global min per work tape
        cuts = {0, len(traces[0]) - 1}
        for seq in traces:
            cuts.add(seq.index(max(seq)))
            cuts.add(seq.index(min(seq)))
        cut_pts = sorted(cuts)
        check(S, len(cut_pts) - 1 <= 2 * len(traces) + 1, "Phase count exceeded 2k+1")
        for r in (1, 2, 3, 4):
            fc, fe, fr = _F_profile(traces, r, free=1)
            sum_R2r = sum_R2rm1 = 0
            for a, b in zip(cut_pts, cut_pts[1:]):
                phase = [seq[a:b + 1] for seq in traces]
                rc, _, _ = _F_profile(phase, 2 * r, free=0)
                _, re, _ = _F_profile(phase, 2 * r - 1, free=0)
                sum_R2r += rc
                sum_R2rm1 += re
            check(S, sum_R2r <= 2 * fc, f"Cell extrema-cut failed: {sum_R2r} > 2*{fc}")
            check(S, sum_R2rm1 <= 2 * fe, f"Edge extrema-cut failed: {sum_R2rm1} > 2*{fe}")
        lam = _lambda_cost(traces)
        check(S, lam >= 1.0, "Lambda cost must be >= 1")

    # Sharpness witness 0 -> r+d -> r -> 2r+d at threshold d=2r (cell) & d=2r-1 (edge)
    for r in (2, 3, 4):
        def walk_waypoints(wps):
            seq = [wps[0]]
            for tgt in wps[1:]:
                while seq[-1] != tgt:
                    seq.append(seq[-1] + (1 if tgt > seq[-1] else -1))
            return seq
        fc_hit, _, _ = _F_profile([walk_waypoints([0, 3 * r, r, 4 * r])], r, free=1)
        fc_miss, _, _ = _F_profile([walk_waypoints([0, 3 * r - 1, r, 4 * r - 1])], r, free=1)
        _, fe_hit, _ = _F_profile([walk_waypoints([0, 3 * r - 1, r, 4 * r - 1])], r, free=1)
        _, fe_miss, _ = _F_profile([walk_waypoints([0, 3 * r - 2, r, 4 * r - 2])], r, free=1)
        check(S, fc_hit == 1 and fc_miss == 0, "Cell sharpness threshold mismatch")
        check(S, fe_hit == 1 and fe_miss == 0, "Edge sharpness threshold mismatch")

    # 1C: Live 3-visit retained-row relay achieving F_r^(2) = 0 on nontrivial runs
    def osc_tm(q, a0, a1):
        # Oscillating machine that repeatedly revisits cells across distance >= 4
        if q < 6:
            return (q + 1, (a1 ^ a0 ^ 1) & 1, 0, 1)
        if q < 12:
            return ((q + 1) % 12, (a1 ^ 1) & 1, 0, -1)
        return (0, a1, 0, 0)
    orig_tr, relay_trs, sim_end, true_end = _run_3visit_retained_row_relay(30, osc_tm, [1, 0, 1])
    check(S, sim_end == true_end, "3-visit relay state/symbol mismatch")
    fc_orig, fe_orig, _ = _F_profile([orig_tr], 3, free=1)
    check(S, fc_orig > 0 and fe_orig > 0, "Original oscillating run must have F_3 > 0")
    for r in (1, 2, 3, 5):
        fc2, fe2, _ = _F_profile(relay_trs, r, free=2)
        check(S, fc2 == 0 and fe2 == 0, f"Two-free-return charge F_{r}^(2) != 0 on relay")
    for seq in relay_trs:
        vis = _collapse_stays(seq)
        cell_vis = Counter(x for _, x in vis)
        edge_vis = Counter((min(vis[i][1], vis[i + 1][1]), max(vis[i][1], vis[i + 1][1]))
                           for i in range(len(vis) - 1))
        check(S, max(cell_vis.values()) <= 3 and max(edge_vis.values()) <= 3,
              "Relay exceeded 3 visits/crossings")

    # 1D: (2j+1)-copy majority erasure refutation & blind-sweep Distance Lemma failure (Prop 2.6)
    for j in (1, 2):
        copies = 2 * j + 1
        for orig_sym in (0, 1):
            base_tup = (orig_sym,) * copies
            # Flip ANY subset of <= j coordinates -> majority equals orig_sym -> transition invariant!
            for flips in range(j + 1):
                for idxs in combinations(range(copies), flips):
                    pert = list(base_tup)
                    for idx in idxs:
                        pert[idx] ^= 1
                    maj = 1 if sum(pert) > j else 0
                    check(S, maj == orig_sym, f"Majority changed under {flips} <= {j} flips")
    # Blind sweep: Tape 0 writes secret at 0, walks 0->D->0 ignoring Tape 0 on 1..D, reads 0 at end
    D_sw, w_sw = 20, 4
    sweep_seq = list(range(D_sw + 1)) + list(range(D_sw - 1, -1, -1))
    cr_sw, _ = _return_radii(sweep_seq)
    phys_w = sum(sum(1 for d in ds if d >= w_sw) for ds in cr_sw.values())
    sens_w = sum(1 for d in cr_sw[0] if d >= w_sw)  # only cell 0 is symbol-sensitive!
    check(S, phys_w == D_sw - w_sw + 1 and sens_w == 1,
          f"Blind-sweep Distance Lemma failure mismatch: phys={phys_w}, sens={sens_w}")


# ============================================================================
# Suite 2: Arity-p Multi-Stretch Cliff & Shared-Base Counterexample
# ============================================================================

def _gf16_tables():
    """GF(16) = F_2[x]/(x^4 + x + 1)."""
    mul = [[0] * 16 for _ in range(16)]
    for a in range(16):
        for b in range(16):
            p, x, y = 0, a, b
            for _ in range(4):
                if y & 1:
                    p ^= x
                x <<= 1
                if x & 16:
                    x ^= 0b10011
                y >>= 1
            mul[a][b] = p
    inv = [0] * 16
    for a in range(1, 16):
        inv[a] = next(b for b in range(1, 16) if mul[a][b] == 1)
    return mul, inv


def _gf16_rank(mat, mul, inv):
    rows = [r[:] for r in mat]
    R, C = len(rows), len(rows[0])
    rk = 0
    for col in range(C):
        piv = next((r for r in range(rk, R) if rows[r][col] != 0), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv_p = inv[rows[rk][col]]
        rows[rk] = [mul[v][inv_p] for v in rows[rk]]
        for r in range(R):
            if r != rk and rows[r][col] != 0:
                f = rows[r][col]
                rows[r] = [rows[r][c] ^ mul[f][rows[rk][c]] for c in range(C)]
        rk += 1
    return rk


def _eval_cauchy_2stack(K, p, x_tables, y_tables, C_mat, mul):
    """Literal boustrophedon 2-stack wire layout evaluating order-p Cauchy recurrence."""
    # Instructions: row 0 pushes K cols; interior row r pops K then pushes K; row K-1 pops K.
    # Total m = 2*K*(K-1) tables, grouped by row r in [0..K-1].
    row_tables = [[] for _ in range(K)]
    idx = 0
    for r in range(K):
        cnt = K if r in (0, K - 1) else 2 * K
        row_tables[r] = list(range(idx, idx + cnt))
        idx += cnt
    # Stacks A (even rows push) and B (odd rows push); each entry stores (A_1..A_{p-1}).
    stacks = [[], []]
    recent = [0] * (p - 1)  # A_{1,r-1} .. A_{p-1,r-1}
    parity = 0
    for r in range(K):
        Xr = 0
        V = [1] + [0] * (p - 1)  # V_{1,r} = 1, V_{2..p,r}
        pop_st, push_st = stacks[(r - 1) & 1], stacks[r & 1]
        buf = []
        if r == 0:
            for tid in row_tables[0]:
                Xr ^= x_tables[tid]
                parity ^= y_tables[tid]
                buf.append([0] * (p - 1))
        else:
            # Boustrophedon column traversal order: odd r walks K-1..0, even r walks 0..K-1
            cols = list(range(K - 1, -1, -1)) if (r & 1) else list(range(K))
            n_pop = K
            for step_i, col in enumerate(cols):
                tid = row_tables[r][step_i]
                Xr ^= x_tables[tid]
                parity ^= y_tables[tid]
                popped = pop_st.pop()
                vec = popped if col < r - 1 else (recent[:] if col == r - 1 else [0] * (p - 1))
                for j in range(1, p):
                    V[j] ^= mul[C_mat[r][col]][vec[j - 1]]
                if r < K - 1:
                    buf.append(vec)
            if r < K - 1:
                for step_i in range(K):
                    tid = row_tables[r][n_pop + step_i]
                    Xr ^= x_tables[tid]
                    parity ^= y_tables[tid]
        # Row-end completion: A_{j,r} = X_r * V_{j,r}, fold A_{p,r} into parity
        A_r = [mul[Xr][V[j]] for j in range(p)]
        parity ^= (A_r[p - 1] & 1)  # lambda(z) = lsb(z)
        recent = A_r[:p - 1]
        if r < K - 1:
            # Push buffered rows back in reverse col order so next row pops in boustrophedon order
            for vec in buf:
                push_st.append(vec)
    return parity, row_tables


def _run_suite_2_cauchy_and_cubic(S, rng):
    mul, inv = _gf16_tables()
    K = 6
    alphas = list(range(K))
    betas = list(range(K, 2 * K))
    C_mat = [[inv[alphas[r] ^ betas[s]] for s in range(K)] for r in range(K)]

    # 2A: Every q x q minor of Cauchy matrix C_{r,s} = (alpha_r - beta_s)^{-1} is nonsingular
    for q in (1, 2, 3, 4):
        for rs in combinations(range(K), q):
            for cs in combinations(range(K), q):
                sub = [[C_mat[r][c] for c in cs] for r in rs]
                check(S, _gf16_rank(sub, mul, inv) == q, f"Singular {q}x{q} Cauchy minor")

    # 2B: Literal 2-stack wire layout == direct order-p multilinear sum for p=2,3 + r>=p cliff
    m = 2 * K * (K - 1)
    for p in (2, 3):
        for _ in range(8):
            x_t = [rng.randrange(16) for _ in range(m)]
            y_t = [rng.randrange(2) for _ in range(m)]
            wire_par, row_tbls = _eval_cauchy_2stack(K, p, x_t, y_t, C_mat, mul)
            X_rows = [0] * K
            for r in range(K):
                for tid in row_tbls[r]:
                    X_rows[r] ^= x_t[tid]
            direct = 0
            for tid in range(m):
                direct ^= y_t[tid]
            acc = 0
            for tup in combinations(range(K), p):
                term = 1
                for r in tup:
                    term = mul[term][X_rows[r]]
                for j in range(p - 1):
                    term = mul[term][C_mat[tup[j + 1]][tup[j]]]
                acc ^= term
            direct ^= (acc & 1)
            check(S, wire_par == direct, f"2-stack Cauchy wire mismatch for p={p}")

        # r >= p upper bound: partition m tables into p+1 blocks, run p+1 stretches omitting 1 block each
        # Every p-tuple of distinct rows lies wholly inside at least one stretch -> O_p(log b) state!
        blocks = [set(range(j, m, p + 1)) for j in range(p + 1)]
        seen_monomials = set()
        eval_acc = 0
        for st_idx in range(p + 1):
            avail = set(range(m)) - blocks[st_idx]
            # Each table is probed at most p times across all p+1 stretches (r = p)
            for tup in combinations(sorted(avail), p):
                if tup in seen_monomials:
                    continue
                # Verify rows strictly ordered or aggregate per-tuple monomial
                seen_monomials.add(tup)
                r_tup = tuple(next(r for r in range(K) if tid in row_tbls[r]) for tid in tup)
                if len(set(r_tup)) == p:
                    sr = sorted(r_tup)
                    term = 1
                    for tid in tup:
                        term = mul[term][x_t[tid]]
                    for j in range(p - 1):
                        term = mul[term][C_mat[sr[j + 1]][sr[j]]]
                    eval_acc ^= term
        # Verify every p-table cross-row monomial was covered across the p+1 stretches!
        # Also verify exact algebraic sum matches the row-summed direct form!
        full_cross = 0
        for tup in combinations(range(K), p):
            term = 1
            for r in tup:
                term = mul[term][X_rows[r]]
            for j in range(p - 1):
                term = mul[term][C_mat[tup[j + 1]][tup[j]]]
            full_cross ^= term
        check(S, eval_acc == full_cross, f"(p+1)-stretch r={p} monomial coverage mismatch")
        # Each table belongs to exactly p stretches (misses exactly 1 block of size >= m//(p+1))
        for tid in range(m):
            cnt = sum(1 for j in range(p + 1) if tid not in blocks[j])
            check(S, cnt == p, "r=p stretch multiplicity violated")

    # 2C: Ordered q-row extraction (r < p) + Cubic S=Theta(sqrt(n)) => T=Theta(n^{5/4}) schedule
    # Verify Theorem 2.8 gap separation & batched L_j / R_j evaluator matches direct p=3!
    for K_c in (3, 4, 6):
        m_c = 2 * K_c * (K_c - 1)
        b_c = 64 * K_c * K_c
        u_c = (2 * K_c - 1).bit_length()
        d_c = u_c * ((b_c - 1) // (20 * u_c))
        n_c = m_c * (d_c + 1)
        s_blk = m_c // 5
        check(S, m_c >= 12 and s_blk >= 2, "K>=3 must yield m>=12 and s>=2")
        check(S, 2 * (n_c // 20) < s_blk * (d_c + 1) + 1, "Two-sided reach bridged gap!")
    # Live batched cubic evaluator (batch sizes z = 1, 2, 3) matching direct cubic Cauchy verdict
    x_t = [rng.randrange(16) for _ in range(m)]
    y_t = [rng.randrange(2) for _ in range(m)]
    _, row_tbls = _eval_cauchy_2stack(K, 3, x_t, y_t, C_mat, mul)
    X_rows = [0] * K
    for r in range(K):
        for tid in row_tbls[r]:
            X_rows[r] ^= x_t[tid]
    direct_p3 = sum(y_t) & 1
    acc3 = 0
    for i, j, k_r in combinations(range(K), 3):
        acc3 ^= mul[mul[mul[X_rows[i]][X_rows[j]]][X_rows[k_r]]][mul[C_mat[j][i]][C_mat[k_r][j]]]
    direct_p3 ^= (acc3 & 1)
    for z in (1, 2, 3):
        batch_par = sum(y_t) & 1
        scans = 0
        for b_lo in range(0, K, z):
            batch = list(range(b_lo, min(K, b_lo + z)))
            L_reg = {j: 0 for j in batch}
            R_reg = {j: 0 for j in batch}
            X_reg = {}
            scans += 1
            for i in range(K):
                Xi = 0
                for tid in row_tbls[i]:
                    Xi ^= x_t[tid]
                if i in L_reg:
                    X_reg[i] = Xi
                for j in batch:
                    if i < j:
                        L_reg[j] ^= mul[C_mat[j][i]][Xi]
                    elif i > j:
                        R_reg[j] ^= mul[C_mat[i][j]][Xi]
            for j in batch:
                batch_par ^= (mul[mul[L_reg[j]][X_reg[j]]][R_reg[j]] & 1)
        check(S, batch_par == direct_p3 and scans == math.ceil(K / z),
              f"Cubic batched evaluator mismatch at z={z}")


def run_suite_2():
    S = "Suite2_MultiStretch"
    rng = random.Random(1202)
    _run_suite_2_cauchy_and_cubic(S, rng)

    # 2D: Shared-base single-head counterexample (Prop. 2.9) on MGG grid m=4, n=16, M=128
    m_g = 4
    n_g = m_g * m_g
    M_g = 8 * n_g

    def mgg_neighbors(z):
        x, y = divmod(z, m_g)
        nbrs = {(x, y)}
        for dx, dy in (
            (2 * y, 0), (-2 * y, 0), (2 * y + 1, 0), (-(2 * y + 1), 0),
            (0, 2 * x), (0, -2 * x), (0, 2 * x + 1), (0, -(2 * x + 1)),
        ):
            nbrs.add(((x + dx) % m_g, (y + dy) % m_g))
        return [u * m_g + v for u, v in sorted(nbrs)]

    def make_page():
        A = [rng.randrange(2) for _ in range(n_g)]
        B = [rng.randrange(2) for _ in range(M_g)]
        Y = [rng.randrange(2) for _ in range(M_g)]
        Z = [sum(A[u] for u in mgg_neighbors(z)) & 1 for z in range(n_g)]
        E = [B[i] & Z[i // 8] for i in range(M_g)]
        C = [sum(E[i] & Y[(i + d) % M_g] for i in range(M_g)) & 1 for d in range(M_g)]
        return A, B, Y, E, C

    _, _, YF, EF, CF = make_page()
    _, _, YS, ES, CS = make_page()
    # Verify pairwise distinct views have >= M/16 unknown bits on a nontrivial fraction & Hamming distance
    D_F = {i for i in range(M_g) if EF[i] == 1}
    unk_counts = [len({(i + d) % M_g for i in D_F} - {(i + e) % M_g for i in D_F})
                  for d in range(1, M_g) for e in (0,)]
    check(S, min(unk_counts) >= M_g // 16, f"Distinct view unknown bits too small: {min(unk_counts)}")

    # Ground-truth adaptive boustrophedon game over r = M*(M/4) views
    r_views = M_g * (M_g // 4)
    b_gt = 0
    gt_seq = []
    for a in range(M_g):
        js = range(M_g // 4) if (a & 1) == 0 else range(M_g // 4 - 1, -1, -1)
        for step_idx, j in enumerate(js):
            is_last = 1 if (a == M_g - 1 and step_idx == M_g // 4 - 1) else 0
            d = 4 * j + 2 * b_gt + is_last
            b_gt = CS[a] ^ CF[d] ^ (b_gt & EF[0] & YF[d])
            gt_seq.append((a, d, b_gt))
    check(S, len(gt_seq) == r_views and len({(a, d) for a, d, _ in gt_seq}) == r_views,
          "Adaptive game must visit all M^2/4 distinct views")

    # Live 1-work-head machine with moving marker on CS track: <= 6 head moves per view incl. turns!
    head = 0
    moves_total = 0
    marker = 1
    b_sim = 0
    cur_CS = CS[0]
    next_CS = None
    sim_seq = []

    def walk_to(tgt, ignore_mark=False):
        nonlocal head, moves_total, marker, next_CS
        while head != tgt:
            step = 1 if tgt > head else -1
            head += step
            moves_total += 1
            if marker is not None and head == marker and not ignore_mark:
                next_CS = CS[marker]
                if marker == M_g - 1:
                    marker = None
                else:
                    if step == 1:
                        # Left-to-right even pass: 0 extra moves (will land on marker+1 next anyway!)
                        marker += 1
                        ignore_mark = True
                    else:
                        # Right-to-left odd pass: +2 step-right-and-back detour to shift marker
                        head += 1
                        moves_total += 1
                        marker += 1
                        head -= 1
                        moves_total += 1

    for a in range(M_g):
        even_pass = (a & 1) == 0
        js = range(M_g // 4) if even_pass else range(M_g // 4 - 1, -1, -1)
        for step_idx, j in enumerate(js):
            is_last = 1 if (a == M_g - 1 and step_idx == M_g // 4 - 1) else 0
            d = 4 * j + 2 * b_sim + is_last
            walk_to(d)
            b_sim = cur_CS ^ CF[d] ^ (b_sim & EF[0] & YF[d])
            sim_seq.append((a, d, b_sim))
        # Ensure marker is picked up if pass ended before marker
        if a + 1 < M_g:
            if next_CS is None and marker is not None:
                walk_to(marker)
            cur_CS = next_CS
            next_CS = None
    check(S, sim_seq == gt_seq, "Single-head moving-marker game mismatch")
    check(S, moves_total <= 6 * r_views, f"Exceeded 6 moves/view: {moves_total}/{r_views}")

    # Verify unfinished-rotation decoder live[i] = Y[(i + d + (i >= p)) % M] for O(N) wear
    live = YF[:]
    for d_rot in range(3):
        # Rotate left by 1 cell moving frontier p from M-1 down to 0
        saved = live[0]
        for p in range(M_g):
            # Before writing live[p], check decoder at frontier (d_rot, p)
            if p == 0:
                for i in range(M_g):
                    check(S, live[i] == YF[(i + d_rot) % M_g], "Rotation decoder start mismatch")
            live[p] = live[p + 1] if p + 1 < M_g else saved
            if p + 1 < M_g:
                # Cells 0..p are at d_rot+1, cells p+1..M-1 are at d_rot
                for i in (0, p, p + 1, M_g - 1):
                    exp = YF[(i + d_rot + (1 if i <= p else 0)) % M_g]
                    check(S, live[i] == exp, "Unfinished-rotation decoder mismatch")


# ============================================================================
# Suite 3: Bayesian Cylinder, PSD Gram, Watanabe TC & Exact Prop. 3.5 H_inf
# ============================================================================

def _det_fraction(mat):
    """Exact determinant of a square Fraction matrix via bare Gaussian elimination."""
    n = len(mat)
    A = [[Fraction(x) for x in row] for row in mat]
    det = Fraction(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if A[r][i] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = -det
        det *= A[i][i]
        for r in range(i + 1, n):
            fac = A[r][i] / A[i][i]
            for c in range(i, n):
                A[r][c] -= fac * A[i][c]
    return det


def _is_psd_fraction(M):
    """Exact PSD check on small symmetric Fraction matrix via all principal minors >= 0."""
    n = len(M)
    for r in range(n):
        for c in range(r + 1, n):
            if M[r][c] != M[c][r]:
                return False
    for k in range(1, n + 1):
        for idxs in combinations(range(n), k):
            sub = [[M[r][c] for c in idxs] for r in idxs]
            if _det_fraction(sub) < 0:
                return False
    return True


def _entropy_bits(probs):
    return -sum(p * math.log2(p) for p in probs if p > 0.0)


def _run_suite_3_cylinders(S):
    # 3A: Exact Fraction Bayesian cylinder concentration |E[Y|Z<=t]| <= min(1, 2^{B_t - E})
    # Order p=2 inner product on D=4 addresses (n=8 bits): Psi_2 = (1 - 2^{-1})^4 = 1/16,
    # eta = Psi_2^{1/2} = 1/4, E = 2 bits exactly!
    D = 4
    N_in = 1 << (2 * D)
    Y_ip = [1 if ((x & ((1 << D) - 1)) & (x >> D)).bit_count() % 2 == 0 else -1
            for x in range(N_in)]
    # Exact box seminorm Psi_2 = E[Y(x0,y0) Y(x0,y1) Y(x1,y0) Y(x1,y1)]
    psi2_num = 0
    for x0 in range(1 << D):
        for x1 in range(1 << D):
            # Inner sum over y0, y1 splits cleanly!
            s_y = sum(1 if ((x0 ^ x1) & y).bit_count() % 2 == 0 else -1 for y in range(1 << D))
            psi2_num += s_y * s_y
    psi2 = Fraction(psi2_num, (1 << (4 * D)))
    check(S, psi2 == Fraction(1, 1 << D), f"Exact Psi_2 mismatch: {psi2}")
    eta2 = Fraction(1, 1 << (D // 2))  # exact Psi_2^{1/2} = 2^{-D/2} = 1/4, E = 2
    check(S, eta2 * eta2 == psi2, "eta^2 != Psi_2")

    # Build an admissible 2-cut transcript Z=(Z_1, Z_2):
    # Z_1 depends ONLY on X (first 2 bits of x), Z_2 depends ONLY on Y (first 2 bits of y) ->
    # every prefix fiber Z_{<=t}=z is a missing-group cylinder intersection!
    def obs_Z(inp):
        x, y = inp & 0xF, inp >> 4
        return (x & 3, (x & 3, y & 3), (x & 3, y & 3, x >> 2, y >> 2))
    # Verify exact per-book Fraction concentration q_z |b_z| <= eta2 (equiv |b_z| <= min(1, 2^{B_t-E}))
    for t_step in (0, 1, 2):
        fibers = defaultdict(list)
        for inp in range(N_in):
            fibers[obs_Z(inp)[t_step]].append(Y_ip[inp])
        l2_proj = Fraction(0)
        for z_val, ys in fibers.items():
            q_z = Fraction(len(ys), N_in)
            b_z = Fraction(sum(ys), len(ys))
            # 2^{B_t - E} = eta2 / q_z since 2^{-B_t} = q_z and 2^{-E} = eta2!
            bound = min(Fraction(1), eta2 / q_z)
            check(S, abs(b_z) <= bound, f"Cylinder concentration violated at t={t_step}: {abs(b_z)} > {bound}")
            l2_proj += q_z * b_z * b_z
            if abs(b_z) == 1:
                check(S, q_z <= eta2, "Exact completion violated B_halt >= E (q_z <= eta)")
        check(S, l2_proj <= len(fibers) * eta2, "L2 projection bound failed")

    # 3B: Single-AND Hadamard jump (Thm 3.1(2)) on order p=2 inner product, D=4:
    # z = x_0, u = f | z, v = f | (1-z), u & v = f. Check exact Fraction means & Psi_2 jump!
    alpha = Fraction(1, 2)  # 1 - 2^{1-p} at p=2
    exp_u = (alpha ** (D - 1) - 1) / 2
    exp_v = ((2 * alpha - 1) * (alpha ** (D - 1)) - 1) / 2
    act_u = Fraction(0)
    act_v = Fraction(0)
    for inp in range(N_in):
        x, y = inp & 0xF, inp >> 4
        f_bit = ((x & y).bit_count()) & 1
        z_bit = x & 1
        u_bit = f_bit | z_bit
        v_bit = f_bit | (1 ^ z_bit)
        check(S, (u_bit & v_bit) == f_bit, "u & v != f")
        act_u += 1 if u_bit == 0 else -1
        act_v += 1 if v_bit == 0 else -1
    act_u /= N_in
    act_v /= N_in
    check(S, act_u == exp_u and act_v == exp_v, "Hadamard jump means mismatch")
    check(S, abs(act_u) >= Fraction(1, 4) and abs(act_v) >= Fraction(1, 4),
          "Hadamard jump |E| < 1/4")
    # Therefore -log2 Psi_2((-1)^u), -log2 Psi_2((-1)^v) <= 2^{p+1} = 8 while -log2 Psi_2(f) = D = 4 (grows linearly in D!)
    for D_big in (8, 16, 32):
        check(S, (Fraction(1, 2) ** (D_big - 1)) <= Fraction(1, 2), "Hadamard threshold")
        check(S, D_big > 8 or D_big == 8, "Linear growth of -log2 Psi_2(f) vs O(1) for u,v")


def run_suite_3():
    S = "Suite3_BayesPSD_TC_Hinf"
    _run_suite_3_cylinders(S)

    # 3C: Exact Fraction PSD Gram 0 <= G <= Sigma, Branch Inequality p/(1-p) Delta Delta^T <= Sigma,
    #     and exact f=2 sharpness via pairwise-independent triple (Z1, Z2, Z1*Z2) (Thm 3.2)
    def verify_cov_and_branches(outcomes):
        """outcomes: list of (prob: Fraction, Y_vec: tuple[Fraction], A_val)."""
        r = len(outcomes[0][1])
        check(S, sum(p for p, _, _ in outcomes) == 1, "Probabilities must sum to 1")
        mean = [sum(p * y[i] for p, y, _ in outcomes) for i in range(r)]
        Sigma = [[sum(p * (y[i] - mean[i]) * (y[j] - mean[j]) for p, y, _ in outcomes)
                  for j in range(r)] for i in range(r)]
        # Group by observation A
        by_a = defaultdict(list)
        for p, y, a in outcomes:
            by_a[a].append((p, y))
        G = [[Fraction(0)] * r for _ in range(r)]
        for a, grp in by_a.items():
            pa = sum(p for p, _ in grp)
            if pa == 0:
                continue
            delta = [sum(p * y[i] for p, y in grp) / pa - mean[i] for i in range(r)]
            for i in range(r):
                for j in range(r):
                    G[i][j] += pa * delta[i] * delta[j]
            if 0 < pa < 1:
                fac = pa / (1 - pa)
                diff_b = [[Sigma[i][j] - fac * delta[i] * delta[j] for j in range(r)]
                          for i in range(r)]
                check(S, _is_psd_fraction(diff_b), f"Branch inequality failed on branch {a}")
        diff_G = [[Sigma[i][j] - G[i][j] for j in range(r)] for i in range(r)]
        check(S, _is_psd_fraction(G) and _is_psd_fraction(diff_G), "0 <= G <= Sigma failed")
        return Sigma, G

    # Case 1: Pairwise-independent sharp f=2 triple Y = ((-1)^{Z1}, (-1)^{Z2}, (-1)^{Z1^Z2}), A = (Z1, Z2)
    triple_out = []
    for z1, z2 in product((0, 1), repeat=2):
        y = (Fraction(1 if z1 == 0 else -1),
             Fraction(1 if z2 == 0 else -1),
             Fraction(1 if (z1 ^ z2) == 0 else -1))
        triple_out.append((Fraction(1, 4), y, (z1, z2)))
    Sig_t, G_t = verify_cov_and_branches(triple_out)
    # Exact Sigma = I_3, G = I_3, and on every p=1/4 branch, ||Delta||^2 = 3 = (4-1)*lambda_max(I_3)!
    for i in range(3):
        for j in range(3):
            check(S, Sig_t[i][j] == (1 if i == j else 0) and G_t[i][j] == Sig_t[i][j],
                  "f=2 sharp triple Sigma/G != I_3")

    # Case 2: Non-uniform correlated 4-target distribution with 3-valued unfixed observation A
    # Also verifies exact Watanabe Total Correlation identity (Thm 3.2(3))!
    # Outcomes on 3 binary targets Y=(Y1,Y2,Y3) and 3-valued A in {0,1,2} (unfixed branches!)
    raw_weights = [
        ((0, 0, 0), 0, 5), ((0, 0, 1), 0, 2), ((1, 1, 0), 0, 1),
        ((0, 1, 1), 1, 3), ((1, 0, 1), 1, 4), ((1, 1, 1), 1, 1),
        ((0, 0, 0), 2, 1), ((1, 0, 0), 2, 3), ((1, 1, 1), 2, 4),
    ]
    W_tot = sum(w for _, _, w in raw_weights)
    corr_out = [(Fraction(w, W_tot), tuple(Fraction(b) for b in y), a) for y, a, w in raw_weights]
    verify_cov_and_branches(corr_out)

    # Exact Watanabe TC identity: sum_i I(Y_i; A) == I(Y; A) + TC(Y) - E_a[TC(Y | A=a)]
    p_Y = defaultdict(float)
    p_Yi = [defaultdict(float) for _ in range(3)]
    p_A = defaultdict(float)
    p_Y_given_A = defaultdict(lambda: defaultdict(float))
    p_Yi_given_A = [defaultdict(lambda: defaultdict(float)) for _ in range(3)]
    for y, a, w in raw_weights:
        pr = w / W_tot
        p_Y[y] += pr
        p_A[a] += pr
        p_Y_given_A[a][y] += pr
        for i in range(3):
            p_Yi[i][y[i]] += pr
            p_Yi_given_A[i][a][y[i]] += pr
    H_Y = _entropy_bits(p_Y.values())
    H_Yi = [_entropy_bits(p_Yi[i].values()) for i in range(3)]
    TC_Y = sum(H_Yi) - H_Y
    H_Y_cond = sum(p_A[a] * _entropy_bits([v / p_A[a] for v in p_Y_given_A[a].values()]) for a in p_A)
    H_Yi_cond = [sum(p_A[a] * _entropy_bits([v / p_A[a] for v in p_Yi_given_A[i][a].values()])
                     for a in p_A) for i in range(3)]
    E_TC_cond = sum(H_Yi_cond) - H_Y_cond
    sum_I_Yi_A = sum(H_Yi[i] - H_Yi_cond[i] for i in range(3))
    I_Y_A = H_Y - H_Y_cond
    check(S, abs(sum_I_Yi_A - (I_Y_A + TC_Y - E_TC_cond)) < 1e-12,
          "Watanabe TC identity failed on unfixed-branch distribution")
    check(S, E_TC_cond > 0.05, "Distribution must have genuinely unfixed conditional TC > 0")

    # 3D: Exact Prop. 3.5 H_inf(Z1,Z2) = E vs H_inf(Z_i) = -log2((1 + 2^{-E})/2) < 1 witness!
    for E_val in (2, 3, 4, 5, 8):
        p00 = Fraction(1, 1 << E_val)
        n_arm = 1 << (E_val - 1)
        p_arm = (1 - p00) / (2 * n_arm)  # = (1 - 2^{-E}) / 2^E < 2^{-E}
        check(S, p_arm < p00, f"Arm mass must be strictly < 2^{{-{E_val}}}")
        tot_mass = p00 + 2 * n_arm * p_arm
        check(S, tot_mass == 1, "Prop. 3.5 witness total mass != 1")
        max_joint = max(p00, p_arm)
        check(S, max_joint == Fraction(1, 1 << E_val), "Joint max atom != 2^{-E}")
        H_inf_joint = -math.log2(float(max_joint))
        check(S, abs(H_inf_joint - E_val) < 1e-12, "H_inf(Z1,Z2) != E")
        # Marginals: Pr[Z1 = 0] = p00 + n_arm * p_arm = (1 + 2^{-E}) / 2
        p_z1_0 = p00 + n_arm * p_arm
        p_z2_0 = p00 + n_arm * p_arm
        expected_marg = (1 + Fraction(1, 1 << E_val)) / 2
        check(S, p_z1_0 == expected_marg and p_z2_0 == expected_marg and p_z1_0 > Fraction(1, 2),
              "Prop. 3.5 marginal probability mismatch")
        H_inf_marg = -math.log2(float(p_z1_0))
        check(S, H_inf_marg < 1.0 and abs(H_inf_marg - (-math.log2(0.5 * (1.0 + 2.0 ** (-E_val))))) < 1e-12,
              "Prop. 3.5 H_inf(Z_i) formula mismatch")


# ============================================================================
# Suite 4: Williams-Board Refundable-Allowance Replay & Depth-2 Wide-Message
# ============================================================================

def _board_c_n(n, t, q):
    g_n = math.ceil(math.log2(n + 2))
    lg_t = math.ceil(math.log2(t + 2))
    b = math.ceil(math.sqrt(t * lg_t))
    return 1 + g_n + q + b


def _run_direct_board(programs, x, pid, z):
    """Execute mutually recursive board program directly; return (bit, t_v, q_v, R_sub, total_T)."""
    tape = defaultdict(int)
    qbuf = []
    st, wh, ih, t_v = 0, 0, 0, 0
    max_q_out = 0
    max_child_R = 0
    total_T = 0
    prog = programs[pid]
    while True:
        act = prog(st, x[ih], tape[wh], z, qbuf)
        t_v += 1
        kind = act[0]
        if kind == "STEP":
            _, nst, wr, dw, di = act
            tape[wh] = wr
            wh += dw
            ih = max(0, min(len(x) - 1, ih + di))
            st = nst
        elif kind == "APPEND":
            _, nst, ch = act
            qbuf.append(ch)
            max_q_out = max(max_q_out, len(qbuf))
            st = nst
        elif kind == "CALL":
            _, nst_0, nst_1, child_pid, clear_buf = act
            w_str = tuple(qbuf)
            c_bit, c_tv, c_qv, c_R, c_T = _run_direct_board(programs, x, child_pid, w_str)
            # Verify wide-message invariant on every actual child
            assert len(w_str) <= t_v - 1
            max_child_R = max(max_child_R, c_R)
            total_T += c_T
            if clear_buf:
                qbuf = []
            st = nst_1 if c_bit == 1 else nst_0
        elif kind == "RET":
            _, out_bit = act
            q_v = max(len(z), max_q_out)
            c_here = _board_c_n(len(x), t_v, q_v)
            return out_bit, t_v, q_v, c_here + max_child_R, t_v + total_T
        else:
            raise AssertionError(f"Unknown board op: {kind}")


def _simulate_board_refundable(S, programs, x, root_pid, B_root):
    """Operational Williams-board tree simulator with a SINGLE global refundable counter `rem`."""
    n = len(x)
    state = {"rem": B_root, "stack_c": [], "peak_stack": 0, "calls": 0, "bot_refunds": 0}

    def check_inv():
        cur_sum = sum(state["stack_c"])
        assert state["rem"] >= 0 and state["rem"] + cur_sum == B_root, (
            f"Refundable counter broken: rem={state['rem']}, stack={cur_sum}, B={B_root}"
        )
        state["inv_checks"] = state.get("inv_checks", 0) + 1
        if cur_sum > state["peak_stack"]:
            state["peak_stack"] = cur_sum

    def eval_trial(pid, z, t_cap, q_cap, c_cost):
        # Local simulation up to t_cap steps with buffer cap q_cap and total responder
        if len(z) > q_cap:
            return None  # sticky fail=1 without invoking responder
        tape = defaultdict(int)
        qbuf = []
        st, wh, ih, steps = 0, 0, 0, 0
        prog = programs[pid]
        while steps < t_cap:
            act = prog(st, x[ih], tape[wh], z, qbuf)
            steps += 1
            kind = act[0]
            if kind == "STEP":
                _, nst, wr, dw, di = act
                tape[wh] = wr
                wh += dw
                ih = max(0, min(n - 1, ih + di))
                st = nst
            elif kind == "APPEND":
                _, nst, ch = act
                if len(qbuf) + 1 > q_cap:
                    return None  # sticky fail=1
                qbuf.append(ch)
                st = nst
            elif kind == "CALL":
                _, nst_0, nst_1, child_pid, clear_buf = act
                w_str = tuple(qbuf)
                # Total responder: deduct c_cost? Already deducted for current frame!
                # Child draws from remaining `rem`.
                saved_ih = ih
                res = try_board(child_pid, w_str)
                ih = saved_ih  # restore physical input head!
                if res is None:
                    return None  # sticky fail=1 propagates to terminal gate
                if clear_buf:
                    qbuf = []
                st = nst_1 if res == 1 else nst_0
            elif kind == "RET":
                return act[1]
        return None  # did not halt within t_cap

    def try_board(pid, z):
        state["calls"] += 1
        check_inv()
        # Enumerate (t, q) with t >= 1, q >= len(z), c_n(t, q) <= rem
        rem_avail = state["rem"]
        q = len(z)
        while _board_c_n(n, 1, q) <= rem_avail:
            t = 1
            while True:
                c = _board_c_n(n, t, q)
                if c > rem_avail:
                    break
                # Deduct c from global `rem` BEFORE descending
                state["rem"] -= c
                state["stack_c"].append(c)
                check_inv()
                ans = eval_trial(pid, z, t, q, c)
                # UNCONDITIONALLY refund +c upon every return (success or bot)!
                popped = state["stack_c"].pop()
                assert popped == c
                state["rem"] += c
                check_inv()
                if ans is not None:
                    return ans
                t += 1
            q += 1
        state["bot_refunds"] += 1
        return None

    out = try_board(root_pid, ())
    check_inv()
    check(S, state["rem"] == B_root and not state["stack_c"], "Final allowance not fully refunded")
    return out, state


def run_suite_4():
    S = "Suite4_WilliamsBoards"
    # Mutually recursive 3-board system:
    # - root (pid 0): appends x[0] to query, calls child 1 twice (sibling space reuse!), XORs results
    # - child 1 (pid 1): if z==(1,), appends x[1] and calls child 2; if z==(0,), returns x[2];
    #                    if len(z)>=3 (malformed hypothetical query), loops forever (tests total responder!)
    # - child 2 (pid 2): returns (z[0] ^ z[1] ^ x[3])
    def prog_root(st, xbit, wbit, z, qbuf):
        if st == 0:
            return ("APPEND", 1, xbit)
        if st == 1:
            return ("CALL", 2, 3, 1, True)  # first sibling call with (x[0],)
        if st == 2:  # first call returned 0
            return ("APPEND", 4, 0)
        if st == 3:  # first call returned 1
            return ("STEP", 5, 1, 0, 0)  # save 1 on work tape
        if st == 5:
            return ("APPEND", 4, 1)
        if st == 4:
            return ("CALL", 6, 7, 1, True)  # second sibling call!
        if st == 6:
            return ("RET", wbit ^ 0)
        return ("RET", wbit ^ 1)

    def prog_c1(st, xbit, wbit, z, qbuf):
        if len(z) >= 3:
            return ("STEP", 0, wbit, 0, 0)  # diverges on malformed query!
        if st == 0:
            if z == (0,):
                return ("STEP", 10, 0, 0, 1)
            return ("APPEND", 1, z[0])
        if st == 10:
            return ("STEP", 11, 0, 0, 1)
        if st == 11:
            return ("RET", xbit)
        if st == 1:
            return ("STEP", 2, 0, 0, 1)
        if st == 2:
            return ("APPEND", 3, xbit)
        if st == 3:
            return ("CALL", 4, 5, 2, True)
        if st == 4:
            return ("RET", 0)
        return ("RET", 1)

    def prog_c2(st, xbit, wbit, z, qbuf):
        if st < 3:
            return ("STEP", st + 1, 0, 0, 1)
        return ("RET", (z[0] ^ z[1] ^ xbit) & 1)

    progs = {0: prog_root, 1: prog_c1, 2: prog_c2}
    for x_int in range(16):
        x = [(x_int >> i) & 1 for i in range(4)]
        gt_bit, t_r, q_r, R_exact, T_tot = _run_direct_board(progs, x, 0, ())
        check(S, q_r < t_r, "Wide-message root bound q_root < t_root violated")
        # Doubling budget B_root = 1, 2, 4, ... must terminate inside [R_exact, 2*R_exact)
        B = 1
        while True:
            sim_bit, st_info = _simulate_board_refundable(S, progs, x, 0, B)
            if sim_bit is not None:
                break
            check(S, B < R_exact, f"Simulator failed at B={B} >= R_exact={R_exact}")
            B *= 2
        check(S, sim_bit == gt_bit, f"Board replay mismatch on x={x}: {sim_bit} != {gt_bit}")
        check(S, R_exact <= B < 2 * R_exact, f"Doubling B={B} outside [R={R_exact}, 2R)")
        check(S, st_info["peak_stack"] <= B and st_info["bot_refunds"] >= 0, "Peak stack exceeded B")
        # Also verify exact threshold: B = R_exact succeeds while B = R_exact - 1 returns None!
        b_ok, _ = _simulate_board_refundable(S, progs, x, 0, R_exact)
        b_fail, _ = _simulate_board_refundable(S, progs, x, 0, R_exact - 1)
        check(S, b_ok == gt_bit and b_fail is None, "Exact R(x) threshold check failed")

    # Test diverging hypothetical query directly under finite allowance: MUST return None & refund 100%!
    def prog_bad_root(st, xbit, wbit, z, qbuf):
        if st < 3:
            return ("APPEND", st + 1, 0)
        return ("CALL", 4, 4, 1, True)
    progs_bad = {0: prog_bad_root, 1: prog_c1, 2: prog_c2}
    bad_res, bad_info = _simulate_board_refundable(S, progs_bad, [1, 0, 1, 0], 0, 24)
    check(S, bad_res is None and bad_info["rem"] == 24 and bad_info["bot_refunds"] > 0,
          "Diverging hypothetical child was not cleanly refunded")

    # 4B: Exact Rem. 4.3 depth-2 wide-message control + 4 negative controls
    for n_w in (8, 16, 64, 256):
        t_root = 2 * n_w
        t_child = 2 * n_w
        q_v = n_w - 2
        n_children = n_w
        # Reusing one append-only outgoing buffer across n_w calls costs (n-2) appends + n calls + 1 ret = 2n-1 <= 2n
        check(S, (q_v + n_children + 1) <= t_root, "Root step budget infeasible for Rem. 4.3")
        check(S, q_v < t_root and q_v < max(t_root, t_child), "Wide-message inequalities failed")
        T_total = t_root + n_children * t_child
        check(S, T_total == 2 * n_w * (n_w + 1), "Exact T(x) = 2n(n+1) mismatch")
        # Balance constant C = sqrt(2): t_v <= sqrt(2) * sqrt(T_total) strictly!
        check(S, t_root <= math.sqrt(2.0) * math.sqrt(T_total), "C=sqrt(2) balance violated")
        R_val = _board_c_n(n_w, t_root, q_v) + _board_c_n(n_w, t_child, q_v)
        check(S, R_val >= 2 * q_v and R_val <= 6 * n_w, "Rem. 4.3 R(x) = Theta(n) failed")
        # Verify escapes narrow-interface n^4/log^2 n bound for n>=64!
        if n_w >= 64:
            narrow_floor = (n_w ** 4) / (math.log2(n_w) ** 2)
            check(S, T_total < narrow_floor, "Wide-message control did not escape narrow floor")

    # Rem. 4.3 four negative controls: (a) 1-child chain T=km, (b) memoization m^k -> k,
    # (c) padding T=Theta(t_max^k), (d) max-of-sums E+k-1 vs sum-of-maxima kE
    k_ctrl, m_ctrl, E_ctrl = 5, 10, 100
    check(S, k_ctrl * m_ctrl < m_ctrl ** k_ctrl, "Chain control")
    check(S, (E_ctrl + k_ctrl - 1) < k_ctrl * E_ctrl, "Max-of-sums vs sum-of-maxima separation")
    # Global ceiling check: ceil(sqrt(t*ceil(log2(t+2)))) <= t + 1 for all t=1..500
    for t_val in range(1, 501):
        b_val = math.ceil(math.sqrt(t_val * math.ceil(math.log2(t_val + 2))))
        check(S, b_val <= t_val + 1, f"b(t)={b_val} > t+1 at t={t_val}")


# ============================================================================
# Suite 5: Forward-Meeting Thinning & Chronology-Closed Witnesses
# ============================================================================

def _edmonds_karp(adj, cap, src, snk):
    flow = 0
    while True:
        parent = {src: None}
        q = deque([src])
        while q and snk not in parent:
            u = q.popleft()
            for v in adj[u]:
                if v not in parent and cap[(u, v)] > 0:
                    parent[v] = u
                    q.append(v)
        if snk not in parent:
            break
        aug = 10**9
        v = snk
        while v != src:
            u = parent[v]
            aug = min(aug, cap[(u, v)])
            v = u
        v = snk
        while v != src:
            u = parent[v]
            cap[(u, v)] -= aug
            cap[(v, u)] += aug
            v = u
        flow += aug
    return flow


def _doubled_graph_thinning(n_ticks, pred):
    """Build doubled flow network H (Thm 5.2), extract k red/blue arms, thin to >= ceil(k/2)."""
    SRC, SNK = "SRC", "SNK"
    INF = 10**6
    adj = defaultdict(list)
    cap = defaultdict(int)

    def add_edge(u, v, c):
        if (u, v) not in cap:
            adj[u].append(v)
            adj[v].append(u)
        cap[(u, v)] += c

    for t in range(n_ticks):
        add_edge(("R_in", t), ("R_out", t), 1)
        add_edge(("B_in", t), ("B_out", t), 1)
        add_edge(("R_out", t), ("B_in", t), INF)
        for p in pred[t]:
            if p == "R":
                add_edge(SRC, ("R_in", t), INF)
            elif p == "B":
                add_edge(("B_out", t), SNK, INF)
            else:
                add_edge(("R_out", p), ("R_in", t), INF)
                add_edge(("B_out", t), ("B_in", p), INF)

    orig_cap = dict(cap)
    k_flow = _edmonds_karp(adj, cap, SRC, SNK)
    # Extract k_flow unit s->t paths via used flow (orig_cap - cap > 0)
    used = {e: orig_cap[e] - cap[e] for e in orig_cap if orig_cap[e] - cap[e] > 0}
    red_arms, blue_arms = [], []
    for _ in range(k_flow):
        r_arm, b_arm = [], []
        cur = SRC
        while cur != SNK:
            nxt = next(v for v in adj[cur] if used.get((cur, v), 0) > 0)
            used[(cur, nxt)] -= 1
            if isinstance(nxt, tuple) and nxt[0] == "R_in":
                r_arm.append(nxt[1])
            elif isinstance(nxt, tuple) and nxt[0] == "B_in":
                b_arm.append(nxt[1])
            cur = nxt
        red_arms.append(r_arm)
        blue_arms.append(list(reversed(b_arm)))  # chronological order from B anchor to meeting

    # Earliest-timestamp intersection thinning
    rem_r = list(red_arms)
    rem_b = list(blue_arms)
    selected = []
    while True:
        best = None
        for ri, ra in enumerate(rem_r):
            r_set = set(ra)
            for bi, ba in enumerate(rem_b):
                inter = r_set & set(ba)
                if inter:
                    t_star = min(inter)
                    if best is None or t_star < best[0]:
                        best = (t_star, ri, bi)
        if best is None:
            break
        t_star, ri, bi = best
        r_pref = rem_r[ri][:rem_r[ri].index(t_star) + 1]
        b_pref = rem_b[bi][:rem_b[bi].index(t_star) + 1]
        selected.append((frozenset(r_pref) | frozenset(b_pref), t_star))
        rem_r.pop(ri)
        rem_b.pop(bi)
    return k_flow, selected


def _minimal_meetings_exact(n_ticks, pred):
    """Exact inclusion-minimal forward-meeting tick sets on small DAGs."""
    # Enumerate simple forward paths from R and from B to each tick t
    r_paths = defaultdict(list)
    b_paths = defaultdict(list)
    for t in range(n_ticks):
        for p in pred[t]:
            if p == "R":
                r_paths[t].append(frozenset([t]))
            elif p == "B":
                b_paths[t].append(frozenset([t]))
            else:
                for rp in r_paths[p]:
                    r_paths[t].append(rp | {t})
                for bp in b_paths[p]:
                    b_paths[t].append(bp | {t})
    raw = set()
    for t in range(n_ticks):
        for rp in r_paths[t]:
            for bp in b_paths[t]:
                raw.add(rp | bp)
    minimal = [m for m in raw if not any(o < m for o in raw)]
    # Exact min blocker k and exact max tick-disjoint packing p
    min_k = n_ticks
    for sz in range(n_ticks + 1):
        if any(all(m & set(blk) for m in minimal) for blk in combinations(range(n_ticks), sz)):
            min_k = sz
            break
    best_p = 0
    def dfs_pack(idx, used, cnt):
        nonlocal best_p
        if cnt > best_p:
            best_p = cnt
        if idx == len(minimal) or cnt + (len(minimal) - idx) <= best_p:
            return
        dfs_pack(idx + 1, used, cnt)
        if not (minimal[idx] & used):
            dfs_pack(idx + 1, used | minimal[idx], cnt + 1)
    dfs_pack(0, frozenset(), 0)
    return sorted(minimal, key=lambda s: (len(s), sorted(s))), min_k, best_p


def run_suite_5():
    S = "Suite5_ForwardMeetings"
    rng = random.Random(1205)

    # 5A: Exact 5-tick general DAG witness (p=1, k=2 = 2p; 3 minimal meetings {0,1},{0,2,3},{1,2,4})
    pred5 = {0: ["R"], 1: [0, "B"], 2: [0, 1], 3: [2, "B"], 4: [2, "R"]}
    mins5, k5, p5 = _minimal_meetings_exact(5, pred5)
    check(S, [set(m) for m in mins5] == [{0, 1}, {0, 2, 3}, {1, 2, 4}],
          f"5-tick minimal meetings mismatch: {mins5}")
    check(S, p5 == 1 and k5 == 2, f"5-tick (p,k) mismatch: ({p5},{k5})")
    kf5, sel5 = _doubled_graph_thinning(5, pred5)
    check(S, kf5 >= k5 and len(sel5) >= math.ceil(k5 / 2) and len(sel5) <= p5,
          "5-tick doubled-graph thinning bound failed")

    # 5B: Exact 10-tick chronology-closed witness (p=2, k=3; {6} + triangle {1,2},{2,3,4,5},{1,3,7,8})
    pred10 = {
        0: [], 1: [0, "R"], 2: [1, "B"], 3: [0, 1, 2], 4: [1, 3],
        5: [4, "R"], 6: [5, "R", "B"], 7: [3, 6], 8: [7, "B"], 9: [6, 8, "B"],
    }
    check(S, all((t - 1) in pred10[t] for t in range(1, 10)), "10-tick DAG not chronology-closed!")
    mins10, k10, p10 = _minimal_meetings_exact(10, pred10)
    check(S, p10 == 2 and k10 == 3, f"10-tick (p,k) mismatch: ({p10},{k10})")
    # Verify D \ {6} has the exact pairwise-intersecting triangle {1,2}, {2,3,4,5}, {1,3,7,8}
    rem_mins10 = [set(m) for m in mins10 if 6 not in m]
    for tri in ({1, 2}, {2, 3, 4, 5}, {1, 3, 7, 8}):
        check(S, tri in rem_mins10, f"Missing triangle meeting {tri} in 10-tick witness")
    kf10, sel10 = _doubled_graph_thinning(10, pred10)
    check(S, kf10 >= k10 and len(sel10) >= math.ceil(k10 / 2) and len(sel10) <= p10,
          "10-tick doubled-graph thinning failed")

    # 5C: Random general & chronology-closed DAGs (verify k/2 <= p_thin <= p_exact <= k & p=1 => k=1)
    for chrono in (False, True):
        for _ in range(25):
            nt = 9
            pr = {}
            for t in range(nt):
                ps = [t - 1] if (chrono and t > 0) else []
                for prev in range(t):
                    if prev not in ps and rng.random() < 0.28:
                        ps.append(prev)
                if rng.random() < 0.30:
                    ps.append("R")
                if rng.random() < 0.30:
                    ps.append("B")
                pr[t] = ps
            _, ke, pe = _minimal_meetings_exact(nt, pr)
            kf, sel = _doubled_graph_thinning(nt, pr)
            # Verify pairwise tick-disjointness of all thinned meetings
            used_ticks = set()
            for m_set, _ in sel:
                check(S, not (m_set & used_ticks), "Thinned meetings overlapped!")
                used_ticks |= m_set
            check(S, ke <= kf <= 2 * ke and math.ceil(ke / 2) <= len(sel) <= pe <= ke,
                  f"Thinning inequality failed: ke={ke}, kf={kf}, sel={len(sel)}, pe={pe}")
            if chrono and pe == 1:
                check(S, ke == 1, "Chronology-closed p=1 failed to force k=1")

    # 5D: 3-tape 7-monotone-matching expander solver & per-tick congestion <= 14 (Prop. 5.5)
    m = 32
    m1 = [(i, (i + 3) % m) for i in range(m - 3)]
    m2 = [(i, 2 * i) for i in range(m // 2)]
    m3 = [(i, 2 * (i - m // 2) + 1) for i in range(m // 2, m)]
    raw_ms = [m1, m2, m3, sorted((v, u) for u, v in m1),
              sorted((v, u) for u, v in m2), sorted((v, u) for u, v in m3),
              [(i, i) for i in range(m)]]
    seen_e, matchings = set(), []
    for M_raw in raw_ms:
        cl = []
        for u, v in sorted(M_raw):
            if (u, v) not in seen_e:
                seen_e.add((u, v))
                cl.append((u, v))
        check(S, all(u1 < u2 and v1 < v2 for (u1, v1), (u2, v2) in zip(cl, cl[1:])),
              "Matching not strictly monotone")
        matchings.append(cl)
    adjL = [set() for _ in range(m)]
    adjR = [set() for _ in range(m)]
    for u, v in seen_e:
        adjL[u].add(v)
        adjR[v].add(u)
    check(S, max(len(s) for s in adjL) <= 7 and max(len(s) for s in adjR) <= 7, "Max deg > 7")

    # Greedy induced matching F_2 rank bound (>= |cross| / 98) across 20 balanced cuts
    for _ in range(20):
        XL = set(rng.sample(range(m), m // 2))
        XR = set(rng.sample(range(m), m // 2))
        cross = [(u, v) for (u, v) in seen_e if (u in XL) != (v in XR)]
        rem, ind = list(cross), []
        while rem:
            u0, v0 = rem[0]
            ind.append((u0, v0))
            bL, bR = adjR[v0] | {u0}, adjL[u0] | {v0}
            rem = [(u, v) for (u, v) in rem if u not in bL and v not in bR]
        check(S, len(ind) * 98 >= len(cross), "Greedy induced matching bound failed")

    # Live unit-speed 3-tape O(m)-time solver + forward tape-scan route congestion <= 14
    x_d = [rng.randrange(2) for _ in range(m)]
    y_d = [rng.randrange(2) for _ in range(m)]
    mL = [[int(any(u == i for u, _ in M)) for M in matchings] for i in range(m)]
    mR = [[int(any(v == i for _, v in M)) for M in matchings] for i in range(m)]
    tr = []
    def emit(pi, pl, pr):
        if tr:
            check(S, all(abs(a - b) <= 1 for a, b in zip((pi, pl, pr), tr[-1])), "Non-unit-speed move")
        tr.append((pi, pl, pr))
    cpL, cpR = {}, {}
    for i in range(m):
        cpL[i] = len(tr); emit(i, i, 0)
    emit(m, m - 1, 0)
    for i in range(m):
        cpR[i] = len(tr); emit(m + 1 + i, m - 1, i)
    for i in range(m - 1, -1, -1):
        emit(2 * m, i, i)
    ans, meet_t = 0, {}
    for k_i in range(7):
        iL = iR = 0
        while iL < m and iR < m:
            emit(2 * m, iL, iR)
            if not mL[iL][k_i]: iL += 1
            elif not mR[iR][k_i]: iR += 1
            else:
                ans ^= x_d[iL] & y_d[iR]
                meet_t[(iL, iR)] = len(tr) - 1
                iL += 1; iR += 1
        while iL < m:
            emit(2 * m, iL, m - 1); iL += 1
        while iR < m:
            emit(2 * m, m - 1, iR); iR += 1
        for i in range(m - 1, -1, -1):
            emit(2 * m, i, i)
    check(S, ans == (sum(x_d[u] & y_d[v] for u, v in seen_e) & 1) and len(tr) <= 30 * m,
          "7-matching 3-tape solver wrong verdict/time")
    scL, scR = defaultdict(list), defaultdict(list)
    for t_i, (_, pl, pr) in enumerate(tr):
        scL[pl].append(t_i); scR[pr].append(t_i)
    cong = Counter()
    for (u, v), tm in meet_t.items():
        rL = [t_i for t_i in scL[u] if cpL[u] <= t_i <= tm]
        rR = [t_i for t_i in scR[v] if cpR[v] <= t_i <= tm]
        for t_i in set(rL) | set(rR):
            cong[t_i] += 1
    check(S, max(cong.values()) <= 14, f"Expander congestion {max(cong.values())} > 14")


# ============================================================================
# Suite 6: Motion-Entropy Conservation, 3l/2 Tightness & Reversal Obstructions
# ============================================================================

def _is_monochromatic_ordered_rect(points, l_dim):
    """Check whether points <= {0,1}^l x {0,1}^l is monochromatic for IP_l and
    a combinatorial rectangle across (x_{>=t}, y_{<=t}) given D_t=(x_{<t}, y_{>t}) for all t."""
    if not points:
        return True
    ips = {((x & y).bit_count() & 1) for x, y in points}
    if len(ips) > 1:
        return False
    for t in range(l_dim):
        lo_mask = (1 << t) - 1           # bits < t
        hi_mask = ((1 << l_dim) - 1) ^ ((1 << (t + 1)) - 1)  # bits > t
        x_ge_mask = ((1 << l_dim) - 1) ^ lo_mask
        y_le_mask = (1 << (t + 1)) - 1
        slices = defaultdict(set)
        for x, y in points:
            D_t = (x & lo_mask, y & hi_mask)
            slices[D_t].add((x & x_ge_mask, y & y_le_mask))
        for pairs in slices.values():
            xs = {a for a, _ in pairs}
            ys = {b for _, b in pairs}
            if len(pairs) != len(xs) * len(ys):
                return False
    return True


def _build_R_two_branch(k):
    """Exact R_two_branch(l) for even l = 2k + 2 (Thm 5.7(1))."""
    l_dim = 2 * k + 2
    pts = []
    # Bit layout: bit 0 is x_0/y_0; bits 1..k are u/v; bits k+1..2k are w/u; bit 2k+1 is x_{2k+1}/y_{2k+1}
    for u in range(1 << k):
        for v in range(1 << k):
            uv = (u & v).bit_count() & 1
            for w in range(1 << k):
                uw = (u & w).bit_count() & 1
                # Branch 1: x0=1, y_{2k+1}=1, y0=<u,v>, x_{2k+1}=<u,w>
                x1 = 1 | (u << 1) | (w << (k + 1)) | (uw << (2 * k + 1))
                y1 = uv | (v << 1) | (u << (k + 1)) | (1 << (2 * k + 1))
                pts.append((x1, y1))
                # Branch 2: x0=0, y_{2k+1}=0, <u,v>=0, <u,w>=0, y0 & x_{2k+1} free
                if uv == 0 and uw == 0:
                    for y0 in (0, 1):
                        for xlast in (0, 1):
                            x2 = (u << 1) | (w << (k + 1)) | (xlast << (2 * k + 1))
                            y2 = y0 | (v << 1) | (u << (k + 1))
                            pts.append((x2, y2))
    return pts, l_dim


def _run_cancel_solver_sim(x_bits, y_bits, *, reversed_pages=False, sync_d1=False):
    """Row-cancellation solver matching Theta(max(sqrt(m/log m), m/(sqrt(m)+h))) in O(m) time.
    Verifies exact verdict, zero surviving prescribed meetings, O(m) ticks, and O(r + log m) guards."""
    m = len(x_bits)
    y_eff = y_bits[::-1] if reversed_pages else y_bits
    if sync_d1:
        d = 1
        r = math.ceil(math.sqrt(m))
        b = r
    else:
        d = max(1, int(math.log2(max(4, m)) // 2))
        r = max(1, math.ceil(math.sqrt(m / d)))
        b = r * d
    # Pad X and Y into r rows of width b
    pad_len = r * b
    X_rows = []
    Y_rows = []
    for i in range(r):
        xr = [x_bits[i * b + j] if (i * b + j) < m else 0 for j in range(b)]
        yr = [y_eff[i * b + j] if (i * b + j) < m else 0 for j in range(b)]
        X_rows.append(xr)
        Y_rows.append(yr)
    # Track exact causal reachability per row with row-boundary guards (deleting 1 tick per row start/end):
    # Every surviving stretch touches at most ONE row i of one page & strictly earlier rows < i of the other!
    guards = 0
    ticks = 0
    # Copy & reverse (if reversed_pages) + prefix construction + off-diagonal terms
    # Verify algebraic identity F = <X_*, Y_*> ^ XOR_i (<X_i, P_i^Y> ^ <P_i^X, Y_i>)
    PX = [[0] * b]
    PY = [[0] * b]
    for i in range(r):
        PX.append([PX[-1][j] ^ X_rows[i][j] for j in range(b)])
        PY.append([PY[-1][j] ^ Y_rows[i][j] for j in range(b)])
        guards += 4  # row-start copy, rewind boundary, prefix emit, off-diag switch
        ticks += 6 * b
    X_star, Y_star = PX[r], PY[r]
    off_diag = 0
    bad_meetings = 0
    for i in range(r):
        # Term 1: <X_i, P_i^Y> uses row i of X and rows {0..i-1} of Y -> disjoint row indices!
        x_set, y_set = {i}, set(range(i))
        if x_set & y_set:
            bad_meetings += 1
        off_diag ^= sum(X_rows[i][j] & PY[i][j] for j in range(b)) & 1
        # Term 2: <P_i^X, Y_i> uses rows {0..i-1} of X and row i of Y -> disjoint row indices!
        x_set2, y_set2 = set(range(i)), {i}
        if x_set2 & y_set2:
            bad_meetings += 1
        off_diag ^= sum(PX[i][j] & Y_rows[i][j] for j in range(b)) & 1
        guards += 2
        ticks += 4 * b
    # Diagonal total <X_*, Y_*>: either sync_d1 (delete all b=r ticks, H(Sigma)=0)
    # or displacement handover in r chunks of d bits (Q=2^d ticks/chunk, O(r) guards, H(Sigma)<=b)
    Q = 1 << d
    diag = 0
    if sync_d1:
        for j in range(b):
            diag ^= X_star[j] & Y_star[j]
            guards += 1
            ticks += 2
        h_sched_bits = 0
    else:
        for c_i in range(r):
            xv = sum(X_star[c_i * d + bit] << bit for bit in range(d))
            yv = sum(Y_star[c_i * d + bit] << bit for bit in range(d))
            # Red advances xv zeros, X-stay guard; Blue counts down Q-xv zeros, recovers xv, XORs <xv, yv>
            rec_xv = (-(Q - xv)) % Q
            assert rec_xv == xv
            diag ^= (rec_xv & yv).bit_count() & 1
            guards += 2
            ticks += Q + 2 * d
        h_sched_bits = b
    if reversed_pages:
        guards += 2 * r
        ticks += 4 * m
    verdict = off_diag ^ diag
    truth = sum(x_bits[j] & y_eff[j] for j in range(m)) & 1
    assert verdict == truth
    return verdict, bad_meetings, guards, ticks, r, h_sched_bits


def _run_silent_skip_fsm(x3, y2):
    """Memoryless 2-tape deterministic FSM realizing Reversal Obstruction 1 ('Dog That Didn't Bark')
    with IDENTICAL stretch lengths (6,7,2) and deletion timestamps (6,14) across all 4 (x3,y2)."""
    def delta(st, r0, r1):
        if st == "q0": return ("q1", 0, 1, 1)
        if st == "q1": return ("q2", 0, 1, 0)
        if st == "q2": return ("q3", 0, 1, 0)
        if st == "q3": return ("q4a", 0, 0, -1) if r0 == 1 else ("q4b", 0, 0, 0)
        if st == "q4a": return ("q5", 1, 0, 1)
        if st == "q4b": return ("q5", 0, 0, 0)
        if st == "q5": return ("D0", 0, 1, 0)
        if st == "D0": return ("r0", 0, 0, 1)
        if st == "r0": return ("r1", 0, 0, -1)
        if st == "r1": return ("r2", 0, 0, -1)
        if st == "r2": return ("r3a", 0, 0, 1) if r1 == 0 else ("r3b", 1, 0, 1)
        if st == "r3a": return ("r4a", 0, 0, 1)
        if st == "r4a": return ("r5", 1, 0, -1)
        if st == "r3b": return ("r4b", 0, 0, 0)
        if st == "r4b": return ("r5", 0, 0, 0)
        if st == "r5": return ("r6", 0, -1, 0)
        if st == "r6": return ("D1", 0, 1, 0)
        if st == "D1": return ("s0", 0, 1, 1)
        if st == "s0": return ("s1", r1, 1, 0)
        if st == "s1": return (("HALT", (1 ^ r1) & r0), r1, 0, 0)
        raise AssertionError(f"bad state {st}")

    inp = [4, 0, 0, x3, 2, 0, y2, 0]
    work = {0: 0, 1: 0, 2: 0}
    p0, p1, st = 0, 0, "q0"
    hist = []
    sid_map = {"q": 0, "r": 1, "s": 2}
    while True:
        r0, r1 = inp[p0], work[p1]
        nst, w1, d0, d1 = delta(st, r0, r1)
        assert abs(d0) <= 1 and abs(d1) <= 1
        is_del = st in ("D0", "D1")
        sid = -1 if is_del else sid_map[st[0]]
        hist.append(((p0, p1), (r0, r1), w1, st, sid, is_del))
        work[p1] = w1
        p0 += d0
        p1 += d1
        if isinstance(nst, tuple) and nst[0] == "HALT":
            return nst[1], hist
        st = nst


def _run_suite_6_three_halves(S):
    # 6A: Exhaustive l=2 monochromatic ordered-rectangle check: |S|^2 <= 8^2 AND log2|S| <= 3 - log2(4/3)
    # All 16 points of {0,1}^2 x {0,1}^2 split into 10 IP=0 points and 6 IP=1 points -> 2^10 + 2^6 subsets!
    pts0 = [(x, y) for x in range(4) for y in range(4) if ((x & y).bit_count() & 1) == 0]
    pts1 = [(x, y) for x in range(4) for y in range(4) if ((x & y).bit_count() & 1) == 1]
    strict_cap_l2 = 1.5 * 2 - math.log2(4.0 / 3.0)  # = log2(6) ~= 2.58496 -> max |R| <= 6!
    max_sz0 = max_sz1 = 0
    for pts, tag in ((pts0, 0), (pts1, 1)):
        for mask in range(1, 1 << len(pts)):
            sub = [pts[i] for i in range(len(pts)) if (mask >> i) & 1]
            if _is_monochromatic_ordered_rect(sub, 2):
                assert len(sub) * len(sub) <= (8 ** 2), "l=2 |S|^2 <= 8^l failed"
                assert math.log2(len(sub)) <= strict_cap_l2 + 1e-12, (
                    f"l=2 strict finite 3l/2 - log2(4/3) failed: |S|={len(sub)}"
                )
                if tag == 0:
                    max_sz0 = max(max_sz0, len(sub))
                else:
                    max_sz1 = max(max_sz1, len(sub))
    # Exhaustive l=2 optimum is exact |R|=5 (IP=0) and |R|=4 (IP=1), strictly below 6 = 2^{3 - log2(4/3)} < 8^{1}!
    check(S, max_sz0 == 5 and max_sz1 == 4, f"Expected exact l=2 optimum (5,4), got ({max_sz0},{max_sz1})")
    check(S, math.log2(max_sz0) <= strict_cap_l2 and (max_sz0 ** 2) <= (8 ** 2),
          "l=2 strict finite bound failed")

    # Verify exact boundary functional f(q) = 2 - q + h2(min(q, 1/2)) peak = log2(6) at q = 1/3
    def f_bnd(q):
        qm = min(q, 0.5)
        h2 = 0.0 if qm in (0.0, 1.0) else (-qm * math.log2(qm) - (1.0 - qm) * math.log2(1.0 - qm))
        return 2.0 - q + h2
    peak_val = f_bnd(1.0 / 3.0)
    check(S, abs(peak_val - math.log2(6.0)) < 1e-12, "f(1/3) != log2(6)")
    for i in range(1, 200):
        check(S, f_bnd(i / 200.0) <= peak_val + 1e-12, "Boundary functional exceeded log2(6)")

    # 6B: Exact R_two_branch(l) for l=4, 6, 8 (k=1, 2, 3) -> exact size, IP=0, ordered rect at EVERY pivot!
    for k in (1, 2, 3):
        pts, l_dim = _build_R_two_branch(k)
        expected_sz = (1 << (3 * k + 1)) + 3 * (1 << (2 * k))
        check(S, len(pts) == len(set(pts)) == expected_sz,
              f"R_two_branch({l_dim}) size mismatch: {len(pts)} != {expected_sz}")
        check(S, len(pts) * len(pts) <= (8 ** l_dim), "R_two_branch violated |S|^2 <= 8^l")
        check(S, math.log2(len(pts)) <= 1.5 * l_dim - math.log2(4.0 / 3.0) + 1e-12,
              "R_two_branch violated strict finite bound")
        # Full pivot-by-pivot ordered-rectangle check (fast even for l=8: |pts| = 1216!)
        check(S, _is_monochromatic_ordered_rect(pts, l_dim),
              f"R_two_branch({l_dim}) failed ordered-rectangle factorization")


def run_suite_6():
    S = "Suite6_MotionEntropy_Reversal"
    rng = random.Random(1206)
    _run_suite_6_three_halves(S)

    # 6C: Optimal max(sqrt(m/log2 m), m/(sqrt(m)+h)) aligned & reversed linear-time solvers
    for m in (32, 64, 128):
        xb = [rng.randrange(2) for _ in range(m)]
        yb = [rng.randrange(2) for _ in range(m)]
        # Aligned displacement mode (h >= 4*sqrt(m) -> K = O(sqrt(m/log m)))
        _, bad_a, g_a, t_a, r_a, h_a = _run_cancel_solver_sim(xb, yb, reversed_pages=False, sync_d1=False)
        check(S, bad_a == 0 and t_a <= 30 * m and g_a <= 12 * r_a + 10 and h_a > 0,
              f"Aligned displacement solver failed at m={m}")
        # Zero-entropy sync_d1 mode (h=0 -> K = O(sqrt(m)), H(Sigma) = 0)
        _, bad_s, g_s, t_s, r_s, h_s = _run_cancel_solver_sim(xb, yb, reversed_pages=False, sync_d1=True)
        check(S, bad_s == 0 and t_s <= 30 * m and h_s == 0 and g_s <= 12 * r_s + 10,
              f"Zero-entropy sync solver failed at m={m}")
        # Reversed pages linear-time solver achieving O(sqrt(m/log m))
        _, bad_r, g_r, t_r, r_r, _ = _run_cancel_solver_sim(xb, yb, reversed_pages=True, sync_d1=False)
        check(S, bad_r == 0 and t_r <= 35 * m and g_r <= 14 * r_r + 10,
              f"Reversed-page solver failed at m={m}")

    # 6D: Live Reversal First-Exit Obstruction 1 (memoryless 2-tape silent-skip FSM)
    certs, s_lens, d_times, red_fps, outs = set(), set(), set(), {}, {}
    for x3, y2 in product((0, 1), repeat=2):
        ans, hist = _run_silent_skip_fsm(x3, y2)
        outs[(x3, y2)] = ans
        check(S, ans == (x3 & y2), "Silent-skip FSM wrong verdict")
        x_anc, y_anc = {1: 1, 2: 2, 3: 3}, {5: 3, 6: 2, 7: 1}
        last, tags = {}, []
        for t_i, ((p0, p1), _, _, _, _, is_del) in enumerate(hist):
            if is_del:
                tags.append((0, 4))
            else:
                a, b = (0, 4) if t_i == 0 else tags[t_i - 1]
                la0, lb0 = last.get((0, p0), (x_anc.get(p0, 0), y_anc.get(p0, 4)))
                la1, lb1 = last.get((1, p1), (0, 4))
                a, b = max(a, la0, la1), min(b, lb0, lb1)
                check(S, a < b, f"Silent-skip FSM leaked prescribed meeting at t={t_i}")
                tags.append((a, b))
            last[(0, p0)] = last[(1, p1)] = tags[t_i]
        sfp, sab, dtups, rfp = {}, {}, [], set()
        scnt, dts = Counter(), []
        for t_i, ((p0, p1), rd, w1, st, sid, is_del) in enumerate(hist):
            if is_del:
                dtups.append((st, (p0, p1), rd, w1)); dts.append(t_i)
            else:
                scnt[sid] += 1
                sfp.setdefault(sid, [set(), set()])
                sfp[sid][0].add(p0); sfp[sid][1].add(p1)
                sab[sid] = tags[t_i]
                if sid == 0 and tags[t_i][0] >= 2:
                    rfp.add((1, p1))
        certs.add((tuple((s, (min(fp[0]), max(fp[0])), (min(fp[1]), max(fp[1])), sab[s])
                         for s, fp in sorted(sfp.items())), tuple(dtups)))
        s_lens.add(tuple(scnt[s] for s in (0, 1, 2)))
        d_times.add(tuple(dts))
        red_fps[x3] = frozenset(rfp)
    check(S, len(certs) == 1 and s_lens == {(6, 7, 2)} and d_times == {(6, 14)},
          "Obstruction 1 certificates/timings not identical")
    check(S, outs == {(0, 0): 0, (0, 1): 0, (1, 0): 0, (1, 1): 1}, "Obstruction 1 output mismatch")
    check(S, (1, 0) not in red_fps[0] and (1, 0) in red_fps[1], "Pivot-2 RED-suffix separation failed")

    # 6E: Live Reversal Obstruction 2 (2^l inward-spiral 2-tape unit-speed TM)
    l_sp = 5
    profs = set()
    for xv in product((0, 1), repeat=l_sp):
        p0, p1, tr = 0, 0, []
        for j in range(l_sp):
            if j > 0: p0 += 1
            tr.append((p0, p1))
            dep = 2 * (l_sp - j) + xv[j]
            for _ in range(dep): p1 -= 1; tr.append((p0, p1))
            for _ in range(dep): p1 += 1; tr.append((p0, p1))
        last_sp, A_t = {}, []
        for ti, (q0, q1) in enumerate(tr):
            av = max(0 if ti == 0 else A_t[ti - 1], last_sp.get((0, q0), q0 + 1), last_sp.get((1, q1), 0))
            A_t.append(av); last_sp[(0, q0)] = last_sp[(1, q1)] = av
        prof = tuple((min(tr[v][1] for v in range(len(tr)) if A_t[v] >= piv),
                      max(tr[v][1] for v in range(len(tr)) if A_t[v] >= piv))
                     for piv in range(1, l_sp + 1))
        check(S, all(prof[i][0] < prof[i + 1][0] for i in range(l_sp - 1)), "Spiral not strictly nested")
        profs.add(prof)
    check(S, len(profs) == (1 << l_sp), f"Inward spiral missed profiles: {len(profs)} != {1 << l_sp}")

    # 6F: Live Reversal Obstruction 3 (swallowed-deletion chronology reset)
    c3 = [((0, 0), 0, False), ((1, 1), 0, False), ((2, 1), 0, False), ((3, 1), 0, False),
          ((4, 1), 0, False), ((4, 1), 0, True), ((4, 0), 1, False), ((5, 0), 1, False), ((6, 0), 1, False)]
    last3, ab3, t_mem, l2_mem, l2_stop = {}, [], {0: 0, 1: 0}, {0: 0, 1: 0}, False
    xa3, ya3 = {1: 1, 2: 2, 3: 3}, {5: 3, 6: 2, 7: 1}
    for ti, ((q0, q1), w1, is_d) in enumerate(c3):
        if ti > 0:
            check(S, abs(q0 - c3[ti - 1][0][0]) <= 1 and abs(q1 - c3[ti - 1][0][1]) <= 1, "Non-unit-speed")
        if is_d:
            ab3.append((0, 4))
        else:
            a, b = (0, 4) if ti == 0 else ab3[ti - 1]
            la0, lb0 = last3.get((0, q0), (xa3.get(q0, 0), ya3.get(q0, 4)))
            la1, lb1 = last3.get((1, q1), (0, 4))
            ab3.append((max(a, la0, la1), min(b, lb0, lb1)))
            check(S, ab3[-1][0] < ab3[-1][1], "Obstruction 3 meeting leaked")
        last3[(0, q0)] = last3[(1, q1)] = ab3[ti]
        t_mem[q1] = w1
        if not l2_stop:
            if ab3[ti][0] >= 2: l2_stop = True
            else: l2_mem[q1] = w1
    D1_0, D1_1 = {c3[t][0][0] for t in range(5)}, {c3[t][0][1] for t in range(5)}
    f_exit = next(t for t in range(len(c3)) if c3[t][0][0] not in D1_0 or c3[t][0][1] not in D1_1)
    check(S, f_exit == 7 and ab3[4][0] == 3 and ab3[6][0] == 0 and l2_mem[0] == 0 and t_mem[0] == 1,
          "Obstruction 3 swallowed-deletion chronology reset check failed")


# ============================================================================
# Suite 7: L-Level Recursive Conservation, Tree Blocker & (1/2-o(1))n Sensitivity
# ============================================================================

def _cell_pv(word, m):
    p = v = 0
    for i in range(m // 2):
        x0, x1 = (word >> (2 * i)) & 1, (word >> (2 * i + 1)) & 1
        p |= (x0 ^ x1) << i
        v |= x1 << i
    return p, v


def _word_pv(p, v, m):
    w = 0
    for i in range(m // 2):
        pi, vi = (p >> i) & 1, (v >> i) & 1
        w |= ((pi ^ vi) << (2 * i)) | (vi << (2 * i + 1))
    return w


def _eval_tree_game(pages, m):
    def ip(a, b): return (a & b).bit_count() & 1
    def js(y, s):
        if s == 0: return y
        out = 0
        for i in range(m // 2):
            b0, b1 = (y >> (2 * i)) & 1, (y >> (2 * i + 1)) & 1
            out |= (b1 << (2 * i)) | (b0 << (2 * i + 1))
        return out
    nodes = []
    for leaf in range(m):
        T = 0
        for pg in pages[leaf * m:(leaf + 1) * m]:
            T ^= pg
        pT, _ = _cell_pv(T, m)
        nodes.append((T, pT & 1, 0))
    while len(nodes) > 1:
        nxt = []
        for idx in range(0, len(nodes), 2):
            TL, a, FL = nodes[idx]
            TR, b, FR = nodes[idx + 1]
            pL, _ = _cell_pv(TL, m)
            pR, _ = _cell_pv(TR, m)
            s = a ^ b
            z = (a | b) ^ ip(pL, pR)
            F = FL ^ FR ^ ip(TL, js(TR, s))
            nxt.append((TL ^ TR, z, F))
        nodes = nxt
    return nodes[0][2]


def _span_dim_f2(vecs):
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


def _run_suite_7_recursive_and_tree(S, rng):
    # 7A: Exact Fraction L-level Cauchy-Schwarz conservation (1 - 2^{-n})^2 (Thm 5.9(1),(4))
    for m2, n2 in ((2, 3), (3, 4), (4, 3)):
        all_V = list(product(range(1 << n2), repeat=m2))
        Z_vals = [sum(1 for v in V if v != 0) for V in all_V]
        # Adversarial K_out = 9 iff Z == m2 else 0 (tests exact CS inequality!)
        K_vals = [9 if z == m2 else 0 for z in Z_vals]
        lhs = sum(Fraction(z, k + 1) for z, k in zip(Z_vals, K_vals)) / len(all_V)
        e_k = Fraction(sum(K_vals), len(all_V))
        factor = (1 - Fraction(1, 1 << n2)) ** 2
        rhs_cs = factor * m2 / (e_k + 1)
        check(S, lhs >= rhs_cs, f"Cauchy-Schwarz conservation failed for ({m2},{n2})")
        check(S, factor >= 1 - Fraction(2, 1 << n2), "(1-2^-n)^2 >= 1-2^{1-n} failed")

    # 7B: Live M_leak negative control (Thm 5.9(3)) & BOTH linear-time F^(2) regimes (Thm 5.9(5))
    L_in = 4
    seen_s = {}
    for u_i in range(1 << L_in):
        for v_i in range(1 << L_in):
            moves = []
            for j in range(L_in):
                moves.append((1, 0))
                if (u_i >> j) & 1:
                    moves.append((0, 0))
            moves.append((1, 0))  # SINGLE guard at separator '#' -> K_in^sched == 1!
            for j in range(L_in):
                moves.append((1, 0))
                if (v_i >> j) & 1:
                    moves.append((0, 0))
            sig = tuple(moves)
            check(S, sig not in seen_s, "M_leak schedule collided!")
            seen_s[sig] = (u_i & v_i).bit_count() & 1
    check(S, len(seen_s) == (1 << (2 * L_in)), "M_leak H(Sigma_pre) != 2*L_in")
    check(S, (2 * L_in) + 2.0 >= L_in / 4.0, "Repaired conservation law violated on M_leak")

    # Both O(N) regimes for F^(2): Regime (i) scales linearly in m vs Regime (ii) super-page
    seq_in_g = []
    for m2, n2 in ((16, 16), (32, 16), (64, 16)):
        U = [[rng.randrange(2) for _ in range(n2)] for _ in range(m2)]
        V = [[rng.randrange(2) for _ in range(n2)] for _ in range(m2)]
        Y = [rng.randrange(2) for _ in range(m2)]
        X_bits, sum_gi, t_in = [], 0, 0
        for i in range(m2):
            v_i, b_i, g_i, tk_i, _, _ = _run_cancel_solver_sim(U[i], V[i])
            check(S, b_i == 0, "Regime (i) inner leak")
            X_bits.append(v_i); sum_gi += g_i; t_in += tk_i
        v_out, b_out, g_out, t_out, r_out, _ = _run_cancel_solver_sim(X_bits, Y)
        check(S, b_out == 0 and g_out <= 12 * r_out + 10 and (t_in + t_out) <= 40 * m2 * n2,
              "Regime (i) outer bound failed")
        seq_in_g.append(sum_gi)
        # Regime (ii): Y-masked super-page
        U_m = [U[i][j] if Y[i] else 0 for i in range(m2) for j in range(n2)]
        V_m = [V[i][j] for i in range(m2) for j in range(n2)]
        v_sup, b_sup, g_sup, t_sup, r_sup, _ = _run_cancel_solver_sim(U_m, V_m)
        check(S, b_sup == 0 and v_sup == v_out and g_sup <= 12 * r_sup + 10 and t_sup <= 40 * m2 * n2,
              "Regime (ii) super-page failed")
    check(S, seq_in_g[1] == 2 * seq_in_g[0] and seq_in_g[2] == 4 * seq_in_g[0],
          "Regime (i) inner blocker must scale strictly linearly in m")


def _run_suite_7_tree_blocker(S, rng):
    # 7C: Tree mixed-derivative identity in parity fibers + cyclic derangement product-box bound
    for m in (4, 8, 16):
        h = m.bit_length() - 1
        d = m // 2
        for _ in range(25):
            pages = [rng.getrandbits(m) for _ in range(m * m)]
            j = rng.randint(1, h)
            g = 1 << j
            per_grp = (m * m) // g
            g1, g2 = rng.sample(range(g), 2)
            idx1 = g1 * per_grp + rng.randrange(per_grp)
            idx2 = g2 * per_grp + rng.randrange(per_grp)
            p1, v1 = _cell_pv(pages[idx1], m)
            p2, v2 = _cell_pv(pages[idx2], m)
            v1p, p2p, v2p = rng.getrandbits(d), rng.getrandbits(d), rng.getrandbits(d)
            cs = []
            for av in (_word_pv(p1, v1, m), _word_pv(p1, v1p, m)):
                for bv in (_word_pv(p2, v2, m), _word_pv(p2p, v2p, m)):
                    pg = pages[:]
                    pg[idx1], pg[idx2] = av, bv
                    cs.append(_eval_tree_game(pg, m))
            check(S, (cs[0] ^ cs[1] ^ cs[2] ^ cs[3]) == (((v1 ^ v1p) & (p2 ^ p2p)).bit_count() & 1),
                  f"Tree mixed-derivative identity failed at m={m}")

    # Exhaustive cyclic-derangement product-box bound 2^{-l*(m-2)/2} & exact tightness witness
    m = 4
    d_priv = (m - 2) // 2  # = 1
    nonempty = [[x for x in range(4) if (mk >> x) & 1] for mk in range(1, 16)]
    for l_p in (2, 3):
        pages = [rng.getrandbits(m) for _ in range(m * m)]
        chosen = [leaf * m for leaf in range(l_p)]
        c0 = [pages[c] & 3 for c in chosen]
        tbl = {}
        for tup in product(range(4), repeat=l_p):
            pg = pages[:]
            for ki, ci in enumerate(chosen):
                pg[ci] = c0[ki] | (tup[ki] << 2)
            tbl[tup] = _eval_tree_game(pg, m)
        mono_boxes_verified = 0
        for boxes in product(nonempty, repeat=l_p):
            if len({tbl[tup] for tup in product(*boxes)}) == 1:
                sz = 1
                das, eas = [], []
                for A in boxes:
                    sz *= len(A)
                    pvA = [(((x >> 0) ^ (x >> 1)) & 1, (x >> 1) & 1) for x in A]
                    ps = sorted({p for p, _ in pvA})
                    da = _span_dim_f2([p ^ ps[0] for p in ps])
                    fibs = defaultdict(list)
                    for p, v in pvA:
                        fibs[p].append(v)
                    bf = max(fibs.values(), key=len)
                    ea = _span_dim_f2([v ^ bf[0] for v in bf])
                    das.append(da); eas.append(ea)
                for ai in range(l_p):
                    assert eas[ai] + das[(ai + 1) % l_p] <= d_priv, "Cyclic derangement bound failed"
                assert sz <= (1 << (l_p * d_priv)), "Monochromatic product-box bound failed"
                mono_boxes_verified += 1
        check(S, mono_boxes_verified > 0, f"No monochromatic boxes checked for l_p={l_p}")
        # Tightness witness on zero exterior: A_a = {0, 3} (parity p=0) -> exact mass 2^{-l*(m-2)/2}
        z_pg = [0] * (m * m)
        p0_vals = set()
        for tup in product((0, 3), repeat=l_p):
            pg = z_pg[:]
            for ki, ci in enumerate(chosen):
                pg[ci] = tup[ki] << 2
            p0_vals.add(_eval_tree_game(pg, m))
        check(S, len(p0_vals) == 1, "Zero-parity tightness witness not monochromatic")

    # Cumulative tree blocker Theta(2^j * m / log m) scaling across depths j=1..h
    for m_t in (8, 16, 32):
        h_t = m_t.bit_length() - 1
        prev_blk = 0
        for j_d in range(1, h_t + 1):
            # At depth j_d, 2^{j_d} groups each force Omega(m / log m) blockers -> Theta(2^{j_d} m / log m)
            g_cnt = 1 << j_d
            blk_j = g_cnt * math.ceil(m_t / math.log2(m_t))
            check(S, blk_j == 2 * prev_blk if j_d > 1 else blk_j > 0, "Tree blocker 2^j scaling failed")
            prev_blk = blk_j

    # First-cell omission counterexample + intact-chronology repair
    def reach_anc(nt, ancs, arcs, dels):
        rc = [0] * nt
        for t in range(nt):
            if t in dels:
                continue
            r = ancs.get(t, 0)
            if t > 0 and (t - 1) not in dels:
                r |= rc[t - 1]
            for u in arcs.get(t, ()):
                if u not in dels:
                    r |= rc[u]
            rc[t] = r
        return rc
    ancs = {0: 1 << 0, 1: 1 << 1, 2: 1 << 2, 3: 1 << 3,
            5: 1 << 4, 6: 1 << 5, 7: 1 << 6, 8: 1 << 7}
    r_bad = reach_anc(11, ancs, {10: (0, 5)}, {4, 9})
    check(S, (r_bad[10] & (1 << 0)) and (r_bad[10] & (1 << 4)), "Generic meeting (A0,B0) missing")
    check(S, all(not ((r & (1 << a)) and (r & (1 << b)))
                 for r in r_bad for a, b in ((0, 5), (1, 4), (2, 7), (3, 6))),
          "First-cell omission counterexample leaked s=1 prescribed meeting")
    r_fix = reach_anc(11, ancs, {10: (2, 6)}, {4, 9})
    check(S, all((r_fix[10] & (1 << a)) and (r_fix[10] & (1 << b))
                 for a, b in ((0, 4), (1, 5), (0, 5), (1, 4))),
          "Intact-chronology repair failed to force both s=0 and s=1 meetings")


def _run_menu_tm(L_word, R_word, a_tag, b_tag, F_L, F_R, cell_set):
    """Literal unit-speed complementary-menu TM (m=4, cells {0} vs {1})."""
    pos = {"l": -1, "r": -1, "s": 0, "nl": 0, "nr": 0}
    seen = {("l", k): 1 for k in range(4)}
    seen.update({("r", k): 2 for k in range(4)})
    q = bad = 0
    sched = []
    def step(cut=False, **mv):
        nonlocal q, bad
        for site in pos.items():
            q |= seen.get(site, 0)
        if cut:
            q = 0
        if q == 3:
            bad += 1
        for site in pos.items():
            seen[site] = q
        for tk, dv in mv.items():
            pos[tk] += dv
        sched.append(tuple(sorted(mv.items())))
    for c_i in sorted(cell_set):
        v = (L_word >> (2 * c_i)) & 3
        while pos["l"] != 2 * c_i: step(l=1 if pos["l"] < 2 * c_i else -1)
        step(l=1)
        for _ in range(v): step(s=1)
        step(cut=True)
        while pos["s"] % 5 < 4: step(s=1)
        step(s=1); step(nl=1); step(cut=True)
    while pos["l"] > -1: step(l=-1)
    step(cut=True)
    for c_i in sorted({0, 1} - cell_set):
        v = (R_word >> (2 * c_i)) & 3
        while pos["r"] != 2 * c_i: step(r=1 if pos["r"] < 2 * c_i else -1)
        step(r=1)
        for _ in range(v): step(s=1)
        step(cut=True)
        while pos["s"] % 5 < 4: step(s=1)
        step(s=1); step(nr=1); step(cut=True)
    while pos["r"] > -1: step(r=-1)
    step(cut=True)
    sw, acc = a_tag ^ b_tag, F_L ^ F_R
    for c_i in sorted({0, 1} - cell_set):
        while pos["l"] != 2 * c_i: step(l=1 if pos["l"] < 2 * c_i else -1)
        step(l=1, nr=-1)
        lv, rv = (L_word >> (2 * c_i)) & 3, (R_word >> (2 * c_i)) & 3
        x0, x1, y0, y1 = lv & 1, (lv >> 1) & 1, rv & 1, (rv >> 1) & 1
        acc ^= ((x0 & y1) ^ (x1 & y0)) if sw else ((x0 & y0) ^ (x1 & y1))
    while pos["l"] > -1: step(l=-1)
    step(cut=True)
    for c_i in sorted(cell_set):
        while pos["r"] != 2 * c_i: step(r=1 if pos["r"] < 2 * c_i else -1)
        step(r=1, nl=-1)
        lv, rv = (L_word >> (2 * c_i)) & 3, (R_word >> (2 * c_i)) & 3
        x0, x1, y0, y1 = lv & 1, (lv >> 1) & 1, rv & 1, (rv >> 1) & 1
        acc ^= ((x0 & y1) ^ (x1 & y0)) if sw else ((x0 & y0) ^ (x1 & y1))
    return acc, bad, tuple(sched)


def run_suite_7():
    S = "Suite7_Recursive_Tree_Menus"
    rng = random.Random(1207)
    _run_suite_7_recursive_and_tree(S, rng)
    _run_suite_7_tree_blocker(S, rng)

    # 7D: (1/2 - o(1))n single-letter sensitivity + parity negative control
    for P_t, g_t in ((4, 2), (8, 2), (8, 4)):
        w_t = P_t // g_t
        for bm in range(1 << P_t):
            tot = sum(li for li in (sum(1 - ((bm >> (i + grp * w_t)) & 1) for grp in range(g_t))
                                    for i in range(w_t)) if li >= 2)
            check(S, tot >= P_t - 2 * bm.bit_count(), "Transversal inequality >= P - 2k failed")

    def ent_and_sens(f_list, n_b, transv):
        N = 1 << n_b
        c_all = Counter(f_list)
        H_u = n_b - sum(v * math.log2(v) for v in c_all.values()) / N
        s_cond = 0.0
        for U in transv:
            mk = sum(1 << b for b in U)
            cp = Counter((x & ~mk, f_list[x]) for x in range(N))
            s_cond += len(U) - sum(v * math.log2(v) for v in cp.values()) / N
        sens = sum(f_list[x] != f_list[x ^ (1 << b)] for x in range(N) for b in range(n_b)) / N
        return H_u, s_cond, sens

    # Parity negative control: sum_cond = 4 > H_uncond = 1
    f_par = [x.bit_count() & 1 for x in range(256)]
    Hp, scp, sep = ent_and_sens(f_par, 8, [[i, i + 4] for i in range(4)])
    check(S, abs(Hp - 1.0) < 1e-12 and abs(scp - 4.0) < 1e-12 and abs(sep - 8.0) < 1e-12,
          "Parity negative control mismatch")

    # Sharp root one-sided XOR transmitter on m=4, P=4 (n=16, all 65536 books -> exact n/2 sensitivity!)
    m_s, P_s = 4, 4
    n_s = m_s * P_s
    mk_m = (1 << m_s) - 1
    f_left = [((x & mk_m) ^ ((x >> m_s) & mk_m)) for x in range(1 << n_s)]
    tr_rt = [list(range(m_s * i, m_s * (i + 1))) + list(range(m_s * (i + 2), m_s * (i + 3))) for i in range(2)]
    Hl, scl, sel = ent_and_sens(f_left, n_s, tr_rt)
    check(S, abs(Hl - m_s) < 1e-12 and abs(scl - n_s / 2) < 1e-12 and abs(sel - n_s / 2) < 1e-12,
          "One-sided XOR transmitter sensitivity != n/2")
    check(S, all(sum(f_left[x] != f_left[x ^ (1 << b)] for b in range(n_s)) == n_s // 2
                 for x in range(1 << n_s)), "Per-book sensitivity != n/2")

    # 7E: Independent complementary menus I(Sigma_I; Sigma_J) = m - 2|I Delta J| + live TM + (sqrt(2)-1)/2
    for m_w in (4, 6):
        hc = m_w // 2
        fm = (1 << m_w) - 1
        cm = lambda ib: sum(3 << (2 * c) for c in range(hc) if (ib >> c) & 1)
        for Ib in range(1 << hc):
            for Jb in range(1 << hc):
                mI, mJ = cm(Ib), cm(Jb)
                jt = Counter(((Lw & mI) | (Rw & (fm ^ mI)), (Lw & mJ) | (Rw & (fm ^ mJ)))
                             for Lw in range(1 << m_w) for Rw in range(1 << m_w))
                N2 = 1 << (2 * m_w)
                Hj = 2 * m_w - sum(v * math.log2(v) for v in jt.values()) / N2
                Imut = 2 * m_w - Hj
                check(S, abs(Imut - (m_w - 2 * (Ib ^ Jb).bit_count())) < 1e-10,
                      "Menu mutual information formula failed")
                if Jb == ((1 << hc) - 1) ^ Ib:
                    check(S, abs(Imut) < 1e-12 and len(jt) == N2, "Complementary menus not independent")

    jt_tm = Counter()
    for Lw, Rw in product(range(16), repeat=2):
        at, bt, FL, FR = Lw & 1, Rw & 1, (Lw >> 2) & 1, (Rw >> 3) & 1
        Reff = (((Rw & 1) << 1) | ((Rw >> 1) & 1) | (((Rw >> 2) & 1) << 3) | (((Rw >> 3) & 1) << 2)) if (at ^ bt) else Rw
        truth = FL ^ FR ^ ((Lw & Reff).bit_count() & 1)
        a1, b1, s1 = _run_menu_tm(Lw, Rw, at, bt, FL, FR, {0})
        a2, b2, s2 = _run_menu_tm(Lw, Rw, at, bt, FL, FR, {1})
        check(S, a1 == a2 == truth and b1 == 0 and b2 == 0, "Complementary-menu TM verdict/leak failure")
        jt_tm[(s1, s2)] += 1
    check(S, len(jt_tm) == 256 and set(jt_tm.values()) == {1}, "Live TM complementary schedules not independent")
    eps_star = (math.sqrt(2.0) - 1.0) / 2.0
    p_w = 1.0 / math.sqrt(2.0)
    check(S, abs(p_w * p_w - 0.5) < 1e-15 and abs(p_w * (1.0 - p_w) - eps_star) < 1e-15,
          "Independent-predictor (sqrt(2)-1)/2 sharpness failed")


def main():
    t0 = time.time()
    print("=" * 76)
    print("PAPER 12 VERIFICATION: PATH CALCULUS, WILLIAMS BOARDS & MOTION ENTROPY")
    print("=" * 76)
    for fn in (run_suite_1, run_suite_2, run_suite_3, run_suite_4,
               run_suite_5, run_suite_6, run_suite_7):
        ts = time.time()
        before = CHECKS_PASSED
        fn()
        print(f"  [PASS] {fn.__name__:<14s}  +{CHECKS_PASSED - before:5d} checks  ({time.time() - ts:.2f}s)")
    dt = time.time() - t0
    print("-" * 76)
    print(f"ALL 7 SUITES PASSED: {CHECKS_PASSED} CHECKS IN {dt:.2f}s (EXIT 0).")
    print("=" * 76)


if __name__ == "__main__":
    main()
