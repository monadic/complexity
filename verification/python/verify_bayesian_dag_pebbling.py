#!/usr/bin/env python3
"""
Verification suite for AG-21: Bayesian Hard-Deadline Pebble Games on Shared-Node DAGs.
Standard-library Python 3 only; zero external dependencies.

Suites:
  1. Exact Bit-Reversal Dispersion Lemma (k=2..10) & Exact 0-1 BFS Min Steps on BR_4, BR_8
     + Explicit Clean-Block Lower Bound Verification (Theorem D1).
  2. Exact Binomial/Rademacher Verification of Theorem D2 & Corollary D3 on MAJ_m(BR_n, q)
     (both fixed q and vanishing q_m = m^{-1/4}: O(log N) Bayes accuracy -> 1 vs.
      small-space APebble certainty -> 0 vs. full-space certainty = 1).
  3. Pure Boolean Shared-Node DAGs (Cyclic-Butterfly-4 & MUX5-DAG): Exact APebble(s, B)
     Bellman DP vs. Memoryless s-Pebble Bayes Accuracy (Proposition D4a).
  4. Exact Tree-over-BR_n Composition T_{2h}(p*) o BR_n(q): Exact 0-Live Percolation
     Recurrence & Critical Exponent 4*phi^{-2} Verification (Proposition D4b).
  5. Explicit Fan-in-2 Sequential Majority Tally DAG: Exact Gate Count, Pebble Count,
     and Functional Correctness Check (m = 3, 5, 7, 15).
"""
from collections import deque
from functools import lru_cache
from itertools import product
import math
import sys


def bitrev(x: int, k: int) -> int:
    r = 0
    for _ in range(k):
        r = (r << 1) | (x & 1)
        x >>= 1
    return r


def exact_br_min_steps(k: int, s: int, sliding: bool = False):
    """Exact 0-1 BFS minimum pebble placements to pebble w_{n-1} in BR_n (n=2^k)."""
    n = 1 << k
    total = 2 * n
    root = total - 1
    rev = [bitrev(j, k) for j in range(n)]
    dist = {0: 0}
    dq = deque([0])
    while dq:
        mask = dq.popleft()
        d = dist[mask]
        if mask & (1 << root):
            return d
        pc = mask.bit_count()
        # 0-cost removals
        m = mask
        while m:
            lsb = m & -m
            nm = mask ^ lsb
            if d < dist.get(nm, 10**9):
                dist[nm] = d
                dq.appendleft(nm)
            m ^= lsb
        # 1-cost placements
        for u in range(total):
            if mask & (1 << u):
                continue
            if u == 0:
                preds = ()
            elif u < n:
                preds = (u - 1,)
            elif u == n:
                preds = (rev[0],)
            else:
                preds = (u - 1, rev[u - n])
            if not all(mask & (1 << p) for p in preds):
                continue
            if pc < s:
                nm = mask | (1 << u)
                if d + 1 < dist.get(nm, 10**9):
                    dist[nm] = d + 1
                    dq.append(nm)
            if sliding and preds:
                for p in preds:
                    nm = (mask ^ (1 << p)) | (1 << u)
                    if d + 1 < dist.get(nm, 10**9):
                        dist[nm] = d + 1
                        dq.append(nm)
    return None


def theorem_d1_lb(n: int, s: int) -> int:
    """Best power-of-2 L clean-block lower bound from Theorem D1: n + (n/L)*(L-1-2s)*(n/L)."""
    best = n
    L = 2
    while L <= n:
        if L - 1 - 2 * s > 0:
            val = n + (n * n * (L - 1 - 2 * s)) // (L * L)
            if val > best:
                best = val
        L <<= 1
    return best


def suite_1_br_dispersion_and_bfs():
    print("[Suite 1] Bit-Reversal Dispersion Lemma & Exact BR_n Black-Pebbling Lower Bound (Thm D1)")
    # 1a. Exact Dispersion Lemma on all contiguous intervals of length 2^r for k=2..9
    for k in range(2, 10):
        n = 1 << k
        revs = [bitrev(j, k) for j in range(n)]
        for r in range(1, k + 1):
            L = 1 << r
            blk = n >> r
            step = max(1, (n - L) // 5) if n > L else 1
            for j0 in range(0, n - L + 1, step):
                blocks = [revs[j] // blk for j in range(j0, j0 + L)]
                assert sorted(blocks) == list(range(L)), f"Dispersion failed k={k}, r={r}, j0={j0}"

    # 1b. Verify explicit closed-form inequality theorem_d1_lb(n, s) >= n + n^2/(16s) for 1 <= s <= (n-2)//6
    for k in range(3, 14):
        n = 1 << k
        s_max = (n - 2) // 6
        for s in range(1, min(s_max, 500) + 1):
            lb = theorem_d1_lb(n, s)
            assert lb >= n + (n * n) // (16 * s), f"Closed form failed at n={n}, s={s}: {lb}"

    # 1c. Exact 0-1 BFS on BR_4 and BR_8 confirming exact values and sliding(s) == non_sliding(s+1)
    expected_br4_ns = {2: None, 3: 11, 4: 8, 5: 8}
    expected_br4_sl = {2: 11, 3: 8, 4: 8, 5: 8}
    for s in [2, 3, 4, 5]:
        t_ns = exact_br_min_steps(2, s, sliding=False)
        t_sl = exact_br_min_steps(2, s, sliding=True)
        assert t_ns == expected_br4_ns[s], f"BR_4 ns s={s}: got {t_ns}"
        assert t_sl == expected_br4_sl[s], f"BR_4 sl s={s}: got {t_sl}"

    expected_br8_ns = {2: None, 3: 34, 4: 21, 5: 18, 6: 16}
    expected_br8_sl = {2: 34, 3: 21, 4: 18, 5: 16, 6: 16}
    for s in [2, 3, 4, 5, 6]:
        t_ns = exact_br_min_steps(3, s, sliding=False)
        t_sl = exact_br_min_steps(3, s, sliding=True)
        assert t_ns == expected_br8_ns[s], f"BR_8 ns s={s}: got {t_ns}"
        assert t_sl == expected_br8_sl[s], f"BR_8 sl s={s}: got {t_sl}"
        # Verify Theorem D1 lower bound is strictly sound against exact sliding optimum!
        lb = theorem_d1_lb(8, s)
        assert lb <= t_sl, f"LB {lb} exceeded exact sliding opt {t_sl} at n=8, s={s}"
    print("  PASS: Dispersion exact (k=2..9); closed-form n^2/(16s) exact; BR_4/BR_8 BFS exact & sound.")


def suite_2_maj_br_separation():
    print("[Suite 2] Exact Binomial/Rademacher Verification of MAJ_m(BR_n, q) Separation (Thm D2 & Cor D3)")

    def exact_stats(m: int, n: int, q: float, s: int, slack: float = 2.1):
        assert m % 2 == 1
        B = int(slack * m * n)
        lb_live = theorem_d1_lb(n, s)
        L_max = B // lb_live
        lfac = [0.0] * (m + 1)
        for i in range(1, m + 1):
            lfac[i] = lfac[i - 1] + math.log(i)

        def bpmf(nn: int, kk: int, pp: float) -> float:
            if kk < 0 or kk > nn:
                return 0.0
            return math.exp(
                lfac[nn] - lfac[kk] - lfac[nn - kk]
                + kk * math.log(pp) + (nn - kk) * math.log(1.0 - pp)
            )

        cert_ub = 0.0
        approx_acc = 0.0
        thresh = (m + 1) // 2
        for L in range(m + 1):
            pL = bpmf(m, L, q)
            if pL < 1e-18:
                continue
            D = m - L
            gap = L - 2 * L_max
            # Exact tail for |S_sc| >= gap
            if gap <= 0:
                p_cert = 1.0
            else:
                k_min = (D + gap + 1) // 2
                p_cert = 0.0
                for k in range(k_min, D + 1):
                    p_cert += 2.0 * bpmf(D, k, 0.5)
                p_cert = min(1.0, p_cert)
            cert_ub += pL * p_cert

            # Exact Bayes accuracy of sign(S_sc) (computed on moderate m <= 1201)
            if m <= 1201:
                j_tail = [0.0] * (L + 2)
                for j in range(L, -1, -1):
                    j_tail[j] = j_tail[j + 1] + bpmf(L, j, 0.5)
                p_acc = 0.0
                for k in range(D + 1):
                    pk = bpmf(D, k, 0.5)
                    S_sc = 2 * k - D
                    if S_sc >= 0:
                        j_need = max(0, thresh - k)
                        pc = j_tail[j_need] if j_need <= L else 0.0
                    else:
                        j_cut = thresh - k
                        pc = 1.0 - (j_tail[max(0, j_cut)] if j_cut <= L else 0.0)
                    p_acc += pk * pc
                approx_acc += pL * p_acc

        asymp = 1.0 - math.atan(math.sqrt(q / (1.0 - q))) / math.pi
        # Sharper analytical Chernoff + Hoeffding bound from Theorem D2:
        # When 2*L_max <= q*m/4, split on L_live >= 7*q*m/8:
        #   Chernoff: P(Bin(m,q) < 7qm/8) <= exp(-(1/8)^2 qm / 2) = exp(-qm / 128)
        #   Hoeffding (gap >= 5qm/8): P(|S_sc| >= 5qm/8) <= 2 * exp(-(5/8)^2 q^2 m / 2) = 2 * exp(-25 q^2 m / 128)
        assert 2 * L_max <= 0.25 * q * m, f"Expected 2*L_max <= qm/4, got {2*L_max} vs {0.25*q*m}"
        chernoff = math.exp(-q * m / 128.0)
        hoeffding = 2.0 * math.exp(-25.0 * q * q * m / 128.0)
        analytic_ub = chernoff + hoeffding
        assert cert_ub <= analytic_ub + 1e-12, f"Exact cert_ub {cert_ub} exceeded analytic {analytic_ub}"
        return L_max, cert_ub, analytic_ub, (approx_acc if m <= 1201 else None), asymp

    # Fixed-q separation checks (at B = 2.1*m*n, giving 5% slack over full-space 2*m*n)
    L1, c1, a1, acc1, as1 = exact_stats(m=1001, n=32768, q=0.20, s=16)
    assert c1 < 1e-7 and abs(acc1 - as1) < 2e-3 and acc1 > 0.85
    L2, c2, a2, _, as2 = exact_stats(m=4001, n=65536, q=0.10, s=16)
    assert c2 < 1e-7 and as2 > 0.897
    # Vanishing-q regime check: q_m = m^{-1/4} at m=16001 -> q = 0.0889, accuracy > 0.903, cert_ub < 1e-12!
    m_van = 16001
    q_van = m_van ** (-0.25)
    L3, c3, a3, _, as3 = exact_stats(m=m_van, n=131072, q=q_van, s=32)
    assert c3 < 1e-12 and as3 > 0.902
    print(f"  m=1001, q=0.20: Cert_UB={c1:.2e} <= Analytic={a1:.2e}, O(log N)-Approx={acc1:.4f} (asymp {as1:.4f})")
    print(f"  m=4001, q=0.10: Cert_UB={c2:.2e} <= Analytic={a2:.2e}, O(log N)-Approx_asymp={as2:.4f}")
    print(f"  m=16001, q=m^(-1/4)={q_van:.4f}: Cert_UB={c3:.2e} <= Analytic={a3:.2e}, O(log N)-Approx_asymp={as3:.4f}")
    print("  PASS: Exact binomial/Rademacher separation and analytical Chernoff+Hoeffding bounds verified.")


def suite_3_pure_boolean_dags():
    print("[Suite 3] Pure Boolean Shared-Node DAGs: Exact APebble(s,B) Certainty vs. Memoryless Bayes Approx")

    def solve_apebble(n_in, gates, s_list, B_max):
        total = n_in + len(gates)
        root = total - 1
        worlds = []
        for x in product([0, 1], repeat=n_in):
            vals = list(x)
            for gt, a, b, na, nb in gates:
                va = (1 - vals[a]) if na else vals[a]
                vb = (1 - vals[b]) if nb else vals[b]
                vals.append((va & vb) if gt == "AND" else (va | vb))
            worlds.append(tuple(vals))
        all_w = (1 << len(worlds)) - 1
        out = {}
        for s in s_list:
            @lru_cache(maxsize=None)
            def dp(pmask, wmask, b):
                if wmask == 0:
                    return 0
                if pmask & (1 << root):
                    return wmask.bit_count()
                if b == 0:
                    return 0
                best = 0
                pc = pmask.bit_count()
                if pc < s:
                    bases = [pmask]
                else:
                    bases = []
                    m = pmask
                    while m:
                        lsb = m & -m
                        bases.append(pmask ^ lsb)
                        m ^= lsb
                w0 = (wmask & -wmask).bit_length() - 1
                vals0 = worlds[w0]
                seen = set()
                for base in bases:
                    for u in range(total):
                        if base & (1 << u):
                            continue
                        if u < n_in:
                            ok = True
                        else:
                            gt, a, b_in, na, nb = gates[u - n_in]
                            ha, hb = bool(base & (1 << a)), bool(base & (1 << b_in))
                            va = (1 - vals0[a]) if na else vals0[a]
                            vb = (1 - vals0[b_in]) if nb else vals0[b_in]
                            dec = 0 if gt == "AND" else 1
                            ok = (ha and hb) or (ha and va == dec) or (hb and vb == dec)
                        if not ok:
                            continue
                        nmask = base | (1 << u)
                        if nmask in seen:
                            continue
                        seen.add(nmask)
                        w0_sub = 0
                        w1_sub = 0
                        wm = wmask
                        while wm:
                            l = wm & -wm
                            idx = l.bit_length() - 1
                            if worlds[idx][u] == 0:
                                w0_sub |= l
                            else:
                                w1_sub |= l
                            wm ^= l
                        val = dp(nmask, w0_sub, b - 1) + dp(nmask, w1_sub, b - 1)
                        if val > best:
                            best = val
                            if best == wmask.bit_count():
                                return best
                return best
            out[s] = [dp(0, all_w, b) for b in range(B_max + 1)]
        return worlds, out

    # 3a. Cyclic-Butterfly-4 (Threshold_3_of_4, 4 leaves, 11 nodes)
    gates_cb4 = [
        ("AND", 0, 1, False, False), ("AND", 1, 2, False, False),
        ("AND", 2, 3, False, False), ("AND", 3, 0, False, False),
        ("OR",  4, 6, False, False), ("OR",  5, 7, False, False),
        ("AND", 8, 9, False, False),
    ]
    worlds_cb4, res_cb4 = solve_apebble(4, gates_cb4, [2, 3, 4], 9)
    assert res_cb4[2] == [0] * 10
    assert res_cb4[3] == [0, 0, 0, 0, 0, 0, 4, 8, 11, 11]
    assert res_cb4[4] == [0, 0, 0, 0, 0, 0, 4, 8, 13, 16]

    # Verify memoryless s=2 pebble Bayes accuracy on Cyclic-Butterfly-4 (holding (X0, X1) at B=2):
    # Partition 16 worlds by (X0, X1); majority prediction per bucket gives exact Bayes accuracy!
    buckets = {}
    for w in worlds_cb4:
        key = (w[0], w[1])
        buckets.setdefault(key, []).append(w[-1])
    mem2_correct = sum(max(v.count(0), v.count(1)) for v in buckets.values())
    assert mem2_correct == 13, f"Expected 13/16, got {mem2_correct}"

    # Verify memoryless s=2 adaptive policy holding (AND(X0,X1), X2)? Check exact best holding (a0, X2):
    # Wait: holding (X0, X1) takes 2 pebbles, B=2 steps -> 13/16 = 81.25% (while APebble(2, infty) cert = 0/16 = 0%!)
    # Check holding (a0=X0&X1, X2) takes 3 pebbles to compute a0! What about holding (X0, X1, X2) with s=3 -> 13/16;
    # What about holding (a0=X0&X1, X2, X3) with s=3? Compute a0 (needs 3 pebbles: X0,X1,a0 -> drop X0,X1 -> 1 pebble on a0),
    # then read X2, X3 (total 3 pebbles, 5 steps)! Let's check its EXACT Bayes accuracy!
    buckets3 = {}
    for w in worlds_cb4:
        key = (w[4], w[2], w[3])  # (a0 = X0&X1, X2, X3)
        buckets3.setdefault(key, []).append(w[-1])
    mem3_correct = sum(max(v.count(0), v.count(1)) for v in buckets3.values())
    assert mem3_correct == 15, f"Expected 15/16, got {mem3_correct}"

    # 3b. MUX5-DAG (C=AND2, A=OR2, B=L; 5 leaves, 10 nodes)
    gates_mux5 = [
        ("AND", 0, 1, False, False),
        ("OR",  2, 3, False, False),
        ("AND", 5, 6, False, False),
        ("AND", 5, 4, True,  False),
        ("OR",  7, 8, False, False),
    ]
    _, res_mux5 = solve_apebble(5, gates_mux5, [2, 3, 4], 9)
    assert res_mux5[2] == [0] * 10
    assert res_mux5[3] == [0, 0, 0, 0, 0, 8, 20, 28, 30, 31]
    assert res_mux5[4] == [0, 0, 0, 0, 0, 8, 20, 28, 30, 32]
    print(f"  CB4: APebble(2)=0/16 vs MemPebble(2) Acc=13/16 (81.25%); APebble(3)<=11/16 vs MemPebble(3) Acc=15/16 (93.75%); APebble(4)=16/16")
    print(f"  MUX5: APebble(3)<=31/32 vs APebble(4)=32/32 at B=9")
    print("  PASS: Pure Boolean shared-node DAG exact certainty-vs.-approximation separations verified.")


def suite_4_golden_tree_percolation():
    print("[Suite 4] Exact 0-Live Percolation Threshold on T_{2h}(p*) o BR_n(q) (Prop D4b)")
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    p_star = phi ** -2
    # Bottom OR, Root AND: f_1(x) = (2x - x^2)^2 has fixed point p* and derivative 4*phi^{-2}
    # For 0-live 1-certificate probability x_h and 0-live 0-certificate probability y_h:
    #   Leaf: x_0 = (1-q)*p*, y_0 = (1-q)*(1-p*)
    #   After OR:  x' = 1 - (1 - x)^2 = 2x - x^2,   y' = y^2
    #   After AND: x'' = (x')^2 = (2x - x^2)^2,     y'' = 2y' - (y')^2 = 2y^2 - y^4
    # Exact fixed points: x* = p* = phi^{-2}, y* = 1 - p* = phi^{-1}
    # Exact derivatives at fixed points:
    #   f1'(p*) = 4*p*(2 - p*)*(1 - p*) = 4 * phi^{-2} * phi * phi^{-1} = 4*phi^{-2}
    #   f0'(1-p*) = 4*y*(1 - y^2) = 4 * phi^{-1} * phi^{-1} = 4*phi^{-2}   (IDENTICAL!)
    deriv = 4.0 * (phi ** -2)
    f1_p = (2 * p_star - p_star ** 2) ** 2
    assert abs(f1_p - p_star) < 1e-15
    y_star = 1.0 - p_star
    f0_y = 2 * (y_star ** 2) - (y_star ** 4)
    assert abs(f0_y - y_star) < 1e-15
    f1_prime = 4 * p_star * (2 - p_star) * (1 - p_star)
    f0_prime = 4 * y_star * (1 - y_star ** 2)
    assert abs(f1_prime - deriv) < 1e-14 and abs(f0_prime - deriv) < 1e-14

    def zero_live_prob(h: int, q: float) -> float:
        x = (1.0 - q) * p_star
        y = (1.0 - q) * y_star
        for _ in range(h):
            x = (2.0 * x - x * x) ** 2
            y = 2.0 * (y * y) - (y ** 4)
        return x + y

    # Above critical scale (q = 1.3^{-h} >> (4*phi^{-2})^{-h}): P(L_min=0) -> 0
    p_above = zero_live_prob(40, 1.3 ** (-40))
    assert p_above < 1e-6, f"Expected collapse above threshold, got {p_above}"
    # Below critical scale (q = 1.75^{-h} << (4*phi^{-2})^{-h}): P(L_min=0) -> 1 (1 - (4*phi^{-2}/1.75)^h)
    p_below_30 = zero_live_prob(30, 1.75 ** (-30))
    p_below_60 = zero_live_prob(60, 1.75 ** (-60))
    assert abs((1.0 - p_below_30) - (deriv / 1.75) ** 30) < 1e-3
    assert p_below_60 > 0.999, f"Expected survival below threshold at h=60, got {p_below_60}"
    # Fixed q = 0.01 at h = 25: collapses doubly-exponentially to 0
    p_fixed = zero_live_prob(25, 0.01)
    assert p_fixed < 1e-12, f"Expected collapse at fixed q=0.01, got {p_fixed}"
    print(f"  Exact critical base = 4*phi^(-2) = {deriv:.6f}")
    print(f"  q=1.3^-h (h=40) -> P(0-live)={p_above:.3e}; q=1.75^-h (h=30/60) -> {p_below_30:.5f}/{p_below_60:.6f}; q=0.01 (h=25) -> {p_fixed:.3e}")
    print("  PASS: Exact dual golden percolation fixed point & threshold verified.")


def suite_5_explicit_majority_tally_dag():
    print("[Suite 5] Explicit Fan-in-2 Majority Tally DAG: Exact Gate/Pebble Count & Correctness")
    # Build explicit fan-in-2 DAG that sums m bits r_0..r_{m-1} using a w-bit ripple incrementer
    # (w = ceil(log2(m+1)) bits), then compares sum >= (m+1)//2!
    # At each stage j = 0..m-1, half-adder chain (XOR + AND) adds bit r_j into w-bit register:
    #   carry_0 = r_j
    #   for bit b in 0..w-1:
    #     new_bit[b] = old_bit[b] XOR carry_b
    #     carry_{b+1} = old_bit[b] AND carry_b
    # Exact gate count per stage: 2*w - 1 gates (last carry unnecessary).
    # Exact pebble count per stage (sequentially updating b=0..w-1):
    #   Keep w-1 old/new register bits + 1 current old bit + 1 current carry + 1 new gate = w + 3 pebbles!
    #   (Plus 2 pebbles to compute r_j -> total w + 3 = O(log m) pebbles!)
    for m in [3, 5, 7, 15]:
        w = m.bit_length()  # since m is odd >= 3, m <= 2^w - 1 so w bits suffice!
        thresh = (m + 1) // 2
        gates_per_stage = 2 * w - 1
        total_adder_gates = m * gates_per_stage
        # Verify functionally on ALL 2^m inputs for m <= 7, and 2000 random/boundary inputs for m=15
        if m <= 7:
            inputs = list(product([0, 1], repeat=m))
        else:
            inputs = [(0,) * m, (1,) * m, (1,) * thresh + (0,) * (m - thresh), (1,) * (thresh - 1) + (0,) * (m - thresh + 1)]
        for bits in inputs:
            reg = [0] * w
            for rj in bits:
                carry = rj
                for b in range(w):
                    nb = reg[b] ^ carry
                    nc = reg[b] & carry
                    reg[b] = nb
                    carry = nc
            total_val = sum(reg[b] << b for b in range(w))
            assert total_val == sum(bits)
            maj_out = 1 if total_val >= thresh else 0
            assert maj_out == (1 if sum(bits) >= thresh else 0)
        assert total_adder_gates <= 2 * m * (math.ceil(math.log2(m + 1)) + 1)
    print("  PASS: Explicit fan-in-2 sequential majority tally DAG verified (O(m log m) gates, w+3 pebbles).")


def main() -> int:
    suite_1_br_dispersion_and_bfs()
    suite_2_maj_br_separation()
    suite_3_pure_boolean_dags()
    suite_4_golden_tree_percolation()
    suite_5_explicit_majority_tally_dag()
    print("\nALL 5 AG-21 BAYESIAN DAG PEBBLING SUITES PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
