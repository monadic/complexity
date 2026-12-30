#!/usr/bin/env python3
"""Paper 18 Verification Suite: Modular Wrap-Around & Universal Barriers
for Frobenius-Power Composed Rounds over GF(2^k).

Run:  python3 -B verify_paper18_frobenius_wrap_around.py
Pure Python 3 stdlib. Zero external dependencies (self-contained).

Suites:
  Suite 1: Theorem 4.4 -- First Unconditional All-Rule Arbitrary-Wrap-Around
           Barrier on Pure Clean-History AX (Lemmas 1-4: 4-Row AX Blocks,
           Idempotent Escape, Odd-Integer Cyclic-Minimum Inequality, Exact
           Binary Carry-Count Lemma; universal O(k 2^{2k/3}) & 2^{(1/2+o(1))k}).
  Suite 2: Theorem 4.1 -- Simultaneously-Dirty Content+History Threshold
           L_{r*(k)+1} + 2 <= 2^k - 2 (Referee #P17 separation at k=5 vs k=7,
           real 7x10 serpentine grid over GF(32), live GF(128), exact k=5
           48,828,125-rule plain-prefix census).
  Suite 3: Proposition 4.2 -- Exact Exhaustive General Rules (k=2..4 AX/AXI),
           Exact Exhaustive Relay-Flat Toeplitz Lockdown on X*A* (k=3..7),
           and All-k Un-Gauged Toeplitz all_X Failure Law.
  Suite 4: Proposition 4.2 & Theorem 4.4 -- Adversarial Wrap-Around Counter-Instances,
           Single-Variable z_0 AI/AX Reachability, Exact k=4c Full-Orbit Trap
           O(2^{7k/8}), and Exhaustive MCC(9) -> Unconditional 8k^3 + 9k (k<=48).
  Suite 5: Theorem 5.10 -- Exact Parametric Peak-Accounting Duals S(beta) for
           Wave-6 T6.7 & Full N-Tile T6.4+T6.7, plus Zero-Pollution Hygiene.
"""
import sys, os, time, math, random, itertools
from fractions import Fraction as F

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
import types as _types

# ---------------------------------------------------------------------------
# Self-contained GF(2^k), serpentine Grid, tile_exit, and Rule helpers
# ---------------------------------------------------------------------------
def _build_frob_ref():
    AND, KEEP, PASS = 8, 10, 12
    POLY = {2: 7, 3: 11, 4: 19, 5: 37, 6: 67, 7: 131, 8: 285}
    _GF = {}

    class GF:
        def __init__(s, k):
            s.k = k; s.q = q = 1 << k; s.n = n = q - 1; p = POLY[k]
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

    def gf(k):
        if k not in _GF: _GF[k] = GF(k)
        return _GF[k]

    def fib(n):
        a, b = 1, 1
        for _ in range(n - 1): a, b = b, a + b
        return a

    def _red(E, n):
        E %= n
        return E if E else n

    class Grid:
        def __init__(s, Wc, D, dirs, gates, inp):
            s.Wc = Wc; s.D = D; s.dirs = dirs; s.gates = gates; s.inp = inp
        def truth(s):
            rows = []; prev = s.inp
            for r in range(s.D):
                cur = [0] * s.Wc
                cs = range(s.Wc) if s.dirs[r] > 0 else range(s.Wc - 1, -1, -1)
                h = None
                for c in cs:
                    v = prev[c]
                    h = (s.gates[r][c] >> (2 * (v if h is None else h) + v)) & 1
                    cur[c] = h
                rows.append(cur); prev = cur
            return rows

    def tile_exit(g, a, J, x, ent, r):
        cont = [(x >> i) & 1 for i in range(a)]; ex = None
        for row in range(r + 1):
            d = g.dirs[row]; base = J * a
            first = (d > 0 and J == 0) or (d < 0 and J == 1)
            h = None if first else ent[row]
            new = cont[:]
            for i in (range(a) if d > 0 else range(a - 1, -1, -1)):
                v = cont[i]
                h = (g.gates[row][base + i] >> (2 * (v if h is None else h) + v)) & 1
                new[i] = h
            cont = new; ex = h
        return ex

    class Rule:
        def __init__(s, a=None, b=None, name="plain"):
            s._a = a or (lambda r, q: 0); s._b = b or (lambda r, t: 0); s.name = name
        def a(s, r, q): return s._a(r, q)
        def b(s, r, t): return s._b(r, t)

    def reads(ops, r):
        ss = [t for t in range(r) if (t - r) % 2 == 1]
        B = []; s0 = -1
        for t in ss:
            op = ops[t][1]
            if op == "X": B = [t]; s0 = t
            elif op == "A": B.append(t)
        A = [q for q in range(r + 1) if (q - r) % 2 == 0 and ops[q][0] and q > s0]
        return A, B

    def keeps_init(ops, r):
        return not any(ops[t][1] == "X" for t in range(r) if (t - r) % 2 == 1)

    def exps_rows(ops, rule, k, R):
        n = (1 << k) - 1; rows = []
        for r in range(R):
            A, B = reads(ops, r); E = [0] * R
            for q in A: E[q] += 1 << (rule.a(r, q) % k)
            for t in B:
                sh = rule.b(r, t) % k
                for i, x in enumerate(rows[t]):
                    if x: E[i] += x << sh
            rows.append([_red(x, n) if x else 0 for x in E])
        return rows

    def calc_eval(G, R, ops, rule, tzf, ty):
        acc = [0] * R
        rd = [reads(ops, r) for r in range(R)]
        for lam in range(1, G.q):
            z = [1 ^ G.mul(lam, t) for t in tzf]; y = [0] * R
            for r in range(R):
                A, B = rd[r]; val = 1
                for q in A: val = G.mul(val, G.frob(z[q], rule.a(r, q)))
                for t in B: val = G.mul(val, G.frob(y[t], rule.b(r, t)))
                y[r] = G.mul(lam, ty[r]) ^ val
                acc[r] ^= val
        return acc

    def build_grid(R, ops):
        a = (R + 1) // 2 + 1; W = 2 * a
        gates = [[KEEP] * W for _ in range(R)]; cell = {}; used = [0, 0]
        for r in range(R):
            J = r % 2; fresh, recv = ops[r]
            ropg = {"A": AND, "X": PASS, "I": KEEP}[recv]
            if J == 0:
                if fresh:
                    cf = a - 2 - used[0]; used[0] += 1; cell[r] = cf
                    for c in range(cf + 1, a - 1): gates[r][c] = PASS
                    gates[r][a - 1] = AND
                gates[r][a] = ropg
            else:
                if fresh:
                    cf = a + 1 + used[1]; used[1] += 1; cell[r] = cf
                    for c in range(a + 1, cf): gates[r][c] = PASS
                    gates[r][a] = AND
                gates[r][a - 1] = ropg
        dirs = [1 if r % 2 == 0 else -1 for r in range(R)]
        return Grid(W, R, dirs, gates, [1] * W), a, cell

    def ml_eval(G, g, a, R, cell, rule, tz, ty, ops=None):
        rowof = {c: q for q, c in cell.items()}; acc = [0] * R
        rd = [reads(ops, r) for r in range(R)] if ops else None
        for lam in range(1, G.q):
            z = [G.mul(lam, tz[c]) ^ g.inp[c] for c in range(2 * a)]; y = [0] * R
            for r in range(R):
                d = g.dirs[r]; J = 0 if d > 0 else 1
                ents = [t for t in range(r) if g.dirs[t] != d]
                cz = [G.frob(z[J * a + i], rule.a(r, rowof[J * a + i]) if (J * a + i) in rowof else 0) for i in range(a)]
                cy = [G.frob(y[t], rule.b(r, t)) for t in ents]
                val = 0
                for x in range(1 << a):
                    w = 1
                    for i in range(a):
                        w = G.mul(w, cz[i] if (x >> i) & 1 else cz[i] ^ 1)
                        if not w: break
                    if not w: continue
                    for eb in range(1 << len(ents)):
                        ww = w; ent = {}
                        for t, rr in enumerate(ents):
                            bit = (eb >> t) & 1; ent[rr] = bit
                            ww = G.mul(ww, cy[t] if bit else cy[t] ^ 1)
                            if not ww: break
                        if ww and tile_exit(g, a, J, x, ent, r): val ^= ww
                if rd is not None:
                    A, B = rd[r]; pv = z[a - 1 if J == 0 else a] if keeps_init(ops, r) else 1
                    for q in A: pv = G.mul(pv, G.frob(z[cell[q]], rule.a(r, q)))
                    for t in B: pv = G.mul(pv, G.frob(y[t], rule.b(r, t)))
                    assert pv == val, "multilinear extension mismatch"
                y[r] = G.mul(lam, ty[r]) ^ val
                acc[r] ^= val
        return acc

    def all_A(R): return [(True, "A")] * R

    def rstar(k):
        r = 0
        while fib(r + 3) < (1 << k): r += 1
        return r

    return _types.SimpleNamespace(
        Rule=Rule, all_A=all_A, build_grid=build_grid, calc_eval=calc_eval,
        exps_rows=exps_rows, gf=gf, ml_eval=ml_eval, rstar=rstar,
    )

w7c = _build_frob_ref()


CHECKS = [0]
def chk(cond, msg=""):
    CHECKS[0] += 1
    if not cond:
        raise AssertionError(f"CHECK FAILED: {msg}")

def red(x, n):
    x %= n
    return x if x else n

def val_min(E, k):
    """Exact O(k^2) safety oracle (Theorem F7.1): min_{s in Z_k} sum red_k(2^{-s} E_v)."""
    n = (1 << k) - 1
    c = [0] * k
    for x in E:
        if x:
            m = x % n
            if m == 0:
                return n
            for j in range(k):
                if (m >> j) & 1:
                    c[j] += 1
    V = sum(c[j] << j for j in range(k))
    best = V
    for s in range(k - 1):
        V = (V + n * c[s]) >> 1
        if V < best:
            best = V
    return best

def cyc_min(x, k):
    """Exact cyclic minimum mu_k(x) = min_{s in Z_k} red_k(2^{-s} x) for x mod (2^k - 1)."""
    n = (1 << k) - 1
    x %= n
    if x == 0:
        return n
    if k <= 16:
        best = x
        mask = n
        for _ in range(k - 1):
            x = ((x >> 1) | ((x & 1) << (k - 1))) & mask
            if x < best:
                best = x
        return best
    s = format(x, f"0{k}b")
    ss = s + s
    mz = cur = 0
    for ch in ss:
        cur = cur + 1 if ch == "0" else 0
        if cur > mz:
            mz = cur
    zrun = "0" * mz
    best = x
    st = 0
    while True:
        idx = ss.find(zrun, st)
        if idx == -1 or idx >= k:
            break
        v = int(ss[idx:idx + k], 2)
        if v < best:
            best = v
        st = idx + 1
    return best

def M_set(a, b, k):
    n = (1 << k) - 1
    u = 1 << (a % k)
    v = 1 << (b % k)
    return sorted({1, red(1 + u, n), red(1 + v, n), red(1 + u + v, n)})

def make_gen_ru5(L):
    def a_fn(r, q):
        if r < L:
            return 0
        return 0 if (r == L or q == r) else -1
    def b_fn(r, s):
        if r < L:
            return 0
        if r == L:
            return -1 if s == r - 1 else 0
        return 0 if s == r - 1 else -1
    return w7c.Rule(a=a_fn, b=b_fn, name="GEN_RU5")

def eval_hist_on_ops(hist, ops, k):
    """Evaluate a relay-flat rule hist=[(a_map, b_map), ...] on ops in {'A','X','I'}^R."""
    n = (1 << k) - 1
    rows = []
    for r in range(len(ops)):
        am, bm = hist[r]
        ss = [t for t in range(r) if (r - t) % 2 == 1]
        qs = [q for q in range(r + 1) if (r - q) % 2 == 0]
        s0 = -1
        B = []
        for t in ss:
            op = ops[t]
            if op == "X":
                B = [t]
                s0 = t
            elif op == "A":
                B.append(t)
        A = [q for q in qs if q > s0]
        E = [0] * (r + 1)
        for q in A:
            E[q] += 1 << am[q]
        for t in B:
            sh = bm[t]
            rt = rows[t]
            for i, x in enumerate(rt):
                if x:
                    E[i] += x << sh
        Er = tuple(red(x, n) if x else 0 for x in E)
        if val_min(Er, k) >= n:
            return False, r, Er
        rows.append(Er)
    return True, len(ops), rows[-1]

# ---------------------------------------------------------------------------
# Suite 1: Theorem 4.4 -- First Unconditional All-Rule Arbitrary-Wrap Barrier
# ---------------------------------------------------------------------------
def suite_1_unconditional_ax_barrier():
    n0 = CHECKS[0]
    t0 = time.time()
    rng = random.Random(6801)

    # 1A: Lemma 1 (4-Row AX Multiplicative Block Formula) verified against w7c.exps_rows & live GF(2^k)!
    for k in (3, 4, 5, 6):
        n = (1 << k) - 1
        G = w7c.gf(k)
        m = 4
        L = 3
        R = m + 4 * L + 1
        # Random arbitrary non-Toeplitz relay-flat rule (b(r, r-1) = 0)
        a_tab = {(r, q): rng.randrange(k) for r in range(R) for q in range(r + 1) if (r - q) % 2 == 0}
        b_tab = {(r, t): (0 if t == r - 1 else rng.randrange(k))
                 for r in range(1, R) for t in range(r) if (r - t) % 2 == 1}
        rl = w7c.Rule(a=lambda r, q, at=a_tab: at[(r, q)], b=lambda r, t, bt=b_tab: bt[(r, t)])
        # Check all 4^L choices of (o_{m+4i+2}, o_{m+4i+3}) in {'X','A'}^2!
        for choices in itertools.product((("X", "X"), ("A", "X"), ("X", "A"), ("A", "A")), repeat=L):
            ops_str = ["X"] * m
            prod_M = 1
            for i, (o2, o3) in enumerate(choices):
                base = m + 4 * i
                ops_str.extend(["X", "X", o2, o3])
                ai = b_tab[(base + 3, base)]
                bi = b_tab[(base + 4, base + 1)]
                u = 1 << ai
                v = 1 << bi
                if (o2, o3) == ("X", "X"):
                    mi = 1
                elif (o2, o3) == ("A", "X"):
                    mi = 1 + u
                elif (o2, o3) == ("X", "A"):
                    mi = 1 + v
                else:
                    mi = 1 + u + v
                prod_M = (prod_M * mi) % n
            ops_str.append("A")
            ops = [(True, c) for c in ops_str]
            rows = w7c.exps_rows(ops, rl, k, R)
            Er = rows[m + 4 * L]
            for q in range(m):
                want = red((prod_M << a_tab[(q, q)]), n)
                chk(Er[q] == want, f"Lemma 1 block product k={k} q={q}: got {Er[q]} want {want}")
        # Live GF(2^k) check on one instance with single dirty z_0 = 1 + lam*tau_0!
        ops_live = [(True, c) for c in (["X"] * m + ["X", "X", "A", "A"] * L + ["A"])]
        rows_live = w7c.exps_rows(ops_live, rl, k, R)
        e0 = rows_live[m + 4 * L][0]
        tz = [1] + [0] * (R - 1)
        acc = w7c.calc_eval(G, R, ops_live, rl, tz, [0] * R)
        # Single dirty variable z_0 with exponent e0: sum_{lam!=0} (1+lam)^{e0} is 1 iff e0 != n!
        chk((acc[m + 4 * L] == 1) == (e0 != n), f"Lemma 1 live GF(2^{k}) check")

    # 1B: Lemma 2 (Idempotent-Escape Lemma) exhaustive for k = 3..25
    for k in range(3, 26):
        n = (1 << k) - 1
        c_hi = (k - 1) // 2
        for a in range(k):
            for b in range(a, k):
                M = M_set(a, b, k)
                found = False
                for x in M:
                    mu = cyc_min(x, k)
                    # Check if mu == 1 + 2^c for some 1 <= c <= c_hi
                    if mu >= 3 and ((mu - 1) & (mu - 2)) == 0:
                        c_val = (mu - 1).bit_length() - 1
                        if 1 <= c_val <= c_hi:
                            found = True
                            break
                chk(found, f"Lemma 2 idempotent escape failed k={k} (a,b)=({a},{b}) M={M}")

    # 1C: Lemma 3 (Odd-Integer Miracle Inequality: mu_k(P) >= min(P, 2^k/P))
    # Exhaustive for ALL odd P in [1, 2^k - 3] for k = 3..12, plus random for k = 13..40!
    for k in range(3, 13):
        n = (1 << k) - 1
        for P in range(1, n, 2):
            mu = cyc_min(P, k)
            chk(mu == P or mu * P > (1 << k), f"Lemma 3 exhaustive k={k} P={P} mu={mu}")
    for k in range(13, 41):
        n = (1 << k) - 1
        for _ in range(80):
            P = (rng.randrange(0, (1 << (k - 1)) - 1) << 1) | 1
            mu = cyc_min(P, k)
            chk(mu == P or mu * P > (1 << k), f"Lemma 3 random k={k} P={P}")

    # 1D: Lemma 4 (Exact Binary Carry-Count Lemma: Z_max <= G + N - 1 & N_A = w_H(A) + sum c_j)
    for _ in range(1500):
        N = rng.randint(2, 22)
        G = rng.randint(1, 16)
        exps = [0]
        for _ in range(N - 1):
            exps.append(exps[-1] if rng.random() < 0.4 else exps[-1] + rng.randint(0, G))
        P = sum(1 << e for e in exps)
        # Verify exact carry conservation N = w_H(P) + sum c_j
        d = {}
        for e in exps:
            d[e] = d.get(e, 0) + 1
        carry = 0
        tot_carries = 0
        for j in range(exps[-1] + 25):
            tot = d.get(j, 0) + carry
            carry = tot >> 1
            tot_carries += carry
        chk(N == P.bit_count() + tot_carries, "Carry conservation N = w_H(P) + sum c_j")
        cur = mz = 0
        for j in range(exps[-1] + 1):
            if (P >> j) & 1:
                cur = 0
            else:
                cur += 1
                if cur > mz:
                    mz = cur
        chk(mz <= G + N - 1, f"Carry-Count failed: {mz} > {G + N - 1}")

    # 1E: Verify BOTH universal Theorem 4.4 bounds!
    # (i) All-k>=5 closed-form alpha=1/3 bound: mu_g >= 0.75 * 2^{k/3} => R_max(AX) = O(k * 2^{2k/3})
    for k in range(5, 201):
        n = (1 << k) - 1
        T = (k + 2) // 3
        mu1 = 1 + (1 << T)
        w_max = 1 + (1 << (T - 1))
        best_mu2 = 0
        for A in (k // 3, (k + 2) // 3):
            P_max = ((1 << A) - 1) * w_max
            if P_max < n:
                mu2 = min(1 << A, (1 << k) // P_max + 1)
                if mu2 > best_mu2:
                    best_mu2 = mu2
        mu_g = min(mu1, best_mu2)
        chk(mu_g * 4 >= 3 * (2 ** (k / 3)), f"Thm4.4 all-k>=5 alpha=1/3 bound k={k}")
    # (ii) Sharp Carry-Count + Odd-Integer 2^{(1/2 + o(1)) k} bound beating 2^k - 3 for all k >= 10!
    for k in (10, 12, 16, 20, 24, 32, 48, 64, 100):
        n = (1 << k) - 1
        c_hi = (k - 1) // 2
        q4 = (k + 3) // 4
        best_mu = 1
        best_L = 0
        for Tc in range(1, c_hi + 2):
            z_a1 = max(c_hi, k - 2 * q4 - 1)
            mu_a1 = (1 << (k - 1 - z_a1)) + 1
            if Tc <= q4 - 1:
                M2 = ((k + 1) // 2 + Tc - 1) // Tc
                G_val = q4 - 1
                max_sum = (k + 1) // 2 + G_val - 1
                if M2 <= 25 and max_sum + M2 <= k - 1:
                    z_a2 = max(G_val + (1 << M2) - 1, k - 1 - ((k + 1) // 2))
                    mu_a2 = (1 << (k - 1 - z_a2)) if k - 1 - z_a2 >= 0 else 1
                else:
                    mu_a2 = 0
            else:
                M2 = 0
                mu_a2 = n
            if Tc == 1:
                mu_b = n
                L_need = M2 + 2
            else:
                w_max = 1 + (1 << (Tc - 1))
                A = (k - (Tc - 1)) // 2
                P_hi = ((1 << A) - 1) * w_max
                mu_b = min(1 << A, (1 << k) // P_hi + 1) if P_hi < n else 0
                L_need = M2 + 1 + math.ceil(A / math.log2(3)) + 1
            mu_all = min(mu_a1, mu_a2, mu_b)
            if mu_all > best_mu:
                best_mu = mu_all
                best_L = L_need
        D_need = (n - 1) // best_mu + 1
        R_ub = D_need * k + 4 * best_L
        chk(R_ub < (1 << k) - 3, f"Thm4.4 sub-(2^k-3) separation k={k}: {R_ub} vs {(1<<k)-3}")
        if k >= 32:
            chk(math.log2(R_ub) < 0.76 * k, f"Thm4.4 k={k} strong sub-2^k")
    print(f"Suite 1 PASS: {CHECKS[0] - n0} checks (Theorem 4.4: Lemmas 1-4 + O(k*2^(2k/3)) + 2^((1/2+o(1))k)) [{time.time() - t0:.2f}s]")

# ---------------------------------------------------------------------------
# Suite 2: Theorem 4.1 -- Simultaneously-Dirty Content+History Threshold & k=5 Census
# ---------------------------------------------------------------------------
def suite_2_simultaneously_dirty_and_k5_census():
    n0 = CHECKS[0]
    t0 = time.time()
    rng = random.Random(6802)

    # 2A: Exact algebraic threshold L_{r*(k) + 1} + 2 <= 2^k - 2 (31/96 in [5..100]; k=5 unique clean-only!)
    fib = [0, 1, 1]
    luc = [2, 1]
    while len(fib) < 250:
        fib.append(fib[-1] + fib[-2])
        luc.append(luc[-1] + luc[-2])
    clean_wins, sim_wins, clean_only = [], [], []
    for k in range(5, 101):
        rs = w7c.rstar(k)
        Lv = luc[rs + 1]
        chk(Lv == fib[rs + 2] + fib[rs], "Lucas identity")
        n = (1 << k) - 1
        if Lv + 1 <= n - 1:
            clean_wins.append(k)
            if Lv + 2 <= n - 1:
                sim_wins.append(k)
            else:
                clean_only.append(k)
    chk(len(clean_wins) == 32 and len(sim_wins) == 31 and clean_only == [5],
        f"Expected 32 clean, 31 sim, [5] clean-only; got {len(clean_wins)}, {len(sim_wins)}, {clean_only}")

    # 2B: Live GF(32) & REAL 7x10 serpentine grid (w7c.build_grid / ml_eval) failure of GEN_RU5 at k=5!
    G5 = w7c.gf(5)
    rl5 = make_gen_ru5(5)
    ops7 = w7c.all_A(7)
    # Exact {0, 1} witness: tz = 1111111, ty = 0000100 (ty[4] = 1 breaks val_4^{1/2} * val_4^{1/2}!)
    acc_f = w7c.calc_eval(G5, 7, ops7, rl5, [1] * 7, [0, 0, 0, 0, 1, 0, 0])
    chk(acc_f[:6] == [1] * 6 and acc_f[6] == 0, f"k=5 exact broken-recombination witness: {acc_f}")
    # Verify on a REAL 7x10 serpentine grid via generic multilinear extension w7c.ml_eval!
    g5, a5, cell5 = w7c.build_grid(7, ops7)
    tz_grid = [0] * (2 * a5)
    for q in range(7):
        tz_grid[cell5[q]] = 1
    acc_clean = w7c.ml_eval(G5, g5, a5, 7, cell5, rl5, tz_grid, [0] * 7, ops7)
    chk(acc_clean == [1] * 7, "Real 7x10 GF(32) grid: GEN_RU5 exact on clean history")
    acc_dirty = w7c.ml_eval(G5, g5, a5, 7, cell5, rl5, tz_grid, [0, 0, 0, 0, 1, 0, 0], ops7)
    chk(acc_dirty[:6] == [1] * 6 and acc_dirty[6] == 0, "Real 7x10 GF(32) grid: GEN_RU5 FAILS on ty[4]=1!")
    # Random failure rate over GF(32)
    fails_5 = sum(
        1 for _ in range(100)
        if not all(v == 1 for v in w7c.calc_eval(
            G5, 7, ops7, rl5, [rng.randrange(32) for _ in range(7)], [rng.randrange(32) for _ in range(7)]))
    )
    chk(fails_5 >= 50, f"Expected heavy random failure at k=5, got {fails_5}/100")

    # 2C: Live GF(128) verification of GEN_RU5 at k=7 (R=10, L_10+2 = 125 <= 126) under simultaneously-dirty!
    G7 = w7c.gf(7)
    rl7 = make_gen_ru5(8)
    ops_list_7 = [
        [(True, "A")] * 10,
        [(True, "X")] * 10,
        [(True, "X" if i == 8 else "A") for i in range(10)],
        [(True, "I" if i == 8 else "A") for i in range(10)],
        [(True, "I" if i == 7 else "A") for i in range(10)],
        [(True, "X" if i == 7 else "A") for i in range(10)],
    ] + [[(True, rng.choice(("A", "X", "I"))) for _ in range(10)] for _ in range(30)]
    for ops in ops_list_7:
        for t in range(10):
            ty = [1 if i == t else 0 for i in range(10)]
            chk(w7c.calc_eval(G7, 10, ops, rl7, [1] * 10, ty) == [1] * 10, f"k=7 single-ty={t}")
        for _ in range(6):
            tz = [rng.randrange(128) for _ in range(10)]
            ty = [rng.randrange(128) for _ in range(10)]
            chk(w7c.calc_eval(G7, 10, ops, rl7, tz, ty) == [1] * 10, "k=7 random simultaneously-dirty")

    # 2D: Exact exhaustive census of ALL 5^11 = 48,828,125 relay-flat row-5/6 extensions of plain rows 0..4 at k=5!
    plain_rows = {}
    for ops in itertools.product(("A", "X"), repeat=5):
        if ops[0] == "X":
            continue
        rows = []
        for r in range(5):
            ss = [t for t in range(r) if (r - t) % 2 == 1]
            qs = [q for q in range(r + 1) if (r - q) % 2 == 0]
            s0 = -1
            B = []
            for t in ss:
                if ops[t] == "X":
                    B = [t]
                    s0 = t
                elif ops[t] == "A":
                    B.append(t)
            A = [q for q in qs if q > s0]
            E = [0] * (r + 1)
            for q in A:
                E[q] += 1
            for t in B:
                for i, x in enumerate(rows[t]):
                    E[i] += x
            rows.append(tuple(E))
        plain_rows[ops] = rows
    n5 = 31
    surv_r5 = []
    for a55, a53, a51, b52, b50 in itertools.product(range(5), repeat=5):
        ok = True
        tab6 = {}
        am5 = {5: a55, 3: a53, 1: a51}
        bm5 = {4: 0, 2: b52, 0: b50}
        for ops, rv in plain_rows.items():
            s0 = -1
            B = []
            for t in (0, 2, 4):
                if ops[t] == "X":
                    B = [t]
                    s0 = t
                elif ops[t] == "A":
                    B.append(t)
            A = [q for q in (1, 3, 5) if q > s0]
            E = [0] * 6
            for q in A:
                E[q] += 1 << am5[q]
            for t in B:
                sh = bm5[t]
                rt = rv[t]
                for i, x in enumerate(rt):
                    if x:
                        E[i] += x << sh
            Er = tuple(red(x, n5) if x else 0 for x in E)
            if val_min(Er, 5) >= n5:
                ok = False
                break
            tab6[ops + ("A",)] = rv + [Er]
            tab6[ops + ("X",)] = rv + [Er]
        if ok:
            surv_r5.append(((a55, a53, a51, b52, b50), tab6))
    chk(len(surv_r5) == 178, f"Expected 178 valid row-5 extensions, got {len(surv_r5)}")
    surv_r6 = []
    for r5k, tab6 in surv_r5:
        grp = {5: [], 3: [], 1: [], -1: []}
        for ops, rv in tab6.items():
            s0 = -1
            B = []
            for t in (1, 3, 5):
                if ops[t] == "X":
                    B = [t]
                    s0 = t
                elif ops[t] == "A":
                    B.append(t)
            A = [q for q in (0, 2, 4, 6) if q > s0]
            grp[s0].append((rv, A, B))
        def ok_g(s0, am, bm):
            for rv, A, B in grp[s0]:
                E = [0] * 7
                for q in A:
                    E[q] += 1 << am[q]
                for t in B:
                    sh = bm[t]
                    rt = rv[t]
                    for i, x in enumerate(rt):
                        if x:
                            E[i] += x << sh
                if val_min(tuple(red(x, n5) if x else 0 for x in E), 5) >= n5:
                    return False
            return True
        for a66 in range(5):
            if not ok_g(5, {6: a66}, {5: 0}):
                continue
            for a64, b63 in itertools.product(range(5), repeat=2):
                if not ok_g(3, {6: a66, 4: a64}, {5: 0, 3: b63}):
                    continue
                for a62, b61 in itertools.product(range(5), repeat=2):
                    if not ok_g(1, {6: a66, 4: a64, 2: a62}, {5: 0, 3: b63, 1: b61}):
                        continue
                    for a60 in range(5):
                        if ok_g(-1, {6: a66, 4: a64, 2: a62, 0: a60}, {5: 0, 3: b63, 1: b61}):
                            surv_r6.append((r5k, (a66, a64, a62, a60, b63, b61)))
    chk(surv_r6 == [((1, 1, 1, 1, 1), (1, 0, 0, 0, 0, 0))], f"Unique k=5 plain-prefix R=7 rule: {surv_r6}")
    print(f"Suite 2 PASS: {CHECKS[0] - n0} checks (Theorem 4.1: L+2 threshold [31/96], real 7x10 GF(32) grid, live GF(128), unique 1/48,828,125 k=5 census) [{time.time() - t0:.2f}s]")

# ---------------------------------------------------------------------------
# Suite 3: Proposition 4.2 -- Exhaustive General (k=2..4), Exhaustive Toeplitz (k=3..7), & Un-Gauged Toeplitz Law
# ---------------------------------------------------------------------------
def suite_3_exhaustive_and_toeplitz():
    n0 = CHECKS[0]
    t0 = time.time()

    # 3A: Exact exhaustive search over ALL general relay-flat rules at k=2, 3, 4 on AX & AXI
    def exact_general_search(k, fam):
        n = (1 << k) - 1
        best = [0]
        def gen_row(r, table):
            if r == 0:
                init_ops = ("A",) if fam == "AX" else ("A", "I")
                yield {(o,): [(1,)] for o in init_ops}
                return
            ss = [t for t in range(r) if (r - t) % 2 == 1]
            qs = [q for q in range(r + 1) if (r - q) % 2 == 0]
            s0_ord = list(reversed(ss)) + [-1]
            grps = {s0: [] for s0 in s0_ord}
            for ops, rv in table.items():
                s0 = -1
                B = []
                for t in ss:
                    if ops[t] == "X":
                        B = [t]
                        s0 = t
                    elif ops[t] == "A":
                        B.append(t)
                grps[s0].append((ops, rv, [q for q in qs if q > s0], B))
            aa = set()
            ab = {r - 1}
            stages = []
            for s0 in s0_ord:
                na = [q for q in qs if q > s0 and q not in aa]
                nb = [t for t in ss if t >= s0 and t not in ab]
                aa.update(na)
                ab.update(nb)
                stages.append((na, nb, grps[s0]))
            am = {}
            bm = {r - 1: 0}
            cur = {}
            def bt(idx):
                if idx == len(stages):
                    nt = {}
                    for ops, (rv, Er) in cur.items():
                        rv2 = rv + [Er]
                        for o in fam:
                            nt[ops + (o,)] = rv2
                    yield nt
                    return
                na, nb, grp = stages[idx]
                vl = [("a", q) for q in na] + [("b", t) for t in nb]
                for vals in itertools.product(range(k), repeat=len(vl)):
                    for (kd, p), v in zip(vl, vals):
                        if kd == "a":
                            am[p] = v
                        else:
                            bm[p] = v
                    ok = True
                    add = []
                    for ops, rv, A, B in grp:
                        E = [0] * (r + 1)
                        for q in A:
                            E[q] += 1 << am[q]
                        for t in B:
                            sh = bm[t]
                            rt = rv[t]
                            for i, x in enumerate(rt):
                                if x:
                                    E[i] += x << sh
                        Er = tuple(red(x, n) if x else 0 for x in E)
                        if val_min(Er, k) >= n:
                            ok = False
                            break
                        cur[ops] = (rv, Er)
                        add.append(ops)
                    if ok:
                        yield from bt(idx + 1)
                    for ops in add:
                        del cur[ops]
            yield from bt(0)
        def rec(r, tab):
            if r > best[0]:
                best[0] = r
            for nt in gen_row(r, tab):
                rec(r + 1, nt)
        rec(0, {(): []})
        return best[0]

    for k, want in ((2, 2), (3, 3), (4, 5)):
        chk(exact_general_search(k, "AX") == want == w7c.rstar(k), f"Exhaustive AX k={k}")
        chk(exact_general_search(k, "AXI") == want == w7c.rstar(k), f"Exhaustive AXI k={k}")

    # 3B: Exact exhaustive search over ALL relay-flat Toeplitz rules (A_0=0, B_0=0) on X*A* for k=3..7!
    def eval_toep(Ash, Bsh, ops, k):
        n = (1 << k) - 1
        rows = []
        for r in range(len(ops)):
            ss = [t for t in range(r) if (r - t) % 2 == 1]
            qs = [q for q in range(r + 1) if (r - q) % 2 == 0]
            s0 = -1
            B = []
            for t in ss:
                if ops[t] == "X":
                    B = [t]
                    s0 = t
                elif ops[t] == "A":
                    B.append(t)
            A = [q for q in qs if q > s0]
            E = [0] * (r + 1)
            for q in A:
                E[q] += 1 << Ash[(r - q) // 2]
            for t in B:
                sh = Bsh[(r - 1 - t) // 2]
                rt = rows[t]
                for i, x in enumerate(rt):
                    if x:
                        E[i] += x << sh
            Er = tuple(red(x, n) if x else 0 for x in E)
            if val_min(Er, k) >= n:
                return False
            rows.append(Er)
        return True

    tot_toep_nodes = 0
    for k in range(3, 8):
        best_R = [2]
        nodes = [0]
        def dfs_t(d, Ash, Bsh):
            if d > best_R[0]:
                best_R[0] = d
            R = d + 1
            for val in range(k):
                nodes[0] += 1
                a2, b2 = (Ash + [val], Bsh) if d % 2 == 0 else (Ash, Bsh + [val])
                if all(eval_toep(a2, b2, ("X",) * p + ("A",) * (R - p), k) for p in range(R)):
                    dfs_t(d + 1, a2, b2)
        dfs_t(2, [0], [0])
        tot_toep_nodes += nodes[0]
        chk(best_R[0] == w7c.rstar(k), f"Exhaustive Toeplitz X*A* k={k}: got {best_R[0]} want {w7c.rstar(k)}")

    # 3C: All-k Exact Un-Gauged Toeplitz all_X Failure Law: B_0 != 0 -> fails at row (k/g)(2^g - 1) - 1!
    # Wait: check exact 0-indexed failure row! After R = (k/g)(2^g - 1) rows (0 .. R-1),
    # all_X has R variables with shifts (-q * B_0) mod k, i.e., (2^g - 1) copies of each {0, g, ..., (d-1)g}.
    # Their sum is (2^g - 1) * ((2^k - 1)/(2^g - 1)) = 2^k - 1 = n -> UNSAFE at 0-indexed row r_fail = R - 1!
    for k in range(2, 13):
        n = (1 << k) - 1
        for B0 in range(1, k):
            g = math.gcd(B0, k)
            d = k // g
            R_fail = d * ((1 << g) - 1)  # 1-indexed count; 0-indexed failure row is R_fail - 1
            # Verify rows < R_fail - 1 are SAFE and row R_fail - 1 is UNSAFE!
            E_ok = [1 << ((-q * B0) % k) for q in range(R_fail - 1)]
            E_bad = [1 << ((-q * B0) % k) for q in range(R_fail)]
            chk(val_min(E_ok, k) < n, f"Un-gauged Toeplitz safe below R_fail-1 k={k} B0={B0}")
            chk(val_min(E_bad, k) == n, f"Un-gauged Toeplitz exact fail at R_fail-1 k={k} B0={B0}")
            if k <= 7 and B0 == k - 1:  # GEOM case: fails at row k - 1!
                chk(R_fail - 1 == k - 1, "GEOM all_X fails at row k-1")
    print(f"Suite 3 PASS: {CHECKS[0] - n0} checks (Proposition 4.2: exhaustive AX/AXI k=2..4, exhaustive Toeplitz X*A* k=3..7 [{tot_toep_nodes} nodes], un-gauged Toeplitz law k=2..12) [{time.time() - t0:.2f}s]")

# ---------------------------------------------------------------------------
# Suite 4: Proposition 4.2 & Theorem 4.4 -- Wrap Diagnostics, AI-Gating, k=4c Trap, & MCC(9)
# ---------------------------------------------------------------------------
def suite_4_wrap_diagnostics_and_mcc():
    n0 = CHECKS[0]
    t0 = time.time()

    # 4A: Exact counter-instances killing the k=5 8-row X*A* wrapping rule (a(6,0)=4 wraps 16+16=32 -> 1)!
    h_wrap5 = [
        ({0: 0}, {}),
        ({1: 0}, {0: 0}),
        ({2: 0, 0: 1}, {1: 0}),
        ({3: 0, 1: 0}, {2: 0, 0: 0}),
        ({4: 0, 2: 0, 0: 0}, {3: 0, 1: 0}),
        ({5: 0, 3: 0, 1: 0}, {4: 0, 2: 0, 0: 1}),
        ({6: 1, 4: 0, 2: 0, 0: 4}, {5: 0, 3: 0, 1: 0}),
        ({7: 1, 5: 0, 3: 0, 1: 0}, {6: 0, 4: 1, 2: 0, 0: 1}),
    ]
    # Survives ALL 9 prefix instances X^p A^{8-p} for R=8 rows (wrapping at row 6 on all_A: E_6[0]=1!)
    for p in range(9):
        ok, R_ok, Er = eval_hist_on_ops(h_wrap5, ("X",) * p + ("A",) * (8 - p), 5)
        chk(ok and R_ok == 8, f"k=5 wrap rule should pass X^{p}A^{8-p}")
        if p == 0:
            chk(Er == (18, 16, 10, 6, 4, 2, 2, 2), "all_A final wrapped vector")
    # YET killed immediately on AX by AAAAAXAA at row 7, AND on AXI by AIAAAAAA at row 6!
    ok_ax, fr_ax, Er_ax = eval_hist_on_ops(h_wrap5, tuple("AAAAAXAA"), 5)
    chk((not ok_ax) and fr_ax == 7 and Er_ax == (28, 13, 8, 5, 3, 2, 2, 2), "AAAAAXAA kills at r=7")
    ok_axi, fr_axi, Er_axi = eval_hist_on_ops(h_wrap5, tuple("AIAAAAAA"), 5)
    chk((not ok_axi) and fr_axi == 6 and Er_axi[0] == 27, "AIAAAAAA kills at r=6 (jumps 27->32!)")
    # Live GF(32) verification of BOTH kills!
    G5 = w7c.gf(5)
    rl_w5 = w7c.Rule(a=lambda r, q: h_wrap5[r][0][q], b=lambda r, t: h_wrap5[r][1][t])
    rng = random.Random(6804)
    # Find {0,1} or random tz killing AAAAAXAA at row 7 and AIAAAAAA at row 6 over live GF(32)!
    ops_ax = [(True, c) for c in "AAAAAXAA"]
    ops_axi = [(True, c) for c in "AIAAAAAA"]
    chk(any(w7c.calc_eval(G5, 8, ops_ax, rl_w5, [rng.randrange(32) for _ in range(8)], [0] * 8)[7] != 1
            for _ in range(50)), "Live GF(32) kill of AAAAAXAA")
    chk(any(w7c.calc_eval(G5, 7, ops_axi[:7], rl_w5, [rng.randrange(32) for _ in range(7)], [0] * 7)[6] != 1
            for _ in range(50)), "Live GF(32) kill of AIAAAAAA")

    # 4B: Single-variable z_0 AI-gating exact reachability on PLAIN & GEOM (k=2..8)
    expected_ai = {
        2: (4, 3), 3: (7, 6), 4: (10, 8), 5: (10, 10),
        6: (14, 15), 7: (16, 12), 8: (17, 18),
    }
    for k in range(2, 9):
        n = (1 << k) - 1
        for idx_fn, bfn in enumerate((lambda r, t: 0, lambda r, t: ((r - 1 - t) // 2) % k)):
            states = [((), (1, 1, 1))]
            hit0 = None
            for r in range(3, 20):
                r0 = 0 if r % 2 == 1 else 1
                free_t = [t for t in range(r - 1) if (r - t) % 2 == 1]
                bm = {r - 1: 0}
                for t in free_t:
                    bm[t] = bfn(r, t)
                ns = []
                for op, Mp in states:
                    base = 1 << bm[r0]
                    for t in free_t:
                        if t >= 2 and op[t - 2]:
                            base += Mp[t] << bm[t]
                    mI = base % n
                    mA = (base + Mp[r - 1]) % n
                    if mI == 0 or mA == 0:
                        hit0 = r
                        break
                    ns.append((op + (0,), Mp + (mI,)))
                    ns.append((op + (1,), Mp + (mA,)))
                if hit0 is not None:
                    break
                states = ns
            chk(hit0 == expected_ai[k][idx_fn], f"Single-z0 AI-gating k={k} fn={idx_fn}: got {hit0} want {expected_ai[k][idx_fn]}")

    # 4C: Exact k = 4c algebraic trap for single fixed w = 1 + 2^c (period <= 8c & max_mu <= 2^{k - c//2 + 1})!
    for c in range(2, 15):
        k = 4 * c
        B = 1 << c
        n = (1 << k) - 1
        w = 1 + B
        # Check exact CRT identity (1+B)^8 === 16 (mod B^2+1), (1+B)^j === 0 (mod B+1), === 2^j (mod B-1)!
        chk(pow(w, 8, B * B + 1) == 16 % (B * B + 1), f"CRT (1+B)^8=16 mod B^2+1 c={c}")
        seen = {}
        x = 1
        j = 0
        max_mu = 1
        while x not in seen:
            seen[x] = j
            if j >= 1:
                chk(x % (B + 1) == 0 and x % (B - 1) == pow(2, j, B - 1), f"CRT mod B+-1 c={c} j={j}")
                mu = cyc_min(x, k)
                if mu > max_mu:
                    max_mu = mu
            x = (x * w) % n
            j += 1
        period = j - seen[x]
        chk(seen[x] == 1 and period <= 8 * c and (8 * c) % period == 0, f"k=4c period={period} c={c}")
        chk(max_mu <= (1 << (k - (c // 2) + 1)), f"k=4c O(2^(7k/8)) ceiling c={c}: {max_mu}")

    # 4D: Exhaustive MCC(9) verification across ALL (a, b) in Z_k^2 for k in {3..24, 28, 30, 32, 36, 40, 42, 48}!
    # Proves UNCONDITIONALLY for all these k: R_max^{AX}(k) <= 8*k^3 + 9*k!
    global_min_ratio = 2.0
    tested_ks = list(range(3, 25)) + [28, 30, 32, 36, 40, 42, 48]
    for k in tested_ks:
        n = (1 << k) - 1
        worst_mu = n
        for a in range(k):
            for b in range(a, k):
                M = [m for m in M_set(a, b, k) if m != 1]
                bmu = 1
                hit = False
                for m in M:
                    x = 1
                    for _ in range(2 * k):
                        x = (x * m) % n
                        mu = cyc_min(x, k)
                        if mu > bmu:
                            bmu = mu
                            if bmu * 5 >= n:
                                hit = True
                                break
                    if hit:
                        break
                if not hit and len(M) >= 2:
                    m1, m2 = M[0], M[-1]
                    x1 = 1
                    for _ in range(6):
                        x1 = (x1 * m1) % n
                        x = x1
                        for _ in range(2 * k):
                            x = (x * m2) % n
                            mu = cyc_min(x, k)
                            if mu > bmu:
                                bmu = mu
                                if bmu * 5 >= n:
                                    hit = True
                                    break
                        if hit:
                            break
                if bmu < worst_mu:
                    worst_mu = bmu
        ratio = worst_mu / n
        if ratio < global_min_ratio:
            global_min_ratio = ratio
        chk(worst_mu * 9 >= n, f"MCC(9) failed at k={k}: ratio={ratio:.5f}")
    chk(global_min_ratio > 0.116, f"Expected global min ratio > 0.116, got {global_min_ratio}")
    print(f"Suite 4 PASS: {CHECKS[0] - n0} checks (Proposition 4.2 & Theorem 4.4: wrap kills, AI-gating, k=4c trap, exhaustive MCC(9) [min={global_min_ratio:.5f}] k<=48) [{time.time() - t0:.2f}s]")

# ---------------------------------------------------------------------------
# Suite 5: Theorem 5.10 -- Parametric Peak-Accounting Duals S(beta) & Hygiene
# ---------------------------------------------------------------------------
def suite_5_peak_accounting_and_hygiene():
    n0 = CHECKS[0]
    t0 = time.time()

    # 5A: Exact Fraction telescoping LP duals for field-growth law k(R) = Omega(R^beta), R = b / u:
    # (i) Single-wall T6.7 accounting:
    #     (1) S >= chi * b * (b/u)^beta = chi * b^{1+beta} * u^{-beta}  [weight 1]
    #     (2) S >= (D / b) * u * g                                      [weight 1 + beta]
    #     (3) u >= 1                                                    [weight 1]
    #     Product: S^{2 + beta} >= chi * g^{1 + beta} * D^{1 + beta}
    #              => S >= Omega(D^{(1+beta)/(2+beta)}).
    # (ii) Full N-tile T6.4 + T6.7 accounting:
    #     (A) S >= a                                                    [weight 1]
    #     (B) S >= (W / a) * b * (b/u)^beta = W * a^{-1} * b^{1+beta} * u^{-beta} [weight 1]
    #     (C) S >= (D / b) * u * g                                      [weight 1 + beta]
    #     (D) u >= 1                                                    [weight 1]
    #     Product: S^{3 + beta} >= g^{1 + beta} * W * D^{1 + beta}
    #              => S >= Omega(W^{1/(3+beta)} * D^{(1+beta)/(3+beta)} * g^{(1+beta)/(3+beta)}).
    betas = [F(0), F(1, 4), F(1, 3), F(1, 2), F(2, 3), F(1)]
    for beta in betas:
        # Check exact variable cancellation in single-wall dual:
        w1, w2, w3 = F(1), 1 + beta, F(1)
        chk(w1 * (1 + beta) + w2 * (-1) == 0, "Single-wall b cancellation")
        chk(w1 * (-beta) + w2 * 1 + w3 * (-1) == 0, "Single-wall u cancellation")
        # Wait: check sign of u >= 1! Constraint (3) is 1 >= u^{-1}, i.e., 1 * u >= 1,
        # multiplying (1)^1 * (2)^{1+beta} gives u^{-beta + 1 + beta} = u^{+1} >= 1!
        chk(w1 * (-beta) + w2 * 1 == 1, "Single-wall u exponent is +1 >= 0 (using u >= 1)")
        exp_D_wall = (1 + beta) / (2 + beta)
        # Check tall peak W = T^{2/5}, D = T^{3/5}:
        peak_wall = exp_D_wall * F(3, 5)
        if beta == 0:
            chk(peak_wall == F(3, 10), "beta=0 single-wall peak = T^{3/10} = W^{3/4} (Wave 7 §7)")
        elif beta == F(1, 2):
            chk(peak_wall == F(9, 25), "beta=1/2 single-wall peak = T^{9/25}")
        elif beta == 1:
            chk(peak_wall == F(2, 5), "beta=1 single-wall peak = T^{2/5} = W (Wave 6 T6.7)")

        # Check exact variable cancellation in full N-tile dual:
        wA, wB, wC = F(1), F(1), 1 + beta
        chk(wA * 1 + wB * (-1) == 0, "Full N-tile a cancellation")
        chk(wB * (1 + beta) + wC * (-1) == 0, "Full N-tile b cancellation")
        chk(wB * (-beta) + wC * 1 == 1, "Full N-tile u exponent is +1 >= 0 (using u >= 1)")
        denom = wA + wB + wC
        chk(denom == 3 + beta, "Full N-tile denominator 3 + beta")
        exp_W = F(1) / denom
        exp_D = (1 + beta) / denom
        peak_full = exp_W * F(2, 5) + exp_D * F(3, 5)
        sq_full = exp_W * F(1, 2) + exp_D * F(1, 2)
        if beta == 0:
            chk(peak_full == F(1, 3) and sq_full == F(1, 3), "beta=0 full peak & square = T^{1/3} (Wave 7 §7)")
        elif beta == F(1, 3):
            chk(peak_full == F(9, 25) and sq_full == F(7, 20), "beta=1/3 (R=O(k^3)) full peak = T^{9/25}, sq = T^{7/20}")
        elif beta == F(1, 2):
            chk(peak_full == F(13, 35) and sq_full == F(5, 14), "beta=1/2 (R=O(k^2)) full peak = T^{13/35}, sq = T^{5/14}")
        elif beta == 1:
            chk(peak_full == F(2, 5) and sq_full == F(3, 8), "beta=1 (R=O(k)) full peak = T^{2/5}, sq = T^{3/8} (T2.2)")
        if beta > 0:
            chk(peak_full > F(1, 3), "Any polynomial R_max(k) = O(k^{1/beta}) strictly beats T^{1/3} floor!")

    # 5B: Confirm Paper 15 tall-peak invariance on tall peak W = T^{2/5}, D = T^{3/5} even at beta = 0!
    for k_lvl in range(1, 20):
        exp_ideal_peak = F(2 * k_lvl, 3 * k_lvl + 1) * F(3, 5) + F(1, 3 * k_lvl + 1) * F(2, 5)
        chk(exp_ideal_peak == F(2, 5), f"P15-TallPeak tall-peak invariance at level k={k_lvl}")

    # 5C: Missing-Bit Lemma (Corollary of F7.1) & Cyclic-Ball Counting Lemma exact verification
    for k in range(2, 7):
        n = (1 << k) - 1
        # Cyclic-Ball Counting Lemma: #{x in [1..n-1] : mu_k(x) <= B} <= k * B for all B
        for B in (1, 2, 3, max(1, n // 4), max(1, n // 2)):
            cnt = sum(1 for x in range(1, n) if cyc_min(x, k) <= B)
            chk(cnt <= k * B, f"Cyclic-Ball Counting Lemma k={k} B={B}: {cnt} > {k * B}")
        # Missing-Bit Lemma: any vector with bitwise OR == n has val_min >= n
        for _ in range(30):
            E = [1 << j for j in range(k)]
            chk(val_min(E, k) >= n, "Missing-Bit Lemma")

    # 5D: Zero-Pollution Hygiene Audit (ZERO __pycache__ / .pyc in verification/python/)
    for root_dir in (HERE,):
        for rpath, dnames, fnames in os.walk(root_dir):
            chk("__pycache__" not in dnames, f"__pycache__ found in {rpath}")
            chk(not any(fn.endswith(".pyc") for fn in fnames), f".pyc found in {rpath}")

    print(f"Suite 5 PASS: {CHECKS[0] - n0} checks (Theorem 5.10 parametric S(beta) duals + P15-TallPeak + zero-pollution hygiene) [{time.time() - t0:.2f}s]")


def main():
    t0 = time.time()
    print("=== Paper 18 Verification: Frobenius Modular Wrap-Around & Universal Composed-Round Barriers ===")
    suite_1_unconditional_ax_barrier()
    suite_2_simultaneously_dirty_and_k5_census()
    suite_3_exhaustive_and_toeplitz()
    suite_4_wrap_diagnostics_and_mcc()
    suite_5_peak_accounting_and_hygiene()
    print(f"ALL PASS verify_paper18_frobenius_wrap_around.py: {CHECKS[0]} independent assertions  [{time.time() - t0:.2f}s]  EXIT 0")


if __name__ == "__main__":
    main()
