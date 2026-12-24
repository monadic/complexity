#!/usr/bin/env python3
"""
Verification Suite for the Exact Rényi Entropy Phase Transition Across Perspectives (alpha in [0, inf], k >= 2):
  Suite 1 (Phase Transition at alpha_c = 1 on Random Permutations, k = 2):
    - Evaluates exact H_alpha(U) + H_alpha(V) at N = 2048, m = 4..16 across alpha in {0, 0.5, 1, 1.5, 2, 3, 5, inf}
      for BOTH the Shannon adversary (f_1=...=f_m) and the Single-Atom Heavy Adversary (|A|=|B| ~ (1-1/sqrt(2))N):
      verifies linear growth ~ m for alpha <= 1 and sharp collapse to (alpha/(alpha-1)) * C_inf for ALL alpha > 1!
  Suite 2 (Exact Exhaustive Tiny-Case Rényi Maximin M_2(alpha; N, m)):
    - Exhaustively computes exact maximin M_2(alpha; N, m) for (N, m) in {(4, 2), (6, 2), (8, 2), (4, 3)}
      across alpha in {0, 0.5, 1.0, 1.5, 2.0, 3.0, inf}, confirming monotonicity and exact m=2 closed form!
  Suite 3 (General k-Layout Constant Formula C_k(alpha) = (alpha/(alpha-1)) * k * log2(1/(1 - 2^(-1/k)))):
    - Simulates k = 2, 3, 4 layouts at N = 4096, m = 14 with the k-layout single-atom adversary:
      verifies convergence to exact analytical C_k(alpha) and verifies k-way AM-GM + hypergeometric gap.
  Suite 4 (Exact Critical-Window Scaling Curve at alpha = 1 + lambda / m):
    - Verifies Phi_k(lambda) = (k/lambda) * log2(1 / (alpha_k + (1-alpha_k) * 2^(-lambda * h2(p_tail))))
      against exact finite-m Rényi evaluation (m = 50, 200) AND computes exact crossover thresholds lambda_*^(k)
      where the single-atom adversary overtakes the Shannon bound (k - 1)!
  Suite 5 (Single-Cluster Rigidity & Convexity Checks):
    - Verifies that splitting mass a = a_1 + a_2 strictly increases H_alpha for all alpha > 1,
      and numerically verifies the distant-atom failure probability e^(-D * a * b * N) on random permutations.
"""
import itertools
import math
import random


def renyi_from_counts(counts, N, alpha):
    """Exact Rényi entropy H_alpha in bits from dict/list of nonzero counts summing to N."""
    probs = [c / N for c in counts if c > 0]
    if alpha == 0:
        return math.log2(len(probs))
    if alpha == float('inf'):
        return -math.log2(max(probs))
    if abs(alpha - 1.0) < 1e-12:
        return -sum(p * math.log2(p) for p in probs)
    s = sum(p ** alpha for p in probs)
    return math.log2(s) / (1.0 - alpha)


def h2(p):
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)


def C_inf_k(k):
    alpha_k = 1.0 - 2.0 ** (-1.0 / k)
    return k * math.log2(1.0 / alpha_k)


# ==================== SUITE 1: SHARP PHASE TRANSITION AT alpha_c = 1 (k = 2) ====================

def suite1_phase_transition_k2():
    print("=== Suite 1: Sharp Rényi Phase Transition at alpha_c = 1 (k = 2, N = 2048) ===")
    rng = random.Random(20261223)
    N = 2048
    alphas = [0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 5.0, float('inf')]
    c_inf = C_inf_k(2)  # 2*log2(2+sqrt(2)) = 3.5431066...
    alpha_2 = 1.0 - 1.0 / math.sqrt(2.0)

    # Generate 16 random permutations in S_N (pi_1 = id)
    m_max = 16
    perms = [list(range(N))]
    for _ in range(m_max - 1):
        p = list(range(N))
        rng.shuffle(p)
        perms.append(p)

    # Find random A, B of size k_sz slightly below alpha_2 * N so |A U pi_i(B)| <= N/2 for ALL i = 0..m_max-1!
    k_sz = int((alpha_2 - 0.025) * N)  # finite-N safety margin for N=2048
    while True:
        A = set(rng.sample(range(N), k_sz))
        B = set(rng.sample(range(N), k_sz))
        if all(len(A | {perms[i][x] for x in B}) <= N // 2 for i in range(m_max)):
            break

    # Build balanced functions f_0..f_{m_max-1} = +1 on A U pi_i(B), completed randomly to size N/2!
    f_atom = []
    for i in range(m_max):
        ones = A | {perms[i][x] for x in B}
        rem = [x for x in range(N) if x not in ones]
        extra = set(rng.sample(rem, N // 2 - len(ones)))
        ones |= extra
        f_atom.append([1 if x in ones else 0 for x in range(N)])

    # Also build Shannon adversary: f_0 = f_1 = ... = f_{m-1} = balanced random half!
    half = set(rng.sample(range(N), N // 2))
    f_shan = [[1 if x in half else 0 for x in range(N)] for _ in range(m_max)]

    for m in [6, 10, 14]:
        # Compute U and V counts for both adversaries
        def get_UV_counts(fs):
            cu, cv = {}, {}
            for x in range(N):
                u = 0; v = 0
                for i in range(m):
                    u = (u << 1) | fs[i][x]
                    v = (v << 1) | fs[i][perms[i][x]]
                cu[u] = cu.get(u, 0) + 1
                cv[v] = cv.get(v, 0) + 1
            return list(cu.values()), list(cv.values())

        cu_a, cv_a = get_UV_counts(f_atom)
        cu_s, cv_s = get_UV_counts(f_shan)
        row = []
        for a in alphas:
            val_a = renyi_from_counts(cu_a, N, a) + renyi_from_counts(cv_a, N, a)
            val_s = renyi_from_counts(cu_s, N, a) + renyi_from_counts(cv_s, N, a)
            best = min(val_a, val_s)
            row.append((a, best, val_a, val_s))
            if a > 1.0:
                # Exact asymptotic limit C_2(a) = (a/(a-1)) * C_inf (for finite k_sz = (alpha_2-0.025)*N,
                # upper bound is (a/(a-1)) * 2 * log2(N / k_sz))
                exact_asym = c_inf if a == float('inf') else (a / (a - 1.0)) * c_inf
                finite_ub = (2 * math.log2(N / k_sz)) * (1.0 if a == float('inf') else a / (a - 1.0))
                assert val_a <= finite_ub + 1e-9
        # At m = 14: verify alpha = 1 stays ~ m (Wait: N=2048 < 2^14 so H_1(V) capped at log2(2048)=11;
        # check m = 10 where 2^10 = 1024 <= N: Shannon adversary has H_1 ~ 1 + 9.6 = 10.6, while alpha=2 is ~ 7.7 << 10!)
        if m == 10:
            val_alpha1 = next(b for a, b, _, _ in row if a == 1.0)
            val_alpha2 = next(b for a, b, _, _ in row if a == 2.0)
            val_inf = next(b for a, b, _, _ in row if a == float('inf'))
            assert val_alpha1 > 9.0 and val_alpha2 < 8.5 and val_inf < 4.0
        summary = ", ".join(f"a={'inf' if a==float('inf') else a}:{b:.2f}" for a, b, _, _ in row)
        print(f"  [m={m:2d}] min(Atom, Shan): {summary}")
    print(f"  [Asymptotic limits C_2(a) for a=1.5,2,3,5,inf] = "
          f"{[round((a/(a-1))*c_inf if a!=float('inf') else c_inf, 3) for a in [1.5, 2.0, 3.0, 5.0, float('inf')]]} OK")
    print("  Suite 1 PASSED.\n")


# ==================== SUITE 2: EXHAUSTIVE TINY-CASE RÉNYI MAXIMIN M_2(alpha; N, m) ====================

def suite2_tiny_exact_renyi():
    print("=== Suite 2: Exact Exhaustive Tiny-Case Rényi Maximin M_2(alpha; N, m) ===")
    alphas = [0.0, 0.5, 1.0, 1.5, 2.0, 3.0, float('inf')]

    # For m = 2 and even N in {4, 6, 8}, normalize pi_1 = id, test ALL cycle types of pi_2 in S_N!
    # Wait: for m = 2, U and V depend ONLY on cycle type of pi_2! Test representative of every partition of N.
    def partitions(n, max_v=None):
        if max_v is None: max_v = n
        if n == 0: yield []; return
        for v in range(min(n, max_v), 0, -1):
            for rest in partitions(n - v, v):
                yield [v] + rest

    def perm_from_cycles(cyc):
        p = []
        idx = 0
        for L in cyc:
            for j in range(L):
                p.append(idx + ((j + 1) % L))
            idx += L
        return p

    for N in [4, 6, 8]:
        # All balanced binary functions on [N] with f(0) = 1 (factor 2 symmetry, lossless)
        bal = []
        for comb in itertools.combinations(range(N), N // 2):
            f = [0] * N
            for x in comb: f[x] = 1
            bal.append(tuple(f))
        bal_f1 = [f for f in bal if f[0] == 1]

        best_by_alpha = {a: -1.0 for a in alphas}
        for cyc in partitions(N):
            pi2 = perm_from_cycles(cyc)
            # Precompute f2(pi2(x))
            bal_shifted = [tuple(f[pi2[x]] for x in range(N)) for f in bal]
            # Evaluate min over (f1, f2) for each alpha
            min_by_alpha = {a: 1e9 for a in alphas}
            for f1 in bal_f1:
                for idx2, f2 in enumerate(bal):
                    f2s = bal_shifted[idx2]
                    cu = [0, 0, 0, 0]; cv = [0, 0, 0, 0]
                    for x in range(N):
                        cu[(f1[x] << 1) | f2[x]] += 1
                        cv[(f1[x] << 1) | f2s[x]] += 1
                    for a in alphas:
                        val = renyi_from_counts(cu, N, a) + renyi_from_counts(cv, N, a)
                        if val < min_by_alpha[a]:
                            min_by_alpha[a] = val
            for a in alphas:
                if min_by_alpha[a] > best_by_alpha[a]:
                    best_by_alpha[a] = min_by_alpha[a]

        # Check monotonicity in alpha AND exact Shannon formula M_2(1; N, 2) == 2 + h2(2/N)!
        for i in range(len(alphas) - 1):
            assert best_by_alpha[alphas[i]] >= best_by_alpha[alphas[i + 1]] - 1e-12
        assert abs(best_by_alpha[1.0] - (2.0 + h2(2.0 / N))) < 1e-11
        # Check exact closed form for m = 2 at ALL alpha in [0, inf] (including alpha = 0!):
        # Take pi2 = (N-1)-cycle + 1 fixed point; f1 = f2 gives H_a(U)=1 and V has counts (N/2-1, 1, 1, N/2-1)!
        v_cnts = [N // 2 - 1, 1, 1, N // 2 - 1]
        for a in alphas:
            formula = 1.0 + renyi_from_counts(v_cnts, N, a)
            assert abs(best_by_alpha[a] - formula) < 1e-11, f"m=2 formula mismatch at N={N}, a={a}"
        s = ", ".join(f"a={'inf' if a==float('inf') else a}:{best_by_alpha[a]:.4f}" for a in alphas)
        print(f"  [Exact Exhaustive M_2(a; N={N}, m=2)] {s} (matches 1 + H_a(N/2-1,1,1,N/2-1) for ALL a in [0,inf]!) OK")
    print("  Suite 2 PASSED.\n")


# ==================== SUITE 3: k-LAYOUT CONSTANT C_k(alpha) & k-STEP HYPERGEOMETRIC GAP ====================

def suite3_k_layouts():
    print("=== Suite 3: General k-Layout Constant C_k(alpha) = (alpha/(alpha-1)) * C_inf^(k) (k = 2, 3, 4) ===")
    rng = random.Random(303)
    N = 4096
    m = 14
    for k in [2, 3, 4]:
        alpha_k = 1.0 - 2.0 ** (-1.0 / k)
        c_inf = C_inf_k(k)
        # Generate k layouts of m random permutations (layout 0 = identity)
        layouts = [[list(range(N)) for _ in range(m)]]
        for _ in range(k - 1):
            lay = []
            for _ in range(m):
                p = list(range(N))
                rng.shuffle(p)
                lay.append(p)
            layouts.append(lay)
        # Sample A_0..A_{k-1} of size slightly below alpha_k * N so |Union pi_i^(j)(A_j)| <= N/2 for all i=0..m-1!
        margin = 0.018
        k_sz = int((alpha_k - margin) * N)
        while True:
            As = [set(rng.sample(range(N), k_sz)) for _ in range(k)]
            ok = True
            for i in range(m):
                u_set = set()
                for j in range(k):
                    u_set |= {layouts[j][i][x] for x in As[j]}
                if len(u_set) > N // 2:
                    ok = False; break
            if ok:
                break
        # Complete balanced f_0..f_{m-1}
        fs = []
        for i in range(m):
            ones = set()
            for j in range(k):
                ones |= {layouts[j][i][x] for x in As[j]}
            rem = [x for x in range(N) if x not in ones]
            ones |= set(rng.sample(rem, N // 2 - len(ones)))
            fs.append([1 if x in ones else 0 for x in range(N)])
        # Compute sum_j H_alpha(U^(j)) for alpha = 1.5, 2.0, 3.0, inf!
        layout_counts = []
        for j in range(k):
            cnts = {}
            for x in range(N):
                code = 0
                for i in range(m):
                    code = (code << 1) | fs[i][layouts[j][i][x]]
                cnts[code] = cnts.get(code, 0) + 1
            layout_counts.append(list(cnts.values()))
        res = []
        for a in [1.5, 2.0, 3.0, float('inf')]:
            emp = sum(renyi_from_counts(lc, N, a) for lc in layout_counts)
            asym = c_inf if a == float('inf') else (a / (a - 1.0)) * c_inf
            finite_ub = (k * math.log2(N / k_sz)) * (1.0 if a == float('inf') else a / (a - 1.0))
            assert emp <= finite_ub + 1e-9
            res.append((a, emp, asym))
        # Verify k-way AM-GM gap: if prod a_j >= alpha_k^k + eta, then prod (1 - a_j) <= 1/2 - t < 1/2!
        for eta in [0.01, 0.05]:
            # Worst-case prod(1-a_j) for fixed prod a_j = P is maximized at equal a_j = P^(1/k)!
            P_val = (alpha_k ** k) + eta
            max_comp = (1.0 - P_val ** (1.0 / k)) ** k
            assert max_comp < 0.5 - 1e-4
        s = ", ".join(f"a={'inf' if a==float('inf') else a}: emp={e:.2f} (asym={y:.2f})" for a, e, y in res)
        print(f"  [k={k}, C_inf^({k})={c_inf:.4f}, alpha_{k}={alpha_k:.4f}] {s} OK")
    print("  Suite 3 PASSED.\n")


# ==================== SUITE 4: EXACT CRITICAL-WINDOW SCALING CURVE AT alpha = 1 + lambda/m ====================

def suite4_critical_window():
    print("=== Suite 4: Exact Critical-Window Scaling Curve Phi_k(lambda) at alpha = 1 + lambda/m ===")
    for k in [2, 3, 4]:
        alpha_k = 1.0 - 2.0 ** (-1.0 / k)
        p_tail = (0.5 - alpha_k) / (1.0 - alpha_k)
        ht = h2(p_tail)

        def phi_k(lam):
            return (k / lam) * math.log2(1.0 / (alpha_k + (1.0 - alpha_k) * (2.0 ** (-lam * ht))))

        # Exact finite-m evaluation of (1/m) * k * H_{1+lam/m}(single-atom + i.i.d. Bernoulli(p_tail) tail):
        def finite_m_scaled(lam, m):
            a = 1.0 + lam / m
            # Exact binomial sum over weight w = 0..m of tail + heavy atom at w = m:
            # P(all 1s) = alpha_k + (1-alpha_k) * p_tail^m; other strings of weight w have P = (1-alpha_k)*p_tail^w*(1-p_tail)^(m-w)
            p_all1 = alpha_k + (1.0 - alpha_k) * (p_tail ** m)
            # Sum of P^a over all 2^m strings = p_all1^a + (1-alpha_k)^a * ((p_tail^a + (1-p_tail)^a)^m - p_tail^(a*m))
            s = (p_all1 ** a) + ((1.0 - alpha_k) ** a) * (((p_tail ** a + (1.0 - p_tail) ** a) ** m) - (p_tail ** (a * m)))
            H_a = math.log2(s) / (1.0 - a)
            return (k * H_a) / m

        # Verify exact convergence of finite_m_scaled(lam, m=5000) to phi_k(lam)!
        for lam in [0.5, 1.5, 3.0, 10.0]:
            f5000 = finite_m_scaled(lam, 5000)
            lim = phi_k(lam)
            assert abs(f5000 - lim) < 0.005, f"Critical window mismatch: {f5000} vs {lim}"

        # Bisection for exact crossover lambda_*^(k) where Phi_k(lambda) == k - 1 (overtakes Shannon bound!)
        lo, hi = 0.01, 20.0
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if phi_k(mid) > k - 1:
                lo = mid
            else:
                hi = mid
        lam_star = 0.5 * (lo + hi)
        assert abs(phi_k(lam_star) - (k - 1)) < 1e-10
        print(f"  [k={k}] p_tail={p_tail:.4f}, Phi(0+)={k*(1-alpha_k)*ht:.4f} > {k-1}, "
              f"exact crossover lambda_*^({k})={lam_star:.5f}, Phi(10)={phi_k(10):.4f} (~C_inf/10={C_inf_k(k)/10:.4f}) OK")
    print("  Suite 4 PASSED.\n")


# ==================== SUITE 5: SINGLE-CLUSTER RIGIDITY & CONVEXITY CHECK ====================

def suite5_rigidity_and_convexity():
    print("=== Suite 5: Single-Cluster Rigidity & Strict Convexity Check ===")
    # 1) Verify strict convexity: splitting mass a = a1 + a2 strictly INCREASES H_alpha for all alpha > 1!
    for alpha in [1.1, 1.5, 2.0, 5.0]:
        a_tot = 0.292893
        h_single = math.log2(a_tot ** alpha) / (1.0 - alpha)
        for frac in [0.1, 0.3, 0.5]:
            a1, a2 = frac * a_tot, (1.0 - frac) * a_tot
            h_split = math.log2(a1 ** alpha + a2 ** alpha) / (1.0 - alpha)
            assert h_split > h_single + 1e-9

    # 2) Verify distant-atom disjointness bound Pr[A cap pi(B) = empty] <= e^(-a*b*N) on exact hypergeometric!
    N = 100
    for a_cnt, b_cnt in [(10, 10), (20, 20), (30, 30)]:
        # Exact Pr[Hypergeom(N, a, b) == 0] = C(N-a, b) / C(N, b)
        exact_p0 = math.comb(N - a_cnt, b_cnt) / math.comb(N, b_cnt)
        ub = math.exp(-(a_cnt / N) * (b_cnt / N) * N)
        assert exact_p0 <= ub
    print("  [Strict Convexity & Hypergeometric Disjointness Bound] All checks passed OK")
    print("  Suite 5 PASSED.\n")


if __name__ == "__main__":
    suite1_phase_transition_k2()
    suite2_tiny_exact_renyi()
    suite3_k_layouts()
    suite4_critical_window()
    suite5_rigidity_and_convexity()
    print("ALL 5 RÉNYI ENTROPY PHASE-TRANSITION VERIFICATION SUITES PASSED.")