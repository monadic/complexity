// Track 2A Exact Follow-up:
// 1. 100% EXACT exhaustive check of m=5 on (x1*y1, x2*y2) over F_2 at s=2, c=1
//    enforcing the EXACT rank-3 vector identities:
//      alpha_{t,s} = p_t . u_s + eta_t * w_s
//      beta_{t,s}  = q_t . u_s + eta'_t * w_s
//      p_t . u_t + eta_t * w_t = 0,  q_t . u_t + eta'_t * w_t = 0
//    (even WITHOUT requiring restoration sum w_t P_t = 0!)
// This file checks c=1 only.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <mutex>
#include <random>
#include <thread>
#include <vector>

using namespace std;

struct F2QuadSpace {
    int N, M;
    int idx[8][8];
    explicit F2QuadSpace(int n) : N(n), M(0) {
        for (int i = 0; i < N; ++i)
            for (int j = i; j < N; ++j)
                idx[i][j] = idx[j][i] = M++;
    }
    uint32_t mul_lin(uint32_t a, uint32_t b) const {
        uint32_t res = 0;
        for (int i = 0; i < N; ++i) if ((a >> i) & 1)
            for (int j = 0; j < N; ++j) if ((b >> j) & 1)
                res ^= (1u << idx[i][j]);
        return res;
    }
    uint32_t mon(int i, int j) const { return 1u << idx[i][j]; }
};

struct F2CubicSpace {
    int N, M;
    int idx[8][8][8];
    explicit F2CubicSpace(int n) : N(n), M(0) {
        for (int i = 0; i < N; ++i)
            for (int j = i; j < N; ++j)
                for (int k = j; k < N; ++k) {
                    int id = M++;
                    idx[i][j][k] = idx[i][k][j] = idx[j][i][k] =
                    idx[j][k][i] = idx[k][i][j] = idx[k][j][i] = id;
                }
    }
    uint64_t mul3(uint32_t a, uint32_t b, uint32_t c) const {
        uint64_t res = 0;
        for (int i = 0; i < N; ++i) if ((a >> i) & 1)
            for (int j = 0; j < N; ++j) if ((b >> j) & 1)
                for (int k = 0; k < N; ++k) if ((c >> k) & 1)
                    res ^= (1ULL << idx[i][j][k]);
        return res;
    }
};

// ============================================================================
// PART 1: EXACT EXHAUSTIVE CHECK OF m=5 OVER F_2 AT s=2, c=1 WITH EXACT VECTORS
// ============================================================================
// For a fixed ordered 5-tuple of MACs (u_t, a_t, b_t), t=0..4:
// Unknowns are:
//   w_0..w_4 in F_2 (5 bits, dirty target coords! Note w_4 doesn't affect alpha/beta except orthogonality at t=4)
//   For each t=1..4: p_t in F_2^2, q_t in F_2^2 satisfying:
//     p_t . u_t = eta_t * w_t
//     q_t . u_t = eta'_t * w_t
//     and if a_t != b_t, (p_t, eta_t) != (q_t, eta'_t) (linearly independent rows of GL_3!)
// Notice! For fixed w = (w_0..w_4) (ONLY 32 choices!!), for each t=1..4:
//   - p_t has 2 solutions to p_t . u_t = eta_t * w_t -> parameterized by ONE bit x_t!
//   - q_t has 2 solutions to q_t . u_t = eta'_t * w_t -> parameterized by ONE bit y_t!
//   - If a_t != b_t and eta_t == eta'_t, linear independence forces x_t != y_t (so y_t = x_t ^ 1)!
//   - If a_t == b_t (square), x_t == y_t!
// SO FOR EACH FIXED w (32 choices), THERE ARE AT MOST 8 BINARY VARIABLES (x_1..x_4, y_1..y_4),
// AND E_2 C(T) = (0, 0) IS A LINEAR SYSTEM IN THOSE <= 8 VARIABLES OVER F_2!!

bool solve_f2_small(const vector<uint16_t>& eqs, int nvars, uint16_t& sol_out) {
    uint16_t basis[16] = {0};
    for (uint16_t row : eqs) {
        uint16_t cur = row;
        for (int b = nvars - 1; b >= 0; --b) {
            if ((cur >> b) & 1) {
                if (basis[b]) cur ^= basis[b];
                else { basis[b] = cur; cur = 0; break; }
            }
        }
        if (cur & (1u << 15)) return false;
    }
    uint16_t x = 0;
    for (int b = 0; b < nvars; ++b) {
        if (!basis[b]) continue;
        uint16_t rhs = (basis[b] >> 15) & 1;
        uint16_t lower = basis[b] & ((1u << b) - 1);
        if (rhs ^ __builtin_parity(lower & x)) x |= (1u << b);
    }
    sol_out = x;
    return true;
}

void exact_f2_c1_m5() {
    cout << "=== [PART 1] 100% Exhaustive Exact-Vector Check: F_2, s=2, c=1, m=5 on (x1*y1, x2*y2) ===\n";
    F2QuadSpace Q(5);
    F2CubicSpace C(5);
    uint32_t target0 = Q.mon(0, 1);
    uint32_t target1 = Q.mon(2, 3);

    struct Pair { uint8_t a, b; uint32_t prod; };
    vector<Pair> pairs;
    for (int a = 1; a < 32; ++a)
        for (int b = a; b < 32; ++b) {
            // Allow ALL legal pairs at s=2, c=1:
            //   - any distinct-source pair (a != b) with at least one dirty operand (s=2 Clean-Subspace Claim),
            //   - ANY equal-operand pair (a == b), INCLUDING clean squares (a == b, eta == 0)! (Referee #2 F4 fix)
            if (a != b && !(((a >> 4) & 1) || ((b >> 4) & 1))) continue;
            pairs.push_back({(uint8_t)a, (uint8_t)b, Q.mul_lin(a, b)});
        }

    vector<vector<int>> by_prod1(1 << 15);
    for (int i = 0; i < (int)pairs.size(); ++i) by_prod1[pairs[i].prod].push_back(i);
    struct Pair2 { uint16_t i, j; };
    vector<vector<Pair2>> by_prod2(1 << 15);
    for (int i = 0; i < (int)pairs.size(); ++i)
        for (int j = i; j < (int)pairs.size(); ++j)
            by_prod2[pairs[i].prod ^ pairs[j].prod].push_back({(uint16_t)i, (uint16_t)j});

    // Helper: dot product of 2-bit vectors mod 2
    auto dot2 = [](int x, int y) { return __builtin_parity(x & y); };
    // Particular solution p0 to p . u = rhs, and null vector nu (u != 0 in {1,2,3})
    // u=1 (01): perp = 2 (10), part(1) = 1
    // u=2 (10): perp = 1 (01), part(1) = 2
    // u=3 (11): perp = 3 (11), part(1) = 1
    int perp_u[4] = {0, 2, 1, 3};
    int part_u[4] = {0, 1, 2, 1};

    auto check_exact_vectors_all_orders = [&](const vector<int>& pidxs, const vector<int>& us, bool require_restore) -> bool {
        const int K = 5;
        vector<int> perm = {0, 1, 2, 3, 4};
        // Precompute cubic masks between every pair of MACs (s, t)
        uint64_t m_a[5][5], m_b[5][5];
        for (int s = 0; s < K; ++s) {
            for (int t = 0; t < K; ++t) {
                m_a[s][t] = C.mul3(pairs[pidxs[s]].a, pairs[pidxs[s]].b, pairs[pidxs[t]].b);
                m_b[s][t] = C.mul3(pairs[pidxs[s]].a, pairs[pidxs[s]].b, pairs[pidxs[t]].a);
            }
        }
        do {
            // Try all 32 choices of w = (w_0..w_4) in F_2^5!
            for (int wmask = 0; wmask < 32; ++wmask) {
                if (require_restore) {
                    uint32_t qcat = 0;
                    for (int t = 0; t < K; ++t)
                        if ((wmask >> t) & 1) qcat ^= pairs[pidxs[perm[t]]].prod;
                    if (qcat != 0) continue;
                }
                // Variables: x_1, y_1, x_2, y_2, x_3, y_3, x_4, y_4 (8 bits: 2*(t-1) and 2*(t-1)+1)
                uint64_t c0_const = 0, c1_const = 0;
                uint64_t c0_var[8] = {0}, c1_var[8] = {0};
                vector<uint16_t> eqs;
                eqs.reserve(2 * C.M + 8);
                for (int t = 1; t < K; ++t) {
                    int pt = perm[t];
                    int ut = us[pt];
                    int wt = (wmask >> t) & 1;
                    int a = pairs[pidxs[pt]].a, b = pairs[pidxs[pt]].b;
                    int eta = (a >> 4) & 1, etap = (b >> 4) & 1;
                    int p0 = (eta & wt) ? part_u[ut] : 0;
                    int q0 = (etap & wt) ? part_u[ut] : 0;
                    int nu = perp_u[ut];
                    int vx = 2 * (t - 1), vy = 2 * (t - 1) + 1;
                    // Nonzero row condition: (p_t, eta_t) != (0,0,0) and (q_t, eta'_t) != (0,0,0)!
                    // Note (Referee #2 F4 fix): when a == b and eta == 1, TWO distinct registers j_t != k_t
                    // MAY hold the identical dirty linear form (x_t != y_t) OR square (x_t == y_t), so we do NOT
                    // force x_t ^ y_t = 0 when a == b, eta == 1! (When a == b, eta == 0, the lines below already
                    // force x_t = y_t = 1, covering clean squares cleanly!)
                    if (eta == 0)  eqs.push_back((1u << vx) | (1u << 15));
                    if (etap == 0) eqs.push_back((1u << vy) | (1u << 15));
                    if (a != b && eta == etap) {
                        // distinct source with same dirty bit -> p_t != q_t -> x_t ^ y_t = 1
                        eqs.push_back((1u << vx) | (1u << vy) | (1u << 15));
                    }
                    // Accumulate cubic terms for s < t
                    for (int s = 0; s < t; ++s) {
                        int ps = perm[s];
                        int us_ = us[ps];
                        int ws = (wmask >> s) & 1;
                        int a_const = dot2(p0, us_) ^ (eta & ws);
                        int a_lin   = dot2(nu, us_);
                        int b_const = dot2(q0, us_) ^ (etap & ws);
                        int b_lin   = dot2(nu, us_);
                        uint64_t ma = m_a[ps][pt];
                        uint64_t mb = m_b[ps][pt];
                        if (ut & 1) {
                            if (a_const) c0_const ^= ma;
                            if (b_const) c0_const ^= mb;
                            if (a_lin)   c0_var[vx] ^= ma;
                            if (b_lin)   c0_var[vy] ^= mb;
                        }
                        if (ut & 2) {
                            if (a_const) c1_const ^= ma;
                            if (b_const) c1_const ^= mb;
                            if (a_lin)   c1_var[vx] ^= ma;
                            if (b_lin)   c1_var[vy] ^= mb;
                        }
                    }
                }
                for (int m_id = 0; m_id < C.M; ++m_id) {
                    uint16_t r0 = 0, r1 = 0;
                    for (int v = 0; v < 8; ++v) {
                        if ((c0_var[v] >> m_id) & 1ULL) r0 |= (1u << v);
                        if ((c1_var[v] >> m_id) & 1ULL) r1 |= (1u << v);
                    }
                    if ((c0_const >> m_id) & 1ULL) r0 |= (1u << 15);
                    if ((c1_const >> m_id) & 1ULL) r1 |= (1u << 15);
                    if (r0) eqs.push_back(r0);
                    if (r1) eqs.push_back(r1);
                }
                uint16_t sol = 0;
                if (solve_f2_small(eqs, 8, sol)) {
                    static atomic<int> printed{0};
                    if (printed.fetch_add(1) < 10) {
                        cout << "  [EXACT VECTOR HIT! restore=" << require_restore << "] wmask=" << wmask
                             << " u=[";
                        for (int t = 0; t < K; ++t) cout << us[perm[t]] << (t+1<K?",":"");
                        cout << "] pairs=[";
                        for (int t = 0; t < K; ++t) {
                            int pi = pidxs[perm[t]];
                            cout << "(" << (int)pairs[pi].a << "," << (int)pairs[pi].b << ")" << (t+1<K?",":"");
                        }
                        cout << "] sol=" << sol << endl;
                    }
                    return true;
                }
            }
        } while (next_permutation(perm.begin(), perm.end()));
        return false;
    };

    auto get_sum_list = [&](int cnt, uint32_t target_val, vector<vector<int>>& out) {
        out.clear();
        if (cnt == 0) { if (target_val == 0) out.push_back({}); }
        else if (cnt == 1) { for (int i : by_prod1[target_val]) out.push_back({i}); }
        else if (cnt == 2) { for (auto& pr : by_prod2[target_val]) out.push_back({pr.i, pr.j}); }
    };

    // Test ALL buckets of m=5!
    const int m = 5;
    long long tot_q = 0, tot_hit_norestore = 0;
    for (int n3 = 0; n3 <= m; ++n3) {
        for (int n1 = 0; n1 <= m - n3; ++n1) {
            int n2 = m - n3 - n1;
            if (n1 < n2) continue;
            if (n1 + n3 < 2 || n2 + n3 < 2 || n1 + n2 < 2) continue;

            atomic<long long> a_qh{0}, a_ch{0};
            if (n1 <= 2 && n2 <= 2 && n3 <= 2) {
                vector<uint32_t> xs;
                for (uint32_t X = 0; X < (1u << 15); ++X) {
                    bool ok3 = (n3 == 0 ? X == 0 : (n3 == 1 ? !by_prod1[X].empty() : !by_prod2[X].empty()));
                    bool ok1 = (n1 == 0 ? (target0^X) == 0 : (n1 == 1 ? !by_prod1[target0^X].empty() : !by_prod2[target0^X].empty()));
                    bool ok2 = (n2 == 0 ? (target1^X) == 0 : (n2 == 1 ? !by_prod1[target1^X].empty() : !by_prod2[target1^X].empty()));
                    if (ok1 && ok2 && ok3) xs.push_back(X);
                }
                atomic<size_t> next_idx{0};
                int nthr = min(8, max(1, (int)xs.size()));
                vector<thread> threads;
                for (int tid = 0; tid < nthr; ++tid) {
                    threads.emplace_back([&]() {
                        vector<vector<int>> l1, l2, l3;
                        while (true) {
                            size_t idx = next_idx.fetch_add(1);
                            if (idx >= xs.size()) break;
                            uint32_t X = xs[idx];
                            get_sum_list(n1, target0 ^ X, l1);
                            get_sum_list(n2, target1 ^ X, l2);
                            get_sum_list(n3, X, l3);
                            for (auto& v1 : l1) for (auto& v2 : l2) for (auto& v3 : l3) {
                                a_qh.fetch_add(1);
                                vector<int> pidxs, us;
                                for (int x : v1) { pidxs.push_back(x); us.push_back(1); }
                                for (int x : v2) { pidxs.push_back(x); us.push_back(2); }
                                for (int x : v3) { pidxs.push_back(x); us.push_back(3); }
                                if (check_exact_vectors_all_orders(pidxs, us, false)) a_ch.fetch_add(1);
                            }
                        }
                    });
                }
                for (auto& th : threads) th.join();
            } else if (n1 == 3) {
                vector<uint32_t> xs;
                for (uint32_t X = 0; X < (1u << 15); ++X) {
                    bool ok3 = (n3 == 0 ? X == 0 : (n3 == 1 ? !by_prod1[X].empty() : !by_prod2[X].empty()));
                    bool ok2 = (n2 == 0 ? (target1^X) == 0 : (n2 == 1 ? !by_prod1[target1^X].empty() : !by_prod2[target1^X].empty()));
                    if (ok3 && ok2) xs.push_back(X);
                }
                atomic<size_t> next_idx{0};
                int nthr = min(8, max(1, (int)xs.size()));
                vector<thread> threads;
                for (int tid = 0; tid < nthr; ++tid) {
                    threads.emplace_back([&]() {
                        vector<vector<int>> l2, l3;
                        while (true) {
                            size_t idx = next_idx.fetch_add(1);
                            if (idx >= xs.size()) break;
                            uint32_t X = xs[idx];
                            uint32_t t0 = target0 ^ X;
                            get_sum_list(n2, target1 ^ X, l2);
                            get_sum_list(n3, X, l3);
                            for (int i1 = 0; i1 < (int)pairs.size(); ++i1) {
                                uint32_t rem = t0 ^ pairs[i1].prod;
                                for (auto& pr : by_prod2[rem]) {
                                    if (pr.i < i1) continue;
                                    for (auto& v2 : l2) for (auto& v3 : l3) {
                                        a_qh.fetch_add(1);
                                        vector<int> pidxs = {i1, pr.i, pr.j};
                                        vector<int> us = {1, 1, 1};
                                        for (int x : v2) { pidxs.push_back(x); us.push_back(2); }
                                        for (int x : v3) { pidxs.push_back(x); us.push_back(3); }
                                        if (check_exact_vectors_all_orders(pidxs, us, false)) a_ch.fetch_add(1);
                                    }
                                }
                            }
                        }
                    });
                }
                for (auto& th : threads) th.join();
            } else if (n3 == 3) {
                vector<uint32_t> xs;
                for (uint32_t X = 0; X < (1u << 15); ++X) {
                    bool ok1 = (n1 == 0 ? (target0^X) == 0 : (n1 == 1 ? !by_prod1[target0^X].empty() : !by_prod2[target0^X].empty()));
                    bool ok2 = (n2 == 0 ? (target1^X) == 0 : (n2 == 1 ? !by_prod1[target1^X].empty() : !by_prod2[target1^X].empty()));
                    if (ok1 && ok2) xs.push_back(X);
                }
                atomic<size_t> next_idx{0};
                int nthr = min(8, max(1, (int)xs.size()));
                vector<thread> threads;
                for (int tid = 0; tid < nthr; ++tid) {
                    threads.emplace_back([&]() {
                        vector<vector<int>> l1, l2;
                        while (true) {
                            size_t idx = next_idx.fetch_add(1);
                            if (idx >= xs.size()) break;
                            uint32_t X = xs[idx];
                            get_sum_list(n1, target0 ^ X, l1);
                            get_sum_list(n2, target1 ^ X, l2);
                            for (int i1 = 0; i1 < (int)pairs.size(); ++i1) {
                                uint32_t rem = X ^ pairs[i1].prod;
                                for (auto& pr : by_prod2[rem]) {
                                    if (pr.i < i1) continue;
                                    for (auto& v1 : l1) for (auto& v2 : l2) {
                                        a_qh.fetch_add(1);
                                        vector<int> pidxs, us;
                                        for (int x : v1) { pidxs.push_back(x); us.push_back(1); }
                                        for (int x : v2) { pidxs.push_back(x); us.push_back(2); }
                                        pidxs.push_back(i1); us.push_back(3);
                                        pidxs.push_back(pr.i); us.push_back(3);
                                        pidxs.push_back(pr.j); us.push_back(3);
                                        if (check_exact_vectors_all_orders(pidxs, us, false)) a_ch.fetch_add(1);
                                    }
                                }
                            }
                        }
                    });
                }
                for (auto& th : threads) th.join();
            }
            cout << "  Bucket (n1=" << n1 << ", n2=" << n2 << ", n3=" << n3
                 << "): quad_hits=" << a_qh.load() << ", exact_vector_hits=" << a_ch.load() << endl;
            tot_q += a_qh.load();
            tot_hit_norestore += a_ch.load();
        }
    }
    cout << "TOTAL [F_2, s=2, c=1, m=5, all 5-retained non-zero decomps]: quad_hits=" << tot_q
         << ", exact_vector_hits=" << tot_hit_norestore << endl;

    // PART 1B (Referee #2 F4 closure): Exhaustively check ALL 4-MAC decompositions of (x1*y1, x2*y2)
    // extended by EITHER:
    //   (i)  a 5th retained MAC with a_5 = 0 (P_5 = 0, L_{j_5} = 0, dirty L_{k_5} in [16..31], u_5 in {1,2,3}), OR
    //   (ii) a 5th unretained MAC (u_5 = 0, w_5 = 1, ANY pair (a_5, b_5) in pairs)!
    cout << "=== [PART 1B] Exhaustive Check of 4-MAC Decomps + 5th (a=0 or u=0 Unretained) MAC ===\n";
    vector<pair<vector<int>, vector<int>>> four_decomps;
    for (int n3 = 0; n3 <= 4; ++n3) {
        for (int n1 = 0; n1 <= 4 - n3; ++n1) {
            int n2 = 4 - n3 - n1;
            if (n1 < n2) continue;
            if (n1 + n3 < 2 || n2 + n3 < 2 || n1 + n2 < 2) continue;
            vector<vector<int>> l1, l2, l3;
            for (uint32_t X = 0; X < (1u << 15); ++X) {
                bool ok3 = (n3 == 0 ? X == 0 : (n3 == 1 ? !by_prod1[X].empty() : !by_prod2[X].empty()));
                bool ok1 = (n1 == 0 ? (target0^X) == 0 : (n1 == 1 ? !by_prod1[target0^X].empty() : !by_prod2[target0^X].empty()));
                bool ok2 = (n2 == 0 ? (target1^X) == 0 : (n2 == 1 ? !by_prod1[target1^X].empty() : !by_prod2[target1^X].empty()));
                if (!ok1 || !ok2 || !ok3) continue;
                get_sum_list(n1, target0 ^ X, l1);
                get_sum_list(n2, target1 ^ X, l2);
                get_sum_list(n3, X, l3);
                for (auto& v1 : l1) for (auto& v2 : l2) for (auto& v3 : l3) {
                    vector<int> pidxs, us;
                    for (int x : v1) { pidxs.push_back(x); us.push_back(1); }
                    for (int x : v2) { pidxs.push_back(x); us.push_back(2); }
                    for (int x : v3) { pidxs.push_back(x); us.push_back(3); }
                    four_decomps.push_back({pidxs, us});
                }
            }
        }
    }
    cout << "  Found " << four_decomps.size() << " 4-MAC base decompositions (symmetrized n1 >= n2).\n";

    // Helper for arbitrary 5-tuple with possible a=0 or u=0 MAC:
    auto check_extended_5 = [&](const array<uint8_t, 5>& as, const array<uint8_t, 5>& bs, const array<int, 5>& us) -> bool {
        // Compute cubic masks m_a[s][t] = a_s * b_s * b_t and m_b[s][t] = a_s * b_s * a_t
        uint64_t m_a[5][5], m_b[5][5];
        for (int s = 0; s < 5; ++s) {
            for (int t = 0; t < 5; ++t) {
                m_a[s][t] = (as[s] && bs[s] && bs[t]) ? C.mul3(as[s], bs[s], bs[t]) : 0ULL;
                m_b[s][t] = (as[s] && bs[s] && as[t]) ? C.mul3(as[s], bs[s], as[t]) : 0ULL;
            }
        }
        // Only check valid wmasks (if u_t == 0, then w_t MUST be 1 since (u_t, w_t) != 0)
        for (int wmask = 0; wmask < 32; ++wmask) {
            bool w_ok = true;
            for (int t = 0; t < 5; ++t) {
                if (us[t] == 0 && !((wmask >> t) & 1)) { w_ok = false; break; }
            }
            if (!w_ok) continue;
            // For each t >= 1 with us[t] != 0: 2 vars (vx, vy) parameterizing p_t, q_t.
            // (If us[t] == 0, MAC t does NOT enter E_2 C(T) directly, though its P_t enters Q(t'-1) via w_t=1!)
            uint64_t c0_const = 0, c1_const = 0;
            uint64_t c0_var[8] = {0}, c1_var[8] = {0};
            vector<uint16_t> eqs;
            eqs.reserve(2 * C.M + 8);
            for (int t = 1; t < 5; ++t) {
                int ut = us[t];
                if (ut == 0) continue;
                int wt = (wmask >> t) & 1;
                int a = as[t], b = bs[t];
                int eta = (a >> 4) & 1, etap = (b >> 4) & 1;
                int p0 = (eta & wt) ? part_u[ut] : 0;
                int q0 = (etap & wt) ? part_u[ut] : 0;
                int nu = perp_u[ut];
                int vx = 2 * (t - 1), vy = 2 * (t - 1) + 1;
                if (eta == 0)  eqs.push_back((1u << vx) | (1u << 15));
                if (etap == 0) eqs.push_back((1u << vy) | (1u << 15));
                if (a != b && eta == etap) eqs.push_back((1u << vx) | (1u << vy) | (1u << 15));
                for (int s = 0; s < t; ++s) {
                    int us_ = us[s];
                    int ws = (wmask >> s) & 1;
                    int a_const = dot2(p0, us_) ^ (eta & ws);
                    int a_lin   = dot2(nu, us_);
                    int b_const = dot2(q0, us_) ^ (etap & ws);
                    int b_lin   = dot2(nu, us_);
                    uint64_t ma = m_a[s][t];
                    uint64_t mb = m_b[s][t];
                    if (ut & 1) {
                        if (a_const) c0_const ^= ma;
                        if (b_const) c0_const ^= mb;
                        if (a_lin)   c0_var[vx] ^= ma;
                        if (b_lin)   c0_var[vy] ^= mb;
                    }
                    if (ut & 2) {
                        if (a_const) c1_const ^= ma;
                        if (b_const) c1_const ^= mb;
                        if (a_lin)   c1_var[vx] ^= ma;
                        if (b_lin)   c1_var[vy] ^= mb;
                    }
                }
            }
            for (int m_id = 0; m_id < C.M; ++m_id) {
                uint16_t r0 = 0, r1 = 0;
                for (int v = 0; v < 8; ++v) {
                    if ((c0_var[v] >> m_id) & 1ULL) r0 |= (1u << v);
                    if ((c1_var[v] >> m_id) & 1ULL) r1 |= (1u << v);
                }
                if ((c0_const >> m_id) & 1ULL) r0 |= (1u << 15);
                if ((c1_const >> m_id) & 1ULL) r1 |= (1u << 15);
                if (r0) eqs.push_back(r0);
                if (r1) eqs.push_back(r1);
            }
            uint16_t sol = 0;
            if (solve_f2_small(eqs, 8, sol)) return true;
        }
        return false;
    };

    // For u=0, w=1 forces eta=eta'=0. Include the zero product and every
    // unordered clean pair, even those disallowed in a retained gate.
    vector<pair<uint8_t, uint8_t>> unret_reps{{0, 0}};
    for (int a=1; a<16; ++a) for (int b=a; b<16; ++b)
        unret_reps.emplace_back(a,b);
    cout << "  unretained product representatives: " << unret_reps.size() << endl;
    if (unret_reps.size()!=121 || four_decomps.size()!=608) exit(1);
    atomic<long long> hits_a0{0}, hits_unret{0};
    atomic<size_t> next_4{0};
    vector<thread> ths4;
    for (int tid = 0; tid < 8; ++tid) {
        ths4.emplace_back([&]() {
            while (true) {
                size_t idx = next_4.fetch_add(1);
                if (idx >= four_decomps.size()) break;
                const auto& pidxs = four_decomps[idx].first;
                const auto& us4 = four_decomps[idx].second;
                array<int, 4> perm4 = {0, 1, 2, 3};
                do {
                    // (i) Insert a_5 = 0 retained MAC at any position pos in [0..4] (at pos=0 it contributes 0 to Q and C!)
                    for (int pos = 0; pos <= 4; ++pos) {
                        for (int b5 = 0; b5 < 32; ++b5) {
                            if (b5 > 0 && b5 < 16) continue;
                            for (int u5 = 1; u5 <= 3; ++u5) {
                                array<uint8_t, 5> as{}, bs{};
                                array<int, 5> us{};
                                int q = 0;
                                for (int t = 0; t < 5; ++t) {
                                    if (t == pos) { as[t] = 0; bs[t] = (uint8_t)b5; us[t] = u5; }
                                    else { as[t] = pairs[pidxs[perm4[q]]].a; bs[t] = pairs[pidxs[perm4[q]]].b; us[t] = us4[perm4[q]]; ++q; }
                                }
                                if (check_extended_5(as, bs, us)) hits_a0.fetch_add(1);
                            }
                        }
                    }
                    // (ii) Insert u_5 = 0 unretained MAC at any position pos in [0..4] (at pos=4 it affects nothing!)
                    for (int pos = 0; pos <= 4; ++pos) {
                        for (const auto& rep : unret_reps) {
                            array<uint8_t, 5> as{}, bs{};
                            array<int, 5> us{};
                            int q = 0;
                            for (int t = 0; t < 5; ++t) {
                                if (t == pos) { as[t] = rep.first; bs[t] = rep.second; us[t] = 0; }
                                else { as[t] = pairs[pidxs[perm4[q]]].a; bs[t] = pairs[pidxs[perm4[q]]].b; us[t] = us4[perm4[q]]; ++q; }
                            }
                            if (check_extended_5(as, bs, us)) hits_unret.fetch_add(1);
                        }
                    }
                } while (next_permutation(perm4.begin(), perm4.end()));
            }
        });
    }
    for (auto& th : ths4) th.join();
    cout << "TOTAL [PART 1B]: hits_a0=" << hits_a0.load() << ", hits_unret=" << hits_unret.load() << endl;
    if (tot_hit_norestore != 0 || hits_a0.load() != 0 || hits_unret.load() != 0) exit(1);
}

int main() {
    auto t0 = chrono::steady_clock::now();
    exact_f2_c1_m5();
    auto t1 = chrono::steady_clock::now();
    cout << "Elapsed: " << chrono::duration<double>(t1 - t0).count() << " s\n";
    return 0;
}
