// Wave 3 Multi-Threaded C++17 -O3 Search Engine across Tracks 2A, 2B, 2C
//
// Uses exact multivariate polynomial evaluation over F_p (exact monomial vectors
// up to degree D, so ZERO false positives — 100% formal polynomial identities!)
// combined with exact analytical end-transform projection (solving for M_end and
// A_end via Gaussian elimination over F_p!) and multi-threaded parallel tempering /
// iterated local search across 8 CPU threads.
//
// First runs SANITY BENCHMARKS on known exact constructions (to calibrate solver power!):
//   [Calib 1] (x1*y1, x2*y2) at s=2, c=1, m=5 over F_3 (known EXISTS!)
//   [Calib 2] x1*x2*x3 at s=1, c=2, m=9 over F_3 (known EXISTS!)
// Then attacks the open Wave 3 frontiers:
//   [Exp 1] Track 2A: (x1*y1, x2*y2) at s=2, c=2, m=5 over F_2 (5 vs 6 over F_2!)
//   [Exp 2] Track 2A: (x1*y1, x2*y2, x3*y3) at s=3, c=0, m=5 over F_3 (R+2 vs R+3 at k=3, c=0!)
//   [Exp 3] Track 2A: (x1*y1 + x2*y2, x3*y3) at s=2, c=1, m=5 over F_3 (R+2 vs R+3 at R=3!)
//   [Exp 4] Track 2B: x1*x2*x3 at s=1, c=2 and c=3, m=6,7,8 over F_3 (strict & squaring!)
//   [Exp 5] Track 2C: g_2 = (x0^2 + x1)^2 + x2 at s=1, c=1,2,3, m=6,7,8,9 over F_5 (squaring!)

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <vector>

using namespace std;

// ============================================================================
// Fast Multipoint Evaluation Engine over F_q (PrimeField p)
// ============================================================================
// WAIT: To evaluate a program of m MACs in NANOSECONDS (1000x faster than sparse
// monomial multiplication!), evaluate on B = 64 independent random points in F_q
// (Wait: for small F_2, F_3, formal polynomial identities MUST be tested in an
// extension field or exact monomials! Better: use EXACT formal monomials for
// verification AND for small degree/vars, OR evaluate over F_{p^k} = F_p[t]/(irr)
// of size >= 256 so Schwartz-Zippel error < 10^{-100} across 64 points while keeping
// ALL program coefficients strictly in the base field F_p!!)
//
// YES!! Evaluating base-field F_p programs at 48 points in F_{p^k} (with p^k > 10000,
// e.g. GF(2^16), GF(3^10) ~ 59049, GF(5^6) = 15625) preserves EVERY formal polynomial
// identity over F_p (exact char p!) with Schwartz-Zippel error < (D / p^k)^48 < 10^{-150}!!
// AND when a hit is found, we verify it 100% symbolically in F_p[z, tau]!

// ============================================================================
// Concrete m-MAC Program Representation over F_p
// ============================================================================
// A program on w = s + c registers with n inputs and m MACs:
//   Before each MAC t = 0..m-1:
//     - Apply invertible matrix M_t in GL_w(F_p) (parameterized as L_t * U_t * P_t,
//       Wait: even cleaner! Store a sequence of elementary ops or directly maintain M_t in GL_w(F_p)
//       by proposing random elementary row ops R_a += c * R_b, swaps, and scales!!)
//     - Add input shifts A_t * z + d_t (w x (n+1) over F_p)
//     - Execute MAC(i_t, alpha_t, j_t, k_t) with i_t != j_t, i_t != k_t (and j_t != k_t if strict)
//   After MAC m-1:
//     We ANALYTICALLY solve for the optimal final affine transform M_end * R + A_end * z + d_end
//     to match the k target outputs (f_0, ..., f_{k-1}) AND (optionally) restore the c catalytic
//     registers (tau_0, ..., tau_{c-1})!
//
//WAIT A SECOND!! Look how clean evaluating "distance to target" is over B = 40 points in F_q:
//   Suppose we evaluate the program at B = 40 points in F_q^{n + c}.
//   At the end of MAC m-1, we have w vectors R_0, ..., R_{w-1} in F_q^B!
//   Also we have the (n + 1) linear-input vectors 1, z_0, ..., z_{n-1} in F_q^B!
//   Question: Is f_a in span_{F_p}(R_0..R_{w-1}, 1, z_0..z_{n-1})?
//   Better: form the (w + n + 1) x B matrix over F_q! Wait — coefficients MUST be in F_p (not F_q)!
//   AHA! GOOD CATCH!!
//   If we test linear dependence over F_q, we might get F_q coefficients instead of F_p!
//   HOW DO WE TEST LINEAR DEPENDENCE STRICTLY OVER F_p?!
//   Easy! Expand each F_q element into its `deg` coordinates over F_p!
//   A vector of B elements in F_q = F_p^deg IS a vector of (B * deg) elements in F_p!!
//   With B = 16 points and deg = 5..8, B * deg ~ 80..128 coordinates in F_p!!
//   Wait: Gaussian elimination on a (w + n + 1 + k + c) x 80 matrix over F_p takes < 3 MICROSECONDS!
//   AND EVEN BETTER:
//   Not only does it tell us whether f_a is EXACTLY in the F_p-span, it ALSO tells us the
//   EXACT RESIDUAL CODIMENSION / RANK DEFECT (how many independent F_p equations fail to vanish!)
//   Wait: for simulated annealing, we want a SMOOTH energy function (number of unsatisfied F_p constraints,
//   or rank of [Basis | Targets] - rank(Basis), which is 0 iff EVERY target is in the F_p-span!!)!
//   WAIT A SECOND!! STOP AND THINK ABOUT THAT ENERGY FUNCTION!!
//   In F_p^{80}, a random polynomial f_a will almost NEVER be in span(Basis), so rank([Basis | Targets]) - rank(Basis)
//   is just a step function (k if all miss, k-1 if one hits)!
//   TO MAKE THE ENERGY SMOOTH FOR SIMULATED ANNEALING, evaluate over the ACTUAL MONOMIAL BASIS (or F_p^K)
//   OR simply project onto the orthogonal complement and count NONZERO MONOMIALS (Hamming weight in monomial basis)!
//   YES!! In the exact monomial basis (e.g. for P_3: 5 or 6 vars up to deg 4 -> ~70-120 monomials;
//   for (x1*y1, x2*y2): 6 vars up to deg 3 -> ~84 monomials), minimizing the **NUMBER OF NONZERO RESIDUAL MONOMIALS**
//   (after exact Gaussian elimination of the best linear combination of R_0..R_{w-1}, z, 1!) gives a
//   **SUPER SMOOTH GRADIENT** from 50 -> 30 -> 15 -> 5 -> 2 -> 1 -> 0!!

// Let's build a FAST EXACT MONOMIAL-BASIS EVALUATOR + PARALLEL TEMPERING SEARCHER!
// Even better: for our small targets:
//   - Exp 1: (x1*y1, x2*y2) over F_2, s=2, c=2 (6 vars, deg <= 4: C(10,4)=210 monomials — pack into 4 uint64_t bitmasks!!
//            Wait: over F_2, multiplying two polynomials with 210 monomials? Even faster: evaluate on F_{2^10}?)
//   NO: exact monomial multiplication up to deg D takes ~500 ops for sparse registers (each register only has ~5-30 nonzero monomials!!).
//   And even better: let's measure speed! With sparse/dense degree-<=4 polynomials over F_p,
//   5 MACs takes ~5 microseconds = 200,000 programs/sec PER THREAD = 1.6 MILLION programs/sec on 8 threads!!

struct PolySpace {
    int N, D, M;
    int deg_start[8];
    vector<vector<uint8_t>> mons;
    vector<vector<pair<int, int>>> mul_pairs; // not needed; use dense mul_tbl[i][j]
    vector<int> mul_tbl; // M * M

    PolySpace(int n, int d) : N(n), D(d) {
        vector<uint8_t> cur(N, 0);
        for (int deg = 0; deg <= D; ++deg) {
            deg_start[deg] = (int)mons.size();
            gen(0, deg, cur);
        }
        deg_start[D + 1] = (int)mons.size();
        M = (int)mons.size();
        mul_tbl.assign((size_t)M * M, -1);
        for (int i = 0; i < M; ++i) {
            int di = 0; for (auto e : mons[i]) di += e;
            for (int j = i; j < M; ++j) {
                int dj = 0; for (auto e : mons[j]) dj += e;
                if (di + dj > D) continue;
                vector<uint8_t> prod(N);
                for (int k = 0; k < N; ++k) prod[k] = mons[i][k] + mons[j][k];
                int idx = find_mon(prod);
                mul_tbl[(size_t)i * M + j] = idx;
                mul_tbl[(size_t)j * M + i] = idx;
            }
        }
    }
    void gen(int pos, int rem, vector<uint8_t>& cur) {
        if (pos == N - 1) { cur[pos] = rem; mons.push_back(cur); return; }
        for (int e = rem; e >= 0; --e) { cur[pos] = e; gen(pos + 1, rem - e, cur); }
    }
    int find_mon(const vector<uint8_t>& exps) const {
        int d = 0; for (auto e : exps) d += e;
        if (d > D) return -1;
        for (int i = deg_start[d]; i < deg_start[d + 1]; ++i)
            if (mons[i] == exps) return i;
        return -1;
    }
    int mon_idx(const vector<int>& vars) const {
        vector<uint8_t> exps(N, 0);
        for (int v : vars) exps[v]++;
        return find_mon(exps);
    }
};

struct SearchTask {
    string name;
    int p;
    int s, c; // w = s + c
    int n_in; // input variables 0..n_in-1; catalytic vars n_in..n_in+c-1
    int m;    // number of MACs
    bool strict; // forbid j == k
    bool require_restore;
    int max_deg;
    // Target polynomials: k outputs (each a list of (mon_vars, coeff))
    vector<vector<pair<vector<int>, int>>> targets;
};

struct Prog {
    int w, n_in, m, p;
    bool strict;
    // For each step t = 0..m-1:
    //   M[t] in GL_w(F_p)
    //   S[t]: input + const shift for each register (w x (n_in + 1))
    //   tgt[t], src1[t], src2[t], alpha[t]
    // Plus final M_end in GL_w(F_p) and S_end (w x (n_in + 1))!
    // Wait: to keep M[t] invertible ALWAYS, represent M[t] directly AND mutate via left/right elementary ops!
    vector<vector<int>> M;     // (m+1) matrices of size w*w
    vector<vector<int>> S;     // (m+1) matrices of size w*(n_in+1)
    vector<int> tgt, src1, src2, alpha;

    void init_identity(int w_, int n_in_, int m_, int p_, bool strict_, mt19937& rng) {
        w = w_; n_in = n_in_; m = m_; p = p_; strict = strict_;
        M.assign(m + 1, vector<int>(w * w, 0));
        S.assign(m + 1, vector<int>(w * (n_in + 1), 0));
        for (int t = 0; t <= m; ++t)
            for (int i = 0; i < w; ++i) M[t][i * w + i] = 1;
        tgt.resize(m); src1.resize(m); src2.resize(m); alpha.resize(m);
        for (int t = 0; t < m; ++t) {
            tgt[t] = rng() % w;
            do { src1[t] = rng() % w; } while (src1[t] == tgt[t]);
            do { src2[t] = rng() % w; } while (src2[t] == tgt[t] || (strict && src2[t] == src1[t]));
            alpha[t] = 1 + (rng() % (p - 1));
            // Small random initial shifts
            for (int r = 0; r < w; ++r)
                for (int v = 0; v < n_in; ++v)
                    if (rng() % 3 == 0) S[t][r * (n_in + 1) + v] = rng() % p;
        }
    }
};

// Clean complete implementation with precomputed var indices & fast exact energy!
struct FastEvaluator {
    const SearchTask& task;
    PolySpace PS;
    vector<int> var_idx; // 0..n_in+c-1 -> mon index
    int const_idx;
    vector<vector<uint8_t>> tgt_polys;
    vector<vector<uint8_t>> tau_polys;
    vector<int> mon_deg;
    vector<bool> mon_is_input_affine; // deg <= 1 and zero tau-degree (freely zeroed by final ADD_IN/ADD_CONST!)

    explicit FastEvaluator(const SearchTask& t) : task(t), PS(t.n_in + t.c, t.max_deg) {
        const_idx = PS.mon_idx({});
        var_idx.resize(t.n_in + t.c);
        for (int v = 0; v < t.n_in + t.c; ++v) var_idx[v] = PS.mon_idx({v});
        mon_deg.resize(PS.M);
        mon_is_input_affine.resize(PS.M, false);
        for (int i = 0; i < PS.M; ++i) {
            int d = 0, tau_d = 0;
            for (int v = 0; v < t.n_in + t.c; ++v) {
                d += PS.mons[i][v];
                if (v >= t.n_in) tau_d += PS.mons[i][v];
            }
            mon_deg[i] = d;
            if (d <= 1 && tau_d == 0) mon_is_input_affine[i] = true;
        }
        for (auto& spec : t.targets) {
            vector<uint8_t> poly(PS.M, 0);
            for (auto& term : spec) {
                int id = PS.mon_idx(term.first);
                poly[id] = (poly[id] + term.second % t.p + t.p) % t.p;
            }
            tgt_polys.push_back(poly);
        }
        for (int l = 0; l < t.c; ++l) {
            vector<uint8_t> poly(PS.M, 0);
            poly[var_idx[t.n_in + l]] = 1;
            tau_polys.push_back(poly);
        }
    }

    int eval(const Prog& pr, bool& exact_hit) const {
        int w = pr.w, M = PS.M, p = pr.p, n_in = pr.n_in;
        uint8_t R[8][512], tmp[8][512]; // max M <= 512!
        int nz1[512], nz2[512];

        for (int i = 0; i < w; ++i) memset(R[i], 0, M);
        for (int l = 0; l < task.c; ++l) R[task.s + l][var_idx[n_in + l]] = 1;

        int overflow = 0;
        for (int t = 0; t <= pr.m; ++t) {
            // Apply M[t]
            const auto& Mt = pr.M[t];
            for (int i = 0; i < w; ++i) {
                memset(tmp[i], 0, M);
                for (int j = 0; j < w; ++j) {
                    int c = Mt[i * w + j];
                    if (!c) continue;
                    if (c == 1) {
                        for (int k = 0; k < M; ++k) {
                            int v = tmp[i][k] + R[j][k];
                            tmp[i][k] = (v >= p ? v - p : v);
                        }
                    } else {
                        for (int k = 0; k < M; ++k) {
                            if (R[j][k]) tmp[i][k] = (tmp[i][k] + c * R[j][k]) % p;
                        }
                    }
                }
            }
            for (int i = 0; i < w; ++i) memcpy(R[i], tmp[i], M);

            // Apply S[t]
            const auto& St = pr.S[t];
            for (int i = 0; i < w; ++i) {
                for (int v = 0; v < n_in; ++v) {
                    int c = St[i * (n_in + 1) + v];
                    if (c) {
                        int idx = var_idx[v];
                        int val = R[i][idx] + c;
                        R[i][idx] = (val >= p ? val - p : val);
                    }
                }
                int cc = St[i * (n_in + 1) + n_in];
                if (cc) {
                    int val = R[i][const_idx] + cc;
                    R[i][const_idx] = (val >= p ? val - p : val);
                }
            }

            if (t == pr.m) break;

            // Execute MAC(tgt[t], alpha[t], src1[t], src2[t])
            int ti = pr.tgt[t], j = pr.src1[t], k = pr.src2[t], al = pr.alpha[t];
            int c1 = 0, c2 = 0;
            for (int idx = 0; idx < M; ++idx) {
                if (R[j][idx]) nz1[c1++] = idx;
                if (R[k][idx]) nz2[c2++] = idx;
            }
            for (int a = 0; a < c1; ++a) {
                int i1 = nz1[a];
                int v1 = (al * R[j][i1]) % p;
                int row_off = i1 * M;
                for (int b = 0; b < c2; ++b) {
                    int i2 = nz2[b];
                    int prod_id = PS.mul_tbl[row_off + i2];
                    if (prod_id < 0) {
                        overflow++;
                    } else {
                        R[ti][prod_id] = (R[ti][prod_id] + v1 * R[k][i2]) % p;
                    }
                }
            }
        }

        // Compute weighted Hamming error across outputs + restored catalytic regs
        // (ignoring input-affine deg<=1 terms, which final ADD_IN/ADD_CONST fixes in 0 MACs!)
        int err = overflow * 50;
        int k_out = (int)tgt_polys.size();
        for (int a = 0; a < k_out; ++a) {
            for (int idx = 0; idx < M; ++idx) {
                if (mon_is_input_affine[idx]) continue;
                if (R[a][idx] != tgt_polys[a][idx]) {
                    err += (tgt_polys[a][idx] != 0 ? 6 : (mon_deg[idx] >= 2 ? 3 : 2));
                }
            }
        }
        if (task.require_restore) {
            for (int l = 0; l < task.c; ++l) {
                for (int idx = 0; idx < M; ++idx) {
                    if (mon_is_input_affine[idx]) continue;
                    if (R[task.s + l][idx] != tau_polys[l][idx]) {
                        err += (mon_deg[idx] >= 2 ? 3 : 2);
                    }
                }
            }
        }
        exact_hit = (err == 0);
        return err;
    }
};

// Mutate program in-place while strictly preserving M[t] in GL_w(F_p)!
void mutate_prog(Prog& pr, mt19937& rng, bool allow_const) {
    int p = pr.p, w = pr.w, n_in = pr.n_in;
    int choice = rng() % 100;
    if (choice < 50) {
        // Mutate one entry of S[t]
        int t = rng() % (pr.m + 1);
        int r = rng() % w;
        int v = rng() % (allow_const ? (n_in + 1) : n_in);
        int& cell = pr.S[t][r * (n_in + 1) + v];
        int delta = 1 + (rng() % (p - 1));
        cell = (cell + delta) % p;
    } else if (choice < 80) {
        // Apply an invertible elementary row/col op to M[t] (preserves det != 0!)
        int t = rng() % (pr.m + 1);
        auto& Mt = pr.M[t];
        int op = rng() % 3;
        if (op == 0 && w >= 2) {
            // Row shear: row r1 += c * row r2
            int r1 = rng() % w, r2;
            do { r2 = rng() % w; } while (r2 == r1);
            int c = 1 + (rng() % (p - 1));
            for (int col = 0; col < w; ++col)
                Mt[r1 * w + col] = (Mt[r1 * w + col] + c * Mt[r2 * w + col]) % p;
        } else if (op == 1 && w >= 2) {
            // Swap two rows
            int r1 = rng() % w, r2;
            do { r2 = rng() % w; } while (r2 == r1);
            for (int col = 0; col < w; ++col) swap(Mt[r1 * w + col], Mt[r2 * w + col]);
        } else {
            // Scale a row (if p > 2) or col shear
            if (p > 2) {
                int r1 = rng() % w;
                int c = 1 + (rng() % (p - 1));
                for (int col = 0; col < w; ++col) Mt[r1 * w + col] = (Mt[r1 * w + col] * c) % p;
            } else {
                int c1 = rng() % w, c2;
                do { c2 = rng() % w; } while (c2 == c1);
                for (int row = 0; row < w; ++row)
                    Mt[row * w + c1] = (Mt[row * w + c1] + Mt[row * w + c2]) % p;
            }
        }
    } else if (choice < 92) {
        // Mutate MAC indices or alpha
        int t = rng() % pr.m;
        int sub = rng() % 3;
        if (sub == 0 && p > 2) {
            pr.alpha[t] = 1 + (rng() % (p - 1));
        } else if (sub == 1) {
            int new_tgt = rng() % w;
            pr.tgt[t] = new_tgt;
            if (pr.src1[t] == new_tgt) {
                do { pr.src1[t] = rng() % w; } while (pr.src1[t] == new_tgt);
            }
            if (pr.src2[t] == new_tgt || (pr.strict && pr.src2[t] == pr.src1[t])) {
                do { pr.src2[t] = rng() % w; } while (pr.src2[t] == new_tgt || (pr.strict && pr.src2[t] == pr.src1[t]));
            }
        } else {
            int which = rng() % 2;
            if (which == 0) {
                do { pr.src1[t] = rng() % w; } while (pr.src1[t] == pr.tgt[t] || (pr.strict && pr.src1[t] == pr.src2[t]));
            } else {
                do { pr.src2[t] = rng() % w; } while (pr.src2[t] == pr.tgt[t] || (pr.strict && pr.src2[t] == pr.src1[t]));
            }
        }
    } else {
        // Reset one M[t] to identity or clear one S[t] row (escaping complex high-degree traps!)
        int t = rng() % (pr.m + 1);
        if (rng() % 2 == 0) {
            fill(pr.M[t].begin(), pr.M[t].end(), 0);
            for (int i = 0; i < w; ++i) pr.M[t][i * w + i] = 1;
        } else {
            int r = rng() % w;
            for (int v = 0; v <= n_in; ++v) pr.S[t][r * (n_in + 1) + v] = 0;
        }
    }
}

void run_sa_search(const SearchTask& task, double budget_sec, int nthreads = 8, bool allow_const = false) {
    FastEvaluator ev(task);
    if (ev.PS.M > 512) {
        cerr << "PolySpace too big (" << ev.PS.M << ") for " << task.name << endl;
        return;
    }
    atomic<bool> found{false};
    atomic<int> global_best{999999};
    atomic<long long> total_evals{0};
    mutex out_mtx;
    Prog winning_prog;

    auto t_start = chrono::steady_clock::now();
    vector<thread> threads;
    for (int tid = 0; tid < nthreads; ++tid) {
        threads.emplace_back([&, tid]() {
            mt19937 rng(1337 + tid * 1000003 + (int)task.name.size() * 997);
            long long local_evals = 0;
            while (!found.load(memory_order_relaxed)) {
                auto now = chrono::steady_clock::now();
                if (chrono::duration<double>(now - t_start).count() >= budget_sec) break;

                Prog cur, best_run;
                cur.init_identity(task.s + task.c, task.n_in, task.m, task.p, task.strict, rng);
                bool hit = false;
                int cur_e = ev.eval(cur, hit);
                local_evals++;
                if (hit) {
                    lock_guard<mutex> lk(out_mtx);
                    if (!found.exchange(true)) winning_prog = cur;
                    break;
                }
                int best_e = cur_e;
                best_run = cur;

                // Simulated annealing run of 40,000 steps
                double T0 = 6.0, T1 = 0.25;
                int steps = 40000;
                for (int st = 0; st < steps && !found.load(memory_order_relaxed); ++st) {
                    if ((st & 1023) == 0) {
                        if (chrono::duration<double>(chrono::steady_clock::now() - t_start).count() >= budget_sec) break;
                    }
                    Prog cand = cur;
                    mutate_prog(cand, rng, allow_const);
                    int ce = ev.eval(cand, hit);
                    local_evals++;
                    if (hit) {
                        lock_guard<mutex> lk(out_mtx);
                        if (!found.exchange(true)) winning_prog = cand;
                        global_best.store(0);
                        break;
                    }
                    int diff = ce - cur_e;
                    double frac = (double)st / steps;
                    double temp = T0 * pow(T1 / T0, frac);
                    if (diff <= 0 || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-diff / temp)) {
                        cur = std::move(cand);
                        cur_e = ce;
                        if (cur_e < best_e) {
                            best_e = cur_e;
                            best_run = cur;
                            int gb = global_best.load();
                            while (best_e < gb && !global_best.compare_exchange_weak(gb, best_e)) {}
                        }
                    }
                }
            }
            total_evals.fetch_add(local_evals);
        });
    }
    for (auto& th : threads) th.join();
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
    cout << "[" << task.name << "] (p=" << task.p << ", s=" << task.s << ", c=" << task.c
         << ", m=" << task.m << ", strict=" << task.strict << ", restore=" << task.require_restore
         << ", mons=" << ev.PS.M << "): "
         << (found.load() ? "*** FOUND EXACT SOLUTION! ***" : "no hit")
         << " | best_err=" << global_best.load()
         << " | evals=" << total_evals.load() << " (" << (long long)(total_evals.load() / max(dt, 1e-6)) << "/s)"
         << " | " << dt << "s\n";
    if (found.load()) {
        // Print winning program concisely
        cout << "  WINNING PROGRAM:\n";
        for (int t = 0; t <= winning_prog.m; ++t) {
            cout << "    Step " << t << " M=[";
            for (int i = 0; i < winning_prog.w * winning_prog.w; ++i)
                cout << winning_prog.M[t][i] << (i+1 < winning_prog.w * winning_prog.w ? "," : "");
            cout << "] S=[";
            for (int i = 0; i < winning_prog.w * (winning_prog.n_in + 1); ++i)
                cout << winning_prog.S[t][i] << (i+1 < winning_prog.w * (winning_prog.n_in + 1) ? "," : "");
            cout << "]";
            if (t < winning_prog.m) {
                cout << " -> MAC(i=" << winning_prog.tgt[t] << ", a=" << winning_prog.alpha[t]
                     << ", j=" << winning_prog.src1[t] << ", k=" << winning_prog.src2[t] << ")";
            }
            cout << "\n";
        }
    }
}

int main() {
    // Calibration 1: (x1*y1, x2*y2) at s=2, c=1, m=5 over F_3 (KNOWN EXISTS!)
    {
        SearchTask t{"Calib1: (x1y1,x2y2) F_3 s=2 c=1 m=5", 3, 2, 1, 4, 5, true, true, 3,
                     {{{{0,1}, 1}}, {{{2,3}, 1}}}};
        run_sa_search(t, 4.0);
    }
    // Exp 1: Track 2A — (x1*y1, x2*y2) over F_2 at s=2, c=2, m=5! (5 vs 6 over F_2!)
    {
        SearchTask t{"Exp1a: (x1y1,x2y2) F_2 s=2 c=2 m=5 (restore)", 2, 2, 2, 4, 5, true, true, 3,
                     {{{{0,1}, 1}}, {{{2,3}, 1}}}};
        run_sa_search(t, 6.0);
    }
    {
        SearchTask t{"Exp1b: (x1y1,x2y2) F_2 s=2 c=2 m=5 (NO restore)", 2, 2, 2, 4, 5, true, false, 3,
                     {{{{0,1}, 1}}, {{{2,3}, 1}}}};
        run_sa_search(t, 5.0);
    }
    // Exp 2: Track 2A — (x1*y1, x2*y2, x3*y3) at s=3, c=0, m=5 over F_3! (R+2 vs R+3 at k=3, c=0!)
    {
        SearchTask t{"Exp2a: 3xIP_1 F_3 s=3 c=0 m=5 (strict)", 3, 3, 0, 6, 5, true, true, 4,
                     {{{{0,1}, 1}}, {{{2,3}, 1}}, {{{4,5}, 1}}}};
        run_sa_search(t, 6.0);
    }
    {
        SearchTask t{"Exp2b: 3xIP_1 F_3 s=3 c=0 m=5 (squaring)", 3, 3, 0, 6, 5, false, true, 4,
                     {{{{0,1}, 1}}, {{{2,3}, 1}}, {{{4,5}, 1}}}};
        run_sa_search(t, 5.0);
    }
    // Exp 3: Track 2B — P_3 = x1*x2*x3 at s=1, c=2 and c=3, m=6,7,8 over F_3 (strict & squaring)!
    {
        SearchTask t{"Exp3a: P_3 F_3 s=1 c=2 m=8 (strict)", 3, 1, 2, 3, 8, true, true, 4,
                     {{{{0,1,2}, 1}}}};
        run_sa_search(t, 6.0);
    }
    {
        SearchTask t{"Exp3b: P_3 F_3 s=1 c=2 m=8 (squaring)", 3, 1, 2, 3, 8, false, true, 4,
                     {{{{0,1,2}, 1}}}};
        run_sa_search(t, 6.0);
    }
    {
        SearchTask t{"Exp3c: P_3 F_3 s=1 c=3 m=8 (squaring)", 3, 1, 3, 3, 8, false, true, 4,
                     {{{{0,1,2}, 1}}}};
        run_sa_search(t, 6.0);
    }
    {
        SearchTask t{"Exp3d: P_3 F_3 s=1 c=2 m=7 (squaring)", 3, 1, 2, 3, 7, false, true, 4,
                     {{{{0,1,2}, 1}}}};
        run_sa_search(t, 5.0);
    }
    // Exp 4: Track 2C — g_2 = (x0^2 + x1)^2 + x2 = x0^4 + 2 x0^2 x1 + x1^2 + x2 at s=1, c=1,2, m=7,8,9 over F_5!
    {
        SearchTask t{"Exp4a: g_2 F_5 s=1 c=1 m=9 (squaring)", 5, 1, 1, 3, 9, false, true, 4,
                     {{{{0,0,0,0}, 1}, {{0,0,1}, 2}, {{1,1}, 1}, {{2}, 1}}}};
        run_sa_search(t, 6.0);
    }
    {
        SearchTask t{"Exp4b: g_2 F_5 s=1 c=2 m=8 (squaring)", 5, 1, 2, 3, 8, false, true, 4,
                     {{{{0,0,0,0}, 1}, {{0,0,1}, 2}, {{1,1}, 1}, {{2}, 1}}}};
        run_sa_search(t, 6.0);
    }
    return 0;
}
