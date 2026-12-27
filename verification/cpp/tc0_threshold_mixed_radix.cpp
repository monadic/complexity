// tc0_threshold_mixed_radix.cpp
// Wave C1 (ag/41, Track 41A, Theorems N41-1 & N41-2):
// Strict Bit-Packed, ZERO C++ Function Recursion (Explicit BitStack), Zero-Heap-in-Loop C++17 Evaluator
// Fusing Astra Step 11B (5-Line Unified Coloring Converter & Carry-Save CRT Thresholds) + Step 11A
// (6-Call Homogenized Local Gates) + Wilson Homogenized Telescoping over F_{p_s} + ag/40 Global
// b-Coordinate Mixed-Radix Dirty-Tape Folding into O((b + h) log log b) Bits on {0, 1}^{6b + 3M}!
//
// Compile & run (delete binary immediately):
//   g++ -O3 -std=c++17 -Wall -Wextra -Werror tc0_threshold_mixed_radix.cpp -o /tmp/ag41_tc0 && /tmp/ag41_tc0 && rm -f /tmp/ag41_tc0

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

namespace {

// ============================================================================
// 0. Strict Bit-Packed Explicit Stack (ZERO Heap Allocation During Eval)
// ============================================================================
struct BitStack {
    std::vector<uint64_t> words;
    size_t nbits = 0;
    size_t peak_bits = 0;

    void reserve_bits(size_t max_bits) {
        words.assign((max_bits + 63) / 64 + 4, 0ULL);
        nbits = 0;
        peak_bits = 0;
    }

    void reset() {
        std::fill(words.begin(), words.end(), 0ULL);
        nbits = 0;
        peak_bits = 0;
    }

    void push(uint64_t val, int width) {
        if (width <= 0) return;
        assert(width <= 32);
        assert((val >> width) == 0);
        assert(nbits + static_cast<size_t>(width) <= words.size() * 64);
        size_t w = nbits >> 6;
        int off = static_cast<int>(nbits & 63);
        words[w] |= (val << off);
        if (off + width > 64) {
            words[w + 1] |= (val >> (64 - off));
        }
        nbits += static_cast<size_t>(width);
        if (nbits > peak_bits) peak_bits = nbits;
    }

    uint64_t pop(int width) {
        if (width <= 0) return 0;
        assert(width <= 32);
        assert(nbits >= static_cast<size_t>(width));
        nbits -= static_cast<size_t>(width);
        size_t w = nbits >> 6;
        int off = static_cast<int>(nbits & 63);
        uint64_t mask = (width == 64) ? ~0ULL : ((1ULL << width) - 1ULL);
        uint64_t val = (words[w] >> off);
        if (off + width > 64) {
            val |= (words[w + 1] << (64 - off));
        }
        val &= mask;
        words[w] &= ~(mask << off);
        if (off + width > 64) {
            words[w + 1] &= ~(mask >> (64 - off));
        }
        return val;
    }
};

static int ceil_log2(int n) {
    if (n <= 1) return 1;
    int k = 0, p = 1;
    while (p < n) {
        p <<= 1;
        ++k;
    }
    return k;
}

static int bit_length_u64(uint64_t n) {
    int k = 0;
    while (n > 0) {
        n >>= 1;
        ++k;
    }
    return k;
}

static int mod_inv(int a, int m) {
    a %= m;
    if (a < 0) a += m;
    int t = 0, newt = 1, r = m, newr = a;
    while (newr != 0) {
        int q = r / newr;
        int tmp = t - q * newt;
        t = newt;
        newt = tmp;
        tmp = r - q * newr;
        r = newr;
        newr = tmp;
    }
    assert(r == 1);
    if (t < 0) t += m;
    return t;
}

// ============================================================================
// 1. Fixed-Width M-Bit Dirty Power-of-Two Bit-Tape {0, 1}^M (Zero Heap in Loop)
//    Wilson Homogenized Telescoping over F_{p_s} cuts M in HALF:
//    M = ceil(b * log2(p_r)) + 1 (base p_s, NOT p_s^2!)
// ============================================================================
struct BigTape {
    int M = 0;
    int nlimbs = 0;
    uint32_t top_mask = 0;
    std::vector<uint32_t> limbs;

    void init(int M_bits) {
        M = M_bits;
        assert(M >= 1);
        nlimbs = (M + 31) / 32;
        int rem = M % 32;
        top_mask = (rem == 0) ? 0xFFFFFFFFU : ((1U << rem) - 1U);
        limbs.assign(nlimbs, 0U);
    }

    void set_all_ones() {
        std::fill(limbs.begin(), limbs.end(), 0xFFFFFFFFU);
        limbs[nlimbs - 1] &= top_mask;
    }

    void randomize(std::mt19937_64& rng) {
        for (int i = 0; i < nlimbs; ++i) limbs[i] = static_cast<uint32_t>(rng());
        limbs[nlimbs - 1] &= top_mask;
    }

    void copy_from(const BigTape& o) {
        assert(nlimbs == o.nlimbs);
        for (int i = 0; i < nlimbs; ++i) limbs[i] = o.limbs[i];
    }

    bool equals(const BigTape& o) const {
        if (M != o.M || nlimbs != o.nlimbs) return false;
        for (int i = 0; i < nlimbs; ++i) {
            if (limbs[i] != o.limbs[i]) return false;
        }
        return true;
    }

    // Exact bitwise complement involution nu(Z) = (2^M - 1) - Z on {0, 1}^M
    void bit_not() {
        for (int i = 0; i < nlimbs; ++i) limbs[i] = ~limbs[i];
        limbs[nlimbs - 1] &= top_mask;
    }

    bool msb() const {
        return ((limbs.back() >> ((M - 1) % 32)) & 1U) != 0;
    }

    template <uint64_t Q_CONST>
    void unpack_base_q_multi_const(int b, uint16_t* out_digits, BigTape& out_qhi) const {
        out_qhi.copy_from(*this);
        uint32_t* L = out_qhi.limbs.data();
        int top = nlimbs - 1;
        for (int ell = 0; ell < b; ++ell) {
            while (top > 0 && L[top] == 0) --top;
            uint64_t rem = 0;
            for (int i = top; i >= 0; --i) {
                uint64_t cur = (rem << 32) | static_cast<uint64_t>(L[i]);
                L[i] = static_cast<uint32_t>(cur / Q_CONST);
                rem = cur % Q_CONST;
            }
            out_digits[ell] = static_cast<uint16_t>(rem);
        }
    }

    void unpack_base_q_multi(int q, int b, uint16_t* out_digits, BigTape& out_qhi) const {
        if (q == 3) { unpack_base_q_multi_const<3>(b, out_digits, out_qhi); return; }
        if (q == 5) { unpack_base_q_multi_const<5>(b, out_digits, out_qhi); return; }
        out_qhi.copy_from(*this);
        uint32_t* L = out_qhi.limbs.data();
        const uint64_t uq = static_cast<uint64_t>(q);
        for (int ell = 0; ell < b; ++ell) {
            uint64_t rem = 0;
            for (int i = nlimbs - 1; i >= 0; --i) {
                uint64_t cur = (rem << 32) | static_cast<uint64_t>(L[i]);
                L[i] = static_cast<uint32_t>(cur / uq);
                rem = cur % uq;
            }
            out_digits[ell] = static_cast<uint16_t>(rem);
        }
    }

    void pack_base_q_multi(int q, int b, const uint16_t* digits, const BigTape& qhi) {
        copy_from(qhi);
        uint32_t* L = limbs.data();
        const uint64_t uq = static_cast<uint64_t>(q);
        for (int ell = b - 1; ell >= 0; --ell) {
            uint64_t carry = static_cast<uint64_t>(digits[ell]);
            for (int i = 0; i < nlimbs; ++i) {
                uint64_t cur = static_cast<uint64_t>(L[i]) * uq + carry;
                L[i] = static_cast<uint32_t>(cur & 0xFFFFFFFFULL);
                carry = cur >> 32;
            }
            assert(carry == 0);
        }
        assert((limbs[nlimbs - 1] & ~top_mask) == 0);
    }

    template <uint64_t Q_CONST>
    void unpack_base_q_u64_const(int b, uint16_t* out_digits, BigTape& out_qhi) const {
        uint64_t val = static_cast<uint64_t>(limbs[0]);
        if (nlimbs > 1) val |= (static_cast<uint64_t>(limbs[1]) << 32);
        for (int ell = 0; ell < b; ++ell) {
            uint64_t qv = val / Q_CONST;
            out_digits[ell] = static_cast<uint16_t>(val - qv * Q_CONST);
            val = qv;
        }
        out_qhi.limbs[0] = static_cast<uint32_t>(val & 0xFFFFFFFFULL);
        if (nlimbs > 1) out_qhi.limbs[1] = static_cast<uint32_t>(val >> 32);
    }

    void unpack_base_q(int q, int b, uint16_t* out_digits, BigTape& out_qhi) const {
        if (M <= 64) {
            if (q == 3) { unpack_base_q_u64_const<3>(b, out_digits, out_qhi); return; }
            if (q == 5) { unpack_base_q_u64_const<5>(b, out_digits, out_qhi); return; }
            uint64_t val = static_cast<uint64_t>(limbs[0]);
            if (nlimbs > 1) val |= (static_cast<uint64_t>(limbs[1]) << 32);
            const uint64_t uq = static_cast<uint64_t>(q);
            for (int ell = 0; ell < b; ++ell) {
                out_digits[ell] = static_cast<uint16_t>(val % uq);
                val /= uq;
            }
            out_qhi.limbs[0] = static_cast<uint32_t>(val & 0xFFFFFFFFULL);
            if (nlimbs > 1) out_qhi.limbs[1] = static_cast<uint32_t>(val >> 32);
        } else {
            unpack_base_q_multi(q, b, out_digits, out_qhi);
        }
    }

    void pack_base_q(int q, int b, const uint16_t* digits, const BigTape& qhi) {
        if (M <= 64) {
            uint64_t val = static_cast<uint64_t>(qhi.limbs[0]);
            if (nlimbs > 1) val |= (static_cast<uint64_t>(qhi.limbs[1]) << 32);
            const uint64_t uq = static_cast<uint64_t>(q);
            for (int ell = b - 1; ell >= 0; --ell) {
                val = val * uq + static_cast<uint64_t>(digits[ell]);
            }
            limbs[0] = static_cast<uint32_t>(val & 0xFFFFFFFFULL);
            if (nlimbs > 1) limbs[1] = static_cast<uint32_t>(val >> 32);
            assert((limbs[nlimbs - 1] & ~top_mask) == 0);
        } else {
            pack_base_q_multi(q, b, digits, qhi);
        }
    }
};

// ============================================================================
// 2. Finite Fields F_{p^2} + Astra Step 11A Homogenized Degree-2 Gate Tables
//    + Astra Step 11B 5-Line Unified Coloring Converter
// ============================================================================
struct QuadField {
    int p = 0;
    int q = 0;
    int nonres = 0;
    std::vector<uint16_t> add_tbl, mul_tbl, neg_tbl, inv_tbl;

    // Astra Step 11A Homogenized Degree-2 Gate over {s_0=0, s_1=1, s_2=2} in F_{p^2}:
    // (for p=2, 2 = omega in F_4; for odd p, 2 in F_p \subset F_{p^2})
    uint16_t h2_gamma[3] = {0, 0, 0};
    uint16_t h2_t[3] = {0, 0, 0};
    uint16_t h2_t2[3] = {0, 0, 0};
    uint16_t h2_beta[3] = {0, 0, 0}; // w_i * mu_i^{-2}
    uint16_t h2_final_scale = 0;

    uint16_t add(uint16_t a, uint16_t b) const { return add_tbl[static_cast<size_t>(a) * q + b]; }
    uint16_t mul(uint16_t a, uint16_t b) const { return mul_tbl[static_cast<size_t>(a) * q + b]; }
    uint16_t neg(uint16_t a) const { return neg_tbl[a]; }
    uint16_t sub(uint16_t a, uint16_t b) const { return add(a, neg(b)); }
    uint16_t inv(uint16_t a) const { assert(a != 0); return inv_tbl[a]; }

    uint16_t pow_elem(uint16_t base, int exp) const {
        uint16_t res = 1, bv = base;
        int e = exp;
        while (e > 0) {
            if (e & 1) res = mul(res, bv);
            bv = mul(bv, bv);
            e >>= 1;
        }
        return res;
    }

    static int find_nonres(int prime) {
        if (prime == 2) return 0;
        for (int c = 2; c < prime; ++c) {
            int val = 1;
            for (int e = 0; e < (prime - 1) / 2; ++e) val = (val * c) % prime;
            if (val == prime - 1) return c;
        }
        assert(false);
        return 0;
    }

    void init(int prime) {
        p = prime;
        q = prime * prime;
        nonres = find_nonres(prime);
        add_tbl.assign(static_cast<size_t>(q) * q, 0);
        mul_tbl.assign(static_cast<size_t>(q) * q, 0);
        neg_tbl.assign(q, 0);
        inv_tbl.assign(q, 0);
        for (int x = 0; x < q; ++x) {
            int a = x % p, bv = x / p;
            for (int y = 0; y < q; ++y) {
                int c = y % p, d = y / p;
                add_tbl[static_cast<size_t>(x) * q + y] =
                    static_cast<uint16_t>((a + c) % p + p * ((bv + d) % p));
                int lo = 0, hi = 0;
                if (p == 2) {
                    lo = (a * c + bv * d) & 1;
                    hi = (a * d + bv * c + bv * d) & 1;
                } else {
                    lo = (a * c + nonres * bv * d) % p;
                    hi = (a * d + bv * c) % p;
                }
                mul_tbl[static_cast<size_t>(x) * q + y] = static_cast<uint16_t>(lo + p * hi);
            }
        }
        for (int x = 0; x < q; ++x) {
            for (int y = 0; y < q; ++y) {
                if (add(static_cast<uint16_t>(x), static_cast<uint16_t>(y)) == 0)
                    neg_tbl[x] = static_cast<uint16_t>(y);
                if (x > 0 && mul(static_cast<uint16_t>(x), static_cast<uint16_t>(y)) == 1)
                    inv_tbl[x] = static_cast<uint16_t>(y);
            }
        }

        // Astra Step 11A Homogenized Degree-2 Gate over {0, 1, 2} in F_{p^2}
        const uint16_t s[3] = {0, 1, 2};
        uint16_t mu[3] = {1, inv(sub(s[1], s[0])), inv(sub(s[2], s[1]))};
        h2_gamma[0] = mul(mu[1], inv(mu[0]));
        h2_gamma[1] = mul(mu[2], inv(mu[1]));
        h2_gamma[2] = neg(inv(mul(mu[2], s[2])));
        h2_final_scale = neg(s[2]);
        for (int i = 0; i < 3; ++i) {
            uint16_t den = 1;
            for (int j = 0; j < 3; ++j) if (i != j) den = mul(den, sub(s[i], s[j]));
            uint16_t wi = inv(den);
            h2_t[i] = mul(mu[i], s[i]);
            h2_t2[i] = mul(h2_t[i], h2_t[i]);
            h2_beta[i] = mul(wi, inv(mul(mu[i], mu[i])));
        }
    }

    // Astra Step 11B 5-line unified coloring c: F_{p_src} -> E (this field, q >= 4 >= 3)
    uint16_t astra_color(int a_mod_ps, int p_src) const {
        if (p_src == 2) return static_cast<uint16_t>(a_mod_ps);
        if (a_mod_ps == p_src - 1) return 2; // omega in F_4, or 2 in F_{p_j} (odd p_j >= 3)!
        return static_cast<uint16_t>(a_mod_ps & 1);
    }

    uint16_t astra_delta(int a_mod_ps, int p_src) const {
        return sub(astra_color((a_mod_ps + 1) % p_src, p_src), astra_color(a_mod_ps, p_src));
    }
};

// ============================================================================
// 3. Compiled Uniform CRT Threshold Formula DAG (CSA + Fused Carry-Out + CMP2)
// ============================================================================
enum OpKind : uint8_t {
    OP_LEAF = 0,         // residue-bit leaf (s, bit_k)
    OP_CONST_B = 1,      // public per-lane bit Bbar[bit_j] (0 calls)
    OP_XOR_B = 2,        // child ^ Bbar[bit_j] (unary, 0 stack bits in char 2!)
    OP_AND_B = 3,        // Bbar[bit_j] & child (2-call linear masked gate, 1 stack bit)
    OP_XOR = 4,          // general XOR(left, right): 2 calls in char 2 (1 stack bit), 6-call HOM2 in odd char!
    OP_ADD_DISJOINT = 5, // mutually-exclusive XOR/OR(left, right): ALWAYS linear 2 calls (1 stack bit) in ALL chars!
    OP_HOM2 = 6          // Astra Step 11A 6-call homogenized deg-2 gate (3 stack bits)
};

enum Hom2SubKind : uint8_t {
    H2_AND = 0,      // u & v
    H2_MAJ_B = 1,    // (u & v) ^ (Bbar[bit_j] & (u ^ v))
    H2_CMP2_GT = 2,  // (2*u + v) >  (2*B[bit_j+1] + B[bit_j])
    H2_CMP2_EQ = 3,  // (2*u + v) == (2*B[bit_j+1] + B[bit_j])
    H2_CMP2_GE = 4,  // (2*u + v) >= (2*B[bit_j+1] + B[bit_j])
    H2_XOR_ODD = 5   // u + v - 2*u*v (for OP_XOR when Mode 1 evaluates in odd characteristic!)
};

struct FormulaNode {
    OpKind op = OP_LEAF;
    Hom2SubKind sub = H2_AND;
    int left = -1;
    int right = -1;
    int arg0 = 0; // s for OP_LEAF, bit_j for *_B / CMP2
    int arg1 = 0; // bit_k for OP_LEAF
    int depth = 0;
    int branch_depth = 0; // max branching nodes on any root->leaf path
};

// Exact Möbius degree-2 polynomial coefficients c0 + c1*u + c2*v + c3*u*v (in {-2,-1,0,1,2})
// for ANY 2-input Boolean gate f(u, v) in {0, 1}, valid over EVERY finite field F_q!
static void eval_hom2_poly_coeffs(Hom2SubKind sub, uint64_t B_lane, uint64_t Bbar_lane, int bit_j,
                                  int& c0, int& c1, int& c2, int& c3) {
    auto f_eval = [&](int u, int v) -> int {
        if (sub == H2_AND) return u & v;
        if (sub == H2_XOR_ODD) return u ^ v;
        if (sub == H2_MAJ_B) {
            int bj = static_cast<int>((Bbar_lane >> bit_j) & 1ULL);
            return (u & v) ^ (bj & (u ^ v));
        }
        int b0 = static_cast<int>((B_lane >> bit_j) & 1ULL);
        int b1 = static_cast<int>((B_lane >> (bit_j + 1)) & 1ULL);
        int lhs = 2 * u + v;
        int rhs = 2 * b1 + b0;
        if (sub == H2_CMP2_GT) return (lhs > rhs) ? 1 : 0;
        if (sub == H2_CMP2_EQ) return (lhs == rhs) ? 1 : 0;
        return (lhs >= rhs) ? 1 : 0;
    };
    int f00 = f_eval(0, 0);
    int f10 = f_eval(1, 0);
    int f01 = f_eval(0, 1);
    int f11 = f_eval(1, 1);
    c0 = f00;
    c1 = f10 - f00;
    c2 = f01 - f00;
    c3 = f11 - f10 - f01 + f00;
}

struct FormulaDAG {
    std::vector<int> primes;
    uint64_t P = 1;
    std::vector<uint64_t> crt_c;
    uint64_t V_max = 0;
    int K_max = 0;
    int LW = 0;
    int n_bits = 0;
    int csa_rounds = 0;
    bool used_direct_cmp2 = false;

    std::vector<FormulaNode> nodes;
    int root_cmp = -1;

    int add_node(FormulaNode nd) {
        int id = static_cast<int>(nodes.size());
        nodes.push_back(nd);
        return id;
    }

    int mk_bin(OpKind op, Hom2SubKind sub, int a, int b, int bit_j = 0) {
        FormulaNode nd;
        nd.op = op;
        nd.sub = sub;
        nd.left = a;
        nd.right = b;
        nd.arg0 = bit_j;
        nd.depth = std::max(nodes[a].depth, nodes[b].depth) + 1;
        nd.branch_depth = std::max(nodes[a].branch_depth, nodes[b].branch_depth) + 1;
        return add_node(nd);
    }

    int mk_xor(int a, int b, bool disjoint = false) {
        if (a < 0) return b;
        if (b < 0) return a;
        return mk_bin(disjoint ? OP_ADD_DISJOINT : OP_XOR, H2_AND, a, b);
    }

    int mk_and(int a, int b) {
        if (a < 0 || b < 0) return -1;
        return mk_bin(OP_HOM2, H2_AND, a, b);
    }

    int mk_maj3(int a, int b, int c) {
        std::vector<int> xs;
        if (a >= 0) xs.push_back(a);
        if (b >= 0) xs.push_back(b);
        if (c >= 0) xs.push_back(c);
        if (xs.size() <= 1) return -1;
        if (xs.size() == 2) return mk_and(xs[0], xs[1]);
        std::sort(xs.begin(), xs.end(), [&](int x, int y) { return nodes[x].depth < nodes[y].depth; });
        return mk_xor(mk_and(xs[0], xs[1]), mk_and(xs[2], mk_xor(xs[0], xs[1], false)), true);
    }

    // Compile the same balanced prefix by iterative interval splits.
    // A pair (G,P) represents C -> G xor (P and C).
    // Only G is needed for an interval starting at the low end.
    int prefix_root(const std::vector<int>& gen, const std::vector<int>& prop, bool round_up) {
        struct Interval { int lo, hi, left, g, p; };
        std::vector<Interval> stack{{0, static_cast<int>(gen.size()), -1, -1, -1}};
        for (size_t i = 0; i < stack.size(); ++i) {
            int lo = stack[i].lo, hi = stack[i].hi;
            if (hi - lo == 1) {
                stack[i].g = gen[lo];
                stack[i].p = prop[lo];
                continue;
            }
            int mid = (lo + hi + static_cast<int>(round_up)) / 2;
            stack[i].left = static_cast<int>(stack.size());
            stack.push_back({lo, mid, -1, -1, -1});
            stack.push_back({mid, hi, -1, -1, -1});
        }
        for (size_t i = stack.size(); i > 0; --i) {
            auto& current = stack[i - 1];
            if (current.left < 0) continue;
            const auto& low = stack[current.left];
            const auto& high = stack[current.left + 1];
            current.g = mk_xor(high.g, mk_and(high.p, low.g), true);
            if (current.lo != 0) current.p = mk_and(high.p, low.p);
        }
        return stack[0].g;
    }

    void compile(const std::vector<int>& ps) {
        primes = ps;
        P = 1;
        for (int p : ps) P *= static_cast<uint64_t>(p);
        crt_c.resize(ps.size());
        V_max = 0;
        for (size_t s = 0; s < ps.size(); ++s) {
            uint64_t m = P / static_cast<uint64_t>(ps[s]);
            int inv_m = mod_inv(static_cast<int>(m % static_cast<uint64_t>(ps[s])), ps[s]);
            crt_c[s] = m * static_cast<uint64_t>(inv_m);
            V_max += crt_c[s] * static_cast<uint64_t>(ps[s] - 1);
        }
        K_max = static_cast<int>(V_max / P);
        LW = bit_length_u64(static_cast<uint64_t>(K_max + 1) * P);
        assert((1ULL << LW) > V_max && (1ULL << LW) > static_cast<uint64_t>(K_max + 1) * P);

        nodes.clear();
        n_bits = 0;
        std::vector<std::vector<int>> cols(LW);
        for (size_t s = 0; s < ps.size(); ++s) {
            int p = ps[s];
            int nb = bit_length_u64(static_cast<uint64_t>(p - 1));
            for (int k = 0; k < nb; ++k) {
                FormulaNode lf;
                lf.op = OP_LEAF;
                lf.arg0 = static_cast<int>(s);
                lf.arg1 = k;
                lf.depth = 0;
                lf.branch_depth = 0;
                int lid = add_node(lf);
                ++n_bits;
                uint64_t w = crt_c[s] << k;
                for (int j = 0; j < LW; ++j) {
                    if ((w >> j) & 1ULL) cols[j].push_back(lid);
                }
            }
        }

        // Stage 2: Uniform 3-to-2 Carry-Save Adder tree until all columns have height <= 2
        csa_rounds = 0;
        while (true) {
            size_t max_h = 0;
            for (const auto& col : cols) max_h = std::max(max_h, col.size());
            if (max_h <= 2) break;
            ++csa_rounds;
            std::vector<std::vector<int>> new_cols(LW);
            for (int j = 0; j < LW; ++j) {
                auto& col = cols[j];
                std::sort(col.begin(), col.end(), [&](int x, int y) { return nodes[x].depth < nodes[y].depth; });
                size_t idx = 0;
                while (idx + 3 <= col.size()) {
                    int a = col[idx], b = col[idx + 1], c = col[idx + 2];
                    idx += 3;
                    new_cols[j].push_back(mk_xor(mk_xor(a, b, false), c, false));
                    if (j + 1 < LW) new_cols[j + 1].push_back(mk_maj3(a, b, c));
                }
                while (idx < col.size()) {
                    new_cols[j].push_back(col[idx]);
                    ++idx;
                }
            }
            cols.swap(new_cols);
        }

        std::vector<int> U(LW, -1), C(LW, -1);
        bool all_C_empty = true;
        bool all_U_nonempty = true;
        for (int j = 0; j < LW; ++j) {
            if (!cols[j].empty()) U[j] = cols[j][0];
            else all_U_nonempty = false;
            if (cols[j].size() >= 2) {
                C[j] = cols[j][1];
                all_C_empty = false;
            }
        }

        if (all_C_empty && all_U_nonempty && (LW % 2 == 0)) {
            // Direct 2-bit base CMP2 homogenized comparator (used automatically for P=6!)
            used_direct_cmp2 = true;
            std::vector<int> gt, eq;
            for (int j = 0; j < LW; j += 2) {
                gt.push_back(mk_bin(OP_HOM2, j == 0 ? H2_CMP2_GE : H2_CMP2_GT, U[j+1], U[j], j));
                eq.push_back(j == 0 ? -1 : mk_bin(OP_HOM2, H2_CMP2_EQ, U[j+1], U[j], j));
            }
            root_cmp = prefix_root(gt, eq, true);
        } else {
            // Stage 3+4 FUSED: U + C + Bbar + 1 >= 2^LW via 1 per-lane CSA step + balanced prefix Carry-Out!
            used_direct_cmp2 = false;
            std::vector<int> s_w(LW, -1), k_w(LW + 1, -1);
            for (int j = 0; j < LW; ++j) {
                if (U[j] < 0 && C[j] < 0) {
                    FormulaNode cn;
                    cn.op = OP_CONST_B;
                    cn.arg0 = j;
                    s_w[j] = add_node(cn);
                    k_w[j + 1] = -1;
                } else if (C[j] < 0) {
                    FormulaNode xb;
                    xb.op = OP_XOR_B;
                    xb.left = U[j];
                    xb.arg0 = j;
                    xb.depth = nodes[U[j]].depth;
                    xb.branch_depth = nodes[U[j]].branch_depth;
                    s_w[j] = add_node(xb);

                    FormulaNode ab;
                    ab.op = OP_AND_B;
                    ab.left = U[j];
                    ab.arg0 = j;
                    ab.depth = nodes[U[j]].depth + 1;
                    ab.branch_depth = nodes[U[j]].branch_depth + 1;
                    k_w[j + 1] = add_node(ab);
                } else {
                    int uxc = mk_xor(U[j], C[j], false);
                    FormulaNode xb;
                    xb.op = OP_XOR_B;
                    xb.left = uxc;
                    xb.arg0 = j;
                    xb.depth = nodes[uxc].depth;
                    xb.branch_depth = nodes[uxc].branch_depth;
                    s_w[j] = add_node(xb);

                    k_w[j + 1] = mk_bin(OP_HOM2, H2_MAJ_B, U[j], C[j], j);
                }
            }

            // Generate (g_j, p_j) for s_w[0..LW-1] + k_w[0..LW-1] with k_w[0] = 1 (carry-in = 1!)
            std::vector<int> g(LW, -1), pw(LW, -1);
            g[0] = s_w[0];
            pw[0] = s_w[0];
            for (int j = 1; j < LW; ++j) {
                if (k_w[j] < 0) {
                    g[j] = -1;
                    pw[j] = s_w[j];
                } else {
                    g[j] = mk_and(s_w[j], k_w[j]);
                    pw[j] = mk_xor(s_w[j], k_w[j], false);
                }
            }

            int carry_out = prefix_root(g, pw, false);
            root_cmp = mk_xor(carry_out, k_w[LW], true);
        }
    }

    // Direct truth-table evaluation of compiled DAG on integer W in [0..P-1] and B in [0..2^LW-1]
    int eval_direct_cmp(uint64_t W, uint64_t B) const {
        uint64_t Bbar = ((1ULL << LW) - 1ULL) ^ B;
        std::vector<int> vals(nodes.size(), 0);
        for (size_t i = 0; i < nodes.size(); ++i) {
            const auto& nd = nodes[i];
            if (nd.op == OP_LEAF) {
                int p = primes[nd.arg0];
                vals[i] = static_cast<int>(((W % static_cast<uint64_t>(p)) >> nd.arg1) & 1ULL);
            } else if (nd.op == OP_CONST_B) {
                vals[i] = static_cast<int>((Bbar >> nd.arg0) & 1ULL);
            } else if (nd.op == OP_XOR_B) {
                vals[i] = vals[nd.left] ^ static_cast<int>((Bbar >> nd.arg0) & 1ULL);
            } else if (nd.op == OP_AND_B) {
                vals[i] = vals[nd.left] & static_cast<int>((Bbar >> nd.arg0) & 1ULL);
            } else if (nd.op == OP_XOR || nd.op == OP_ADD_DISJOINT) {
                vals[i] = vals[nd.left] ^ vals[nd.right];
            } else {
                int c0, c1, c2, c3;
                eval_hom2_poly_coeffs(nd.sub, B, Bbar, nd.arg0, c0, c1, c2, c3);
                int u = vals[nd.left], v = vals[nd.right];
                vals[i] = (c0 + c1 * u + c2 * v + c3 * u * v) & 1;
            }
        }
        return vals[root_cmp];
    }

    int eval_direct_threshold(uint64_t W, uint64_t t_clip) const {
        int acc = 0;
        for (int k = 0; k <= K_max; ++k) {
            acc ^= eval_direct_cmp(W, static_cast<uint64_t>(k) * P + t_clip);
        }
        for (int k = 1; k <= K_max; ++k) {
            acc ^= eval_direct_cmp(W, static_cast<uint64_t>(k) * P);
        }
        return acc;
    }

    // Exact worst-case path bits needed on BitStack for a single comparison root_cmp (char 2!)
    int max_path_bits_char2() const {
        std::vector<int> dp(nodes.size(), 0);
        for (size_t i = 0; i < nodes.size(); ++i) {
            const auto& nd = nodes[i];
            if (nd.op == OP_LEAF || nd.op == OP_CONST_B) dp[i] = 0;
            else if (nd.op == OP_XOR_B) dp[i] = dp[nd.left];
            else if (nd.op == OP_AND_B) dp[i] = 1 + dp[nd.left];
            else if (nd.op == OP_XOR || nd.op == OP_ADD_DISJOINT) dp[i] = 1 + std::max(dp[nd.left], dp[nd.right]);
            else dp[i] = 3 + std::max(dp[nd.left], dp[nd.right]);
        }
        return dp[root_cmp];
    }

    // Exact compiled OP_LEAF visits per single root_cmp evaluation (char 2!)
    uint64_t leaf_visits_per_cmp_char2() const {
        std::vector<uint64_t> dp(nodes.size(), 0);
        for (size_t i = 0; i < nodes.size(); ++i) {
            const auto& nd = nodes[i];
            if (nd.op == OP_LEAF) dp[i] = 1;
            else if (nd.op == OP_CONST_B) dp[i] = 0;
            else if (nd.op == OP_XOR_B) dp[i] = dp[nd.left];
            else if (nd.op == OP_AND_B) dp[i] = 2 * dp[nd.left];
            else if (nd.op == OP_XOR || nd.op == OP_ADD_DISJOINT) dp[i] = dp[nd.left] + dp[nd.right];
            else dp[i] = 3 * dp[nd.left] + 3 * dp[nd.right]; // OP_HOM2: 3 calls left, 3 calls right
        }
        return dp[root_cmp];
    }
};

// ============================================================================
// 4. Matrix Full-Rank Certification & Instance Generator
// ============================================================================
static int rank_mod_10007(const std::vector<int>& mat, int b) {
    const int MOD = 10007;
    std::vector<std::vector<int>> A(b, std::vector<int>(b));
    for (int r0 = 0; r0 < b; ++r0)
        for (int c0 = 0; c0 < b; ++c0)
            A[r0][c0] = ((mat[static_cast<size_t>(r0) * b + c0] % MOD) + MOD) % MOD;
    int rk = 0;
    for (int col = 0; col < b && rk < b; ++col) {
        int piv = -1;
        for (int r0 = rk; r0 < b; ++r0) if (A[r0][col] != 0) { piv = r0; break; }
        if (piv < 0) continue;
        std::swap(A[rk], A[piv]);
        int inv_p = mod_inv(A[rk][col], MOD);
        for (int c0 = col; c0 < b; ++c0) A[rk][c0] = (A[rk][c0] * inv_p) % MOD;
        for (int r0 = rk + 1; r0 < b; ++r0) {
            int fac = A[r0][col];
            if (fac == 0) continue;
            for (int c0 = col; c0 < b; ++c0) {
                A[r0][c0] = (A[r0][c0] - fac * A[rk][c0]) % MOD;
                if (A[r0][c0] < 0) A[r0][c0] += MOD;
            }
        }
        ++rk;
    }
    return rk;
}

struct ThresholdTreeInstance {
    int h = 0;
    int b = 0;
    int M_range = 0;
    int n_layers = 1; // 1 = single full-rank threshold layer; 2 = depth-2 TC^0 threshold composition!
    std::vector<std::vector<uint8_t>> leaf_vals;
    // Per internal node v, layer q in [0..n_layers-1]:
    //   layer 0: S = A0*X_{2v} + A1*X_{2v+1}
    //   layer 1 (if n_layers == 2): S = A0*Z^{(0)} (single b-bit vector from layer 0!)
    std::vector<std::array<std::vector<int>, 2>> mat_A0, mat_A1;
    std::vector<std::array<std::vector<int>, 2>> thresh;
    std::vector<std::vector<uint8_t>> truth;

    void generate(int h_in, int b_in, int M_in, int layers_in, std::mt19937_64& rng) {
        h = h_in;
        b = b_in;
        M_range = M_in;
        n_layers = layers_in;
        assert(n_layers == 1 || n_layers == 2);

        int n_int = 1 << h;
        int n_tot = 1 << (h + 1);
        leaf_vals.resize(n_tot);
        truth.resize(n_tot);
        mat_A0.resize(n_int);
        mat_A1.resize(n_int);
        thresh.resize(n_int);

        for (int v = n_int; v < n_tot; ++v) {
            leaf_vals[v].resize(b);
            for (int i = 0; i < b; ++i) leaf_vals[v][i] = static_cast<uint8_t>(rng() & 1U);
            truth[v] = leaf_vals[v];
        }

        auto gen_full_rank_pair = [&](std::vector<int>& A0, std::vector<int>& A1, bool has_A1) {
            A0.assign(static_cast<size_t>(b) * b, 0);
            A1.assign(static_cast<size_t>(b) * b, 0);
            // Guarantee unit/signed diagonal + overlapping signed off-diagonals with row pos_sum <= M_range, neg_sum <= M_range
            // AND certify exact full rank(A0) == b over Q (via mod 10007)!
            int max_weight = (M_range >= 10) ? 2 : 1;
            while (true) {
                std::fill(A0.begin(), A0.end(), 0);
                std::fill(A1.begin(), A1.end(), 0);
                for (int row = 0; row < b; ++row) {
                    int pos_rem = M_range;
                    int neg_rem = M_range;
                    // Diagonal entry != 0 (helps achieve full rank quickly)
                    int d_sgn = (rng() & 1U) ? 1 : -1;
                    A0[static_cast<size_t>(row) * b + row] = d_sgn;
                    if (d_sgn > 0) pos_rem -= 1;
                    else neg_rem -= 1;

                    // Fill overlapping signed entries in A0 and A1
                    int extra_budget = std::min(2 * M_range - 1, has_A1 ? (2 * b - 1) : (b - 1));
                    for (int t = 0; t < extra_budget; ++t) {
                        int which = has_A1 ? static_cast<int>(rng() & 1U) : 0;
                        int col = static_cast<int>(rng() % static_cast<uint64_t>(b));
                        if (which == 0 && col == row) continue;
                        int& cell = (which == 0) ? A0[static_cast<size_t>(row) * b + col]
                                                 : A1[static_cast<size_t>(row) * b + col];
                        if (cell != 0) continue;
                        int sgn = (rng() & 1U) ? 1 : -1;
                        int mag = 1 + static_cast<int>(rng() % static_cast<uint64_t>(max_weight));
                        if (sgn > 0 && mag <= pos_rem) {
                            cell = mag;
                            pos_rem -= mag;
                        } else if (sgn < 0 && mag <= neg_rem) {
                            cell = -mag;
                            neg_rem -= mag;
                        }
                    }
                }
                if (rank_mod_10007(A0, b) == b) break;
            }
        };

        for (int v = n_int - 1; v >= 1; --v) {
            std::vector<uint8_t> cur_vec(b, 0);
            for (int q = 0; q < n_layers; ++q) {
                bool has_A1 = (q == 0);
                gen_full_rank_pair(mat_A0[v][q], mat_A1[v][q], has_A1);
                const auto& in0 = (q == 0) ? truth[2 * v] : cur_vec;
                const auto& in1 = (q == 0) ? truth[2 * v + 1] : cur_vec;

                std::vector<int> sums(b, 0);
                thresh[v][q].resize(b);
                std::vector<uint8_t> next_vec(b, 0);
                for (int row = 0; row < b; ++row) {
                    int acc = 0;
                    for (int col = 0; col < b; ++col) {
                        acc += mat_A0[v][q][static_cast<size_t>(row) * b + col] * static_cast<int>(in0[col]);
                        if (has_A1)
                            acc += mat_A1[v][q][static_cast<size_t>(row) * b + col] * static_cast<int>(in1[col]);
                    }
                    assert(acc >= -M_range && acc <= M_range);
                    sums[row] = acc;

                    // Deliberately exercise exact boundary ties, out-of-range low/high, and blind random thresholds!
                    int tval = 0;
                    if (row == 0) tval = acc;                      // exact boundary tie S == t -> 1
                    else if (row == 1) tval = acc + 1;             // off-by-one boundary tie S == t-1 -> 0
                    else if (row == 2) tval = -M_range - 5;        // out-of-range LOW -> 1
                    else if (row == 3) tval = M_range + 5;         // out-of-range HIGH -> 0
                    else tval = static_cast<int>(rng() % static_cast<uint64_t>(2 * M_range + 5)) - (M_range + 2);
                    thresh[v][q][row] = tval;
                    next_vec[row] = (acc >= tval) ? 1 : 0;
                }
                cur_vec = next_vec;
            }
            truth[v] = cur_vec;
        }
    }
};

// ============================================================================
// 5. MODE 2 (HEADLINE): ZERO-RECURSION Fused Mixed-Radix Dirty-Tape TC^0 Evaluator!
//    100% Pure Dirty Bit-Tapes {0, 1}^{6b + 3M} with M = ceil(b * log2(p_r)) + 1!
//    Supports BOTH 1-layer Full-Rank Threshold AND 2-layer Depth-2 TC^0 Composition!
//    ZERO C++ function recursion! ZERO heap allocation in eval loop!
//    ZERO lane counter, ZERO prime index, ZERO threshold value on BitStack!
// ============================================================================
struct Mode2DirtyTapeTC0Evaluator {
    int h = 0;
    int b = 0;
    int M_range = 0;
    int n_layers = 1;
    int M_bits = 0; // M = ceil(b * log2(p_r)) + 1 (Wilson F_p cuts M in HALF!)
    int r = 0;
    int max_p = 0;

    FormulaDAG dag;
    QuadField F4;

    // 100% PURE DIRTY POWER-OF-TWO BIT-TAPES {0, 1}^{6b + 3M}:
    //   - ONLY 3 binary F_4^b interface banks (6b bits)
    //   - ONLY 3 global M-bit dirty tapes (3M bits)
    std::array<std::vector<uint8_t>, 3> ibank;
    BigTape leaf_tape, sum_tape, aux_tape;

    // Reusable clean scratch (zeroed / overwritten locally, NEVER stacked!)
    std::vector<uint16_t> scr_v1, scr_v2;
    BigTape scr_q1, scr_q2;

    const ThresholdTreeInstance* inst = nullptr;

    BitStack stk;
    int w_term = 0, w_flen = 0, w_wstep = 0, w_layer = 0;
    uint64_t eval_calls = 0;
    uint64_t flip_activations = 0;

    void init(const ThresholdTreeInstance& instance, const std::vector<int>& ps, std::mt19937_64& rng) {
        inst = &instance;
        h = instance.h;
        b = instance.b;
        M_range = instance.M_range;
        n_layers = instance.n_layers;
        dag.compile(ps);
        assert(dag.P > static_cast<uint64_t>(2 * M_range));
        r = static_cast<int>(ps.size());
        max_p = ps.back();
        F4.init(2);

        // Exact M = ceil(b * log2(p_r)) + 1 with exact big-int verification 2 * p_r^b <= 2^M!
        M_bits = static_cast<int>(std::ceil(static_cast<double>(b) * std::log2(static_cast<double>(max_p)))) + 1;
        while (true) {
            int W = (M_bits + 64) / 32 + 2;
            std::vector<uint32_t> D(W, 0U);
            D[0] = 1U;
            for (int i = 0; i < b; ++i) {
                uint64_t carry = 0;
                for (int j = 0; j < W; ++j) {
                    uint64_t cur = static_cast<uint64_t>(D[j]) * static_cast<uint64_t>(max_p) + carry;
                    D[j] = static_cast<uint32_t>(cur & 0xFFFFFFFFULL);
                    carry = cur >> 32;
                }
                assert(carry == 0);
            }
            int hi_bit = -1;
            for (int j = W - 1; j >= 0; --j) {
                if (D[j] != 0) {
                    hi_bit = j * 32 + (31 - __builtin_clz(D[j]));
                    break;
                }
            }
            if (hi_bit < M_bits - 1) break;
            ++M_bits;
        }

        for (int bk = 0; bk < 3; ++bk) {
            ibank[bk].resize(b);
            for (int i = 0; i < b; ++i) ibank[bk][i] = static_cast<uint8_t>(rng() & 3U);
        }
        leaf_tape.init(M_bits);
        sum_tape.init(M_bits);
        aux_tape.init(M_bits);
        leaf_tape.randomize(rng);
        sum_tape.randomize(rng);
        aux_tape.randomize(rng);

        scr_v1.assign(b, 0);
        scr_v2.assign(b, 0);
        scr_q1.init(M_bits);
        scr_q2.init(M_bits);

        int n_terms = 2 * dag.K_max + 1;
        w_term = ceil_log2(n_terms);
        w_flen = ceil_log2(dag.nodes[dag.root_cmp].branch_depth + 1);
        w_wstep = ceil_log2(max_p);
        w_layer = (n_layers > 1) ? ceil_log2(n_layers) : 0;

        int max_depth = (h + 1) * n_layers + 2;
        stk.reserve_bits(static_cast<size_t>(max_depth) * static_cast<size_t>(frame_width_bits() + 8));
    }

    int frame_width_bits() const {
        // cur_dst(2) + cur_layer(w_layer) + term_idx(w_term) + f_len(w_flen) + path_bits + conv_call(1) + 3 flips(3) + w_step(w_wstep) + w_sub(3)
        return 9 + w_layer + w_term + w_flen + dag.max_path_bits_char2() + w_wstep;
    }

    size_t total_dirty_bank_bits() const {
        return 6 * static_cast<size_t>(b) + 3 * static_cast<size_t>(M_bits);
    }

    size_t mode1_legal_bank_bits() const {
        size_t per_vec = 0;
        for (int p : dag.primes) per_vec += static_cast<size_t>(ceil_log2(p * p));
        return 3 * static_cast<size_t>(b) * per_vec;
    }

    // Per-lane public threshold word B for current (v, layer, term_idx)
    uint64_t get_B_lane(int v, int layer, int term_idx, int ell) const {
        if (term_idx <= dag.K_max) {
            int t_raw = inst->thresh[v][layer][ell] + M_range;
            uint64_t t_clip = (t_raw <= 0) ? 0ULL
                              : (static_cast<uint64_t>(t_raw) >= dag.P ? dag.P : static_cast<uint64_t>(t_raw));
            return static_cast<uint64_t>(term_idx) * dag.P + t_clip;
        }
        int k = term_idx - dag.K_max;
        return static_cast<uint64_t>(k) * dag.P;
    }

    // Linear affine step for p = 2 directly into ibank[dst] (ZERO SumTape/LeafTape!)
    void add_A_from_ibank_p2(int v, int layer, int side, int src_bk, int dst_bk) {
        const auto& mat = (side == 0) ? inst->mat_A0[v][layer] : inst->mat_A1[v][layer];
        const auto& src = ibank[src_bk];
        auto& dst = ibank[dst_bk];
        for (int row = 0; row < b; ++row) {
            int acc = 0;
            const int* rptr = &mat[static_cast<size_t>(row) * b];
            for (int col = 0; col < b; ++col) {
                if (rptr[col] & 1) acc ^= (src[col] & 1);
            }
            dst[row] ^= static_cast<uint8_t>(acc);
        }
    }

    bool scratch_is_zero() const {
        auto clean = [](const auto& cells) {
            return std::all_of(cells.begin(), cells.end(), [](auto v) { return v == 0; });
        };
        return clean(scr_v1) && clean(scr_v2) && clean(scr_q1.limbs) && clean(scr_q2.limbs);
    }

    void clear_scratch() {
        auto clear = [](auto& cells) { std::fill(cells.begin(), cells.end(), 0); };
        clear(scr_v1);
        clear(scr_v2);
        clear(scr_q1.limbs);
        clear(scr_q2.limbs);
    }

    // Odd prime p_s >= 3 atomic helpers on M-bit dirty tapes (base p_s!)
    void add_const_M_to_sum_odd(int s) {
        int p = dag.primes[s];
        int m_mod = M_range % p;
        if (m_mod == 0) return;
        sum_tape.unpack_base_q(p, b, scr_v1.data(), scr_q1);
        for (int i = 0; i < b; ++i) {
            int v = static_cast<int>(scr_v1[i]) + m_mod;
            if (v >= p) v -= p;
            scr_v1[i] = static_cast<uint16_t>(v);
        }
        sum_tape.pack_base_q(p, b, scr_v1.data(), scr_q1);
        clear_scratch();
    }

    void sum_lin_from_aux_odd(int v, int layer, int s, int side, bool sub_flag) {
        int p = dag.primes[s];
        const auto& mat = (side == 0) ? inst->mat_A0[v][layer] : inst->mat_A1[v][layer];
        sum_tape.unpack_base_q(p, b, scr_v1.data(), scr_q1);
        aux_tape.unpack_base_q(p, b, scr_v2.data(), scr_q2);
        for (int row = 0; row < b; ++row) {
            int acc = 0;
            const int* rptr = &mat[static_cast<size_t>(row) * b];
            for (int col = 0; col < b; ++col) {
                int raw = rptr[col];
                if (raw == 0) continue;
                acc += raw * static_cast<int>(scr_v2[col]);
            }
            int cur = static_cast<int>(scr_v1[row]);
            cur = sub_flag ? (cur - acc) : (cur + acc);
            cur %= p;
            if (cur < 0) cur += p;
            scr_v1[row] = static_cast<uint16_t>(cur);
        }
        sum_tape.pack_base_q(p, b, scr_v1.data(), scr_q1);
        clear_scratch();
    }

    // Inner Astra 5-Line Unified Coloring Converter: IBank[child_aux] (char 2) -> AuxTape (F_{p_s})
    // sigma = +1 (lift +X) or sigma = -1 (lift -X to restore AuxTape)!
    // c(h0) = h0, delta(h0) = (-1)^{h0} (mod p_s).
    void apply_astra_inner_aux(int s, int child_aux, int phase, int sigma) {
        int p = dag.primes[s];
        const auto& hb = ibank[child_aux];
        aux_tape.unpack_base_q(p, b, scr_v2.data(), scr_q2);
        for (int i = 0; i < b; ++i) {
            int h0 = hb[i] & 1;
            int w = static_cast<int>(scr_v2[i]);
            int sc = (sigma == 1) ? h0 : ((p - h0) % p);
            if (phase == 0) {
                // w <- delta(h0)*w - sigma*h0
                if (h0 == 1) w = (p - w) % p;
                w = (w - sc + p) % p;
            } else if (phase == 1) {
                // w <- w + sigma*h0
                w = (w + sc) % p;
            } else {
                // w <- w / delta(h0)  (delta = +-1 is self-inverse!)
                if (h0 == 1) w = (p - w) % p;
            }
            scr_v2[i] = static_cast<uint16_t>(w);
        }
        aux_tape.pack_base_q(p, b, scr_v2.data(), scr_q2);
        clear_scratch();
    }

    // Outer Astra 5-Line Unified Coloring Converter: LeafTape (F_{p_s}) -> IBank[leaf_dst] (F_4), sigma = 1!
    void apply_astra_outer_ibank(int s, int leaf_dst, int phase) {
        int p = dag.primes[s];
        leaf_tape.unpack_base_q(p, b, scr_v1.data(), scr_q1);
        auto& dst = ibank[leaf_dst];
        for (int i = 0; i < b; ++i) {
            int a = static_cast<int>(scr_v1[i]);
            uint16_t ca = F4.astra_color(a, p);
            uint16_t da = F4.astra_delta(a, p);
            uint16_t z = dst[i];
            if (phase == 0) {
                z = F4.sub(F4.mul(da, z), ca);
            } else if (phase == 1) {
                z = F4.add(z, ca);
            } else {
                z = F4.mul(z, F4.inv(da));
            }
            dst[i] = static_cast<uint8_t>(z);
        }
        clear_scratch();
    }

    // Wilson Homogenized Telescoping Accumulation (ZERO scaling, ONLY p_s shifts!)
    // Accumulates -call_sgn * H_S(SumTape, w_step) into LeafTape (mod p_s)!
    void accum_wilson_odd(int s, int bit_k, int w_step, int call_sgn) {
        int p = dag.primes[s];
        sum_tape.unpack_base_q(p, b, scr_v1.data(), scr_q1);
        leaf_tape.unpack_base_q(p, b, scr_v2.data(), scr_q2);
        int card_S = 0;
        for (int c = 0; c < p; ++c) if ((c >> bit_k) & 1) ++card_S;
        int base_term = (w_step != 0) ? (card_S % p) : 0;
        for (int i = 0; i < b; ++i) {
            int u = static_cast<int>(scr_v1[i]);
            int h_val = base_term;
            for (int c = 0; c < p; ++c) {
                if (((c >> bit_k) & 1) == 0) continue;
                int diff = (u - (c * w_step) % p + p) % p;
                if (diff != 0) {
                    --h_val;
                    if (h_val < 0) h_val += p;
                }
            }
            // Add -call_sgn * h_val into scr_v2[i] (mod p)
            int cur = static_cast<int>(scr_v2[i]);
            cur = (call_sgn == 1) ? (cur - h_val) : (cur + h_val);
            cur %= p;
            if (cur < 0) cur += p;
            scr_v2[i] = static_cast<uint16_t>(cur);
        }
        leaf_tape.pack_base_q(p, b, scr_v2.data(), scr_q2);
        clear_scratch();
    }

    // Apply Astra Step 11A Homogenized Degree-2 Gate step over F_4^b!
    void apply_hom2_step_f4(int v, int layer, int term_idx, int nid, int dst, int step_idx) {
        const auto& nd = dag.nodes[nid];
        int a_bk = (dst + 1) % 3;
        int c_bk = (dst + 2) % 3;
        uint16_t t = F4.h2_t[step_idx];
        uint16_t t2 = F4.h2_t2[step_idx];
        uint16_t beta = F4.h2_beta[step_idx];
        uint64_t mask_LW = (1ULL << dag.LW) - 1ULL;

        auto& zd = ibank[dst];
        const auto& xa = ibank[a_bk];
        const auto& yc = ibank[c_bk];
        for (int ell = 0; ell < b; ++ell) {
            int c0 = 0, c1 = 0, c2 = 0, c3 = 0;
            if (nd.sub == H2_AND) {
                c3 = 1;
            } else {
                uint64_t B = get_B_lane(v, layer, term_idx, ell);
                uint64_t Bbar = mask_LW ^ B;
                eval_hom2_poly_coeffs(nd.sub, B, Bbar, nd.arg0, c0, c1, c2, c3);
                c0 &= 1; c1 &= 1; c2 &= 1; c3 &= 1;
            }
            uint16_t hval = 0;
            if (c0) hval = F4.add(hval, t2);
            if (c1) hval = F4.add(hval, F4.mul(xa[ell], t));
            if (c2) hval = F4.add(hval, F4.mul(yc[ell], t));
            if (c3) hval = F4.add(hval, F4.mul(xa[ell], yc[ell]));
            zd[ell] = static_cast<uint8_t>(F4.add(zd[ell], F4.mul(beta, hval)));
        }
        uint16_t g = F4.h2_gamma[step_idx];
        for (int ell = 0; ell < b; ++ell) {
            ibank[a_bk][ell] = static_cast<uint8_t>(F4.mul(g, ibank[a_bk][ell]));
            ibank[c_bk][ell] = static_cast<uint8_t>(F4.mul(g, ibank[c_bk][ell]));
        }
    }

    // EXPLICIT-STACK (ZERO RECURSION!) Mode-2 Dirty-Tape TC^0 Evaluator!
    void evaluate_root(int root_dst) {
        stk.reset();
        eval_calls = 0;
        flip_activations = 0;

        int cur_v = 1;
        int cur_level = 0;
        int cur_layer = n_layers - 1; // top TC^0 layer at node cur_v
        int cur_dst = root_dst;

        int term_idx = 0;
        int n_terms = 2 * dag.K_max + 1;
        int f_len = 0;
        std::array<int, 32> f_tok{};  // branching tokens along current path (0..1 for XOR/AND_B, 0..5 for HOM2)
        std::array<int, 32> f_nids{}; // cached branching node IDs along current path (recomputed on pop, NEVER stacked!)
        std::array<int, 32> f_dsts{}; // cached target bank along current path (recomputed on pop, NEVER stacked!)
        int leaf_nid = -1;
        int leaf_dst = 0;

        int conv_call = 0;
        int leaf_flip = 0, sum_flip = 0, aux_flip = 0;
        int w_step = 0;
        int w_sub = 0;
        bool returning_from_child = false;

        // Reconstruct f_nids, f_dsts, leaf_nid, leaf_dst purely from root_cmp + cur_dst + f_tok[0..f_len-1]!
        auto rebuild_path_context = [&]() {
            int nid = dag.root_cmp;
            int dst = cur_dst;
            for (int k = 0; k < f_len; ++k) {
                while (dag.nodes[nid].op == OP_XOR_B) nid = dag.nodes[nid].left;
                f_nids[k] = nid;
                f_dsts[k] = dst;
                const auto& nd = dag.nodes[nid];
                if (nd.op == OP_XOR || nd.op == OP_ADD_DISJOINT) {
                    nid = (f_tok[k] == 0) ? nd.left : nd.right;
                } else if (nd.op == OP_AND_B) {
                    dst = (dst + 1) % 3;
                    nid = nd.left;
                } else {
                    assert(nd.op == OP_HOM2);
                    int side = f_tok[k] & 1;
                    dst = (dst + 1 + side) % 3;
                    nid = (side == 0) ? nd.left : nd.right;
                }
            }
            while (dag.nodes[nid].op == OP_XOR_B) nid = dag.nodes[nid].left;
            leaf_nid = nid;
            leaf_dst = dst;
        };

        auto push_frame = [&]() {
            stk.push(static_cast<uint64_t>(cur_dst), 2);
            if (w_layer > 0) stk.push(static_cast<uint64_t>(cur_layer), w_layer);
            stk.push(static_cast<uint64_t>(term_idx), w_term);
            // Push path tokens in REVERSE order (k = f_len - 1 down to 0) so pop_frame reads ROOT-FIRST!
            for (int k = f_len - 1; k >= 0; --k) {
                OpKind op = dag.nodes[f_nids[k]].op;
                if (op == OP_HOM2) {
                    int step_m1 = f_tok[k] >> 1; // 0..2
                    int side = f_tok[k] & 1;
                    stk.push(static_cast<uint64_t>(step_m1), 2);
                    stk.push(static_cast<uint64_t>(side), 1);
                } else {
                    stk.push(static_cast<uint64_t>(f_tok[k]), 1);
                }
            }
            stk.push(static_cast<uint64_t>(f_len), w_flen);
            stk.push(static_cast<uint64_t>(conv_call), 1);
            stk.push(static_cast<uint64_t>(leaf_flip), 1);
            stk.push(static_cast<uint64_t>(sum_flip), 1);
            stk.push(static_cast<uint64_t>(aux_flip), 1);
            stk.push(static_cast<uint64_t>(w_step), w_wstep);
            stk.push(static_cast<uint64_t>(w_sub), 3);
        };

        auto pop_frame = [&]() {
            w_sub = static_cast<int>(stk.pop(3));
            w_step = static_cast<int>(stk.pop(w_wstep));
            aux_flip = static_cast<int>(stk.pop(1));
            sum_flip = static_cast<int>(stk.pop(1));
            leaf_flip = static_cast<int>(stk.pop(1));
            conv_call = static_cast<int>(stk.pop(1));
            f_len = static_cast<int>(stk.pop(w_flen));

            // Walk top-down from root_cmp popping exact tight bit-width for each branching opcode!
            int nid = dag.root_cmp;
            for (int k = 0; k < f_len; ++k) {
                while (dag.nodes[nid].op == OP_XOR_B) nid = dag.nodes[nid].left;
                const auto& nd = dag.nodes[nid];
                if (nd.op == OP_HOM2) {
                    int side = static_cast<int>(stk.pop(1));
                    int step_m1 = static_cast<int>(stk.pop(2));
                    f_tok[k] = (step_m1 << 1) | side;
                    nid = (side == 0) ? nd.left : nd.right;
                } else {
                    int tok = static_cast<int>(stk.pop(1));
                    f_tok[k] = tok;
                    if (nd.op == OP_AND_B) nid = nd.left;
                    else nid = (tok == 0) ? nd.left : nd.right;
                }
            }
            term_idx = static_cast<int>(stk.pop(w_term));
            cur_layer = (w_layer > 0) ? static_cast<int>(stk.pop(w_layer)) : 0;
            cur_dst = static_cast<int>(stk.pop(2));
            rebuild_path_context();
        };

        auto launch_input_call = [&](int side, int child_aux) {
            assert(scratch_is_zero());
            push_frame();
            if (cur_layer > 0) {
                // Depth-2 TC^0: stay at same tree node cur_v, drop to previous TC^0 layer!
                assert(side == 0);
                --cur_layer;
                cur_dst = child_aux;
            } else {
                // Layer 0: descend to tree child (2*cur_v + side) at top layer (n_layers - 1)!
                cur_v = (cur_v << 1) | side;
                ++cur_level;
                cur_layer = n_layers - 1;
                cur_dst = child_aux;
            }
            returning_from_child = false;
        };

        auto start_wilson_shift = [&](int s, int child_aux) {
            // Before shift w_step: accumulate -call_sgn * H_S(SumTape, w_step) into LeafTape!
            int bit_k = dag.nodes[leaf_nid].arg1;
            int call_sgn = (conv_call == 0) ? 1 : -1;
            accum_wilson_odd(s, bit_k, w_step, call_sgn);
            // Now perform shift SumTape += W = A_0*in0 + (has_A1 ? A_1*in1 : 0) + M_range!
            add_const_M_to_sum_odd(s);
            w_sub = 0;
            sum_lin_from_aux_odd(cur_v, cur_layer, s, 0, true);      // Sum -= A_0 * w
            apply_astra_inner_aux(s, child_aux, 0, +1);              // Astra phase 0 (+X)
            launch_input_call(0, child_aux);
        };

        // Descend formula DAG from (start_depth, nid, dst) until hitting an OP_LEAF and launching child,
        // OR returning false if a pure OP_CONST_B leaf finished immediately (in which case climb up!).
        auto enter_leaf_and_launch = [&](int s, int dst) {
            int child_aux = (dst + 1) % 3;
            conv_call = 0;
            leaf_flip = 0;
            sum_flip = 0;
            aux_flip = 0;
            w_step = 0;
            w_sub = 0;

            if (dag.primes[s] == 2) {
                // Direct char-2 affine linear leaf (ONLY 4 child calls for layer 0, 2 calls for layer 1!)
                if (M_range & 1) {
                    for (int ell = 0; ell < b; ++ell) ibank[dst][ell] ^= 1;
                }
                add_A_from_ibank_p2(cur_v, cur_layer, 0, child_aux, dst);
                launch_input_call(0, child_aux);
            } else {
                // Global 1-Bit Complement-Flip Entry for all 3 M-bit dirty tapes!
                if (leaf_tape.msb()) {
                    leaf_tape.bit_not();
                    leaf_flip = 1;
                    ++flip_activations;
                }
                if (sum_tape.msb()) {
                    sum_tape.bit_not();
                    sum_flip = 1;
                    ++flip_activations;
                }
                if (aux_tape.msb()) {
                    aux_tape.bit_not();
                    aux_flip = 1;
                    ++flip_activations;
                }
                // Outer Astra 5-Line Converter Phase 0 (LeafTape -> IBank[dst])
                apply_astra_outer_ibank(s, dst, 0);
                start_wilson_shift(s, child_aux);
            }
        };

        auto descend_or_const = [&](int depth, int nid, int dst) -> bool {
            uint64_t mask_LW = (1ULL << dag.LW) - 1ULL;
            while (true) {
                const auto& nd = dag.nodes[nid];
                if (nd.op == OP_XOR_B) {
                    // Char 2: XOR Bbar[bit_j] into bit-0 of ibank[dst] on entry; ZERO stack bits!
                    for (int ell = 0; ell < b; ++ell) {
                        uint64_t Bbar = mask_LW ^ get_B_lane(cur_v, cur_layer, term_idx, ell);
                        ibank[dst][ell] ^= static_cast<uint8_t>((Bbar >> nd.arg0) & 1ULL);
                    }
                    nid = nd.left;
                    continue;
                }
                if (nd.op == OP_CONST_B) {
                    for (int ell = 0; ell < b; ++ell) {
                        uint64_t Bbar = mask_LW ^ get_B_lane(cur_v, cur_layer, term_idx, ell);
                        ibank[dst][ell] ^= static_cast<uint8_t>((Bbar >> nd.arg0) & 1ULL);
                    }
                    f_len = depth;
                    return false; // finished immediately without launching a child!
                }
                if (nd.op == OP_LEAF) {
                    f_len = depth;
                    leaf_nid = nid;
                    leaf_dst = dst;
                    enter_leaf_and_launch(nd.arg0, dst);
                    return true; // launched child!
                }
                assert(depth < 32);
                f_nids[depth] = nid;
                f_dsts[depth] = dst;
                if (nd.op == OP_XOR || nd.op == OP_ADD_DISJOINT) {
                    f_tok[depth] = 0;
                    nid = nd.left;
                    ++depth;
                } else if (nd.op == OP_AND_B) {
                    int aux = (dst + 1) % 3;
                    for (int ell = 0; ell < b; ++ell) {
                        uint64_t Bbar = mask_LW ^ get_B_lane(cur_v, cur_layer, term_idx, ell);
                        if ((Bbar >> nd.arg0) & 1ULL) ibank[dst][ell] ^= (ibank[aux][ell] & 1);
                    }
                    f_tok[depth] = 0;
                    dst = aux;
                    nid = nd.left;
                    ++depth;
                } else {
                    assert(nd.op == OP_HOM2);
                    apply_hom2_step_f4(cur_v, cur_layer, term_idx, nid, dst, 0);
                    f_tok[depth] = 0; // step_m1 = 0 (step 1), side = 0
                    dst = (dst + 1) % 3;
                    nid = nd.left;
                    ++depth;
                }
            }
        };

        auto climb_and_advance = [&]() -> bool {
            uint64_t mask_LW = (1ULL << dag.LW) - 1ULL;
            while (true) {
                while (f_len > 0) {
                    int d = f_len - 1;
                    int nid = f_nids[d];
                    int dst = f_dsts[d];
                    const auto& nd = dag.nodes[nid];

                    if (nd.op == OP_XOR || nd.op == OP_ADD_DISJOINT) {
                        if (f_tok[d] == 0) {
                            f_tok[d] = 1;
                            if (descend_or_const(d + 1, nd.right, dst)) return true;
                            continue;
                        }
                        --f_len;
                        continue;
                    }
                    if (nd.op == OP_AND_B) {
                        int aux = (dst + 1) % 3;
                        if (f_tok[d] == 0) {
                            for (int ell = 0; ell < b; ++ell) {
                                uint64_t Bbar = mask_LW ^ get_B_lane(cur_v, cur_layer, term_idx, ell);
                                if ((Bbar >> nd.arg0) & 1ULL) ibank[dst][ell] ^= (ibank[aux][ell] & 1);
                            }
                            f_tok[d] = 1;
                            if (descend_or_const(d + 1, nd.left, aux)) return true;
                            continue;
                        }
                        --f_len;
                        continue;
                    }
                    assert(nd.op == OP_HOM2);
                    int step_m1 = f_tok[d] >> 1;
                    int side = f_tok[d] & 1;
                    if (side == 0) {
                        f_tok[d] = (step_m1 << 1) | 1;
                        if (descend_or_const(d + 1, nd.right, (dst + 2) % 3)) return true;
                        continue;
                    }
                    if (step_m1 < 2) {
                        apply_hom2_step_f4(cur_v, cur_layer, term_idx, nid, dst, step_m1 + 1);
                        f_tok[d] = ((step_m1 + 1) << 1) | 0;
                        if (descend_or_const(d + 1, nd.left, (dst + 1) % 3)) return true;
                        continue;
                    }
                    // Final restore scale on a_bk, c_bk!
                    int a_bk = (dst + 1) % 3;
                    int c_bk = (dst + 2) % 3;
                    for (int ell = 0; ell < b; ++ell) {
                        ibank[a_bk][ell] = static_cast<uint8_t>(F4.mul(F4.h2_final_scale, ibank[a_bk][ell]));
                        ibank[c_bk][ell] = static_cast<uint8_t>(F4.mul(F4.h2_final_scale, ibank[c_bk][ell]));
                    }
                    --f_len;
                }

                // Finished current term_idx! Move to next term in Nested-Threshold XOR!
                ++term_idx;
                if (term_idx < n_terms) {
                    if (descend_or_const(0, dag.root_cmp, cur_dst)) return true;
                    continue;
                }
                return false; // Finished ENTIRE (cur_v, cur_layer)!
            }
        };

        auto finish_current_call = [&]() -> bool {
            if (cur_level == 0 && cur_layer == n_layers - 1) return false; // ALL DONE!
            // Pop caller frame and figure out whether we moved up a tree level or a TC^0 layer!
            if (cur_layer == n_layers - 1) {
                cur_v >>= 1;
                --cur_level;
            }
            pop_frame();
            returning_from_child = true;
            return true;
        };

        while (true) {
            if (!returning_from_child) {
                ++eval_calls;
                if (cur_level == h) {
                    const auto& lv = inst->leaf_vals[cur_v];
                    auto& dst = ibank[cur_dst];
                    for (int i = 0; i < b; ++i) dst[i] ^= lv[i];
                    if (!finish_current_call()) break;
                    continue;
                }
                term_idx = 0;
                if (!descend_or_const(0, dag.root_cmp, cur_dst)) {
                    if (!climb_and_advance()) {
                        if (!finish_current_call()) break;
                    }
                }
                continue;
            }

            // Returning from an input call inside OP_LEAF(s, bit_k)!
            int s = dag.nodes[leaf_nid].arg0;
            int child_aux = (leaf_dst + 1) % 3;
            bool has_A1 = (cur_layer == 0);

            if (dag.primes[s] == 2) {
                if (w_sub == 0) {
                    add_A_from_ibank_p2(cur_v, cur_layer, 0, child_aux, leaf_dst);
                    w_sub = 1;
                    launch_input_call(0, child_aux);
                    continue;
                }
                if (w_sub == 1 && has_A1) {
                    add_A_from_ibank_p2(cur_v, cur_layer, 1, child_aux, leaf_dst);
                    w_sub = 2;
                    launch_input_call(1, child_aux);
                    continue;
                }
                if (w_sub == 2) {
                    add_A_from_ibank_p2(cur_v, cur_layer, 1, child_aux, leaf_dst);
                    w_sub = 3;
                    launch_input_call(1, child_aux);
                    continue;
                }
                // p = 2 leaf DONE!
            } else {
                // Odd prime p_s >= 3: inner Astra L=2 lift (+X then -X for side 0, and side 1 if has_A1)
                if (w_sub == 0) {
                    apply_astra_inner_aux(s, child_aux, 1, +1);
                    w_sub = 1;
                    launch_input_call(0, child_aux);
                    continue;
                }
                if (w_sub == 1) {
                    apply_astra_inner_aux(s, child_aux, 2, +1); // Aux now has w + in0!
                    sum_lin_from_aux_odd(cur_v, cur_layer, s, 0, false); // Sum += A_0*(w + in0)
                    apply_astra_inner_aux(s, child_aux, 0, -1); // Restore Aux via sigma = -1!
                    w_sub = 2;
                    launch_input_call(0, child_aux);
                    continue;
                }
                if (w_sub == 2) {
                    apply_astra_inner_aux(s, child_aux, 1, -1);
                    w_sub = 3;
                    launch_input_call(0, child_aux);
                    continue;
                }
                if (w_sub == 3) {
                    apply_astra_inner_aux(s, child_aux, 2, -1); // Aux restored to w!
                    if (has_A1) {
                        sum_lin_from_aux_odd(cur_v, cur_layer, s, 1, true);
                        apply_astra_inner_aux(s, child_aux, 0, +1);
                        w_sub = 4;
                        launch_input_call(1, child_aux);
                        continue;
                    }
                    // else: finished shift w_step for single-input layer 1!
                }
                if (w_sub == 4) {
                    apply_astra_inner_aux(s, child_aux, 1, +1);
                    w_sub = 5;
                    launch_input_call(1, child_aux);
                    continue;
                }
                if (w_sub == 5) {
                    apply_astra_inner_aux(s, child_aux, 2, +1);
                    sum_lin_from_aux_odd(cur_v, cur_layer, s, 1, false);
                    apply_astra_inner_aux(s, child_aux, 0, -1);
                    w_sub = 6;
                    launch_input_call(1, child_aux);
                    continue;
                }
                if (w_sub == 6) {
                    apply_astra_inner_aux(s, child_aux, 1, -1);
                    w_sub = 7;
                    launch_input_call(1, child_aux);
                    continue;
                }
                if (w_sub == 7) {
                    apply_astra_inner_aux(s, child_aux, 2, -1); // Aux restored to w!
                }

                // Finished shift w_step of Wilson Homogenized Telescoping (total p_s shifts -> SumTape restored!)
                ++w_step;
                if (w_step < dag.primes[s]) {
                    start_wilson_shift(s, child_aux);
                    continue;
                }
                // Finished all p_s shifts -> SumTape is 100% RESTORED with ZERO scaling!
                if (conv_call == 0) {
                    apply_astra_outer_ibank(s, leaf_dst, 1);
                    conv_call = 1;
                    w_step = 0;
                    start_wilson_shift(s, child_aux);
                    continue;
                }
                apply_astra_outer_ibank(s, leaf_dst, 2);
                // Undo global 1-bit complement flips in reverse order!
                if (aux_flip) aux_tape.bit_not();
                if (sum_flip) sum_tape.bit_not();
                if (leaf_flip) leaf_tape.bit_not();
            }

            // Leaf finished! Climb formula DAG and advance!
            if (!climb_and_advance()) {
                if (!finish_current_call()) break;
            }
        }
        assert(stk.nbits == 0);
    }
};

// ============================================================================
// 6. MODE 1 (ASTRA LEGAL-BANK LAYOUT): ZERO-RECURSION Explicit-Stack Evaluator
//    over prod_{s=1}^r F_{p_s^2}^b (supports ALL slots j in 0..r-1 & BOTH signs +-1!)
// ============================================================================
struct Mode1LegalBankEvaluator {
    int h = 0, b = 0, M_range = 0, r = 0, max_p = 0;
    FormulaDAG dag;
    std::vector<QuadField> fields;
    std::array<std::vector<std::vector<uint16_t>>, 3> banks; // banks[3][r][b] in F_{p_s^2}
    const ThresholdTreeInstance* inst = nullptr;

    BitStack stk;
    int w_slot = 0, w_term = 0, w_flen = 0, w_wstep = 0;
    uint64_t eval_calls = 0;

    void init(const ThresholdTreeInstance& instance, const std::vector<int>& ps, std::mt19937_64& rng) {
        inst = &instance;
        h = instance.h;
        b = instance.b;
        M_range = instance.M_range;
        assert(instance.n_layers == 1);
        dag.compile(ps);
        r = static_cast<int>(ps.size());
        max_p = ps.back();
        fields.resize(r);
        for (int s = 0; s < r; ++s) fields[s].init(ps[s]);

        for (int bk = 0; bk < 3; ++bk) {
            banks[bk].resize(r);
            for (int s = 0; s < r; ++s) {
                banks[bk][s].resize(b);
                for (int i = 0; i < b; ++i)
                    banks[bk][s][i] = static_cast<uint16_t>(rng() % static_cast<uint64_t>(fields[s].q));
            }
        }
        w_slot = ceil_log2(r);
        w_term = ceil_log2(2 * dag.K_max + 1);
        w_flen = ceil_log2(dag.nodes[dag.root_cmp].branch_depth + 1);
        w_wstep = ceil_log2(max_p);
        stk.reserve_bits(static_cast<size_t>(h + 2) * static_cast<size_t>(frame_width_bits() + 16));
    }

    int max_path_bits_general() const {
        // In odd characteristic, OP_XOR takes 3 bits (HOM2) instead of 1 bit!
        std::vector<int> dp(dag.nodes.size(), 0);
        for (size_t i = 0; i < dag.nodes.size(); ++i) {
            const auto& nd = dag.nodes[i];
            if (nd.op == OP_LEAF || nd.op == OP_CONST_B) dp[i] = 0;
            else if (nd.op == OP_XOR_B) dp[i] = dp[nd.left];
            else if (nd.op == OP_AND_B || nd.op == OP_ADD_DISJOINT) dp[i] = 1 + (nd.right < 0 ? dp[nd.left] : std::max(dp[nd.left], dp[nd.right]));
            else dp[i] = 3 + std::max(dp[nd.left], dp[nd.right]);
        }
        return dp[dag.root_cmp];
    }

    int frame_width_bits() const {
        // cur_dst(2) + cur_slot(w_slot) + cur_sgn(1) + term_idx(w_term) + f_len(w_flen) + path + conv_call(1) + w_step(w_wstep) + w_sub(2)
        return 6 + w_slot + w_term + w_flen + max_path_bits_general() + w_wstep;
    }

    size_t total_legal_bank_bits() const {
        size_t per_vec = 0;
        for (int s = 0; s < r; ++s) per_vec += static_cast<size_t>(ceil_log2(fields[s].q));
        return 3 * static_cast<size_t>(b) * per_vec;
    }

    uint64_t get_B_lane(int v, int term_idx, int ell) const {
        if (term_idx <= dag.K_max) {
            int t_raw = inst->thresh[v][0][ell] + M_range;
            uint64_t t_clip = (t_raw <= 0) ? 0ULL
                              : (static_cast<uint64_t>(t_raw) >= dag.P ? dag.P : static_cast<uint64_t>(t_raw));
            return static_cast<uint64_t>(term_idx) * dag.P + t_clip;
        }
        return static_cast<uint64_t>(term_idx - dag.K_max) * dag.P;
    }

    void add_A_in_slot(int v, int s, int side, int src_bk, int dst_bk, bool sub_flag) {
        const auto& F = fields[s];
        const auto& mat = (side == 0) ? inst->mat_A0[v][0] : inst->mat_A1[v][0];
        const auto& src = banks[src_bk][s];
        auto& dst = banks[dst_bk][s];
        for (int row = 0; row < b; ++row) {
            uint16_t acc = 0;
            const int* rptr = &mat[static_cast<size_t>(row) * b];
            for (int col = 0; col < b; ++col) {
                int c = rptr[col] % F.p;
                if (c < 0) c += F.p;
                if (c != 0) acc = F.add(acc, F.mul(static_cast<uint16_t>(c), src[col]));
            }
            dst[row] = sub_flag ? F.sub(dst[row], acc) : F.add(dst[row], acc);
        }
    }

    void accum_wilson_slot(int s, int bit_k, int w_step, int sum_bk, int dst_bk, int sgn) {
        const auto& F = fields[s];
        int p = F.p;
        int card_S = 0;
        for (int c = 0; c < p; ++c) if ((c >> bit_k) & 1) ++card_S;
        uint16_t base_term = (w_step != 0) ? static_cast<uint16_t>(card_S % p) : 0;
        const auto& sv = banks[sum_bk][s];
        auto& dv = banks[dst_bk][s];
        for (int i = 0; i < b; ++i) {
            uint16_t hval = base_term;
            for (int c = 0; c < p; ++c) {
                if (((c >> bit_k) & 1) == 0) continue;
                uint16_t ci = static_cast<uint16_t>((c * w_step) % p);
                uint16_t diff = F.sub(sv[i], ci);
                hval = F.sub(hval, F.pow_elem(diff, p - 1));
            }
            // Add -sgn * hval into dv[i]
            dv[i] = (sgn == 1) ? F.sub(dv[i], hval) : F.add(dv[i], hval);
        }
    }

    void apply_astra_cross_slot(int src_s, int src_bk, int dst_s, int dst_bk, int phase, int sgn) {
        const auto& Fs = fields[src_s];
        const auto& Fj = fields[dst_s];
        uint16_t sigma = (sgn == 1) ? 1 : Fj.neg(1);
        const auto& hv = banks[src_bk][src_s];
        auto& zv = banks[dst_bk][dst_s];
        for (int i = 0; i < b; ++i) {
            int a = static_cast<int>(hv[i] % static_cast<uint16_t>(Fs.p));
            uint16_t ca = Fj.astra_color(a, Fs.p);
            uint16_t da = Fj.astra_delta(a, Fs.p);
            if (phase == 0) {
                zv[i] = Fj.sub(Fj.mul(da, zv[i]), Fj.mul(sigma, ca));
            } else if (phase == 1) {
                zv[i] = Fj.add(zv[i], Fj.mul(sigma, ca));
            } else {
                zv[i] = Fj.mul(zv[i], Fj.inv(da));
            }
        }
    }

    void apply_hom2_step_slot(int v, int term_idx, int nid, int slot, int dst, int sgn, int step_idx) {
        const auto& F = fields[slot];
        const auto& nd = dag.nodes[nid];
        int a_bk = (dst + 1) % 3;
        int c_bk = (dst + 2) % 3;
        uint16_t t = F.h2_t[step_idx];
        uint16_t t2 = F.h2_t2[step_idx];
        uint16_t beta = (sgn == 1) ? F.h2_beta[step_idx] : F.neg(F.h2_beta[step_idx]);
        uint64_t mask_LW = (1ULL << dag.LW) - 1ULL;
        auto& zd = banks[dst][slot];
        const auto& xa = banks[a_bk][slot];
        const auto& yc = banks[c_bk][slot];
        Hom2SubKind sub = (nd.op == OP_XOR) ? H2_XOR_ODD : nd.sub;
        auto to_F = [&](int c) -> uint16_t {
            int r0 = c % F.p;
            if (r0 < 0) r0 += F.p;
            return static_cast<uint16_t>(r0);
        };
        for (int ell = 0; ell < b; ++ell) {
            int c0 = 0, c1 = 0, c2 = 0, c3 = 0;
            if (sub == H2_AND) {
                c3 = 1;
            } else if (sub == H2_XOR_ODD) {
                c1 = 1; c2 = 1; c3 = -2;
            } else {
                uint64_t B = get_B_lane(v, term_idx, ell);
                uint64_t Bbar = mask_LW ^ B;
                eval_hom2_poly_coeffs(sub, B, Bbar, nd.arg0, c0, c1, c2, c3);
            }
            uint16_t hval = 0;
            if (c0 != 0) hval = F.add(hval, F.mul(to_F(c0), t2));
            if (c1 != 0) hval = F.add(hval, F.mul(to_F(c1), F.mul(xa[ell], t)));
            if (c2 != 0) hval = F.add(hval, F.mul(to_F(c2), F.mul(yc[ell], t)));
            if (c3 != 0) hval = F.add(hval, F.mul(to_F(c3), F.mul(xa[ell], yc[ell])));
            zd[ell] = F.add(zd[ell], F.mul(beta, hval));
        }
        uint16_t g = F.h2_gamma[step_idx];
        for (int ell = 0; ell < b; ++ell) {
            banks[a_bk][slot][ell] = F.mul(g, banks[a_bk][slot][ell]);
            banks[c_bk][slot][ell] = F.mul(g, banks[c_bk][slot][ell]);
        }
    }

    // EXPLICIT-STACK (ZERO RECURSION!) Mode-1 Legal-Bank Evaluator (ALL slots j & signs +-1!)
    void evaluate_root(int root_dst, int root_slot, int root_sgn) {
        stk.reset();
        eval_calls = 0;

        int cur_v = 1, cur_level = 0;
        int cur_dst = root_dst, cur_slot = root_slot, cur_sgn = root_sgn;
        int term_idx = 0, n_terms = 2 * dag.K_max + 1;

        int f_len = 0;
        std::array<int, 32> f_tok{}, f_nids{}, f_dsts{}, f_sgns{};
        int leaf_nid = -1, leaf_dst = 0, leaf_sgn = 1;
        int conv_call = 0, w_step = 0, w_sub = 0;
        bool returning_from_child = false;

        auto is_hom2_in_slot = [&](const FormulaNode& nd, int sl) -> bool {
            return (nd.op == OP_HOM2) || (nd.op == OP_XOR && fields[sl].p > 2);
        };

        auto term_sign = [&](int t_idx, int base_sgn) -> int {
            return (t_idx <= dag.K_max) ? base_sgn : -base_sgn;
        };

        auto rebuild_path_context = [&]() {
            int nid = dag.root_cmp;
            int dst = cur_dst;
            int sgn = term_sign(term_idx, cur_sgn);
            for (int k = 0; k < f_len; ++k) {
                while (dag.nodes[nid].op == OP_XOR_B) nid = dag.nodes[nid].left;
                f_nids[k] = nid;
                f_dsts[k] = dst;
                f_sgns[k] = sgn;
                const auto& nd = dag.nodes[nid];
                if (is_hom2_in_slot(nd, cur_slot)) {
                    int side = f_tok[k] & 1;
                    dst = (dst + 1 + side) % 3;
                    sgn = 1;
                    nid = (side == 0) ? nd.left : nd.right;
                } else if (nd.op == OP_AND_B) {
                    dst = (dst + 1) % 3;
                    sgn = (f_tok[k] == 0) ? 1 : -1;
                    nid = nd.left;
                } else {
                    nid = (f_tok[k] == 0) ? nd.left : nd.right;
                }
            }
            while (dag.nodes[nid].op == OP_XOR_B) nid = dag.nodes[nid].left;
            leaf_nid = nid;
            leaf_dst = dst;
            leaf_sgn = sgn;
        };

        // Clean LIFO order: push cur_slot ABOVE path so pop_frame knows cur_slot BEFORE popping path!
        auto push_frame_clean = [&]() {
            stk.push(static_cast<uint64_t>(cur_dst), 2);
            stk.push(static_cast<uint64_t>(cur_sgn == 1 ? 1 : 0), 1);
            stk.push(static_cast<uint64_t>(term_idx), w_term);
            for (int k = f_len - 1; k >= 0; --k) {
                if (is_hom2_in_slot(dag.nodes[f_nids[k]], cur_slot)) {
                    stk.push(static_cast<uint64_t>(f_tok[k] >> 1), 2);
                    stk.push(static_cast<uint64_t>(f_tok[k] & 1), 1);
                } else {
                    stk.push(static_cast<uint64_t>(f_tok[k]), 1);
                }
            }
            stk.push(static_cast<uint64_t>(cur_slot), w_slot);
            stk.push(static_cast<uint64_t>(f_len), w_flen);
            stk.push(static_cast<uint64_t>(conv_call), 1);
            stk.push(static_cast<uint64_t>(w_step), w_wstep);
            stk.push(static_cast<uint64_t>(w_sub), 2);
        };

        auto pop_frame_clean = [&]() {
            w_sub = static_cast<int>(stk.pop(2));
            w_step = static_cast<int>(stk.pop(w_wstep));
            conv_call = static_cast<int>(stk.pop(1));
            f_len = static_cast<int>(stk.pop(w_flen));
            cur_slot = static_cast<int>(stk.pop(w_slot));
            int nid = dag.root_cmp;
            for (int k = 0; k < f_len; ++k) {
                while (dag.nodes[nid].op == OP_XOR_B) nid = dag.nodes[nid].left;
                const auto& nd = dag.nodes[nid];
                if (is_hom2_in_slot(nd, cur_slot)) {
                    int side = static_cast<int>(stk.pop(1));
                    int step_m1 = static_cast<int>(stk.pop(2));
                    f_tok[k] = (step_m1 << 1) | side;
                    nid = (side == 0) ? nd.left : nd.right;
                } else {
                    int tok = static_cast<int>(stk.pop(1));
                    f_tok[k] = tok;
                    nid = (nd.op == OP_AND_B) ? nd.left : ((tok == 0) ? nd.left : nd.right);
                }
            }
            term_idx = static_cast<int>(stk.pop(w_term));
            cur_sgn = (stk.pop(1) == 1) ? 1 : -1;
            cur_dst = static_cast<int>(stk.pop(2));
            rebuild_path_context();
        };

        auto launch_child = [&](int side, int ch_dst, int ch_slot, int ch_sgn) {
            push_frame_clean();
            cur_v = (cur_v << 1) | side;
            ++cur_level;
            cur_dst = ch_dst;
            cur_slot = ch_slot;
            cur_sgn = ch_sgn;
            returning_from_child = false;
        };

        auto get_leaf_banks = [&](int s, int& target_s_bk, int& sum_bk, int& child_aux) {
            if (s == cur_slot) {
                target_s_bk = leaf_dst;
                sum_bk = (leaf_dst + 1) % 3;
                child_aux = (leaf_dst + 2) % 3;
            } else {
                target_s_bk = 0;
                sum_bk = 1;
                child_aux = 2;
            }
        };

        auto start_wilson_slot_shift = [&](int s) {
            int target_s_bk, sum_bk, child_aux;
            get_leaf_banks(s, target_s_bk, sum_bk, child_aux);
            int bit_k = dag.nodes[leaf_nid].arg1;
            int call_sgn = (s == cur_slot) ? leaf_sgn : (conv_call == 0 ? 1 : -1);
            accum_wilson_slot(s, bit_k, w_step, sum_bk, target_s_bk, call_sgn);
            // Shift banks[sum_bk][s] += A0*X_{2v} + A1*X_{2v+1} + M_range!
            const auto& Fs = fields[s];
            uint16_t m_mod = static_cast<uint16_t>(M_range % Fs.p);
            for (int ell = 0; ell < b; ++ell) banks[sum_bk][s][ell] = Fs.add(banks[sum_bk][s][ell], m_mod);
            w_sub = 0;
            add_A_in_slot(cur_v, s, 0, child_aux, sum_bk, true); // sum -= A0 * child_aux
            launch_child(0, child_aux, s, +1);
        };

        auto enter_leaf = [&](int s) {
            conv_call = 0;
            w_step = 0;
            w_sub = 0;
            int target_s_bk, sum_bk, child_aux;
            get_leaf_banks(s, target_s_bk, sum_bk, child_aux);

            if (s != cur_slot) {
                apply_astra_cross_slot(s, target_s_bk, cur_slot, leaf_dst, 0, leaf_sgn);
            }
            if (fields[s].p == 2) {
                int eff_sgn = (s == cur_slot) ? leaf_sgn : 1;
                (void)eff_sgn; // char 2: +1 == -1
                if (M_range & 1) {
                    for (int ell = 0; ell < b; ++ell) banks[target_s_bk][s][ell] ^= 1;
                }
                add_A_in_slot(cur_v, s, 0, child_aux, target_s_bk, false);
                launch_child(0, child_aux, s, +1);
            } else {
                start_wilson_slot_shift(s);
            }
        };

        // Helper for OP_XOR_B post-exit undo when cur_slot is odd!
        auto apply_xor_b_chain_exit = [&](int start_nid, int dst, int sgn) {
            const auto& F = fields[cur_slot];
            if (F.p == 2) return;
            uint64_t mask_LW = (1ULL << dag.LW) - 1ULL;
            int nid = start_nid;
            // Collect chain of OP_XOR_B (in our DAG chain length is at most 1!)
            while (dag.nodes[nid].op == OP_XOR_B) {
                int bj = dag.nodes[nid].arg0;
                uint16_t s1 = (sgn == 1) ? 1 : F.neg(1);
                for (int ell = 0; ell < b; ++ell) {
                    uint64_t Bbar = mask_LW ^ get_B_lane(cur_v, term_idx, ell);
                    if ((Bbar >> bj) & 1ULL) {
                        // Entered by negating z -> now negate back and add sgn*1: z_orig + sgn*(1 - u)!
                        banks[dst][cur_slot][ell] = F.add(F.neg(banks[dst][cur_slot][ell]), s1);
                    }
                }
                nid = dag.nodes[nid].left;
            }
        };

        auto descend_or_const = [&](int depth, int nid, int dst, int sgn) -> bool {
            const auto& F = fields[cur_slot];
            uint64_t mask_LW = (1ULL << dag.LW) - 1ULL;
            while (true) {
                const auto& nd = dag.nodes[nid];
                if (nd.op == OP_XOR_B) {
                    for (int ell = 0; ell < b; ++ell) {
                        uint64_t Bbar = mask_LW ^ get_B_lane(cur_v, term_idx, ell);
                        if ((Bbar >> nd.arg0) & 1ULL) {
                            if (F.p == 2) banks[dst][cur_slot][ell] ^= 1;
                            else banks[dst][cur_slot][ell] = F.neg(banks[dst][cur_slot][ell]);
                        }
                    }
                    nid = nd.left;
                    continue;
                }
                if (nd.op == OP_CONST_B) {
                    uint16_t s1 = (sgn == 1) ? 1 : F.neg(1);
                    for (int ell = 0; ell < b; ++ell) {
                        uint64_t Bbar = mask_LW ^ get_B_lane(cur_v, term_idx, ell);
                        if ((Bbar >> nd.arg0) & 1ULL)
                            banks[dst][cur_slot][ell] = F.add(banks[dst][cur_slot][ell], s1);
                    }
                    f_len = depth;
                    return false;
                }
                if (nd.op == OP_LEAF) {
                    f_len = depth;
                    leaf_nid = nid;
                    leaf_dst = dst;
                    leaf_sgn = sgn;
                    enter_leaf(nd.arg0);
                    return true;
                }
                assert(depth < 32);
                f_nids[depth] = nid;
                f_dsts[depth] = dst;
                f_sgns[depth] = sgn;
                if (is_hom2_in_slot(nd, cur_slot)) {
                    apply_hom2_step_slot(cur_v, term_idx, nid, cur_slot, dst, sgn, 0);
                    f_tok[depth] = 0;
                    dst = (dst + 1) % 3;
                    sgn = 1;
                    nid = nd.left;
                    ++depth;
                } else if (nd.op == OP_AND_B) {
                    int aux = (dst + 1) % 3;
                    for (int ell = 0; ell < b; ++ell) {
                        uint64_t Bbar = mask_LW ^ get_B_lane(cur_v, term_idx, ell);
                        if ((Bbar >> nd.arg0) & 1ULL) {
                            uint16_t v_aux = banks[aux][cur_slot][ell];
                            banks[dst][cur_slot][ell] = (sgn == 1) ? F.sub(banks[dst][cur_slot][ell], v_aux)
                                                                   : F.add(banks[dst][cur_slot][ell], v_aux);
                        }
                    }
                    f_tok[depth] = 0;
                    dst = aux;
                    sgn = 1;
                    nid = nd.left;
                    ++depth;
                } else {
                    f_tok[depth] = 0;
                    nid = nd.left;
                    ++depth;
                }
            }
        };

        auto climb_and_advance = [&]() -> bool {
            const auto& F = fields[cur_slot];
            uint64_t mask_LW = (1ULL << dag.LW) - 1ULL;
            while (true) {
                while (f_len > 0) {
                    int d = f_len - 1;
                    int nid = f_nids[d];
                    int dst = f_dsts[d];
                    int sgn = f_sgns[d];
                    const auto& nd = dag.nodes[nid];

                    // If the child we JUST finished was entered via an OP_XOR_B chain in odd char, finalize it!
                    if (F.p > 2) {
                        int child_root = -1;
                        int child_dst = dst;
                        int child_sgn = sgn;
                        if (is_hom2_in_slot(nd, cur_slot)) {
                            int side = f_tok[d] & 1;
                            child_root = (side == 0) ? nd.left : nd.right;
                            child_dst = (dst + 1 + side) % 3;
                            child_sgn = 1;
                        } else if (nd.op == OP_AND_B) {
                            child_root = nd.left;
                            child_dst = (dst + 1) % 3;
                            child_sgn = (f_tok[d] == 0) ? 1 : -1;
                        } else {
                            child_root = (f_tok[d] == 0) ? nd.left : nd.right;
                        }
                        apply_xor_b_chain_exit(child_root, child_dst, child_sgn);
                    }

                    if (is_hom2_in_slot(nd, cur_slot)) {
                        int step_m1 = f_tok[d] >> 1;
                        int side = f_tok[d] & 1;
                        if (side == 0) {
                            f_tok[d] = (step_m1 << 1) | 1;
                            if (descend_or_const(d + 1, nd.right, (dst + 2) % 3, 1)) return true;
                            continue;
                        }
                        if (step_m1 < 2) {
                            apply_hom2_step_slot(cur_v, term_idx, nid, cur_slot, dst, sgn, step_m1 + 1);
                            f_tok[d] = ((step_m1 + 1) << 1) | 0;
                            if (descend_or_const(d + 1, nd.left, (dst + 1) % 3, 1)) return true;
                            continue;
                        }
                        int a_bk = (dst + 1) % 3, c_bk = (dst + 2) % 3;
                        for (int ell = 0; ell < b; ++ell) {
                            banks[a_bk][cur_slot][ell] = F.mul(F.h2_final_scale, banks[a_bk][cur_slot][ell]);
                            banks[c_bk][cur_slot][ell] = F.mul(F.h2_final_scale, banks[c_bk][cur_slot][ell]);
                        }
                        --f_len;
                        continue;
                    }
                    if (nd.op == OP_AND_B) {
                        int aux = (dst + 1) % 3;
                        if (f_tok[d] == 0) {
                            for (int ell = 0; ell < b; ++ell) {
                                uint64_t Bbar = mask_LW ^ get_B_lane(cur_v, term_idx, ell);
                                if ((Bbar >> nd.arg0) & 1ULL) {
                                    uint16_t v_aux = banks[aux][cur_slot][ell];
                                    banks[dst][cur_slot][ell] = (sgn == 1) ? F.add(banks[dst][cur_slot][ell], v_aux)
                                                                           : F.sub(banks[dst][cur_slot][ell], v_aux);
                                }
                            }
                            f_tok[d] = 1;
                            if (descend_or_const(d + 1, nd.left, aux, -1)) return true;
                            continue;
                        }
                        --f_len;
                        continue;
                    }
                    if (f_tok[d] == 0) {
                        f_tok[d] = 1;
                        if (descend_or_const(d + 1, nd.right, dst, sgn)) return true;
                        continue;
                    }
                    --f_len;
                }
                if (F.p > 2) apply_xor_b_chain_exit(dag.root_cmp, cur_dst, term_sign(term_idx, cur_sgn));
                ++term_idx;
                if (term_idx < n_terms) {
                    if (descend_or_const(0, dag.root_cmp, cur_dst, term_sign(term_idx, cur_sgn))) return true;
                    continue;
                }
                return false;
            }
        };

        while (true) {
            if (!returning_from_child) {
                ++eval_calls;
                if (cur_level == h) {
                    const auto& F = fields[cur_slot];
                    const auto& lv = inst->leaf_vals[cur_v];
                    auto& dst = banks[cur_dst][cur_slot];
                    uint16_t s1 = (cur_sgn == 1) ? 1 : F.neg(1);
                    for (int i = 0; i < b; ++i) if (lv[i]) dst[i] = F.add(dst[i], s1);
                    if (cur_level == 0) break;
                    cur_v >>= 1;
                    --cur_level;
                    pop_frame_clean();
                    returning_from_child = true;
                    continue;
                }
                term_idx = 0;
                if (!descend_or_const(0, dag.root_cmp, cur_dst, term_sign(0, cur_sgn))) {
                    if (!climb_and_advance()) {
                        if (cur_level == 0) break;
                        cur_v >>= 1;
                        --cur_level;
                        pop_frame_clean();
                        returning_from_child = true;
                    }
                }
                continue;
            }

            // Returning from child call inside OP_LEAF(s, bit_k)
            int s = dag.nodes[leaf_nid].arg0;
            int target_s_bk, sum_bk, child_aux;
            get_leaf_banks(s, target_s_bk, sum_bk, child_aux);

            if (fields[s].p == 2) {
                if (w_sub == 0) {
                    add_A_in_slot(cur_v, s, 0, child_aux, target_s_bk, false);
                    w_sub = 1;
                    launch_child(0, child_aux, s, +1);
                    continue;
                }
                if (w_sub == 1) {
                    add_A_in_slot(cur_v, s, 1, child_aux, target_s_bk, false);
                    w_sub = 2;
                    launch_child(1, child_aux, s, +1);
                    continue;
                }
                if (w_sub == 2) {
                    add_A_in_slot(cur_v, s, 1, child_aux, target_s_bk, false);
                    w_sub = 3;
                    launch_child(1, child_aux, s, +1);
                    continue;
                }
                if (s != cur_slot) {
                    if (conv_call == 0) {
                        apply_astra_cross_slot(s, target_s_bk, cur_slot, leaf_dst, 1, leaf_sgn);
                        conv_call = 1;
                        w_sub = 0;
                        if (M_range & 1) {
                            for (int ell = 0; ell < b; ++ell) banks[target_s_bk][s][ell] ^= 1;
                        }
                        add_A_in_slot(cur_v, s, 0, child_aux, target_s_bk, false);
                        launch_child(0, child_aux, s, +1);
                        continue;
                    }
                    apply_astra_cross_slot(s, target_s_bk, cur_slot, leaf_dst, 2, leaf_sgn);
                }
            } else {
                if (w_sub == 0) {
                    add_A_in_slot(cur_v, s, 0, child_aux, sum_bk, false); // sum += A0*(aux + X_{2v})
                    w_sub = 1;
                    launch_child(0, child_aux, s, -1); // restore child_aux!
                    continue;
                }
                if (w_sub == 1) {
                    add_A_in_slot(cur_v, s, 1, child_aux, sum_bk, true);
                    w_sub = 2;
                    launch_child(1, child_aux, s, +1);
                    continue;
                }
                if (w_sub == 2) {
                    add_A_in_slot(cur_v, s, 1, child_aux, sum_bk, false);
                    w_sub = 3;
                    launch_child(1, child_aux, s, -1);
                    continue;
                }
                ++w_step;
                if (w_step < fields[s].p) {
                    start_wilson_slot_shift(s);
                    continue;
                }
                if (s != cur_slot) {
                    if (conv_call == 0) {
                        apply_astra_cross_slot(s, target_s_bk, cur_slot, leaf_dst, 1, leaf_sgn);
                        conv_call = 1;
                        w_step = 0;
                        start_wilson_slot_shift(s);
                        continue;
                    }
                    apply_astra_cross_slot(s, target_s_bk, cur_slot, leaf_dst, 2, leaf_sgn);
                }
            }

            if (!climb_and_advance()) {
                if (cur_level == 0) break;
                cur_v >>= 1;
                --cur_level;
                pop_frame_clean();
                returning_from_child = true;
            }
        }
        assert(stk.nbits == 0);
    }
};

// ============================================================================
// 7. Test Suites (Suites 1-4)
// ============================================================================
void run_suite1_formula_compilation() {
    std::cout << "====================================================================\n";
    std::cout << "SUITE 1: Compiled CSA + Fused Carry-Out CRT Threshold Formula DAG\n";
    std::cout << "  Exact Truth-Table Verification & Zero-Lane-Counter BitStack Audit\n";
    std::cout << "====================================================================\n";

    std::mt19937_64 rng(41101ULL);
    std::vector<std::vector<int>> prime_sets = {
        {2, 3},
        {2, 3, 5},
        {2, 3, 5, 7},
        {2, 3, 5, 7, 11},
    };
    for (const auto& ps : prime_sets) {
        FormulaDAG dag;
        dag.compile(ps);
        uint64_t cases = 0;
        if (dag.P <= 210) {
            for (uint64_t W = 0; W < dag.P; ++W) {
                for (uint64_t t = 0; t <= dag.P; ++t) {
                    int got = dag.eval_direct_threshold(W, t);
                    assert(got == ((W >= t) ? 1 : 0));
                    ++cases;
                }
            }
        } else {
            // Exhaustive boundary ties + 50,000 random (W, t) cases for P = 2310!
            for (uint64_t W = 0; W < dag.P; ++W) {
                for (uint64_t t : {0ULL, W, W + 1, dag.P}) {
                    int got = dag.eval_direct_threshold(W, t);
                    assert(got == ((W >= t) ? 1 : 0));
                    ++cases;
                }
            }
            for (int tr = 0; tr < 50000; ++tr) {
                uint64_t W = rng() % dag.P;
                uint64_t t = rng() % (dag.P + 1);
                int got = dag.eval_direct_threshold(W, t);
                assert(got == ((W >= t) ? 1 : 0));
                ++cases;
            }
        }
        int pbits = dag.max_path_bits_char2();
        int frame_b = 9 + ceil_log2(2 * dag.K_max + 1) + ceil_log2(dag.nodes[dag.root_cmp].branch_depth + 1) + pbits + ceil_log2(ps.back());
        uint64_t lv_cmp = dag.leaf_visits_per_cmp_char2();
        uint64_t lv_tot = static_cast<uint64_t>(2 * dag.K_max + 1) * lv_cmp;
        std::cout << "  [PASS] P=" << std::setw(4) << dag.P
                  << " r=" << ps.size()
                  << " Nbits=" << std::setw(2) << dag.n_bits
                  << " LW=" << std::setw(2) << dag.LW
                  << " CSA_rds=" << dag.csa_rounds
                  << " depth=" << std::setw(2) << dag.nodes[dag.root_cmp].depth
                  << " | Mode2_frame=" << std::setw(2) << frame_b << "b/lv"
                  << " | leaves=" << lv_tot << " (" << (2 * dag.K_max + 1) << "x" << lv_cmp << ")"
                  << " | " << cases << " cases PASS\n";
    }
    std::cout << "\n";
}

void run_mode2_test(const std::string& label, int h, int b, int M_range, const std::vector<int>& ps,
                    int n_layers, bool force_worst_Z, std::mt19937_64& rng) {
    ThresholdTreeInstance inst;
    inst.generate(h, b, M_range, n_layers, rng);

    Mode2DirtyTapeTC0Evaluator ev;
    ev.init(inst, ps, rng);
    if (force_worst_Z) {
        ev.leaf_tape.set_all_ones();
        ev.sum_tape.set_all_ones();
        ev.aux_tape.set_all_ones();
    }

    auto ibank_snap = ev.ibank;
    BigTape leaf_snap = ev.leaf_tape;
    BigTape sum_snap = ev.sum_tape;
    BigTape aux_snap = ev.aux_tape;

    int root_dst = static_cast<int>(rng() % 3);
    auto t0 = std::chrono::steady_clock::now();
    ev.evaluate_root(root_dst);
    auto t1 = std::chrono::steady_clock::now();
    double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

    // 100% bit-exact output on ibank[root_dst] (bit-0 XORed with truth[1], bit-1 untouched!)
    for (int i = 0; i < b; ++i) {
        assert(ev.ibank[root_dst][i] == static_cast<uint8_t>(ibank_snap[root_dst][i] ^ inst.truth[1][i]));
    }
    // 100% bit-for-bit restoration of ALL non-output banks & ALL THREE M-bit dirty tapes!
    for (int bk = 0; bk < 3; ++bk) {
        if (bk == root_dst) continue;
        assert(ev.ibank[bk] == ibank_snap[bk]);
    }
    assert(ev.leaf_tape.equals(leaf_snap));
    assert(ev.sum_tape.equals(sum_snap));
    assert(ev.aux_tape.equals(aux_snap));
    assert(ev.scratch_is_zero());
    if (force_worst_Z) assert(ev.flip_activations > 0);

    // Second invocation (char-2 XOR cancellation) restores 100% of ALL 6b + 3M bits!
    ev.evaluate_root(root_dst);
    assert(ev.ibank == ibank_snap);
    assert(ev.leaf_tape.equals(leaf_snap));
    assert(ev.sum_tape.equals(sum_snap));
    assert(ev.aux_tape.equals(aux_snap));
    assert(ev.scratch_is_zero());

    int fb = ev.frame_width_bits();
    assert(ev.stk.peak_bits <= static_cast<size_t>(h * n_layers * fb));
    std::cout << "  [PASS] " << std::left << std::setw(31) << label
              << " h=" << h << " b=" << std::setw(2) << b
              << " M=" << std::setw(2) << ev.M_bits
              << " | bank=" << std::setw(3) << ev.total_dirty_bank_bits() << "b"
              << " (M1:" << std::setw(4) << ev.mode1_legal_bank_bits() << "b)"
              << " | stk=" << std::setw(2) << ev.stk.peak_bits << "b(" << fb << "b/lv)"
              << " | flips=" << std::setw(6) << ev.flip_activations
              << " | " << std::fixed << std::setprecision(1) << ms << " ms\n";
}

void run_mode1_test(const std::string& label, int h, int b, int M_range, const std::vector<int>& ps,
                    int slot_to_test, int sgn_to_test, std::mt19937_64& rng) {
    ThresholdTreeInstance inst;
    inst.generate(h, b, M_range, 1, rng);

    Mode1LegalBankEvaluator ev;
    ev.init(inst, ps, rng);
    auto snap = ev.banks;
    int root_dst = static_cast<int>(rng() % 3);

    auto t0 = std::chrono::steady_clock::now();
    ev.evaluate_root(root_dst, slot_to_test, sgn_to_test);
    auto t1 = std::chrono::steady_clock::now();
    double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

    const auto& F = ev.fields[slot_to_test];
    uint16_t s1 = (sgn_to_test == 1) ? 1 : F.neg(1);
    for (int bk = 0; bk < 3; ++bk) {
        for (int s = 0; s < ev.r; ++s) {
            for (int i = 0; i < b; ++i) {
                uint16_t expect = snap[bk][s][i];
                if (bk == root_dst && s == slot_to_test && inst.truth[1][i]) expect = F.add(expect, s1);
                assert(ev.banks[bk][s][i] == expect);
            }
        }
    }
    // Inverse sign restores 100% of legal banks!
    ev.evaluate_root(root_dst, slot_to_test, -sgn_to_test);
    assert(ev.banks == snap);

    int fb = ev.frame_width_bits();
    assert(ev.stk.peak_bits <= static_cast<size_t>(h * fb));
    std::cout << "  [PASS] " << std::left << std::setw(31) << label
              << " h=" << h << " b=" << std::setw(2) << b
              << " sl=" << slot_to_test << " sgn=" << (sgn_to_test > 0 ? "+1" : "-1")
              << " | M1_bank=" << std::setw(4) << ev.total_legal_bank_bits() << "b"
              << " | stk=" << std::setw(2) << ev.stk.peak_bits << "b(" << fb << "b/lv)"
              << " | " << std::fixed << std::setprecision(1) << ms << " ms\n";
}

} // namespace

int main() {
    auto t_start = std::chrono::steady_clock::now();
    std::cout << "====================================================================\n";
    std::cout << "WAVE C1 (ag/41, TRACK 41A, THEOREMS N41-1 & N41-2) · C++17 VERIFIER\n";
    std::cout << "Zero-Recursion TC^0 Threshold Mixed-Radix Dirty-Tape Evaluator\n";
    std::cout << "====================================================================\n\n";

    run_suite1_formula_compilation();

    std::mt19937_64 rng(41042ULL);

    std::cout << "====================================================================\n";
    std::cout << "SUITE 2: Full-Rank Independent-Threshold TreeEval (P=6, h=1,2, b=4..32)\n";
    std::cout << "  Certified rank(A0)=b, signed sums, ties, OOR thresholds (Mode 1 & 2)\n";
    std::cout << "====================================================================\n";
    // Mode 1 (Astra Legal-Bank Layout, ALL slots & signs)
    run_mode1_test("Mode1 Legal (P=6, slot=0, +1)", 1, 4, 2, {2, 3}, 0, +1, rng);
    run_mode1_test("Mode1 Legal (P=6, slot=1, -1)", 1, 4, 2, {2, 3}, 1, -1, rng);
    run_mode1_test("Mode1 Legal (P=6, slot=1, +1)", 2, 4, 2, {2, 3}, 1, +1, rng);
    // Mode 2 (Fused ag/40 + Astra + Wilson Pure Dirty Bit-Tapes {0,1}^{6b+3M}!)
    run_mode2_test("Mode2 Dirty (P=6, rand dirty)", 1, 4, 2, {2, 3}, 1, false, rng);
    run_mode2_test("Mode2 Dirty (P=6, WORST Z=2^M-1)", 2, 4, 2, {2, 3}, 1, true, rng);
    run_mode2_test("Mode2 Dirty (P=6, WORST Z=2^M-1)", 2, 8, 2, {2, 3}, 1, true, rng);
    run_mode2_test("Mode2 Dirty (P=6, WORST Z=2^M-1)", 1, 16, 2, {2, 3}, 1, true, rng);
    run_mode2_test("Mode2 Dirty (P=6, WORST Z=2^M-1)", 1, 32, 2, {2, 3}, 1, true, rng);
    std::cout << "\n";

    std::cout << "====================================================================\n";
    std::cout << "SUITE 3: REAL 2-Round 3-to-2 CSA + Fused Carry-Out Threshold TreeEval\n";
    std::cout << "  (P=30, sums in [-14, 14], full-rank A0, ties & OOR, Mode 1 & Mode 2!)\n";
    std::cout << "====================================================================\n";
    run_mode1_test("Mode1 CSA+CarryOut (P=30, sl=0)", 1, 4, 14, {2, 3, 5}, 0, +1, rng);
    run_mode2_test("Mode2 CSA Dirty (P=30, rand)", 1, 4, 14, {2, 3, 5}, 1, false, rng);
    run_mode2_test("Mode2 CSA Dirty (P=30, Z=2^M-1)", 1, 4, 14, {2, 3, 5}, 1, true, rng);
    run_mode2_test("Mode2 CSA Dirty (P=30, Z=2^M-1)", 1, 8, 14, {2, 3, 5}, 1, true, rng);
    run_mode2_test("Mode2 CSA Dirty (P=30, Z=2^M-1)", 1, 16, 14, {2, 3, 5}, 1, true, rng);
    run_mode2_test("Mode2 CSA Dirty (P=30, Z=2^M-1)", 1, 32, 14, {2, 3, 5}, 1, true, rng);
    std::cout << "\n";

    std::cout << "====================================================================\n";
    std::cout << "SUITE 4: Depth-2 Linear-Width TC^0 Composition (2 Threshold Layers!)\n";
    std::cout << "  ZERO Extra Banks (Reuses EXACT SAME 6b+3M Dirty Bit-Tapes!)\n";
    std::cout << "====================================================================\n";
    run_mode2_test("Mode2 Depth-2 TC^0 (Z=2^M-1!)", 1, 4, 2, {2, 3}, 2, true, rng);
    run_mode2_test("Mode2 Depth-2 TC^0 (Z=2^M-1!)", 1, 8, 2, {2, 3}, 2, true, rng);
    std::cout << "\n";

    auto t_end = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t_end - t_start).count();
    std::cout << "====================================================================\n";
    std::cout << "ALL 4 SUITES PASSED 100% BIT-EXACT WITH 100% DIRTY-TAPE RESTORATION!\n";
    std::cout << "Total runtime: " << std::fixed << std::setprecision(3) << sec << " s\n";
    std::cout << "====================================================================\n";
    return 0;
}
