// mixed_radix_crt_treeeval.cpp
// Wave B1 (ag/40, Track 40B, Theorem N40-1):
// Strict Bit-Packed, Explicit-Stack (ZERO C++ Function Recursion), Zero-Heap-in-Loop C++17 Verifier
// for Global b-Coordinate Mixed-Radix Folding + 1-Bit Complement-Flip Dirty-Tape CRT TreeEval
// in O((b + h) log log b) Bits on 100% Arbitrary Dirty Power-of-Two Bit-Tapes {0, 1}^{6b + 3M}!
//
// Compile & run (delete binary immediately):
//   g++ -O3 -std=c++17 -Wall -Wextra -Werror mixed_radix_crt_treeeval.cpp -o /tmp/ag40_crt && /tmp/ag40_crt && rm -f /tmp/ag40_crt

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
    int k = 0;
    int p = 1;
    while (p < n) {
        p <<= 1;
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

    void set_zero() {
        std::fill(limbs.begin(), limbs.end(), 0U);
    }

    void set_all_ones() {
        std::fill(limbs.begin(), limbs.end(), 0xFFFFFFFFU);
        limbs[nlimbs - 1] &= top_mask;
    }

    void randomize(std::mt19937_64& rng) {
        for (int i = 0; i < nlimbs; ++i) {
            limbs[i] = static_cast<uint32_t>(rng());
        }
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

    // Bitwise complement nu(Z) = (2^M - 1) - Z (exact involution on {0, 1}^M!)
    void bit_not() {
        for (int i = 0; i < nlimbs; ++i) limbs[i] = ~limbs[i];
        limbs[nlimbs - 1] &= top_mask;
    }

    // Unsigned comparison: (*this) >= other
    bool ge(const BigTape& other) const {
        assert(nlimbs == other.nlimbs);
        for (int i = nlimbs - 1; i >= 0; --i) {
            if (limbs[i] != other.limbs[i]) return limbs[i] > other.limbs[i];
        }
        return true;
    }

    bool get_bit(int pos) const {
        return ((limbs[pos >> 5] >> (pos & 31)) & 1U) != 0U;
    }

    void set_bit(int pos) {
        limbs[pos >> 5] |= (1U << (pos & 31));
    }

    // General multi-limb base-q short-division unpack: Z = qhi * q^b + sum_{l=0}^{b-1} digits[l] * q^l
    void unpack_base_q_multi(int q, int b, uint16_t* out_digits, BigTape& out_qhi) const {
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

    // General multi-limb base-q pack: (*this) = qhi * q^b + sum_{l=0}^{b-1} digits[l] * q^l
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

    // Fast dispatch: identical bit-for-bit to multi-limb, using 64-bit register when M <= 64
    void unpack_base_q(int q, int b, uint16_t* out_digits, BigTape& out_qhi) const {
        if (M <= 64) {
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

    // Fast base-4 (p=2) low 2b-bit extraction / write (zero remainder since 4^b | 2^M!)
    void unpack_base4_low(int b, uint16_t* out_digits) const {
        for (int ell = 0; ell < b; ++ell) {
            int bit_pos = 2 * ell;
            out_digits[ell] = static_cast<uint16_t>((limbs[bit_pos >> 5] >> (bit_pos & 31)) & 3U);
        }
    }

    void pack_base4_low(int b, const uint16_t* digits) {
        for (int ell = 0; ell < b; ++ell) {
            int bit_pos = 2 * ell;
            int w = bit_pos >> 5;
            int off = bit_pos & 31;
            limbs[w] = (limbs[w] & ~(3U << off)) | (static_cast<uint32_t>(digits[ell] & 3U) << off);
        }
    }
};

// Exact multi-precision precomputation of B_good(s) = floor(2^M / q^b) * q^b (for odd q = p^2).
// Uses M+2 bit unsigned arithmetic once during init() (outside eval loop!).
static BigTape compute_B_good(int M, int q, int b) {
    int W = (M + 2 + 31) / 32;
    auto mul_small = [&](std::vector<uint32_t>& a, uint32_t k) {
        uint64_t carry = 0;
        for (int i = 0; i < W; ++i) {
            uint64_t cur = static_cast<uint64_t>(a[i]) * k + carry;
            a[i] = static_cast<uint32_t>(cur & 0xFFFFFFFFULL);
            carry = cur >> 32;
        }
        assert(carry == 0);
    };
    auto ge_vec = [&](const std::vector<uint32_t>& a, const std::vector<uint32_t>& bv) -> bool {
        for (int i = W - 1; i >= 0; --i) {
            if (a[i] != bv[i]) return a[i] > bv[i];
        }
        return true;
    };
    auto sub_vec = [&](std::vector<uint32_t>& a, const std::vector<uint32_t>& bv) {
        int64_t borrow = 0;
        for (int i = 0; i < W; ++i) {
            int64_t cur = static_cast<int64_t>(a[i]) - static_cast<int64_t>(bv[i]) - borrow;
            if (cur < 0) {
                cur += (1LL << 32);
                borrow = 1;
            } else {
                borrow = 0;
            }
            a[i] = static_cast<uint32_t>(cur);
        }
        assert(borrow == 0);
    };
    auto shl1 = [&](std::vector<uint32_t>& a) {
        uint32_t carry = 0;
        for (int i = 0; i < W; ++i) {
            uint32_t next_c = a[i] >> 31;
            a[i] = (a[i] << 1) | carry;
            carry = next_c;
        }
        assert(carry == 0);
    };

    // D = q^b
    std::vector<uint32_t> D(W, 0U);
    D[0] = 1U;
    for (int i = 0; i < b; ++i) mul_small(D, static_cast<uint32_t>(q));

    // Verify 2 * D <= 2^M (i.e., D <= 2^{M-1})
    std::vector<uint32_t> half_pow2(W, 0U);
    half_pow2[(M - 1) >> 5] = (1U << ((M - 1) & 31));
    assert(ge_vec(half_pow2, D));

    // Binary long division: 2^M = Q * D + R
    std::vector<uint32_t> R(W, 0U);
    for (int bit = M; bit >= 0; --bit) {
        shl1(R);
        if (bit == M) R[0] |= 1U;
        if (ge_vec(R, D)) {
            sub_vec(R, D);
        }
    }
    // B_good = 2^M - R!
    std::vector<uint32_t> pow2M(W, 0U);
    pow2M[M >> 5] = (1U << (M & 31));
    sub_vec(pow2M, R);

    // For odd q (where q^b does not divide 2^M), R > 0 so B_good < 2^M (fits strictly in M bits!).
    bool r_nonzero = false;
    for (uint32_t x : R) if (x != 0) r_nonzero = true;
    assert(r_nonzero); // Must only be called for odd q!
    assert(ge_vec(pow2M, half_pow2)); // B_good >= 2^{M-1}!

    BigTape res;
    res.init(M);
    for (int i = 0; i < res.nlimbs; ++i) res.limbs[i] = pow2M[i];
    assert((res.limbs[res.nlimbs - 1] & ~res.top_mask) == 0);
    return res;
}

// ============================================================================
// 2. Finite Fields F_{p^2} + Telescoping Tables + Theorem N38-4 L=2 Converters
// ============================================================================
struct QuadField {
    int p = 0;
    int q = 0;
    int nonres = 0;
    std::vector<uint16_t> add_tbl, mul_tbl, neg_tbl, inv_tbl;

    // Homogeneous degree-2 Telescoping over F_4 (points {0, 1, omega})
    uint16_t hom2_gamma[3] = {0, 0, 0};
    uint16_t hom2_beta[3] = {0, 0, 0};
    uint16_t hom2_final_scale = 0;

    // Non-homogeneous degree Delta = p - 1 Fermat Telescoping over F_{p^2}
    std::vector<uint16_t> nh_gamma;
    std::vector<uint16_t> nh_beta;
    std::vector<uint16_t> nh_inv_nu;
    uint16_t nh_final_scale = 0;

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
        assert(q >= 4 && q <= 1024);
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
                    lo = (a * c + bv * d) % 2;
                    hi = (a * d + bv * c + bv * d) % 2;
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

        // Homogeneous degree-2 Telescoping: s = {0, 1, 2} (in F_4, 2 = omega!)
        const uint16_t hs[3] = {0, 1, 2};
        uint16_t raw_b[3] = {0, 0, 0};
        for (int i = 0; i < 3; ++i) {
            uint16_t den = 1;
            for (int j = 0; j < 3; ++j) if (i != j) den = mul(den, sub(hs[i], hs[j]));
            raw_b[i] = inv(den);
        }
        uint16_t mu1 = inv(sub(hs[1], hs[0]));
        uint16_t mu2 = inv(sub(hs[2], hs[1]));
        hom2_gamma[0] = mu1;
        hom2_gamma[1] = mul(mu2, inv(mu1));
        hom2_gamma[2] = neg(inv(mul(mu2, hs[2])));
        hom2_beta[0] = raw_b[0];
        hom2_beta[1] = mul(raw_b[1], inv(mul(mu1, mu1)));
        hom2_beta[2] = mul(raw_b[2], inv(mul(mu2, mu2)));
        hom2_final_scale = neg(hs[2]);

        // Non-homogeneous degree Delta = p - 1 Telescoping over points 1..p in F_{p^2}^*
        int npts = p;
        nh_gamma.resize(npts + 1);
        nh_beta.resize(npts);
        nh_inv_nu.resize(npts);
        std::vector<uint16_t> pts(npts);
        for (int i = 0; i < npts; ++i) pts[i] = static_cast<uint16_t>(i + 1);
        for (int i = 0; i < npts; ++i) {
            uint16_t w = 1;
            for (int j = 0; j < npts; ++j) {
                if (i == j) continue;
                w = mul(w, mul(neg(pts[j]), inv(sub(pts[i], pts[j]))));
            }
            nh_beta[i] = w;
        }
        uint16_t prev_sinv = 0, prev_mu = 1, prev_nu = 0;
        for (int t = 0; t < npts; ++t) {
            uint16_t sinv = inv(pts[t]);
            uint16_t mu = inv(sub(sinv, prev_sinv));
            uint16_t g = mul(mu, inv(prev_mu));
            uint16_t nu = add(mul(g, prev_nu), 1);
            nh_gamma[t] = g;
            nh_inv_nu[t] = inv(nu);
            prev_sinv = sinv;
            prev_mu = mu;
            prev_nu = nu;
        }
        uint16_t g_rest = neg(inv(prev_nu));
        uint16_t mu_rest = mul(g_rest, prev_mu);
        nh_gamma[npts] = g_rest;
        nh_final_scale = inv(mu_rest);
    }
};

// Theorem N38-4 Case 1 (Dihedral D_{2*p}: F_4 -> F_{p^2}) and Case 2 (A_4-monodromy: F_{p^2} -> F_4)
struct BinaryPrimeConverters {
    int p = 0;
    int inv2_p = 0; // for Case 1 Dihedral D_{2*p}

    // Case 2 A_4-monodromy tables (Z_p x F_4 -> F_4)
    std::vector<std::array<uint8_t, 4>> c_fwd, c_inv, d_fwd, d_inv;

    void init(int odd_prime) {
        p = odd_prime;
        assert(p >= 3 && (p % 2 == 1));
        inv2_p = mod_inv(2, p);

        std::array<uint8_t, 4> ident = {0, 1, 2, 3};
        std::array<uint8_t, 4> cyc = {0, 2, 3, 1};     // (1 2 3)
        std::array<uint8_t, 4> cyc_inv = {0, 3, 1, 2}; // (1 3 2)
        auto inv4 = [](const std::array<uint8_t, 4>& perm) {
            std::array<uint8_t, 4> r{};
            for (int i = 0; i < 4; ++i) r[perm[i]] = static_cast<uint8_t>(i);
            return r;
        };
        c_fwd.assign(p, ident);
        c_fwd[1] = cyc;
        c_fwd[2] = cyc_inv;
        c_inv.resize(p);
        for (int a = 0; a < p; ++a) c_inv[a] = inv4(c_fwd[a]);

        std::vector<std::array<uint8_t, 4>> rho(p);
        for (int a = 0; a < p; ++a) {
            for (int x = 0; x < 4; ++x) rho[a][x] = static_cast<uint8_t>(x ^ 1);
        }
        for (int b_idx : {1, 2, 3 % p}) {
            for (int x = 0; x < 4; ++x) rho[b_idx][x] = static_cast<uint8_t>(cyc_inv[x] ^ 1);
        }
        d_fwd.assign(p, ident);
        auto cur = ident;
        int a = 0;
        for (int step = 0; step < p; ++step) {
            std::array<uint8_t, 4> nxt{};
            for (int y = 0; y < 4; ++y) nxt[y] = rho[a][cur[y]];
            int a_nxt = (a - 1 + p) % p;
            if (step < p - 1) d_fwd[a_nxt] = nxt;
            else assert(a_nxt == 0 && nxt == ident);
            cur = nxt;
            a = a_nxt;
        }
        d_inv.resize(p);
        for (int k = 0; k < p; ++k) d_inv[k] = inv4(d_fwd[k]);
    }

    // --- Case 1 (Dihedral D_{2p}): lift bit-0 of h in F_4 into x in F_{p^2} ---
    uint16_t dih_W1(uint8_t h_f4, uint16_t x) const {
        int a0 = h_f4 & 1;
        int x0 = x % p, x1 = x / p;
        int nx0 = (a0 == 0) ? x0 : ((p - x0) % p);
        return static_cast<uint16_t>(nx0 + p * x1);
    }
    uint16_t dih_W1_inv(uint8_t h_f4, uint16_t x) const { return dih_W1(h_f4, x); }
    uint16_t dih_W2(uint8_t h_f4, uint16_t x) const {
        int a0 = h_f4 & 1;
        int x0 = x % p, x1 = x / p;
        int y = (x0 - inv2_p + p) % p;
        int ny = (a0 == 0) ? y : ((p - y) % p);
        return static_cast<uint16_t>(ny + p * x1);
    }
    uint16_t dih_W2_inv(uint8_t h_f4, uint16_t x) const {
        int a0 = h_f4 & 1;
        int x0 = x % p, x1 = x / p;
        int y = (a0 == 0) ? x0 : ((p - x0) % p);
        int nx0 = (y + inv2_p) % p;
        return static_cast<uint16_t>(nx0 + p * x1);
    }
    // Negate only the F_p coordinate x0 of x = x0 + p * x1 (exact involution for -X_child lift!)
    uint16_t neg_lo(uint16_t x) const {
        int x0 = x % p, x1 = x / p;
        return static_cast<uint16_t>(((p - x0) % p) + p * x1);
    }

    // --- Case 2 (A_4-monodromy): lift +Y in F_{p^2} into h in F_4 ---
    uint8_t a4_W1(uint16_t a, uint8_t x_f4) const { return c_inv[a % p][x_f4]; }
    uint8_t a4_W1_inv(uint16_t a, uint8_t x_f4) const { return c_fwd[a % p][x_f4]; }
    uint8_t a4_W2(uint16_t a, uint8_t x_f4) const { return d_inv[a % p][x_f4]; }
    uint8_t a4_W2_inv(uint16_t a, uint8_t x_f4) const { return d_fwd[a % p][x_f4]; }
};

// Balanced Binary Product Tree over prime leaves (supports 1 or 2 linear equalities ANDed together!)
struct ProdNode {
    int l_start = 0, l_end = 0; // index into leaf specs [0..total_leaves)
    int left = -1, right = -1;
    bool is_leaf() const { return l_end - l_start == 1; }
};

static int build_prod_tree(int l, int r, std::vector<ProdNode>& nodes) {
    const int root = static_cast<int>(nodes.size());
    nodes.push_back({l, r, -1, -1});
    for (int i = root; i < static_cast<int>(nodes.size()); ++i) {
        const int a = nodes[i].l_start, b_end = nodes[i].l_end;
        if (b_end - a <= 1) continue;
        const int m = a + (b_end - a) / 2;
        const int left = static_cast<int>(nodes.size());
        nodes[i].left = left;
        nodes[i].right = left + 1;
        nodes.push_back({a, m, -1, -1});
        nodes.push_back({m, b_end, -1, -1});
    }
    return root;
}

// ============================================================================
// 3. ZERO-RECURSION Global b-Coordinate Mixed-Radix Dirty-Tape CRT TreeEval!
//    Total Dirty Bit-Tapes = ONLY 6b + 3M bits = O(b log log b) on {0, 1}^{6b+3M}!
//    BitStack Width = 9 + 3*ceil(log2 L) + ceil(log2(ceil(log2 L)+1)) + ceil(log2(p_r+1)) = O(log log b)!
// ============================================================================
struct MixedRadixCRTEvaluator {
    int h = 0;
    int b = 0;
    int M_range = 0;
    int M_bits = 0;          // M = ceil(2*b*log2(p_r)) + 1 = O(b log log b)
    bool is_prefix_mode = true;
    int n_clauses = 1;       // 1 = single linear equality; 2 = AND of two linear equalities (O(1)-depth Boolean combo!)

    std::vector<int> primes;
    std::vector<QuadField> fields;
    std::vector<BinaryPrimeConverters> conv; // valid for primes[s] > 2
    int r = 0;
    int total_leaves = 0;                    // r * n_clauses
    int max_p = 0;
    std::vector<ProdNode> ptree;
    int ptree_depth = 0;

    // 100% POWER-OF-TWO DIRTY BIT-TAPES {0, 1}^{6b + 3M}:
    //   - ONLY THREE F_4^b interface banks (6b bits)
    //   - ONLY THREE global M-bit dirty tapes (3M bits)
    std::array<std::vector<uint8_t>, 3> ibank; // values in {0, 1, 2, 3} = F_4
    BigTape leaf_tape, sum_tape, aux_tape;

    // Global shared clean scratch (reused across all levels, zeroed after each local step, NEVER on BitStack!)
    std::vector<uint16_t> scr_v1, scr_v2;
    BigTape scr_q1, scr_q2;

    // Per-node linear system data (clause c in {0, n_clauses-1})
    std::vector<std::array<std::vector<int>, 2>> targets;
    std::vector<std::array<std::vector<int>, 2>> mat_A0, mat_A1;
    std::vector<std::vector<uint8_t>> leaf_vals;

    BitStack stk;
    int w_plen = 0, w_step = 0;
    uint64_t eval_calls = 0;
    uint64_t flip_activations = 0;

    void init(int h_in, int b_in, int M_in, bool prefix_mode, int clauses_in, std::mt19937_64& rng) {
        h = h_in;
        b = b_in;
        M_range = M_in;
        is_prefix_mode = prefix_mode;
        n_clauses = clauses_in;
        assert(n_clauses == 1 || n_clauses == 2);

        // Pick smallest primes with prod p_s > 2 * M_range
        primes.clear();
        long long prod = 1;
        for (int cand = 2; prod <= 2LL * M_range; ++cand) {
            bool is_p = true;
            for (int d = 2; d * d <= cand; ++d) {
                if (cand % d == 0) {
                    is_p = false;
                    break;
                }
            }
            if (is_p) {
                primes.push_back(cand);
                prod *= cand;
            }
        }
        r = static_cast<int>(primes.size());
        max_p = primes.back();
        total_leaves = r * n_clauses;

        // Exact M = ceil(2 * b * log2(p_r)) + 1 (verified via exact big-int 2*q_r^b <= 2^M!)
        M_bits = static_cast<int>(std::ceil(2.0 * static_cast<double>(b) * std::log2(static_cast<double>(max_p)))) + 1;
        // Guard against floating-point rounding edge cases: verify 2 * (max_p^2)^b <= 2^M_bits exactly!
        while (true) {
            // Check using exact log via binary length of (max_p^2)^b
            int W = (M_bits + 64) / 32 + 2;
            std::vector<uint32_t> D(W, 0U);
            D[0] = 1U;
            uint32_t qr = static_cast<uint32_t>(max_p * max_p);
            for (int i = 0; i < b; ++i) {
                uint64_t carry = 0;
                for (int j = 0; j < W; ++j) {
                    uint64_t cur = static_cast<uint64_t>(D[j]) * qr + carry;
                    D[j] = static_cast<uint32_t>(cur & 0xFFFFFFFFULL);
                    carry = cur >> 32;
                }
                assert(carry == 0);
            }
            int highest_bit = -1;
            for (int j = W - 1; j >= 0; --j) {
                if (D[j] != 0) {
                    highest_bit = j * 32 + (31 - __builtin_clz(D[j]));
                    break;
                }
            }
            // Need D <= 2^{M_bits - 1}, i.e. either highest_bit < M_bits - 1 or D == 2^{M_bits - 1}
            if (highest_bit < M_bits - 1) break;
            ++M_bits;
        }

        fields.resize(r);
        conv.resize(r);
        for (int s = 0; s < r; ++s) {
            fields[s].init(primes[s]);
            if (primes[s] > 2) {
                conv[s].init(primes[s]);
            }
        }

        ptree.clear();
        build_prod_tree(0, total_leaves, ptree);
        ptree_depth = ceil_log2(total_leaves);

        w_plen = ceil_log2(ptree_depth + 1);
        w_step = ceil_log2(max_p + 1);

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

        int max_frame = frame_width_bits();
        stk.reserve_bits(static_cast<size_t>(h + 2) * static_cast<size_t>(max_frame + 4));
    }

    int frame_width_bits() const {
        // cur_dst(2) + 3*ptree_depth + p_len(w_plen) + conv_call(1) + 3 flips(3) + f_step(w_step) + f_sub(3)
        return 9 + 3 * ptree_depth + w_plen + w_step;
    }

    size_t total_dirty_bank_bits() const {
        return 6 * static_cast<size_t>(b) + 3 * static_cast<size_t>(M_bits);
    }

    size_t ag38_bank_bits() const {
        size_t per_vec = 0;
        for (int s = 0; s < r; ++s) per_vec += static_cast<size_t>(ceil_log2(fields[s].q));
        return 3 * static_cast<size_t>(b) * per_vec;
    }

    // Apply sum_vec (+= or -=) A_{side} * src_vec in F_{p_s^2}^b (for clause c_idx)
    void add_lin_vec(int v, int s, int c_idx, int side, const uint16_t* src, uint16_t* dst, bool sub_flag) const {
        const auto& F = fields[s];
        if (is_prefix_mode) {
            uint16_t run = 0;
            for (int i = 0; i < b; ++i) {
                // In prefix mode with 2 clauses: clause 0 = prefix sum, clause 1 = suffix sum!
                int idx = (c_idx == 0) ? i : (b - 1 - i);
                run = F.add(run, src[idx]);
                dst[idx] = sub_flag ? F.sub(dst[idx], run) : F.add(dst[idx], run);
            }
        } else {
            const auto& mat = (side == 0) ? mat_A0[v][c_idx] : mat_A1[v][c_idx];
            int p = F.p;
            for (int row = 0; row < b; ++row) {
                uint16_t acc = 0;
                const int* rptr = &mat[static_cast<size_t>(row) * b];
                for (int col = 0; col < b; ++col) {
                    int c = rptr[col] % p;
                    if (c < 0) c += p;
                    if (c != 0) acc = F.add(acc, F.mul(static_cast<uint16_t>(c), src[col]));
                }
                dst[row] = sub_flag ? F.sub(dst[row], acc) : F.add(dst[row], acc);
            }
        }
    }

    // Atomic helpers on global M-bit dirty tapes (all zeroing logical clean scratch after use!)
    void reset_arithmetic_scratch() {
        std::fill(scr_v1.begin(), scr_v1.end(), 0);
        std::fill(scr_v2.begin(), scr_v2.end(), 0);
        scr_q1.set_zero();
        scr_q2.set_zero();
    }

    bool scratch_is_zero() const {
        for (uint16_t v : scr_v1) if (v != 0) return false;
        for (uint16_t v : scr_v2) if (v != 0) return false;
        for (uint32_t w : scr_q1.limbs) if (w != 0) return false;
        for (uint32_t w : scr_q2.limbs) if (w != 0) return false;
        return true;
    }

    void scale_sum_tape(int s, uint16_t factor) {
        const auto& F = fields[s];
        if (F.p == 2) {
            sum_tape.unpack_base4_low(b, scr_v1.data());
            for (int i = 0; i < b; ++i) scr_v1[i] = F.mul(factor, scr_v1[i]);
            sum_tape.pack_base4_low(b, scr_v1.data());
        } else {
            sum_tape.unpack_base_q(F.q, b, scr_v1.data(), scr_q1);
            for (int i = 0; i < b; ++i) scr_v1[i] = F.mul(factor, scr_v1[i]);
            sum_tape.pack_base_q(F.q, b, scr_v1.data(), scr_q1);
        }
        reset_arithmetic_scratch();
    }

    void sum_lin_from_aux_odd(int v, int s, int c_idx, int side, bool sub_flag) {
        const auto& F = fields[s];
        sum_tape.unpack_base_q(F.q, b, scr_v1.data(), scr_q1);
        aux_tape.unpack_base_q(F.q, b, scr_v2.data(), scr_q2);
        add_lin_vec(v, s, c_idx, side, scr_v2.data(), scr_v1.data(), sub_flag);
        sum_tape.pack_base_q(F.q, b, scr_v1.data(), scr_q1);
        reset_arithmetic_scratch();
    }

    void sum_lin_from_ibank_p2(int v, int c_idx, int side, int child_aux) {
        sum_tape.unpack_base4_low(b, scr_v1.data());
        for (int i = 0; i < b; ++i) scr_v2[i] = ibank[child_aux][i];
        add_lin_vec(v, 0, c_idx, side, scr_v2.data(), scr_v1.data(), false); // char 2: add == sub!
        sum_tape.pack_base4_low(b, scr_v1.data());
        reset_arithmetic_scratch();
    }

    void apply_dih_on_aux(int s, int child_aux, int op) {
        // op: 0 = W1, 1 = W2 o W1_inv, 2 = W2_inv, 3 = W2_inv then neg_lo, 4 = neg_lo then W1
        const auto& F = fields[s];
        const auto& C = conv[s];
        const auto& hb = ibank[child_aux];
        aux_tape.unpack_base_q(F.q, b, scr_v2.data(), scr_q2);
        for (int i = 0; i < b; ++i) {
            uint16_t x = scr_v2[i];
            if (op == 0) x = C.dih_W1(hb[i], x);
            else if (op == 1) x = C.dih_W2(hb[i], C.dih_W1_inv(hb[i], x));
            else if (op == 2) x = C.dih_W2_inv(hb[i], x);
            else if (op == 3) x = C.neg_lo(C.dih_W2_inv(hb[i], x));
            else if (op == 4) x = C.dih_W1(hb[i], C.neg_lo(x));
            scr_v2[i] = x;
        }
        aux_tape.pack_base_q(F.q, b, scr_v2.data(), scr_q2);
        reset_arithmetic_scratch();
    }

    void apply_a4_on_ibank(int s, int leaf_dst, int op) {
        // op: 0 = W1, 1 = W2 o W1_inv, 2 = W2_inv
        const auto& F = fields[s];
        const auto& C = conv[s];
        leaf_tape.unpack_base_q(F.q, b, scr_v1.data(), scr_q1);
        auto& dst = ibank[leaf_dst];
        for (int i = 0; i < b; ++i) {
            if (op == 0) dst[i] = C.a4_W1(scr_v1[i], dst[i]);
            else if (op == 1) dst[i] = C.a4_W2(scr_v1[i], C.a4_W1_inv(scr_v1[i], dst[i]));
            else if (op == 2) dst[i] = C.a4_W2_inv(scr_v1[i], dst[i]);
        }
        reset_arithmetic_scratch();
    }

    void accum_fermat_p2(int v, int c_idx, int leaf_dst, int f_step) {
        const auto& F = fields[0];
        uint16_t coeff = F.nh_beta[f_step];
        uint16_t inv_nu = F.nh_inv_nu[f_step];
        sum_tape.unpack_base4_low(b, scr_v1.data());
        const auto& tv = targets[v][c_idx];
        auto& dst = ibank[leaf_dst];
        for (int i = 0; i < b; ++i) {
            if (tv[i] < -M_range || tv[i] > M_range) continue;
            int tm = tv[i] & 1;
            uint16_t diff = F.sub(F.mul(inv_nu, scr_v1[i]), static_cast<uint16_t>(tm));
            uint16_t ind = F.sub(1, F.pow_elem(diff, 1)); // p - 1 == 1!
            dst[i] = static_cast<uint8_t>(F.add(dst[i], F.mul(coeff, ind)));
        }
        reset_arithmetic_scratch();
    }

    void accum_fermat_odd(int v, int s, int c_idx, int f_step, int call_sgn) {
        const auto& F = fields[s];
        uint16_t coeff = (call_sgn == 1) ? F.nh_beta[f_step] : F.neg(F.nh_beta[f_step]);
        uint16_t inv_nu = F.nh_inv_nu[f_step];
        sum_tape.unpack_base_q(F.q, b, scr_v1.data(), scr_q1);
        leaf_tape.unpack_base_q(F.q, b, scr_v2.data(), scr_q2);
        const auto& tv = targets[v][c_idx];
        for (int i = 0; i < b; ++i) {
            if (tv[i] < -M_range || tv[i] > M_range) continue;
            int tm = tv[i] % F.p;
            if (tm < 0) tm += F.p;
            uint16_t diff = F.sub(F.mul(inv_nu, scr_v1[i]), static_cast<uint16_t>(tm));
            uint16_t ind = F.sub(1, F.pow_elem(diff, F.p - 1));
            scr_v2[i] = F.add(scr_v2[i], F.mul(coeff, ind));
        }
        leaf_tape.pack_base_q(F.q, b, scr_v2.data(), scr_q2);
        reset_arithmetic_scratch();
    }

    // EXPLICIT-STACK (ZERO RECURSION!) Mixed-Radix Dirty-Tape CRT Evaluator!
    // Adds +X_root into ibank[root_dst] (mod 2, bit-0 of F_4) and restores EVERY OTHER
    // bit of ibank[0..2], leaf_tape, sum_tape, aux_tape 100% identically!
    void evaluate_root(int root_dst) {
        stk.reset();
        eval_calls = 0;
        flip_activations = 0;

        int cur_v = 1;
        int cur_level = 0;
        int cur_dst = root_dst;

        int p_len = 0;
        std::array<int, 16> p_step{};
        std::array<int, 16> p_side{};
        int conv_call = 0;
        int leaf_flip = 0, sum_flip = 0, aux_flip = 0;
        int f_step = 0;
        int f_sub = 0;
        bool returning_from_child = false;

        auto push_frame = [&]() {
            stk.push(static_cast<uint64_t>(cur_dst), 2);
            for (int k = 0; k < p_len; ++k) {
                stk.push(static_cast<uint64_t>(p_step[k] - 1), 2);
                stk.push(static_cast<uint64_t>(p_side[k]), 1);
            }
            stk.push(static_cast<uint64_t>(p_len), w_plen);
            stk.push(static_cast<uint64_t>(conv_call), 1);
            stk.push(static_cast<uint64_t>(leaf_flip), 1);
            stk.push(static_cast<uint64_t>(sum_flip), 1);
            stk.push(static_cast<uint64_t>(aux_flip), 1);
            stk.push(static_cast<uint64_t>(f_step), w_step);
            stk.push(static_cast<uint64_t>(f_sub), 3);
        };

        auto pop_frame = [&]() {
            f_sub = static_cast<int>(stk.pop(3));
            f_step = static_cast<int>(stk.pop(w_step));
            aux_flip = static_cast<int>(stk.pop(1));
            sum_flip = static_cast<int>(stk.pop(1));
            leaf_flip = static_cast<int>(stk.pop(1));
            conv_call = static_cast<int>(stk.pop(1));
            p_len = static_cast<int>(stk.pop(w_plen));
            for (int k = p_len - 1; k >= 0; --k) {
                p_side[k] = static_cast<int>(stk.pop(1));
                p_step[k] = static_cast<int>(stk.pop(2)) + 1;
            }
            cur_dst = static_cast<int>(stk.pop(2));
        };

        auto get_pnode_context = [&](int depth, int& nid, int& dst) {
            nid = 0;
            dst = cur_dst;
            for (int k = 0; k < depth; ++k) {
                dst = (dst + 1 + p_side[k]) % 3;
                nid = (p_side[k] == 0) ? ptree[nid].left : ptree[nid].right;
            }
        };

        auto get_leaf_context = [&](int& s, int& c_idx, int& leaf_dst) {
            int nid = 0, dst = 0;
            get_pnode_context(p_len, nid, dst);
            assert(ptree[nid].is_leaf());
            int lid = ptree[nid].l_start;
            s = lid % r;
            c_idx = lid / r;
            leaf_dst = dst;
        };

        auto launch_child = [&](int side, int child_aux) {
            push_frame();
            cur_v = (cur_v << 1) | side;
            cur_dst = child_aux;
            ++cur_level;
            returning_from_child = false;
        };

        auto start_fermat_step = [&](int s, int c_idx, int child_aux) {
            const auto& Fs = fields[s];
            f_sub = 0;
            scale_sum_tape(s, Fs.nh_gamma[f_step]);
            if (Fs.p == 2) {
                sum_lin_from_ibank_p2(cur_v, c_idx, 0, child_aux);
            } else {
                sum_lin_from_aux_odd(cur_v, s, c_idx, 0, true);
                apply_dih_on_aux(s, child_aux, 0); // W1
            }
            launch_child(0, child_aux);
        };

        auto descend_to_leaf_and_launch = [&](int start_depth) {
            int nid = 0, dst = 0;
            get_pnode_context(start_depth, nid, dst);
            int depth = start_depth;
            const auto& F4 = fields[0];
            while (!ptree[nid].is_leaf()) {
                int a_bk = (dst + 1) % 3;
                int c_bk = (dst + 2) % 3;
                // Step 0 of homogeneous degree-2 Telescoping in F_4^b!
                uint16_t coeff = F4.hom2_beta[0];
                for (int i = 0; i < b; ++i) {
                    uint16_t prod = F4.mul(ibank[a_bk][i], ibank[c_bk][i]);
                    ibank[dst][i] = static_cast<uint8_t>(F4.add(ibank[dst][i], F4.mul(coeff, prod)));
                }
                uint16_t g0 = F4.hom2_gamma[0];
                for (int i = 0; i < b; ++i) {
                    ibank[a_bk][i] = static_cast<uint8_t>(F4.mul(g0, ibank[a_bk][i]));
                    ibank[c_bk][i] = static_cast<uint8_t>(F4.mul(g0, ibank[c_bk][i]));
                }
                p_step[depth] = 1;
                p_side[depth] = 0;
                dst = a_bk;
                nid = ptree[nid].left;
                ++depth;
            }
            p_len = depth;
            int lid = ptree[nid].l_start;
            int s = lid % r;
            int c_idx = lid / r;
            int child_aux = (dst + 1) % 3;

            conv_call = 0;
            leaf_flip = 0;
            sum_flip = 0;
            aux_flip = 0;

            if (primes[s] > 2) {
                // High-bit (MSB) 1-bit complement folding (Astra fold.diff):
                // Complement the upper half (< 2^{M-1} lies strictly inside complete q_s^b-blocks).
                // Retain the entry flag until original digits & quotient are restored!
                if (leaf_tape.get_bit(M_bits - 1)) {
                    leaf_tape.bit_not();
                    leaf_flip = 1;
                    ++flip_activations;
                }
                if (sum_tape.get_bit(M_bits - 1)) {
                    sum_tape.bit_not();
                    sum_flip = 1;
                    ++flip_activations;
                }
                if (aux_tape.get_bit(M_bits - 1)) {
                    aux_tape.bit_not();
                    aux_flip = 1;
                    ++flip_activations;
                }
                // Apply Case 2 A_4-monodromy W1 to ibank[dst] conditioned on leaf_tape!
                apply_a4_on_ibank(s, dst, 0);
            }

            f_step = 0;
            start_fermat_step(s, c_idx, child_aux);
        };

        while (true) {
            if (!returning_from_child) {
                ++eval_calls;
                if (cur_level == h) {
                    // Leaf node: XOR leaf_vals[cur_v] into bit-0 of ibank[cur_dst] (in F_4^b)
                    const auto& lv = leaf_vals[cur_v];
                    auto& dst = ibank[cur_dst];
                    for (int i = 0; i < b; ++i) dst[i] ^= lv[i];
                    if (cur_level == 0) break;
                    cur_v >>= 1;
                    --cur_level;
                    pop_frame();
                    returning_from_child = true;
                    continue;
                }
                descend_to_leaf_and_launch(0);
                continue;
            }

            // Returning from child call inside prime leaf s!
            int s = 0, c_idx = 0, leaf_dst = 0;
            get_leaf_context(s, c_idx, leaf_dst);
            int child_aux = (leaf_dst + 1) % 3;
            const auto& Fs = fields[s];

            if (Fs.p == 2) {
                // Direct char-2 Fermat step (4 child calls per step: f_sub = 0..3)
                if (f_sub == 0) {
                    sum_lin_from_ibank_p2(cur_v, c_idx, 0, child_aux);
                    f_sub = 1;
                    launch_child(0, child_aux);
                    continue;
                }
                if (f_sub == 1) {
                    sum_lin_from_ibank_p2(cur_v, c_idx, 1, child_aux);
                    f_sub = 2;
                    launch_child(1, child_aux);
                    continue;
                }
                if (f_sub == 2) {
                    sum_lin_from_ibank_p2(cur_v, c_idx, 1, child_aux);
                    f_sub = 3;
                    launch_child(1, child_aux);
                    continue;
                }
                // f_sub == 3: finished Fermat step f_step for p = 2!
                if (f_step < 2) {
                    accum_fermat_p2(cur_v, c_idx, leaf_dst, f_step);
                    ++f_step;
                    start_fermat_step(0, c_idx, child_aux);
                    continue;
                }
                // f_step == 2: final restore scale on sum_tape!
                scale_sum_tape(0, Fs.nh_final_scale);
            } else {
                // Odd prime p_s >= 3: Dihedral L=2 lift (8 child calls per step: f_sub = 0..7)
                if (f_sub == 0) {
                    apply_dih_on_aux(s, child_aux, 1); // W2 o W1_inv
                    f_sub = 1;
                    launch_child(0, child_aux);
                    continue;
                }
                if (f_sub == 1) {
                    apply_dih_on_aux(s, child_aux, 2); // W2_inv -> Aux now has w + X_{2v}!
                    sum_lin_from_aux_odd(cur_v, s, c_idx, 0, false); // Sum += A_0*(w + X_{2v})
                    apply_dih_on_aux(s, child_aux, 4); // neg_lo then W1 (to lift -X_{2v})
                    f_sub = 2;
                    launch_child(0, child_aux);
                    continue;
                }
                if (f_sub == 2) {
                    apply_dih_on_aux(s, child_aux, 1); // W2 o W1_inv
                    f_sub = 3;
                    launch_child(0, child_aux);
                    continue;
                }
                if (f_sub == 3) {
                    apply_dih_on_aux(s, child_aux, 3); // W2_inv then neg_lo -> Aux restored to w!
                    // Now launch side 1!
                    sum_lin_from_aux_odd(cur_v, s, c_idx, 1, true); // Sum -= A_1 * w
                    apply_dih_on_aux(s, child_aux, 0); // W1
                    f_sub = 4;
                    launch_child(1, child_aux);
                    continue;
                }
                if (f_sub == 4) {
                    apply_dih_on_aux(s, child_aux, 1); // W2 o W1_inv
                    f_sub = 5;
                    launch_child(1, child_aux);
                    continue;
                }
                if (f_sub == 5) {
                    apply_dih_on_aux(s, child_aux, 2); // W2_inv -> Aux has w + X_{2v+1}!
                    sum_lin_from_aux_odd(cur_v, s, c_idx, 1, false); // Sum += A_1*(w + X_{2v+1})
                    apply_dih_on_aux(s, child_aux, 4); // neg_lo then W1
                    f_sub = 6;
                    launch_child(1, child_aux);
                    continue;
                }
                if (f_sub == 6) {
                    apply_dih_on_aux(s, child_aux, 1); // W2 o W1_inv
                    f_sub = 7;
                    launch_child(1, child_aux);
                    continue;
                }
                // f_sub == 7: finished side 1!
                apply_dih_on_aux(s, child_aux, 3); // W2_inv then neg_lo -> Aux restored to w!

                if (f_step < Fs.p) {
                    int call_sgn = (conv_call == 0) ? 1 : -1;
                    accum_fermat_odd(cur_v, s, c_idx, f_step, call_sgn);
                    ++f_step;
                    start_fermat_step(s, c_idx, child_aux);
                    continue;
                }
                // f_step == Fs.p: final restore scale on sum_tape!
                scale_sum_tape(s, Fs.nh_final_scale);

                if (conv_call == 0) {
                    // Finished Call 1 (+Y_s into leaf_tape): apply A_4 W2 o W1_inv on ibank[leaf_dst]
                    apply_a4_on_ibank(s, leaf_dst, 1);
                    conv_call = 1;
                    f_step = 0;
                    start_fermat_step(s, c_idx, child_aux);
                    continue;
                }
                // Finished Call 2 (-Y_s into leaf_tape -> leaf_tape restored!): apply A_4 W2_inv!
                apply_a4_on_ibank(s, leaf_dst, 2);

                // Undo 1-Bit Complement Flips in reverse order!
                if (aux_flip) aux_tape.bit_not();
                if (sum_flip) sum_tape.bit_not();
                if (leaf_flip) leaf_tape.bit_not();
            }

            // Prime leaf is 100% DONE! Climb up the F_4^b CRT product tree!
            const auto& F4 = fields[0];
            bool relaunched = false;
            while (p_len > 0) {
                int depth = p_len - 1;
                int nid = 0, dst = 0;
                get_pnode_context(depth, nid, dst);
                int a_bk = (dst + 1) % 3;
                int c_bk = (dst + 2) % 3;

                if (p_side[depth] == 0) {
                    p_side[depth] = 1;
                    descend_to_leaf_and_launch(depth + 1);
                    relaunched = true;
                    break;
                }
                int st = p_step[depth];
                if (st == 1 || st == 2) {
                    uint16_t coeff = F4.hom2_beta[st];
                    for (int i = 0; i < b; ++i) {
                        uint16_t prod = F4.mul(ibank[a_bk][i], ibank[c_bk][i]);
                        ibank[dst][i] = static_cast<uint8_t>(F4.add(ibank[dst][i], F4.mul(coeff, prod)));
                    }
                    uint16_t gam = F4.hom2_gamma[st];
                    for (int i = 0; i < b; ++i) {
                        ibank[a_bk][i] = static_cast<uint8_t>(F4.mul(gam, ibank[a_bk][i]));
                        ibank[c_bk][i] = static_cast<uint8_t>(F4.mul(gam, ibank[c_bk][i]));
                    }
                    p_step[depth] = st + 1;
                    p_side[depth] = 0;
                    descend_to_leaf_and_launch(depth + 1);
                    relaunched = true;
                    break;
                }
                // st == 3: final restore scale on a_bk, c_bk!
                for (int i = 0; i < b; ++i) {
                    ibank[a_bk][i] = static_cast<uint8_t>(F4.mul(F4.hom2_final_scale, ibank[a_bk][i]));
                    ibank[c_bk][i] = static_cast<uint8_t>(F4.mul(F4.hom2_final_scale, ibank[c_bk][i]));
                }
                --p_len;
            }
            if (relaunched) continue;

            if (cur_level == 0) break;
            cur_v >>= 1;
            --cur_level;
            pop_frame();
            returning_from_child = true;
        }
        assert(stk.nbits == 0);
    }
};

// ============================================================================
// 4. Test Suites (Obstruction + Flip Lemma + Prefix-Sum + Dense LinSys + Combo)
// ============================================================================
void run_suite1_obstruction_and_flip_lemma() {
    std::cout << "====================================================================\n";
    std::cout << "SUITE 1 (THEOREM N40-1 PARTS 1 & 2): Per-Coordinate Transitive-Cycle\n";
    std::cout << "  Obstruction & Global b-Coordinate Mixed-Radix 1-Bit Flip Lemma\n";
    std::cout << "====================================================================\n";

    // Part 1: Verify exact Per-Coordinate Transitive-Cycle Obstruction on all odd primes 3..31
    std::vector<int> odd_primes = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31};
    for (int p : odd_primes) {
        BinaryPrimeConverters C;
        C.init(p);
        // Check that sigma_2 o sigma_1 = tau_p : x -> (x + 1) mod p on F_p has a SINGLE cycle of length p!
        // Specifically, verify on Z_2 x F_p that any subset S != empty invariant under sigma_1, sigma_2
        // has p | |S| (and on each fiber {a} x F_p, S in {empty, F_p}).
        std::vector<int> perm(p);
        for (int x = 0; x < p; ++x) {
            uint16_t cur = static_cast<uint16_t>(x);
            cur = C.dih_W1(0, cur);
            cur = C.dih_W1_inv(1, cur);
            cur = C.dih_W2(1, cur);
            cur = C.dih_W2_inv(0, cur);
            perm[x] = static_cast<int>(cur);
            assert(perm[x] == (x + 1) % p);
        }
        // Trace orbit of 0 under perm: must visit ALL p elements!
        int cur = 0, vis = 0;
        do {
            cur = perm[cur];
            ++vis;
        } while (cur != 0);
        assert(vis == p);
        // Also check 2^K mod p != 0 for all K = 1..100
        int rem2 = 1;
        for (int K = 1; K <= 100; ++K) {
            rem2 = (rem2 * 2) % p;
            assert(rem2 != 0);
        }
    }
    std::cout << "  [PASS] Per-Coordinate Transitive-Cycle Obstruction verified on all 10 odd primes in {3..31}!\n";

    // Part 2: Verify Global b-Coordinate 1-Bit Complement-Flip Lemma & multi-limb pack/unpack
    std::mt19937_64 rng(40001ULL);
    for (int b : {4, 8, 16, 32, 64}) {
        int pr = (b <= 4) ? 5 : ((b <= 32) ? 7 : 11);
        int M = static_cast<int>(std::ceil(2.0 * b * std::log2(static_cast<double>(pr)))) + 1;
        for (int p : {3, 5, 7, 11}) {
            if (p > pr) continue;
            int q = p * p;
            BigTape Bg = compute_B_good(M, q, b);

            // Explicitly test WORST-CASE Z = 2^M - 1 AND Z = B_good (boundary of R_glob!)
            BigTape z_max; z_max.init(M); z_max.set_all_ones();
            assert(z_max.ge(Bg)); // Strictly in R_glob!
            BigTape z_flip = z_max;
            z_flip.bit_not();
            assert(!z_flip.ge(Bg)); // nu(2^M - 1) = 0 strictly inside G_glob!

            BigTape z_bnd = Bg;
            assert(z_bnd.ge(Bg)); // Boundary element strictly in R_glob!
            BigTape z_bnd_flip = z_bnd;
            z_bnd_flip.bit_not();
            assert(!z_bnd_flip.ge(Bg)); // nu(B_good) < q^b <= 2^{M-1} <= B_good!

            // Roundtrip unpack/pack (both general multi-limb AND fast path!)
            std::vector<uint16_t> d1(b), d2(b);
            BigTape q1, q2, rec;
            q1.init(M); q2.init(M); rec.init(M);
            for (int tr = 0; tr < 10; ++tr) {
                BigTape z; z.init(M); z.randomize(rng);
                bool flipped = false;
                if (z.ge(Bg)) { z.bit_not(); flipped = true; }
                assert(!z.ge(Bg));
                z.unpack_base_q_multi(q, b, d1.data(), q1);
                z.unpack_base_q(q, b, d2.data(), q2);
                assert(d1 == d2 && q1.equals(q2));
                rec.pack_base_q_multi(q, b, d1.data(), q1);
                assert(rec.equals(z));
                // Modify every digit to arbitrary value in [0..q-1] -> MUST remain strictly < B_good!
                for (int i = 0; i < b; ++i) d1[i] = static_cast<uint16_t>(rng() % static_cast<uint64_t>(q));
                rec.pack_base_q(q, b, d1.data(), q1);
                assert(!rec.ge(Bg));
                (void)flipped;
            }
        }
    }
    std::cout << "  [PASS] Global b-Coordinate Mixed-Radix 1-Bit Flip Lemma & multi-limb pack/unpack verified for b=4..64!\n\n";
}

static int rank_mod_10007(const std::vector<int>& mat, int b) {
    const int P = 10007;
    std::vector<std::vector<int>> A(b, std::vector<int>(b));
    for (int r0 = 0; r0 < b; ++r0)
        for (int c0 = 0; c0 < b; ++c0)
            A[r0][c0] = ((mat[static_cast<size_t>(r0) * b + c0] % P) + P) % P;
    int rk = 0;
    for (int col = 0; col < b && rk < b; ++col) {
        int piv = -1;
        for (int r0 = rk; r0 < b; ++r0) if (A[r0][col] != 0) { piv = r0; break; }
        if (piv < 0) continue;
        std::swap(A[rk], A[piv]);
        int inv_p = mod_inv(A[rk][col], P);
        for (int c0 = col; c0 < b; ++c0) A[rk][c0] = (A[rk][c0] * inv_p) % P;
        for (int r0 = rk + 1; r0 < b; ++r0) {
            int fac = A[r0][col];
            if (fac == 0) continue;
            for (int c0 = col; c0 < b; ++c0) {
                A[r0][c0] = (A[r0][c0] - fac * A[rk][c0]) % P;
                if (A[r0][c0] < 0) A[r0][c0] += P;
            }
        }
        ++rk;
    }
    return rk;
}

void run_mixed_radix_instance(const std::string& label, int h, int b, bool prefix_mode,
                              int n_clauses, bool force_worst_case_Rglob, std::mt19937_64& rng) {
    // Entries in {-1, 0, 1} for dense mode => sum in [-2b, 2b]; prefix mode => sum in [0, 2b]
    int M_range = 2 * b;
    MixedRadixCRTEvaluator ev;
    ev.init(h, b, M_range, prefix_mode, n_clauses, rng);

    int n_int = 1 << h;
    int n_tot = 1 << (h + 1);
    ev.leaf_vals.resize(n_tot);
    ev.targets.resize(n_int);
    ev.mat_A0.resize(n_int);
    ev.mat_A1.resize(n_int);

    for (int v = n_int; v < n_tot; ++v) {
        ev.leaf_vals[v].resize(b);
        for (int i = 0; i < b; ++i) ev.leaf_vals[v][i] = static_cast<uint8_t>(rng() & 1U);
    }

    // Ground truth
    std::vector<std::vector<uint8_t>> truth(n_tot);
    for (int v = n_int; v < n_tot; ++v) truth[v] = ev.leaf_vals[v];

    for (int v = n_int - 1; v >= 1; --v) {
        const auto& x0 = truth[2 * v];
        const auto& x1 = truth[2 * v + 1];
        truth[v].assign(b, 1);
        for (int c_idx = 0; c_idx < n_clauses; ++c_idx) {
            std::vector<int> sums(b, 0);
            if (prefix_mode) {
                int run = 0;
                for (int i = 0; i < b; ++i) {
                    int idx = (c_idx == 0) ? i : (b - 1 - i);
                    run += static_cast<int>(x0[idx]) + static_cast<int>(x1[idx]);
                    sums[idx] = run;
                }
            } else {
                ev.mat_A0[v][c_idx].resize(static_cast<size_t>(b) * b);
                ev.mat_A1[v][c_idx].resize(static_cast<size_t>(b) * b);
                // Certify full rank(A0) == b over Q (via mod 10007)!
                while (true) {
                    for (int i = 0; i < b * b; ++i) {
                        ev.mat_A0[v][c_idx][i] = static_cast<int>(rng() % 3) - 1; // {-1, 0, 1}
                    }
                    if (rank_mod_10007(ev.mat_A0[v][c_idx], b) == b) break;
                }
                for (int i = 0; i < b * b; ++i) {
                    ev.mat_A1[v][c_idx][i] = static_cast<int>(rng() % 3) - 1;
                }
                for (int row = 0; row < b; ++row) {
                    int acc = 0;
                    for (int col = 0; col < b; ++col) {
                        acc += ev.mat_A0[v][c_idx][static_cast<size_t>(row) * b + col] * x0[col] +
                               ev.mat_A1[v][c_idx][static_cast<size_t>(row) * b + col] * x1[col];
                    }
                    assert(acc >= -M_range && acc <= M_range);
                    sums[row] = acc;
                }
            }
            ev.targets[v][c_idx].resize(b);
            for (int i = 0; i < b; ++i) {
                bool want_eq = ((rng() & 1U) == 0U);
                if (want_eq) {
                    ev.targets[v][c_idx][i] = sums[i];
                } else {
                    int t = sums[i] + ((sums[i] < M_range) ? 1 : -1);
                    ev.targets[v][c_idx][i] = t;
                }
                uint8_t eq_bit = (sums[i] == ev.targets[v][c_idx][i]) ? 1 : 0;
                truth[v][i] &= eq_bit;
            }
        }
    }

    if (force_worst_case_Rglob) {
        // Explicitly force ALL THREE dirty M-bit tapes to 2^M - 1 in R_glob(q_s)!
        ev.leaf_tape.set_all_ones();
        ev.sum_tape.set_all_ones();
        ev.aux_tape.set_all_ones();
    }

    // Snapshot ALL 6b + 3M dirty bits!
    auto ibank_snap = ev.ibank;
    BigTape leaf_snap = ev.leaf_tape;
    BigTape sum_snap = ev.sum_tape;
    BigTape aux_snap = ev.aux_tape;

    int root_dst = static_cast<int>(rng() % 3);
    auto t0 = std::chrono::steady_clock::now();
    ev.evaluate_root(root_dst);
    auto t1 = std::chrono::steady_clock::now();
    double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

    // Verify 100% bit-exact output on ibank[root_dst] (bit-0 XORed with truth[1], bit-1 untouched!)
    for (int i = 0; i < b; ++i) {
        assert(ev.ibank[root_dst][i] == static_cast<uint8_t>(ibank_snap[root_dst][i] ^ truth[1][i]));
    }
    // Verify 100% BIT-FOR-BIT RESTORATION of ALL OTHER dirty banks & ALL THREE M-bit dirty tapes!
    for (int bk = 0; bk < 3; ++bk) {
        if (bk == root_dst) continue;
        assert(ev.ibank[bk] == ibank_snap[bk]);
    }
    assert(ev.leaf_tape.equals(leaf_snap));
    assert(ev.sum_tape.equals(sum_snap));
    assert(ev.aux_tape.equals(aux_snap));
    assert(ev.scratch_is_zero());

    if (force_worst_case_Rglob) {
        assert(ev.flip_activations > 0);
    }

    // ALWAYS run a SECOND time (char-2 self-inverse cancellation) -> ALL 6b + 3M bits & scratch restored!
    {
        ev.evaluate_root(root_dst);
        assert(ev.ibank == ibank_snap);
        assert(ev.leaf_tape.equals(leaf_snap));
        assert(ev.sum_tape.equals(sum_snap));
        assert(ev.aux_tape.equals(aux_snap));
        assert(ev.scratch_is_zero());
    }

    int fb = ev.frame_width_bits();
    assert(ev.stk.peak_bits <= static_cast<size_t>(h * fb));
    std::cout << "  [PASS] " << std::left << std::setw(32) << label
              << " h=" << h << " b=" << std::setw(2) << b
              << " M=" << std::setw(3) << ev.M_bits
              << " | bank=" << std::setw(4) << ev.total_dirty_bank_bits() << "b"
              << " (ag38:" << std::setw(4) << ev.ag38_bank_bits() << "b)"
              << " | stk=" << std::setw(2) << ev.stk.peak_bits << "b(" << fb << "b/lv)"
              << " | flips=" << std::setw(6) << ev.flip_activations
              << " | " << std::fixed << std::setprecision(1) << ms << " ms\n";
}

} // namespace

int main() {
    auto t_start = std::chrono::steady_clock::now();
    std::cout << "====================================================================\n";
    std::cout << "WAVE B1 (ag/40, TRACK 40B, THEOREM N40-1) · C++17 EXECUTABLE VERIFIER\n";
    std::cout << "Global b-Coordinate Mixed-Radix Dirty-Tape CRT TreeEval (ZERO Recursion)\n";
    std::cout << "====================================================================\n\n";

    run_suite1_obstruction_and_flip_lemma();

    std::mt19937_64 rng(40042ULL);

    std::cout << "====================================================================\n";
    std::cout << "SUITE 2: Full-Rank Prefix-Sum Mixed-Radix CRT TreeEval (Dirty & R_glob)\n";
    std::cout << "====================================================================\n";
    run_mixed_radix_instance("PrefixSum (random dirty)", 1, 4, true, 1, false, rng);
    run_mixed_radix_instance("PrefixSum (WORST Z=2^M-1!)", 1, 4, true, 1, true, rng);
    run_mixed_radix_instance("PrefixSum (WORST Z=2^M-1!)", 2, 4, true, 1, true, rng);
    run_mixed_radix_instance("PrefixSum (random dirty)", 1, 8, true, 1, false, rng);
    run_mixed_radix_instance("PrefixSum (WORST Z=2^M-1!)", 2, 8, true, 1, true, rng);
    run_mixed_radix_instance("PrefixSum (WORST Z=2^M-1!)", 1, 16, true, 1, true, rng);
    run_mixed_radix_instance("PrefixSum (WORST Z=2^M-1!)", 1, 32, true, 1, true, rng);
    run_mixed_radix_instance("PrefixSum (WORST Z=2^M-1!)", 1, 64, true, 1, true, rng);
    std::cout << "\n";

    std::cout << "====================================================================\n";
    std::cout << "SUITE 3: Certified Full-Rank Dense LinSys [A0 X0 + A1 X1 == t] CRT\n";
    std::cout << "====================================================================\n";
    run_mixed_radix_instance("DenseLinSys (random dirty)", 1, 4, false, 1, false, rng);
    run_mixed_radix_instance("DenseLinSys (WORST Z=2^M-1!)", 2, 4, false, 1, true, rng);
    run_mixed_radix_instance("DenseLinSys (WORST Z=2^M-1!)", 2, 8, false, 1, true, rng);
    run_mixed_radix_instance("DenseLinSys (WORST Z=2^M-1!)", 1, 16, false, 1, true, rng);
    std::cout << "\n";

    std::cout << "====================================================================\n";
    std::cout << "SUITE 4: O(1)-Depth Boolean Combination (AND of 2 Full-Rank Equalities)\n";
    std::cout << "====================================================================\n";
    run_mixed_radix_instance("Prefix+Suffix AND (Z=2^M-1!)", 1, 4, true, 2, true, rng);
    run_mixed_radix_instance("Prefix+Suffix AND (Z=2^M-1!)", 2, 4, true, 2, true, rng);
    run_mixed_radix_instance("2-Clause Dense AND (Z=2^M-1!)", 1, 8, false, 2, true, rng);
    std::cout << "\n";

    auto t_end = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t_end - t_start).count();
    std::cout << "====================================================================\n";
    std::cout << "ALL 4 SUITES PASSED 100% BIT-EXACT WITH 100% DIRTY-TAPE RESTORATION!\n";
    std::cout << "Total runtime: " << std::fixed << std::setprecision(3) << sec << " s\n";
    std::cout << "====================================================================\n";
    return 0;
}
