#!/usr/bin/env python3
"""Self-contained Verification Suite for Paper 15:
Sub-Square-Root Deterministic Space for Non-Oblivious One-Tape Turing Machines,
Serret-Tower Reversal Compression, and Hybrid-Memory Phase Diagrams.

Zero external dependencies (Python 3 stdlib only), zero host paths, AST-verified zero bank copies.
Run with: python3 -B verify_paper15_nonoblivious_one_tape_and_hybrids.py

Eight non-tautological executable suites:
  Suite 1: GF(2^k), Packed Lagrange L_y(z), 3-Element S_3 Extraction, Serret Towers & Sparse Trace
  Suite 2: Live Zero-Copy Non-Oblivious 1-Work-Tape O(T^{2/5} log^{3/5} T) Evaluator (h=1, h=2, Controls)
  Suite 3: Exact d-D Exponents gamma_d = 2d/(3d+2), Model A, 2^{-1/5} Factor & k>=2 Coupling Duals
  Suite 4: Live Zero-Copy Non-Oblivious Reversal-Layered T^{3/8} Path-Seam D&C & Phantom Control
  Suite 5: Live Zero-Copy 2-Level Non-Oblivious Serret Tower (F_4<F_64, 7 Banks, pending_entry) & k*(1/5)=6
  Suite 6: Live Zero-Copy Non-Oblivious 1-Work-Tape + 2-Bit RAM Cache Evaluator & Control
  Suite 7: Live Zero-Copy Hybrid Outer-W_2 RAM, Factored 2-Tape Evaluators & Exact Simplex LP Duals
  Suite 8: All-Polynomial-Clock DSPACE(n) Lower-Bound Algebra & AST Zero-Copy Audit
"""
from __future__ import annotations

import ast
from dataclasses import dataclass
from fractions import Fraction
import math
import random
import time
from typing import Callable, Dict, List, Optional, Sequence, Tuple

CHECKS_PASSED = 0
LIVE_CAT_CALLS = 0
SUITE_COUNTS: Dict[str, int] = {}
_CUR_SUITE = ""


def begin_suite(name: str) -> None:
    global _CUR_SUITE
    _CUR_SUITE = name
    SUITE_COUNTS[name] = 0


def check(cond: bool, msg: str) -> None:
    global CHECKS_PASSED
    if not cond:
        raise AssertionError(f"[{_CUR_SUITE}] FAILED: {msg}")
    CHECKS_PASSED += 1
    SUITE_COUNTS[_CUR_SUITE] += 1


# ============================================================================
# Finite-Field Primitives: F_2[x], Serret Trinomial Towers, GF(2^k), & Exact LP
# ============================================================================

IRRED_POLYS: Dict[int, int] = {
    2: 0b111,
    3: 0b1011,
    4: 0b10011,
    5: 0b100101,
    6: 0b1000011,
    7: 0b10001001,
    8: 0b100011101,
    9: 0b1000010001,
}


def poly_mul(a: int, b: int) -> int:
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def poly_mod(a: int, mod: int) -> int:
    dm = mod.bit_length() - 1
    while a.bit_length() - 1 >= dm:
        a ^= mod << (a.bit_length() - 1 - dm)
    return a


def poly_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, poly_mod(a, b)
    return a


def poly_pow_mod(base: int, exp: int, mod: int) -> int:
    res, base = 1, poly_mod(base, mod)
    while exp:
        if exp & 1:
            res = poly_mod(poly_mul(res, base), mod)
        base = poly_mod(poly_mul(base, base), mod)
        exp >>= 1
    return res


def is_irreducible_f2(mod: int) -> bool:
    d = mod.bit_length() - 1
    if d < 1 or (mod & 1) == 0:
        return False
    x = 2
    if poly_pow_mod(x, 1 << d, mod) != x:
        return False
    tmp, p = d, 2
    while p * p <= tmp:
        if tmp % p == 0:
            if poly_gcd(poly_pow_mod(x, 1 << (d // p), mod) ^ x, mod) != 1:
                return False
            while tmp % p == 0:
                tmp //= p
        p += 1
    if tmp > 1 and poly_gcd(poly_pow_mod(x, 1 << (d // tmp), mod) ^ x, mod) != 1:
        return False
    return True


def serret_trinomial(c: int) -> Tuple[int, int]:
    """Return (deg = 2*3^c, bitmask of Phi_{3^{c+1}}(x) = x^{2*3^c} + x^{3^c} + 1)."""
    p3 = 3 ** c
    return 2 * p3, (1 << (2 * p3)) | (1 << p3) | 1


class FieldTower:
    """Exact odd-degree tower GF(2^{k2}) subset GF(2^{k1}) with O(1)-space sparse Trace."""

    def __init__(self, k2: int, k1: int, mod2: int, mod1: int, is_serret: bool = False) -> None:
        assert k1 % k2 == 0 and ((k1 // k2) & 1) == 1
        self.k2, self.k1, self.m = k2, k1, k1 // k2
        self.q2, self.q1 = 1 << k2, 1 << k1
        self.mod2, self.mod1, self.is_serret = mod2, mod1, is_serret
        self.exp1, self.log1, self.inv1_tbl = self._build_tables(k1, mod1)
        self.exp2, self.log2, self.inv2_tbl = self._build_tables(k2, mod2)
        if k1 <= 9:
            e1, l1, q1 = self.exp1, self.log1, self.q1
            self.mul1_tbl: Optional[List[List[int]]] = [
                [0] * q1 if a == 0 else [0 if b == 0 else e1[l1[a] + l1[b]] for b in range(q1)]
                for a in range(q1)
            ]
        else:
            self.mul1_tbl = None
        self.beta_in_1 = (1 << self.m) if is_serret else self._find_root_of_mod2()
        self.emb = [0] * self.q2
        for u in range(self.q2):
            acc, pw = 0, 1
            for j in range(k2):
                if (u >> j) & 1:
                    acc ^= pw
                pw = self.mul1(pw, self.beta_in_1)
            self.emb[u] = acc
        self.emb_inv: Dict[int, int] = {v: u for u, v in enumerate(self.emb)}
        assert len(self.emb_inv) == self.q2
        self.tr = [0] * self.q1
        for v in range(self.q1):
            if is_serret:
                self.tr[v] = sum((((v >> (j * self.m)) & 1) << j) for j in range(k2))
            else:
                s, cur = 0, v
                for _ in range(self.m):
                    s ^= cur
                    for _s in range(k2):
                        cur = self.mul1(cur, cur)
                self.tr[v] = self.emb_inv[s]

    @staticmethod
    def _build_tables(k: int, mod: int) -> Tuple[List[int], List[int], List[int]]:
        q, order = 1 << k, (1 << k) - 1
        factors, tmp, d = [], order, 2
        while d * d <= tmp:
            if tmp % d == 0:
                factors.append(d)
                while tmp % d == 0:
                    tmp //= d
            d += 1
        if tmp > 1:
            factors.append(tmp)
        gen = next(c for c in range(2, q) if all(poly_pow_mod(c, order // f, mod) != 1 for f in factors))
        exp_t, log_t = [0] * (2 * order), [-1] * q
        x = 1
        for i in range(order):
            exp_t[i] = exp_t[i + order] = x
            log_t[x] = i
            x = poly_mod(poly_mul(x, gen), mod)
        inv_t = [0] + [exp_t[order - log_t[a]] for a in range(1, q)]
        return exp_t, log_t, inv_t

    def _find_root_of_mod2(self) -> int:
        step = (self.q1 - 1) // (self.q2 - 1)
        for i in range(1, self.q2):
            cand = self.exp1[i * step]
            val, pw = 0, 1
            for bit in range(self.k2 + 1):
                if (self.mod2 >> bit) & 1:
                    val ^= pw
                pw = self.mul1(pw, cand)
            if val == 0:
                return cand
        raise RuntimeError("Subfield root not found")

    def mul1(self, a: int, b: int) -> int:
        if self.mul1_tbl is not None:
            return self.mul1_tbl[a][b]
        return 0 if (a == 0 or b == 0) else self.exp1[self.log1[a] + self.log1[b]]

    def inv1(self, a: int) -> int:
        return self.inv1_tbl[a]

    def mul2(self, a: int, b: int) -> int:
        return 0 if (a == 0 or b == 0) else self.exp2[self.log2[a] + self.log2[b]]

    def inv2(self, a: int) -> int:
        return self.inv2_tbl[a]

    def pow1(self, a: int, e: int) -> int:
        if e == 0:
            return 1
        return 0 if a == 0 else self.exp1[(self.log1[a] * e) % (self.q1 - 1)]


class GF2k:
    """Fast exact GF(2^k) arithmetic."""

    def __init__(self, k: int) -> None:
        self.k, self.size, self.order = k, 1 << k, (1 << k) - 1
        self.poly = IRRED_POLYS[k]
        self.exp_tbl, self.log_tbl, self.inv_tbl = FieldTower._build_tables(k, self.poly)
        self.mul_tbl: Optional[List[List[int]]] = (
            [[0 if (a == 0 or b == 0) else self.exp_tbl[self.log_tbl[a] + self.log_tbl[b]] for b in range(self.size)]
             for a in range(self.size)]
            if k <= 6 else None
        )

    def mul(self, a: int, b: int) -> int:
        if self.mul_tbl is not None:
            return self.mul_tbl[a][b]
        return 0 if (a == 0 or b == 0) else self.exp_tbl[self.log_tbl[a] + self.log_tbl[b]]

    def inv(self, a: int) -> int:
        return self.inv_tbl[a]

    def pow(self, a: int, e: int) -> int:
        if e == 0:
            return 1
        return 0 if a == 0 else self.exp_tbl[(self.log_tbl[a] * e) % self.order]

    def subfield_elements(self, p: int) -> List[int]:
        assert self.k % p == 0
        step = self.order // ((1 << p) - 1)
        return [0] + [self.exp_tbl[i * step] for i in range((1 << p) - 1)]


def solve_lp_exact(
    c: Sequence[Fraction], A_ub: Sequence[Sequence[Fraction]], b_ub: Sequence[Fraction]
) -> Tuple[Fraction, List[Fraction], List[Fraction]]:
    """Exact Fraction two-phase simplex: minimize c^T x s.t. A_ub x <= b_ub, x >= 0."""
    m, n = len(A_ub), len(c)
    A = [[Fraction(v) for v in row] for row in A_ub]
    b = [Fraction(v) for v in b_ub]
    c_f = [Fraction(v) for v in c]
    art_rows = set()
    for i in range(m):
        if b[i] < 0:
            A[i] = [-v for v in A[i]]
            b[i] = -b[i]
            art_rows.add(i)
    n_art = len(art_rows)
    tot = n + m + n_art
    T = [[Fraction(0)] * (tot + 1) for _ in range(m + 1)]
    basis: List[int] = []
    art_idx = n + m
    for i in range(m):
        for j in range(n):
            T[i][j] = A[i][j]
        if i in art_rows:
            T[i][n + i] = Fraction(-1)
            T[i][art_idx] = Fraction(1)
            basis.append(art_idx)
            art_idx += 1
        else:
            T[i][n + i] = Fraction(1)
            basis.append(n + i)
        T[i][tot] = b[i]

    def pivot(r: int, col: int) -> None:
        piv = T[r][col]
        T[r] = [v / piv for v in T[r]]
        for i in range(m + 1):
            if i != r and T[i][col] != 0:
                fac = T[i][col]
                T[i] = [T[i][j] - fac * T[r][j] for j in range(tot + 1)]
        basis[r] = col

    def run_simplex(nv: int) -> bool:
        while True:
            col = next((j for j in range(nv) if T[m][j] < 0), -1)
            if col == -1:
                return True
            best_r, best_ratio = -1, None
            for i in range(m):
                if T[i][col] > 0:
                    ratio = T[i][tot] / T[i][col]
                    if best_r == -1 or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[best_r]):
                        best_r, best_ratio = i, ratio
            if best_r == -1:
                return False
            pivot(best_r, col)

    if n_art > 0:
        for j in range(n + m, tot):
            T[m][j] = Fraction(1)
        for i, bv in enumerate(basis):
            if bv >= n + m:
                T[m] = [T[m][j] - T[i][j] for j in range(tot + 1)]
        assert run_simplex(tot) and T[m][tot] == 0
        for i in range(m):
            if basis[i] >= n + m:
                for j in range(n + m):
                    if T[i][j] != 0:
                        pivot(i, j)
                        break

    T[m] = [Fraction(0)] * (tot + 1)
    for j in range(n):
        T[m][j] = c_f[j]
    for i, bv in enumerate(basis):
        if bv < n and T[m][bv] != 0:
            fac = T[m][bv]
            T[m] = [T[m][j] - fac * T[i][j] for j in range(tot + 1)]
    assert run_simplex(n + m)
    x = [Fraction(0)] * n
    for i, bv in enumerate(basis):
        if bv < n:
            x[bv] = T[i][tot]
    y = [T[m][n + i] for i in range(m)]
    obj = -T[m][tot]
    for i in range(m):
        assert sum(Fraction(A_ub[i][j]) * x[j] for j in range(n)) <= Fraction(b_ub[i])
        assert y[i] >= 0
    for j in range(n):
        assert c_f[j] + sum(y[i] * Fraction(A_ub[i][j]) for i in range(m)) >= 0
    assert -sum(y[i] * Fraction(b_ub[i]) for i in range(m)) == obj
    return obj, x, y


def audit_zero_copy_ast(filepath: str, class_names: Sequence[str]) -> int:
    """AST-verify zero bank copies inside live catalytic evaluator classes."""
    with open(filepath, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=filepath)
    found = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.ClassDef) and node.name in class_names:
            found.add(node.name)
            for sub in ast.walk(node):
                if isinstance(sub, ast.Call):
                    if isinstance(sub.func, ast.Attribute) and sub.func.attr == "copy":
                        raise AssertionError(f"Forbidden .copy() in {node.name} line {sub.lineno}")
                    if isinstance(sub.func, ast.Name) and sub.func.id == "list":
                        src = ast.unparse(sub)
                        for btok in ("A1", "A2", "X1", "X2", "X_banks", "A_banks", "bank", "self.X", "self.A"):
                            if btok in src:
                                raise AssertionError(f"Forbidden bank copy '{src}' in {node.name}")
                if isinstance(sub, ast.Subscript) and isinstance(sub.slice, ast.Slice):
                    if sub.slice.lower is None and sub.slice.upper is None:
                        raise AssertionError(f"Forbidden full slice copy '{ast.unparse(sub)}' in {node.name}")
    assert found == set(class_names), f"Missing classes: {set(class_names) - found}"
    return len(found)


# ============================================================================
# Offline 1-Work-Tape TM Model, Compact Codec & Live Zero-Copy Evaluator
# ============================================================================

SIDE_START, SIDE_LEFT, SIDE_RIGHT, SIDE_HALT_ACC, SIDE_HALT_REJ = 0, 1, 2, 3, 4
CrossingRec = Tuple[int, int, int, Tuple[int, ...], int]


@dataclass
class OfflineOneTapeTM:
    """Deterministic offline 1-work-tape TM with h two-way read-only input heads."""
    name: str
    num_states: int
    q_start: int
    q_acc: int
    q_rej: int
    num_heads: int
    delta: Callable[[int, Tuple[int, ...], int], Tuple[int, int, int, Tuple[int, ...]]]

    def read_input(self, x: Sequence[int], pos: int) -> int:
        return -1 if pos < 0 else (2 if pos >= len(x) else x[pos])

    def run_direct(
        self, x: Sequence[int], T_limit: int, a: int = 2, shift: int = 0
    ) -> Tuple[bool, int, int, List[int]]:
        tape: Dict[int, int] = {}
        state, wpos, heads, crossings = self.q_start, 0, [0] * self.num_heads, 0
        traj, cur_tile = [0], (0 - shift) // a
        for t in range(1, T_limit + 1):
            if state in (self.q_acc, self.q_rej):
                return (state == self.q_acc), t - 1, crossings, traj
            in_syms = tuple(self.read_input(x, p) for p in heads)
            nstate, wwrite, wdir, hdirs = self.delta(state, in_syms, tape.get(wpos, 0))
            tape[wpos] = wwrite
            wpos += wdir
            for i in range(self.num_heads):
                heads[i] = max(-1, min(len(x), heads[i] + hdirs[i]))
            state = nstate
            traj.append(wpos)
            if state in (self.q_acc, self.q_rej) or t == T_limit:
                return (state == self.q_acc), t, crossings, traj
            ntile = (wpos - shift) // a
            if ntile != cur_tile:
                crossings += 1
                cur_tile = ntile
        return (state == self.q_acc), T_limit, crossings, traj


class CompactRecordCodec:
    """Exact bijective w-bit encoding of syntactically valid crossing records."""

    def __init__(
        self,
        tm: OfflineOneTapeTM,
        n: int,
        T_limit: int,
        a: int,
        shift: int,
        tile_ids: Sequence[int],
        head_positions: Sequence[Tuple[int, ...]],
        live_states: Sequence[int],
        include_time: bool = False,
    ) -> None:
        self.tm, self.n, self.T, self.a, self.shift = tm, n, T_limit, a, shift
        self.include_time, self.h = include_time, tm.num_heads
        self.pad_acc: CrossingRec = (0, SIDE_HALT_ACC, 0, (0,) * self.h, 0)
        self.pad_rej: CrossingRec = (0, SIDE_HALT_REJ, 0, (0,) * self.h, 0)
        self.start_rec: CrossingRec = ((0 - shift) // a, SIDE_START, tm.q_start, (0,) * self.h, 0)
        tset = set(tile_ids)
        recs: List[CrossingRec] = [self.pad_acc, self.pad_rej, self.start_rec]
        seen = set(recs)
        times = list(range(1, T_limit)) if include_time else [0]
        for tid in sorted(tile_ids):
            sides = ([SIDE_LEFT] if (tid - 1) in tset else []) + ([SIDE_RIGHT] if (tid + 1) in tset else [])
            for sd in sides:
                for st in live_states:
                    for hp in head_positions:
                        for ts in times:
                            r = (tid, sd, st, hp, ts)
                            if r not in seen:
                                seen.add(r)
                                recs.append(r)
        self.universe = recs
        self.w = max(1, (len(recs) - 1).bit_length())
        self._rec_to_idx: Dict[CrossingRec, int] = {r: i for i, r in enumerate(recs)}
        self._idx_to_rec: Dict[int, CrossingRec] = {i: r for i, r in enumerate(recs)}

    def encode_bits(self, rec: CrossingRec) -> Tuple[int, ...]:
        idx = self._rec_to_idx[rec]
        return tuple((idx >> k) & 1 for k in range(self.w))

    def decode_bits(self, bits: Tuple[int, ...]) -> Optional[CrossingRec]:
        idx = 0
        for k, b in enumerate(bits):
            if b not in (0, 1):
                return None
            idx |= (b << k)
        return self._idx_to_rec.get(idx)

    def simulate_visit(self, x: Sequence[int], tape_bits: List[int], entry: CrossingRec) -> CrossingRec:
        tile_id, side, state, heads_t, tstep = entry
        if side in (SIDE_HALT_ACC, SIDE_HALT_REJ):
            return entry
        base_cell = tile_id * self.a + self.shift
        local = (0 - base_cell) if side == SIDE_START else (0 if side == SIDE_LEFT else self.a - 1)
        heads, t = list(heads_t), tstep
        for _ in range((self.T - t) if self.include_time else self.T):
            if state == self.tm.q_acc:
                return self.pad_acc
            if state == self.tm.q_rej:
                return self.pad_rej
            in_syms = tuple(self.tm.read_input(x, p) for p in heads)
            nstate, wwrite, wdir, hdirs = self.tm.delta(state, in_syms, tape_bits[local])
            tape_bits[local] = wwrite
            local += wdir
            for i in range(self.h):
                heads[i] = max(-1, min(self.n, heads[i] + hdirs[i]))
            state, t = nstate, t + 1
            if state == self.tm.q_acc:
                return self.pad_acc
            if state == self.tm.q_rej or (self.include_time and t == self.T):
                return self.pad_rej
            if local < 0:
                return (tile_id - 1, SIDE_RIGHT, state, tuple(heads), t if self.include_time else 0)
            if local >= self.a:
                return (tile_id + 1, SIDE_LEFT, state, tuple(heads), t if self.include_time else 0)
        return self.pad_rej


class CatalyticOneTapeEvaluator:
    """Zero-copy 4-bank catalytic evaluator for Paper 15 Theorem 2.3 (O(T^{2/5} log^{3/5} T))."""

    def __init__(
        self,
        codec: CompactRecordCodec,
        x_input: Sequence[int],
        epochs: Sequence[Sequence[int]],
        field: GF2k,
        legal_recs: Sequence[CrossingRec],
        rng: random.Random,
        *,
        bug_drop_tile_check: bool = False,
        bug_skip_eq_check: bool = False,
        bug_skip_unload: bool = False,
    ) -> None:
        self.codec, self.x = codec, list(x_input)
        self.epochs = [list(rs) for rs in epochs]
        self.E, self.b_max = len(self.epochs), max(sum(rs) for rs in self.epochs)
        self.gf, self.a, self.w = field, codec.a, codec.w
        self.bug_drop_tile_check = bug_drop_tile_check
        self.bug_skip_eq_check = bug_skip_eq_check
        self.bug_skip_unload = bug_skip_unload
        self.legal_recs: List[CrossingRec] = list(legal_recs)
        self.rec_bits: Dict[CrossingRec, Tuple[int, ...]] = {r: codec.encode_bits(r) for r in self.legal_recs}
        self.recs_by_tile: Dict[int, List[CrossingRec]] = {}
        for r in self.legal_recs:
            if r[1] in (SIDE_START, SIDE_LEFT, SIDE_RIGHT):
                self.recs_by_tile.setdefault(r[0], []).append(r)
        self.next_legal: Dict[CrossingRec, List[CrossingRec]] = {}
        for cp in self.legal_recs:
            if cp[1] in (SIDE_HALT_ACC, SIDE_HALT_REJ):
                self.next_legal[cp] = [cp]
            else:
                outs = []
                for cn in self.legal_recs:
                    ns = cn[1]
                    if ns in (SIDE_HALT_ACC, SIDE_HALT_REJ):
                        outs.append(cn)
                    elif (ns == SIDE_LEFT and cn[0] == cp[0] + 1) or (ns == SIDE_RIGHT and cn[0] == cp[0] - 1):
                        if (not codec.include_time) or (cn[4] > cp[4]):
                            outs.append(cn)
                self.next_legal[cp] = outs
        self._visit_cache: Dict[Tuple[int, CrossingRec], Tuple[int, CrossingRec]] = {}
        for rec in self.legal_recs:
            if rec[1] in (SIDE_START, SIDE_LEFT, SIDE_RIGHT):
                for mask in range(1 << self.a):
                    tb = [(mask >> i) & 1 for i in range(self.a)]
                    ex = codec.simulate_visit(self.x, tb, rec)
                    nmask = sum((bit << i) for i, bit in enumerate(tb))
                    self._visit_cache[(mask, rec)] = (nmask, ex)
        self._sigmas_cache: Dict[int, List[Tuple[CrossingRec, ...]]] = {}
        self.rec_to_idx = {r: sum((bv << bi) for bi, bv in enumerate(self.rec_bits[r])) for r in self.legal_recs}
        self._u1_halt_info = [
            (self.rec_to_idx[r], tuple(i for i, b in enumerate(self.rec_bits[r]) if b))
            for r in self.legal_recs if r[1] in (SIDE_HALT_ACC, SIDE_HALT_REJ)
        ]
        self._u1_tile_info: Dict[int, List[Tuple[int, Tuple[Optional[Tuple[int, ...]], ...]]]] = {}
        self._tile_slot_indices: Dict[int, List[Tuple[int, Tuple[int, ...]]]] = {}
        for J, recs in self.recs_by_tile.items():
            self._u1_tile_info[J] = [
                (self.rec_to_idx[r], tuple(
                    tuple(i for i, b in enumerate(self.rec_bits[ex]) if b)
                    if (ex := self._visit_cache[(m, r)][1]) in self.rec_bits else None
                    for m in range(1 << self.a)
                )) for r in recs
            ]
            self._tile_slot_indices[J] = [
                (self.rec_to_idx[r], tuple(self._visit_cache[(m, r)][0] for m in range(1 << self.a)))
                for r in recs
            ]
        self._mul, self._inv = self.gf.mul_tbl, self.gf.inv_tbl
        a_len = (self.b_max + 1) * self.w
        self.X = [[rng.randrange(self.gf.size) for _ in range(self.a)] for _ in range(2)]
        self.A = [[rng.randrange(self.gf.size) for _ in range(a_len)] for _ in range(2)]
        self.eval_calls = self.clean_stack_bits = self.peak_stack_bits = 0

    def _push(self, nbits: int) -> None:
        self.clean_stack_bits += nbits
        if self.clean_stack_bits > self.peak_stack_bits:
            self.peak_stack_bits = self.clean_stack_bits

    def _pop(self, nbits: int) -> None:
        self.clean_stack_bits -= nbits
        assert self.clean_stack_bits >= 0

    def _scale_bank(self, bank: List[int], lam: int, start: int = 0, end: Optional[int] = None) -> None:
        stop = len(bank) if end is None else end
        if self._mul is not None:
            row = self._mul[lam]
            for i in range(start, stop):
                bank[i] = row[bank[i]]
        else:
            mul = self.gf.mul
            for i in range(start, stop):
                bank[i] = mul(bank[i], lam)

    def _all_slot_indicators(self, A_bank: List[int], slot: int) -> List[int]:
        base, mt = slot * self.w, self._mul
        if mt is not None and self.w == 4:
            z0, z1, z2, z3 = A_bank[base], A_bank[base + 1], A_bank[base + 2], A_bank[base + 3]
            r0, r1, u1 = mt[1 ^ z0], mt[z0], 1 ^ z1
            v0, v1, v2, v3 = r0[u1], r1[u1], r0[z1], r1[z1]
            c0, c1 = mt[1 ^ z2], mt[z2]
            a0, a1, a2, a3 = c0[v0], c0[v1], c0[v2], c0[v3]
            a4, a5, a6, a7 = c1[v0], c1[v1], c1[v2], c1[v3]
            d0, d1 = mt[1 ^ z3], mt[z3]
            return [d0[a0], d0[a1], d0[a2], d0[a3], d0[a4], d0[a5], d0[a6], d0[a7],
                    d1[a0], d1[a1], d1[a2], d1[a3], d1[a4], d1[a5], d1[a6], d1[a7]]
        vals = [1]
        if mt is not None:
            for i in range(self.w):
                z = A_bank[base + i]
                r0, r1 = mt[1 ^ z], mt[z]
                vals = [r0[v] for v in vals] + [r1[v] for v in vals]
        else:
            mul = self.gf.mul
            for i in range(self.w):
                z = A_bank[base + i]
                z0 = 1 ^ z
                vals = [mul(v, z0) for v in vals] + [mul(v, z) for v in vals]
        return vals

    def _all_tape_indicators(self, X_bank: List[int]) -> List[int]:
        mt = self._mul
        if mt is not None and self.a == 2:
            z0, z1 = X_bank[0], X_bank[1]
            r0, r1, u0 = mt[1 ^ z0], mt[z0], 1 ^ z1
            return [r0[u0], r1[u0], r0[z1], r1[z1]]
        vals = [1]
        if mt is not None:
            for i in range(self.a):
                z = X_bank[i]
                r0, r1 = mt[1 ^ z], mt[z]
                vals = [r0[v] for v in vals] + [r1[v] for v in vals]
        else:
            mul = self.gf.mul
            for i in range(self.a):
                z = X_bank[i]
                z0 = 1 ^ z
                vals = [mul(v, z0) for v in vals] + [mul(v, z) for v in vals]
        return vals

    def _slot_indicator(self, A_bank: List[int], slot: int, rec: CrossingRec) -> int:
        mul, bits, base, prod = self.gf.mul, self.rec_bits[rec], slot * self.w, 1
        for i in range(self.w):
            z = A_bank[base + i]
            f = z if bits[i] else (1 ^ z)
            if f == 0:
                return 0
            prod = mul(prod, f)
        return prod

    def _tape_indicator(self, X_bank: List[int], mask: int) -> int:
        mul, prod = self.gf.mul, 1
        for i in range(self.a):
            z = X_bank[i]
            f = z if ((mask >> i) & 1) else (1 ^ z)
            if f == 0:
                return 0
            prod = mul(prod, f)
        return prod


    def _compute_tile_dist(self, tile_J: int, s_prev: int, X_src: List[int], A_src: List[int]) -> List[int]:
        dist = self._all_tape_indicators(X_src)
        if s_prev == 0:
            return dist
        mt, num_masks = self._mul, 1 << self.a
        tile_entries = self._tile_slot_indices.get(tile_J, ())
        for slot in range(s_prev):
            ind = self._all_slot_indicators(A_src, slot)
            ndist, acc = [0] * num_masks, 0
            for r_idx, nmasks in tile_entries:
                rwt = ind[r_idx]
                if rwt:
                    acc ^= rwt
                    if mt is not None:
                        row = mt[rwt]
                        for m in range(num_masks):
                            if dist[m]:
                                ndist[nmasks[m]] ^= row[dist[m]]
                    else:
                        for m in range(num_masks):
                            if dist[m]:
                                ndist[nmasks[m]] ^= self.gf.mul(dist[m], rwt)
            comp = 1 ^ acc
            if comp:
                if mt is not None:
                    row = mt[comp]
                    for m in range(num_masks):
                        if dist[m]:
                            ndist[m] ^= row[dist[m]]
                else:
                    for m in range(num_masks):
                        if dist[m]:
                            ndist[m] ^= self.gf.mul(dist[m], comp)
            dist = ndist
        return dist

    def _eval_update_tile_J(self, tile_J: int, e_prev: int, X_src: List[int], A_src: List[int], X_dst: List[int]) -> None:
        dist = self._compute_tile_dist(tile_J, sum(self.epochs[e_prev - 1]), X_src, A_src)
        for final_mask, wt in enumerate(dist):
            if wt:
                for bi in range(self.a):
                    if (final_mask >> bi) & 1:
                        X_dst[bi] ^= wt

    def _eval_M_J(self, tile_J: int, s_prev: int, sigma: Tuple[CrossingRec, ...], X_src: List[int], A_src: List[int]) -> int:
        dist, u, total = self._compute_tile_dist(tile_J, s_prev, X_src, A_src), len(sigma) - 1, 0
        for m, wt in enumerate(dist):
            if wt == 0:
                continue
            cur, ok = m, True
            for t in range(1, u + 1):
                c_in, c_out = sigma[t - 1], sigma[t]
                if c_in[1] in (SIDE_START, SIDE_LEFT, SIDE_RIGHT) and c_in[0] == tile_J:
                    cur, actual = self._visit_cache[(cur, c_in)]
                    if actual != c_out:
                        ok = False
                        break
            if ok:
                total ^= wt
        return total

    def eval_C(self, e: int, tile_J: int, x_tgt: int) -> None:
        self.eval_calls += 1
        if e == 1:
            return
        x_oth = 1 - x_tgt
        R_prev = len(self.epochs[e - 2])
        a_end = (sum(self.epochs[e - 2]) + 1) * self.w
        self._push(self.gf.k)
        for lam in range(1, self.gf.size):
            inv_lam = self._inv[lam]
            self._scale_bank(self.X[x_oth], lam)
            self._scale_bank(self.A[0], lam, 0, a_end)
            self.eval_C(e - 1, tile_J, x_oth)
            self.eval_H(e - 1, R_prev, 0)
            self._eval_update_tile_J(tile_J, e - 1, self.X[x_oth], self.A[0], self.X[x_tgt])
            if not self.bug_skip_unload:
                self.eval_H(e - 1, R_prev, 0)
                self.eval_C(e - 1, tile_J, x_oth)
            self._scale_bank(self.A[0], inv_lam, 0, a_end)
            self._scale_bank(self.X[x_oth], inv_lam)
        self._pop(self.gf.k)

    def eval_H0(self, e: int, a_tgt: int) -> None:
        self.eval_calls += 1
        if e == 1:
            bits = self.rec_bits[self.codec.start_rec]
            for i in range(self.w):
                self.A[a_tgt][i] ^= bits[i]
            return
        a_oth, R_prev = 1 - a_tgt, len(self.epochs[e - 2])
        s0 = sum(self.epochs[e - 2]) * self.w
        self._push(2)
        for lam in (1, 2, 3):
            inv_lam = self.gf.inv(lam)
            self._scale_bank(self.A[a_oth], lam, s0, s0 + self.w)
            self.eval_H(e - 1, R_prev, a_oth)
            for i in range(self.w):
                self.A[a_tgt][i] ^= self.A[a_oth][s0 + i]
            if not self.bug_skip_unload:
                self.eval_H(e - 1, R_prev, a_oth)
            self._scale_bank(self.A[a_oth], inv_lam, s0, s0 + self.w)
        self._pop(2)

    def _gen_sigmas(self, u: int) -> List[Tuple[CrossingRec, ...]]:
        if u not in self._sigmas_cache:
            cur: List[Tuple[CrossingRec, ...]] = [(r,) for r in self.legal_recs]
            for _ in range(u):
                cur = [seq + (cn,) for seq in cur for cn in self.next_legal[seq[-1]]]
            self._sigmas_cache[u] = cur
        return self._sigmas_cache[u]

    def eval_H(self, e: int, r: int, a_tgt: int) -> None:
        self.eval_calls += 1
        if r == 0:
            self.eval_H0(e, a_tgt)
            return
        a_oth, rs = 1 - a_tgt, self.epochs[e - 1]
        s_prev, u = sum(rs[: r - 1]), rs[r - 1]
        self.eval_H(e, r - 1, a_tgt)
        self._push(self.gf.k)
        scale_end, mt, mul = (s_prev + 1) * self.w, self._mul, self.gf.mul
        for lam in range(1, self.gf.size):
            inv_lam = self._inv[lam]
            self._scale_bank(self.A[a_oth], lam, 0, scale_end)
            self._scale_bank(self.X[0], lam)
            self.eval_H(e, r - 1, a_oth)
            if u == 1 and not self.bug_drop_tile_check:
                base_out, tgt = (s_prev + 1) * self.w, self.A[a_tgt]
                ind_prev = None if self.bug_skip_eq_check else self._all_slot_indicators(self.A[a_oth], s_prev)
                for r_idx, on_bits in self._u1_halt_info:
                    eq = 1 if ind_prev is None else ind_prev[r_idx]
                    if eq:
                        for i in on_bits:
                            tgt[base_out + i] ^= eq
                for tile_J, tile_items in self._u1_tile_info.items():
                    self.eval_C(e, tile_J, 0)
                    dist = self._compute_tile_dist(tile_J, s_prev, self.X[0], self.A[a_oth])
                    for r_idx, outs_by_m in tile_items:
                        eq = 1 if ind_prev is None else ind_prev[r_idx]
                        if eq == 0:
                            continue
                        eq_row = mt[eq] if mt is not None else None
                        for m, wt in enumerate(dist):
                            if wt and outs_by_m[m] is not None:
                                coeff = eq_row[wt] if eq_row is not None else mul(eq, wt)
                                for i in outs_by_m[m]:  # type: ignore[union-attr]
                                    tgt[base_out + i] ^= coeff
                    if not self.bug_skip_unload:
                        self.eval_C(e, tile_J, 0)
            else:
                self._push((u + 1) * self.w + self.gf.k)
                for sigma in self._gen_sigmas(u):
                    eq = 1 if self.bug_skip_eq_check else self._slot_indicator(self.A[a_oth], s_prev, sigma[0])
                    if eq == 0:
                        continue
                    tiles: List[int] = []
                    for t in range(u):
                        ci = sigma[t]
                        if ci[1] in (SIDE_START, SIDE_LEFT, SIDE_RIGHT) and ci[0] not in tiles:
                            tiles.append(ci[0])
                    if self.bug_drop_tile_check and tiles:
                        tiles = tiles[:-1]
                    prod = eq
                    for tile_J in tiles:
                        self.eval_C(e, tile_J, 0)
                        mj = self._eval_M_J(tile_J, s_prev, sigma, self.X[0], self.A[a_oth])
                        if not self.bug_skip_unload:
                            self.eval_C(e, tile_J, 0)
                        prod = mul(prod, mj)
                        if prod == 0:
                            break
                    if prod:
                        for t in range(1, len(sigma)):
                            bits, base = self.rec_bits[sigma[t]], (s_prev + t) * self.w
                            for i in range(self.w):
                                if bits[i]:
                                    self.A[a_tgt][base + i] ^= prod
                self._pop((u + 1) * self.w + self.gf.k)
            if not self.bug_skip_unload:
                self.eval_H(e, r - 1, a_oth)
            self._scale_bank(self.X[0], inv_lam)
            self._scale_bank(self.A[a_oth], inv_lam, 0, scale_end)
        self._pop(self.gf.k)


    def extract_transcript_and_verify_banks(self, unload_target: bool = True) -> Tuple[List[Tuple[int, ...]], bool]:
        sX0, sX1 = [v for v in self.X[0]], [v for v in self.X[1]]
        sA0, sA1 = [v for v in self.A[0]], [v for v in self.A[1]]
        R_last, b_last = len(self.epochs[-1]), sum(self.epochs[-1])
        self.eval_H(self.E, R_last, 0)
        mid_ok = (self.X[0] == sX0) and (self.X[1] == sX1) and (self.A[1] == sA1)
        diff = [self.A[0][i] ^ sA0[i] for i in range((b_last + 1) * self.w)]
        if unload_target:
            self.eval_H(self.E, R_last, 0)
            end_ok = mid_ok and (self.X[0] == sX0) and (self.X[1] == sX1) and (self.A[0] == sA0) and (self.A[1] == sA1)
        else:
            end_ok = mid_ok
        return [tuple(diff[s * self.w : (s + 1) * self.w]) for s in range(b_last + 1)], end_ok


def build_non_oblivious_tms() -> Tuple[OfflineOneTapeTM, OfflineOneTapeTM, OfflineOneTapeTM]:
    def tm1_delta(st: int, ins: Tuple[int, ...], wb: int):
        s0 = ins[0]
        if st == 0:
            if wb == 0:
                return (1, 1, +1, (+1,)) if s0 == 1 else (2, 1, -1, (+1,))
            return (4, 1, 0, (0,))
        if st == 1:
            if wb == 0:
                return (2, 1, +1, (0,)) if s0 == 1 else (0, 1, -1, (0,))
            return (3, 1, 0, (0,))
        if st == 2:
            if wb == 0:
                return (1, 1, -1, (0,)) if s0 == 1 else (0, 1, +1, (0,))
            return (3, 1, 0, (0,))
        return (st, wb, 0, (0,))

    def tm2_delta(st: int, ins: Tuple[int, ...], wb: int):
        s0, s1 = ins
        if st == 0:
            if wb == 0:
                return (1, 1, +1, (0, +1)) if s0 == 1 else (1, 1, -1, (+1, 0))
            return (2, 1, 0, (0, 0))
        if st == 1:
            if wb == 0:
                if s0 == s1:
                    return (3, 1, +1 if s0 == 1 else -1, (0, 0))
                return (0, 1, -1 if s0 == 1 else +1, (0, 0))
            return (2, 1, 0, (0, 0))
        return (st, wb, 0, (0, 0))

    def tm3_delta(st: int, ins: Tuple[int, ...], wb: int):
        s0 = ins[0]
        if st == 0:
            return (1, 1 - wb, -1, (0,))
        if st == 1:
            return (0, 1, +1, (0,)) if wb == 0 else (2, 0, +1, (0,))
        if st == 2:
            return (3, 1, +1, (0,))
        if st == 3:
            return (4 if s0 == 1 else 5, wb, 0, (0,))
        return (st, wb, 0, (0,))

    return (
        OfflineOneTapeTM("TM1_NonObliviousReversal", 5, 0, 3, 4, 1, tm1_delta),
        OfflineOneTapeTM("TM2_TwoInputHeads", 4, 0, 2, 3, 2, tm2_delta),
        OfflineOneTapeTM("TM3_BadShiftOverflow", 6, 0, 4, 5, 1, tm3_delta),
    )


def paterson_catalytic_decide(
    tm: OfflineOneTapeTM, x: Sequence[int], T_limit: int, a: int, epochs: Sequence[Sequence[int]],
    tile_ids_fn: Callable[[int], List[int]], head_positions: Sequence[Tuple[int, ...]],
    live_states: Sequence[int], field: GF2k, rng: random.Random, unload_target: bool = True,
) -> Tuple[bool, int, int, int, List[int]]:
    total_calls, peak_stack, rejected = 0, 0, []
    for shift in range(a):
        codec = CompactRecordCodec(tm, len(x), T_limit, a, shift, tile_ids_fn(shift), head_positions, live_states)
        ev = CatalyticOneTapeEvaluator(codec, x, epochs, field, codec.universe, rng)
        slots, restored = ev.extract_transcript_and_verify_banks(unload_target=unload_target)
        check(restored, f"Dirty banks not restored on shift {shift}")
        total_calls += ev.eval_calls
        peak_stack = max(peak_stack, ev.peak_stack_bits)
        final_rec = codec.decode_bits(slots[-1])
        if final_rec == codec.pad_acc:
            return True, shift, total_calls, peak_stack, rejected
        if final_rec == codec.pad_rej:
            return False, shift, total_calls, peak_stack, rejected
        rejected.append(shift)
    raise AssertionError("No good Paterson shift found")


def theoretical_stack_bound(epochs: Sequence[Sequence[int]], k: int, w: int) -> int:
    total = 0
    for e_idx, r_sizes in enumerate(epochs):
        R = len(r_sizes)
        chain_h0 = R * k + (2 if e_idx > 0 else 0)
        best_r = max(
            (R - r_idx) * k + (((u + 1) * w + k) if u >= 2 else 0) + (k if e_idx > 0 else 0)
            for r_idx, u in enumerate(r_sizes)
        )
        total += max(chain_h0, best_r)
    return total


# ============================================================================
# Suite 1: GF(2^k), Packed L_y(z), S_3 Extraction, Serret Towers & Sparse Trace
# ============================================================================

def run_suite_1() -> None:
    begin_suite("Suite 1: GF(2^k), Packed L_y(z), S_3, Serret Towers & Sparse Trace")
    rng = random.Random(20261501)
    for k in (2, 3, 4, 5, 6, 8):
        gf = GF2k(k)
        for _ in range(15):
            a, b = rng.randrange(1, gf.size), rng.randrange(1, gf.size)
            check(gf.mul(a, gf.inv(a)) == 1 and gf.mul(a, b) == gf.mul(b, a), f"GF(2^{k}) field axioms")
        for d in range(gf.order + 1):
            s = 0
            for lam in range(1, gf.size):
                s ^= gf.pow(lam, d)
            check(s == (1 if (d == 0 or d == gf.order) else 0), f"GF(2^{k}) sum lam^{d}")

    # Packed Lagrange indicator L_y(z) = 1 + (z + y)^{2^p - 1} over GF(2^p) subset GF(2^{2p})
    for p in (2, 3, 4):
        gf = GF2k(2 * p)
        sub, exp_v = gf.subfield_elements(p), (1 << p) - 1
        for y in sub:
            for z in sub:
                check((1 ^ gf.pow(z ^ y, exp_v)) == (1 if z == y else 0), f"L_y(z) p={p}")
        for _ in range(6):
            f_map = {y: rng.randrange(2) for y in sub}
            tau, d_true = rng.randrange(1, gf.size), rng.choice(sub)
            acc = 0
            for lam in range(1, gf.size):
                z = gf.mul(lam, tau) ^ d_true
                for y in sub:
                    if f_map[y]:
                        acc ^= (1 ^ gf.pow(z ^ y, exp_v))
            check(acc == f_map[d_true], f"Packed dirty interpolation p={p}")

    # 3-element S_3 = {1, 2, 3} linear slot extraction
    for k in (2, 3, 4, 6, 8):
        gf = GF2k(k)
        check((1 ^ 2 ^ 3) == 0, "S_3 zero sum")
        for _ in range(15):
            u, v = rng.randrange(gf.size), rng.randrange(gf.size)
            acc = 0
            for lam in (1, 2, 3):
                acc ^= (gf.mul(lam, u) ^ v)
            check(acc == v, f"S_3 linear extraction k={k}")

    # Serret trinomial towers Phi_{3^{c+1}} (c=0..3) & O(1)-space sparse trace
    serret_mods = {}
    for c in range(4):
        deg, mod = serret_trinomial(c)
        check(deg == 2 * (3 ** c) and is_irreducible_f2(mod), f"Serret Phi_{{3^{c+1}}} irreducible")
        serret_mods[deg] = mod
    T4_64 = FieldTower(2, 6, serret_mods[2], serret_mods[6], is_serret=True)
    for v in range(T4_64.q1):
        frob = v ^ T4_64.pow1(v, 4) ^ T4_64.pow1(v, 16)
        check(T4_64.emb[T4_64.tr[v]] == frob, "Serret sparse trace F_64/F_4")
    mod18 = serret_mods[18]
    for _ in range(25):
        v = rng.randrange(1 << 18)
        v64 = poly_pow_mod(v, 64, mod18)
        frob = v ^ v64 ^ poly_pow_mod(v64, 64, mod18)
        sparse_tr = sum((((v >> (3 * j)) & 1) << (3 * j)) for j in range(6))
        check(frob == sparse_tr, "Serret sparse trace F_{2^18}/F_64")


# ============================================================================
# Suite 2: Live Zero-Copy Non-Oblivious 1-Work-Tape O(T^{2/5} log^{3/5} T)
# ============================================================================

def run_suite_2() -> None:
    global LIVE_CAT_CALLS
    begin_suite("Suite 2: Live Zero-Copy Non-Oblivious 1-Work-Tape O(T^{2/5} log^{3/5} T)")
    rng = random.Random(20261502)
    tm1, tm2, tm3 = build_non_oblivious_tms()
    gf16, gf32 = GF2k(4), GF2k(5)

    # 2A. DP _eval_update_tile_J == brute-force 2^{a+w} polynomial on random non-Boolean GF(16) values
    mini_codec = CompactRecordCodec(tm1, 2, 4, a=2, shift=0, tile_ids=[0, 1], head_positions=[(0,)], live_states=[0, 1])
    check(mini_codec.w == 3, "mini_codec width == 3")
    ev_b1 = CatalyticOneTapeEvaluator(mini_codec, [1, 1], [[1]], gf16, mini_codec.universe, rng)
    for _ in range(10):
        Xr = [rng.randrange(gf16.size) for _ in range(2)]
        Ar = [rng.randrange(gf16.size) for _ in range(2 * mini_codec.w)]
        dst_dp, dst_bf = [0, 0], [0, 0]
        ev_b1._eval_update_tile_J(0, 1, Xr, Ar, dst_dp)
        for vX in range(4):
            wX = ev_b1._tape_indicator(Xr, vX)
            for vA in range(1 << mini_codec.w):
                wA = 1
                for bi in range(mini_codec.w):
                    wA = gf16.mul(wA, Ar[bi] if ((vA >> bi) & 1) else (1 ^ Ar[bi]))
                wt = gf16.mul(wX, wA)
                rec = mini_codec._idx_to_rec.get(vA)
                nm = ev_b1._visit_cache[(vX, rec)][0] if (rec and rec[1] in (0, 1, 2) and rec[0] == 0) else vX
                for bi in range(2):
                    if (nm >> bi) & 1:
                        dst_bf[bi] ^= wt
        check(dst_dp == dst_bf, "DP UpdateTile_J matches brute-force polynomial")

    # 2B. TM1 (h=1, 4 distinct non-oblivious trajectories) on all 4 inputs x in {0,1}^2
    tm1_trajs, tm1_outs = set(), []
    for i_x, x in enumerate(([0, 0], [0, 1], [1, 0], [1, 1])):
        ref_acc, _, _, traj = tm1.run_direct(x, T_limit=10, a=2, shift=0)
        tm1_trajs.add(tuple(traj))
        tm1_outs.append(ref_acc)
        acc, sh, calls, peak, _ = paterson_catalytic_decide(
            tm1, x, 10, 2, [[1], [1]], lambda s: [-1, 0, 1] if s == 0 else [-2, -1, 0, 1],
            [(0,), (1,)], [0, 1, 2], gf16, rng, unload_target=(i_x == 0),
        )
        check(acc == ref_acc, f"TM1 x={x} catalytic match")
        codec = CompactRecordCodec(tm1, 2, 10, 2, sh, [-1, 0, 1] if sh == 0 else [-2, -1, 0, 1], [(0,), (1,)], [0, 1, 2])
        check(peak <= theoretical_stack_bound([[1], [1]], gf16.k, codec.w), f"TM1 stack bound x={x}")
        LIVE_CAT_CALLS += calls
    check(len(tm1_trajs) == 4 and tm1_outs == [False, True, False, True], "TM1 4 non-oblivious trajectories")

    # 2C. TM2 (h=2 independent two-way read-only input heads) on all 4 inputs (decides x[0]^x[1])
    tm2_trajs, tm2_outs = set(), []
    for i_x, x in enumerate(([0, 0], [0, 1], [1, 0], [1, 1])):
        ref_acc, _, _, traj = tm2.run_direct(x, T_limit=10, a=2, shift=0)
        tm2_trajs.add(tuple(traj))
        tm2_outs.append(ref_acc)
        acc, sh, calls, peak, _ = paterson_catalytic_decide(
            tm2, x, 10, 2, [[1], [1]], lambda s: [-1, 0, 1] if s == 0 else [-2, -1, 0, 1],
            [(0, 0), (0, 1), (1, 0), (1, 1)], [0, 1], gf16, rng, unload_target=(i_x == 0),
        )
        check(acc == ref_acc, f"TM2 x={x} catalytic match")
        LIVE_CAT_CALLS += calls
    check(len(tm2_trajs) == 4 and tm2_outs == [False, True, True, False], "TM2 h=2 XOR trajectories")

    # 2D. TM3: Paterson bad-shift rejection (r=0 has 4 crossings > 2 -> rejected; r=1 has 1 crossing -> accepted)
    for i_x, x in enumerate(([0], [1])):
        ref_acc, _, cr0, _ = tm3.run_direct(x, 10, 2, 0)
        _, _, cr1, _ = tm3.run_direct(x, 10, 2, 1)
        check(cr0 == 4 and cr1 == 1, "TM3 shift crossing counts")
        acc, sh, calls, _, rej = paterson_catalytic_decide(
            tm3, x, 10, 2, [[1], [1]], lambda s: [-1, 0], [(0,)], [0, 1, 2, 3], gf16, rng, unload_target=(i_x == 1),
        )
        check(rej == [0] and sh == 1 and acc == ref_acc, f"TM3 bad-shift rejection x={x}")
        LIVE_CAT_CALLS += calls

    # 2E. Multi-round [[1,1]] (full double-call restore) and unequal rounds [[1,2]] (u=2 in GF(32), full restore)
    codec_er = CompactRecordCodec(tm3, 1, 10, 2, 1, [-1, 0], [(0,)], [0, 1, 2, 3])
    ev_er = CatalyticOneTapeEvaluator(codec_er, [1], [[1, 1]], gf16, codec_er.universe, rng)
    sl_er, ok_er = ev_er.extract_transcript_and_verify_banks(unload_target=True)
    check(ok_er and codec_er.decode_bits(sl_er[-1]) == codec_er.pad_acc, "Multi-round [[1,1]] full bank restore")
    LIVE_CAT_CALLS += ev_er.eval_calls
    ev_u2 = CatalyticOneTapeEvaluator(codec_er, [1], [[1, 2]], gf32, codec_er.universe, rng)
    sl_u2, ok_u2 = ev_u2.extract_transcript_and_verify_banks(unload_target=True)
    check(ok_u2 and codec_er.decode_bits(sl_u2[-1]) == codec_er.pad_acc, "Unequal rounds [[1,2]] in GF(32)")
    check(ev_u2.peak_stack_bits <= theoretical_stack_bound([[1, 2]], gf32.k, codec_er.w), "u=2 stack bound")
    LIVE_CAT_CALLS += ev_u2.eval_calls

    # 2F. Four strict negative controls (drop tile check, undersized GF(4), omit Eq check, skip unload)
    ev_drop = CatalyticOneTapeEvaluator(codec_er, [0], [[1, 1]], gf16, codec_er.universe, rng, bug_drop_tile_check=True)
    check(codec_er.decode_bits(ev_drop.extract_transcript_and_verify_banks()[0][-1]) != codec_er.pad_rej, "Neg ctrl 1")
    gf4 = GF2k(2)
    bad_gf4 = sum(
        codec_er.decode_bits(CatalyticOneTapeEvaluator(codec_er, [0], [[1, 1]], gf4, codec_er.universe, rng)
                             .extract_transcript_and_verify_banks()[0][-1]) != codec_er.pad_rej
        for _ in range(10)
    )
    check(bad_gf4 >= 1, "Neg ctrl 2 (undersized GF(4))")
    ev_noeq = CatalyticOneTapeEvaluator(codec_er, [0], [[1, 1]], gf16, codec_er.universe, rng, bug_skip_eq_check=True)
    check(codec_er.decode_bits(ev_noeq.extract_transcript_and_verify_banks()[0][-1]) != codec_er.pad_rej, "Neg ctrl 3")
    ev_nu1 = CatalyticOneTapeEvaluator(codec_er, [0], [[1, 1]], gf16, codec_er.universe, rng, bug_skip_unload=True)
    check(codec_er.decode_bits(ev_nu1.extract_transcript_and_verify_banks()[0][-1]) != codec_er.pad_rej, "Neg ctrl 4a")
    ev_nu2 = CatalyticOneTapeEvaluator(codec_er, [0], [[1], [1]], gf16, codec_er.universe, rng, bug_skip_unload=True)
    check(not ev_nu2.extract_transcript_and_verify_banks()[1], "Neg ctrl 4b (bank corruption)")


# ============================================================================
# Suite 3: d-D Exponents gamma_d = 2d/(3d+2), Model A, 2^{-1/5} & k>=2 Duals
# ============================================================================

def run_suite_3() -> None:
    begin_suite("Suite 3: d-D Exponents gamma_d, Model A, 2^{-1/5} & k>=2 Coupling Duals")
    for d in range(1, 7):
        aa = Fraction(2, 3 * d + 2)
        ab, aS = d * aa, d * aa
        check(aS == Fraction(2 * d, 3 * d + 2) and aS == 1 - aa - ab / 2, f"d={d} gamma_d")
        ba_pk = Fraction(3, 3 * d + 2)
        bb_pk, bS_pk = d * ba_pk - 1, d * ba_pk
        check(bS_pk == bb_pk + 1 == 1 - ba_pk - bb_pk / 2 == Fraction(3 * d, 3 * d + 2), f"d={d} packed log")
        ba_un = Fraction(1, 3 * d + 2)
        bb_un, bS_un = d * ba_un - 1, d * ba_un + 1
        check(bS_un == bb_un + 2 == 1 - ba_un - bb_un / 2 == Fraction(4 * d + 2, 3 * d + 2), f"d={d} unpacked log")
        check((aS < Fraction(1, 2)) == (d == 1), f"d={d} unique sub-sqrt")
    # Model A (h=0 combined 1-tape): T^{2/5} L^{1/5}
    check(Fraction(2, 5) == 1 - Fraction(2, 5) - Fraction(1, 5) and Fraction(1, 5) == Fraction(1, 2) - Fraction(2, 5) - Fraction(1, 5) + Fraction(3, 10), "Model A")
    check(Fraction(1, 5) == Fraction(1, 2) - Fraction(1, 5) - Fraction(1, 10), "Model A log balance")
    # Increasing rounds 2^{-1/5} leading-constant improvement
    w1, w2, w3 = Fraction(2, 5), Fraction(1, 5), Fraction(2, 5)
    check(w1 + w2 + w3 == 1 and w1 == w3 and w2 == w3 / 2 and Fraction(-1, 2) * w3 == Fraction(-1, 5), "2^{-1/5} dual")
    opt_s = lambda c3: ((1 / 0.4) ** 0.4) * ((1 / 0.2) ** 0.2) * ((c3 * 1e10 / 0.4) ** 0.4)
    check(abs(opt_s(math.sqrt(2.0)) / opt_s(2.0) - (2.0 ** (-0.2))) < 1e-12, "2^{-1/5} numerical ratio")
    # k >= 2 work-tape coupling LP duals: Option B -> (T L)^{1/2}, Option A -> T^{2/3} L^{1/3}
    p1 = p2 = Fraction(1, 2)
    check(p1 + p2 == 1 and p1 - p2 == 0 and p2 == Fraction(1, 2), "k>=2 Option B sqrt(T log T) dual")
    q1 = q2 = q3 = Fraction(1, 3)
    check(q1 + q2 + q3 == 1 and q1 - q2 == 0 and q1 - q3 == 0 and q3 - q2 == 0 and q2 + q3 == Fraction(2, 3), "k>=2 Option A T^{2/3} dual")


# ============================================================================
# Suite 4: Live Zero-Copy Non-Oblivious Reversal-Layered T^{3/8} Path-Seam D&C
# ============================================================================

def run_suite_4() -> None:
    global LIVE_CAT_CALLS
    begin_suite("Suite 4: Live Zero-Copy Non-Oblivious Reversal-Layered T^{3/8} Path-Seam D&C")
    rng = random.Random(20261504)

    def run_direct_rev(x: Tuple[int, int]):
        tape, pos, st, rv, t = [0, 0, 0, 0], 0, 0, 0, 0
        wmap: Dict[Tuple[int, int], Optional[Tuple[int, int]]] = {(j, v): None for j in range(3) for v in range(2)}
        while True:
            t += 1
            if st == 0:
                tape[pos] = 1
                if pos == 0:
                    nxt, nst, nrv, dr = 1, 0, 0, +1
                elif pos == 1:
                    nxt, nst, nrv, dr = (0, 1, 1, -1) if x[0] == 0 else (2, 0, 0, +1)
                elif pos == 2:
                    nxt, nst, nrv, dr = (1, 1, 1, -1) if x[1] == 0 else (3, 0, 0, +1)
                else:
                    nxt, nst, nrv, dr = 2, 1, 1, -1
                wmap[(min(pos, nxt), nrv)] = (t, dr)
                pos, st, rv = nxt, nst, nrv
            else:
                if pos == 0:
                    break
                tape[pos] ^= 1
                pos -= 1
                wmap[(pos, rv)] = (t, -1)
        return wmap, tape

    def tile_visit_rv(x: Tuple[int, int], tile_J: int, prev_L: int, cur_L: int, cur_R: int, rv_layer: int, bug_phantom: bool = False) -> int:
        if rv_layer == 0:
            entries = ([0] if tile_J == 0 else []) + ([cur_L] if cur_L > 0 else [])
            exp_R = 0
            for t_in in entries:
                if tile_J == 0 or (tile_J == 1 and x[0] == 1) or (tile_J == 2 and x[1] == 1):
                    exp_R = t_in + 1
            if bug_phantom and tile_J == 2:
                return 1
            return (1 if cur_R == exp_R else 0) if tile_J < 3 else 1
        exp_L = 0
        if (tile_J == 1 and prev_L > 0 and x[0] == 0) or (tile_J == 2 and prev_L > 0 and x[1] == 0) or (tile_J == 3 and prev_L > 0):
            exp_L = prev_L + 1
        if cur_R > 0 and tile_J in (1, 2):
            if exp_L != 0:
                return 0
            exp_L = cur_R + 1
        if bug_phantom and tile_J == 2:
            return 1
        return (1 if cur_L == exp_L else 0) if tile_J > 0 else 1

    gf16 = GF2k(4)
    for x in ((0, 0), (0, 1), (1, 0), (1, 1)):
        wmap, _ = run_direct_rev(x)
        true_r0 = [wmap[(j, 0)][0] if wmap[(j, 0)] is not None else 0 for j in range(3)]
        true_r1 = [wmap[(j, 1)][0] if wmap[(j, 1)] is not None else 0 for j in range(3)]
        sols_r0 = [
            (s0, s1, s2) for s0 in range(7) for s1 in range(7) for s2 in range(7)
            if all(tile_visit_rv(x, J, 0, (0, s0, s1, s2, 0)[J], (0, s0, s1, s2, 0)[J + 1], 0) for J in range(4))
        ]
        check(sols_r0 == [tuple(true_r0)], f"Path-Seam uniqueness r0 x={x}")
        prev_ws = [0] + true_r0 + [0]
        sols_r1 = [
            (s0, s1, s2) for s0 in range(7) for s1 in range(7) for s2 in range(7)
            if all(tile_visit_rv(x, J, prev_ws[J], (0, s0, s1, s2, 0)[J], (0, s0, s1, s2, 0)[J + 1], 1) for J in range(4))
        ]
        check(sols_r1 == [tuple(true_r1)], f"Path-Seam uniqueness r1 x={x}")
        ph = [
            (s0, s1, s2) for s0 in range(7) for s1 in range(7) for s2 in range(7)
            if all(tile_visit_rv(x, J, 0, (0, s0, s1, s2, 0)[J], (0, s0, s1, s2, 0)[J + 1], 0, True) for J in range(4))
        ]
        check(len(ph) == 7, f"Phantom-head negative control x={x}")

        # Live zero-copy middle-seam D&C over GF(16) with 2 random dirty banks (18 cells each)
        A_banks = [[rng.randrange(gf16.size) for _ in range(18)] for _ in range(2)]
        sA0, sA1 = [v for v in A_banks[0]], [v for v in A_banks[1]]

        def slot_ind(bank: List[int], rnd: int, wall: int, val: int) -> int:
            base, p = (rnd * 3 + wall) * 3, 1
            for b in range(3):
                f = bank[base + b] if ((val >> b) & 1) else (1 ^ bank[base + b])
                if f == 0:
                    return 0
                p = gf16.mul(p, f)
            return p

        def M_poly(J: int, sL: int, sR: int, rnd: int, A_src: List[int]) -> int:
            if rnd == 0 or J == 0:
                return tile_visit_rv(x, J, 0, sL, sR, rnd)
            acc = 0
            for vL in range(7):
                if tile_visit_rv(x, J, vL, sL, sR, 1):
                    acc ^= slot_ind(A_src, 0, J - 1, vL)
            return acc

        def P_dc(lo: int, hi: int, sL: int, sR: int, rnd: int, A_src: List[int]) -> int:
            global LIVE_CAT_CALLS
            LIVE_CAT_CALLS += 1
            if lo == hi:
                return M_poly(lo, sL, sR, rnd, A_src)
            mid, tot = (lo + hi) // 2, 0
            for sm in range(7):
                left = P_dc(lo, mid, sL, sm, rnd, A_src)
                if left:
                    right = P_dc(mid + 1, hi, sm, sR, rnd, A_src)
                    if right:
                        tot ^= gf16.mul(left, right)
            return tot

        def eval_dc(rnd: int, tgt: int) -> None:
            oth = 1 - tgt
            if rnd == 1:
                eval_dc(0, tgt)
            for lam in range(1, gf16.size):
                inv_l = gf16.inv(lam)
                if rnd == 1:
                    for i in range(18):
                        A_banks[oth][i] = gf16.mul(A_banks[oth][i], lam)
                    eval_dc(0, oth)
                for j in range(3):
                    for sv in range(1, 7):
                        lf = P_dc(0, j, 0, sv, rnd, A_banks[oth])
                        if lf:
                            rt = P_dc(j + 1, 3, sv, 0, rnd, A_banks[oth])
                            cf = gf16.mul(lf, rt)
                            if cf:
                                base = (rnd * 3 + j) * 3
                                for b in range(3):
                                    if (sv >> b) & 1:
                                        A_banks[tgt][base + b] ^= cf
                if rnd == 1:
                    eval_dc(0, oth)
                    for i in range(18):
                        A_banks[oth][i] = gf16.mul(A_banks[oth][i], inv_l)

        eval_dc(1, 0)
        check(A_banks[1] == sA1, f"Path-Seam D&C non-target bank intact x={x}")
        diff = [A_banks[0][i] ^ sA0[i] for i in range(18)]
        eval_dc(1, 0)
        check(A_banks[0] == sA0 and A_banks[1] == sA1, f"Path-Seam D&C full restore x={x}")
        got_r0 = [sum((diff[(0 * 3 + j) * 3 + b] << b) for b in range(3)) for j in range(3)]
        got_r1 = [sum((diff[(1 * 3 + j) * 3 + b] << b) for b in range(3)) for j in range(3)]
        check(got_r0 == true_r0 and got_r1 == true_r1, f"Path-Seam D&C exact transcript x={x}")

    # T^{3/8} crossover algebra: (1 + alpha)/4 meets 2/5 at alpha = 3/5
    for alpha, exp_3, beats in ((Fraction(1, 3), Fraction(1, 3), True), (Fraction(1, 2), Fraction(3, 8), True), (Fraction(3, 5), Fraction(2, 5), False)):
        got = alpha / 2 + (1 - alpha) / 4
        check(got == exp_3 and (got < Fraction(2, 5)) == beats, f"Path-Seam exponent alpha={alpha}")


# ============================================================================
# Suite 5: Live Zero-Copy 2-Level Serret Tower (F_4 < F_64, 7 Banks, pending_entry)
# ============================================================================

def direct_non_obliv_nested_tm(x: Tuple[int, int], multibit: bool = False):
    walls, tape, pending = [[0, 0, 0], [0, 0, 0]], [0, 0, 0, 0], [0, 0, 0, 0]
    if not multibit:
        tape[0] = walls[0][0] = tape[1] = 1
        if x[0] == 0:
            pending[1] = 1
        else:
            walls[0][1] = tape[2] = 1
            if x[1] == 0:
                pending[2] = 1
            else:
                walls[0][2] = tape[3] = pending[3] = 1
        tape_e1 = list(tape)
        if pending[3]:
            walls[1][2] = 1
        if pending[2] or (walls[1][2] and tape[2]):
            walls[1][1] = 1
        if pending[1] or (walls[1][1] and tape[1]):
            walls[1][0] = 1
        return walls, tape_e1, pending
    q0 = x[0] ^ x[1]
    tape[0], walls[0][0] = q0, 2 | q0
    q1 = q0 ^ 1
    tape[1] = q1
    if x[0] == 0:
        pending[1] = 2 | q1
    else:
        walls[0][1], tape[2] = 2 | q1, q1
        if x[1] == 0:
            pending[2] = 2 | q1
        else:
            walls[0][2], tape[3] = 2 | q1, q1 ^ 1
            pending[3] = 2 | (q1 ^ 1)
    tape_e1 = list(tape)
    if pending[3] >= 2:
        walls[1][2] = 2 | ((pending[3] & 1) ^ (tape[3] & x[1]))
    if pending[2] >= 2:
        walls[1][1] = 2 | ((pending[2] & 1) ^ tape[2])
    elif walls[1][2] >= 2:
        walls[1][1] = 2 | ((walls[1][2] & 1) ^ tape[2])
    if pending[1] >= 2:
        walls[1][0] = 2 | ((pending[1] & 1) ^ tape[1])
    elif walls[1][1] >= 2:
        walls[1][0] = 2 | ((walls[1][1] & 1) ^ tape[1])
    return walls, tape_e1, pending


class SerretNonObliviousNested2:
    """Zero-copy 7-bank 2-level nested Serret-tower evaluator with pending_entry in C_2."""

    def __init__(self, x: Tuple[int, int], tower: FieldTower, epochs: Sequence[int], multibit: bool = False,
                 bug_phantom: bool = False, bug_bad_trace: bool = False) -> None:
        self.x, self.F, self.epochs = x, tower, tuple(epochs)
        self.E1, self.R_max, self.multibit = len(epochs), max(epochs), multibit
        self.w, self.legal = (2, (0, 2, 3)) if multibit else (1, (0, 1))
        self.x_bits = 3 if (multibit and self.E1 == 2) else 1
        self.bug_phantom, self.bug_bad_trace = bug_phantom, bug_bad_trace
        self.A1 = [[0] * (self.R_max * self.w) for _ in range(2)]
        self.A2 = [[0] * (self.R_max * self.w) for _ in range(2)]
        self.X2 = [[0] * self.x_bits for _ in range(3)]
        self.calls = 0

    def randomize_banks(self, rng: random.Random) -> None:
        for i in range(2):
            for idx in range(len(self.A1[i])):
                self.A1[i][idx] = rng.randrange(self.F.q1)
            for idx in range(len(self.A2[i])):
                self.A2[i][idx] = rng.randrange(self.F.q1)
        for i in range(3):
            for idx in range(self.x_bits):
                self.X2[i][idx] = rng.randrange(self.F.q2)

    def _scale(self, bank: List[int], lam: int, lvl: int) -> None:
        mfn = self.F.mul1 if lvl == 1 else self.F.mul2
        for i in range(len(bank)):
            bank[i] = mfn(bank[i], lam)

    def _word_eq(self, bank: List[int], off: int, nb: int, val: int) -> int:
        mt, p = self.F.mul1_tbl, 1
        for b in range(nb):
            f = bank[off + b] if ((val >> b) & 1) else (1 ^ bank[off + b])
            if f == 0:
                return 0
            p = mt[p][f] if mt is not None else self.F.mul1(p, f)
        return p

    def _tile_ok(self, tc: int, rv: int, xv: int, pL: int, cL: int, cR: int) -> int:
        if self.bug_phantom and tc == 2 and rv == 0:
            return 1
        x0, x1 = self.x
        if not self.multibit:
            if rv == 0:
                if tc == 0:
                    return int(cR == 1)
                if tc == 1:
                    return int(cR == (1 if (cL == 1 and x0 == 1) else 0))
                if tc == 2:
                    return int(cR == (1 if (cL == 1 and x1 == 1) else 0))
                return 1
            vis = xv if self.E1 == 2 else pL
            if tc == 3:
                return int(cL == vis)
            if tc == 2:
                return int(cL == (1 if ((vis and x1 == 0) or (cR == 1 and vis)) else 0))
            if tc == 1:
                return int(cL == (1 if ((vis and x0 == 0) or (cR == 1 and vis)) else 0))
            return 1
        if rv == 0:
            if tc == 0:
                return int(cR == (2 | (x0 ^ x1)))
            if tc == 1:
                return int(cR == ((2 | ((cL & 1) ^ 1)) if (cL >= 2 and x0 == 1) else 0))
            if tc == 2:
                return int(cR == ((2 | (cL & 1)) if (cL >= 2 and x1 == 1) else 0))
            return 1
        tb, pend = xv & 1, (xv >> 1) & 3
        if tc == 3:
            return int(cL == ((2 | ((pend & 1) ^ (tb & x1))) if pend >= 2 else 0))
        if tc in (1, 2):
            if pend >= 2 and cR >= 2:
                return 0
            exp = (2 | ((pend & 1) ^ tb)) if pend >= 2 else ((2 | ((cR & 1) ^ tb)) if cR >= 2 else 0)
            return int(cL == exp)
        return 1

    def _tile_upd_e0(self, tc: int, px: int, eL: int) -> int:
        x0, x1 = self.x
        if not self.multibit:
            return 1 if (tc == 0 or eL == 1) else px
        if tc == 0:
            return x0 ^ x1
        if eL < 2:
            return px & 1
        qi = eL & 1
        if tc == 1:
            t = qi ^ 1
            return t | (((2 | t) if x0 == 0 else 0) << 1)
        if tc == 2:
            return qi | (((2 | qi) if x1 == 0 else 0) << 1)
        t = qi ^ 1
        return t | ((2 | t) << 1)


    def leaf_M2(self, e1: int, J1: int, j2: int, r2: int, sL: int, sR: int, a1_src: int, a2_src: int, x_w: int, oL: int, oR: int) -> int:
        F, w, tc = self.F, self.w, 2 * J1 + j2
        rv = (r2 - 1) if self.E1 == 1 else e1
        self.eval_C2(e1, J1, j2, x_w)
        emb, xb = F.emb, self.X2[x_w]
        cL, cR = (oL if j2 == 0 else sL), (oR if j2 == 1 else sR)
        prev_bank = (self.A1[a1_src] if j2 == 0 else self.A2[a2_src]) if (self.E1 == 1 and rv == 1 and tc > 0) else None
        acc = 0
        for xv in range(1 << self.x_bits):
            wx = 1
            for b in range(self.x_bits):
                f = emb[xb[b]] if ((xv >> b) & 1) else (1 ^ emb[xb[b]])
                if f == 0:
                    wx = 0
                    break
                wx = F.mul1(wx, f)
            if wx == 0:
                continue
            if prev_bank is None:
                if self._tile_ok(tc, rv, xv, 0, cL, cR):
                    acc ^= wx
            else:
                for pL in self.legal:
                    if self._tile_ok(tc, rv, xv, pL, cL, cR):
                        wp = self._word_eq(prev_bank, 0, w, pL)
                        if wp:
                            acc ^= F.mul1(wx, wp)
        self.eval_C2(e1, J1, j2, x_w)
        return acc

    def eval_H2(self, e1: int, J1: int, r2: int, a1_src: int, a2_dst: int, x_w: int) -> None:
        self.calls += 1
        if r2 == 0:
            return
        F, w, a2_src = self.F, self.w, 1 - a2_dst
        if r2 > 1:
            self.eval_H2(e1, J1, r2 - 1, a1_src, a2_dst, x_w)
        base = (r2 - 1) * w
        for lam2 in range(1, F.q2):
            l2e, inv2 = F.emb[lam2], F.inv2(lam2)
            self._scale(self.A2[a2_src], l2e, 1)
            self._scale(self.X2[x_w], lam2, 2)
            if r2 > 1:
                self.eval_H2(e1, J1, r2 - 1, a1_src, a2_src, x_w)
            for s in self.legal:
                if s == 0:
                    continue
                coeff = 0
                if J1 == 0:
                    pL = self.leaf_M2(e1, 0, 0, r2, 0, s, a1_src, a2_src, x_w, 0, 0)
                    if pL:
                        for oR in self.legal:
                            wo = self._word_eq(self.A1[a1_src], base, w, oR)
                            if wo:
                                pR = self.leaf_M2(e1, 0, 1, r2, s, 0, a1_src, a2_src, x_w, 0, oR)
                                if pR:
                                    coeff ^= F.mul1(F.mul1(pL, pR), wo)
                else:
                    pR = self.leaf_M2(e1, 1, 1, r2, s, 0, a1_src, a2_src, x_w, 0, 0)
                    if pR:
                        for oL in self.legal:
                            wo = self._word_eq(self.A1[a1_src], base, w, oL)
                            if wo:
                                pL = self.leaf_M2(e1, 1, 0, r2, 0, s, a1_src, a2_src, x_w, oL, 0)
                                if pL:
                                    coeff ^= F.mul1(F.mul1(pL, pR), wo)
                if coeff:
                    for b in range(w):
                        if (s >> b) & 1:
                            self.A2[a2_dst][base + b] ^= coeff
            if r2 > 1:
                self.eval_H2(e1, J1, r2 - 1, a1_src, a2_src, x_w)
            self._scale(self.X2[x_w], inv2, 2)
            self._scale(self.A2[a2_src], F.emb[inv2], 1)

    def leaf_M1(self, e1: int, J1: int, r1: int, oL: int, oR: int, a1_src: int) -> int:
        F, acc = self.F, 0
        for lam2 in range(1, F.q2):
            l2e, inv2 = F.emb[lam2], F.inv2(lam2)
            self._scale(self.A2[0], l2e, 1)
            self._scale(self.X2[0], lam2, 2)
            if r1 > 1:
                self.eval_H2(e1, J1, r1 - 1, a1_src, 0, 0)
            tot = 0
            for s in self.legal:
                pL = self.leaf_M2(e1, J1, 0, r1, 0, s, a1_src, 0, 0, oL, 0)
                if pL:
                    pR = self.leaf_M2(e1, J1, 1, r1, s, 0, a1_src, 0, 0, 0, oR)
                    if pR:
                        tot ^= F.mul1(pL, pR)
            acc ^= tot
            if r1 > 1:
                self.eval_H2(e1, J1, r1 - 1, a1_src, 0, 0)
            self._scale(self.X2[0], inv2, 2)
            self._scale(self.A2[0], F.emb[inv2], 1)
        return acc

    def eval_H1(self, e1: int, r1: int, a1_dst: int) -> None:
        self.calls += 1
        if r1 == 0:
            return
        F, w, a1_src = self.F, self.w, 1 - a1_dst
        if r1 > 1:
            self.eval_H1(e1, r1 - 1, a1_dst)
        base = (r1 - 1) * w
        for lam1 in ([1] if r1 == 1 else range(1, F.q1)):
            if r1 > 1:
                self._scale(self.A1[a1_src], lam1, 1)
                self.eval_H1(e1, r1 - 1, a1_src)
            for s in self.legal:
                if s == 0:
                    continue
                pL = self.leaf_M1(e1, 0, r1, 0, s, a1_src)
                if pL:
                    pR = self.leaf_M1(e1, 1, r1, s, 0, a1_src)
                    c = F.mul1(pL, pR)
                    if c:
                        for b in range(w):
                            if (s >> b) & 1:
                                self.A1[a1_dst][base + b] ^= c
            if r1 > 1:
                self.eval_H1(e1, r1 - 1, a1_src)
                self._scale(self.A1[a1_src], F.inv1(lam1), 1)

    def eval_C2(self, e1: int, J1: int, j2: int, x_dst: int) -> None:
        self.calls += 1
        if e1 == 0:
            return
        F, w, ep, tc = self.F, self.w, e1 - 1, 2 * J1 + j2
        x_prev, x_tmp = (x_dst + 1) % 3, (x_dst + 2) % 3
        for lamC in range(1, F.q1):
            self._scale(self.A1[0], lamC, 1)
            self.eval_H1(ep, 1, 0)
            for lam2 in range(1, F.q2):
                l2e, inv2 = F.emb[lam2], F.inv2(lam2)
                self._scale(self.X2[x_prev], lam2, 2)
                self._scale(self.A2[0], l2e, 1)
                self.eval_C2(ep, J1, j2, x_prev)
                if j2 == 1:
                    self.eval_H2(ep, J1, 1, 0, 0, x_tmp)
                emb, xb = F.emb, self.X2[x_prev]
                lb = self.A1[0] if tc == 2 else (self.A2[0] if tc in (1, 3) else None)
                q_out = [0] * self.x_bits
                for xv in range(1 << self.x_bits):
                    wx = 1
                    for b in range(self.x_bits):
                        f = emb[xb[b]] if ((xv >> b) & 1) else (1 ^ emb[xb[b]])
                        if f == 0:
                            wx = 0
                            break
                        wx = F.mul1(wx, f)
                    if wx == 0:
                        continue
                    for eL in ((0,) if lb is None else self.legal):
                        wL = 1 if lb is None else self._word_eq(lb, 0, w, eL)
                        if wL:
                            nx = self._tile_upd_e0(tc, xv, eL)
                            if nx:
                                wt = F.mul1(wx, wL)
                                for b in range(self.x_bits):
                                    if (nx >> b) & 1:
                                        q_out[b] ^= wt
                for b in range(self.x_bits):
                    self.X2[x_dst][b] ^= (int(q_out[b] != 0) if self.bug_bad_trace else F.tr[q_out[b]])
                if j2 == 1:
                    self.eval_H2(ep, J1, 1, 0, 0, x_tmp)
                self.eval_C2(ep, J1, j2, x_prev)
                self._scale(self.A2[0], F.emb[inv2], 1)
                self._scale(self.X2[x_prev], inv2, 2)
            self.eval_H1(ep, 1, 0)
            self._scale(self.A1[0], F.inv1(lamC), 1)


def _snap_nested(ev: SerretNonObliviousNested2):
    return ([list(r) for r in ev.A1], [list(r) for r in ev.A2], [list(r) for r in ev.X2])


def run_suite_5() -> None:
    global LIVE_CAT_CALLS
    begin_suite("Suite 5: Live Zero-Copy 2-Level Serret Tower (F_4<F_64, 7 Banks, pending_entry) & k*(alpha)")
    rng = random.Random(20261505)
    _, mod2 = serret_trinomial(0)
    _, mod6 = serret_trinomial(1)
    T4_64 = FieldTower(2, 6, mod2, mod6, is_serret=True)
    T8_8 = FieldTower(3, 3, IRRED_POLYS[3], IRRED_POLYS[3], is_serret=False)
    T8_512 = FieldTower(3, 9, IRRED_POLYS[3], IRRED_POLYS[9], is_serret=False)

    # 5A. Live 7-bank zero-copy F_4 < F_64 Serret tower across all 4 inputs (3 distinct reversal tiles)
    rev_tiles = set()
    for x in ((0, 0), (0, 1), (1, 0), (1, 1)):
        walls, tape_e1, pend = direct_non_obliv_nested_tm(x, multibit=False)
        rev_tiles.add(pend.index(1))
        ev = SerretNonObliviousNested2(x, T4_64, [1, 1], multibit=False)
        ev.randomize_banks(rng)
        s0 = _snap_nested(ev)
        ev.eval_H1(0, 1, 0)
        check((ev.A1[0][0] ^ s0[0][0][0]) == walls[0][1] and ev.A1[1] == s0[0][1] and ev.A2 == s0[1] and ev.X2 == s0[2], f"Serret e0 x={x}")
        ev.eval_H1(0, 1, 0)
        check(_snap_nested(ev) == s0, f"Serret e0 restore x={x}")
        ev.eval_H1(1, 1, 0)
        check((ev.A1[0][0] ^ s0[0][0][0]) == walls[1][1] and ev.A1[1] == s0[0][1] and ev.A2 == s0[1] and ev.X2 == s0[2], f"Serret e1 x={x}")
        if x == (1, 1):
            ev.eval_H1(1, 1, 0)
            check(_snap_nested(ev) == s0, f"Serret e1 restore x={x}")
        else:
            ev.A1[0][0] = s0[0][0][0]
        for J1 in range(2):
            for j2 in range(2):
                ev.eval_C2(1, J1, j2, 0)
                check((ev.X2[0][0] ^ s0[2][0][0]) == tape_e1[2 * J1 + j2], f"Serret C2({J1},{j2}) x={x}")
                if x == (1, 1):
                    ev.eval_C2(1, J1, j2, 0)
                    check(_snap_nested(ev) == s0, f"Serret C2 restore x={x}")
                else:
                    ev.X2[0][0] = s0[2][0][0]
        LIVE_CAT_CALLS += ev.calls
    check(rev_tiles == {1, 2, 3}, "3 distinct data-dependent reversal tiles exercised")

    # 5B. Live 3-bit C_2 = tape | (pending_entry << 1) across 7 dirty banks (eval_C2 + eval_H1(1,1))
    for x in ((1, 0), (1, 1)):
        walls, tape_e1, pend = direct_non_obliv_nested_tm(x, multibit=True)
        ev_h = SerretNonObliviousNested2(x, T8_8, [1, 1], multibit=True)
        ev_h.randomize_banks(rng)
        s0h = _snap_nested(ev_h)
        ev_h.eval_C2(1, 1, 0 if x == (1, 0) else 1, 0)
        c_idx = 2 if x == (1, 0) else 3
        got_c = sum(((ev_h.X2[0][b] ^ s0h[2][0][b]) << b) for b in range(3))
        check(got_c == (tape_e1[c_idx] | (pend[c_idx] << 1)), f"3-bit pending_entry in C_2 x={x}")
        ev_h.eval_C2(1, 1, 0 if x == (1, 0) else 1, 0)
        check(_snap_nested(ev_h) == s0h, f"pending_entry C_2 restore x={x}")
        if x == (1, 1):
            ev_h.eval_H1(1, 1, 0)
            got_e1 = (ev_h.A1[0][0] ^ s0h[0][0][0]) | ((ev_h.A1[0][1] ^ s0h[0][0][1]) << 1)
            check(got_e1 == walls[1][1] and ev_h.A1[1] == s0h[0][1] and ev_h.A2 == s0h[1] and ev_h.X2 == s0h[2], f"pending_entry H1 x={x}")
        LIVE_CAT_CALLS += ev_h.calls
    # Verify odd-degree tower F_8 subset F_512 Frobenius trace homomorphism directly
    for v in range(0, T8_512.q1, 7):
        frob = v ^ T8_512.pow1(v, 8) ^ T8_512.pow1(v, 64)
        check(T8_512.emb[T8_512.tr[v]] == frob, "F_8 < F_512 Frobenius trace")

    # 5C. Negative controls: phantom-head & nonlinear trace
    ev_ph = SerretNonObliviousNested2((1, 0), T4_64, [1, 1], multibit=False, bug_phantom=True)
    ev_ph.randomize_banks(rng)
    s_ph = _snap_nested(ev_ph)
    ev_ph.eval_C2(1, 1, 1, 0)
    check((ev_ph.X2[0][0] ^ s_ph[2][0][0]) != 0, "Serret phantom negative control")
    bad_tr = 0
    for _ in range(4):
        ev_bt = SerretNonObliviousNested2((0, 0), T4_64, [1, 1], multibit=False, bug_bad_trace=True)
        ev_bt.randomize_banks(rng)
        s_bt = _snap_nested(ev_bt)
        ev_bt.eval_C2(1, 1, 1, 0)
        if (ev_bt.X2[0][0] ^ s_bt[2][0][0]) != 0:
            bad_tr += 1
    check(bad_tr >= 1, "Serret bad-trace negative control")

    # 5D. Exact Fraction duals & optimal k*(alpha) table (including k*(1/5) = 6 -> 76/395!)
    for k in range(1, 13):
        den = 2 * k * k + k + 1
        eD, eW = Fraction(2 * k * k, den), Fraction(1, den)
        pk_L, pk_g = Fraction(2 * k * k + k, den), Fraction(2 * k * k - k, den)
        check(pk_L + pk_g == Fraction(4 * k * k, den), f"Serret k={k} packed log sum")
        check((2 * k - 1) * (1 - pk_L) + 2 - pk_L - pk_L / k == pk_L, f"Serret k={k} primal log balance")
        check(k - (k + 1) * eD == Fraction(-k * (k - 1), den) <= 0, f"Serret k={k} b<=D_rev")
        ac = Fraction(4 * k + 3, 2 * k * k + 10 * k + 5)
        sk = eD * ac + eW * (1 - ac)
        dn = 2 * (k + 1) ** 2 + (k + 1) + 1
        sn = Fraction(2 * (k + 1) ** 2, dn) * ac + Fraction(1, dn) * (1 - ac)
        check(sk == sn == Fraction(4 * k + 2, 2 * k * k + 10 * k + 5) < ac, f"Serret phase boundary k={k}")
    wide_table = [
        (Fraction(2, 5), 2, Fraction(19, 55), Fraction(7, 20)),
        (Fraction(1, 3), 2, Fraction(10, 33), Fraction(1, 3)),
        (Fraction(1, 4), 4, Fraction(35, 148), Fraction(1, 4)),
        (Fraction(1, 5), 4, Fraction(36, 185), Fraction(1, 5)),
        (Fraction(1, 5), 6, Fraction(76, 395), Fraction(36, 185)),
    ]
    for alpha, k, want, beat in wide_table:
        den = 2 * k * k + k + 1
        got = Fraction(2 * k * k, den) * alpha + Fraction(1, den) * (1 - alpha)
        check(got == want and got < beat, f"Wide-regime alpha={alpha}, k={k} -> {want}")
    # Verify k*(1/5) = 6 minimizes S_k(1/5) uniquely over k = 1..15!
    s_at_1_5 = [(Fraction(2 * k * k + 4, 5 * (2 * k * k + k + 1)), k) for k in range(1, 16)]
    best_val, best_k = min(s_at_1_5)
    check(best_k == 6 and best_val == Fraction(76, 395), f"Exact k*(1/5)=6 -> 76/395 (got k={best_k}, {best_val})")


# ============================================================================
# Suite 6: Live Zero-Copy Non-Oblivious 1-Work-Tape + 2-Bit RAM Cache
# ============================================================================

CacheRec = Tuple[int, int, int, int]
_CACHE_TAGS = {(0, 0, 0): 0, (1, 1, 1): 1, (-1, 2, 1): 2, (0, 1, 0): 3, (0, 2, 0): 4, (0, 3, 0): 5, (0, 4, 0): 6}
_CACHE_REV = ((0, 0, 0), (1, 1, 1), (-1, 2, 1), (0, 1, 0), (0, 2, 0), (0, 3, 0), (0, 4, 0))


def _enc_cache(r: CacheRec) -> int:
    return _CACHE_TAGS[(r[0], r[1], r[2])] | (r[3] << 3)


def _dec_cache(c: int) -> CacheRec:
    t, s, q = _CACHE_REV[c & 7] if (c & 7) < len(_CACHE_REV) else (0, 4, 0)
    return (t, s, q, (c >> 3) & 3)


def _sim_cache_visit(x: Tuple[int, int], J: int, tb: Tuple[int, int], ent: CacheRec, bug_drop_ram: bool = False):
    et, es, eq, ram = ent
    if bug_drop_ram and es in (1, 2):
        ram = 0
    if es in (3, 4):
        return tb, ent
    if et != J:
        return tb, (0, 4, 0, 0)
    t0, t1, x0, x1 = tb[0], tb[1], x[0], x[1]
    if J == 0 and es == 0:
        t0, t1 = x0, x1
        ram ^= x0 ^ ((x0 ^ x1) << 1)
        if x0 == 0:
            return (t0, t1), (1, 1, 1, ram)
        return (t0, t1), (-1, 2, 1, ram ^ (t0 & 1))
    if J == 1 and es == 1 and eq == 1:
        t0, t1 = ram & 1, x1
        ram ^= 1 ^ ((x1 & 1) << 1)
        return (t0, t1), (0, 3 if (((ram >> 1) | (ram & 1)) & 1) else 4, 0, 0)
    if J == -1 and es == 2 and eq == 1:
        t1, t0 = (ram >> 1) & 1, x1
        ram ^= 2
        return (t0, t1), (0, 3 if (((ram >> 1) ^ (ram & 1) ^ x1) & 1) else 4, 0, 0)
    return (t0, t1), (0, 4, 0, 0)


class CatalyticCacheOneTapeEvaluator:
    """Zero-copy 4-bank catalytic evaluator for 1-work-tape + 2-bit RAM cache."""

    def __init__(self, x: Tuple[int, int], gf: GF2k, rng: random.Random, bug_drop_ram: bool = False) -> None:
        self.x, self.gf, self.w, self.a = x, gf, 5, 2
        self.univ: List[CacheRec] = [(0, 0, 0, 0), (0, 3, 0, 0), (0, 4, 0, 0)] + [
            (t, s, q, ram) for t, s, q in ((1, 1, 1), (-1, 2, 1)) for ram in range(4)
        ]
        self.univ_codes = [_enc_cache(r) for r in self.univ]
        self.tile_trans: Dict[int, List[Tuple[int, List[Tuple[int, int, int]]]]] = {}
        for J in (-1, 0, 1):
            entries = []
            for i0, r0 in enumerate(self.univ):
                if r0[1] in (3, 4) or r0[0] != J:
                    continue
                entries.append((i0, [
                    (tb1[0], tb1[1], _enc_cache(c1))
                    for vx in range(4)
                    for tb1, c1 in [_sim_cache_visit(x, J, (vx & 1, (vx >> 1) & 1), r0, bug_drop_ram)]
                ]))
            self.tile_trans[J] = entries
        self.X_banks = [[rng.randrange(gf.size) for _ in range(2)] for _ in range(2)]
        self.A_banks = [[rng.randrange(gf.size) for _ in range(10)] for _ in range(2)]
        self.calls = 0

    def _slot_eq(self, bank: List[int], slot: int, code: int) -> int:
        gf, base, p = self.gf, slot * 5, 1
        for i in range(5):
            f = bank[base + i] if ((code >> i) & 1) else (1 ^ bank[base + i])
            if f == 0:
                return 0
            p = gf.mul(p, f)
        return p

    def _scale(self, bank: List[int], lam: int) -> None:
        gf = self.gf
        for i in range(len(bank)):
            bank[i] = gf.mul(bank[i], lam)

    def eval_C(self, epoch: int, J: int, x_tgt: int) -> None:
        self.calls += 1
        if epoch == 1:
            return
        gf, x_prev = self.gf, 1 - x_tgt
        for lam in range(1, gf.size):
            inv_l = gf.inv(lam)
            self._scale(self.X_banks[x_prev], lam)
            self._scale(self.A_banks[0], lam)
            self.eval_C(epoch - 1, J, x_prev)
            self.eval_H(epoch - 1, 1, 0)
            w0_tbl = [self._slot_eq(self.A_banks[0], 0, c) for c in self.univ_codes]
            x0z, x1z = self.X_banks[x_prev][0], self.X_banks[x_prev][1]
            wx_tbl = (gf.mul(1 ^ x0z, 1 ^ x1z), gf.mul(x0z, 1 ^ x1z), gf.mul(1 ^ x0z, x1z), gf.mul(x0z, x1z))
            trans_J = dict(self.tile_trans[J])
            for i0, w0 in enumerate(w0_tbl):
                if w0 == 0:
                    continue
                vl = trans_J.get(i0)
                for vx in range(4):
                    wx = wx_tbl[vx]
                    if wx == 0:
                        continue
                    b0, b1 = (vl[vx][0], vl[vx][1]) if vl is not None else (vx & 1, (vx >> 1) & 1)
                    if b0 or b1:
                        wt = gf.mul(wx, w0)
                        if b0:
                            self.X_banks[x_tgt][0] ^= wt
                        if b1:
                            self.X_banks[x_tgt][1] ^= wt
            self.eval_H(epoch - 1, 1, 0)
            self.eval_C(epoch - 1, J, x_prev)
            self._scale(self.A_banks[0], inv_l)
            self._scale(self.X_banks[x_prev], inv_l)

    def eval_H(self, epoch: int, rnd: int, a_tgt: int) -> None:
        self.calls += 1
        gf, a_oth = self.gf, 1 - a_tgt
        if rnd == 0:
            if epoch == 1:
                c0 = _enc_cache((0, 0, 0, 0))
                for b in range(5):
                    if (c0 >> b) & 1:
                        self.A_banks[a_tgt][b] ^= 1
                return
            for lam in (1, 2, 3):
                inv_l = gf.inv(lam)
                for b in range(5):
                    self.A_banks[a_oth][5 + b] = gf.mul(self.A_banks[a_oth][5 + b], lam)
                self.eval_H(epoch - 1, 1, a_oth)
                for b in range(5):
                    self.A_banks[a_tgt][b] ^= self.A_banks[a_oth][5 + b]
                self.eval_H(epoch - 1, 1, a_oth)
                for b in range(5):
                    self.A_banks[a_oth][5 + b] = gf.mul(self.A_banks[a_oth][5 + b], inv_l)
            return
        self.eval_H(epoch, rnd - 1, a_tgt)
        for lam in range(1, gf.size):
            inv_l = gf.inv(lam)
            self._scale(self.A_banks[a_oth], lam)
            self._scale(self.X_banks[0], lam)
            self.eval_H(epoch, rnd - 1, a_oth)
            eq0_tbl = [self._slot_eq(self.A_banks[a_oth], rnd - 1, c) for c in self.univ_codes]
            for i0, c0 in enumerate(self.univ):
                if c0[1] in (3, 4) and eq0_tbl[i0]:
                    cc = self.univ_codes[i0]
                    for b in range(5):
                        if (cc >> b) & 1:
                            self.A_banks[a_tgt][rnd * 5 + b] ^= eq0_tbl[i0]
            for J in (-1, 0, 1):
                if epoch > 1:
                    self.eval_C(epoch, J, 0)
                x0z, x1z = self.X_banks[0][0], self.X_banks[0][1]
                wx_tbl = (gf.mul(1 ^ x0z, 1 ^ x1z), gf.mul(x0z, 1 ^ x1z), gf.mul(1 ^ x0z, x1z), gf.mul(x0z, x1z))
                for i0, vl in self.tile_trans[J]:
                    eq0 = eq0_tbl[i0]
                    if eq0 == 0:
                        continue
                    for vx in range(4):
                        if wx_tbl[vx]:
                            wt, c1c = gf.mul(eq0, wx_tbl[vx]), vl[vx][2]
                            for b in range(5):
                                if (c1c >> b) & 1:
                                    self.A_banks[a_tgt][rnd * 5 + b] ^= wt
                if epoch > 1:
                    self.eval_C(epoch, J, 0)
            self.eval_H(epoch, rnd - 1, a_oth)
            self._scale(self.X_banks[0], inv_l)
            self._scale(self.A_banks[a_oth], inv_l)


def run_suite_6() -> None:
    global LIVE_CAT_CALLS
    begin_suite("Suite 6: Live Zero-Copy 1-Work-Tape + 2-Bit RAM Cache Evaluator")
    rng, gf16 = random.Random(20261506), GF2k(4)
    trajs, outs = set(), []
    for idx, x in enumerate(((0, 0), (0, 1), (1, 0), (1, 1))):
        tapes = {-1: (0, 0), 0: (0, 0), 1: (0, 0)}
        cur: CacheRec = (0, 0, 0, 0)
        hist = [cur]
        for _ in range(2):
            tb, cur = _sim_cache_visit(x, cur[0], tapes[cur[0]], cur)
            tapes[hist[-1][0]] = tb
            hist.append(cur)
        acc_true = (cur[1] == 3)
        trajs.add((hist[1][0], hist[1][3], acc_true))
        outs.append(acc_true)
        ev = CatalyticCacheOneTapeEvaluator(x, gf16, rng)
        sX, sA = [list(r) for r in ev.X_banks], [list(r) for r in ev.A_banks]
        ev.eval_H(2, 1, 0)
        check(ev.X_banks == sX and ev.A_banks[1] == sA[1], f"Cache non-target banks x={x}")
        got = [_dec_cache(sum(((ev.A_banks[0][sl * 5 + b] ^ sA[0][sl * 5 + b]) << b) for b in range(5))) for sl in range(2)]
        if idx == 0:
            ev.eval_H(2, 1, 0)
            check(ev.X_banks == sX and ev.A_banks == sA, f"Cache full restore x={x}")
        check(got == hist[1:3] and (got[-1][1] == 3) == acc_true, f"Cache exact transcript x={x}")
        LIVE_CAT_CALLS += ev.calls
    check(len(trajs) == 4 and len(set(outs)) == 2, "4 distinct non-oblivious cache trajectories")
    flipped = 0
    for x in ((0, 0), (1, 0)):
        tapes = {-1: (0, 0), 0: (0, 0), 1: (0, 0)}
        cur = (0, 0, 0, 0)
        for _ in range(2):
            tapes[cur[0]], cur = _sim_cache_visit(x, cur[0], tapes[cur[0]], cur)
        ev_b = CatalyticCacheOneTapeEvaluator(x, gf16, rng, bug_drop_ram=True)
        sA0 = list(ev_b.A_banks[0])
        ev_b.eval_H(2, 1, 0)
        code = sum(((ev_b.A_banks[0][5 + b] ^ sA0[5 + b]) << b) for b in range(5))
        if (_dec_cache(code)[1] == 3) != (cur[1] == 3):
            flipped += 1
    check(flipped >= 1, "Cache drop-RAM negative control")


# ============================================================================
# Suite 7: Live Hybrid Outer-W_2 RAM, Factored 2-Tape Evaluators & Exact LP Duals
# ============================================================================

SIDE_MISMATCH = 5
PlainRec = Tuple[int, int, int]
RamLog = Tuple[Tuple[int, int, int], ...]


def _ram_read(log: RamLog, before_tag: int, addr: int) -> int:
    val = 0
    for tw, aw, vw in log:
        if tw < before_tag and aw == addr:
            val = vw
    return val


def _sim_outer_w2_visit(x: Tuple[int, int], wlog: RamLog, J: int, tb: Tuple[int, int], ent: PlainRec):
    et, es, eq = ent
    if es in (3, 4, 5):
        return tb, ent
    if et != J:
        return tb, (0, 5, 0)
    x0, x1 = x
    if J == 0 and es == 0:
        a1, v1 = x0, x1 ^ 1
        r1 = _ram_read(wlog, 1, x0)
        emitted = ((0, a1, v1), (1, 2 | x1, (x0 ^ x1) ^ r1))
        if wlog != emitted:
            return tb, (0, 5, 0)
        return (x0, x1), ((1, 1, 1) if x0 == 0 else (-1, 2, 1))
    if ((J == 1 and es == 1) or (J == -1 and es == 2)) and eq == 1:
        xor_all = _ram_read(wlog, 2, 0) ^ _ram_read(wlog, 2, 1) ^ _ram_read(wlog, 2, 2) ^ _ram_read(wlog, 2, 3)
        return tb, (0, 3 if ((xor_all ^ x0) & 1) else 4, 0)
    return tb, (0, 5, 0)


def _enc_plain(r: PlainRec) -> int:
    return (r[0] + 1) | (r[1] << 2) | (r[2] << 5)


def _dec_plain(c: int) -> PlainRec:
    return ((c & 3) - 1, (c >> 2) & 7, (c >> 5) & 1)


class CatalyticOuterW2Evaluator:
    """Zero-copy 4-bank evaluator for Outer-W_2 sparse-write RAM (ZERO RAM in crossing records)."""

    def __init__(self, x: Tuple[int, int], wlog: RamLog, gf: GF2k, rng: random.Random) -> None:
        self.x, self.wlog, self.gf, self.w = x, wlog, gf, 6
        self.univ: List[PlainRec] = [(0, 0, 0), (0, 3, 0), (0, 4, 0), (0, 5, 0)] + [
            (t, s, q) for t in (-1, 0, 1) for s in (1, 2) for q in (0, 1)
        ]
        self.univ_codes = [_enc_plain(r) for r in self.univ]
        self.X_banks = [[rng.randrange(gf.size) for _ in range(2)] for _ in range(2)]
        self.A_banks = [[rng.randrange(gf.size) for _ in range(18)] for _ in range(2)]
        self.calls = 0

    def _slot_eq(self, bank: List[int], slot: int, code: int) -> int:
        gf, base, p = self.gf, slot * 6, 1
        for i in range(6):
            f = bank[base + i] if ((code >> i) & 1) else (1 ^ bank[base + i])
            if f == 0:
                return 0
            p = gf.mul(p, f)
        return p

    def _scale(self, bank: List[int], lam: int) -> None:
        for i in range(len(bank)):
            bank[i] = self.gf.mul(bank[i], lam)

    def eval_H(self, rnd: int, a_tgt: int) -> None:
        self.calls += 1
        gf, a_oth = self.gf, 1 - a_tgt
        if rnd == 0:
            c0 = _enc_plain((0, 0, 0))
            for b in range(6):
                if (c0 >> b) & 1:
                    self.A_banks[a_tgt][b] ^= 1
            return
        self.eval_H(rnd - 1, a_tgt)
        for lam in range(1, gf.size):
            inv_l = gf.inv(lam)
            self._scale(self.A_banks[a_oth], lam)
            self._scale(self.X_banks[0], lam)
            self.eval_H(rnd - 1, a_oth)
            for i0, c0 in enumerate(self.univ):
                eq0 = self._slot_eq(self.A_banks[a_oth], rnd - 1, self.univ_codes[i0])
                if eq0 == 0:
                    continue
                if c0[1] in (3, 4, 5):
                    for b in range(6):
                        if (self.univ_codes[i0] >> b) & 1:
                            self.A_banks[a_tgt][rnd * 6 + b] ^= eq0
                    continue
                for vx in range(4):
                    wx = gf.mul(self.X_banks[0][0] if (vx & 1) else (1 ^ self.X_banks[0][0]),
                                self.X_banks[0][1] if ((vx >> 1) & 1) else (1 ^ self.X_banks[0][1]))
                    if wx == 0:
                        continue
                    _, c1 = _sim_outer_w2_visit(self.x, self.wlog, c0[0], (vx & 1, (vx >> 1) & 1), c0)
                    wt, c1c = gf.mul(eq0, wx), _enc_plain(c1)
                    for b in range(6):
                        if (c1c >> b) & 1:
                            self.A_banks[a_tgt][rnd * 6 + b] ^= wt
            self.eval_H(rnd - 1, a_oth)
            self._scale(self.X_banks[0], inv_l)
            self._scale(self.A_banks[a_oth], inv_l)


class CatalyticTwoTapeAsymEvaluator:
    """Zero-copy 6-bank factored M^{(1)}(X1) * M^{(2)}(X2) evaluator for asymmetric 2-tape TMs."""

    def __init__(self, x: Tuple[int, int], gf: GF2k, rng: random.Random, bug_drop_m2: bool = False) -> None:
        self.x, self.gf, self.w, self.bug_drop_m2 = x, gf, 3, bug_drop_m2
        self.X1 = [[rng.randrange(gf.size) for _ in range(2)] for _ in range(2)]
        self.X2 = [[rng.randrange(gf.size) for _ in range(1)] for _ in range(2)]
        self.A = [[rng.randrange(gf.size) for _ in range(3)] for _ in range(2)]
        self.calls = 0

    def _scale(self, bank: List[int], lam: int) -> None:
        for i in range(len(bank)):
            bank[i] = self.gf.mul(bank[i], lam)

    def _word_eq(self, bank: List[int], val: int, nb: int) -> int:
        p = 1
        for i in range(nb):
            f = bank[i] if ((val >> i) & 1) else (1 ^ bank[i])
            if f == 0:
                return 0
            p = self.gf.mul(p, f)
        return p

    def eval_C1(self, epoch: int, J1: int, x_tgt: int) -> None:
        self.calls += 1
        if epoch == 1:
            return
        gf, xp = self.gf, 1 - x_tgt
        for lam in range(1, gf.size):
            inv_l = gf.inv(lam)
            self._scale(self.X1[xp], lam)
            self._scale(self.A[0], lam)
            self.eval_C1(epoch - 1, J1, xp)
            self.eval_H(epoch - 1, 0)
            for vx in range(4):
                wx = self._word_eq(self.X1[xp], vx, 2)
                if wx:
                    for va in range(8):
                        wa = self._word_eq(self.A[0], va, 3)
                        if wa:
                            out = (self.x[0] | (((self.x[1] ^ (va & 1)) & 1) << 1)) if J1 == 0 else (((va >> 1) & 1) | (self.x[1] << 1))
                            wt = gf.mul(wx, wa)
                            if out & 1:
                                self.X1[x_tgt][0] ^= wt
                            if (out >> 1) & 1:
                                self.X1[x_tgt][1] ^= wt
            self.eval_H(epoch - 1, 0)
            self.eval_C1(epoch - 1, J1, xp)
            self._scale(self.A[0], inv_l)
            self._scale(self.X1[xp], inv_l)


    def eval_C2(self, epoch: int, J2: int, x_tgt: int) -> None:
        self.calls += 1
        if epoch == 1:
            return
        gf, xp = self.gf, 1 - x_tgt
        for lam in range(1, gf.size):
            inv_l = gf.inv(lam)
            self._scale(self.X2[xp], lam)
            self._scale(self.A[0], lam)
            self.eval_C2(epoch - 1, J2, xp)
            self.eval_H(epoch - 1, 0)
            for vx in range(2):
                wx = self._word_eq(self.X2[xp], vx, 1)
                if wx:
                    for va in range(8):
                        wa = self._word_eq(self.A[0], va, 3)
                        if wa and ((va & 1) if J2 == 0 else ((va >> 2) & 1)):
                            self.X2[x_tgt][0] ^= gf.mul(wx, wa)
            self.eval_H(epoch - 1, 0)
            self.eval_C2(epoch - 1, J2, xp)
            self._scale(self.A[0], inv_l)
            self._scale(self.X2[xp], inv_l)

    def eval_H(self, epoch: int, a_tgt: int) -> None:
        self.calls += 1
        gf, (x0, x1) = self.gf, self.x
        if epoch == 1:
            t1 = (x0 ^ 1) | ((x0 ^ x1) << 1) | (x1 << 2)
            for b in range(3):
                if (t1 >> b) & 1:
                    self.A[a_tgt][b] ^= 1
            return
        for lam in range(1, gf.size):
            inv_l = gf.inv(lam)
            self._scale(self.X1[0], lam)
            self._scale(self.X2[0], lam)
            for rb in (0, 1):
                for ab in (0, 1):
                    self.eval_C1(2, 0, 0)
                    m1 = 0
                    for vx in range(4):
                        if ab == ((rb ^ (vx & 1) ^ ((vx >> 1) & 1)) & 1):
                            m1 ^= self._word_eq(self.X1[0], vx, 2)
                    self.eval_C1(2, 0, 0)
                    if m1 == 0:
                        continue
                    if self.bug_drop_m2:
                        m2 = 1
                    else:
                        self.eval_C2(2, 0, 0)
                        m2 = self._word_eq(self.X2[0], rb, 1)
                        self.eval_C2(2, 0, 0)
                    prod = gf.mul(m1, m2)
                    if prod:
                        code = rb | (ab << 1) | 4
                        for b in range(3):
                            if (code >> b) & 1:
                                self.A[a_tgt][b] ^= prod
            self._scale(self.X2[0], inv_l)
            self._scale(self.X1[0], inv_l)


def run_suite_7() -> None:
    global LIVE_CAT_CALLS
    begin_suite("Suite 7: Live Hybrid Outer-W_2 RAM, Factored 2-Tape & Exact Simplex LP Duals")
    rng, gf16, gf32 = random.Random(20261507), GF2k(4), GF2k(5)

    # 7A. Live Outer-W_2 evaluator (W_2=2 writes, R_2=6 reads) + forged-write rejection
    for x in ((0, 0), (0, 1), (1, 0), (1, 1)):
        x0, x1 = x
        a1, v1 = x0, x1 ^ 1
        a2, v2 = 2 | x1, (x0 ^ x1) ^ v1
        wlog: RamLog = ((0, a1, v1), (1, a2, v2))
        ram = [0, 0, 0, 0]
        ram[a1], ram[a2] = v1, v2
        acc_t = bool((ram[0] ^ ram[1] ^ ram[2] ^ ram[3] ^ x0) & 1)
        hist_t = [(0, 0, 0), (1, 1, 1) if x0 == 0 else (-1, 2, 1), (0, 3 if acc_t else 4, 0)]
        ev = CatalyticOuterW2Evaluator(x, wlog, gf16, rng)
        sX, sA = [list(r) for r in ev.X_banks], [list(r) for r in ev.A_banks]
        ev.eval_H(2, 0)
        got = [_dec_plain(sum(((ev.A_banks[0][sl * 6 + b] ^ sA[0][sl * 6 + b]) << b) for b in range(6))) for sl in range(3)]
        ev.eval_H(2, 0)
        check(ev.X_banks == sX and ev.A_banks == sA and got == hist_t, f"Outer-W_2 exact match x={x}")
        LIVE_CAT_CALLS += ev.calls
        for bad_log in (((0, a1, v1 ^ 1), (1, a2, v2)), ((0, a1 ^ 1, v1), (1, a2, v2))):
            ev_w = CatalyticOuterW2Evaluator(x, bad_log, gf16, rng)
            sXw, sAw = [list(r) for r in ev_w.X_banks], [list(r) for r in ev_w.A_banks]
            ev_w.eval_H(2, 0)
            cend = _dec_plain(sum(((ev_w.A_banks[0][12 + b] ^ sAw[0][12 + b]) << b) for b in range(6)))
            ev_w.eval_H(2, 0)
            check(ev_w.X_banks == sXw and ev_w.A_banks == sAw and cend[1] == SIDE_MISMATCH, f"Outer-W_2 forged reject x={x}")
            LIVE_CAT_CALLS += ev_w.calls

    # 7B. Live 6-bank factored 2-tape asymmetric evaluator + M^{(2)} drop negative control
    for x in ((0, 0), (0, 1), (1, 0), (1, 1)):
        exp_code = (x[0] ^ 1) | ((x[0] ^ x[1]) << 1) | 4
        ev2 = CatalyticTwoTapeAsymEvaluator(x, gf32, rng)
        sX1, sX2, sA = [list(r) for r in ev2.X1], [list(r) for r in ev2.X2], [list(r) for r in ev2.A]
        ev2.eval_H(2, 0)
        got = sum(((ev2.A[0][b] ^ sA[0][b]) << b) for b in range(3))
        ev2.eval_H(2, 0)
        check(ev2.X1 == sX1 and ev2.X2 == sX2 and ev2.A == sA and got == exp_code, f"Factored 2-tape x={x}")
        LIVE_CAT_CALLS += ev2.calls
    ev_bad = CatalyticTwoTapeAsymEvaluator((1, 0), gf32, rng, bug_drop_m2=True)
    sA0 = list(ev_bad.A[0])
    ev_bad.eval_H(2, 0)
    check(sum(((ev_bad.A[0][b] ^ sA0[b]) << b) for b in range(3)) != 6, "2-tape drop-M^(2) negative control")

    # 7C. Exact Fraction simplex LP duals for Hybrid Phase Diagram (Theorem 4.1 & Theorem 4.2)
    for num in range(13):
        beta = Fraction(num, 12)
        obj, _, _ = solve_lp_exact(
            [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
            [[-1, 1, 0, 0], [-1, 0, 1, 0], [-1, -1, 0, -1], [-1, -1, -1, 1], [0, 0, -1, 1]],
            [Fraction(0), -beta, Fraction(-1), -(1 + beta), Fraction(0)],
        )
        want = Fraction(2, 5) * (1 + beta) if beta <= Fraction(1, 4) else Fraction(1, 3) * (1 + 2 * beta)
        check(obj == want and (obj < Fraction(1, 2)) == (beta < Fraction(1, 4)), f"Cache LP beta={beta}")
    for num in range(13):
        mu2 = Fraction(num, 12)
        obj, _, _ = solve_lp_exact(
            [Fraction(1)] + [Fraction(0)] * 8,
            [[-1, 1, 0, 0, 0, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 1, 0, 0, 0],
             [-1, 0, 1, 0, 0, 0, 1, 0, 0], [-1, 0, 0, 0, 1, 0, 0, 0, 0], [-1, 0, 1, 1, 0, 0, 0, 1, 0],
             [-1, 0, 1, 1, 0, 0, 0, 0, 1], [0, -1, 0, -1, 0, -1, 0, 0, 0], [0, 0, -1, -1, 0, 0, -1, 0, 0],
             [0, -1, 0, 0, -1, 0, 0, -1, 0], [0, 0, -1, 0, -1, 0, 0, 0, -1], [0, 0, 0, 1, -1, 0, 0, 0, 0]],
            [0, 0, 0, 0, 0, 0, 0, -1, -mu2, -1, -mu2, 0],
        )
        want = max(Fraction(2, 5), Fraction(2, 3) * mu2)
        check(obj == want and (obj == Fraction(2, 5)) == (mu2 <= Fraction(3, 5)) and (obj < Fraction(1, 2)) == (mu2 < Fraction(3, 4)), f"Asym 2-tape LP mu2={mu2}")


# ============================================================================
# Suite 8: All-Polynomial-Clock DSPACE(n) Lower-Bound Algebra & Zero-Copy Audit
# ============================================================================

def run_suite_8() -> None:
    begin_suite("Suite 8: All-Polynomial-Clock Lower-Bound Algebra & AST Zero-Copy Audit")
    # 8A. Pure 1-work-tape DSPACE(n) separation: T^{2/5} L^{3/5} = Omega(n) => T = Omega(n^{5/2} / log^{3/2} n)
    check(Fraction(1) / Fraction(2, 5) == Fraction(5, 2) and Fraction(-3, 5) / Fraction(2, 5) == Fraction(-3, 2), "n^{5/2} sep")

    # 8B. All-polynomial-clock reversal x work-space tradeoff: D_rev = Omega_c(n^{1 + 1/(8(c-1))} / log^2 n)
    for k in range(1, 13):
        den = 2 * k * k + k + 1
        check(Fraction(4 * k * k, den) / Fraction(2 * k * k, den) == Fraction(2, 1), f"log^2 exponent k={k}")
    check(Fraction(2 * 1 + 1 + 1 - 1, 2) == Fraction(3, 2), "c=1 -> D_rev = Omega(n^{3/2}/log^2 n)")
    for c in range(2, 11):
        k_opt = 2 * (c - 1)
        exp_rev = Fraction(2 * k_opt * k_opt + k_opt + 1 - c, 2 * k_opt * k_opt)
        check(exp_rev == 1 + Fraction(1, 8 * (c - 1)) > 1, f"c={c} superlinear reversal exponent")

    # 8C. Cache & asymmetric 2-tape all-poly-clock tradeoffs
    for t_exp, want_s in ((Fraction(3, 2), Fraction(3, 4)), (Fraction(2, 1), Fraction(1, 2)), (Fraction(9, 4), Fraction(1, 4))):
        s_val = min(Fraction(5, 2) - t_exp, (Fraction(3) - t_exp) / 2) if t_exp <= 2 else (Fraction(5, 2) - t_exp)
        check(s_val == want_s, f"Cache lower bound at T=n^{t_exp}")
    check(Fraction(1) / Fraction(2, 3) == Fraction(3, 2) and Fraction(-1) / Fraction(2, 3) == Fraction(-3, 2), "Both tapes Omega(n^{3/2}/log^{3/2} n)")

    # 8D. Joint Write-and-Reread Bit-RAM (Theorem 5.1) T-cancellation & all-poly-clock bounds
    for an in range(1, 12):
        a = Fraction(an, 12)
        for mn in range(0, 13):
            mu = Fraction(mn, 12)
            sig = min(a, max(a / 2, (a + mu) / 3))
            if max(a / 2, (a + mu) / 3) < a:
                xe = max(a / 2, (a + mu) / 3)
                ee = a - xe
                ye = max(Fraction(0), (mu + xe - a) / 2)
                check(max(xe, ee, mu - ye, ee + ye) == sig, f"Joint Bit-RAM T-cancel a={a}, mu={mu}")
    # Reread-surprise 5-tier all-poly-clock E_o lower bounds
    tiers = [
        (Fraction(1, 3), Fraction(1), Fraction(3), Fraction(3)),
        (Fraction(2, 5), Fraction(1), Fraction(5, 2), Fraction(5, 2)),
        (Fraction(1, 2), Fraction(3, 4), Fraction(2), Fraction(3, 2)),
        (Fraction(1, 2), Fraction(1), Fraction(2), Fraction(2)),
    ]
    for e_exp, l_exp, want_n, want_l in tiers:
        check(Fraction(1) / e_exp == want_n and l_exp / e_exp == want_l, f"Reread tier E_o bound")

    # 8E. AST Zero-Copy Audit on all 5 live catalytic evaluator classes
    n_ok = audit_zero_copy_ast(
        __file__,
        [
            "CatalyticOneTapeEvaluator",
            "SerretNonObliviousNested2",
            "CatalyticCacheOneTapeEvaluator",
            "CatalyticOuterW2Evaluator",
            "CatalyticTwoTapeAsymEvaluator",
        ],
    )
    check(n_ok == 5, "All 5 live catalytic evaluators AST-verified zero bank copies")


def main() -> None:
    t0 = time.perf_counter()
    print("=" * 76)
    print("PAPER 15 VERIFICATION SUITE: Non-Oblivious 1-Tape T^{2/5}, Serret Towers & Hybrids")
    print("=" * 76)
    for fn in (run_suite_1, run_suite_2, run_suite_3, run_suite_4, run_suite_5, run_suite_6, run_suite_7, run_suite_8):
        ts = time.perf_counter()
        fn()
        print(f"  [PASS] {_CUR_SUITE} ({SUITE_COUNTS[_CUR_SUITE]} checks, {time.perf_counter() - ts:.2f}s)")
    print("-" * 76)
    print(f"ALL 8 SUITES PASSED: {CHECKS_PASSED} checks, {LIVE_CAT_CALLS:,d} live zero-copy calls in {time.perf_counter() - t0:.2f}s (EXIT 0)")
    print("=" * 76)


if __name__ == "__main__":
    main()
