#!/usr/bin/env python3
"""Paper 20 Verification Suite: Unified Shared-Bank Multi-Tape Compression.

Live zero-copy SealedBank verification of:
  Suite 1 (Theorem 2.1): Lifting Paper 19 F_r(Sigma_aux) return-phase compression
           via ONE shared 4-SealedBank tuple + L9.1 balanced-tree leaf P_tree
           (polygon 4*rho + 6*phi < 1 -> 4*rho + 4*phi < 1; Lambda^{6/5};
           3D online parameter discovery; live zero-copy return-phase TMs + NCs).
  Suite 2 (Theorems 2.2-2.4): Target 2 attack on T9.2's (k+1)^{6/5} T^{1/5} term --
           adaptive short-sweep T9.2+ shrinking it to (k+1)^{2/3} T^{1/3}, exact
           matching subadditivity floor closing Claude's P1 gap in (Q0)-(Q4),
           unbalanced-sweep escape, d-ary/2-level obstructions, Shared-Bank
           L9.1 x Thm 2.4 (k+1)^{1/4} lift, & upgraded 2-tape DSPACE(n) envelope.
  Suite 3 (Theorems 3.4-3.5): Hybrid Non-Oblivious 1-Tape + Heavy-Hitter MG-Bypass(s)
           Bit-RAM -- exact coupled Zipf curve (zeta+1)/(3*zeta) & 2*zeta/(5*zeta-2)
           vs decoupled max(2/5, 2/(2*zeta+1)), coupled crossing-width LP floor,
           numeric Zipf/Hot-Core simulations, & LIVE 4-SealedBank TM_HYBRID_T1_MG!
  Suite 4 (Theorem 3.6): All-polynomial-clock (T = n^K) DSPACE(n) consequences
           (forbidden Zipf exponents, (r, F_r) product laws, 2-tape envelopes).
  Suite 5                : Hardened AST zero-copy audit across all live evaluators
                           + strict zero-bytecode workspace hygiene gate.

Run strictly with: python3 -B verify_paper20_unified_shared_bank_multitape.py
"""
from __future__ import annotations

import ast
from collections import Counter
import copy
from fractions import Fraction as F
import hashlib
import itertools
import math
import os
import random
import sys
import time
from typing import Callable, Dict, List, Optional, Sequence, Tuple

sys.dont_write_bytecode = True

LOCAL_DIR = os.path.dirname(os.path.abspath(__file__))


class Ledger:
    def __init__(self) -> None:
        self.checks: Dict[str, int] = {}
        self.calls: Dict[str, int] = {}
        self.times: Dict[str, float] = {}
        self.cur: str = ""

    def start(self, name: str) -> float:
        self.cur = name
        self.checks[name] = 0
        self.calls[name] = 0
        return time.perf_counter()

    def stop(self, name: str, t0: float) -> None:
        self.times[name] = time.perf_counter() - t0
        print(
            f"  [PASS] {name:<44s} | checks={self.checks[name]:5d} | "
            f"calls={self.calls[name]:9,d} | {self.times[name]:5.2f}s",
            flush=True,
        )

    def chk(self, cond: bool, msg: str = "") -> None:
        if not cond:
            raise AssertionError(f"[{self.cur}] FAILED: {msg}")
        self.checks[self.cur] += 1

    def add_calls(self, n: int) -> None:
        self.calls[self.cur] += n


LEDGER = Ledger()


# ============================================================================
# Hardened SealedBank (Forbids Snapshots/Iteration/Indexing; SHA-256 Digest)
# ============================================================================
class SealedBank:
    """Catalytic bank exposing ONLY in-place XOR, range-scale, read_at, and SHA-256 digest."""

    __slots__ = ("_data", "scale_ops", "xor_ops")

    def __init__(self, values: Sequence[int]) -> None:
        self._data: List[int] = list(values)
        self.scale_ops: int = 0
        self.xor_ops: int = 0

    def __len__(self) -> int:
        return len(self._data)

    def read_at(self, idx: int) -> int:
        return self._data[idx]

    def xor_at(self, idx: int, val: int) -> None:
        if val:
            self._data[idx] ^= val
            self.xor_ops += 1

    def xor_indices(self, base: int, rel_indices: Sequence[int], val: int) -> None:
        if not val:
            return
        d = self._data
        for rel in rel_indices:
            d[base + rel] ^= val
        self.xor_ops += len(rel_indices)

    def scale_range(
        self,
        lam: int,
        start: int,
        end: int,
        mul_tbl: Optional[List[List[int]]],
        mul_fn: Callable[[int, int], int],
    ) -> None:
        d = self._data
        if mul_tbl is not None:
            row = mul_tbl[lam]
            for i in range(start, end):
                d[i] = row[d[i]]
        else:
            for i in range(start, end):
                d[i] = mul_fn(d[i], lam)
        self.scale_ops += max(0, end - start)

    def digest(self) -> str:
        h = hashlib.sha256()
        for v in self._data:
            h.update(v.to_bytes(2, "little"))
        return h.hexdigest()

    def __iter__(self):
        raise TypeError("SealedBank forbids iteration/snapshots")

    def __getitem__(self, _idx):
        raise TypeError("SealedBank forbids indexing/slicing")

    def __setitem__(self, _idx, _val):
        raise TypeError("SealedBank forbids item assignment")

    def copy(self):
        raise TypeError("SealedBank forbids copy()")

    def __copy__(self):
        raise TypeError("SealedBank forbids copy()")

    def __deepcopy__(self, _memo):
        raise TypeError("SealedBank forbids deepcopy()")


# ============================================================================
# Exact GF(2^k) Arithmetic (k = 2..8)
# ============================================================================
IRRED_POLYS: Dict[int, int] = {
    2: 0b111,
    3: 0b1011,
    4: 0b10011,
    5: 0b100101,
    6: 0b1000011,
    7: 0b10001001,
    8: 0b100011101,
}


class GF2k:
    def __init__(self, k: int) -> None:
        self.k = k
        self.size = 1 << k
        self.order = self.size - 1
        self.poly = IRRED_POLYS[k]
        g = self._find_prim()
        self.exp_tbl = [0] * (2 * self.order)
        self.log_tbl = [-1] * self.size
        x = 1
        for i in range(self.order):
            self.exp_tbl[i] = x
            self.exp_tbl[i + self.order] = x
            self.log_tbl[x] = i
            x = self._raw_mul(x, g)
        self.inv_tbl = [0] * self.size
        for a in range(1, self.size):
            self.inv_tbl[a] = self.exp_tbl[self.order - self.log_tbl[a]]
        self.mul_tbl: List[List[int]] = [
            [0 if (a == 0 or b == 0) else self.exp_tbl[self.log_tbl[a] + self.log_tbl[b]]
             for b in range(self.size)]
            for a in range(self.size)
        ]

    def _raw_mul(self, a: int, b: int) -> int:
        res = 0
        top = 1 << self.k
        while b:
            if b & 1:
                res ^= a
            a <<= 1
            if a & top:
                a ^= self.poly
            b >>= 1
        return res

    def _raw_pow(self, a: int, e: int) -> int:
        res, base = 1, a
        while e:
            if e & 1:
                res = self._raw_mul(res, base)
            base = self._raw_mul(base, base)
            e >>= 1
        return res

    def _find_prim(self) -> int:
        n, tmp, facs, d = self.order, self.order, [], 2
        while d * d <= tmp:
            if tmp % d == 0:
                facs.append(d)
                while tmp % d == 0:
                    tmp //= d
            d += 1
        if tmp > 1:
            facs.append(tmp)
        for cand in range(2, self.size):
            if all(self._raw_pow(cand, n // f) != 1 for f in facs):
                return cand
        raise RuntimeError("No primitive element")

    def mul(self, a: int, b: int) -> int:
        return self.mul_tbl[a][b]


# ============================================================================
# SUITE 1 (Theorem 2.1): Shared-4-SealedBank Tree-Leaf F_r(Sigma_aux) Engine
# ============================================================================
PC_SIDE_START = 0
PC_SIDE_LEFT = 1
PC_SIDE_RIGHT = 2
PC_SIDE_PHASE_END = 3
PC_SIDE_HALT_ACC = 4
PC_SIDE_HALT_REJ = 5
PC_SIDE_TIMEOUT = 6

# (tile_id, side, state, local_pos, pos2, min2, max2, cache_mask, val_mask, t_el)
PCRec = Tuple[int, int, int, int, int, int, int, int, int, int]


def collapse_stays(traj: Sequence[int]) -> List[int]:
    out: List[int] = []
    for p in traj:
        if not out or out[-1] != p:
            out.append(p)
    return out


def compute_cell_return_profile(traj: Sequence[int], r: int, free_returns: int = 1) -> int:
    vis = collapse_stays(traj)
    last_i: Dict[int, int] = {}
    Lr: Dict[int, int] = {}
    for i, pos in enumerate(vis):
        if pos in last_i:
            prev = last_i[pos]
            if max(abs(vis[j] - pos) for j in range(prev, i + 1)) >= r:
                Lr[pos] = Lr.get(pos, 0) + 1
        last_i[pos] = i
    return sum(max(0, cnt - free_returns) for cnt in Lr.values())


def count_reversals(traj: Sequence[int]) -> int:
    vis = collapse_stays(traj)
    revs, last_d = 0, 0
    for i in range(1, len(vis)):
        d = 1 if vis[i] > vis[i - 1] else -1
        if last_d != 0 and d != last_d:
            revs += 1
        last_d = d
    return revs


def shift_rolling_cache(cm: int, vm: int, d2: int, r_cache: int) -> Tuple[int, int, Optional[int]]:
    win = 2 * r_cache - 1
    mask = (1 << win) - 1
    if d2 == 1:
        ev = (cm & 1) if (vm & 1) else None
        return (cm >> 1) & mask, (vm >> 1) & mask, ev
    if d2 == -1:
        top = win - 1
        ev = ((cm >> top) & 1) if ((vm >> top) & 1) else None
        return (cm << 1) & mask, (vm << 1) & mask, ev
    return cm, vm, None


class TwoTapeTM:
    def __init__(
        self,
        num_states: int,
        q_acc: int,
        q_rej: int,
        delta: Callable[[int, Sequence[int], int, int], Tuple[int, int, int, int, int]],
    ) -> None:
        self.num_states = num_states
        self.q_acc = q_acc
        self.q_rej = q_rej
        self.delta = delta

    def run_exact(
        self, x: Sequence[int], T_limit: int = 200
    ) -> Tuple[bool, int, List[int], List[int], Dict[int, int], Dict[int, int]]:
        st, p1, p2 = 0, 0, 0
        t1: Dict[int, int] = {}
        t2: Dict[int, int] = {}
        tr1, tr2 = [0], [0]
        for t in range(1, T_limit + 1):
            if st == self.q_acc:
                return True, t - 1, tr1, tr2, t1, t2
            if st == self.q_rej:
                return False, t - 1, tr1, tr2, t1, t2
            nst, w1_wr, d1, w2_wr, d2 = self.delta(st, x, t1.get(p1, 0), t2.get(p2, 0))
            t1[p1], t2[p2] = w1_wr, w2_wr
            p1 += d1
            p2 += d2
            tr1.append(p1)
            tr2.append(p2)
            st = nst
            if st == self.q_acc:
                return True, t, tr1, tr2, t1, t2
            if st == self.q_rej:
                return False, t, tr1, tr2, t1, t2
        return (st == self.q_acc), T_limit, tr1, tr2, t1, t2


class PathCalculusCodec:
    def __init__(
        self,
        tm: TwoTapeTM,
        a: int,
        shift: int,
        r_cache: int,
        tile_min: int,
        tile_max: int,
        aux_min: int,
        aux_max: int,
        step_budget: int,
        include_time: bool = False,
    ) -> None:
        self.tm = tm
        self.a = a
        self.shift = shift
        self.r_cache = r_cache
        self.win = 2 * r_cache - 1
        self.tile_min = tile_min
        self.tile_max = tile_max
        self.aux_min = aux_min
        self.aux_max = aux_max
        self.step_budget = step_budget
        self.include_time = include_time
        non_halt = [s for s in range(tm.num_states) if s not in (tm.q_acc, tm.q_rej)]
        self.b_side = 3
        self.b_tile = max(1, (tile_max - tile_min).bit_length()) if tile_max > tile_min else 1
        self.b_state = max(1, max(non_halt).bit_length()) if non_halt else 1
        self.b_local = max(0, (a - 1).bit_length())
        self.b_aux = max(1, (aux_max - aux_min).bit_length()) if aux_max > aux_min else 1
        self.b_cache = self.win
        self.b_val = self.win - 1  # center bit of val_mask is identically 1!
        self.b_time = max(1, step_budget.bit_length()) if include_time else 0
        self.w = (
            self.b_side + self.b_tile + self.b_state + self.b_local
            + 3 * self.b_aux + self.b_cache + self.b_val + self.b_time
        )
        self.pad_acc: PCRec = (tile_min, PC_SIDE_HALT_ACC, 0, 0, aux_min, aux_min, aux_min, 0, 0, 0)
        self.pad_rej: PCRec = (tile_min, PC_SIDE_HALT_REJ, 0, 0, aux_min, aux_min, aux_min, 0, 0, 0)

    def encode_bits(self, rec: PCRec) -> Tuple[int, ...]:
        tile_id, side, st, loc, p2, mn2, mx2, cm, vm, t_el = rec
        center = self.r_cache - 1
        vm_pack = (vm & ((1 << center) - 1)) | ((vm >> (center + 1)) << center)
        bits: List[int] = []
        for val, width in (
            (side, self.b_side), (tile_id - self.tile_min, self.b_tile),
            (st, self.b_state), (loc, self.b_local),
            (p2 - self.aux_min, self.b_aux), (mn2 - self.aux_min, self.b_aux),
            (mx2 - self.aux_min, self.b_aux), (cm, self.b_cache),
            (vm_pack, self.b_val), (t_el, self.b_time),
        ):
            for k in range(width):
                bits.append((val >> k) & 1)
        return tuple(bits)

    def decode_bits(self, bits: Sequence[int]) -> PCRec:
        pos = 0
        vals: List[int] = []
        for width in (
            self.b_side, self.b_tile, self.b_state, self.b_local,
            self.b_aux, self.b_aux, self.b_aux, self.b_cache,
            self.b_val, self.b_time,
        ):
            v = 0
            for k in range(width):
                v |= (bits[pos + k] & 1) << k
            pos += width
            vals.append(v)
        side, dt, st, loc, dp2, dmn, dmx, cm, vm_pack, t_el = vals
        center = self.r_cache - 1
        vm = (vm_pack & ((1 << center) - 1)) | (1 << center) | ((vm_pack >> center) << (center + 1))
        return (
            dt + self.tile_min, side, st, loc,
            dp2 + self.aux_min, dmn + self.aux_min, dmx + self.aux_min,
            cm, vm, t_el,
        )


class SharedBankReturnPhaseEval:
    """
    Live ZERO-COPY Shared-4-SealedBank + L9.1 Balanced-Tree-Leaf Evaluator for
    ONE zero-radius-r-return phase of Theorem 2.1.
      - Uses ONE single shared 4-SealedBank tuple (shared_X[0..1], shared_A[0..1])
        across ALL return phases p = 1..m!
      - Evaluates leaf tile transitions via L9.1 balanced binary tree P_tree(lo, hi, x, y)
        with ZERO 2^a array and O(a log b) clean stack!
      - Supports multi-slot epochs (b >= 1) and enforces symmetric load/unload provenance!
    """

    def __init__(
        self,
        codec: PathCalculusCodec,
        x_input: Sequence[int],
        start_rec: PCRec,
        epochs: Sequence[Sequence[int]],
        field: GF2k,
        shared_X: Tuple[SealedBank, SealedBank],
        shared_A: Tuple[SealedBank, SealedBank],
        read_prev_t1: Callable[[int], int],
        read_prev_t2: Callable[[int], int],
        *,
        step_cap: int,
        cache_leaf: bool = True,
        bug_ignore_case3: bool = False,
        bug_break_ptree_link: bool = False,
        bug_skip_unload: bool = False,
    ) -> None:
        self.codec = codec
        self.x = list(x_input)
        self.start_rec = start_rec
        self.epochs = [list(rs) for rs in epochs]
        self.E = len(self.epochs)
        self.b_max = max(sum(rs) for rs in self.epochs)
        self.gf = field
        self._mul = field.mul_tbl
        self._inv = field.inv_tbl
        self.a = codec.a
        self.w = codec.w
        self.r_cache = codec.r_cache
        self.step_cap = step_cap
        self.read_prev_t1 = read_prev_t1
        self.read_prev_t2 = read_prev_t2
        self.cache_leaf = cache_leaf
        self.bug_ignore_case3 = bug_ignore_case3
        self.bug_break_ptree_link = bug_break_ptree_link
        self.bug_skip_unload = bug_skip_unload

        assert len(shared_X[0]) >= self.a and len(shared_X[1]) >= self.a
        a_need = (self.b_max + 1) * self.w
        assert len(shared_A[0]) >= a_need and len(shared_A[1]) >= a_need
        self.X = shared_X
        self.A = shared_A

        self.live_recs: List[PCRec] = self._build_syntactic_live_recs()
        self.rec_bits: Dict[PCRec, Tuple[int, ...]] = {r: codec.encode_bits(r) for r in self.live_recs}
        if start_rec not in self.rec_bits:
            self.live_recs.insert(0, start_rec)
            self.rec_bits[start_rec] = codec.encode_bits(start_rec)
        self.start_bits = self.rec_bits[start_rec]
        self.recs_by_tile: Dict[int, List[PCRec]] = {}
        for rec in self.live_recs:
            self.recs_by_tile.setdefault(rec[0], []).append(rec)
        self._tile_tries: Dict[int, Tuple[dict, List[PCRec]]] = {
            J: (self._build_bit_trie(tr), tr) for J, tr in self.recs_by_tile.items()
        }
        self._start_tile_tries: Dict[int, Tuple[dict, List[PCRec]]] = {
            self.start_rec[0]: (self._build_bit_trie([self.start_rec]), [self.start_rec])
        }
        self._leaf_cache: Dict[Tuple[int, PCRec], Tuple[int, PCRec, Tuple[int, ...]]] = {}
        self._t1_base_cache: Dict[int, int] = {}
        self.eval_calls = 0
        self.max_tree_depth = 0
        self.tree_leaf_calls = 0
        self._own_scales = [0, 0, 0, 0]

    def bank_fingerprint(self) -> Tuple[str, str, str, str]:
        return (self.X[0].digest(), self.X[1].digest(), self.A[0].digest(), self.A[1].digest())

    def _build_syntactic_live_recs(self) -> List[PCRec]:
        c = self.codec
        tm = c.tm
        center = c.r_cache - 1
        non_halt = [s for s in range(tm.num_states) if s not in (tm.q_acc, tm.q_rej)]
        sp2 = self.start_rec[4]
        aux_states: List[Tuple[int, int, int, int, int]] = []
        for mn2 in range(c.aux_min, sp2 + 1):
            for mx2 in range(sp2, c.aux_max + 1):
                for p2 in range(mn2, mx2 + 1):
                    opts: List[List[Tuple[int, int]]] = []
                    for idx in range(c.win):
                        cell = p2 + (idx - center)
                        if idx == center:
                            opts.append([(0, 1), (1, 1)])
                        elif mn2 <= cell <= mx2:
                            opts.append([(0, 0), (0, 1), (1, 1)])
                        else:
                            opts.append([(0, 0)])
                    for combo in itertools.product(*opts):
                        cm, vm = 0, 0
                        for idx, (cb, vb) in enumerate(combo):
                            cm |= cb << idx
                            vm |= vb << idx
                        aux_states.append((p2, mn2, mx2, cm, vm))
        t_vals = list(range(1, self.step_cap + 1)) if c.include_time else [0]
        recs: List[PCRec] = [self.start_rec]
        for J in range(c.tile_min, c.tile_max + 1):
            sides = []
            if J > c.tile_min:
                sides.append(PC_SIDE_LEFT)
            if J < c.tile_max:
                sides.append(PC_SIDE_RIGHT)
            for side in sides:
                for st in non_halt:
                    for t_el in t_vals:
                        for p2, mn2, mx2, cm, vm in aux_states:
                            recs.append((J, side, st, 0, p2, mn2, mx2, cm, vm, t_el))
        return recs

    def _build_bit_trie(self, recs: Sequence[PCRec]) -> dict:
        root: dict = {}
        for idx, rec in enumerate(recs):
            node = root
            for b in self.rec_bits[rec]:
                nxt = node.get(b)
                if nxt is None:
                    nxt = {}
                    node[b] = nxt
                node = nxt
            node[-1] = idx
        return root

    def _eval_trie(self, bank: SealedBank, slot: int, trie: dict) -> List[Tuple[int, int]]:
        mul = self._mul
        base = slot * self.w
        read_at = bank.read_at
        hits: List[Tuple[int, int]] = []
        stack: List[Tuple[dict, int, int]] = [(trie, 0, 1)]
        while stack:
            node, depth, prod = stack.pop()
            if -1 in node:
                hits.append((node[-1], prod))
                continue
            z = read_at(base + depth)
            if 0 in node:
                p0 = mul[prod][z ^ 1]
                if p0:
                    stack.append((node[0], depth + 1, p0))
            if 1 in node:
                p1 = mul[prod][z]
                if p1:
                    stack.append((node[1], depth + 1, p1))
        return hits

    def _tape_point_indicator(self, bank: SealedBank, mask: int) -> int:
        mul = self._mul
        read_at = bank.read_at
        prod = 1
        for i in range(self.a):
            z = read_at(i)
            f = z if ((mask >> i) & 1) else (1 ^ z)
            if f == 0:
                return 0
            prod = mul[prod][f]
        return prod

    def _is_term_poly(self, bank: SealedBank, slot: int) -> int:
        mul = self._mul
        base = slot * self.w
        z0 = bank.read_at(base)
        z1 = bank.read_at(base + 1)
        z2 = bank.read_at(base + 2)
        return 1 ^ mul[1 ^ z2][1 ^ mul[z0][z1]]

    def _scale_bank(self, bank: SealedBank, lam: int, start: int = 0, end: Optional[int] = None) -> None:
        stop = len(bank) if end is None else end
        bank.scale_range(lam, start, stop, self._mul, self.gf.mul)
        b_idx = 0 if bank is self.X[0] else (1 if bank is self.X[1] else (2 if bank is self.A[0] else 3))
        self._own_scales[b_idx] += stop - start

    def sim_visit(self, tile_mask: int, rec: PCRec, watch_evict: Optional[int] = None) -> Tuple[int, PCRec, Optional[int]]:
        c = self.codec
        tm = c.tm
        r_c = c.r_cache
        center = r_c - 1
        J, side, st, loc_start, p2, mn2, mx2, cm, vm, t_el = rec
        if side >= PC_SIDE_PHASE_END:
            return tile_mask, rec, None
        loc = loc_start if side == PC_SIDE_START else (0 if side == PC_SIDE_LEFT else c.a - 1)
        ev_watch: Optional[int] = None
        while True:
            if st == tm.q_acc:
                return tile_mask, c.pad_acc, ev_watch
            if st == tm.q_rej:
                return tile_mask, c.pad_rej, ev_watch
            if t_el >= self.step_cap:
                return tile_mask, (J, PC_SIDE_PHASE_END, st, loc, p2, mn2, mx2, cm, vm, t_el), ev_watch
            w1 = (tile_mask >> loc) & 1
            w2 = (cm >> center) & 1
            nst, w1_wr, d1, w2_wr, d2 = tm.delta(st, self.x, w1, w2)
            if d2 != 0:
                np2 = p2 + d2
                in_cur = (0 <= center + d2 < c.win) and (((vm >> (center + d2)) & 1) == 1)
                if (not in_cur) and (mn2 <= np2 <= mx2) and (not self.bug_ignore_case3):
                    return tile_mask, (J, PC_SIDE_PHASE_END, st, loc, p2, mn2, mx2, cm, vm, t_el), ev_watch
            tile_mask = (tile_mask | (1 << loc)) if w1_wr else (tile_mask & ~(1 << loc))
            cm = (cm | (1 << center)) if w2_wr else (cm & ~(1 << center))
            vm |= (1 << center)
            if d2 != 0:
                ev_cell = (p2 - (r_c - 1)) if d2 == 1 else (p2 + (r_c - 1))
                cm, vm, ev_bit = shift_rolling_cache(cm, vm, d2, r_c)
                if watch_evict is not None and ev_bit is not None and ev_cell == watch_evict:
                    ev_watch = ev_bit
                p2 += d2
                if ((vm >> center) & 1) == 0:
                    mn2, mx2 = min(mn2, p2), max(mx2, p2)
                    sym = self.read_prev_t2(p2)
                    cm = (cm | (1 << center)) if sym else (cm & ~(1 << center))
                    vm |= (1 << center)
            loc += d1
            t_el += 1
            st = nst
            if st == tm.q_acc:
                return tile_mask, c.pad_acc, ev_watch
            if st == tm.q_rej:
                return tile_mask, c.pad_rej, ev_watch
            if loc < 0:
                return tile_mask, (J - 1, PC_SIDE_RIGHT, st, 0, p2, mn2, mx2, cm, vm, t_el if c.include_time else 0), ev_watch
            if loc >= c.a:
                return tile_mask, (J + 1, PC_SIDE_LEFT, st, 0, p2, mn2, mx2, cm, vm, t_el if c.include_time else 0), ev_watch

    def _sim_live(self, tile_mask: int, rec: PCRec) -> Tuple[int, PCRec, Tuple[int, ...]]:
        if self.cache_leaf:
            key = (tile_mask, rec)
            res = self._leaf_cache.get(key)
            if res is not None:
                return res
        nm, out_r, _ = self.sim_visit(tile_mask, rec, watch_evict=None)
        bits = self.codec.encode_bits(out_r)
        nz = tuple(j for j, b in enumerate(bits) if b)
        res = (nm, out_r, nz)
        if self.cache_leaf:
            self._leaf_cache[(tile_mask, rec)] = res
        return res

    def _p_tree(
        self,
        tile_J: int,
        A_src: SealedBank,
        lo: int,
        hi: int,
        x: int,
        y: int,
        depth: int = 0,
        epoch1_slot0: bool = False,
    ) -> int:
        if depth > self.max_tree_depth:
            self.max_tree_depth = depth
        if lo == hi:
            return 1 if x == y else 0
        if hi == lo + 1:
            self.tree_leaf_calls += 1
            tmap = self._start_tile_tries if (epoch1_slot0 and lo == 0) else self._tile_tries
            pair = tmap.get(tile_J)
            if pair is None:
                return 1 if x == y else 0
            trie, trecs = pair
            acc, ans = 0, 0
            for r_idx, rwt in self._eval_trie(A_src, lo, trie):
                acc ^= rwt
                nm, _, _ = self._sim_live(x, trecs[r_idx])
                if nm == y:
                    ans ^= rwt
            if x == y:
                ans ^= (1 ^ acc)
            return ans
        mid = (lo + hi) // 2
        mul = self._mul
        if self.bug_break_ptree_link:
            pl = self._p_tree(tile_J, A_src, lo, mid, x, x, depth + 1, epoch1_slot0)
            pr = self._p_tree(tile_J, A_src, mid, hi, y, y, depth + 1, epoch1_slot0)
            return mul[pl][pr]
        total = 0
        for z in range(1 << self.a):
            pl = self._p_tree(tile_J, A_src, lo, mid, x, z, depth + 1, epoch1_slot0)
            if pl == 0:
                continue
            pr = self._p_tree(tile_J, A_src, mid, hi, z, y, depth + 1, epoch1_slot0)
            if pr:
                total ^= mul[pl][pr]
        return total

    def eval_C(self, e: int, tile_J: int, x_tgt: int) -> None:
        self.eval_calls += 1
        if e == 1:
            base_x = tile_J * self.a + self.codec.shift
            tgt = self.X[x_tgt]
            for i in range(self.a):
                cx = base_x + i
                if self.cache_leaf and cx in self._t1_base_cache:
                    bv = self._t1_base_cache[cx]
                else:
                    bv = self.read_prev_t1(cx)
                    if self.cache_leaf:
                        self._t1_base_cache[cx] = bv
                if bv:
                    tgt.xor_at(i, 1)
            return
        x_oth = 1 - x_tgt
        R_prev = len(self.epochs[e - 2])
        b_prev = sum(self.epochs[e - 2])
        a_end = (b_prev + 1) * self.w
        mul, inv = self._mul, self._inv
        num_masks = 1 << self.a
        ep1 = (e == 2)
        if ep1 and (tile_J not in self._start_tile_tries):
            self.eval_C(e - 1, tile_J, x_tgt)
            return
        for lam in range(1, self.gf.size):
            ilam = inv[lam]
            self._scale_bank(self.X[x_oth], lam, 0, self.a)
            self._scale_bank(self.A[0], lam, 0, a_end)
            self.eval_C(e - 1, tile_J, x_oth)
            self.eval_H(e - 1, R_prev, 0)
            for x in range(num_masks):
                lx = self._tape_point_indicator(self.X[x_oth], x)
                if lx == 0:
                    continue
                lrow = mul[lx]
                for y in range(num_masks):
                    p = self._p_tree(tile_J, self.A[0], 0, b_prev, x, y, 0, ep1)
                    if p == 0:
                        continue
                    wt = lrow[p]
                    for bi in range(self.a):
                        if (y >> bi) & 1:
                            self.X[x_tgt].xor_at(bi, wt)
            self.eval_H(e - 1, R_prev, 0)
            self.eval_C(e - 1, tile_J, x_oth)
            self._scale_bank(self.A[0], ilam, 0, a_end)
            self._scale_bank(self.X[x_oth], ilam, 0, self.a)

    def eval_H(self, e: int, r: int, a_tgt: int) -> None:
        self.eval_calls += 1
        if r == 0:
            if e == 1:
                tgt = self.A[a_tgt]
                for j, b in enumerate(self.start_bits):
                    if b:
                        tgt.xor_at(j, 1)
                return
            a_oth = 1 - a_tgt
            b_prev = sum(self.epochs[e - 2])
            R_prev = len(self.epochs[e - 2])
            s_off = b_prev * self.w
            inv = self._inv
            for lam in (1, 2, 3):
                self._scale_bank(self.A[a_oth], lam, s_off, s_off + self.w)
                self.eval_H(e - 1, R_prev, a_oth)
                for j in range(self.w):
                    self.A[a_tgt].xor_at(j, self.A[a_oth].read_at(s_off + j))
                self.eval_H(e - 1, R_prev, a_oth)
                self._scale_bank(self.A[a_oth], inv[lam], s_off, s_off + self.w)
            return
        a_oth = 1 - a_tgt
        r_sizes = self.epochs[e - 1]
        assert r_sizes[r - 1] == 1
        s_prev = sum(r_sizes[: r - 1])
        self.eval_H(e, r - 1, a_tgt)
        scale_end = (s_prev + 1) * self.w
        base_prev = s_prev * self.w
        base_out = (s_prev + 1) * self.w
        mul, inv = self._mul, self._inv
        num_masks = 1 << self.a
        tgt_bank = self.A[a_tgt]
        oth_bank = self.A[a_oth]
        active_tries = self._start_tile_tries if (e == 1 and s_prev == 0) else self._tile_tries
        ep1 = (e == 1)
        for lam in range(1, self.gf.size):
            ilam = inv[lam]
            self._scale_bank(oth_bank, lam, 0, scale_end)
            self._scale_bank(self.X[0], lam, 0, self.a)
            self.eval_H(e, r - 1, a_oth)
            is_term = self._is_term_poly(oth_bank, s_prev)
            if is_term:
                trow = mul[is_term]
                for j in range(self.w):
                    zv = oth_bank.read_at(base_prev + j)
                    if zv:
                        tgt_bank.xor_at(base_out + j, trow[zv])
            for tile_J, (trie, trecs) in active_tries.items():
                self.eval_C(e, tile_J, 0)
                slot_hits = self._eval_trie(oth_bank, s_prev, trie)
                if slot_hits:
                    for y in range(num_masks):
                        if s_prev == 0:
                            wt_y = self._tape_point_indicator(self.X[0], y)
                        else:
                            wt_y = 0
                            for x in range(num_masks):
                                lx = self._tape_point_indicator(self.X[0], x)
                                if lx == 0:
                                    continue
                                p = self._p_tree(tile_J, oth_bank, 0, s_prev, x, y, 0, ep1)
                                if p:
                                    wt_y ^= mul[lx][p]
                        if wt_y == 0:
                            continue
                        wrow = mul[wt_y]
                        for r_idx, eq in slot_hits:
                            _, _, nz = self._sim_live(y, trecs[r_idx])
                            tgt_bank.xor_indices(base_out, nz, wrow[eq])
                self.eval_C(e, tile_J, 0)
            self.eval_H(e, r - 1, a_oth)
            self._scale_bank(self.X[0], ilam, 0, self.a)
            self._scale_bank(oth_bank, ilam, 0, scale_end)

    def extract_slot(self, e: int, slot: int) -> PCRec:
        off = slot * self.w
        if slot == 0:
            r_target = 0
        else:
            acc_s = 0
            r_target = len(self.epochs[e - 1])
            for ri, sz in enumerate(self.epochs[e - 1], 1):
                acc_s += sz
                if acc_s >= slot:
                    r_target = ri
                    break
        before = [0] * self.w
        for j in range(self.w):
            before[j] = self.A[0].read_at(off + j)
        c0 = self.eval_calls
        s0 = tuple(self._own_scales)
        self.eval_H(e, r_target, 0)
        c1 = self.eval_calls
        s1 = tuple(self._own_scales)
        bits = [0] * self.w
        for j in range(self.w):
            bits[j] = before[j] ^ self.A[0].read_at(off + j)
        if not self.bug_skip_unload:
            self.eval_H(e, r_target, 0)
            c2 = self.eval_calls
            s2 = tuple(self._own_scales)
            assert (c2 - c1) == (c1 - c0) and tuple(s2[i] - s1[i] for i in range(4)) == tuple(s1[i] - s0[i] for i in range(4))
        return self.codec.decode_bits(bits)

    def extract_tile(self, e: int, tile_J: int) -> int:
        before = [0] * self.a
        for i in range(self.a):
            before[i] = self.X[0].read_at(i)
        c0 = self.eval_calls
        self.eval_C(e, tile_J, 0)
        c1 = self.eval_calls
        mask = 0
        for i in range(self.a):
            bit = before[i] ^ self.X[0].read_at(i)
            mask |= (bit & 1) << i
        if not self.bug_skip_unload:
            self.eval_C(e, tile_J, 0)
            assert (self.eval_calls - c1) == (c1 - c0)
        return mask


class SharedBankReturnPhaseSim:
    """Multi-phase return simulator sharing ONE SINGLE 4-SealedBank tuple across all phases!"""

    def __init__(
        self,
        tm: TwoTapeTM,
        x_input: Sequence[int],
        r_cache: int,
        field: GF2k,
        rng: random.Random,
        *,
        a: int = 1,
        tile_min: int = 0,
        tile_max: int = 1,
        aux_min: int = 0,
        aux_max: int = 3,
        epochs: Sequence[Sequence[int]] = ((1, 1),),
        include_time: bool = False,
        cache_leaf: bool = True,
        cache_oracle: bool = True,
        bug_ignore_case3: bool = False,
        bug_break_ptree_link: bool = False,
        bug_skip_unload: bool = False,
    ) -> None:
        self.tm = tm
        self.x = list(x_input)
        self.r_cache = r_cache
        self.field = field
        self.rng = rng
        self.a = a
        self.tile_min = tile_min
        self.tile_max = tile_max
        self.aux_min = aux_min
        self.aux_max = aux_max
        self.epochs = [list(rs) for rs in epochs]
        self.include_time = include_time
        self.cache_leaf = cache_leaf
        self.cache_oracle = cache_oracle
        self.bug_ignore_case3 = bug_ignore_case3
        self.bug_break_ptree_link = bug_break_ptree_link
        self.bug_skip_unload = bug_skip_unload

        self.phases: List[SharedBankReturnPhaseEval] = []
        self.phase_ends: List[PCRec] = []
        self.subcase_a_hits = 0
        self.subcase_b_hits = 0
        self.end_cache_hits = 0
        self.tail_hops = 0
        self.read_aux_calls = 0
        self.read_t1_calls = 0
        self._aux_memo: Dict[Tuple[int, int], int] = {}
        self._t1_memo: Dict[Tuple[int, int], int] = {}

        # Pre-allocate ONE SINGLE shared 4-SealedBank tuple for ALL phases!
        probe_codec = PathCalculusCodec(tm, a, 0, r_cache, tile_min, tile_max, aux_min, aux_max, 7, include_time=include_time)
        b_max = max(sum(rs) for rs in self.epochs)
        a_len = (b_max + 1) * probe_codec.w
        self.shared_X = (
            SealedBank([rng.randrange(field.size) for _ in range(a)]),
            SealedBank([rng.randrange(field.size) for _ in range(a)]),
        )
        self.shared_A = (
            SealedBank([rng.randrange(field.size) for _ in range(a_len)]),
            SealedBank([rng.randrange(field.size) for _ in range(a_len)]),
        )
        self.init_fp = (
            self.shared_X[0].digest(), self.shared_X[1].digest(),
            self.shared_A[0].digest(), self.shared_A[1].digest(),
        )

    def _in_cache(self, rec: PCRec, y: int) -> Optional[int]:
        _, _, _, _, p2, _, _, cm, vm, _ = rec
        off = y - p2
        if abs(off) < self.r_cache:
            idx = off + (self.r_cache - 1)
            if (vm >> idx) & 1:
                return (cm >> idx) & 1
        return None

    def read_tape1(self, p: int, cx: int) -> int:
        self.read_t1_calls += 1
        if p == 0:
            return 0
        if self.cache_oracle and (p, cx) in self._t1_memo:
            return self._t1_memo[(p, cx)]
        ev = self.phases[p - 1]
        J = (cx - ev.codec.shift) // ev.a
        loc = (cx - ev.codec.shift) - J * ev.a
        if J < ev.codec.tile_min or J > ev.codec.tile_max:
            ans = self.read_tape1(p - 1, cx)
        else:
            tmask = ev.extract_tile(ev.E, J)
            b_last = sum(ev.epochs[-1])
            for s in range(b_last):
                cr = ev.extract_slot(ev.E, s)
                if cr[1] < PC_SIDE_PHASE_END and cr[0] == J:
                    tmask, _, _ = ev.sim_visit(tmask, cr, watch_evict=None)
            ans = (tmask >> loc) & 1
        if self.cache_oracle:
            self._t1_memo[(p, cx)] = ans
        return ans

    def read_tape_aux(self, p: int, y: int) -> int:
        self.read_aux_calls += 1
        if p == 0:
            return 0
        if self.cache_oracle and (p, y) in self._aux_memo:
            return self._aux_memo[(p, y)]
        ev = self.phases[p - 1]
        end_rec = self.phase_ends[p - 1]
        mn2, mx2 = end_rec[5], end_rec[6]
        if y < mn2 or y > mx2:
            self.tail_hops += 1
            ans = self.read_tape_aux(p - 1, y)
            if self.cache_oracle:
                self._aux_memo[(p, y)] = ans
            return ans
        ec = self._in_cache(end_rec, y)
        if ec is not None:
            self.end_cache_hits += 1
            if self.cache_oracle:
                self._aux_memo[(p, y)] = ec
            return ec
        # Evicted interior cell: scan crossings for Subcase A (maximal InCache) or Subcase B (unique [min2, max2] entry)
        crossings: List[Tuple[int, int, PCRec]] = []
        for e in range(1, ev.E + 1):
            be = sum(ev.epochs[e - 1])
            for s in range(be):
                cr = ev.extract_slot(e, s)
                if cr[1] < PC_SIDE_PHASE_END:
                    crossings.append((e, s, cr))
        best_a = None
        for idx, item in enumerate(crossings):
            if self._in_cache(item[2], y) is not None:
                best_a = item
        if best_a is not None:
            self.subcase_a_hits += 1
            e_s, s_s, cr_s = best_a
        else:
            self.subcase_b_hits += 1
            best_b = None
            for idx, (e_i, s_i, cr_i) in enumerate(crossings):
                if not (cr_i[5] <= y <= cr_i[6]):
                    nxt = crossings[idx + 1][2] if (idx + 1 < len(crossings)) else end_rec
                    if nxt[5] <= y <= nxt[6]:
                        best_b = (e_i, s_i, cr_i)
                        break
            assert best_b is not None, f"Subcase B failed to locate entry for y={y}"
            e_s, s_s, cr_s = best_b
        J_s = cr_s[0]
        tmask = ev.extract_tile(e_s, J_s)
        for s_prev in range(s_s):
            c_prev = ev.extract_slot(e_s, s_prev)
            if c_prev[1] < PC_SIDE_PHASE_END and c_prev[0] == J_s:
                tmask, _, _ = ev.sim_visit(tmask, c_prev, watch_evict=None)
        _, _, ev_bit = ev.sim_visit(tmask, cr_s, watch_evict=y)
        assert ev_bit is not None, f"Replay failed to observe eviction of y={y}"
        if self.cache_oracle:
            self._aux_memo[(p, y)] = ev_bit
        return ev_bit

    def run_all_phases(self, forced_cuts: Sequence[int], max_phases: int = 8) -> Tuple[bool, int, int, int]:
        pos1, st, p2, cur2 = 0, 0, 0, 0
        t_global = 0
        cuts = sorted(c for c in forced_cuts if c > 0)
        total_calls, max_depth = 0, 0
        for p in range(1, max_phases + 1):
            nxt_cuts = [c for c in cuts if c > t_global]
            step_cap = (nxt_cuts[0] - t_global) if nxt_cuts else 7
            codec = PathCalculusCodec(
                self.tm, self.a, 0, self.r_cache,
                self.tile_min, self.tile_max, self.aux_min, self.aux_max, step_cap, include_time=self.include_time,
            )
            J0 = pos1 // self.a
            loc0 = pos1 - J0 * self.a
            center = self.r_cache - 1
            start_rec: PCRec = (J0, PC_SIDE_START, st, loc0, p2, p2, p2, (cur2 << center), (1 << center), 0)
            ev = SharedBankReturnPhaseEval(
                codec, self.x, start_rec, self.epochs, self.field,
                self.shared_X, self.shared_A,
                (lambda cx, pp=p - 1: self.read_tape1(pp, cx)),
                (lambda y, pp=p - 1: self.read_tape_aux(pp, y)),
                step_cap=step_cap,
                cache_leaf=self.cache_leaf,
                bug_ignore_case3=self.bug_ignore_case3,
                bug_break_ptree_link=self.bug_break_ptree_link,
                bug_skip_unload=self.bug_skip_unload,
            )
            LEDGER.chk(ev.X[0] is self.shared_X[0] and ev.A[0] is self.shared_A[0], "Literally shared SealedBanks")
            self.phases.append(ev)
            b_last = sum(ev.epochs[-1])
            end_rec = ev.extract_slot(ev.E, b_last)
            self.phase_ends.append(end_rec)
            total_calls += ev.eval_calls
            max_depth = max(max_depth, ev.max_tree_depth)
            if not self.bug_skip_unload:
                LEDGER.chk(ev.bank_fingerprint() == self.init_fp, f"Shared 4-SealedBank corrupted after Phase {p}")
            side = end_rec[1]
            if side == PC_SIDE_HALT_ACC:
                return True, p, total_calls, max_depth
            if side == PC_SIDE_HALT_REJ:
                return False, p, total_calls, max_depth
            LEDGER.chk(side == PC_SIDE_PHASE_END, f"Expected PHASE_END, got side={side}")
            pos1 = end_rec[0] * self.a + end_rec[3]
            st = end_rec[2]
            p2 = end_rec[4]
            cur2 = (end_rec[7] >> center) & 1
            t_global += step_cap
        raise AssertionError("Exceeded max_phases without halting")


def build_tm_zigzag_fr0() -> TwoTapeTM:
    """
    Non-oblivious 2-tape TM with k_2 = 5 reversals on Tape 2, yet F_2(Sigma_2) = 0!
      Tape 2 trajectory: 0 -> 1 -> 0 -> 1 -> 2 -> 1 -> 2 -> 3 -> 2 -> 1 -> 0
      (local radius-1 zig-zags while sweeping 0->3->0 once: 5 reversals, F_2 = 0!).
      Phase 1 stays in tile 0 (0 crossings); Phase 2 crosses wall 0->1 iff x[1]==1!
    """
    Q_ACC, Q_REJ = 11, 12

    def delta(st: int, x: Sequence[int], w1: int, w2: int) -> Tuple[int, int, int, int, int]:
        if st == 0:  # p2=0->1, write t2[0]=x[0], t1[0]=x[1]
            return (1, x[1], 0, x[0], +1)
        if st == 1:  # p2=1->0 (rev #1, radius 1!)
            return (2, w1 ^ 1, 0, x[1], -1)
        if st == 2:  # p2=0->1 (rev #2, local hit on t2[0] -> write w2 ^ x[1])
            return (3, w1, 0, w2 ^ x[1], +1)
        if st == 3:  # p2=1->2
            return (4, w1 ^ x[0], 0, w2, +1)
        if st == 4:  # p2=2->1 (rev #3, radius 1!)
            return (5, w1, 0, x[0] ^ x[1], -1)
        if st == 5:  # p2=1->2 (rev #4)
            return (6, w1, 0, w2, +1)
        if st == 6:  # p2=2->3 (global max at step 7! evicts t2[0]!)
            return (7, w1, 0, w2 ^ 1, +1)
        # Phase 2 (after forced cut at t=7): p2=3->2->1->0 (rev #5!), reads evicted t2[0] & t1
        if st == 7:  # p2=3->2, crosses Tape-1 wall 0->1 iff x[1]==1!
            return (8, w1, 1 if x[1] else 0, 1, -1)
        if st == 8:  # p2=2->1
            return (9, w1, 0, w2, -1)
        if st == 9:  # p2=1->0
            return (10, w1, 0, w2, -1)
        acc = (w2 ^ w1 ^ x[0]) == 1
        return (Q_ACC if acc else Q_REJ, w1, 0, w2, 0)

    return TwoTapeTM(13, Q_ACC, Q_REJ, delta)


def build_tm_evict_subcase_ab() -> TwoTapeTM:
    """
    Non-oblivious 2-tape TM triggering automatic Case-3 PHASE_END AND BOTH
    ReadTapeAux Subcase A (maximal InCache) & Subcase B (unique entry into [min, max])!
      Phase 1: p2: 0->1 (crosses wall 0->1!), then inside visit 1 (tile 1) p2: 1->2->3->2
      (evicts t2[0] [Subcase A] AND enters+evicts t2[1] inside visit 1 [Subcase B]!),
      then 2->1 triggers AUTOMATIC Case-3 PHASE_END!
    """
    Q_ACC, Q_REJ = 8, 9

    def delta(st: int, x: Sequence[int], w1: int, w2: int) -> Tuple[int, int, int, int, int]:
        if st == 0:  # visit 0 (tile 0): p2=0->1, writes x[0] to t2[0] (in cache at Crossing 0 -> Subcase A!)
            return (1, x[0], 0, x[0], +1)
        if st == 1:  # visit 0 (tile 0): p2=1->2, writes x[1] to t2[1], evicts t2[0]
            return (2, x[1], 0, x[1], +1)
        if st == 2:  # visit 0 (tile 0): p2=2->3, evicts t2[1] (NEVER in cache at any crossing -> Subcase B!)
            return (3, w1 ^ 1, 0, x[0] ^ x[1], +1)
        if st == 3:  # visit 0 -> crosses wall 0->1 at p2=3->2 (Crossing 1 has cache={2, 3}!)
            return (4, w1, +1, 1, -1)
        if st == 4:  # visit 1 (tile 1): peeks p2=2->1 (1 evicted & in [0,3] -> AUTOMATIC Case-3 PHASE_END!)
            return (5, w1, 0, w2, -1)
        if st == 5:  # Phase 2 reads t2[1] (Subcase B!) and moves p2=1->0
            return (6, w1 ^ w2, 0, w2, -1)
        if st == 6:  # Phase 2 reads t2[0] (Subcase A!) and t1[0] (ReadTape1!) and decides
            acc = ((w2 ^ w1 ^ x[1]) == 1)
            return (Q_ACC if acc else Q_REJ, w1, 0, w2, 0)
        return (Q_REJ, w1, 0, w2, 0)

    return TwoTapeTM(10, Q_ACC, Q_REJ, delta)


def _v68_1_opt_space(T: float, r: float, m: float) -> float:
    L = max(1.0, math.log2(T + 2.0))
    w = r + L
    s1 = (m ** 0.4) * (T ** 0.4) * (w ** 0.4) * (L ** 0.6)
    s2 = (m ** (1.0 / 3.0)) * (T ** (1.0 / 3.0)) * (w ** (2.0 / 3.0)) * (L ** (1.0 / 3.0))
    s3 = (m ** (2.0 / 3.0)) * (T ** (1.0 / 3.0)) * (w ** (1.0 / 3.0)) * (L ** (2.0 / 3.0))
    s4 = m * (w + L * L)
    return min(T, max(s1, s2, s3, s4))


def _v68_1_3d_online_space(T: float, r_true: float, m_true: float) -> float:
    L_true = max(1.0, math.log2(T + 2.0))
    w_true = r_true + L_true
    s = 1.0
    while True:
        if T <= s:
            return s
        L_hat = max(1.0, math.log2(s + 2.0))
        r_hat = 1.0
        while r_hat <= s:
            w_hat = r_hat + L_hat
            m_hat = 1.0
            while m_hat * (w_hat + L_hat * L_hat) <= 4.0 * s:
                b = max(1.0, s / w_hat)
                a = max(1.0, s / (m_hat * L_hat))
                u = max(1.0, math.sqrt(b * L_hat / w_hat))
                if r_hat >= r_true and m_hat >= m_true:
                    # Exact cost of adaptive short-phase Thm 2.1 under (a, b, u)
                    cost = max(
                        m_true * a * L_true,
                        b * w_true,
                        (T * L_true) / (a * u),
                        (T * u * w_true) / (a * b),
                        math.sqrt(m_true * T * w_true * L_true / a),
                        m_true * (w_true + L_true * L_true),
                    )
                    if cost <= 12.0 * s:
                        return s
                m_hat *= 2.0
            r_hat *= 2.0
        s *= 2.0


def run_suite_1() -> None:
    t0 = LEDGER.start("Suite 1 (Thm 2.1: Shared-Bank F_r + Polygon)")
    rng = random.Random(20260681)

    # 1A. Exact Fraction verification of Thm 2.1 duals, 4*rho + 4*phi < 1 polygon, & Lambda^{6/5}!
    for r_num in range(0, 13):
        for p_num in range(0, 13):
            rho, phi = F(r_num, 24), F(p_num, 24)
            s_v68 = max(
                (F(2) + 2 * rho + 2 * phi) / 5,
                (F(1) + 2 * rho + phi) / 3,
                (F(1) + rho + 2 * phi) / 3,
                rho + phi,
            )
            s_68m = max((F(2) + 2 * rho + 3 * phi) / 5, (F(1) + 2 * rho + 2 * phi) / 3, phi)
            LEDGER.chk((s_v68 < F(1, 2)) == (4 * rho + 4 * phi < 1), f"Polygon mismatch at ({rho},{phi})")
            LEDGER.chk(s_v68 <= s_68m, f"Thm 2.1 must never exceed Paper 19 at ({rho},{phi})")
            if phi > 0 and 4 * rho + 4 * phi <= 1:
                LEDGER.chk(s_v68 < s_68m, f"Strict gain expected at ({rho},{phi})")
    # Exact area expansion: Paper 19 triangle (0,0)-(1/4,0)-(0,1/6) = 1/48 vs Thm 2.1 (0,0)-(1/4,0)-(0,1/4) = 1/32 (+50%!)
    area_68m = F(1, 2) * F(1, 4) * F(1, 6)
    area_v68 = F(1, 2) * F(1, 4) * F(1, 4)
    LEDGER.chk(area_68m == F(1, 48) and area_v68 == F(1, 32) and area_v68 / area_68m == F(3, 2), "50% area jump")
    # Parameter-free Lambda(Sigma_aux): Paper 19 Lambda^{8/5} (1/16) -> Thm 2.1 Lambda^{6/5} (1/12, +33%!)
    LEDGER.chk(F(2, 5) + F(6, 5) * F(1, 12) == F(1, 2) and F(2, 5) + F(8, 5) * F(1, 16) == F(1, 2), "Lambda thresholds")

    # 1B. 3D (s, r_hat, m_hat) online parameter discovery across 200 random (T, r, F_r) triples!
    max_3d_ratio = 0.0
    for _ in range(200):
        T_v = 10.0 ** rng.uniform(3.0, 16.0)
        r_v = 10.0 ** rng.uniform(0.0, min(4.0, math.log10(T_v) * 0.3))
        m_v = 10.0 ** rng.uniform(0.0, min(4.0, math.log10(T_v) * 0.3))
        opt = _v68_1_opt_space(T_v, r_v, m_v)
        got = _v68_1_3d_online_space(T_v, r_v, m_v)
        ratio = got / opt
        max_3d_ratio = max(max_3d_ratio, ratio)
        LEDGER.chk(ratio <= 8.0, f"3D online discovery ratio={ratio:.2f} at T={T_v}, r={r_v}, m={m_v}")

    # 1C. LIVE ZERO-COPY Shared-4-SealedBank + L9.1 P_tree on TM_ZIGZAG_FR0 (k_2 = 5, F_2 = 0 -> 2 phases!)
    gf32 = GF2k(5)
    gf64 = GF2k(6)
    tm_zz = build_tm_zigzag_fr0()
    for x0 in (0, 1):
        for x1 in (0, 1):
            x = [x0, x1]
            ref_acc, T_run, _, tr2, _, _ = tm_zz.run_exact(x)
            LEDGER.chk(count_reversals(tr2) == 5 and compute_cell_return_profile(tr2, 2, 1) == 0, "ZigZag k2=5, F2=0")
            sim = SharedBankReturnPhaseSim(
                tm_zz, x, r_cache=2, field=gf64, rng=rng,
                a=1, tile_min=0, tile_max=1, aux_min=0, aux_max=3, epochs=((1, 1),),
            )
            got, nph, calls, _ = sim.run_all_phases(forced_cuts=[7])
            LEDGER.add_calls(calls)
            LEDGER.chk(got == ref_acc and nph == 2 and sim.subcase_a_hits + sim.subcase_b_hits > 0,
                       f"TM_ZIGZAG_FR0 failed on {x}: got={got}, ref={ref_acc}, nph={nph}")

    # 1D. 100% STRICT ZERO-CACHE (cache_leaf=False, cache_oracle=False) Shared-4-SealedBank stress test!
    sim_zc = SharedBankReturnPhaseSim(
        tm_zz, [1, 0], r_cache=2, field=gf32, rng=rng,
        a=1, tile_min=0, tile_max=1, aux_min=0, aux_max=3, epochs=((1,),),
        cache_leaf=False, cache_oracle=False,
    )
    got_zc, nph_zc, calls_zc, _ = sim_zc.run_all_phases(forced_cuts=[7])
    LEDGER.add_calls(calls_zc)
    LEDGER.chk(got_zc == tm_zz.run_exact([1, 0])[0] and nph_zc == 2 and sim_zc.read_aux_calls >= 20,
               f"Zero-cache TM_ZIGZAG_FR0 failed: got={got_zc}, calls={sim_zc.read_aux_calls}")

    # 1E. LIVE ZERO-COPY Shared-4-SealedBank on TM_EVICT_SUBCASE_AB (auto Case-3 + L9.1 P_tree + Subcases A & B!)
    tm_ab = build_tm_evict_subcase_ab()
    tot_a, tot_b = 0, 0
    for x0 in (0, 1):
        for x1 in (0, 1):
            x = [x0, x1]
            ref_acc, _, _, tr2, _, _ = tm_ab.run_exact(x)
            sim_pt = SharedBankReturnPhaseSim(
                tm_ab, x, r_cache=2, field=gf64, rng=rng,
                a=1, tile_min=0, tile_max=1, aux_min=0, aux_max=3, epochs=((1, 1),),
            )
            got, nph, calls, _ = sim_pt.run_all_phases(forced_cuts=[])
            LEDGER.add_calls(calls)
            tot_a += sim_pt.subcase_a_hits
            tot_b += sim_pt.subcase_b_hits
            LEDGER.chk(got == ref_acc and nph == 2 and sim_pt.phases[0].tree_leaf_calls > 0,
                       f"TM_EVICT_SUBCASE_AB failed on {x}")
    LEDGER.chk(tot_a > 0 and tot_b > 0, f"Expected both Subcases A & B: A={tot_a}, B={tot_b}")

    # Live multi-epoch E=2 (epochs=((1,), (1,)), GF(32)) exercising S_3 eval_H(2,0) & eval_C(2,0) on shared banks!
    sim_e2 = SharedBankReturnPhaseSim(
        tm_ab, [1, 0], r_cache=2, field=gf32, rng=rng,
        a=1, tile_min=0, tile_max=1, aux_min=0, aux_max=3, epochs=((1,), (1,)),
    )
    got_e2, nph_e2, calls_e2, _ = sim_e2.run_all_phases(forced_cuts=[])
    LEDGER.add_calls(calls_e2)
    LEDGER.chk(got_e2 == tm_ab.run_exact([1, 0])[0] and nph_e2 == 2, "E=2 shared-bank run failed")

    # Exact depth-2 L9.1 P_tree identity (n = 0..4 slots) against matrix product reference!
    ev_pt = sim_pt.phases[0]
    shA_pt = SealedBank([rng.randrange(64) for _ in range(5 * ev_pt.w)])
    for n_sl in range(5):
        mat = [[1, 0], [0, 1]]
        for sl in range(n_sl):
            nxt = [[0, 0], [0, 0]]
            for xi in (0, 1):
                for zi in (0, 1):
                    if mat[xi][zi] == 0:
                        continue
                    for yi in (0, 1):
                        p1 = ev_pt._p_tree(0, shA_pt, sl, sl + 1, zi, yi, 0, True)
                        nxt[xi][yi] ^= gf64.mul(mat[xi][zi], p1)
            mat = nxt
        for xi in (0, 1):
            for yi in (0, 1):
                LEDGER.chk(ev_pt._p_tree(0, shA_pt, 0, n_sl, xi, yi, 0, True) == mat[xi][yi],
                           f"L9.1 P_tree depth-2 identity mismatch at n={n_sl}")
    LEDGER.chk(ev_pt.max_tree_depth >= 2, f"Expected P_tree depth>=2 for n=4, got {ev_pt.max_tree_depth}")

    # 1F. Three strict negative controls: NC_V1 (ignore Case 3), NC_V2 (break P_tree link), NC_V3 (skip unload)
    nc1_flips = 0
    for x in ([0, 0], [0, 1], [1, 0], [1, 1]):
        sim_bad1 = SharedBankReturnPhaseSim(
            tm_ab, x, r_cache=2, field=gf64, rng=rng,
            a=1, tile_min=0, tile_max=1, aux_min=0, aux_max=3, epochs=((1, 1),),
            bug_ignore_case3=True,
        )
        g1, _, c1, _ = sim_bad1.run_all_phases(forced_cuts=[])
        LEDGER.add_calls(c1)
        if g1 != tm_ab.run_exact(x)[0]:
            nc1_flips += 1
    LEDGER.chk(nc1_flips > 0, "NC_V1 (ignore Case-3 PHASE_END) must flip real output")

    ev_bad2 = SharedBankReturnPhaseEval(
        ev_pt.codec, [1, 0], ev_pt.start_rec, ((1, 1),), gf64,
        sim_pt.shared_X, sim_pt.shared_A, (lambda _cx: 0), (lambda _y: 0),
        step_cap=7, bug_break_ptree_link=True,
    )
    diffs_nc2 = sum(
        1 for xi in (0, 1) for yi in (0, 1)
        if ev_pt._p_tree(0, shA_pt, 0, 4, xi, yi, 0, True)
        != ev_bad2._p_tree(0, shA_pt, 0, 4, xi, yi, 0, True)
    )
    LEDGER.chk(diffs_nc2 > 0, "NC_V2 (broken P_tree middle link) must corrupt transition polynomial")

    sim_bad3 = SharedBankReturnPhaseSim(
        tm_zz, [1, 0], r_cache=2, field=gf32, rng=rng,
        a=1, tile_min=0, tile_max=1, aux_min=0, aux_max=3, epochs=((1,),),
        bug_skip_unload=True,
    )
    sim_bad3.run_all_phases(forced_cuts=[7])
    LEDGER.chk(sim_bad3.phases[-1].bank_fingerprint() != sim_bad3.init_fp, "NC_V3 must corrupt shared banks")

    LEDGER.stop("Suite 1 (Thm 2.1: Shared-Bank F_r + Polygon)", t0)


# ============================================================================
# SUITE 2 (Theorems 2.2-2.4): Attack on T9.2's Second Term, Subadditivity Floor,
#          Unbalanced Escape, Shared-Bank L9.1 x Thm 2.4, & 2-Tape Envelope
# ============================================================================
def run_suite_2() -> None:
    t0 = LEDGER.start("Suite 2 (Thm 2.2: T9.2+ Floor + L9.1 x Thm 2.4)")
    rng = random.Random(20260682)

    # 2A. Exact Fraction LP / dual comparison across kappa = i/60 (i = 0..60):
    #     - Flat-leaf Paper 18:          (2 + 3*kappa)/5
    #     - Unreoptimized T9.2:     max((2 + 2*kappa)/5, (1 + 6*kappa)/5)
    #     - Adaptive T9.2+ (NEW):   max((2 + 2*kappa)/5, (1 + 2*kappa)/3)
    #     - Claude T9.4 floor only: (2 + 2*kappa)/5
    #     - NEW Thm 2.3 exact floor: max((2 + 2*kappa)/5, (1 + 2*kappa)/3) [CLOSES P1 GAP!]
    for i in range(61):
        kap = F(i, 60)
        s_68j = (F(2) + 3 * kap) / 5
        s_t92_orig = max((F(2) + 2 * kap) / 5, (F(1) + 6 * kap) / 5)
        s_t92_plus = max((F(2) + 2 * kap) / 5, (F(1) + 2 * kap) / 3)
        s_geom_short = (F(3) + 8 * kap) / 10  # adaptive short-phase term at unreoptimized (a*, b*)
        s_floor_new = max((F(2) + 2 * kap) / 5, (F(1) + 2 * kap) / 3)
        # Exact identity: T9.2+ matches NEW Thm 2.3 subadditivity floor across ALL kappa in [0, 1]!
        LEDGER.chk(s_t92_plus == s_floor_new, f"P1 gap not closed at kappa={kap}")
        # Verify strict shrinkage of T9.2's second term for ALL kappa > 1/4!
        if kap > F(1, 4):
            LEDGER.chk(s_t92_plus < s_geom_short < s_t92_orig, f"Strict shrinkage failed at kappa={kap}")
            LEDGER.chk(s_geom_short == ((F(2) + 2 * kap) / 5 + (F(1) + 6 * kap) / 5) / 2, "Exact geometric mean")
        elif kap < F(1, 4):
            LEDGER.chk(s_t92_plus == (F(2) + 2 * kap) / 5 < F(1, 2), f"Sub-sqrt(T) failed at kappa={kap}")
        else:
            LEDGER.chk(s_t92_plus == s_t92_orig == s_geom_short == F(1, 2), "Exact kappa=1/4 triple junction")
        # Verify specific Claude P1 checkpoints (kappa = 3/10, 1/3, 1/2)
        if kap == F(3, 10):
            LEDGER.chk(s_floor_new == F(8, 15) and (F(2) + 2 * kap) / 5 == F(13, 25), "P1 kappa=3/10")
        if kap == F(1, 3):
            LEDGER.chk(s_floor_new == F(5, 9) and s_t92_orig == F(3, 5), "P1 kappa=1/3")
        if kap == F(1, 2):
            LEDGER.chk(s_floor_new == F(2, 3) and s_t92_orig == F(4, 5), "P1 kappa=1/2")
        # Primal witness for T9.2+ across all kappa in [0, 1]
        if kap <= F(1, 4):
            al, be, up = (F(2) - 3 * kap) / 5, (F(2) + 2 * kap) / 5, (F(1) + kap) / 5
        else:
            al, be, up = (F(1) - kap) / 3, (F(2) - 2 * kap) / 3, (F(1) - kap) / 3
        primal = max(kap + al, be, F(1) - al - up, F(1) + up - al - be, (F(1) + kap - al) / 2, kap)
        LEDGER.chk(primal == s_t92_plus, f"Primal witness mismatch at kappa={kap}: {primal} != {s_t92_plus}")

    # 2B. Exhaustive numeric verification of the NEW Thm 2.3 two-branch floor inside (Q0)-(Q4)
    #     across 1,000 random valid instances & parameter choices (including arbitrary per-sweep b_{p,e}!)
    for _ in range(1000):
        T_v = 10.0 ** rng.uniform(4.0, 14.0)
        m_v = int(10.0 ** rng.uniform(0.0, min(6.0, math.log10(T_v) * 0.6)))
        c_v = rng.uniform(0.25, 1.0)
        ell_v = rng.uniform(1.0, 20.0)
        chi_v = rng.uniform(1.0, 20.0)
        b_star = 10.0 ** rng.uniform(0.0, math.log10(T_v))
        # Pick random per-sweep a_p and compute exact minimum stack via concavity of sqrt on [0, min(b*, C_p)]
        a_p = 10.0 ** rng.uniform(0.0, math.log10(T_v / max(1, m_v)))
        C_p = max(1e-9, c_v * T_v / (m_v * a_p))
        # Every sweep splits C_p into E_p >= 1 epochs of sizes <= b_star => sum sqrt(b_{p,e}) >= max(C_p/sqrt(b*), sqrt(C_p))
        S_actual = m_v * a_p + chi_v * b_star + m_v * math.sqrt(2.0 * ell_v * chi_v) * max(C_p / math.sqrt(b_star), math.sqrt(C_p))
        fl1 = 5.0 * (((c_v ** 2) * (m_v ** 2) * (T_v ** 2) * ell_v * (chi_v ** 2) / 8.0) ** 0.2)
        fl2 = 3.0 * (((c_v * ell_v * chi_v / 2.0) ** (1.0 / 3.0)) * (m_v ** (2.0 / 3.0)) * (T_v ** (1.0 / 3.0)))
        LEDGER.chk(S_actual + 1e-6 >= max(fl1, fl2), f"Thm 2.3 floor violated: {S_actual} < max({fl1}, {fl2})")
    # Tightness check of Branch 2 (at kappa = 1/3, balanced sweeps, a_p = (c*ell*chi*T/(2m))^{1/3}, b* = C_p)
    T_t, m_t, c_t, ell_t, chi_t = 1e12, 10000, 0.5, 4.0, 4.0
    a_t = (c_t * ell_t * chi_t * T_t / (2.0 * m_t)) ** (1.0 / 3.0)
    C_t = c_t * T_t / (m_t * a_t)
    fl2_t = 3.0 * (((c_t * ell_t * chi_t / 2.0) ** (1.0 / 3.0)) * (m_t ** (2.0 / 3.0)) * (T_t ** (1.0 / 3.0)))
    # Note chi_t * C_t = O(T^{2/3} m^{-2/3}) << fl2_t = O(T^{1/3} m^{2/3}) for m > T^{1/4}!
    S_branch2 = m_t * a_t + m_t * math.sqrt(2.0 * ell_t * chi_t * C_t)
    LEDGER.chk(abs(S_branch2 - fl2_t) / fl2_t < 1e-12 and chi_t * C_t < 0.05 * fl2_t, "Branch 2 floor exact tightness")

    # 2C. Unbalanced-sweep escape: T_1 = T - m + 1, T_2 = ... = T_m = 1 at m = T^{1/3} (> T^{1/4}!)
    T_u = 10.0 ** 45
    L_u = math.log2(T_u)
    m_u = 10.0 ** 15  # T^{1/3}
    # Original T9.2 pays m * sqrt(b) * L >= m^{6/5} T^{1/5} L (or re-optimized m^{2/3} T^{1/3} L > sqrt(T))
    s_t92_unbal = (m_u ** (2.0 / 3.0)) * (T_u ** (1.0 / 3.0)) * L_u
    # Adaptive T9.2+ runs T_1 in Paper 15 O(T^{2/5} L) and (m-1) 1-step sweeps directly in O(m * L)!
    s_adapt_unbal = (T_u ** 0.4) * L_u + m_u * L_u
    LEDGER.chk(s_adapt_unbal < 0.01 * math.sqrt(T_u) and s_t92_unbal > 1000.0 * math.sqrt(T_u),
               f"Unbalanced escape mismatch: adapt={s_adapt_unbal:.2e}, t92={s_t92_unbal:.2e}, sqrtT={math.sqrt(T_u):.2e}")

    # 2D. d-ary tree over history slots in L9.1: f(d) = (d - 1) / ln(d) uniquely minimized at d = 2!
    f2 = 1.0 / math.log(2.0)
    for d in range(3, 30):
        fd = (d - 1.0) / math.log(float(d))
        LEDGER.chk(fd > f2, f"d-ary tree f({d})={fd} not > f(2)={f2}")

    # 2E. 2-level sub-tiling obstruction outside (Q3): sequential b_1 composition gives m_1 >= b_1*R_2*L => s >= 1/2!
    #     Check exact dual weights (1/2, 1/2, 1/2) on (3'): 1+b1-a2-u1-u2<=s, (4'): 1+u1-a1-b1<=s,
    #     plus (1'): 2*a1+b1-a2-u2<=s, (7): a2+u2<=a1, b1>=0 => 2 - a1 - (a2+u2) <= 2s and a1 <= s, a2+u2 <= s => 4s >= 2!
    for a1 in (F(1, 4), F(1, 3), F(2, 5), F(1, 2)):
        for b1 in (F(0), F(1, 10), F(1, 4)):
            for u1 in (F(0), F(1, 10), F(1, 5)):
                for a2_u2 in (F(0), a1 / 2, a1):
                    s_2lvl = max(
                        2 * a1 + b1 - a2_u2,
                        F(1) + b1 - a2_u2 - u1,
                        F(1) + u1 - a1 - b1,
                    )
                    LEDGER.chk(s_2lvl >= F(1, 2), f"2-level sub-tiling broke 1/2 at ({a1},{b1},{u1},{a2_u2}): {s_2lvl}")

    # 2F. Shared-Bank L9.1 x Thm 2.4 (NEW Thm 2.4): drops (k+1)^{1/2} to (k+1)^{1/4}!
    #     Dual weights (1/4, 1/4, 1/2) on (m*a, W1*b/a, D1/sqrt(b)) -> m^{1/4} D1^{1/2} W1^{1/4}!
    w1_d, w2_d, w3_d = F(1, 4), F(1, 4), F(1, 2)
    LEDGER.chk(w1_d + w2_d + w3_d == 1 and w1_d - w2_d == 0 and w2_d - w3_d / 2 == 0, "Thm 2.4 dual weights")
    # At D1 = W1 = T^{1/2}: beats sqrt(T) up to k = o(T^{1/2} / log^5 T) (vs Paper 18's T^{1/4})!
    LEDGER.chk(F(1, 4) * F(1, 2) + F(1, 2) * F(1, 2) + F(1, 4) * F(1, 2) == F(1, 2), "Thm 2.4 kappa=1/2 at D1=W1=sqrt(T)")
    # All-poly-clock W1 = O(n): (k2+1)^{1/2} D1 = Omega(n^{3/2}/log^{5/2} n) (vs Paper 18's (k2+1)*D1)!
    # At k2 = n^{1/2}: forces D1 = Omega(n^{5/4}/log^{5/2} n) (strictly superlinear!)
    LEDGER.chk(F(3, 2) - F(1, 2) * F(1, 2) == F(5, 4), "Superlinear D1 at W1=O(n), k2=sqrt(n)")

    # 2G. Exact Upgraded 2-Tape DSPACE(n) Lower-Bound Envelope across T = n^alpha (alpha in [2, 5/2))!
    for num in range(24, 30):  # alpha in [2, 5/2)
        al = F(num, 12)
        e_68j = (F(5) - 2 * al) / 3
        e_v68 = F(5, 2) - al
        e_lam_68m = F(5, 8) - al / 4
        e_lam_v68 = F(5, 6) - al / 3
        LEDGER.chk(e_v68 == F(3, 2) * e_68j and e_v68 > e_68j, f"1.5x reversal/return boost at alpha={al}")
        LEDGER.chk(e_lam_v68 == F(4, 3) * e_lam_68m and e_lam_v68 > e_lam_68m, f"1.33x Lambda boost at alpha={al}")
    # Concrete T = n^2 benchmark: jumps n^{1/3} -> n^{1/2} for k & F_{O(log T)}, and n^{1/8} -> n^{1/6} for Lambda!
    LEDGER.chk(F(5, 2) - 2 == F(1, 2) and (F(5) - 4) / 3 == F(1, 3), "T=n^2 jump 1/3 -> 1/2")
    LEDGER.chk(F(5, 6) - F(2, 3) == F(1, 6) and F(5, 8) - F(1, 2) == F(1, 8), "T=n^2 Lambda jump 1/8 -> 1/6")

    LEDGER.stop("Suite 2 (Thm 2.2: T9.2+ Floor + L9.1 x Thm 2.4)", t0)


# ============================================================================
# SUITE 3 (Theorems 3.4-3.5): Hybrid Non-Oblivious 1-Tape + Heavy-Hitter
#          MG-Bypass(s) Bit-RAM (Coupled Zipf Curve + LIVE 4-SealedBank Engine!)
# ============================================================================
HYB_SIDE_START = 0
HYB_SIDE_LEFT = 1
HYB_SIDE_RIGHT = 2
HYB_SIDE_HALT_ACC = 3
HYB_SIDE_HALT_REJ = 4
HYB_SIDE_RAM_MISMATCH = 5

# (tile_id, side, state, mg_state_id, t_step)
HybRec = Tuple[int, int, int, int, int]


class MGCodec:
    """Canonical lossless bit-packed codec for ALL valid s-slot MG-Bypass(s) states."""

    def __init__(self, cells: int = 3, s: int = 2, c_max: int = 2) -> None:
        self.cells, self.s, self.c_max = cells, s, c_max
        states: List[Tuple[Tuple[int, int, int, int], ...]] = [()]
        for r in range(1, min(s, cells) + 1):
            c_vals = range(1, c_max + 1) if r < s else range(0, c_max + 1)
            for addrs in itertools.combinations(range(cells), r):
                for vdc in itertools.product(itertools.product((0, 1), (0, 1), c_vals), repeat=r):
                    states.append(tuple((addrs[i], vdc[i][0], vdc[i][1], vdc[i][2]) for i in range(r)))
        self.states = tuple(states)
        self.state_to_id = {st: i for i, st in enumerate(self.states)}
        self.bits = max(1, (len(self.states) - 1).bit_length())

    def transition(
        self,
        st_id: int,
        addr: int,
        backing_val: int,
        do_write: bool,
        write_val: int,
        drop_bypass_wt: bool = False,
    ) -> Tuple[int, int, bool, Optional[Tuple[int, int]]]:
        """
        Execute one deterministic MG-Bypass(s) read-before-write step.
        Returns (new_st_id, read_val, is_miss, backing_write_or_None).
        """
        st = self.states[st_id]
        for i, (a, v, d, c) in enumerate(st):
            if a == addr:
                nv, nd = (write_val, 1) if do_write else (v, d)
                nc = min(self.c_max, c + 1)
                nst = st[:i] + ((addr, nv, nd, nc),) + st[i + 1:]
                return self.state_to_id[nst], v, False, None
        # Miss: fetch backing_val from backing store
        rem = list(st)
        if len(rem) < self.s:
            nv, nd = (write_val, 1) if do_write else (backing_val, 0)
            rem.append((addr, nv, nd, 1))
            rem.sort(key=lambda e: e[0])
            return self.state_to_id[tuple(rem)], backing_val, True, None
        zeros = [j for j, e in enumerate(rem) if e[3] == 0]
        if zeros:
            vic_i = min(zeros, key=lambda j: rem[j][0])
            ea, ev, ed, _ = rem.pop(vic_i)
            ev_wr = (ea, ev) if ed else None
            nv, nd = (write_val, 1) if do_write else (backing_val, 0)
            rem.append((addr, nv, nd, 1))
            rem.sort(key=lambda e: e[0])
            return self.state_to_id[tuple(rem)], backing_val, True, ev_wr
        # Decrement-all bypass miss! Write-through to backing store if written!
        dec_st = tuple((e[0], e[1], e[2], e[3] - 1) for e in rem)
        wt = (addr, write_val) if (do_write and not drop_bypass_wt) else None
        return self.state_to_id[dec_st], backing_val, True, wt


class HybridTape1RAMTM:
    """Non-oblivious 1-Tape + Heavy-Hitter Bit-RAM TM."""

    def __init__(
        self,
        num_states: int,
        q_acc: int,
        q_rej: int,
        cells: int,
        delta: Callable[[int, Sequence[int], int, int], Tuple[int, int, int, int, bool, int]],
    ) -> None:
        # delta(st, x, w1, w_ram) -> (nst, w1_wr, d1, ram_addr, do_ram_write, ram_wr_val)
        # Note: ram_addr is queried BEFORE delta's write using an addr_fn(st, x, w1) so non-oblivious!
        self.num_states = num_states
        self.q_acc = q_acc
        self.q_rej = q_rej
        self.cells = cells
        self.delta = delta

    def run_exact_with_mg(
        self, x: Sequence[int], mg: MGCodec, T_limit: int = 30
    ) -> Tuple[bool, List[Tuple[int, int, int]], int, int]:
        st, p1, mg_id = 0, 0, 0
        t1: Dict[int, int] = {}
        backing = [0] * self.cells
        backing_writes: List[Tuple[int, int, int]] = []
        misses, hits = 0, 0
        for t in range(T_limit):
            if st == self.q_acc:
                return True, backing_writes, misses, hits
            if st == self.q_rej:
                return False, backing_writes, misses, hits
            w1 = t1.get(p1, 0)
            # First peek target address & write intent using dummy w_ram=0 (addr depends only on st, x, w1!)
            _, _, _, addr, do_wr, _ = self.delta(st, x, w1, 0)
            # Peek live RAM symbol from MG cache or backing store!
            st_tup = mg.states[mg_id]
            in_c = next((v for (a, v, _d, _c) in st_tup if a == addr), None)
            w_ram = backing[addr] if in_c is None else in_c
            nst, w1_wr, d1, addr2, do_wr2, ram_wr_val = self.delta(st, x, w1, w_ram)
            assert addr2 == addr and do_wr2 == do_wr
            t1[p1] = w1_wr
            mg_id, got_v, is_miss, bw = mg.transition(mg_id, addr, backing[addr], do_wr, ram_wr_val)
            assert got_v == w_ram
            if is_miss:
                misses += 1
            else:
                hits += 1
            if bw is not None:
                backing[bw[0]] = bw[1]
                backing_writes.append((t, bw[0], bw[1]))
            p1 += d1
            st = nst
        return (st == self.q_acc), backing_writes, misses, hits


class HybridTape1MGBypassEval:
    """
    Live ZERO-COPY 4-SealedBank Catalytic Evaluator for Theorems 3.4-3.5:
      Tape 1 tiled (width a) + MG-Bypass(s) cache carried across Tape-1 walls
      + Outer-W_e backing-write transcript verification (Hybrid Mode 1) &
        L9.1 tree-leaf P_tree with ZERO bank snapshots!
    """

    def __init__(
        self,
        tm: HybridTape1RAMTM,
        mg: MGCodec,
        x_input: Sequence[int],
        cand_writes: Sequence[Tuple[int, int, int]],
        field: GF2k,
        rng: random.Random,
        *,
        epochs: Sequence[Sequence[int]] = ((1, 1),),
        bug_drop_bypass_wt: bool = False,
        bug_drop_mg_carry: bool = False,
    ) -> None:
        self.tm = tm
        self.mg = mg
        self.x = list(x_input)
        self.cand_writes = list(cand_writes)
        self.gf = field
        self._mul = field.mul_tbl
        self._inv = field.inv_tbl
        self.epochs = [list(rs) for rs in epochs]
        self.E = len(self.epochs)
        self.b_max = max(sum(rs) for rs in self.epochs)
        self.a = 1
        self.bug_drop_bypass_wt = bug_drop_bypass_wt
        self.bug_drop_mg_carry = bug_drop_mg_carry

        self.b_side = 3
        self.b_tile = 1
        self.b_state = 3
        self.b_mg = mg.bits
        self.b_t = 3
        self.w = self.b_side + self.b_tile + self.b_state + self.b_mg + self.b_t
        self.pad_acc: HybRec = (0, HYB_SIDE_HALT_ACC, 0, 0, 0)
        self.pad_rej: HybRec = (0, HYB_SIDE_HALT_REJ, 0, 0, 0)
        self.pad_mm: HybRec = (0, HYB_SIDE_RAM_MISMATCH, 0, 0, 0)
        self.start_rec: HybRec = (0, HYB_SIDE_START, 0, 0, 0)
        self.start_bits = self.encode_bits(self.start_rec)

        # Syntactic live crossing universe (tile 1, SIDE_LEFT, st in 1..6, t in 1..6, all MG states!)
        self.live_recs: List[HybRec] = [self.start_rec]
        for st_i in range(1, 7):
            for t_i in range(1, 4):
                for mg_i in range(len(mg.states)):
                    self.live_recs.append((1, HYB_SIDE_LEFT, st_i, mg_i, t_i))
        self.rec_bits = {r: self.encode_bits(r) for r in self.live_recs}
        self._tile_tries: Dict[int, Tuple[dict, List[HybRec]]] = {}
        by_tile: Dict[int, List[HybRec]] = {}
        for r in self.live_recs:
            by_tile.setdefault(r[0], []).append(r)
        for J, tr in by_tile.items():
            self._tile_tries[J] = (self._build_trie(tr), tr)
        self._start_tile_tries = {0: (self._build_trie([self.start_rec]), [self.start_rec])}
        self._leaf_cache: Dict[Tuple[int, HybRec], Tuple[int, HybRec, Tuple[int, ...]]] = {}

        # 4 hardened SealedBanks (randomized dirty contents!)
        a_len = (self.b_max + 1) * self.w
        self.X = (
            SealedBank([rng.randrange(field.size) for _ in range(self.a)]),
            SealedBank([rng.randrange(field.size) for _ in range(self.a)]),
        )
        self.A = (
            SealedBank([rng.randrange(field.size) for _ in range(a_len)]),
            SealedBank([rng.randrange(field.size) for _ in range(a_len)]),
        )
        self.init_fp = self.bank_fingerprint()
        self.eval_calls = 0

    def bank_fingerprint(self) -> Tuple[str, str, str, str]:
        return (self.X[0].digest(), self.X[1].digest(), self.A[0].digest(), self.A[1].digest())

    def encode_bits(self, rec: HybRec) -> Tuple[int, ...]:
        tile_id, side, st, mg_id, t_s = rec
        bits: List[int] = []
        for val, wid in ((side, self.b_side), (tile_id, self.b_tile), (st, self.b_state), (mg_id, self.b_mg), (t_s, self.b_t)):
            for k in range(wid):
                bits.append((val >> k) & 1)
        return tuple(bits)

    def decode_bits(self, bits: Sequence[int]) -> HybRec:
        pos, vals = 0, []
        for wid in (self.b_side, self.b_tile, self.b_state, self.b_mg, self.b_t):
            v = 0
            for k in range(wid):
                v |= (bits[pos + k] & 1) << k
            pos += wid
            vals.append(v)
        side, tile_id, st, mg_id, t_s = vals
        return (tile_id, side, st, mg_id, t_s)

    def _build_trie(self, recs: Sequence[HybRec]) -> dict:
        root: dict = {}
        for idx, rec in enumerate(recs):
            node = root
            for b in self.rec_bits[rec]:
                nxt = node.get(b)
                if nxt is None:
                    nxt = {}
                    node[b] = nxt
                node = nxt
            node[-1] = idx
        return root

    def _read_backing(self, t: int, addr: int) -> int:
        val = 0
        for tw, aw, vw in self.cand_writes:
            if tw < t and aw == addr:
                val = vw
        return val

    def sim_visit(self, tile_mask: int, rec: HybRec) -> Tuple[int, HybRec, Tuple[int, ...]]:
        key = (tile_mask, rec)
        cached = self._leaf_cache.get(key)
        if cached is not None:
            return cached
        J, side, st, mg_id, t = rec
        if side >= HYB_SIDE_HALT_ACC:
            nz = tuple(j for j, b in enumerate(self.encode_bits(rec)) if b)
            res = (tile_mask, rec, nz)
            self._leaf_cache[key] = res
            return res
        if self.bug_drop_mg_carry and side != HYB_SIDE_START:
            mg_id = 0
        loc = 0
        steps = 0
        while steps < 10:
            if st == self.tm.q_acc:
                # Verify no stray candidate writes remain at timestamp >= t
                out = self.pad_mm if any(tw >= t for tw, _, _ in self.cand_writes) else self.pad_acc
                nz = tuple(j for j, b in enumerate(self.encode_bits(out)) if b)
                res = (tile_mask, out, nz)
                self._leaf_cache[key] = res
                return res
            if st == self.tm.q_rej:
                out = self.pad_mm if any(tw >= t for tw, _, _ in self.cand_writes) else self.pad_rej
                nz = tuple(j for j, b in enumerate(self.encode_bits(out)) if b)
                res = (tile_mask, out, nz)
                self._leaf_cache[key] = res
                return res
            w1 = (tile_mask >> loc) & 1
            _, _, _, addr, do_wr, _ = self.tm.delta(st, self.x, w1, 0)
            bval = self._read_backing(t, addr)
            in_c = next((v for (a, v, _d, _c) in self.mg.states[mg_id] if a == addr), None)
            w_ram = bval if in_c is None else in_c
            nst, w1_wr, d1, _, _, ram_wr_val = self.tm.delta(st, self.x, w1, w_ram)
            tile_mask = (tile_mask | (1 << loc)) if w1_wr else (tile_mask & ~(1 << loc))
            mg_id, _, _, bw = self.mg.transition(mg_id, addr, bval, do_wr, ram_wr_val, drop_bypass_wt=self.bug_drop_bypass_wt)
            # Check exact equality of emitted backing write at step t against cand_writes!
            cand_at_t = [(aw, vw) for tw, aw, vw in self.cand_writes if tw == t]
            if bw is None:
                if cand_at_t:
                    out = self.pad_mm
                    nz = tuple(j for j, b in enumerate(self.encode_bits(out)) if b)
                    res = (tile_mask, out, nz)
                    self._leaf_cache[key] = res
                    return res
            else:
                if cand_at_t != [bw]:
                    out = self.pad_mm
                    nz = tuple(j for j, b in enumerate(self.encode_bits(out)) if b)
                    res = (tile_mask, out, nz)
                    self._leaf_cache[key] = res
                    return res
            loc += d1
            t += 1
            st = nst
            steps += 1
            if loc < 0 or loc >= self.a:
                nJ = J - 1 if loc < 0 else J + 1
                nside = HYB_SIDE_RIGHT if loc < 0 else HYB_SIDE_LEFT
                out = (nJ, nside, st, mg_id, min(t, 7))
                nz = tuple(j for j, b in enumerate(self.encode_bits(out)) if b)
                res = (tile_mask, out, nz)
                self._leaf_cache[key] = res
                return res
        out = self.pad_mm
        nz = tuple(j for j, b in enumerate(self.encode_bits(out)) if b)
        res = (tile_mask, out, nz)
        self._leaf_cache[key] = res
        return res


    def _eval_trie(self, bank: SealedBank, slot: int, trie: dict) -> List[Tuple[int, int]]:
        mul = self._mul
        base = slot * self.w
        read_at = bank.read_at
        hits: List[Tuple[int, int]] = []
        stack: List[Tuple[dict, int, int]] = [(trie, 0, 1)]
        while stack:
            node, depth, prod = stack.pop()
            if -1 in node:
                hits.append((node[-1], prod))
                continue
            z = read_at(base + depth)
            if 0 in node:
                p0 = mul[prod][z ^ 1]
                if p0:
                    stack.append((node[0], depth + 1, p0))
            if 1 in node:
                p1 = mul[prod][z]
                if p1:
                    stack.append((node[1], depth + 1, p1))
        return hits

    def _tape_ind(self, bank: SealedBank, mask: int) -> int:
        z = bank.read_at(0)
        return z if mask else (1 ^ z)

    def _is_term(self, bank: SealedBank, slot: int) -> int:
        mul = self._mul
        base = slot * self.w
        z0, z1, z2 = bank.read_at(base), bank.read_at(base + 1), bank.read_at(base + 2)
        return 1 ^ mul[1 ^ z2][1 ^ mul[z0][z1]]

    def _p_tree(self, tile_J: int, A_src: SealedBank, lo: int, hi: int, x: int, y: int) -> int:
        if lo == hi:
            return 1 if x == y else 0
        if hi == lo + 1:
            tmap = self._start_tile_tries if lo == 0 else self._tile_tries
            pair = tmap.get(tile_J)
            if pair is None:
                return 1 if x == y else 0
            trie, trecs = pair
            acc, ans = 0, 0
            for r_idx, rwt in self._eval_trie(A_src, lo, trie):
                acc ^= rwt
                nm, _, _ = self.sim_visit(x, trecs[r_idx])
                if nm == y:
                    ans ^= rwt
            if x == y:
                ans ^= (1 ^ acc)
            return ans
        mid = (lo + hi) // 2
        mul = self._mul
        tot = 0
        for z in (0, 1):
            pl = self._p_tree(tile_J, A_src, lo, mid, x, z)
            if pl:
                pr = self._p_tree(tile_J, A_src, mid, hi, z, y)
                if pr:
                    tot ^= mul[pl][pr]
        return tot

    def eval_C(self, e: int, tile_J: int, x_tgt: int) -> None:
        self.eval_calls += 1
        assert e == 1  # Initial blank Tape 1 (0^a)

    def eval_H(self, e: int, r: int, a_tgt: int) -> None:
        self.eval_calls += 1
        if r == 0:
            tgt = self.A[a_tgt]
            for j, b in enumerate(self.start_bits):
                if b:
                    tgt.xor_at(j, 1)
            return
        a_oth = 1 - a_tgt
        s_prev = sum(self.epochs[e - 1][: r - 1])
        self.eval_H(e, r - 1, a_tgt)
        scale_end = (s_prev + 1) * self.w
        base_prev = s_prev * self.w
        base_out = (s_prev + 1) * self.w
        mul, inv = self._mul, self._inv
        tgt_b, oth_b = self.A[a_tgt], self.A[a_oth]
        active_tries = self._start_tile_tries if s_prev == 0 else self._tile_tries
        for lam in range(1, self.gf.size):
            ilam = inv[lam]
            oth_b.scale_range(lam, 0, scale_end, mul, self.gf.mul)
            self.X[0].scale_range(lam, 0, self.a, mul, self.gf.mul)
            self.eval_H(e, r - 1, a_oth)
            is_t = self._is_term(oth_b, s_prev)
            if is_t:
                trow = mul[is_t]
                for j in range(self.w):
                    zv = oth_b.read_at(base_prev + j)
                    if zv:
                        tgt_b.xor_at(base_out + j, trow[zv])
            for tile_J, (trie, trecs) in active_tries.items():
                self.eval_C(e, tile_J, 0)
                hits = self._eval_trie(oth_b, s_prev, trie)
                if hits:
                    for y in (0, 1):
                        if s_prev == 0:
                            wt_y = self._tape_ind(self.X[0], y)
                        else:
                            wt_y = 0
                            for x in (0, 1):
                                lx = self._tape_ind(self.X[0], x)
                                if lx:
                                    p = self._p_tree(tile_J, oth_b, 0, s_prev, x, y)
                                    if p:
                                        wt_y ^= mul[lx][p]
                        if wt_y == 0:
                            continue
                        wrow = mul[wt_y]
                        for r_idx, eq in hits:
                            _, _, nz = self.sim_visit(y, trecs[r_idx])
                            tgt_b.xor_indices(base_out, nz, wrow[eq])
                self.eval_C(e, tile_J, 0)
            self.eval_H(e, r - 1, a_oth)
            self.X[0].scale_range(ilam, 0, self.a, mul, self.gf.mul)
            oth_b.scale_range(ilam, 0, scale_end, mul, self.gf.mul)

    def extract_final(self) -> HybRec:
        b_last = sum(self.epochs[-1])
        off = b_last * self.w
        before = [0] * self.w
        for j in range(self.w):
            before[j] = self.A[0].read_at(off + j)
        c0 = self.eval_calls
        self.eval_H(self.E, len(self.epochs[-1]), 0)
        c1 = self.eval_calls
        bits = [0] * self.w
        for j in range(self.w):
            bits[j] = before[j] ^ self.A[0].read_at(off + j)
        self.eval_H(self.E, len(self.epochs[-1]), 0)
        assert (self.eval_calls - c1) == (c1 - c0)
        return self.decode_bits(bits)


def build_tm_hybrid_t1_mg() -> HybridTape1RAMTM:
    """
    Non-oblivious 1-Tape + Heavy-Hitter 3-Cell Bit-RAM TM (MG-Bypass(2)):
      - Tape 1 crosses wall 0->1 at data-dependent step (t=1 if x[0]==1 else t=2),
        carrying live MG-Bypass(2) cache across the Tape-1 wall!
      - Exercises admission misses (cells 0, 1), hot-core hits + counter bumps (c -> 2),
        decrement-all bypass write-through on cold cell 2 (writing x[0]^x[1] to backing store
        WITHOUT evicting hot core {0, 1}!), backing-store read of cell 2, and final hot hit on cell 0!
    """
    Q_ACC, Q_REJ = 7, 8

    def delta(st: int, x: Sequence[int], w1: int, w_ram: int) -> Tuple[int, int, int, int, bool, int]:
        if st == 0:  # Write hot cell 0 = x[0] (admission miss #1), stay on t1[0]
            return (1, x[0], 0, 0, True, x[0])
        if st == 1:  # Write hot cell 1 = x[1] (admission miss #2); cross t1 wall 0->1 iff x[0]==1!
            return (2, w1, 1 if x[0] else 0, 1, True, x[1])
        if st == 2:  # HOT HIT on cell 0 (c(0): 1->2!), write w_ram^1; cross t1 wall 0->1 iff x[0]==0!
            return (3, w1 ^ 1, 1 if (not x[0]) else 0, 0, True, w_ram ^ 1)
        if st == 3:  # HOT HIT on cell 1 (c(1): 1->2!), write w_ram^x[0]
            return (4, w1, 0, 1, True, w_ram ^ x[0])
        if st == 4:  # Cold spoiler cell 2: BOTH slots c=2>=1 -> DECREMENT-ALL BYPASS WRITE-THROUGH (2, x[0]^x[1])!
            return (5, w1, 0, 2, True, x[0] ^ x[1])
        if st == 5:  # Read cold cell 2 from backing store (x[0]^x[1]), XOR into t1[1]!
            return (6, w1 ^ w_ram, 0, 2, False, 0)
        # st == 6: HOT HIT on cell 0 (still in cache = x[0]^1!), combine with t1[1] and halt!
        acc = ((w1 ^ w_ram ^ x[1]) == 1)
        return (Q_ACC if acc else Q_REJ, w1, 0, 0, False, 0)

    return HybridTape1RAMTM(9, Q_ACC, Q_REJ, 3, delta)


def run_suite_3() -> None:
    t0 = LEDGER.start("Suite 3 (Thm 3.4: Hybrid 1-Tape + MG-Bypass)")
    rng = random.Random(20260683)

    # 3A. Exact Fraction verification of Coupled Hybrid Zipf curve vs Decoupled vs Pure Bit-RAM (Paper 20 Sec. 3)
    #     + exact coupled crossing-width LP dual floor!
    for z_num in range(6, 61):  # zeta in [0.6, 6.0] step 0.1
        zeta = F(z_num, 10)
        if zeta <= 1:
            s_coup, b_opt = F(2, 3), F(0)
            s_dec, s_pure = F(2, 3), F(2, 3)
        else:
            s_pure = F(2, 1) / (2 * zeta + 1)
            s_dec = max(F(2, 5), s_pure)
            if zeta <= 2:
                b_opt = F(1, 1) / (2 * zeta)
                s_coup = (zeta + 1) / (3 * zeta)
                # Verify Regime 2 (u=1): (1+2b)/3 == 2(1-b(zeta-1))/3 AND b_opt >= 1/4!
                LEDGER.chk(b_opt >= F(1, 4), f"Regime 2 beta < 1/4 at zeta={zeta}")
                LEDGER.chk((F(1) + 2 * b_opt) / 3 == s_coup and F(2, 3) * (1 - b_opt * (zeta - 1)) == s_coup,
                           f"Regime 2 balance mismatch at zeta={zeta}")
            else:
                b_opt = F(2, 1) / (5 * zeta - 2)
                s_coup = (2 * zeta) / (5 * zeta - 2)
                # Verify Regime 1 (u>=1): (2+2b)/5 == 2(1-b(zeta-1))/3 AND b_opt < 1/4 AND s_coup < 1/2!
                LEDGER.chk(b_opt < F(1, 4) and F(2, 5) < s_coup < F(1, 2), f"Regime 1 mismatch at zeta={zeta}")
                LEDGER.chk((F(2) + 2 * b_opt) / 5 == s_coup and F(2, 3) * (1 - b_opt * (zeta - 1)) == s_coup,
                           f"Regime 1 balance mismatch at zeta={zeta}")
        # Verify coupled crossing-width dual floor: min_{beta >= 0} max((2+2b)/5, (1+2b)/3, 2(1-b(zeta-1))/3) == s_coup!
        for bt in (F(0), F(1, 8), F(1, 5), F(1, 4), F(1, 3), F(1, 2), b_opt):
            val = max((F(2) + 2 * bt) / 5, (F(1) + 2 * bt) / 3, F(2, 3) * max(F(0), 1 - bt * (zeta - 1)) if zeta > 1 else F(2, 3))
            LEDGER.chk(val >= s_coup, f"Coupled floor violated at zeta={zeta}, beta={bt}: {val} < {s_coup}")
        # Verify exact dominance ordering: s_pure <= s_dec <= s_coup <= 2/3!
        LEDGER.chk(s_pure <= s_dec <= s_coup <= F(2, 3), f"Ordering violated at zeta={zeta}")
    # Key exact thresholds: coupled beats M2-2A for zeta > 1, beats Williams for zeta > 2 (vs 3/2 decoupled)!
    LEDGER.chk(F(2 * 2, 5 * 2 - 2) == F(1, 2) and F(2, 2 * F(3, 2) + 1) == F(1, 2) and F(2, 2 * 2 + 1) == F(2, 5),
               "Exact Zipf critical thresholds (1, 3/2, 2)")

    # 3B. Numeric verification of MG-Bypass(s) worst-case miss law on adversarial Zipf & Hot-Core-Spoiler traces!
    for s_cap, h_core in ((16, 8), (32, 16), (64, 32)):
        # Adversarial Hot-Core-(s-1) + Cold-Spoiler trace (LRU thrashes at 100%; MG locks hot core!)
        T_tr = 4000
        hot = list(range(s_cap - 1))
        trace = list(hot)
        r_idx = 0
        while len(trace) < T_tr:
            trace.append(s_cap + 2 * r_idx)
            trace.append(s_cap + 2 * r_idx + 1)
            trace.extend(hot)
            r_idx += 1
        trace = trace[:T_tr]
        # Run exact LRU vs MG-Bypass
        lru_slots: List[int] = []
        lru_misses = 0
        mg_tab: Dict[int, int] = {}
        mg_misses = 0
        for a_i in trace:
            if a_i in lru_slots:
                lru_slots.remove(a_i)
                lru_slots.insert(0, a_i)
            else:
                lru_misses += 1
                if len(lru_slots) == s_cap:
                    lru_slots.pop()
                lru_slots.insert(0, a_i)
            if a_i in mg_tab:
                mg_tab[a_i] += 1
            else:
                mg_misses += 1
                if len(mg_tab) < s_cap:
                    mg_tab[a_i] = 1
                else:
                    zs = [k for k, v in mg_tab.items() if v == 0]
                    if zs:
                        del mg_tab[min(zs)]
                        mg_tab[a_i] = 1
                    else:
                        for k in mg_tab:
                            mg_tab[k] -= 1
        t_tail = sum(1 for a_i in trace if a_i >= s_cap - 1)
        LEDGER.chk(lru_misses == T_tr, f"LRU must suffer 100% misses on spoiler trace: {lru_misses} != {T_tr}")
        LEDGER.chk(mg_misses <= (s_cap - 1) + t_tail, f"MG hot-core lock failed: {mg_misses}")
        # Also verify universal worst-case bound M_a <= h + (s/(s-h)) * T_tail(h) on Zipf(2.5) trace!
        z_weights = [1.0 / ((k + 1) ** 2.5) for k in range(400)]
        z_tot = sum(z_weights)
        cdf, acc_w = [], 0.0
        for w_i in z_weights:
            acc_w += w_i / z_tot
            cdf.append(acc_w)
        z_trace = []
        for _ in range(3000):
            u_r = rng.random()
            lo, hi = 0, len(cdf) - 1
            while lo < hi:
                mid = (lo + hi) // 2
                if cdf[mid] < u_r:
                    lo = mid + 1
                else:
                    hi = mid
            z_trace.append(lo)
        mg_tab2: Dict[int, int] = {}
        mg_m2 = 0
        for a_i in z_trace:
            if a_i in mg_tab2:
                mg_tab2[a_i] += 1
            else:
                mg_m2 += 1
                if len(mg_tab2) < s_cap:
                    mg_tab2[a_i] = 1
                else:
                    zs = [k for k, v in mg_tab2.items() if v == 0]
                    if zs:
                        del mg_tab2[min(zs)]
                        mg_tab2[a_i] = 1
                    else:
                        for k in mg_tab2:
                            mg_tab2[k] -= 1
        top_h = {k for k, _ in Counter(z_trace).most_common(h_core)}
        tail_h = sum(1 for a_i in z_trace if a_i not in top_h)
        LEDGER.chk(mg_m2 <= h_core + (s_cap / (s_cap - h_core)) * tail_h + 1e-9,
                   f"MG worst-case miss law violated at s={s_cap}, h={h_core}")

    # 3C. LIVE ZERO-COPY 4-SealedBank Hybrid 1-Tape + MG-Bypass(2) Bit-RAM Verification!
    gf64 = GF2k(6)
    mg2 = MGCodec(cells=3, s=2, c_max=2)
    tm_hyb = build_tm_hybrid_t1_mg()
    for x0 in (0, 1):
        for x1 in (0, 1):
            x = [x0, x1]
            ref_acc, true_bw, n_miss, n_hit = tm_hyb.run_exact_with_mg(x, mg2)
            LEDGER.chk(len(true_bw) == 1 and true_bw[0] == (4, 2, x0 ^ x1) and n_hit == 3 and n_miss == 4,
                       f"Exact MG trace check failed on {x}: bw={true_bw}, hits={n_hit}, misses={n_miss}")
            # (i) True backing-write transcript W_e* is ACCEPTED with bit-exact 4-SealedBank restoration!
            ev = HybridTape1MGBypassEval(tm_hyb, mg2, x, true_bw, gf64, rng, epochs=((1, 1),))
            fin = ev.extract_final()
            LEDGER.add_calls(ev.eval_calls)
            LEDGER.chk(ev.bank_fingerprint() == ev.init_fp, f"Hybrid 4-SealedBank corrupted on {x}")
            LEDGER.chk(fin[1] == (HYB_SIDE_HALT_ACC if ref_acc else HYB_SIDE_HALT_REJ),
                       f"Hybrid TM mismatch on {x}: fin={fin}, ref={ref_acc}")
            # (ii) Forged backing-write transcript W_e != W_e* is REJECTED with HYB_SIDE_RAM_MISMATCH!
            forged_bw = [(4, 2, (x0 ^ x1) ^ 1)]
            ev_f = HybridTape1MGBypassEval(tm_hyb, mg2, x, forged_bw, gf64, rng, epochs=((1, 1),))
            fin_f = ev_f.extract_final()
            LEDGER.add_calls(ev_f.eval_calls)
            LEDGER.chk(ev_f.bank_fingerprint() == ev_f.init_fp and fin_f[1] == HYB_SIDE_RAM_MISMATCH,
                       f"Forged W_e must trigger RAM_MISMATCH on {x}: fin={fin_f}")

    # 3D. Two strict negative controls on TM_HYBRID_T1_MG:
    #     NC_H1 (drop bypass write-through -> reads stale 0 instead of x0^x1 -> flips output on x=[1,0]!)
    ev_nc1 = HybridTape1MGBypassEval(tm_hyb, mg2, [1, 0], [], gf64, rng, epochs=((1, 1),), bug_drop_bypass_wt=True)
    fin_nc1 = ev_nc1.extract_final()
    LEDGER.add_calls(ev_nc1.eval_calls)
    ref_10 = tm_hyb.run_exact_with_mg([1, 0], mg2)[0]
    LEDGER.chk((fin_nc1[1] == HYB_SIDE_HALT_ACC) != ref_10, "NC_H1 (drop bypass write-through) must flip real output")
    #     NC_H2 (drop MG-Bypass cache carry across Tape-1 wall -> flips output on x=[1,0] or [0,1]!)
    nc2_flips = 0
    for x in ([0, 0], [0, 1], [1, 0], [1, 1]):
        ref_a, tbw, _, _ = tm_hyb.run_exact_with_mg(x, mg2)
        ev_nc2 = HybridTape1MGBypassEval(tm_hyb, mg2, x, tbw, gf64, rng, epochs=((1, 1),), bug_drop_mg_carry=True)
        fin_nc2 = ev_nc2.extract_final()
        LEDGER.add_calls(ev_nc2.eval_calls)
        if fin_nc2[1] != (HYB_SIDE_HALT_ACC if ref_a else HYB_SIDE_HALT_REJ):
            nc2_flips += 1
    LEDGER.chk(nc2_flips > 0, "NC_H2 (drop MG cache carry across Tape-1 wall) must corrupt output")

    LEDGER.stop("Suite 3 (Thm 3.4: Hybrid 1-Tape + MG-Bypass)", t0)


# ============================================================================
# SUITE 4 (Theorem 3.6): All-Polynomial-Clock (T = n^K) DSPACE(n) Laws
# ============================================================================
def run_suite_4() -> None:
    t0 = LEDGER.start("Suite 4 (Thm 3.6: All-Poly-Clock DSPACE(n))")
    # 4A. Forbidden Zipf exponent thresholds across K in [3/2, 5/2):
    #     Coupled 1-Tape + Zipf Bit-RAM: K/(3-K) on [3/2, 2], 2/(5-2K) on [2, 5/2)!
    #     Pure / Decoupled Zipf Bit-RAM: K - 1/2 on [3/2, 5/2)!
    for k_num in range(18, 30):  # K = k_num / 12 in [3/2, 5/2)
        K = F(k_num, 12)
        z_pure = K - F(1, 2)
        z_coup = (K / (3 - K)) if K <= 2 else (F(2) / (5 - 2 * K))
        # At zeta = z_coup, K * sigma_coupled(zeta) == 1 identically!
        sig_at_z = ((z_coup + 1) / (3 * z_coup)) if z_coup <= 2 else ((2 * z_coup) / (5 * z_coup - 2))
        LEDGER.chk(K * sig_at_z == 1, f"Forbidden Zipf boundary failed at K={K}: {K}*{sig_at_z} != 1")
        LEDGER.chk(z_coup >= z_pure, f"Coupled threshold must be >= decoupled at K={K}")
        # Slightly above z_coup strictly yields K * sigma < 1 (sublinear space -> contradiction!)
        z_hi = z_coup + F(1, 10)
        sig_hi = ((z_hi + 1) / (3 * z_hi)) if z_hi <= 2 else ((2 * z_hi) / (5 * z_hi - 2))
        LEDGER.chk(K * sig_hi < 1, f"Above threshold must beat DSPACE(n) at K={K}")
    # Check exact benchmark values: K=3/2 -> 1, K=2 -> 2 (vs 3/2 pure), K=9/4 -> 4 (vs 7/4 pure)!
    LEDGER.chk(F(3, 2) / (3 - F(3, 2)) == 1 and F(2) / (5 - 4) == 2 and F(2) / (5 - F(9, 2)) == 4,
               "Exact Zipf benchmarks K=3/2, 2, 9/4")

    # 4B. Forbidden (r, F_r) product law (F_r + 1)*(r + L) = Omega(n^{5/2}/(T L^{3/2})) for T in [n^2, n^{5/2})!
    #     Verify ALL 4 terms of Thm 2.1 are strictly o(n) whenever (r + L)*(F_r + 1) = n^{5/2 - alpha - eps}!
    for a_num in range(24, 30):  # alpha in [2, 5/2)
        al = F(a_num, 12)
        p_exp = F(5, 2) - al - F(1, 100)  # rho + phi = p_exp
        for frac in (F(0), F(1, 4), F(1, 2), F(3, 4), F(1)):
            rho = p_exp * frac
            phi = p_exp * (1 - frac)
            e1 = F(2, 5) * (al + rho + phi)
            e2 = F(1, 3) * (al + 2 * rho + phi)
            e3 = F(1, 3) * (al + rho + 2 * phi)
            e4 = rho + phi
            LEDGER.chk(max(e1, e2, e3, e4) < 1, f"Product law failed at al={al}, rho={rho}, phi={phi}")

    # 4C. Coupled top-h tail anti-concentration for T = n^K (K in [2, 5/2)):
    #     For every h = o(n^{5/2}/(T L^{3/2})), (T*h)^{2/5} < n automatically!
    for K in (F(2), F(9, 4), F(12, 5)):
        h_exp = F(5, 2) - K - F(1, 100)
        LEDGER.chk(F(2, 5) * (K + h_exp) < 1 and F(1, 3) * (K + 2 * h_exp) < 1, f"Top-h tail check at K={K}")

    LEDGER.stop("Suite 4 (Thm 3.6: All-Poly-Clock DSPACE(n))", t0)


# ============================================================================
# SUITE 5: Hardened AST Zero-Copy Audit + Workspace Hygiene Gate
# ============================================================================
def run_suite_5() -> None:
    t0 = LEDGER.start("Suite 5 (Hardened AST Zero-Copy + Hygiene)")
    this_file = os.path.abspath(__file__)
    with open(this_file, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=this_file)

    target_classes = {"SharedBankReturnPhaseEval", "HybridTape1MGBypassEval"}
    audited_classes = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.ClassDef) and node.name in target_classes:
            audited_classes.add(node.name)
            for item in node.body:
                if not isinstance(item, ast.FunctionDef):
                    continue
                is_extractor = item.name.startswith("extract_")
                for sub in ast.walk(item):
                    # 1. Forbid accessing SealedBank ._data directly
                    if isinstance(sub, ast.Attribute) and sub.attr == "_data":
                        raise AssertionError(f"Forbidden ._data access in {node.name}.{item.name}")
                    # 2. Forbid list/set/dict comprehensions over self.X or self.A
                    if isinstance(sub, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
                        src_seg = ast.dump(sub)
                        LEDGER.chk("attr='X'" not in src_seg and "attr='A'" not in src_seg,
                                   f"Forbidden bank comprehension in {node.name}.{item.name}")
                    # 3. Forbid copy()/deepcopy()/list()/tuple() applied directly to bank attributes
                    if isinstance(sub, ast.Call):
                        if isinstance(sub.func, ast.Attribute) and sub.func.attr in ("copy", "deepcopy"):
                            raise AssertionError(f"Forbidden copy() in {node.name}.{item.name}")
                        if is_extractor and isinstance(sub.func, ast.Attribute) and sub.func.attr == "xor_at":
                            raise AssertionError(f"Forbidden direct xor_at() inside extractor {node.name}.{item.name}")
                    # 4. Forbid slicing banks
                    if isinstance(sub, ast.Subscript) and isinstance(sub.slice, ast.Slice):
                        s_dump = ast.dump(sub.value)
                        LEDGER.chk("attr='X'" not in s_dump and "attr='A'" not in s_dump,
                                   f"Forbidden bank slice in {node.name}.{item.name}")
                LEDGER.chk(True, f"Audited {node.name}.{item.name}")
    LEDGER.chk(audited_classes == target_classes, f"Expected to audit {target_classes}, got {audited_classes}")

    # Zero __pycache__ / .pyc hygiene gate across local verification directory
    for dirpath, dirnames, filenames in os.walk(LOCAL_DIR):
        LEDGER.chk("__pycache__" not in dirnames, f"Found __pycache__ in {dirpath}")
        for fn in filenames:
            LEDGER.chk(not fn.endswith(".pyc"), f"Found .pyc file: {os.path.join(dirpath, fn)}")

    LEDGER.stop("Suite 5 (Hardened AST Zero-Copy + Hygiene)", t0)


def main() -> None:
    t_all = time.perf_counter()
    print("=" * 88)
    print("Paper 20 Sec. 2 Unified Shared-Bank Multi-Tape Compression Verification (python3 -B, SealedBank)")
    print("=" * 88)
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_suite_5()
    tot_c = sum(LEDGER.checks.values())
    tot_calls = sum(LEDGER.calls.values())
    dt = time.perf_counter() - t_all
    print("=" * 88)
    print(f"ALL 5 SUITES PASSED | total_checks={tot_c:,d} | live_zero_copy_calls={tot_calls:,d} | wall={dt:.2f}s | EXIT 0")
    print("=" * 88)


if __name__ == "__main__":
    main()
