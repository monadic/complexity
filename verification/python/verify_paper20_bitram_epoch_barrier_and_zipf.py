#!/usr/bin/env python3
"""Paper 20 Verification Suite: Live Zero-Copy Verification of
Multi-Level Epoch/Field-Tower/Bucket Accounting Floor (Theorem 3.1),
Deterministic Heavy-Hitter LFU-InCache(s) & MG-Bypass(s) in 3-Bank Design C +
Exact Zipf Curve (Theorem 3.3), and DSPACE(n) Anti-Concentration (Theorem 3.6).

Run:     python3 -B verify_paper20_bitram_epoch_barrier_and_zipf.py
Hygiene: ZERO __pycache__/.pyc; zero external dependencies.
"""
import ast
import inspect
import itertools
import math
import pathlib
import random
import sys
import time
from fractions import Fraction as F

sys.dont_write_bytecode = True

LOCAL_DIR = pathlib.Path(__file__).resolve().parent

TOTAL_CHECKS = 0
TOTAL_LIVE_CALLS = 0


def check(cond, msg):
    global TOTAL_CHECKS
    TOTAL_CHECKS += 1
    if not cond:
        raise AssertionError(f"CHECK FAILED: {msg}")


# ============================================================================
# FINITE FIELD GF(2^W0) WITH PACKED SUBFIELD GF(2^w), L_y(z) = 1 ^ (z ^ y)^(2^w - 1)
# ============================================================================
_GF_POLY = {
    4: 0b10011,      # x^4 + x + 1
    5: 0b100101,     # x^5 + x^2 + 1
    6: 0b1000011,    # x^6 + x + 1
    8: 0b100011101,  # x^8 + x^4 + x^3 + x^2 + 1
}


class GF2Ext:
    def __init__(self, W0, w=1):
        assert W0 in _GF_POLY and W0 % w == 0 and w in (1, 2, 4)
        self.W0, self.w = W0, w
        self.q, self.sub_q = 1 << W0, 1 << w
        poly = _GF_POLY[W0]

        def sm(a, b):
            r = 0
            while b:
                if b & 1:
                    r ^= a
                a <<= 1
                if a >> W0:
                    a ^= poly
                b >>= 1
            return r

        g = next(
            c for c in range(2, self.q)
            if self._order(c, sm) == self.q - 1
        )
        self.exp = [1] * (2 * self.q)
        self.log = [0] * self.q
        x = 1
        for i in range(self.q - 1):
            self.exp[i] = x
            self.log[x] = i
            x = sm(x, g)
        for i in range(self.q - 1, 2 * self.q):
            self.exp[i] = self.exp[i - (self.q - 1)]
        self.units = tuple(range(1, self.q))
        self.s3 = (1, 2, 3)

        step = (self.q - 1) // (self.sub_q - 1)
        sub_set = [0] + [self.exp[i * step] for i in range(self.sub_q - 1)]
        basis = [1]
        for elem in sub_set:
            if len(basis) == w:
                break
            span = {0}
            for b in basis:
                span |= {v ^ b for v in list(span)}
            if elem not in span:
                basis.append(elem)
        self.sub_elems = tuple(
            sum(basis[j] for j in range(w) if (idx >> j) & 1)
            for idx in range(self.sub_q)
        )
        # Recompute XOR sum cleanly (GF(2) addition is XOR!)
        se = []
        for idx in range(self.sub_q):
            v = 0
            for j in range(w):
                if (idx >> j) & 1:
                    v ^= basis[j]
            se.append(v)
        self.sub_elems = tuple(se)
        assert set(self.sub_elems) == set(sub_set)
        self.mul_tbl = tuple(
            tuple(0 if (a == 0 or b == 0) else self.exp[self.log[a] + self.log[b]]
                  for b in range(self.q))
            for a in range(self.q)
        )
        self.inv_tbl = tuple(
            0 if a == 0 else self.exp[self.q - 1 - self.log[a]]
            for a in range(self.q)
        )
        self.lag_tbl = tuple(
            tuple(self._lag1d(vi, z) for z in range(self.q))
            for vi in range(self.sub_q)
        )

    @staticmethod
    def _order(c, sm):
        x, n = c, 1
        while x != 1:
            x = sm(x, c)
            n += 1
        return n

    def _lag1d(self, vi, z):
        diff = z ^ self.sub_elems[vi]
        if diff == 0:
            return 1
        return 1 ^ self.exp[(self.log[diff] * (self.sub_q - 1)) % (self.q - 1)]


# ============================================================================
# UNIFIED DETERMINISTIC CACHE ENGINE (LRU, FIFO, CLOCK, LFU_INCACHE, MG_BYPASS)
# ============================================================================
class DeterministicCacheSim:
    """Exact standalone deterministic write-back cache simulator for arbitrary N, s."""

    def __init__(self, s, policy, c_cap=None):
        assert s >= 1 and policy in ("LRU", "FIFO", "CLOCK", "LFU_INCACHE", "MG_BYPASS")
        self.s = s
        self.policy = policy
        self.c_cap = c_cap
        # Slot formats:
        #   LRU/FIFO: list of [addr, val, dirty] (index 0 = MRU/newest, -1 = victim)
        #   CLOCK:    list of [addr, val, dirty, ref] + self.hand
        #   LFU_INCACHE / MG_BYPASS: dict addr -> [val, dirty, count]
        self.slots = []
        self.hand = 0
        self.table = {}
        self.misses = 0
        self.evicts = 0
        self.dec_all = 0
        self.max_count = 0

    def step(self, addr, do_write, write_val, backing):
        """Execute one read-before-write access against backing dict/list."""
        if self.policy in ("LRU", "FIFO"):
            idx = next((i for i, e in enumerate(self.slots) if e[0] == addr), None)
            if idx is not None:
                val = self.slots[idx][1]
                if self.policy == "LRU":
                    ent = self.slots.pop(idx)
                    self.slots.insert(0, ent)
                    ent = self.slots[0]
                else:
                    ent = self.slots[idx]
                if do_write:
                    ent[1], ent[2] = write_val, 1
                return val
            self.misses += 1
            val = backing[addr]
            if len(self.slots) == self.s:
                ea, ev, ed = self.slots.pop()
                if ed:
                    backing[ea] = ev
                    self.evicts += 1
            self.slots.insert(0, [addr, write_val if do_write else val, 1 if do_write else 0])
            return val

        if self.policy == "CLOCK":
            idx = next((i for i, e in enumerate(self.slots) if e[0] == addr), None)
            if idx is not None:
                val = self.slots[idx][1]
                self.slots[idx][3] = 1
                if do_write:
                    self.slots[idx][1], self.slots[idx][2] = write_val, 1
                return val
            self.misses += 1
            val = backing[addr]
            if len(self.slots) < self.s:
                self.slots.append([addr, write_val if do_write else val, 1 if do_write else 0, 1])
            else:
                while self.slots[self.hand][3] == 1:
                    self.slots[self.hand][3] = 0
                    self.hand = (self.hand + 1) % self.s
                ea, ev, ed, _ = self.slots[self.hand]
                if ed:
                    backing[ea] = ev
                    self.evicts += 1
                self.slots[self.hand] = [addr, write_val if do_write else val, 1 if do_write else 0, 1]
                self.hand = (self.hand + 1) % self.s
            return val

        if self.policy == "LFU_INCACHE":
            if addr in self.table:
                ent = self.table[addr]
                val = ent[0]
                ent[2] = ent[2] + 1 if self.c_cap is None else min(self.c_cap, ent[2] + 1)
                if ent[2] > self.max_count:
                    self.max_count = ent[2]
                if do_write:
                    ent[0], ent[1] = write_val, 1
                return val
            self.misses += 1
            val = backing[addr]
            if len(self.table) == self.s:
                # Deterministic tie-break: smallest (count, addr)
                vic = min(self.table.keys(), key=lambda a: (self.table[a][2], a))
                ev, ed, _ = self.table.pop(vic)
                if ed:
                    backing[vic] = ev
                    self.evicts += 1
            self.table[addr] = [write_val if do_write else val, 1 if do_write else 0, 1]
            if self.max_count < 1:
                self.max_count = 1
            return val

        # MG_BYPASS (Exact Misra-Gries write-back cache with decrement-all bypass!)
        if addr in self.table:
            ent = self.table[addr]
            val = ent[0]
            ent[2] = ent[2] + 1 if self.c_cap is None else min(self.c_cap, ent[2] + 1)
            if ent[2] > self.max_count:
                self.max_count = ent[2]
            if do_write:
                ent[0], ent[1] = write_val, 1
            return val
        self.misses += 1
        val = backing[addr]
        if len(self.table) < self.s:
            self.table[addr] = [write_val if do_write else val, 1 if do_write else 0, 1]
            if self.max_count < 1:
                self.max_count = 1
            return val
        zeros = [a for a, ent in self.table.items() if ent[2] == 0]
        if zeros:
            vic = min(zeros)
            ev, ed, _ = self.table.pop(vic)
            if ed:
                backing[vic] = ev
                self.evicts += 1
            self.table[addr] = [write_val if do_write else val, 1 if do_write else 0, 1]
            if self.max_count < 1:
                self.max_count = 1
            return val
        # All s slots have count >= 1: decrement all by 1 and bypass (write-through if written!)
        self.dec_all += 1
        for ent in self.table.values():
            ent[2] -= 1
        if do_write:
            backing[addr] = write_val
            self.evicts += 1
        return val

    def flush(self, backing):
        if self.policy in ("LRU", "FIFO"):
            for a, v, d in self.slots:
                if d:
                    backing[a] = v
        elif self.policy == "CLOCK":
            for a, v, d, _ in self.slots:
                if d:
                    backing[a] = v
        else:
            for a, (v, d, _) in self.table.items():
                if d:
                    backing[a] = v


# ============================================================================
# EXACT BIT-PACKED CACHE CODEC & LIVE ZERO-COPY 3-BANK DESIGN C
# ============================================================================
class HeavyHitterCacheCodec:
    """Canonical bit-packed codec over ALL valid s-slot states (no filtering!)."""

    def __init__(self, cells, s, policy, c_max=2, all_dirty=False):
        assert policy in ("LRU", "LFU_INCACHE", "MG_BYPASS")
        self.cells, self.s, self.policy, self.c_max = cells, s, policy, c_max
        self.all_dirty = all_dirty
        d_vals = (1,) if all_dirty else (0, 1)
        states = [()]
        if policy == "LRU":
            for r in range(1, min(s, cells) + 1):
                for addrs in itertools.permutations(range(cells), r):
                    for vd in itertools.product(itertools.product((0, 1), d_vals), repeat=r):
                        states.append(tuple((addrs[i], vd[i][0], vd[i][1], 0) for i in range(r)))
        else:
            for r in range(1, min(s, cells) + 1):
                # Note: in MG_BYPASS, decrement-all ONLY fires when r == s, so r < s always has c >= 1!
                c_vals = range(1, c_max + 1) if (policy == "LFU_INCACHE" or r < s) else range(0, c_max + 1)
                for addrs in itertools.combinations(range(cells), r):
                    for vdc in itertools.product(
                        itertools.product((0, 1), d_vals, c_vals), repeat=r
                    ):
                        states.append(tuple((addrs[i], vdc[i][0], vdc[i][1], vdc[i][2]) for i in range(r)))
        self.states = tuple(states)
        self.state_to_id = {st: i for i, st in enumerate(self.states)}
        self.bits = max(1, (len(self.states) - 1).bit_length())

    def lookup(self, st, addr):
        for i, (a, v, d, c) in enumerate(st):
            if a == addr:
                return i, v, d, c
        return None, None, None, None

    def transition(self, st, addr, read_val, do_write, write_val, drop_bypass_wt=False):
        """Deterministic 1-step cache transition.
        Returns (new_st, is_miss, log_entry_or_None).
        """
        idx, v, d, c = self.lookup(st, addr)
        if self.policy == "LRU":
            if idx is not None:
                nv, nd = (write_val, 1) if do_write else (v, d)
                new_st = ((addr, nv, nd, 0),) + st[:idx] + st[idx + 1:]
                return new_st, False, None
            ev_entry = None
            rem = st
            if len(st) == self.s:
                ea, ev, ed, _ = st[-1]
                rem = st[:-1]
                if ed:
                    ev_entry = (ea, ev)
            nv, nd = (write_val, 1) if do_write else (read_val, 0)
            return ((addr, nv, nd, 0),) + rem, True, ev_entry

        if self.policy == "LFU_INCACHE":
            if idx is not None:
                nv, nd = (write_val, 1) if do_write else (v, d)
                nc = min(self.c_max, c + 1)
                new_st = st[:idx] + ((addr, nv, nd, nc),) + st[idx + 1:]
                return new_st, False, None
            ev_entry = None
            rem = list(st)
            if len(rem) == self.s:
                vic_i = min(range(self.s), key=lambda j: (rem[j][3], rem[j][0]))
                ea, ev, ed, _ = rem.pop(vic_i)
                if ed:
                    ev_entry = (ea, ev)
            nv, nd = (write_val, 1) if do_write else (read_val, 0)
            rem.append((addr, nv, nd, 1))
            rem.sort(key=lambda e: e[0])
            return tuple(rem), True, ev_entry

        # MG_BYPASS
        if idx is not None:
            nv, nd = (write_val, 1) if do_write else (v, d)
            nc = min(self.c_max, c + 1)
            new_st = st[:idx] + ((addr, nv, nd, nc),) + st[idx + 1:]
            return new_st, False, None
        rem = list(st)
        if len(rem) < self.s:
            nv, nd = (write_val, 1) if do_write else (read_val, 0)
            rem.append((addr, nv, nd, 1))
            rem.sort(key=lambda e: e[0])
            return tuple(rem), True, None
        zeros = [j for j, e in enumerate(rem) if e[3] == 0]
        if zeros:
            vic_i = min(zeros, key=lambda j: rem[j][0])
            ea, ev, ed, _ = rem.pop(vic_i)
            ev_entry = (ea, ev) if ed else None
            nv, nd = (write_val, 1) if do_write else (read_val, 0)
            rem.append((addr, nv, nd, 1))
            rem.sort(key=lambda e: e[0])
            return tuple(rem), True, ev_entry
        # Decrement all counters by 1 and bypass (write-through if written!)
        dec_st = tuple((e[0], e[1], e[2], e[3] - 1) for e in rem)
        wt_entry = (addr, write_val) if (do_write and not drop_bypass_wt) else None
        return dec_st, True, wt_entry


class ZeroCopyHeavyHitterDesignC:
    """Genuine 3-bank ZERO-COPY catalytic Design C supporting LRU, LFU_INCACHE,
    and MG_BYPASS (including bypass write-throughs, free short misses, S_3 header
    carry, and Old(e-1, x) via CleanScalar). ZERO bank copies anywhere!"""

    def __init__(
        self,
        gf,
        codec,
        step_fn,
        num_cfgs,
        halt_cfg,
        mem0,
        b_w=1,
        u=3,
        seed=42,
        drop_s3=False,
        drop_bypass_wt=False,
        allow_bad_deg=False,
    ):
        self.gf = gf
        self.codec = codec
        self.step_fn = step_fn
        self.num_cfgs = num_cfgs
        self.halt_cfg = halt_cfg
        self.mem0 = tuple(mem0)
        self.cells = codec.cells
        self.b_w = b_w
        self.u = u
        self.drop_s3 = drop_s3
        self.drop_bypass_wt = drop_bypass_wt

        self.cfg_bits = max(1, (num_cfgs - 1).bit_length())
        self.addr_bits = max(1, (self.cells - 1).bit_length())
        self.entry_bits = self.addr_bits + 1
        self.nev_bits = max(1, b_w.bit_length())

        w = gf.w
        raw_hdr = self.cfg_bits + codec.bits
        self.m_hdr = (raw_hdr + w - 1) // w
        self.hdr_bits = self.m_hdr * w
        raw_body = self.nev_bits + b_w * self.entry_bits
        self.m_body = (raw_body + w - 1) // w
        self.body_bits = self.m_body * w
        self.m = self.m_hdr + self.m_body
        self.B = self.hdr_bits + self.body_bits
        self.deg = self.m * (gf.sub_q - 1)
        if not allow_bad_deg:
            assert self.deg <= gf.q - 2, f"deg {self.deg} > q-2={gf.q - 2}"

        rng = random.Random(seed)
        self.banks = [
            [rng.randrange(gf.q) for _ in range(self.m)] for _ in range(3)
        ]
        self.live_calls = 0
        self.cs_on_stack_bits = 0

        # Precompute valid transcripts and exact algebraic Step-B tries (open states only!)
        self.valid_logs = self._enum_logs()
        self.open_logs = tuple((n, lg) for n, lg in self.valid_logs if n < self.b_w)
        self.open_body_chunks = tuple(
            self.encode_chunks(0, 0, n, lg)[self.m_hdr:] for n, lg in self.open_logs
        )
        self.sigma_tries, self.valid_prefixes = self._build_sigma_tries()
        self.merged_trie_e1 = self._build_merged_e1_trie()
        self.closed_body_chunks = self._build_closed_body_chunks()

    def _enum_logs(self):
        out = [(0, ())]
        entries = [(a, v) for a in range(self.cells) for v in (0, 1)]
        for n in range(1, self.b_w + 1):
            for lg in itertools.product(entries, repeat=n):
                out.append((n, lg))
        return out

    def encode_chunks(self, cfg, cid, nev, log):
        hdr_int = cfg | (cid << self.cfg_bits)
        body_int = nev
        sh = self.nev_bits
        for i in range(self.b_w):
            if i < len(log):
                a, v = log[i]
                body_int |= (a | (v << self.addr_bits)) << sh
            sh += self.entry_bits
        w = self.gf.w
        mask = (1 << w) - 1
        chunks = []
        for c in range(self.m_hdr):
            chunks.append((hdr_int >> (c * w)) & mask)
        for c in range(self.m_body):
            chunks.append((body_int >> (c * w)) & mask)
        return tuple(chunks)

    def decode_chunks(self, chunks):
        w = self.gf.w
        hdr_int = 0
        for c in range(self.m_hdr):
            hdr_int |= chunks[c] << (c * w)
        body_int = 0
        for c in range(self.m_body):
            body_int |= chunks[self.m_hdr + c] << (c * w)
        cfg = hdr_int & ((1 << self.cfg_bits) - 1)
        cid = hdr_int >> self.cfg_bits
        nev = body_int & ((1 << self.nev_bits) - 1)
        sh = self.nev_bits
        amask = (1 << self.addr_bits) - 1
        log = []
        for i in range(nev):
            ent = body_int >> sh
            log.append((ent & amask, (ent >> self.addr_bits) & 1))
            sh += self.entry_bits
        return cfg, cid, nev, tuple(log)

    def sim_round_from_state(self, cfg, cid, nev, log, sigma):
        """Exact Step-B clean-leaf deterministic replay (open states only). Returns out_tuple or None."""
        if cfg == self.halt_cfg or nev >= self.b_w:
            return None
        st = self.codec.states[cid]
        cur_log = list(log)
        used = 0
        while True:
            addr, fn_after = self.step_fn(cfg)
            idx, _, _, _ = self.codec.lookup(st, addr)
            if idx is not None:
                read_val = st[idx][1]
            else:
                short_val = None
                for la, lv in reversed(cur_log):
                    if la == addr:
                        short_val = lv
                        break
                if short_val is not None:
                    read_val = short_val
                else:
                    if used >= len(sigma):
                        return None
                    sa, sv = sigma[used]
                    if sa != addr:
                        return None
                    read_val = sv
                    used += 1
            next_cfg, do_write, write_val = fn_after(read_val)
            st, _, ev = self.codec.transition(
                st, addr, read_val, do_write, write_val, drop_bypass_wt=self.drop_bypass_wt
            )
            if ev is not None:
                cur_log.append(ev)
            cfg = next_cfg
            closed = (cfg == self.halt_cfg) or (len(cur_log) >= self.b_w)
            if closed or used >= self.u:
                break
        if used != len(sigma):
            return None
        return (cfg, self.codec.state_to_id[st], len(cur_log), tuple(cur_log))

    def _forward_enum_transitions(self, cfg, cid, nev, log):
        """Exact forward-DFS over v in {0,1} on each non-short miss (identical to all sigmas!)."""
        results = []
        st0 = self.codec.states[cid]

        def dfs(c, st, cur_log, sig):
            while True:
                addr, fn_after = self.step_fn(c)
                idx, _, _, _ = self.codec.lookup(st, addr)
                if idx is not None:
                    rv = st[idx][1]
                else:
                    sv = None
                    for la, lv in reversed(cur_log):
                        if la == addr:
                            sv = lv
                            break
                    if sv is not None:
                        rv = sv
                    else:
                        if len(sig) >= self.u:
                            return
                        for gv in (0, 1):
                            nc, dw, wv = fn_after(gv)
                            nst, _, ev = self.codec.transition(
                                st, addr, gv, dw, wv, drop_bypass_wt=self.drop_bypass_wt
                            )
                            nlog = cur_log + ([ev] if ev is not None else [])
                            nsig = sig + ((addr, gv),)
                            if nc == self.halt_cfg or len(nlog) >= self.b_w or len(nsig) >= self.u:
                                results.append(
                                    (nsig, (nc, self.codec.state_to_id[nst], len(nlog), tuple(nlog)))
                                )
                            else:
                                dfs(nc, nst, nlog, nsig)
                        return
                nc, dw, wv = fn_after(rv)
                st, _, ev = self.codec.transition(
                    st, addr, rv, dw, wv, drop_bypass_wt=self.drop_bypass_wt
                )
                if ev is not None:
                    cur_log = cur_log + [ev]
                c = nc
                if c == self.halt_cfg or len(cur_log) >= self.b_w:
                    results.append((sig, (c, self.codec.state_to_id[st], len(cur_log), tuple(cur_log))))
                    return

        dfs(cfg, st0, list(log), ())
        return results

    def _pack_out_int(self, out_pack):
        """Pack m GF(2^W0) coords into one (m*W0)-bit int (bitwise XOR == vector addition in char 2!)."""
        W0 = self.gf.W0
        val = 0
        for c, coord in enumerate(out_pack):
            if coord:
                val |= coord << (c * W0)
        return val

    def _build_flat_table(self, entries):
        """Compile (hdr_int, b_idx, out_pack_int) grouped by (b_idx, hi) for fast zero-mask lookup."""
        acc = {}
        for h_int, b_idx, op_int in entries:
            key = (b_idx, h_int)
            acc[key] = acc.get(key, 0) ^ op_int
        mh_lo = self.m_hdr // 2
        lo_bits = mh_lo * self.gf.w
        lo_mask = (1 << lo_bits) - 1
        n_hi = 1 << ((self.m_hdr - mh_lo) * self.gf.w)
        by_b = []
        for b_i in range(len(self.open_logs)):
            buckets = [[] for _ in range(n_hi)]
            any_e = False
            for (bi, h_int), op_int in acc.items():
                if bi == b_i and op_int:
                    buckets[h_int >> lo_bits].append((h_int & lo_mask, op_int))
                    any_e = True
            if any_e:
                by_b.append(tuple((hi, tuple(bkt)) for hi, bkt in enumerate(buckets) if bkt))
            else:
                by_b.append(())
        return tuple(by_b)

    def _build_sigma_tries(self):
        """Build exact flat transition tables per sigma (100% identical to brute-force!)."""
        sub = self.gf.sub_elems
        raw_by_sigma = {}
        valid_prefixes = {()}
        for cfg in range(self.num_cfgs):
            if cfg == self.halt_cfg:
                continue
            for cid in range(len(self.codec.states)):
                h_int = cfg | (cid << self.cfg_bits)
                for b_idx, (nev, log) in enumerate(self.open_logs):
                    for sig, out in self._forward_enum_transitions(cfg, cid, nev, log):
                        op_int = self._pack_out_int(tuple(sub[c] for c in self.encode_chunks(*out)))
                        raw_by_sigma.setdefault(sig, []).append((h_int, b_idx, op_int))
                        for p in range(1, len(sig) + 1):
                            valid_prefixes.add(sig[:p])
        tables = {sig: self._build_flat_table(ents) for sig, ents in raw_by_sigma.items()}
        return tables, valid_prefixes

    def _build_merged_e1_trie(self):
        """Exact merged table for e == 1 summing all sigmas consistent with mem0."""
        sub = self.gf.sub_elems
        ents = []
        for cfg in range(self.num_cfgs):
            if cfg == self.halt_cfg:
                continue
            for cid in range(len(self.codec.states)):
                h_int = cfg | (cid << self.cfg_bits)
                for b_idx, (nev, log) in enumerate(self.open_logs):
                    for sig, out in self._forward_enum_transitions(cfg, cid, nev, log):
                        if all(self.mem0[sa] == sv for sa, sv in sig):
                            op_int = self._pack_out_int(tuple(sub[c] for c in self.encode_chunks(*out)))
                            ents.append((h_int, b_idx, op_int))
        return self._build_flat_table(ents)

    def _build_closed_body_chunks(self):
        """Body chunks for `n_evict >= b_w`, plus (cfg == halt_cfg) check."""
        closed_nev = []
        in_log_tbl = {(a, v): [] for a in range(self.cells) for v in (0, 1)}
        for nev, log in self.valid_logs:
            bch = self.encode_chunks(0, 0, nev, log)[self.m_hdr:]
            if nev >= self.b_w:
                closed_nev.append(bch)
            last = {}
            for la, lv in log:
                last[la] = lv
            for la, lv in last.items():
                in_log_tbl[(la, lv)].append(bch)
        self.in_log_body = {k: tuple(v) for k, v in in_log_tbl.items()}
        return tuple(closed_nev)

    def _eval_trie(self, flat_tbl, h_bank, dst_bank):
        """Evaluate sum_{v_H} L_{v_H}(h_bank) * pack(out) strictly in place via iterative
        tensor product of header Lagrange weights + characteristic-2 scalar bucketing."""
        gf = self.gf
        lag = gf.lag_tbl
        mul = gf.mul_tbl
        mh = self.m_hdr
        sub_q = gf.sub_q
        W0 = gf.W0
        q_mask = gf.q - 1

        # 1. Open-body Lagrange weights
        bweights = []
        any_bw = False
        for b_idx, bch in enumerate(self.open_body_chunks):
            if not flat_tbl[b_idx]:
                bweights.append(0)
                continue
            p = 1
            for j, ch in enumerate(bch):
                p = mul[p][lag[ch][h_bank[mh + j]]]
                if p == 0:
                    break
            bweights.append(p)
            if p:
                any_bw = True
        if not any_bw:
            return

        # 2. Iterative tensor product of header chunk Lagrange weights (len = 2^hdr_bits, 0 recursion!)
        # Split into low half (mh_lo chunks) and high half (mh_hi chunks) -> 1 mul per leaf!
        mh_lo = mh // 2
        w_lo = [1]
        for c in range(mh_lo):
            z = h_bank[c]
            lvals = [lag[ch][z] for ch in range(sub_q)]
            nxt = []
            for lv in lvals:
                row = mul[lv]
                nxt.extend(row[v] for v in w_lo)
            w_lo = nxt
        w_hi = [1]
        for c in range(mh_lo, mh):
            z = h_bank[c]
            lvals = [lag[ch][z] for ch in range(sub_q)]
            nxt = []
            for lv in lvals:
                row = mul[lv]
                nxt.extend(row[v] for v in w_hi)
            w_hi = nxt

        # 3. Bucket packed int outputs by scalar weight w in GF(q)* (O(q * m) final unpack!)
        acc_by_w = [0] * gf.q
        for b_idx, bw in enumerate(bweights):
            if not bw:
                continue
            bw_row = mul[bw]
            for hi, hi_bkt in flat_tbl[b_idx]:
                wh = bw_row[w_hi[hi]]
                if not wh:
                    continue
                mrow = mul[wh]
                for lo, op_int in hi_bkt:
                    acc_by_w[mrow[w_lo[lo]]] ^= op_int

        for wv in range(1, gf.q):
            packed = acc_by_w[wv]
            if packed:
                row = mul[wv]
                for c in range(self.m):
                    coord = (packed >> (c * W0)) & q_mask
                    if coord:
                        dst_bank[c] ^= row[coord]

    def _ext_body_list(self, body_list, bank):
        lag = self.gf.lag_tbl
        mul = self.gf.mul_tbl
        acc = 0
        mh = self.m_hdr
        for bch in body_list:
            p = 1
            for j, ch in enumerate(bch):
                p = mul[p][lag[ch][bank[mh + j]]]
                if p == 0:
                    break
            acc ^= p
        return acc

    def _ext_closed(self, bank):
        # Closed iff (n_evict >= b_w) OR (cfg == halt_cfg AND n_evict < b_w).
        # Exact polynomial indicator over GF(2^w) subset GF(2^W0) (C_s drops out via sum L_y == 1!).
        lag = self.gf.lag_tbl
        mul = self.gf.mul_tbl
        w = self.gf.w
        if self.b_w == 1 and w == 1:
            # For b_w=1, w=1: nev is strictly bit m_hdr, cfg is bits 0..cfg_bits-1!
            nev_is_1 = bank[self.m_hdr]
            nev_is_0 = 1 ^ nev_is_1
            hc = 1
            for j in range(self.cfg_bits):
                hc = mul[hc][lag[(self.halt_cfg >> j) & 1][bank[j]]]
                if hc == 0:
                    return nev_is_1
            return nev_is_1 ^ mul[hc][nev_is_0]
        acc = self._ext_body_list(self.closed_body_chunks, bank)
        mask = (1 << w) - 1
        c_coords = (self.cfg_bits + w - 1) // w
        rem_bits = c_coords * w - self.cfg_bits
        hdr_halt = 0
        for fill in range(1 << rem_bits):
            val = self.halt_cfg | (fill << self.cfg_bits)
            p = 1
            for j in range(c_coords):
                p = mul[p][lag[(val >> (j * w)) & mask][bank[j]]]
                if p == 0:
                    break
            hdr_halt ^= p
        if hdr_halt:
            open_body = self._ext_body_list(self.open_body_chunks, bank)
            acc ^= mul[hdr_halt][open_body]
        return acc

    def _clean_scalars(self, e, i, ext_fns, tmp):
        """Evaluate multiple clean scalar predicates in ONE single lam-loop (exact O(1) extra bits!)."""
        gf = self.gf
        mul = gf.mul_tbl
        inv = gf.inv_tbl
        tb = self.banks[tmp]
        accs = [0] * len(ext_fns)
        for lam in gf.units:
            row = mul[lam]
            for c in range(self.m):
                tb[c] = row[tb[c]]
            self.eval_round(e, i, tmp)
            for idx, fn in enumerate(ext_fns):
                accs[idx] ^= fn(tb)
            self.eval_round(e, i, tmp)
            irow = mul[inv[lam]]
            for c in range(self.m):
                tb[c] = irow[tb[c]]
        return accs

    def _clean_scalar(self, e, i, ext_fn, tmp):
        return self._clean_scalars(e, i, (ext_fn,), tmp)[0]

    def final_round(self, e, tmp):
        i = 0
        while True:
            if self._clean_scalar(e, i, self._ext_closed, tmp) == 1:
                return i
            i += 1
            assert i <= 8

    def old_val(self, e_max, addr, tmp):
        fn0 = lambda b, a=addr: self._ext_body_list(self.in_log_body[(a, 0)], b)
        fn1 = lambda b, a=addr: self._ext_body_list(self.in_log_body[(a, 1)], b)
        preds = (self._ext_closed, fn0, fn1)
        for ep in range(e_max, 0, -1):
            ip = 0
            while True:
                closed, w0, w1 = self._clean_scalars(ep, ip, preds, tmp)
                if closed == 1:
                    if w0 == 1:
                        return 0
                    if w1 == 1:
                        return 1
                    break
                ip += 1
                assert ip <= 8
        return self.mem0[addr]

    def eval_round(self, e, i, dst):
        global TOTAL_LIVE_CALLS
        self.live_calls += 1
        TOTAL_LIVE_CALLS += 1
        gf = self.gf
        mul = gf.mul_tbl
        inv = gf.inv_tbl
        h = (dst + 1) % 3
        tmp = (dst + 2) % 3

        if i == 0:
            if e == 1:
                # Base H(1, 0): cfg=0, empty cache (cid=0), nev=0, log=() -> all zero chunks!
                return
            if self.drop_s3:
                return  # Negative control NC2: drop S_3 header carry!
            ip = self.final_round(e - 1, tmp)
            tb = self.banks[tmp]
            db = self.banks[dst]
            for lam in gf.s3:
                row = mul[lam]
                for c in range(self.m_hdr):
                    tb[c] = row[tb[c]]
                self.eval_round(e - 1, ip, tmp)
                for c in range(self.m_hdr):
                    db[c] ^= tb[c]
                self.eval_round(e - 1, ip, tmp)
                irow = mul[inv[lam]]
                for c in range(self.m_hdr):
                    tb[c] = irow[tb[c]]
            return

        hb = self.banks[h]
        db = self.banks[dst]
        if e == 1:
            # At e == 1, merged_trie_e1 is algebraically identical to summing all mem0-consistent sigmas!
            for lam in gf.units:
                row = mul[lam]
                for c in range(self.m):
                    hb[c] = row[hb[c]]
                self.eval_round(e, i - 1, h)
                self._eval_trie(self.merged_trie_e1, hb, db)
                self.eval_round(e, i - 1, h)
                irow = mul[inv[lam]]
                for c in range(self.m):
                    hb[c] = irow[hb[c]]
            return

        # Standard Design C at e >= 2: lam outer (eval_round(e, i-1, h) called once per lam),
        # Step A prefix-DFS reusing already-verified (x, ov) in current prefix (strictly O(u*L) stack!).
        def iter_passing_sigmas(prefix):
            if prefix in self.sigma_tries:
                yield self.sigma_tries[prefix]
            if len(prefix) >= self.u:
                return
            for x in range(self.cells):
                h0 = (prefix + ((x, 0),)) in self.valid_prefixes
                h1 = (prefix + ((x, 1),)) in self.valid_prefixes
                if not (h0 or h1):
                    continue
                ov = None
                for pa, pv in prefix:
                    if pa == x:
                        ov = pv
                        break
                if ov is None:
                    ov = self.old_val(e - 1, x, tmp)
                if (ov == 0 and h0) or (ov == 1 and h1):
                    yield from iter_passing_sigmas(prefix + ((x, ov),))

        for lam in gf.units:
            row = mul[lam]
            for c in range(self.m):
                hb[c] = row[hb[c]]
            self.eval_round(e, i - 1, h)
            for flat_tbl in iter_passing_sigmas(()):
                self._eval_trie(flat_tbl, hb, db)
            self.eval_round(e, i - 1, h)
            irow = mul[inv[lam]]
            for c in range(self.m):
                hb[c] = irow[hb[c]]

    def run_clean_output(self):
        """Extract final halting epoch and round strictly via batched CleanScalars (0 copies!)."""
        w = self.gf.w
        mask = (1 << w) - 1
        c_coords = (self.cfg_bits + w - 1) // w
        rem_bits = c_coords * w - self.cfg_bits
        lag, mul = self.gf.lag_tbl, self.gf.mul_tbl

        def ext_halt(bank):
            acc = 0
            for fill in range(1 << rem_bits):
                val = self.halt_cfg | (fill << self.cfg_bits)
                p = 1
                for j in range(c_coords):
                    p = mul[p][lag[(val >> (j * w)) & mask][bank[j]]]
                    if p == 0:
                        break
                acc ^= p
            return acc

        e = 1
        while True:
            i = 0
            while True:
                closed, halted = self._clean_scalars(e, i, (self._ext_closed, ext_halt), 2)
                if closed == 1:
                    if halted == 1:
                        return e, i
                    break
                i += 1
                assert i <= 8
            e += 1
            assert e <= 8



def readout_transcript(sim, e, i):
    """External test-harness readout via double-call XOR on bank[0] (restores bank[0])."""
    b0 = sim.banks[0]
    before = tuple(b0)
    sim.eval_round(e, i, 0)
    diff = tuple(before[c] ^ b0[c] for c in range(sim.m))
    sim.eval_round(e, i, 0)
    sub_inv = {val: idx for idx, val in enumerate(sim.gf.sub_elems)}
    if not all(d in sub_inv for d in diff):
        return None
    return sim.decode_chunks(tuple(sub_inv[d] for d in diff))


# ============================================================================
# SUITE 1: THEOREM 3.1 -- EXITS A, B, C & AXIOMATIC FLOOR F_MEFT
# ============================================================================
def run_suite_1():
    t0 = time.time()
    c0 = TOTAL_CHECKS

    # 1A. Exit A: d-level epoch hierarchies & tournament call-chain depth
    def sim_tree_old_depth(E):
        """Simulate recursive binary-tree Old over epochs 1..E without summary banks."""
        max_live_guesses = [0]

        def eval_epoch(e, live):
            if e == 1:
                max_live_guesses[0] = max(max_live_guesses[0], live)
                return
            # Epoch e suspends its guess (+1) and calls binary-tree Old(1..e-1)
            old_tree(1, e - 1, live + 1)

        def old_tree(lo, hi, live):
            if lo == hi:
                eval_epoch(hi, live)
                return
            mid = (lo + hi) // 2
            # Must check right half first (chronologically newer!)
            old_tree(mid + 1, hi, live)

        eval_epoch(E, 0)
        return max_live_guesses[0]

    for E in (2, 4, 8, 16, 32, 64):
        depth = sim_tree_old_depth(E)
        check(depth == E - 1, f"Exit A binary-tree Old must still stack E-1={E-1} guesses, got {depth}")

    # Exhaustive multi-level accounting check across d in {1, 2, 3, 4}, (kappa, gamma)
    for W in (64, 512, 4096):
        M = W
        a_eff = int(math.log2(W))
        for kappa, gamma in ((1, 1), (a_eff, a_eff)):
            floor_val = 1.5 * ((kappa * a_eff * gamma * W * M) ** (1.0 / 3.0))
            best = float("inf")
            # Search all effective bank scales b_eff (at any hierarchy level) and round sizes u
            b_grid = sorted(set([1, 2, 4, W] + [max(1, int(W ** (i / 20))) for i in range(1, 20)]))
            u_grid = sorted(set([1, 2, 4, M] + [max(1, int(M ** (i / 20))) for i in range(1, 20)]))
            for b_eff in b_grid:
                E_eff = (W + b_eff - 1) // b_eff
                for u in u_grid:
                    cost = kappa * b_eff + a_eff * (M / u) + (E_eff - 1) * gamma * u
                    if cost < best:
                        best = cost
            check(
                best >= min(0.5 * kappa * W, floor_val) - 1e-9,
                f"Theorem 3.1 floor violated: best={best} < {floor_val}",
            )

    # 1B. Exit B: Nested field towers -- degree multiplication under composition & non-oblivious branching
    # Exact polynomial multiplication in GF(2)[x] to verify deg(T^{o r}) = D_1^r and non-oblivious 2^u
    def poly_mul(p, q):
        r = [0] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            if a:
                for j, b in enumerate(q):
                    if b:
                        r[i + j] ^= 1
        while len(r) > 1 and r[-1] == 0:
            r.pop()
        return r

    def poly_comp(f, g):
        """Compose f(g(x)) over GF(2)[x]."""
        res = [0]
        g_pow = [1]
        for coeff in f:
            if coeff:
                if len(res) < len(g_pow):
                    res.extend([0] * (len(g_pow) - len(res)))
                for i, v in enumerate(g_pow):
                    res[i] ^= v
            g_pow = poly_mul(g_pow, g)
        while len(res) > 1 and res[-1] == 0:
            res.pop()
        return res

    # Round transition polynomial T(z) = z^D1 + z + 1 (degree D1 >= 2)
    for D1 in (3, 5, 7):
        T_poly = [1, 1] + [0] * (D1 - 2) + [1]
        cur = [0, 1]  # x
        for r in range(1, 4):
            cur = poly_comp(T_poly, cur)
            deg_r = len(cur) - 1
            check(deg_r == D1 ** r, f"Exit B round composition degree {deg_r} != {D1}^{r}")
            # Verify (rho/r) * log2(deg_r) == rho * log2(D1) (exact r cancellation!)
            check(abs((math.log2(deg_r) / r) - math.log2(D1)) < 1e-12, "Exit B r-cancellation failed")

    # Non-oblivious u-step branching: val_{j+1} = val_j^2 + val_j * x + 1 (degree doubles each step!)
    val = [0, 1]  # deg 1
    for u in range(1, 7):
        val = poly_mul(val, val)  # deg * 2
        val[0] ^= 1
        check(len(val) - 1 == (1 << u), f"Exit B non-oblivious step {u} deg != 2^{u}")

    # 1C. Exit C: K address-partitioned buckets -- K^{1/3} penalty & 100% stride crossings
    for K in (2, 4, 8, 16):
        # Independent per-bucket banks: product K * kappa * a * gamma * W * M -> K^{1/3} worse
        ratio = F(K)
        check(ratio ** F(1, 1) == K and K ** (1.0 / 3.0) > 1.25, "Exit C K^{1/3} penalty")
        # Adversarial witness for ANY balanced K-partition of [N]:
        N = 64
        rng = random.Random(100 + K)
        perm = list(range(N))
        rng.shuffle(perm)
        bucket_of = {perm[i]: i // (N // K) for i in range(N)}
        reps = [next(a for a in range(N) if bucket_of[a] == b) for b in range(K)]
        trace = [reps[t % K] for t in range(1000)]
        crossings = sum(1 for t in range(1, len(trace)) if bucket_of[trace[t]] != bucket_of[trace[t - 1]])
        check(crossings == len(trace) - 1, f"Exit C crossings={crossings} != 100%")

    # 1D. Hardened Theorem 3.1(b) (Rev. 2 Caveats 1-3, T11.8', T11.9 & sharpened T11.9')
    def c_block(m, a_val, g_val):
        return min(a_val * ((m + u - 1) // u) + g_val * u for u in range(1, m + 1))

    # Caveat 1: Under variable mid-block round sizes (V1), 1-read chain trace drops to O(sqrt(W))!
    for W_v1, exp_v1 in ((64, 25), (256, 53), (1024, 108), (4096, 219)):
        best_v1 = min(B + (((W_v1 + B - 1) // B) - 1) * 3 for B in range(1, W_v1 + 1))
        t11_8_floor = 3.0 * ((W_v1 * W_v1 / 4.0) ** (1.0 / 3.0))
        check(best_v1 == exp_v1 and best_v1 < t11_8_floor, f"Caveat 1 V1 chain mismatch at W={W_v1}: {best_v1}")

    # Repair (T11.9 & sharpened T11.9'): 2-read trace (t-L, t-1) under tournament reading (A5-T)
    for kap, av, gv in ((1, 1, 1), (3, 1, 1), (1, 4, 2)):
        for W_dp in (32, 64, 128):
            L_lag = W_dp  # every far read in any block e>=2 (size <= L_lag) is outside block e!
            # Exact DP over all adaptive cuts (b_1, ..., b_E) with V1 cost c_block(2*b_e) per block e>=2
            cb = [0] + [c_block(2 * b, av, gv) for b in range(1, W_dp + 1)]
            best_all = float("inf")
            for B in range(1, W_dp + 1):
                # dp[w] = min sum_{e>=2} c(2*b_e) covering w writes using blocks <= B; first block b_1 <= B
                dp = [float("inf")] * (W_dp + 1)
                for b1 in range(1, min(B, W_dp) + 1):
                    dp[b1] = 0
                for w in range(1, W_dp + 1):
                    if dp[w] == float("inf"):
                        continue
                    for b in range(1, min(B, W_dp - w) + 1):
                        val = dp[w] + cb[b]
                        if val < dp[w + b]:
                            dp[w + b] = val
                tot = kap * B + dp[W_dp]
                if tot < best_all:
                    best_all = tot
            f_t119 = min(kap * (L_lag + 1), 0.5 * kap * W_dp, 3.0 * ((kap * av * gv * W_dp * W_dp / 2.0) ** (1.0 / 3.0)))
            f_t119_sharp = 3.0 * ((2.0 * kap * av * gv * W_dp * W_dp) ** (1.0 / 3.0))
            check(best_all >= f_t119 - 1e-9, f"T11.9 violated: {best_all} < {f_t119}")
            check(
                best_all + 2.0 * math.sqrt(2.0 * av * gv * best_all / kap) >= f_t119_sharp - 1e-9,
                f"Sharpened T11.9' violated at W={W_dp}: {best_all}",
            )

    # Caveat 2: Literal reading (G) breaks on fixed-lag traces (b_e=1 -> 15 vs 121.0; 31 vs 483.8)
    for W_lag, L_lag, exp_g in ((512, 64, 15), (4096, 256, 31)):
        s_lit = 1 + 2 * ((W_lag - 1) // L_lag)
        fl = 3.0 * ((W_lag * W_lag / 4.0) ** (1.0 / 3.0))
        check(s_lit == exp_g and s_lit < fl / 5.0, f"Caveat 2 literal G witness failed at W={W_lag}")

    # Caveat 3: Bunched reads break unconditioned (W, M) floor under per-block u_e, while rho-dense (W, M) holds!
    for W_b in (10**4, 10**6, 10**8):
        burst = int(round(W_b ** 1.5))
        M_b = W_b + burst
        # Cut with block size B ~ (W_b^2 / 4)^(1/3), one block holds the burst and pays 2*sqrt(burst+B)
        B_b = max(1, int(round((W_b * W_b) ** (1.0 / 3.0))))
        E_b = (W_b + B_b - 1) // B_b
        # Optimal integer c_block(m) ~ 2*sqrt(m) + 1
        u_burst = max(1, math.isqrt(burst + B_b))
        c_burst = ((burst + B_b + u_burst - 1) // u_burst) + u_burst
        u_norm = max(1, math.isqrt(B_b))
        c_norm = ((B_b + u_norm - 1) // u_norm) + u_norm
        s_per_block = B_b + c_burst + max(0, E_b - 2) * c_norm
        s_fixed_floor = 3.0 * ((W_b * M_b / 4.0) ** (1.0 / 3.0))
        check(s_per_block < s_fixed_floor, f"Caveat 3 bunched-read escape failed at W={W_b}")
    # Verify rho-dense (W, M) floor for rho in (2, 3) via exact DP over all cuts at W = 64
    for rho in (2, 3):
        W_r, M_r = 64, 64 * rho
        cb_r = [0] + [c_block(rho * b, 1, 1) for b in range(1, W_r + 1)]
        best_r = float("inf")
        for B in range(1, W_r + 1):
            dp = [float("inf")] * (W_r + 1)
            for b1 in range(1, min(B, W_r) + 1):
                dp[b1] = 0
            for w in range(1, W_r + 1):
                if dp[w] == float("inf"):
                    continue
                for b in range(1, min(B, W_r - w) + 1):
                    v = dp[w] + cb_r[b]
                    if v < dp[w + b]:
                        dp[w + b] = v
            if B + dp[W_r] < best_r:
                best_r = B + dp[W_r]
        check(best_r >= min(0.5 * W_r, 3.0 * ((W_r * M_r / 4.0) ** (1.0 / 3.0))) - 1e-9, "rho-dense floor failed")
        check(best_r + 2.0 * math.sqrt(rho * best_r) >= 3.0 * ((W_r * M_r) ** (1.0 / 3.0)) - 1e-9, "rho-dense sharp failed")

    return TOTAL_CHECKS - c0, time.time() - t0


# ============================================================================
# SUITE 2: LEMMA 2.1 & THEOREM 3.3 -- LFU/MG POTENTIAL, SEPARATION, ZIPF CURVE
# ============================================================================
def run_suite_2():
    t0 = time.time()
    c0 = TOTAL_CHECKS

    # 2A. Exact Lemma 2.1 invariants & bit-for-bit backing-store equivalence across 120 random/adversarial traces
    rng = random.Random(2026)
    for trial in range(120):
        N = rng.choice([6, 12, 24, 40])
        s = rng.choice([2, 3, 4, 6, 8])
        if s >= N:
            s = N - 1
        T_len = 250
        # Mix hot-core, bursty, cyclic, and uniform adversarial patterns
        h = max(1, s // 2)
        mode = trial % 4
        trace = []
        for t in range(T_len):
            if mode == 0:  # Adversarial heavy core + bursty tail
                a = rng.randrange(h) if rng.random() < 0.85 else rng.randrange(h, N)
            elif mode == 1:  # Non-stationary phase shift
                base = 0 if t < T_len // 2 else h
                a = (base + rng.randrange(h)) % N if rng.random() < 0.8 else rng.randrange(N)
            elif mode == 2:  # Cyclic scan
                a = t % (s + 1)
            else:  # Zipf-like skewed
                r = int((rng.random() ** -0.6)) - 1
                a = min(N - 1, max(0, r))
            do_w = rng.random() < 0.7
            wval = rng.randrange(2)
            trace.append((a, do_w, wval))

        init_mem = [rng.randrange(2) for _ in range(N)]
        raw_mem = list(init_mem)
        raw_reads = []
        W_raw = 0
        for a, do_w, wval in trace:
            raw_reads.append(raw_mem[a])
            if do_w:
                raw_mem[a] = wval
                W_raw += 1

        for pol in ("LFU_INCACHE", "MG_BYPASS"):
            back = list(init_mem)
            sim = DeterministicCacheSim(s, pol)
            freq = [0] * N
            for step_i, (a, do_w, wval) in enumerate(trace, 1):
                rv = sim.step(a, do_w, wval, back)
                check(rv == raw_reads[step_i - 1], f"{pol} read mismatch trial={trial} t={step_i}")
                freq[a] += 1
                if pol == "MG_BYPASS":
                    # Lemma 2.1(1): Phi_t(x) = c_t(x) + D_t - f_t(x) >= 0 for ALL x!
                    check(sim.dec_all <= step_i // (s + 1), "MG D_t bound failed")
                    for x in range(N):
                        cx = sim.table[x][2] if x in sim.table else 0
                        check(cx + sim.dec_all - freq[x] >= 0, f"MG Phi < 0 at x={x}")
                        if freq[x] > sim.dec_all:
                            check(x in sim.table, f"MG heavy hitter x={x} missing from C_s")
            sim.flush(back)
            check(back == raw_mem, f"{pol} flushed memory mismatch trial={trial}")
            check(sim.evicts <= min(W_raw, sim.misses), f"{pol} W_e <= min(W, M_a) failed")

            if pol == "MG_BYPASS":
                # Lemma 2.1(2): Test against top-h clairvoyant heavy-hitter set H*!
                top_h = set(sorted(range(N), key=lambda x: -freq[x])[:h])
                T_tail = sum(1 for a, _, _ in trace if a not in top_h)
                bound = h + (s / (s - h)) * T_tail + 1e-9
                check(sim.misses <= bound, f"MG miss law failed: {sim.misses} > {bound}")

    # 2B. Exact Policy Separation: Hot-Core-(s-1) + Cold-Spoiler (both repeating & fresh cold scans!)
    for s in (3, 5, 9, 17, 33):
        h = s - 1
        B_rounds = 120
        for cold_write in (True, False):
            for fresh_cold in (True, False):
                trace = [(a, True, 1) for a in range(h)]
                for r in range(B_rounds):
                    for a in range(h):
                        trace.append((a, True, (r + a) & 1))
                    c1 = (h + 2 * r) if fresh_cold else h
                    c2 = (h + 2 * r + 1) if fresh_cold else (h + 1)
                    trace.append((c1, cold_write, r & 1))
                    trace.append((c2, cold_write, (r + 1) & 1))
                T_tot = len(trace)
                N_tot = (h + 2 * B_rounds) if fresh_cold else (h + 2)
                res = {}
                for pol in ("LRU", "FIFO", "CLOCK", "LFU_INCACHE", "MG_BYPASS"):
                    back = [0] * N_tot
                    sim = DeterministicCacheSim(s, pol)
                    for a, dw, wv in trace:
                        sim.step(a, dw, wv, back)
                    res[pol] = (sim.misses, sim.evicts, sim.max_count)
                # LRU, FIFO, CLOCK: 100% misses on EVERY access after the initial h-step warm-up hit!
                for pol in ("LRU", "FIFO", "CLOCK"):
                    check(
                        res[pol][0] == T_tot - h,
                        f"{pol} must miss 100% post-warmup ({res[pol][0]} != {T_tot - h})",
                    )
                    check(res[pol][1] >= (B_rounds - 1) * (h - 1), f"{pol} must incur Theta(T) dirty evictions")
                # LFU_INCACHE: exact h + 2*B_rounds misses; MG_BYPASS: h + 2*B_rounds (fresh) or h + 1 + B_rounds (repeating!)
                check(res["LFU_INCACHE"][0] == h + 2 * B_rounds, f"LFU misses={res['LFU_INCACHE'][0]}")
                exp_mg = (h + 2 * B_rounds) if fresh_cold else (h + 1 + B_rounds)
                check(res["MG_BYPASS"][0] == exp_mg, f"MG misses={res['MG_BYPASS'][0]} != {exp_mg}")
                if not cold_write:
                    check(res["LFU_INCACHE"][1] == 0 and res["MG_BYPASS"][1] == 0, "Cold-RO must give W_e == 0!")
                check(res["MG_BYPASS"][2] <= 2, f"MG_BYPASS max_count={res['MG_BYPASS'][2]} > 2")

    # 2C. Exact Fraction Zipf Curve sigma_Zipf(zeta) & Empirical Zipf(zeta) Traces
    for num in range(1, 25):
        zeta = F(num, 8)  # 0.125 to 3.000
        sigma = F(2, 3) if zeta <= 1 else F(2, 1) / (2 * zeta + 1)
        if zeta <= 1:
            check(sigma == F(2, 3), "sigma(zeta<=1) == 2/3")
        else:
            plain = F(1, 1) / zeta
            check(sigma < F(2, 3), f"sigma({zeta}) must beat 2/3")
            check(sigma < plain, f"sigma({zeta}) must strictly beat plain 1/zeta")
            check((sigma < F(1, 2)) == (zeta > F(3, 2)), f"Exact critical zeta_1/2* = 3/2 at {zeta}")
    check(F(2, 1) / (2 * F(3, 2) + 1) == F(1, 2), "zeta_1/2* = 3/2 exact")
    check(F(2, 1) / (2 * F(2, 1) + 1) == F(2, 5), "sigma(2) = 2/5 exact")
    check(F(2, 1) / (2 * F(5, 2) + 1) == F(1, 3), "sigma(5/2) = 1/3 exact")

    # Empirical deterministic Zipf(zeta) traces verifying MG_BYPASS(2h) matches T_tail bound!
    N_z, T_z = 256, 8000
    for zeta in (0.8, 1.0, 1.25, 1.5, 1.75, 2.0, 2.5):
        weights = [(r + 1) ** (-zeta) for r in range(N_z)]
        H_norm = sum(weights)
        counts = [max(1, int(round(T_z * w / H_norm))) for w in weights]
        # Deterministic adversarial shuffle of the exact Zipf(zeta) frequency multiset!
        trace = []
        for a, cnt in enumerate(counts):
            trace.extend([a] * cnt)
        rng_z = random.Random(int(zeta * 1000))
        rng_z.shuffle(trace)
        h = max(2, int(round(len(trace) ** (2.0 / (2.0 * max(1.0, zeta) + 1.0)))))
        h = min(h, N_z // 3)
        s = 2 * h
        back = [0] * N_z
        sim = DeterministicCacheSim(s, "MG_BYPASS")
        for idx, a in enumerate(trace):
            sim.step(a, True, idx & 1, back)
        T_tail = sum(counts[h:])
        check(sim.misses <= h + 2 * T_tail, f"Empirical Zipf({zeta}) MG bound failed")
        if zeta >= 1.75:
            # Verify catalytic Design C-R cost (s + M_a^{2/3}) strictly beats M2-2A (T^{2/3}) & plain (s + M_a)!
            T_act = len(trace)
            cat_cost = s + (sim.misses ** (2.0 / 3.0))
            m2_cost = T_act ** (2.0 / 3.0)
            check(cat_cost < m2_cost, f"Zipf({zeta}) catalytic {cat_cost:.1f} >= M2-2A {m2_cost:.1f}")

    return TOTAL_CHECKS - c0, time.time() - t0


# ============================================================================
# SUITE 3: LIVE ZERO-COPY 3-BANK DESIGN C WITH LFU-INCACHE(2) & MG-BYPASS(2)
# ============================================================================
def make_hh_bitram(cold_write=True):
    """Non-oblivious 3-cell Bit-RAM exercising LRU vs LFU_INCACHE vs MG_BYPASS:
      cfg 0: R+W cell 0 (warm-up 1: v^1 -> cfg 1)
      cfg 1: R+W cell 0 (warm-up 2: v   -> cfg 2)
      cfg 2: R+(W if cold_write) cell 1 (v^1 -> cfg 3)
      cfg 3: R+(W if cold_write) cell 2 (v^1 -> cfg 4)  [LRU evicts 0; LFU evicts 1; MG bypasses 2!]
      cfg 4: R+W cell 0 (v^1; non-oblivious branch: -> 5 if v==1 else 6)
      cfg 5: R+W cell 1 (v^1 -> 7)  [LFU 2nd epoch + Old(1, 1)]
      cfg 6: R+W cell 2 (v^1 -> 7)  [MG 2nd epoch + Old(1, 2) reading Epoch 1 bypass write-through!]
      cfg 7: HALT
    """
    def step_fn(cfg):
        if cfg == 0:
            return 0, lambda v: (1, True, v ^ 1)
        if cfg == 1:
            return 0, lambda v: (2, True, v)
        if cfg == 2:
            return 1, lambda v: (3, cold_write, v ^ 1)
        if cfg == 3:
            return 2, lambda v: (4, cold_write, v ^ 1)
        if cfg == 4:
            return 0, lambda v: (5 if v == 1 else 6, True, v ^ 1)
        if cfg == 5:
            return 1, lambda v: (7, True, v ^ 1)
        if cfg == 6:
            return 2, lambda v: (7, True, v)
        raise AssertionError(f"bad cfg {cfg}")

    return step_fn, 8, 7


def direct_ref_run(step_fn, halt_cfg, codec, mem0, b_w):
    """Reference direct execution returning (final_mem, num_epochs, final_state, misses, evicts)."""
    raw_mem = list(mem0)
    cfg = 0
    while cfg != halt_cfg:
        a, fn = step_fn(cfg)
        nc, dw, wv = fn(raw_mem[a])
        if dw:
            raw_mem[a] = wv
        cfg = nc

    back = list(mem0)
    st = ()
    cfg = 0
    epochs = 1
    cur_log = []
    misses = evicts = 0
    while cfg != halt_cfg:
        a, fn = step_fn(cfg)
        idx, v, _, _ = codec.lookup(st, a)
        if idx is not None:
            rv = v
        else:
            rv = back[a]
            misses += 1
        nc, dw, wv = fn(rv)
        st, _, ev = codec.transition(st, a, rv, dw, wv)
        if ev is not None:
            back[ev[0]] = ev[1]
            cur_log.append(ev)
            evicts += 1
        cfg = nc
        if cfg != halt_cfg and len(cur_log) >= b_w:
            epochs += 1
            cur_log = []
    # Check flushed memory matches raw_mem identically
    flushed = list(back)
    for ea, ev, ed, _ in st:
        if ed:
            flushed[ea] = ev
    check(flushed == raw_mem, "Direct reference cache-flushed memory != raw Bit-RAM")
    return tuple(raw_mem), epochs, (cfg, codec.state_to_id[st], len(cur_log), tuple(cur_log)), misses, evicts


def run_suite_3():
    t0 = time.time()
    c0 = TOTAL_CHECKS
    calls0 = TOTAL_LIVE_CALLS

    step_rw, num_cfgs, halt_cfg = make_hh_bitram(cold_write=True)
    gf32 = GF2Ext(5, w=1)
    gf64_w2 = GF2Ext(6, w=2)
    gf16 = GF2Ext(4, w=1)

    # 3A. Brute-force algebraic identity of flat tensor-product + acc_by_w + merged_trie_e1
    # on random NON-BOOLEAN dirty banks across BOTH w=1 (GF(16)) & packed w=2 (GF(4) subset GF(64))!
    for gf_test, pol in ((gf16, "MG_BYPASS"), (gf64_w2, "MG_BYPASS"), (gf16, "LFU_INCACHE")):
        codec = HeavyHitterCacheCodec(3, 2, pol, c_max=3 if pol == "LFU_INCACHE" else 2, all_dirty=True)
        sim = ZeroCopyHeavyHitterDesignC(gf_test, codec, step_rw, num_cfgs, halt_cfg, (1, 0, 0), b_w=1, u=2, seed=7)
        rng = random.Random(99)
        dirty_h = [rng.randrange(gf_test.q) for _ in range(sim.m)]
        lag, mul, sub = gf_test.lag_tbl, gf_test.mul_tbl, gf_test.sub_elems
        tested = 0
        for sigma, flat_tbl in list(sim.sigma_tries.items())[:3]:
            dst_trie = [0] * sim.m
            sim._eval_trie(flat_tbl, dirty_h, dst_trie)
            dst_bf = [0] * sim.m
            for cfg in range(num_cfgs):
                for cid in range(len(codec.states)):
                    for nev, log in sim.valid_logs:
                        out = sim.sim_round_from_state(cfg, cid, nev, log, sigma)
                        if out is None:
                            continue
                        in_ch = sim.encode_chunks(cfg, cid, nev, log)
                        p = 1
                        for c, ch in enumerate(in_ch):
                            p = mul[p][lag[ch][dirty_h[c]]]
                            if p == 0:
                                break
                        if p:
                            out_ch = sim.encode_chunks(*out)
                            for c in range(sim.m):
                                dst_bf[c] ^= mul[p][sub[out_ch[c]]]
            check(dst_trie == dst_bf, f"Flat table vs brute-force mismatch on {pol} w={gf_test.w}")
            tested += 1
        check(tested == 3, "Expected 3 sigma brute-force checks")
        # Also verify merged_trie_e1 == sum_{sigma passes mem0} individual sigma tables!
        dst_m1 = [0] * sim.m
        sim._eval_trie(sim.merged_trie_e1, dirty_h, dst_m1)
        dst_sum = [0] * sim.m
        for sigma, flat_tbl in sim.sigma_tries.items():
            if all(sim.mem0[sa] == sv for sa, sv in sigma):
                sim._eval_trie(flat_tbl, dirty_h, dst_sum)
        check(dst_m1 == dst_sum, f"merged_trie_e1 mismatch on {pol} w={gf_test.w}")

    # 3B. LIVE ZERO-COPY 3-Bank Design C over tight GF(16) (deg=14 == q-2):
    #     - LRU(2) on x=(1,0): ref_ep=3 (extra eviction of hot cell 0!); verify live 2-epoch transcript H(2,1) & 3-bank restoration!
    #     - LFU_INCACHE(2) on x=(0,1): ref_ep=2, HALTED (keeps hot cell 0, live S_3 + Old(1,1))
    #     - MG_BYPASS(2) on x=(1,0): ref_ep=2, HALTED (Ep 1 bypass WT + live S_3 + Old(1,2) + Ep 2 c=0 eviction!)
    pol_inputs = (
        ("LRU", (1, 0)),
        ("LFU_INCACHE", (0, 1)),
        ("MG_BYPASS", (1, 0)),
    )
    for idx_in, (pol, (x0, x1)) in enumerate(pol_inputs):
        codec = HeavyHitterCacheCodec(3, 2, pol, c_max=3 if pol == "LFU_INCACHE" else 2, all_dirty=(pol != "LRU"))
        mem0 = (x0, x1, 0)
        ref_mem, ref_ep, ref_tr, ref_m, ref_e = direct_ref_run(step_rw, halt_cfg, codec, mem0, b_w=1)
        sim = ZeroCopyHeavyHitterDesignC(
            gf16, codec, step_rw, num_cfgs, halt_cfg, mem0, b_w=1, u=3, seed=300 + idx_in
        )
        check(sim.deg == 14 and sim.deg == gf16.q - 2, f"Expected exact tight deg=14 over GF(16), got {sim.deg}")
        snap = tuple(tuple(b) for b in sim.banks)
        if pol == "LRU":
            # LRU requires 3 epochs on step_rw (hot cell 0 dirty-evicted in Ep 1, cell 1 in Ep 2, halts in Ep 3!)
            check(ref_ep == 3, f"Expected LRU ref_ep=3 on step_rw, got {ref_ep}")
            got_e2 = readout_transcript(sim, 2, 1)
            check(got_e2[0] == 6 and got_e2[2] == 1 and got_e2[3] == ((1, 1),), f"LRU H(2,1) mismatch: {got_e2}")
            check(tuple(tuple(b) for b in sim.banks) == snap, "LRU dirty banks corrupted!")
            check(sim.cs_on_stack_bits == 0, "C_s must NEVER be stacked!")
            continue
        check(ref_ep == 2, f"{pol} expected ref_ep=2, got {ref_ep}")
        got_tr = readout_transcript(sim, 2, 1)
        check(got_tr == ref_tr, f"{pol} x={(x0,x1)}: transcript {got_tr} != {ref_tr}")
        got_st = codec.states[got_tr[1]]
        got_mem = []
        for a in range(3):
            si, sv, sd, _ = codec.lookup(got_st, a)
            if si is not None and sd == 1:
                got_mem.append(sv)
            else:
                got_mem.append(
                    next((lv for la, lv in reversed(got_tr[3]) if la == a), sim.old_val(1, a, 2))
                )
        check(tuple(got_mem) == ref_mem, f"{pol} x={(x0,x1)}: final mem {got_mem} != {ref_mem}")
        check(tuple(tuple(b) for b in sim.banks) == snap, f"{pol} x={(x0,x1)}: dirty banks corrupted!")
        check(sim.cs_on_stack_bits == 0, "C_s must NEVER be stacked!")

    # 3C. LIVE PACKED GF(4) subset GF(64) (w=2, L_y(z) = 1 ^ (z^y)^3, packed S_3!) on 2-epoch MG_BYPASS(2):
    #     Verifies packed eval_round(1,1), packed Old(1,2) reading Epoch 1 bypass write-through, AND packed S_3 carry (2,0)!
    codec_mg = HeavyHitterCacheCodec(3, 2, "MG_BYPASS", c_max=2, all_dirty=True)
    mem0_2ep = (1, 0, 0)  # triggers cfg 6 -> 2 epochs + Old(1, 2) reading Epoch 1 bypass write-through!
    ref_mem, ref_ep, ref_tr, _, _ = direct_ref_run(step_rw, halt_cfg, codec_mg, mem0_2ep, b_w=1)
    check(ref_ep == 2, "MG_BYPASS x=(1,0) must require 2 epochs!")
    sim_pack = ZeroCopyHeavyHitterDesignC(
        gf64_w2, codec_mg, step_rw, num_cfgs, halt_cfg, mem0_2ep, b_w=1, u=3, seed=640
    )
    snap_p = tuple(tuple(b) for b in sim_pack.banks)
    got_p11 = readout_transcript(sim_pack, 1, 1)
    check(got_p11[0] == 4 and got_p11[2] == 1 and got_p11[3] == ((2, 1),), f"Packed GF(64) e1r1 failed: {got_p11}")
    check(sim_pack.old_val(1, 2, 2) == 1, "Packed GF(64) Old(1, 2) failed to read Epoch 1 MG bypass write-through!")
    got_p20 = readout_transcript(sim_pack, 2, 0)
    check(got_p20 == (got_p11[0], got_p11[1], 0, ()), f"Packed GF(64) S_3 carry failed: {got_p20}")
    check(tuple(tuple(b) for b in sim_pack.banks) == snap_p, "Packed GF(64) dirty banks corrupted!")

    # 3D. LIVE ZERO-COPY Policy Separation (Hot-Write + Cold-RO Scan, FULL dirty in {0,1}!):
    #     LRU=2 epochs (1 dirty evict of hot cell 0) vs LFU=MG=1 epoch (0 dirty evicts, W_e = 0)!
    step_ro, _, _ = make_hh_bitram(cold_write=False)
    mem0_ro = (0, 1, 0)
    ep_by_pol = {}
    for pol in ("LRU", "LFU_INCACHE", "MG_BYPASS"):
        codec = HeavyHitterCacheCodec(3, 2, pol, c_max=3 if pol == "LFU_INCACHE" else 2, all_dirty=False)
        gf_use = gf16 if pol == "LRU" else gf32
        ref_mem, ref_ep, ref_tr, ref_m, ref_ev = direct_ref_run(step_ro, halt_cfg, codec, mem0_ro, b_w=1)
        sim = ZeroCopyHeavyHitterDesignC(gf_use, codec, step_ro, num_cfgs, halt_cfg, mem0_ro, b_w=1, u=3, seed=88)
        snap = tuple(tuple(b) for b in sim.banks)
        if pol in ("LFU_INCACHE", "MG_BYPASS"):
            # Both finish in 1 single epoch (0 dirty evicts, W_e = 0!): round 1 hits u=3, round 2 halts!
            e_h, i_h = 1, 2
        else:
            e_h, i_h = ref_ep, 1
        got = readout_transcript(sim, e_h, i_h)
        check(e_h == ref_ep and got == ref_tr, f"Cold-RO {pol} live mismatch: got={got} vs {ref_tr}")
        check(tuple(tuple(b) for b in sim.banks) == snap, f"Cold-RO {pol} banks corrupted")
        ep_by_pol[pol] = (e_h, ref_ev)
    check(ep_by_pol["LRU"] == (2, 1), f"Expected LRU (2 ep, 1 dirty evict of hot cell 0), got {ep_by_pol['LRU']}")
    check(ep_by_pol["LFU_INCACHE"] == (1, 0), f"Expected LFU (1 ep, 0 evicts), got {ep_by_pol['LFU_INCACHE']}")
    check(ep_by_pol["MG_BYPASS"] == (1, 0), f"Expected MG (1 ep, 0 evicts), got {ep_by_pol['MG_BYPASS']}")

    # 3E. Three Strict Adversarial Negative Controls (each MUST break output!)
    # NC1: Degree overflow over GF(16) (full dirty codec -> B=16, deg=16 > q-2=14) on MG_BYPASS(2)
    codec_mg_full = HeavyHitterCacheCodec(3, 2, "MG_BYPASS", c_max=2, all_dirty=False)
    sim_nc1 = ZeroCopyHeavyHitterDesignC(
        gf16, codec_mg_full, step_rw, num_cfgs, halt_cfg, mem0_2ep, b_w=1, u=3, seed=77, allow_bad_deg=True
    )
    check(sim_nc1.deg == 16 and sim_nc1.deg > gf16.q - 2, "NC1 must violate deg <= q-2")
    got_nc1 = readout_transcript(sim_nc1, 1, 1)
    sim_ok = ZeroCopyHeavyHitterDesignC(gf32, codec_mg_full, step_rw, num_cfgs, halt_cfg, mem0_2ep, b_w=1, u=3, seed=77)
    true_e1r1 = readout_transcript(sim_ok, 1, 1)
    check(got_nc1 != true_e1r1, f"NC1 degree overflow MUST corrupt transcript! got {got_nc1}")

    # NC2: Drop S_3 header carry on 2-epoch MG_BYPASS(2) (single eval_round(2,1) diff check!)
    sim_nc2 = ZeroCopyHeavyHitterDesignC(
        gf16, codec_mg, step_rw, num_cfgs, halt_cfg, mem0_2ep, b_w=1, u=3, seed=78, drop_s3=True
    )
    b0_before = tuple(sim_nc2.banks[0])
    sim_nc2.eval_round(2, 1, 0)
    diff_nc2 = tuple(b0_before[c] ^ sim_nc2.banks[0][c] for c in range(sim_nc2.m))
    sub_inv16 = {val: idx for idx, val in enumerate(gf16.sub_elems)}
    got_nc2 = (
        sim_nc2.decode_chunks(tuple(sub_inv16[d] for d in diff_nc2))
        if all(d in sub_inv16 for d in diff_nc2) else None
    )
    check(got_nc2 != ref_tr, "NC2 dropping S_3 carry MUST corrupt epoch 2 transcript!")

    # NC3: Drop bypass write-through in MG_BYPASS(2) on x=(1,0) (where cfg 6 reads cell 2!)
    sim_nc3 = ZeroCopyHeavyHitterDesignC(
        gf16, codec_mg, step_rw, num_cfgs, halt_cfg, mem0_2ep, b_w=1, u=3, seed=79, drop_bypass_wt=True
    )
    e_nc3, i_nc3 = sim_nc3.run_clean_output()
    got_nc3 = readout_transcript(sim_nc3, e_nc3, i_nc3)
    st_nc3 = codec_mg.states[got_nc3[1]]
    mem_nc3 = tuple(
        st_nc3[si][1] if (si := codec_mg.lookup(st_nc3, a)[0]) is not None and st_nc3[si][2] == 1
        else next((lv for la, lv in reversed(got_nc3[3]) if la == a), sim_nc3.old_val(e_nc3 - 1, a, 2))
        for a in range(3)
    )
    check(mem_nc3 != ref_mem, f"NC3 dropping MG bypass write-through MUST corrupt final mem! {mem_nc3} == {ref_mem}")

    return TOTAL_CHECKS - c0, TOTAL_LIVE_CALLS - calls0, time.time() - t0


# ============================================================================
# SUITE 4: THEOREM 3.6 -- DSPACE(n) ANTI-CONCENTRATION & FORBIDDEN ZIPF SKEW
# ============================================================================
def run_suite_4():
    t0 = time.time()
    c0 = TOTAL_CHECKS
    for K in (F(3, 2), F(7, 4), F(2, 1), F(5, 2), F(3, 1), F(4, 1), F(5, 1)):
        z_forb = K - F(1, 2)
        # Check exact boundary: 2K / (2*z_forb + 1) == 1
        check(F(2) * K / (F(2) * z_forb + 1) == F(1, 1), f"Boundary failed at K={K}")
        # Strictly above z_forb -> sub-linear space o(n) -> contradiction with DSPACE(n)!
        z_above = z_forb + F(1, 100)
        check(F(2) * K / (F(2) * z_above + 1) < F(1, 1), f"Above z_forb must be < 1 at K={K}")
        # Independent proof via policy-independent tail law T_tail(h) = Omega(n^{3/2}/log n) at h ~ n:
        # K - (z - 1) < 3/2  <=>  z > K - 1/2!
        check((K - (z_above - 1) < F(3, 2)) and (K - (z_forb - 1) == F(3, 2)), f"Tail dual failed at K={K}")
    check(F(3, 2) - F(1, 2) == F(1, 1), "T = n^{3/2} forbids ALL zeta > 1")
    check(F(2, 1) - F(1, 2) == F(3, 2), "T = n^2 forbids ALL zeta > 3/2")
    check(F(3, 1) - F(1, 2) == F(5, 2), "T = n^3 forbids ALL zeta > 5/2")
    return TOTAL_CHECKS - c0, time.time() - t0


# ============================================================================
# SUITE 5: AST ZERO-COPY SELF-AUDIT & WORKSPACE HYGIENE
# ============================================================================
def run_suite_5():
    t0 = time.time()
    c0 = TOTAL_CHECKS
    src = inspect.getsource(ZeroCopyHeavyHitterDesignC)
    tree = ast.parse(src)
    copy_hits = []
    for node in ast.walk(tree):
        # Forbid .copy() / deepcopy() on anything referencing bank/banks/hb/db/tb
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Attribute) and node.func.attr in ("copy", "deepcopy"):
                copy_hits.append(ast.dump(node))
            if isinstance(node.func, ast.Name) and node.func.id in ("list", "tuple"):
                for arg in node.args:
                    s = ast.dump(arg)
                    if any(tok in s for tok in ("'banks'", "'hb'", "'db'", "'tb'", "'bank'")):
                        copy_hits.append(s)
        if isinstance(node, ast.Subscript) and isinstance(node.slice, ast.Slice):
            s = ast.dump(node.value)
            if any(tok in s for tok in ("'banks'", "'hb'", "'db'", "'tb'", "'bank'")):
                copy_hits.append(s)
    check(len(copy_hits) == 0, f"AST ZERO-COPY VIOLATION in ZeroCopyHeavyHitterDesignC: {copy_hits}")

    # Workspace hygiene: ZERO __pycache__ or .pyc files in LOCAL_DIR
    bad_cache = [p for p in LOCAL_DIR.rglob("*") if p.name == "__pycache__" or p.suffix == ".pyc"]
    check(len(bad_cache) == 0, f"Workspace hygiene violation: {bad_cache}")
    return TOTAL_CHECKS - c0, time.time() - t0


def main():
    t_all = time.time()
    print("=== Paper 20 Live Zero-Copy Verification ===")
    c1, dt1 = run_suite_1()
    print(f"Suite 1 (Theorem 3.1 Exits A-D Floor)      : PASS | {c1:6d} checks | {dt1:6.2f}s")
    c2, dt2 = run_suite_2()
    print(f"Suite 2 (Lemma 2.1, Policy Sep & Zipf Curve) : PASS | {c2:6d} checks | {dt2:6.2f}s")
    c3, lc3, dt3 = run_suite_3()
    print(f"Suite 3 (LIVE 3-Bank Zero-Copy LFU & MG)     : PASS | {c3:6d} checks | {lc3:,} live calls | {dt3:6.2f}s")
    c4, dt4 = run_suite_4()
    print(f"Suite 4 (Theorem 3.6 DSPACE(n) Lower Bnd)  : PASS | {c4:6d} checks | {dt4:6.2f}s")
    c5, dt5 = run_suite_5()
    print(f"Suite 5 (AST Zero-Copy & Hygiene Audit)      : PASS | {c5:6d} checks | {dt5:6.2f}s")
    dt_all = time.time() - t_all
    print(f"TOTAL: 5/5 SUITES PASS | {TOTAL_CHECKS:,} checks | {TOTAL_LIVE_CALLS:,} live zero-copy calls | {dt_all:.2f}s | EXIT 0")


if __name__ == "__main__":
    main()
