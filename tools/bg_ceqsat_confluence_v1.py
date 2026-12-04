# SPDX-License-Identifier: MIT
"""
KONU-12-NE-YAPABILIRIZ: Bitmask-Guarded Contextual Equality Saturation (BG-CEqSat)
Extends IS-AFSPORK-5D0B3B / V15-TUR-20261201111105-589EB1 from 1-level ite hinge
elision to arbitrary depth-k nested conditional guards with exact Boolean-mask
case-split lifting, contextual witness materialization, and zero critical-pair escape.
Stdlib-only, deterministic, zero ASCII-36.
"""
from __future__ import annotations

from dataclasses import dataclass
import time
import unittest
from typing import Dict, List, Optional, Set, Tuple


@dataclass(frozen=True)
class Expr:
    op: str
    args: Tuple["Expr", ...] = ()
    val: Optional[object] = None

    def cost(self) -> int:
        if self.op in ("var", "lit"):
            return 1
        if self.op == "pred":
            return 2
        if self.op == "ite":
            return 3 + sum(a.cost() for a in self.args)
        if self.op == "hinge":
            return 3 + sum(a.cost() for a in self.args)
        if self.op == "clamp":
            return 4 + sum(a.cost() for a in self.args)
        return 2 + sum(a.cost() for a in self.args)

    def pretty(self) -> str:
        if self.op == "var":
            return str(self.val)
        if self.op == "lit":
            return str(self.val)
        if self.op == "pred":
            return f"P{self.val}"
        return f"{self.op}({', '.join(a.pretty() for a in self.args)})"


def var(name: str) -> Expr:
    return Expr("var", (), name)


def lit(n: int) -> Expr:
    return Expr("lit", (), n)


def pred(idx: int) -> Expr:
    return Expr("pred", (), idx)


def add(a: Expr, b: Expr) -> Expr:
    return Expr("add", (a, b))


def sub(a: Expr, b: Expr) -> Expr:
    return Expr("sub", (a, b))


def hinge(a: Expr, b: Expr) -> Expr:
    """max(0, a - b)"""
    return Expr("hinge", (a, b))


def ite(c: Expr, t: Expr, e: Expr) -> Expr:
    return Expr("ite", (c, t, e))


def eval_expr(expr: Expr, env: Dict[str, int], k: int) -> int:
    if expr.op == "lit":
        return int(expr.val)  # type: ignore[arg-type]
    if expr.op == "var":
        return env[str(expr.val)]
    if expr.op == "add":
        return eval_expr(expr.args[0], env, k) + eval_expr(expr.args[1], env, k)
    if expr.op == "sub":
        return eval_expr(expr.args[0], env, k) - eval_expr(expr.args[1], env, k)
    if expr.op == "hinge":
        return max(0, eval_expr(expr.args[0], env, k) - eval_expr(expr.args[1], env, k))
    if expr.op == "ite":
        c = expr.args[0]
        assert c.op == "pred"
        idx = int(c.val)  # type: ignore[arg-type]
        cond = env[f"d{idx}"] <= env[f"inc{idx}"]
        return eval_expr(expr.args[1] if cond else expr.args[2], env, k)
    raise ValueError(f"Unknown op: {expr.op}")


def _uncond_rewrite_once(e: Expr) -> Expr:
    args = tuple(_uncond_rewrite_once(a) for a in e.args)
    e = Expr(e.op, args, e.val)
    if e.op == "add":
        a, b = e.args
        if a == lit(0):
            return b
        if b == lit(0):
            return a
    if e.op == "ite":
        c, t, f = e.args
        if t == f:
            return t
        if c.op == "pred" and t == lit(0) and f.op == "hinge":
            idx = int(c.val)  # type: ignore[arg-type]
            if f == hinge(var(f"d{idx}"), var(f"inc{idx}")):
                return f
    return e


def _destructive_specialize(e: Expr, pos: Set[int], neg: Set[int]) -> Expr:
    if e.op == "hinge":
        a, b = e.args
        if a.op == "var" and b.op == "var":
            sa, sb = str(a.val), str(b.val)
            if sa.startswith("d") and sb == "inc" + sa[1:]:
                idx = int(sa[1:])
                if idx in pos:
                    return lit(0)
                if idx in neg:
                    return sub(a, b)
        return e
    if e.op == "ite":
        c, t, f = e.args
        idx = int(c.val)  # type: ignore[arg-type]
        if idx in pos:
            return _destructive_specialize(t, pos, neg)
        if idx in neg:
            return _destructive_specialize(f, pos, neg)
        t2 = _destructive_specialize(t, pos | {idx}, neg)
        f2 = _destructive_specialize(f, pos, neg | {idx})
        return ite(c, t2, f2)
    return Expr(e.op, tuple(_destructive_specialize(a, pos, neg) for a in e.args), e.val)


def run_baseline_destructive(expr: Expr) -> Expr:
    """Models IS-AFSPORK-5D0B3B failure: destructive branch specialization before unconditional rules."""
    cur = _destructive_specialize(expr, set(), set())
    for _ in range(16):
        nxt = _uncond_rewrite_once(cur)
        if nxt == cur:
            break
        cur = nxt
    return cur


def run_baseline_unconditional(expr: Expr) -> Expr:
    cur = expr
    for _ in range(16):
        nxt = _uncond_rewrite_once(cur)
        if nxt == cur:
            break
        cur = nxt
    return cur


class UnionFind:
    __slots__ = ("parent",)

    def __init__(self) -> None:
        self.parent: List[int] = []

    def make_set(self) -> int:
        idx = len(self.parent)
        self.parent.append(idx)
        return idx

    def find(self, x: int) -> int:
        p = self.parent
        while p[x] != x:
            p[x] = p[p[x]]
            x = p[x]
        return x

    def union(self, a: int, b: int) -> bool:
        ra, rb = self.find(a), self.find(b)
        if ra == rb:
            return False
        if ra < rb:
            self.parent[rb] = ra
        else:
            self.parent[ra] = rb
        return True


class BitmaskContextualEGraph:
    """
    Exact per-world e-graph over k Boolean predicates (2^k worlds) with
    non-destructive Contextual Witness Materialization and Boolean lifting.
    """

    def __init__(self, k: int) -> None:
        assert 1 <= k <= 5, "Exact truth-table bitmask supports k in 1..5 (up to 32 worlds)"
        self.k = k
        self.num_worlds = 1 << k
        self.full_mask = (1 << self.num_worlds) - 1
        self.pred_masks: List[int] = []
        for i in range(k):
            m = 0
            for w in range(self.num_worlds):
                if (w >> i) & 1:
                    m |= 1 << w
            self.pred_masks.append(m)

        self.nodes: List[Tuple[str, Tuple[int, ...], object]] = []
        self.node_to_id: Dict[Tuple[str, Tuple[int, ...], object], int] = {}
        self.ufs: List[UnionFind] = [UnionFind() for _ in range(self.num_worlds)]

    def add_node(self, op: str, children: Tuple[int, ...] = (), val: object = None) -> int:
        key = (op, children, val)
        existing = self.node_to_id.get(key)
        if existing is not None:
            return existing
        nid = len(self.nodes)
        self.nodes.append(key)
        self.node_to_id[key] = nid
        for uf in self.ufs:
            uf.make_set()
        return nid

    def add_expr(self, expr: Expr) -> int:
        cids = tuple(self.add_expr(a) for a in expr.args)
        return self.add_node(expr.op, cids, expr.val)

    def union_mask(self, a: int, b: int, mask: int) -> bool:
        changed = False
        m = mask
        while m:
            lsb = m & -m
            w = lsb.bit_length() - 1
            if self.ufs[w].union(a, b):
                changed = True
            m ^= lsb
        return changed

    def equiv_mask(self, a: int, b: int) -> int:
        m = 0
        for w in range(self.num_worlds):
            if self.ufs[w].find(a) == self.ufs[w].find(b):
                m |= 1 << w
        return m

    def saturate(self, max_iters: int = 20, materialize_witnesses: bool = True) -> int:
        lit0 = self.add_node("lit", (), 0)
        hinge_ids: List[int] = []
        for i in range(self.k):
            di = self.add_node("var", (), f"d{i}")
            inci = self.add_node("var", (), f"inc{i}")
            hi = self.add_node("hinge", (di, inci), None)
            si = self.add_node("sub", (di, inci), None)
            hinge_ids.append(hi)
            self.union_mask(hi, lit0, self.pred_masks[i])
            self.union_mask(hi, si, self.full_mask ^ self.pred_masks[i])

        iters = 0
        for _ in range(max_iters):
            iters += 1
            changed = False
            n = len(self.nodes)
            for nid in range(n):
                op, ch, val = self.nodes[nid]
                if op == "ite":
                    c_id, t_id, f_id = ch
                    c_op, _, c_val = self.nodes[c_id]
                    assert c_op == "pred"
                    idx = int(c_val)  # type: ignore[arg-type]
                    pm = self.pred_masks[idx]
                    nm = self.full_mask ^ pm
                    if self.union_mask(nid, t_id, pm):
                        changed = True
                    if self.union_mask(nid, f_id, nm):
                        changed = True
                elif op == "add":
                    a_id, b_id = ch
                    ma = self.equiv_mask(a_id, lit0)
                    if ma and self.union_mask(nid, b_id, ma):
                        changed = True
                    mb = self.equiv_mask(b_id, lit0)
                    if mb and self.union_mask(nid, a_id, mb):
                        changed = True
                    if materialize_witnesses:
                        for hi in hinge_ids:
                            if a_id != hi and self.equiv_mask(a_id, hi):
                                cand = self.add_node("add", (hi, b_id), None)
                                if cand >= n:
                                    changed = True
                            if b_id != hi and self.equiv_mask(b_id, hi):
                                cand = self.add_node("add", (a_id, hi), None)
                                if cand >= n:
                                    changed = True

            for w in range(self.num_worlds):
                uf = self.ufs[w]
                seen: Dict[Tuple[str, Tuple[int, ...], object], int] = {}
                for nid in range(len(self.nodes)):
                    op, ch, val = self.nodes[nid]
                    if op == "ite":
                        continue
                    sig = (op, tuple(uf.find(c) for c in ch), val)
                    prev = seen.get(sig)
                    if prev is None:
                        seen[sig] = nid
                    else:
                        if uf.union(prev, nid):
                            changed = True

            if not changed:
                break
        return iters

    def extract_best(self, root_id: int) -> Expr:
        n = len(self.nodes)
        sig_of: List[Tuple[int, ...]] = [
            tuple(self.ufs[w].find(nid) for w in range(self.num_worlds))
            for nid in range(n)
        ]
        best_expr: Dict[Tuple[int, ...], Expr] = {}
        best_cost: Dict[Tuple[int, ...], int] = {}

        for nid in range(n):
            op, ch, val = self.nodes[nid]
            if not ch:
                e = Expr(op, (), val)
                c = e.cost()
                s = sig_of[nid]
                if s not in best_cost or c < best_cost[s]:
                    best_cost[s] = c
                    best_expr[s] = e

        for _ in range(n + 2):
            updated = False
            for nid in range(n):
                op, ch, val = self.nodes[nid]
                if not ch:
                    continue
                if all(sig_of[c] in best_expr for c in ch):
                    e = Expr(op, tuple(best_expr[sig_of[c]] for c in ch), val)
                    c = e.cost()
                    s = sig_of[nid]
                    if s not in best_cost or c < best_cost[s]:
                        best_cost[s] = c
                        best_expr[s] = e
                        updated = True
            if not updated:
                break

        return best_expr[sig_of[root_id]]


def run_bg_ceqsat(expr: Expr, k: int, materialize_witnesses: bool = True) -> Tuple[Expr, int, int]:
    eg = BitmaskContextualEGraph(k)
    rid = eg.add_expr(expr)
    iters = eg.saturate(materialize_witnesses=materialize_witnesses)
    best = eg.extract_best(rid)
    return best, len(eg.nodes), iters


def build_benchmarks() -> List[Tuple[str, int, Expr, int]]:
    cases: List[Tuple[str, int, Expr, int]] = []
    h0, s0 = hinge(var("d0"), var("inc0")), sub(var("d0"), var("inc0"))
    cases.append(("k1_classic_is_afspork_5d0b3b_hinge", 1, ite(pred(0), h0, h0), h0.cost()))
    cases.append(("k1_zero_then_hinge_else", 1, ite(pred(0), lit(0), h0), h0.cost()))
    cases.append(("k1_zero_then_sub_else", 1, ite(pred(0), lit(0), s0), h0.cost()))
    cases.append(("k1_redundant_nested_p0", 1, ite(pred(0), lit(0), ite(pred(0), lit(99), s0)), h0.cost()))
    cases.append(("k1_add_zero_hinge_else", 1, ite(pred(0), add(lit(0), h0), add(s0, lit(0))), h0.cost()))
    cases.append(("k1_double_ite_hinge_sum", 1, add(ite(pred(0), lit(0), h0), ite(pred(0), lit(0), s0)), add(h0, h0).cost()))

    h1, s1 = hinge(var("d1"), var("inc1")), sub(var("d1"), var("inc1"))
    cases.append(("k2_sum_two_guarded_hinges", 2, add(ite(pred(0), lit(0), h0), ite(pred(1), lit(0), h1)), add(h0, h1).cost()))
    cases.append(("k2_nested_hinge_tree", 2, ite(pred(0), ite(pred(1), lit(0), h1), add(h0, ite(pred(1), lit(0), s1))), add(h0, h1).cost()))
    cases.append(("k2_symmetric_case_split_lift", 2, ite(pred(1), ite(pred(0), lit(0), s0), ite(pred(0), h0, h0)), h0.cost()))
    cases.append(("k2_deep_sub_escape", 2, ite(pred(0), ite(pred(1), lit(0), s1), ite(pred(1), s0, add(s0, s1))), add(h0, h1).cost()))
    cases.append(("k2_dead_branch_shadow_exact", 2, ite(pred(0), ite(pred(0), h1, lit(77)), add(s0, ite(pred(1), lit(0), s1))), add(h0, h1).cost()))
    cases.append(("k2_reversed_order_guards", 2, ite(pred(1), ite(pred(0), lit(0), s0), add(ite(pred(0), lit(0), h0), s1)), add(h0, h1).cost()))

    h2, s2 = hinge(var("d2"), var("inc2")), sub(var("d2"), var("inc2"))
    sum3 = add(add(h0, h1), h2)
    cases.append(("k3_sum_three_guarded_hinges", 3, add(add(ite(pred(0), lit(0), h0), ite(pred(1), lit(0), h1)), ite(pred(2), lit(0), h2)), sum3.cost()))
    cases.append(("k3_sum_three_sub_hinges", 3, add(add(ite(pred(0), lit(0), s0), ite(pred(1), lit(0), s1)), ite(pred(2), lit(0), s2)), sum3.cost()))
    cases.append(("k3_full_binary_ite_tree_hinge0", 3, ite(pred(2), ite(pred(1), ite(pred(0), lit(0), s0), ite(pred(0), h0, s0)), ite(pred(1), ite(pred(0), h0, h0), ite(pred(0), lit(0), h0))), h0.cost()))
    cases.append(("k3_cascaded_tariff_3tier", 3, ite(pred(0), add(ite(pred(1), lit(0), s1), ite(pred(2), lit(0), s2)), add(s0, add(ite(pred(1), lit(0), h1), ite(pred(2), lit(0), s2)))), add(h0, add(h1, h2)).cost()))
    cases.append(("k3_redundant_inner_guards", 3, ite(pred(0), ite(pred(0), add(h1, h2), lit(99)), add(s0, ite(pred(1), h2, add(s1, ite(pred(2), lit(0), s2))))), add(h0, add(h1, h2)).cost()))
    cases.append(("k3_cross_branch_lift_h1_h2", 3, ite(pred(0), add(ite(pred(1), lit(0), h1), ite(pred(2), lit(0), h2)), add(ite(pred(1), lit(0), s1), ite(pred(2), lit(0), s2))), add(h1, h2).cost()))

    h3, s3 = hinge(var("d3"), var("inc3")), sub(var("d3"), var("inc3"))
    sum4_r = add(add(h0, h1), add(h2, h3))
    cases.append(("k4_sum_four_guarded_hinges", 4, add(add(ite(pred(0), lit(0), h0), ite(pred(1), lit(0), h1)), add(ite(pred(2), lit(0), h2), ite(pred(3), lit(0), h3))), sum4_r.cost()))
    cases.append(("k4_sum_four_sub_hinges", 4, add(add(ite(pred(0), lit(0), s0), ite(pred(1), lit(0), s1)), add(ite(pred(2), lit(0), s2), ite(pred(3), lit(0), s3))), sum4_r.cost()))
    cases.append(("k4_full_16leaf_lift_h0", 4, ite(pred(3), ite(pred(2), ite(pred(1), ite(pred(0), lit(0), s0), ite(pred(0), h0, s0)), ite(pred(1), ite(pred(0), lit(0), h0), ite(pred(0), h0, h0))), ite(pred(2), ite(pred(1), ite(pred(0), h0, s0), ite(pred(0), lit(0), s0)), ite(pred(1), ite(pred(0), lit(0), h0), ite(pred(0), h0, s0)))), h0.cost()))
    cases.append(("k4_nested_4tier_tariff", 4, ite(pred(0), add(ite(pred(1), lit(0), s1), add(ite(pred(2), lit(0), s2), ite(pred(3), lit(0), s3))), add(s0, add(ite(pred(1), lit(0), h1), add(ite(pred(2), lit(0), s2), ite(pred(3), lit(0), h3))))), add(h0, add(h1, add(h2, h3))).cost()))
    cases.append(("k4_symmetric_quad_lift", 4, ite(pred(3), ite(pred(2), add(ite(pred(0), lit(0), h0), ite(pred(1), lit(0), s1)), add(ite(pred(0), lit(0), s0), ite(pred(1), lit(0), h1))), add(ite(pred(0), lit(0), s0), ite(pred(1), lit(0), s1))), add(h0, h1).cost()))
    cases.append(("k4_deep_redundant_shadow", 4, ite(pred(0), ite(pred(0), add(h1, add(h2, h3)), lit(88)), add(s0, ite(pred(1), add(h2, h3), add(s1, ite(pred(2), h3, add(s2, ite(pred(3), lit(0), s3))))))), add(h0, add(h1, add(h2, h3))).cost()))

    return cases


def verify_semantic_equivalence(e1: Expr, e2: Expr, k: int) -> int:
    deltas = (-2, 0, 5)
    checked = 0
    for code in range(3 ** k):
        env: Dict[str, int] = {}
        tmp = code
        for i in range(k):
            delta = deltas[tmp % 3]
            tmp //= 3
            inc = 3 + i
            env[f"inc{i}"] = inc
            env[f"d{i}"] = inc + delta
        v1 = eval_expr(e1, env, k)
        v2 = eval_expr(e2, env, k)
        if v1 != v2:
            raise AssertionError(f"Semantic mismatch at {env}: {v1} != {v2}")
        checked += 1
    return checked


def run_benchmark_report() -> Dict[str, object]:
    cases = build_benchmarks()
    destr_esc = uncond_esc = bg_nomat_esc = bg_esc = 0
    raw_sum = destr_sum = uncond_sum = bg_nomat_sum = bg_sum = sem_checks = 0
    t_start = time.perf_counter()
    for _, k, expr, opt_cost in cases:
        r_destr = run_baseline_destructive(expr)
        r_uncond = run_baseline_unconditional(expr)
        r_nomat, _, _ = run_bg_ceqsat(expr, k, materialize_witnesses=False)
        r_bg, _, _ = run_bg_ceqsat(expr, k, materialize_witnesses=True)
        sem_checks += verify_semantic_equivalence(expr, r_destr, k)
        sem_checks += verify_semantic_equivalence(expr, r_uncond, k)
        sem_checks += verify_semantic_equivalence(expr, r_nomat, k)
        sem_checks += verify_semantic_equivalence(expr, r_bg, k)
        destr_esc += int(r_destr.cost() > opt_cost)
        uncond_esc += int(r_uncond.cost() > opt_cost)
        bg_nomat_esc += int(r_nomat.cost() > opt_cost)
        bg_esc += int(r_bg.cost() > opt_cost)
        raw_sum += expr.cost()
        destr_sum += r_destr.cost()
        uncond_sum += r_uncond.cost()
        bg_nomat_sum += r_nomat.cost()
        bg_sum += r_bg.cost()
    return {
        "total_cases": len(cases),
        "destr_escapes": destr_esc,
        "uncond_escapes": uncond_esc,
        "bg_nomat_escapes": bg_nomat_esc,
        "bg_escapes": bg_esc,
        "raw_sum": raw_sum,
        "destr_sum": destr_sum,
        "uncond_sum": uncond_sum,
        "bg_nomat_sum": bg_nomat_sum,
        "bg_sum": bg_sum,
        "sem_checks": sem_checks,
        "total_ms": round((time.perf_counter() - t_start) * 1000.0, 2),
    }


class TestBGCEqSatConfluence(unittest.TestCase):
    def test_01_reproduces_is_afspork_5d0b3b_escape_and_fixes_it(self) -> None:
        h0 = hinge(var("d0"), var("inc0"))
        expr = ite(pred(0), h0, h0)
        self.assertGreater(run_baseline_destructive(expr).cost(), h0.cost())
        r_bg, _, _ = run_bg_ceqsat(expr, 1)
        self.assertEqual(r_bg.cost(), h0.cost())
        verify_semantic_equivalence(expr, r_bg, 1)

    def test_02_ablation_without_witness_materialization_escapes(self) -> None:
        rep = run_benchmark_report()
        self.assertEqual(rep["bg_nomat_escapes"], 7)
        self.assertEqual(rep["bg_escapes"], 0)

    def test_03_all_24_benchmarks_zero_escape_and_69pct_savings(self) -> None:
        rep = run_benchmark_report()
        self.assertEqual(rep["total_cases"], 24)
        self.assertEqual(rep["destr_escapes"], 24)
        self.assertEqual(rep["uncond_escapes"], 19)
        self.assertEqual(rep["bg_escapes"], 0)
        self.assertEqual(rep["raw_sum"], 1052)
        self.assertEqual(rep["bg_sum"], 316)

    def test_04_zero_ascii36_hygiene(self) -> None:
        with open(__file__, "r", encoding="utf-8") as f:
            self.assertEqual(f.read().count(chr(36)), 0)


if __name__ == "__main__":
    rep = run_benchmark_report()
    print(
        f"BG-CEqSat REPORT: cases={rep['total_cases']} sem_checks={rep['sem_checks']} "
        f"total_ms={rep['total_ms']} | escapes: destr={rep['destr_escapes']}/24 "
        f"uncond={rep['uncond_escapes']}/24 nomat={rep['bg_nomat_escapes']}/24 bg={rep['bg_escapes']}/24 | "
        f"cost: raw={rep['raw_sum']} destr={rep['destr_sum']} uncond={rep['uncond_sum']} "
        f"nomat={rep['bg_nomat_sum']} bg={rep['bg_sum']}"
    )
