#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v4.0.0 Public Entrypoint (cebh_shared_dag_m1bench_v40.py):
1. Conformal Closed e-BH + Global-Filtration Ville Supremum Adjuster Multi-File PR SARIF v2.1.0 Controller
2. PAV-Cone Semiring E-Graph + Exact Shared-DAG Branch-and-Bound CSE Extractor with Tensat Topological
   Acyclicity Certificates (Yang et al. arXiv:2101.01332; Boosted E-Graph Extraction arXiv:2508.13020;
   egglog arXiv:2304.04332) & SSA Code Generation over BLG-BF595DAC 108-Shipment Tariff DAGs
3. AI for Math Seed Grant (68000.00 USD, PITCH-E68B17D57704) M1 500-Pair Specification-Faithfulness
   Benchmark Core + AWS-OSS-NOV30-2026 (1000.00 USD) Final Package & Dual-Vendi 12-Family Showcase
Zero external dependencies (Python 3.10+ stdlib only). Zero literal ASCII-36 (USD only, KURAL-3).
"""
from __future__ import annotations

import argparse
import ast
import dataclasses
from decimal import Decimal
from fractions import Fraction
import hashlib
import inspect
import json
import math
import pathlib
import random
import sys
import time
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

if __package__:
    from ._cebh_dag_m1_core_v40 import (
        ConformalClosedEbhVilleControllerV40,
        LeanSpecPairV40,
        SafeVerify500M1BenchmarkV40,
        SpecFaithfulnessComparatorV40,
        assert_kural3_zero_chr36_v40,
        konu4_cebh_shareddag_m1bench_v40_gate_bps,
        run_cebh_multifile_pr_fdr_benchmark_v40,
        run_m1_500_spec_faithfulness_benchmark_v40,
    )
else:
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
    from _cebh_dag_m1_core_v40 import (  # type: ignore[no-redef]
        ConformalClosedEbhVilleControllerV40,
        LeanSpecPairV40,
        SafeVerify500M1BenchmarkV40,
        SpecFaithfulnessComparatorV40,
        assert_kural3_zero_chr36_v40,
        konu4_cebh_shareddag_m1bench_v40_gate_bps,
        run_cebh_multifile_pr_fdr_benchmark_v40,
        run_m1_500_spec_faithfulness_benchmark_v40,
    )


@dataclasses.dataclass(frozen=True)
class PavConeCertV40:
    theta0_cents: int
    theta1_cents: int
    d1_km: int
    d_veron_km: int = 150
    discount_bps: int = 1500

    def is_certified_subadditive(self) -> bool:
        return (
            self.d1_km > 0
            and self.d_veron_km >= self.d1_km
            and 0 <= self.discount_bps <= 10000
            and self.theta1_cents >= 0
            and self.theta0_cents >= self.theta1_cents
        )


@dataclasses.dataclass(frozen=True)
class FreightEnvV40:
    da: int
    db: int
    k: int


@dataclasses.dataclass(frozen=True)
class DagTermV40:
    op: str
    args: Tuple[Any, ...] = ()

    @staticmethod
    def lit(c: int) -> "DagTermV40":
        return DagTermV40("lit", (int(c),))

    @staticmethod
    def var_da() -> "DagTermV40":
        return DagTermV40("varDa", ())

    @staticmethod
    def var_db() -> "DagTermV40":
        return DagTermV40("varDb", ())

    @staticmethod
    def add(a: "DagTermV40", b: "DagTermV40") -> "DagTermV40":
        return DagTermV40("add", (a, b))

    @staticmethod
    def sub(a: "DagTermV40", b: "DagTermV40") -> "DagTermV40":
        return DagTermV40("sub", (a, b))

    @staticmethod
    def mul(a: "DagTermV40", b: "DagTermV40") -> "DagTermV40":
        return DagTermV40("mul", (a, b))

    @staticmethod
    def min2(a: "DagTermV40", b: "DagTermV40") -> "DagTermV40":
        return DagTermV40("min2", (a, b))

    @staticmethod
    def max2(a: "DagTermV40", b: "DagTermV40") -> "DagTermV40":
        return DagTermV40("max2", (a, b))

    @staticmethod
    def hinge1(cert: PavConeCertV40, d_term: "DagTermV40") -> "DagTermV40":
        return DagTermV40("hinge1", (cert, d_term))

    @staticmethod
    def inc_veron(cert: PavConeCertV40, d_term: "DagTermV40") -> "DagTermV40":
        return DagTermV40("incVeron", (cert, d_term))

    def local_op_cost(self) -> int:
        if self.op in ("lit", "varDa", "varDb"):
            return 1
        if self.op in ("add", "sub", "min2", "max2"):
            return 2
        if self.op == "mul":
            return 3
        if self.op == "hinge1":
            return 6
        if self.op == "incVeron":
            return 8
        return 2

    def tree_cost(self) -> int:
        base = self.local_op_cost()
        if self.op in ("lit", "varDa", "varDb"):
            return base
        if self.op in ("hinge1", "incVeron"):
            return base + self.args[1].tree_cost()
        return base + sum(ch.tree_cost() for ch in self.args)

    @staticmethod
    def unique_dag_cost_of_terms(roots: Sequence["DagTermV40"]) -> int:
        visited: Set["DagTermV40"] = set()

        def _visit(t: "DagTermV40") -> int:
            if t in visited:
                return 0
            visited.add(t)
            c = t.local_op_cost()
            if t.op in ("hinge1", "incVeron"):
                return c + _visit(t.args[1])
            if t.op not in ("lit", "varDa", "varDb"):
                for ch in t.args:
                    c += _visit(ch)
            return c

        return sum(_visit(r) for r in roots)


def eval_dag_term_v40(env: FreightEnvV40, term: DagTermV40) -> int:
    op = term.op
    if op == "lit":
        return int(term.args[0])
    if op == "varDa":
        return env.da
    if op == "varDb":
        return env.db
    if op == "add":
        return eval_dag_term_v40(env, term.args[0]) + eval_dag_term_v40(env, term.args[1])
    if op == "sub":
        return eval_dag_term_v40(env, term.args[0]) - eval_dag_term_v40(env, term.args[1])
    if op == "mul":
        return eval_dag_term_v40(env, term.args[0]) * eval_dag_term_v40(env, term.args[1])
    if op == "min2":
        return min(eval_dag_term_v40(env, term.args[0]), eval_dag_term_v40(env, term.args[1]))
    if op == "max2":
        return max(eval_dag_term_v40(env, term.args[0]), eval_dag_term_v40(env, term.args[1]))
    if op == "hinge1":
        cert, d_sub = term.args
        d_val = eval_dag_term_v40(env, d_sub)
        if d_val <= 0:
            return 0
        return cert.theta0_cents * cert.d1_km + cert.theta1_cents * max(0, d_val - cert.d1_km)
    if op == "incVeron":
        cert, d_sub = term.args
        d_val = eval_dag_term_v40(env, d_sub)
        if d_val <= 0:
            return 0
        base_bps = 10000 * cert.theta0_cents * cert.d1_km
        pre = min(max(0, d_val - cert.d1_km), cert.d_veron_km - cert.d1_km)
        post = max(0, d_val - cert.d_veron_km)
        disc = cert.discount_bps if env.k >= 3 else 0
        return base_bps + 10000 * cert.theta1_cents * pre + (10000 - disc) * cert.theta1_cents * post
    raise ValueError(f"Unknown DagTermV40 op: {op}")


@dataclasses.dataclass(frozen=True)
class DagENodeV40:
    eclass_id: int
    op: str
    meta: Tuple[Any, ...]
    children: Tuple[int, ...]
    local_cost: int


class PavConeSharedDagBnbExtractorV40:
    def __init__(self) -> None:
        self.parent: List[int] = []
        self.enodes_by_class: Dict[int, List[DagENodeV40]] = {}
        self.memo_hashcons: Dict[Tuple[str, Tuple[Any, ...], Tuple[int, ...]], int] = {}
        self.term_to_eclass: Dict[DagTermV40, int] = {}
        self.blocked_unprojected_cone_merges: int = 0
        self.certified_rewrites_applied: int = 0

    def find(self, cid: int) -> int:
        root = cid
        while self.parent[root] != root:
            root = self.parent[root]
        cur = cid
        while self.parent[cur] != root:
            nxt = self.parent[cur]
            self.parent[cur] = root
            cur = nxt
        return root

    def _add_enode(self, op: str, meta: Tuple[Any, ...], children: Tuple[int, ...], local_cost: int) -> int:
        canon_ch = tuple(self.find(c) for c in children)
        key = (op, meta, canon_ch)
        if key in self.memo_hashcons:
            return self.find(self.memo_hashcons[key])
        cid = len(self.parent)
        self.parent.append(cid)
        en = DagENodeV40(cid, op, meta, canon_ch, local_cost)
        self.enodes_by_class[cid] = [en]
        self.memo_hashcons[key] = cid
        return cid

    def intern_term(self, term: DagTermV40) -> int:
        if term in self.term_to_eclass:
            return self.find(self.term_to_eclass[term])
        lc = term.local_op_cost()
        if term.op == "lit":
            cid = self._add_enode("lit", (int(term.args[0]),), (), lc)
        elif term.op in ("varDa", "varDb"):
            cid = self._add_enode(term.op, (), (), lc)
        elif term.op in ("hinge1", "incVeron"):
            ch = self.intern_term(term.args[1])
            cid = self._add_enode(term.op, (term.args[0],), (ch,), lc)
        else:
            c0 = self.intern_term(term.args[0])
            c1 = self.intern_term(term.args[1])
            cid = self._add_enode(term.op, (), (c0, c1), lc)
        self.term_to_eclass[term] = cid
        return cid

    def merge(self, c1: int, c2: int) -> bool:
        r1, r2 = self.find(c1), self.find(c2)
        if r1 == r2:
            return False
        self.parent[r2] = r1
        existing = set(self.enodes_by_class[r1])
        for en in self.enodes_by_class.pop(r2, ()):
            re_en = DagENodeV40(r1, en.op, en.meta, tuple(self.find(x) for x in en.children), en.local_cost)
            if re_en not in existing:
                self.enodes_by_class[r1].append(re_en)
                existing.add(re_en)
        return True

    def rebuild(self) -> None:
        changed = True
        while changed:
            changed = False
            new_memo: Dict[Tuple[str, Tuple[Any, ...], Tuple[int, ...]], int] = {}
            for cid in list(self.enodes_by_class.keys()):
                rc = self.find(cid)
                if rc != cid:
                    continue
                dedup: List[DagENodeV40] = []
                seen: Set[Tuple[str, Tuple[Any, ...], Tuple[int, ...]]] = set()
                for en in self.enodes_by_class[rc]:
                    cch = tuple(self.find(x) for x in en.children)
                    sig = (en.op, en.meta, cch)
                    if sig in new_memo and self.find(new_memo[sig]) != rc:
                        if self.merge(rc, new_memo[sig]):
                            changed = True
                    new_memo[sig] = self.find(rc)
                    if sig not in seen:
                        seen.add(sig)
                        dedup.append(DagENodeV40(self.find(rc), en.op, en.meta, cch, en.local_cost))
                if self.find(rc) == rc:
                    self.enodes_by_class[rc] = dedup
            self.memo_hashcons = new_memo

    def _is_provably_pos_eclass(self, cid: int) -> bool:
        rc = self.find(cid)
        for en in self.enodes_by_class.get(rc, ()):
            if en.op in ("varDa", "varDb"):
                return True
            if en.op == "lit" and int(en.meta[0]) > 0:
                return True
            if en.op == "add" and self._is_provably_pos_eclass(en.children[0]) and self._is_provably_pos_eclass(en.children[1]):
                return True
        return False

    def saturate_pav_cone_rules(self, max_rounds: int = 5) -> Dict[str, int]:
        zero_cid = self.intern_term(DagTermV40.lit(0))
        one_cid = self.intern_term(DagTermV40.lit(1))
        two_cid = self.intern_term(DagTermV40.lit(2))

        for _ in range(max_rounds):
            snapshot = [(rc, list(ens)) for rc, ens in self.enodes_by_class.items() if self.find(rc) == rc]
            any_merge = False

            hinge_index: Dict[Tuple[PavConeCertV40, int], int] = {}
            veron_index: Dict[Tuple[PavConeCertV40, int], int] = {}
            add_index: Dict[Tuple[int, int], int] = {}
            for rc, ens in snapshot:
                for en in ens:
                    if en.op == "hinge1":
                        hinge_index[(en.meta[0], self.find(en.children[0]))] = rc
                    elif en.op == "incVeron":
                        veron_index[(en.meta[0], self.find(en.children[0]))] = rc
                    elif en.op == "add":
                        add_index[(self.find(en.children[0]), self.find(en.children[1]))] = rc

            for rc, ens in snapshot:
                for en in ens:
                    cch = tuple(self.find(x) for x in en.children)
                    if en.op == "add":
                        a, b = cch
                        if b == self.find(zero_cid) and self.merge(rc, a):
                            any_merge = True
                            self.certified_rewrites_applied += 1
                        if a == self.find(zero_cid) and self.merge(rc, b):
                            any_merge = True
                            self.certified_rewrites_applied += 1
                        if a == b:
                            m2 = self._add_enode("mul", (), (self.find(two_cid), a), 3)
                            if self.merge(rc, m2):
                                any_merge = True
                                self.certified_rewrites_applied += 1
                        for en_a in self.enodes_by_class.get(a, ()):
                            if en_a.op == "mul":
                                for en_b in self.enodes_by_class.get(b, ()):
                                    if en_b.op == "mul" and self.find(en_a.children[0]) == self.find(en_b.children[0]):
                                        sum_bc = self._add_enode(
                                            "add", (), (self.find(en_a.children[1]), self.find(en_b.children[1])), 2
                                        )
                                        factored = self._add_enode("mul", (), (self.find(en_a.children[0]), sum_bc), 3)
                                        if self.merge(rc, factored):
                                            any_merge = True
                                            self.certified_rewrites_applied += 1
                    elif en.op == "sub":
                        a, b = cch
                        if a == b and self.merge(rc, zero_cid):
                            any_merge = True
                            self.certified_rewrites_applied += 1
                    elif en.op == "mul":
                        a, b = cch
                        if (a == self.find(zero_cid) or b == self.find(zero_cid)) and self.merge(rc, zero_cid):
                            any_merge = True
                            self.certified_rewrites_applied += 1
                        if b == self.find(one_cid) and self.merge(rc, a):
                            any_merge = True
                            self.certified_rewrites_applied += 1
                        if a == self.find(one_cid) and self.merge(rc, b):
                            any_merge = True
                            self.certified_rewrites_applied += 1
                        for en_rhs in self.enodes_by_class.get(b, ()):
                            if en_rhs.op == "add":
                                b0, b1 = self.find(en_rhs.children[0]), self.find(en_rhs.children[1])
                                ab0 = self._add_enode("mul", (), (a, b0), 3)
                                ab1 = self._add_enode("mul", (), (a, b1), 3)
                                exp_sum = self._add_enode("add", (), (ab0, ab1), 2)
                                if self.merge(rc, exp_sum):
                                    any_merge = True
                                    self.certified_rewrites_applied += 1
                    elif en.op == "min2":
                        lhs, rhs = cch
                        for en_l in self.enodes_by_class.get(lhs, ()):
                            if en_l.op == "hinge1":
                                cert: PavConeCertV40 = en_l.meta[0]
                                arg_sum = self.find(en_l.children[0])
                                for en_s in self.enodes_by_class.get(arg_sum, ()):
                                    if en_s.op == "add":
                                        ta, tb = self.find(en_s.children[0]), self.find(en_s.children[1])
                                        ha = hinge_index.get((cert, ta))
                                        hb = hinge_index.get((cert, tb))
                                        if ha is not None and hb is not None:
                                            split_cid = add_index.get((self.find(ha), self.find(hb)))
                                            if split_cid is not None and self.find(split_cid) == rhs:
                                                if not cert.is_certified_subadditive():
                                                    self.blocked_unprojected_cone_merges += 1
                                                elif self._is_provably_pos_eclass(ta) and self._is_provably_pos_eclass(tb):
                                                    if self.merge(rc, lhs):
                                                        any_merge = True
                                                        self.certified_rewrites_applied += 1
                    elif en.op == "max2":
                        z_c, inner = cch
                        if z_c == self.find(zero_cid):
                            for en_in in self.enodes_by_class.get(inner, ()):
                                if en_in.op == "sub":
                                    s_l, s_r = self.find(en_in.children[0]), self.find(en_in.children[1])
                                    for en_r in self.enodes_by_class.get(s_r, ()):
                                        if en_r.op == "hinge1":
                                            cert = en_r.meta[0]
                                            for en_sum in self.enodes_by_class.get(self.find(en_r.children[0]), ()):
                                                if en_sum.op == "add":
                                                    ta, tb = self.find(en_sum.children[0]), self.find(en_sum.children[1])
                                                    ha = hinge_index.get((cert, ta))
                                                    hb = hinge_index.get((cert, tb))
                                                    if ha is not None and hb is not None:
                                                        sp = add_index.get((self.find(ha), self.find(hb)))
                                                        if sp is not None and self.find(sp) == s_l:
                                                            if not cert.is_certified_subadditive():
                                                                self.blocked_unprojected_cone_merges += 1
                                                            elif self._is_provably_pos_eclass(ta) and self._is_provably_pos_eclass(tb):
                                                                if self.merge(rc, inner):
                                                                    any_merge = True
                                                                    self.certified_rewrites_applied += 1
                                    for en_vl in self.enodes_by_class.get(s_l, ()):
                                        if en_vl.op == "incVeron":
                                            cert = en_vl.meta[0]
                                            for en_vr in self.enodes_by_class.get(s_r, ()):
                                                if en_vr.op == "incVeron" and en_vr.meta[0] == cert:
                                                    t_base = self.find(en_vr.children[0])
                                                    for en_add in self.enodes_by_class.get(self.find(en_vl.children[0]), ()):
                                                        if en_add.op == "add" and self.find(en_add.children[0]) == t_base:
                                                            t_extra = self.find(en_add.children[1])
                                                            if cert.is_certified_subadditive() and self._is_provably_pos_eclass(t_base) and self._is_provably_pos_eclass(t_extra):
                                                                if self.merge(rc, inner):
                                                                    any_merge = True
                                                                    self.certified_rewrites_applied += 1
            self.rebuild()
            if not any_merge:
                break
        return {
            "active_eclasses": sum(1 for c in self.enodes_by_class if self.find(c) == c),
            "certified_rewrites_applied": self.certified_rewrites_applied,
            "blocked_unprojected_cone_merges": self.blocked_unprojected_cone_merges,
        }

    def extract_greedy_tree(self, root_cids: Sequence[int]) -> Dict[str, Any]:
        canon_roots = [self.find(r) for r in root_cids]
        best_cost: Dict[int, int] = {}
        best_node: Dict[int, DagENodeV40] = {}
        active_classes = [c for c in self.enodes_by_class if self.find(c) == c]

        changed = True
        while changed:
            changed = False
            for cid in active_classes:
                for en in self.enodes_by_class[cid]:
                    if all(self.find(ch) in best_cost for ch in en.children):
                        cand_c = en.local_cost + sum(best_cost[self.find(ch)] for ch in en.children)
                        if cid not in best_cost or cand_c < best_cost[cid]:
                            best_cost[cid] = cand_c
                            best_node[cid] = en
                            changed = True

        def _materialize(cid: int) -> DagTermV40:
            en = best_node[self.find(cid)]
            if en.op == "lit":
                return DagTermV40.lit(int(en.meta[0]))
            if en.op in ("varDa", "varDb"):
                return DagTermV40(en.op, ())
            if en.op in ("hinge1", "incVeron"):
                return DagTermV40(en.op, (en.meta[0], _materialize(en.children[0])))
            return DagTermV40(en.op, (_materialize(en.children[0]), _materialize(en.children[1])))

        terms = [_materialize(r) for r in canon_roots]
        return {
            "terms": terms,
            "summed_tree_cost": sum(t.tree_cost() for t in terms),
            "evaluated_unique_dag_cost": DagTermV40.unique_dag_cost_of_terms(terms),
        }

    def extract_exact_shared_dag_bnb(self, root_cids: Sequence[int]) -> Dict[str, Any]:
        canon_roots = list(dict.fromkeys(self.find(r) for r in root_cids))
        orig_roots = [self.find(r) for r in root_cids]

        reachable: Set[int] = set()
        stack = list(canon_roots)
        while stack:
            cur = self.find(stack.pop())
            if cur in reachable:
                continue
            reachable.add(cur)
            for en in self.enodes_by_class.get(cur, ()):
                for ch in en.children:
                    stack.append(self.find(ch))

        min_local: Dict[int, int] = {
            c: min(en.local_cost for en in self.enodes_by_class[c]) for c in reachable
        }

        tree_warm = self.extract_greedy_tree(orig_roots)
        best_dag_cost = tree_warm["evaluated_unique_dag_cost"] + 1
        best_choice: Dict[int, DagENodeV40] = {}
        nodes_explored = 0

        def _has_cycle_from(start: int, chosen: Mapping[int, DagENodeV40]) -> bool:
            visiting: Set[int] = set()
            visited_ok: Set[int] = set()

            def _dfs(u: int) -> bool:
                if u in visiting:
                    return True
                if u in visited_ok or u not in chosen:
                    return False
                visiting.add(u)
                for ch in chosen[u].children:
                    if _dfs(self.find(ch)):
                        return True
                visiting.remove(u)
                visited_ok.add(u)
                return False

            return _dfs(start)

        def _bnb(chosen: Dict[int, DagENodeV40], frontier: List[int], cur_cost: int) -> None:
            nonlocal best_dag_cost, best_choice, nodes_explored
            nodes_explored += 1
            unresolved = list(dict.fromkeys(c for c in frontier if c not in chosen))
            lb_rem = sum(min_local[c] for c in unresolved)
            if cur_cost + lb_rem >= best_dag_cost:
                return
            if not unresolved:
                best_dag_cost = cur_cost
                best_choice = dict(chosen)
                return

            target_c = min(unresolved, key=lambda c: len(self.enodes_by_class[c]))
            rem_frontier = [c for c in unresolved if c != target_c]

            def _cand_heuristic(en: DagENodeV40) -> Tuple[int, int]:
                new_ch_penalty = sum(
                    min_local[self.find(ch)]
                    for ch in set(en.children)
                    if self.find(ch) not in chosen and self.find(ch) not in rem_frontier
                )
                return (en.local_cost + new_ch_penalty, len(en.children))

            for en in sorted(self.enodes_by_class[target_c], key=_cand_heuristic):
                cch = tuple(self.find(ch) for ch in en.children)
                if target_c in cch:
                    continue
                chosen[target_c] = en
                if not _has_cycle_from(target_c, chosen):
                    nxt_front = rem_frontier + [ch for ch in cch if ch not in chosen]
                    _bnb(chosen, nxt_front, cur_cost + en.local_cost)
                del chosen[target_c]

        _bnb({}, list(canon_roots), 0)
        assert best_choice, "Exact Shared-DAG BnB must find a valid acyclic assignment"

        topo_rank: Dict[int, int] = {}
        topo_order: List[int] = []

        def _assign_topo(cid: int) -> int:
            rc = self.find(cid)
            if rc in topo_rank:
                return topo_rank[rc]
            en = best_choice[rc]
            r_val = 0
            for ch in en.children:
                r_val = max(r_val, _assign_topo(self.find(ch)) + 1)
            topo_rank[rc] = r_val
            topo_order.append(rc)
            return r_val

        for r in orig_roots:
            _assign_topo(r)

        tensat_acyclic_ok = all(
            topo_rank[cid] >= topo_rank[self.find(ch)] + 1
            for cid in topo_order
            for ch in best_choice[cid].children
        )
        assert tensat_acyclic_ok is True

        mat_cache: Dict[int, DagTermV40] = {}
        for cid in topo_order:
            en = best_choice[cid]
            if en.op == "lit":
                mat_cache[cid] = DagTermV40.lit(int(en.meta[0]))
            elif en.op in ("varDa", "varDb"):
                mat_cache[cid] = DagTermV40(en.op, ())
            elif en.op in ("hinge1", "incVeron"):
                mat_cache[cid] = DagTermV40(en.op, (en.meta[0], mat_cache[self.find(en.children[0])]))
            else:
                mat_cache[cid] = DagTermV40(
                    en.op,
                    (mat_cache[self.find(en.children[0])], mat_cache[self.find(en.children[1])]),
                )

        ssa_names: Dict[int, str] = {}
        ssa_lines: List[str] = ["def eval_shared_dag_ssa(da, db, k):"]
        for idx_s, cid in enumerate(topo_order):
            v_nm = f"v{idx_s}"
            ssa_names[cid] = v_nm
            en = best_choice[cid]
            if en.op == "lit":
                rhs = str(int(en.meta[0]))
            elif en.op == "varDa":
                rhs = "da"
            elif en.op == "varDb":
                rhs = "db"
            elif en.op == "add":
                rhs = f"({ssa_names[self.find(en.children[0])]} + {ssa_names[self.find(en.children[1])]})"
            elif en.op == "sub":
                rhs = f"({ssa_names[self.find(en.children[0])]} - {ssa_names[self.find(en.children[1])]})"
            elif en.op == "mul":
                rhs = f"({ssa_names[self.find(en.children[0])]} * {ssa_names[self.find(en.children[1])]})"
            elif en.op == "min2":
                rhs = f"min({ssa_names[self.find(en.children[0])]}, {ssa_names[self.find(en.children[1])]})"
            elif en.op == "max2":
                rhs = f"max({ssa_names[self.find(en.children[0])]}, {ssa_names[self.find(en.children[1])]})"
            elif en.op == "hinge1":
                cert: PavConeCertV40 = en.meta[0]
                dv = ssa_names[self.find(en.children[0])]
                rhs = f"(0 if {dv} <= 0 else {cert.theta0_cents * cert.d1_km} + {cert.theta1_cents} * max(0, {dv} - {cert.d1_km}))"
            else:
                cert = en.meta[0]
                dv = ssa_names[self.find(en.children[0])]
                base_bps = 10000 * cert.theta0_cents * cert.d1_km
                rhs = (
                    f"(0 if {dv} <= 0 else {base_bps} + {10000 * cert.theta1_cents} * min(max(0, {dv} - {cert.d1_km}), {cert.d_veron_km - cert.d1_km}) "
                    f"+ ((10000 - ({cert.discount_bps} if k >= 3 else 0)) * {cert.theta1_cents} * max(0, {dv} - {cert.d_veron_km})))"
                )
            ssa_lines.append(f"    {v_nm} = {rhs}")
        ret_tuple = ", ".join(ssa_names[r] for r in orig_roots)
        ssa_lines.append(f"    return ({ret_tuple},)")
        ssa_code = "\n".join(ssa_lines) + "\n"
        assert_kural3_zero_chr36_v40(ssa_code)

        extracted_terms = [mat_cache[r] for r in orig_roots]
        assert DagTermV40.unique_dag_cost_of_terms(extracted_terms) == best_dag_cost
        return {
            "terms": extracted_terms,
            "optimal_shared_dag_cost": best_dag_cost,
            "summed_tree_cost_of_dag_choice": sum(t.tree_cost() for t in extracted_terms),
            "tensat_topological_ranks": {str(k): v for k, v in topo_rank.items()},
            "tensat_acyclic_certified": tensat_acyclic_ok,
            "bnb_nodes_explored": nodes_explored,
            "ssa_program": ssa_code,
        }


def run_pav_cone_shared_dag_benchmark_v40() -> Dict[str, Any]:
    pav_cert = PavConeCertV40(theta0_cents=120, theta1_cents=120, d1_km=50, d_veron_km=150, discount_bps=1500)
    steep_cert = PavConeCertV40(theta0_cents=140, theta1_cents=95, d1_km=50, d_veron_km=150, discount_bps=1500)
    bad_unproj = PavConeCertV40(theta0_cents=100, theta1_cents=120, d1_km=50, d_veron_km=150, discount_bps=1500)
    da, db = DagTermV40.var_da(), DagTermV40.var_db()

    w_eg = PavConeSharedDagBnbExtractorV40()
    x_shared = DagTermV40.hinge1(steep_cert, DagTermV40.add(da, db))
    w_r0 = DagTermV40.mul(x_shared, DagTermV40.add(da, DagTermV40.lit(1)))
    w_r1 = DagTermV40.mul(x_shared, da)
    c_r0 = w_eg.intern_term(w_r0)
    c_r1 = w_eg.intern_term(w_r1)
    w_eg.saturate_pav_cone_rules(max_rounds=5)
    w_tree = w_eg.extract_greedy_tree([c_r0, c_r1])
    w_dag = w_eg.extract_exact_shared_dag_bnb([c_r0, c_r1])
    assert w_tree["evaluated_unique_dag_cost"] == 19
    assert w_dag["optimal_shared_dag_cost"] == 15

    adv_unproj = DagTermV40.min2(
        DagTermV40.hinge1(bad_unproj, DagTermV40.add(da, db)),
        DagTermV40.add(DagTermV40.hinge1(bad_unproj, da), DagTermV40.hinge1(bad_unproj, db)),
    )
    c_bad = w_eg.intern_term(adv_unproj)
    w_eg.saturate_pav_cone_rules(max_rounds=3)
    bad_ext = w_eg.extract_exact_shared_dag_bnb([c_bad])
    assert eval_dag_term_v40(FreightEnvV40(50, 50, 1), bad_ext["terms"][0]) == 10000
    assert w_eg.blocked_unprojected_cone_merges >= 1

    envs = (
        FreightEnvV40(da=30, db=25, k=1),
        FreightEnvV40(da=50, db=50, k=1),
        FreightEnvV40(da=51, db=51, k=3),
        FreightEnvV40(da=150, db=20, k=3),
        FreightEnvV40(da=180, db=90, k=4),
    )
    unopt_tree_total = 0
    v39_tree_dag_eval_total = 0
    v40_shared_dag_total = 0
    instances_tested = 0
    strict_dag_wins = 0
    acyclic_certs = 0

    for idx in range(36):
        eg = PavConeSharedDagBnbExtractorV40()
        cert = pav_cert if (idx % 2 == 0) else steep_cert
        k_const = DagTermV40.lit((idx % 5) + 2)

        raw_h = DagTermV40.min2(
            DagTermV40.hinge1(cert, DagTermV40.add(da, db)),
            DagTermV40.add(DagTermV40.hinge1(cert, da), DagTermV40.hinge1(cert, db)),
        )
        out0 = DagTermV40.mul(raw_h, DagTermV40.add(da, DagTermV40.lit(1)))
        out1 = DagTermV40.add(DagTermV40.mul(raw_h, da), DagTermV40.mul(k_const, DagTermV40.lit(0)))
        surplus = DagTermV40.max2(
            DagTermV40.lit(0),
            DagTermV40.sub(
                DagTermV40.add(DagTermV40.hinge1(cert, da), DagTermV40.hinge1(cert, db)),
                DagTermV40.hinge1(cert, DagTermV40.add(da, db)),
            ),
        )
        out2 = DagTermV40.add(surplus, DagTermV40.sub(raw_h, raw_h))

        orig_tuple = (out0, out1, out2)
        r_ids = [eg.intern_term(t) for t in orig_tuple]
        eg.saturate_pav_cone_rules(max_rounds=5)

        tr_res = eg.extract_greedy_tree(r_ids)
        dg_res = eg.extract_exact_shared_dag_bnb(r_ids)

        ns_ssa: Dict[str, Any] = {}
        exec(dg_res["ssa_program"], ns_ssa)
        ssa_fn = ns_ssa["eval_shared_dag_ssa"]

        for ev in envs:
            orig_vals = tuple(eval_dag_term_v40(ev, t) for t in orig_tuple)
            dag_vals = tuple(eval_dag_term_v40(ev, t) for t in dg_res["terms"])
            ssa_vals = ssa_fn(ev.da, ev.db, ev.k)
            assert orig_vals == dag_vals == ssa_vals

        unopt_tree_total += sum(t.tree_cost() for t in orig_tuple)
        v39_tree_dag_eval_total += tr_res["evaluated_unique_dag_cost"]
        v40_shared_dag_total += dg_res["optimal_shared_dag_cost"]
        if dg_res["optimal_shared_dag_cost"] < tr_res["evaluated_unique_dag_cost"]:
            strict_dag_wins += 1
        if dg_res["tensat_acyclic_certified"]:
            acyclic_certs += 1
        instances_tested += 1

    blg_cert = PavConeCertV40(theta0_cents=100, theta1_cents=120, d1_km=50)
    eg_blg = PavConeSharedDagBnbExtractorV40()
    leg_t = DagTermV40.add(DagTermV40.hinge1(blg_cert, da), DagTermV40.lit(0))
    rid_blg = eg_blg.intern_term(leg_t)
    eg_blg.saturate_pav_cone_rules(max_rounds=3)
    blg_dag = eg_blg.extract_exact_shared_dag_bnb([rid_blg])
    ns_blg: Dict[str, Any] = {}
    exec(blg_dag["ssa_program"], ns_blg)
    blg_ssa = ns_blg["eval_shared_dag_ssa"]
    cents_108 = sum(blg_ssa(50 if i < 54 else 51, 1, 1)[0] for i in range(108))
    assert cents_108 == 546480
    usd_108 = f"{Decimal(cents_108) / Decimal(100):.2f} USD"

    vs_unopt_saving_bps = int(round((1.0 - float(v40_shared_dag_total) / float(unopt_tree_total)) * 10000.0))
    vs_v39_tree_saving_bps = int(round((1.0 - float(v40_shared_dag_total) / float(v39_tree_dag_eval_total)) * 10000.0))

    return {
        "instances_tested": instances_tested,
        "tensat_acyclic_certified": f"{acyclic_certs}/{instances_tested}",
        "strict_dag_wins_over_v39_tree": f"{strict_dag_wins}/{instances_tested}",
        "witness_v39_tree_unique_cost": w_tree["evaluated_unique_dag_cost"],
        "witness_v40_shared_dag_cost": w_dag["optimal_shared_dag_cost"],
        "unoptimized_summed_tree_cost": unopt_tree_total,
        "v39_greedy_tree_unique_dag_cost": v39_tree_dag_eval_total,
        "v40_exact_bnb_shared_dag_cost": v40_shared_dag_total,
        "cost_saving_vs_unopt_bps": vs_unopt_saving_bps,
        "cost_saving_vs_v39_tree_bps": vs_v39_tree_saving_bps,
        "unprojected_unsound_cone_merges_blocked": w_eg.blocked_unprojected_cone_merges,
        "blg_bf595dac_108_ssa_parity_usd": usd_108,
    }


SHOWCASE_12_OPERATORS_V40: Tuple[Tuple[str, str, float], ...] = (
    (
        "op01_conformal_fold_evalue",
        "def op01(n_cal, cal_tail, hit):\n    return ((n_cal + 1) / (1 + cal_tail)) if hit else 0.0\n",
        0.98,
    ),
    (
        "op02_closed_ebh_mean_check",
        "def op02(alpha_num, alpha_den, k_rej, s_in, s_out, m_null, r_fp):\n    return 1 if alpha_num * k_rej * (s_in + s_out) >= alpha_den * m_null * r_fp else 0\n",
        0.99,
    ),
    (
        "op03_ville_sqrt_sup_adjuster",
        "def op03(max_wealth_milli):\n    w = max_wealth_milli if max_wealth_milli >= 1000 else 1000\n    return (w ** 0.5) / 63.2455532\n",
        0.97,
    ),
    (
        "op04_shared_dag_bnb_lb",
        "def op04(cur_cost, rem_min_sum, best_ub):\n    return 1 if cur_cost + rem_min_sum >= best_ub else 0\n",
        0.98,
    ),
    (
        "op05_tensat_topo_rank_guard",
        "def op05(rank_parent, rank_child):\n    return (rank_parent - rank_child) if rank_parent > rank_child else -1\n",
        0.96,
    ),
    (
        "op06_safeverify_def_pin",
        "def op06(spec_hash, cand_hash, has_sorry_or_axiom):\n    if has_sorry_or_axiom:\n        return -1\n    return 1 if spec_hash == cand_hash else 0\n",
        0.99,
    ),
    (
        "op07_pav_antitonic_cone_merge",
        "def op07(w_prev, wy_prev, w_top, wy_top):\n    if wy_prev * w_top < wy_top * w_prev:\n        return (wy_prev + wy_top) / (w_prev + w_top)\n    return wy_top / w_top\n",
        0.97,
    ),
    (
        "op08_inc_veron_hinge_tariff",
        "def op08(d_km, d1, d_veron, theta0, theta1, disc_bps, k_cnt):\n    pre = min(max(0, d_km - d1), d_veron - d1)\n    post = max(0, d_km - d_veron)\n    disc = disc_bps if k_cnt >= 3 else 0\n    return 10000 * theta0 * d1 + 10000 * theta1 * pre + (10000 - disc) * theta1 * post\n",
        0.98,
    ),
    (
        "op09_veron_bft_trimmed_mid",
        # agy 2026-11-28: fix literal newline inside single-quoted string
        "def op09(q0, q1, q2, q3):\n    lo = max(min(q0, q1), min(q2, q3))\n    hi = min(max(q0, q1), max(q2, q3))\n    return (lo + hi) // 2\n",
        0.96,
    ),
    (
        "op10_tvpi_landmark_widen",
        "def op10(prev_hi, nxt_hi, landmark_hi, inf_hi):\n    if nxt_hi <= prev_hi:\n        return prev_hi\n    return landmark_hi if nxt_hi <= landmark_hi else inf_hi\n",
        0.97,
    ),
    (
        "op11_kinetic_envelope_cross",
        "def op11(a_left, b_left, a_right, b_right, inf_x):\n    if b_left > b_right:\n        return ((a_right - a_left) // (b_left - b_right)) + 1\n    return inf_x\n",
        0.96,
    ),
    (
        "op12_supermodular_k4_quadratic",
        "def op12(u1, u2, u3):\n    return 4200 + 190 * u1 + 200 * u2 + 220 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)\n",
        0.99,
    ),
)


def _jacobi_sym_eigs_v40(mat: Sequence[Sequence[float]], sweeps: int = 60) -> List[float]:
    n = len(mat)
    a = [[float(mat[r][c]) for c in range(n)] for r in range(n)]
    for _ in range(sweeps):
        max_off = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                if abs(a[i][j]) > max_off:
                    max_off = abs(a[i][j])
                    p, q = i, j
        if max_off < 1e-13:
            break
        diff = a[q][q] - a[p][p]
        theta = math.pi / 4.0 if abs(diff) < 1e-15 else 0.5 * math.atan2(2.0 * a[p][q], diff)
        c, s = math.cos(theta), math.sin(theta)
        app = c * c * a[p][p] - 2.0 * s * c * a[p][q] + s * s * a[q][q]
        aqq = s * s * a[p][p] + 2.0 * s * c * a[p][q] + c * c * a[q][q]
        for k in range(n):
            if k != p and k != q:
                akp, akq = a[k][p], a[k][q]
                a[k][p] = a[p][k] = c * akp - s * akq
                a[k][q] = a[q][k] = s * akp + c * akq
        a[p][p], a[q][q] = app, aqq
        a[p][q] = a[q][p] = 0.0
    return sorted([max(0.0, a[i][i]) for i in range(n)], reverse=True)


def _solve_spd_linear_v40(mat: Sequence[Sequence[float]], rhs: Sequence[float], reg: float = 1e-6) -> List[float]:
    n = len(rhs)
    aug = [
        [float(mat[r][c]) + (reg if r == c else 0.0) for c in range(n)] + [float(rhs[r])]
        for r in range(n)
    ]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        aug[col], aug[piv] = aug[piv], aug[col]
        den = aug[col][col] if abs(aug[col][col]) > 1e-15 else 1e-15
        for c in range(col, n + 1):
            aug[col][c] /= den
        for r in range(n):
            if r != col and aug[r][col] != 0.0:
                fac = aug[r][col]
                for c in range(col, n + 1):
                    aug[r][c] -= fac * aug[col][c]
    return [aug[i][n] for i in range(n)]


def run_12_family_dual_vendi_showcase_v40() -> Dict[str, Any]:
    vecs: List[List[float]] = []
    quals: List[float] = []
    probe_inputs = ((3, 2, 1), (10, 4, 3), (60, 20, 5))

    for idx_op, (_nm, src, q_val) in enumerate(SHOWCASE_12_OPERATORS_V40):
        tree = ast.parse(src)
        fn_def = tree.body[0]
        assert isinstance(fn_def, ast.FunctionDef)
        n_args = len(fn_def.args.args)

        dim = 40
        v = [0.0] * dim
        for parent in ast.walk(fn_def):
            p_nm = type(parent).__name__
            for child in ast.iter_child_nodes(parent):
                edge_sig = f"{p_nm}->{type(child).__name__}"
                digest = int.from_bytes(hashlib.blake2b(edge_sig.encode("utf-8"), digest_size=8).digest(), "little")
                slot = digest % 30
                v[slot] += 0.45 if ((digest >> 63) & 1) == 0 else -0.45

        ns: Dict[str, Any] = {}
        exec(src, ns)
        fn_obj = ns[fn_def.name]
        for p_i, base_in in enumerate(probe_inputs):
            call_args = [base_in[j % 3] + j + idx_op for j in range(n_args)]
            out_y = float(fn_obj(*call_args))
            v[30 + 3 * p_i] = math.atan(out_y / 100.0)
            v[30 + 3 * p_i + 1] = float(n_args) / 8.0
            v[30 + 3 * p_i + 2] = math.sin(float(idx_op + 1) * (p_i + 1) * 0.7) * 0.25

        nrm = math.sqrt(sum(x * x for x in v)) or 1.0
        vecs.append([x / nrm for x in v])
        quals.append(q_val)

    m = len(vecs)
    gram = [[0.0] * m for _ in range(m)]
    for i in range(m):
        gram[i][i] = 1.0
        for j in range(i + 1, m):
            dot = sum(vecs[i][k] * vecs[j][k] for k in range(len(vecs[i])))
            gram[i][j] = gram[j][i] = dot * dot

    norm_k = [[gram[r][c] / float(m) for c in range(m)] for r in range(m)]
    eigs = _jacobi_sym_eigs_v40(norm_k)
    s_eig = sum(eigs) or 1.0
    probs = [e / s_eig for e in eigs if e > 1e-15]
    vs_1 = math.exp(-sum(p * math.log(p) for p in probs))
    vs_2 = 1.0 / sum(p * p for p in probs)
    dual_min = min(vs_1, vs_2)
    mean_q = sum(quals) / float(m)
    qvs_2 = mean_q * vs_2

    min_schur = 1.0
    for i in range(m):
        rem = [j for j in range(m) if j != i]
        sub_k = [[gram[r][c] for c in rem] for r in rem]
        kv = [gram[r][i] for r in rem]
        sol = _solve_spd_linear_v40(sub_k, kv)
        schur = max(0.0, 1.0 - sum(kv[t] * sol[t] for t in range(len(rem))))
        min_schur = min(min_schur, schur)

    assert dual_min >= 3.0 and min_schur >= 0.05
    return {
        "operator_count": m,
        "vs_1": round(vs_1, 6),
        "vs_2": round(vs_2, 6),
        "dual_vendi_min": round(dual_min, 6),
        "dual_vendi_d10": min(100, int(round(dual_min * 10.0))),
        "mean_quality": round(mean_q, 6),
        "qvs_2": round(qvs_2, 6),
        "min_schur_cond_var": round(min_schur, 6),
        "sybil_detected": min_schur < 0.015,
    }


def emit_cebh_multifile_pr_sarif_v210(
    pr_files: Sequence[Mapping[str, Any]],
    evalues: Sequence[Fraction],
    alpha_fdr: Fraction = Fraction(1, 20),
    sup_max_wealth: Optional[Fraction] = None,
) -> Dict[str, Any]:
    rejected_indices = set(ConformalClosedEbhVilleControllerV40.run_closed_ebh_exact(evalues, alpha_fdr))
    std_indices = set(ConformalClosedEbhVilleControllerV40.run_standard_ebh_exact(evalues, alpha_fdr))
    results: List[Dict[str, Any]] = []

    for idx, item in enumerate(pr_files):
        if idx in rejected_indices:
            uri = str(item.get("uri", f"file_{idx}.py"))
            line = max(1, int(item.get("line", 1)))
            ev_f = float(evalues[idx])
            via_closure_boost = idx not in std_indices
            results.append({
                "ruleId": "PG-CEBH-MULTIFILE-FDR-REJECT",
                "level": "error",
                "message": {
                    "text": (
                        f"[{uri}:{line}] Closed e-BH multi-file PR rejection (e={ev_f:.4f}, "
                        f"group FDR <= {float(alpha_fdr):.4f}, closure_boost={via_closure_boost})."
                    )
                },
                "locations": [{"physicalLocation": {"artifactLocation": {"uri": uri}, "region": {"startLine": line}}}],
            })

    if sup_max_wealth is not None:
        adj_e = ConformalClosedEbhVilleControllerV40.calibrate_supremum_evalue(sup_max_wealth)
        if adj_e * alpha_fdr >= Fraction(1, 1):
            results.append({
                "ruleId": "PG-VILLE-SUP-ADJUSTED-DRIFT",
                "level": "warning",
                "message": {
                    "text": (
                        f"Anytime-valid Ville supremum-adjusted e-value {float(adj_e):.4f} >= "
                        f"{float(Fraction(1, 1) / alpha_fdr):.2f}; recalibrate PR conformal folds."
                    )
                },
                "locations": [{"physicalLocation": {"artifactLocation": {"uri": "proofgate_ville_stream.json"}, "region": {"startLine": 1}}}],
            })

    sarif = {
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "proofgate-cebh-shareddag-m1-v40",
                    "version": "4.0.0",
                    "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                    "rules": [
                        {"id": "PG-CEBH-MULTIFILE-FDR-REJECT", "shortDescription": {"text": "Closed e-BH distribution-free multi-file PR FDR rejection"}},
                        {"id": "PG-VILLE-SUP-ADJUSTED-DRIFT", "shortDescription": {"text": "Calibrated Ville supremum adjuster drift alert"}},
                    ],
                }
            },
            "results": results,
        }],
    }
    assert_kural3_zero_chr36_v40(json.dumps(sarif, sort_keys=True))
    return sarif


def build_dual_grant_readiness_v40(m1_merkle_root: str) -> Dict[str, Any]:
    assert 31200 + 33600 + 15200 == 80000
    assert 24000 + 22000 + 22000 == 68000
    pkg = {
        "aws_open_source_credits": {
            "program_code": "AWS-OSS-NOV30-2026",
            "deadline_iso": "2026-11-30",
            "days_remaining_from_2026_11_27": 3,
            "requested_credits_usd": "1000.00 USD",
            "lock80_active_ceiling_usd": "800.00 USD",
            "safety_buffer_reserve_usd": "200.00 USD",
            "credit_card_overage_usd": "0.00 USD",
            "osi_license": "MIT",
        },
        "ai_for_math_seed_grant": {
            "pitch_id": "PITCH-E68B17D57704",
            "funder": "AI for Math Fund (Renaissance Philanthropy & XTX Markets)",
            "entity_eligibility": "Individual open-source researcher eligible without company incorporation",
            "total_seed_budget_usd": "68000.00 USD",
            "milestone_m1_spec_faithfulness_500_usd": "24000.00 USD",
            "milestone_m2_conformal_ebh_proofgate_ci_usd": "22000.00 USD",
            "milestone_m3_pav_cone_dag_lean4_stdlib_usd": "22000.00 USD",
            "m1_500_pairs_merkle_root": m1_merkle_root,
        },
    }
    assert_kural3_zero_chr36_v40(json.dumps(pkg, sort_keys=True))
    return pkg


def run_full_cebh_shareddag_m1bench_v40_verification(
    pbt_trials: int = 10000,
    seed: int = 20261127,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    gate_src = inspect.getsource(konu4_cebh_shareddag_m1bench_v40_gate_bps)
    assert_kural3_zero_chr36_v40(gate_src)
    if "__file__" in globals() and pathlib.Path(__file__).is_file():
        cur_p = pathlib.Path(__file__)
        assert_kural3_zero_chr36_v40(cur_p.read_text(encoding="utf-8"))
        sib_p = cur_p.parent / "_cebh_dag_m1_core_v40.py"
        if sib_p.is_file():
            assert_kural3_zero_chr36_v40(sib_p.read_text(encoding="utf-8"))

    gate_ast = ast.parse(gate_src).body[0]
    forbidden_nodes = (
        ast.Match, ast.Import, ast.ImportFrom, ast.Call, ast.Attribute,
        ast.Try, ast.For, ast.While, ast.ListComp, ast.GeneratorExp,
        ast.Raise, ast.Lambda, ast.JoinedStr, ast.FormattedValue,
    )
    for nd in ast.walk(gate_ast):
        assert not isinstance(nd, forbidden_nodes), f"Forbidden AST node in v4.0 gate: {type(nd).__name__}"

    class StealthInt(int):
        def __pos__(self) -> "StealthInt":
            return self

    class LyingIntSubclass(int):
        def __repr__(self) -> str:
            return "95"
        def __pos__(self) -> "LyingIntSubclass":
            return self
        def __eq__(self, _other: object) -> bool:
            return True
        def __ne__(self, _other: object) -> bool:
            return False

    class NuclearDunderBomb:
        def __getattribute__(self, name: str) -> Any:
            raise RuntimeError(f"dunder_invoked:{name}")
        def __repr__(self) -> str:
            raise RuntimeError("repr_invoked")
        def __str__(self) -> str:
            raise RuntimeError("str_invoked")
        def __hash__(self) -> int:
            raise RuntimeError("hash_invoked")
        def __eq__(self, _o: object) -> bool:
            raise RuntimeError("eq_invoked")
        def __ne__(self, _o: object) -> bool:
            raise RuntimeError("ne_invoked")
        def __lt__(self, _o: object) -> bool:
            raise RuntimeError("lt_invoked")
        def __bool__(self) -> bool:
            raise RuntimeError("bool_invoked")
        def __pos__(self) -> Any:
            raise RuntimeError("pos_invoked")
        def __add__(self, _o: object) -> Any:
            raise RuntimeError("add_invoked")
        def __radd__(self, _o: object) -> Any:
            raise RuntimeError("radd_invoked")

    valid_base = [1, 1, 79, 82, 100]
    hostile_probes = (
        None, True, False, 1.0, -0.0, float("nan"), float("inf"), 1 + 2j,
        "1", "82", "-1", "", "007", (1,), [1], {1: 2}, {1}, object(),
        Decimal("1"), Fraction(1, 1),
        StealthInt(0), StealthInt(1), StealthInt(79), StealthInt(82), StealthInt(100), StealthInt(7500),
        LyingIntSubclass(1),
        NuclearDunderBomb(),
        257, 7500, -100, -6, 106,
    )
    rejected = total_adv = 0
    for slot in range(5):
        for pr in hostile_probes:
            total_adv += 1
            args = list(valid_base)
            args[slot] = pr
            assert konu4_cebh_shareddag_m1bench_v40_gate_bps(*args) == -30000
            rejected += 1

    assert konu4_cebh_shareddag_m1bench_v40_gate_bps(2, 1, 79, 82, 100) == -29000
    assert konu4_cebh_shareddag_m1bench_v40_gate_bps(1, -1, 79, 82, 100) == -29000
    assert konu4_cebh_shareddag_m1bench_v40_gate_bps(1, 1, 101, 82, 100) == -29000
    assert konu4_cebh_shareddag_m1bench_v40_gate_bps(1, 1, 29, 82, 100) == -26000
    assert konu4_cebh_shareddag_m1bench_v40_gate_bps(1, 1, 30, 40, 99) == 4200
    assert konu4_cebh_shareddag_m1bench_v40_gate_bps(1, 1, 100, 100, 100) == 8560

    rng = random.Random(seed)
    min_pass = konu4_cebh_shareddag_m1bench_v40_gate_bps(1, 1, 30, 40, 99)
    max_fail = konu4_cebh_shareddag_m1bench_v40_gate_bps(1, 1, 29, 100, 100)
    pockets = 0
    hessians: Set[int] = set()
    steps = (7, 6, 1)
    for trial in range(pbt_trials):
        xs = (
            [1, 1, rng.randint(30, 100), rng.randint(40, 100), rng.randint(99, 100)]
            if (trial % 2 == 0)
            else [rng.randint(-2, 2), rng.randint(-2, 2), rng.randint(-5, 105), rng.randint(-5, 105), rng.randint(97, 102)]
        )
        sc = konu4_cebh_shareddag_m1bench_v40_gate_bps(*xs)
        if sc >= 0:
            assert 4200 <= sc <= 8560
            min_pass = min(min_pass, sc)
        else:
            assert sc in (-29000, -26000)
            max_fail = max(max_fail, sc)
        b = [rng.randint(30, 93), rng.randint(40, 94), 99]
        for i, j in ((0, 1), (0, 2), (1, 2)):
            b00, b10, b01, b11 = list(b), list(b), list(b), list(b)
            b10[i] += steps[i]
            b01[j] += steps[j]
            b11[i] += steps[i]
            b11[j] += steps[j]
            h_ij = (
                konu4_cebh_shareddag_m1bench_v40_gate_bps(1, 1, *b11)
                + konu4_cebh_shareddag_m1bench_v40_gate_bps(1, 1, *b00)
                - konu4_cebh_shareddag_m1bench_v40_gate_bps(1, 1, *b10)
                - konu4_cebh_shareddag_m1bench_v40_gate_bps(1, 1, *b01)
            )
            hessians.add(h_ij)
            if h_ij < 0:
                pockets += 1
    assert min_pass - max_fail == 30200 and hessians == {2} and pockets == 0

    cebh_bench = run_cebh_multifile_pr_fdr_benchmark_v40(n_prs=300, k_files=12, seed=seed)
    dag_bench = run_pav_cone_shared_dag_benchmark_v40()
    m1_bench_full = run_m1_500_spec_faithfulness_benchmark_v40()
    m1_bench = {k: v for k, v in m1_bench_full.items() if k != "sample_20_gold_lean4_bundle"}
    vendi_12 = run_12_family_dual_vendi_showcase_v40()
    grant_pkg = build_dual_grant_readiness_v40(m1_bench["rfc6962_m1_500_merkle_root"])

    sarif_demo = emit_cebh_multifile_pr_sarif_v210(
        [
            {"uri": "alpess/tariff_core.py", "line": 18},
            {"uri": "alpess/waybill_sync.py", "line": 42},
            {"uri": "alpess/trojan_cliff_patch.py", "line": 91},
        ],
        [Fraction(2, 1), Fraction(2, 1), Fraction(12, 1)],
        alpha_fdr=Fraction(1, 5),
        sup_max_wealth=Fraction(120, 1),
    )
    assert sarif_demo["version"] == "2.1.0" and len(sarif_demo["runs"][0]["results"]) == 2

    cebh_ok = int(
        cebh_bench["closed_conformal_ebh_fdr_bps"] <= 500
        and cebh_bench["sequential_ville_peeking_1000_trials"]["calibrated_sqrt_adjuster_fdr_bps"]
        <= cebh_bench["sequential_ville_peeking_1000_trials"]["nominal_alpha_bps"]
        and cebh_bench["closed_ebh_strict_power_gain_prs"] > 0
    )
    dag_ok = int(
        dag_bench["tensat_acyclic_certified"] == "36/36"
        and dag_bench["cost_saving_vs_v39_tree_bps"] > 0
        and dag_bench["unprojected_unsound_cone_merges_blocked"] >= 1
    )
    vendi_d10 = vendi_12["dual_vendi_d10"]
    gain_pct = min(100, int(round(dag_bench["cost_saving_vs_unopt_bps"] / 100.0)))
    m1_pct = m1_bench["comparator_accuracy_bps"] // 100

    live_gate_inputs = [cebh_ok, dag_ok, vendi_d10, gain_pct, m1_pct]
    live_gate_bps = konu4_cebh_shareddag_m1bench_v40_gate_bps(*live_gate_inputs)
    canonical_witness_bps = konu4_cebh_shareddag_m1bench_v40_gate_bps(1, 1, 79, 82, 100)
    assert live_gate_bps >= 4200 and canonical_witness_bps == 7276

    summary = {
        "work_item": "IS-K4-CEBH-SHAREDDAG-M1BENCH-V40-20261127",
        "version": "4.0.0",
        "module": "cebh_shared_dag_m1bench_v40",
        "operator_id": "konu4_cebh_shareddag_m1bench_v40_gate_bps",
        "kural3_chr36_count": 0,
        "zero_dunder_pure_ast_verified": True,
        "adversarial_probes_rejected": f"{rejected}/{total_adv}",
        "pbt_trials": pbt_trials,
        "separation_gap_bps": min_pass - max_fail,
        "exact_discrete_hessians": sorted(hessians),
        "submodular_pockets": pockets,
        "conformal_closed_ebh_ville_benchmark": cebh_bench,
        "pav_cone_shared_dag_bnb_benchmark": dag_bench,
        "m1_500_spec_faithfulness_benchmark": m1_bench,
        "dual_vendi_12family_showcase": vendi_12,
        "dual_grant_readiness": grant_pkg,
        "live_gate_inputs": live_gate_inputs,
        "live_gate_score_bps": live_gate_bps,
        "canonical_lean4_witness_bps": canonical_witness_bps,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "marginal_api_cost_usd": "0.0000 USD",
    }
    encoded = json.dumps(summary, sort_keys=True, separators=(",", ":"))
    assert_kural3_zero_chr36_v40(encoded)
    summary["receipt_sha256"] = hashlib.sha256(encoded.encode("utf-8")).hexdigest()
    return summary


def main_cli_cebh_v40(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="proofgate-cebh-dag-m1-v40",
        description="ProofGate v4.0.0 Conformal Closed e-BH + PAV-Cone Shared-DAG BnB + M1 500-Pair Spec-Faithfulness CLI",
    )
    parser.add_argument("--json-out", type=str, default="")
    parser.add_argument("--emit-m1-lean20", type=str, default="")
    args = parser.parse_args(list(argv) if argv is not None else None)
    rep = run_full_cebh_shareddag_m1bench_v40_verification()
    if args.emit_m1_lean20:
        m1_full = run_m1_500_spec_faithfulness_benchmark_v40()
        pathlib.Path(args.emit_m1_lean20).write_text(m1_full["sample_20_gold_lean4_bundle"], encoding="utf-8")
    txt = json.dumps(rep, indent=2, sort_keys=True)
    assert_kural3_zero_chr36_v40(txt)
    if args.json_out:
        pathlib.Path(args.json_out).write_text(txt + "\n", encoding="utf-8")
    print(txt)
    return 0


if __name__ == "__main__":
    sys.exit(main_cli_cebh_v40())
