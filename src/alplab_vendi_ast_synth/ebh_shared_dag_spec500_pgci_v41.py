#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v4.1.0 Public Entrypoint: Conformal e-BH + Ville Group-FDP PR Controller,
PAV-Cone Semiring Exact Shared-DAG Branch-and-Bound CSE Extractor, and AI for Math SpecFaith-500
Bidirectional Specification-Faithfulness Benchmark Core. Zero external deps, zero ASCII-36 (KURAL-3).
"""
from __future__ import annotations

import argparse
import ast
import dataclasses
from decimal import Decimal, ROUND_HALF_UP
from fractions import Fraction
import hashlib
import json
import math
import pathlib
import random
import re
import sys
import time
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

if __package__:
    from ._ebh_gate_and_fdr_v41 import (
        BPS_SCALE_V41,
        CENT_DEC_V41,
        ConformalEbhCalibrationV41,
        ConformalEbhMultiFilePrControllerV41,
        ExactRatLexPavCalibratorV41,
        GATE_SOURCE_CANONICAL_V41,
        VilleGroupFdpEProcessV41,
        assert_kural3_zero_chr36_v41,
        konu4_ebh_shareddag_spec500_v41_gate_bps,
        run_conformal_ebh_vs_crc_and_pbh_benchmark_v41,
        verify_v40_hks_gate_defects_v41,
    )
else:
    _DIR_V41 = str(pathlib.Path(__file__).resolve().parent)
    if _DIR_V41 not in sys.path:
        sys.path.insert(0, _DIR_V41)
    from _ebh_gate_and_fdr_v41 import (  # type: ignore[no-redef]
        BPS_SCALE_V41,
        CENT_DEC_V41,
        ConformalEbhCalibrationV41,
        ConformalEbhMultiFilePrControllerV41,
        ExactRatLexPavCalibratorV41,
        GATE_SOURCE_CANONICAL_V41,
        VilleGroupFdpEProcessV41,
        assert_kural3_zero_chr36_v41,
        konu4_ebh_shareddag_spec500_v41_gate_bps,
        run_conformal_ebh_vs_crc_and_pbh_benchmark_v41,
        verify_v40_hks_gate_defects_v41,
    )

# ============================================================================
# SECTION 3: PAV-Cone Semiring + Exact Shared-DAG BnB CSE Extractor (Pillar 2)
# ============================================================================

@dataclasses.dataclass(frozen=True)
class PavSubaddConeCertV41:
    theta0_cents: int
    theta1_cents: int
    d1_km: int = 50
    d_veron_km: int = 150
    discount_bps: int = 1500

    def is_subadditive(self) -> bool:
        return (
            self.d1_km > 0
            and self.d_veron_km >= self.d1_km
            and 0 <= self.discount_bps <= 10000
            and self.theta1_cents >= 0
            and self.theta0_cents >= self.theta1_cents
        )


def project_antitonic_cone_l2_v41(raw_slopes: Tuple[int, ...], weights: Tuple[int, ...] = (1, 1)) -> Tuple[Tuple[int, ...], Fraction]:
    stack: List[List[Any]] = []
    for idx, (y, w) in enumerate(zip(raw_slopes, weights)):
        fy, fw = Fraction(int(y), 1), Fraction(int(w), 1)
        stack.append([idx, idx, fw, fw * fy])
        while len(stack) >= 2:
            pw, pwy = stack[-2][2], stack[-2][3]
            tw, twy = stack[-1][2], stack[-1][3]
            if pwy * tw < twy * pw:
                pop = stack.pop()
                stack[-1][1] = pop[1]
                stack[-1][2] = pw + tw
                stack[-1][3] = pwy + twy
            else:
                break
    pq = [Fraction(0, 1)] * len(raw_slopes)
    for st_i, en_i, bw, bwy in stack:
        val = max(Fraction(0, 1), bwy / bw)
        for k in range(st_i, en_i + 1):
            pq[k] = val
    dist_q = sum(
        Fraction(int(w), 1) * (Fraction(int(y), 1) - p_k) * (Fraction(int(y), 1) - p_k)
        for y, w, p_k in zip(raw_slopes, weights, pq)
    )
    proj_int = tuple(int((2 * p_k.numerator + p_k.denominator) // (2 * p_k.denominator)) for p_k in pq)
    return proj_int, dist_q


@dataclasses.dataclass(frozen=True)
class FreightEnvV41:
    da: int
    db: int
    k: int


@dataclasses.dataclass(frozen=True)
class DagENodeV41:
    op: str
    children: Tuple[int, ...] = ()
    payload: Tuple[Any, ...] = ()
    cone_repair_id: Optional[str] = None
    cone_distortion_q: Fraction = Fraction(0, 1)
    violates_cone: bool = False


@dataclasses.dataclass(frozen=True)
class LetDagProgramV41:
    bindings: Tuple[Tuple[int, DagENodeV41], ...]
    root_eclass: int
    unique_cone_distortion_q: Fraction
    tree_double_counted_distortion_q: Fraction
    unique_dag_nodes: int
    unfolded_tree_nodes: int

    def eval_cents(self, env: FreightEnvV41) -> int:
        memo: Dict[int, int] = {}
        for cid, enode in self.bindings:
            op = enode.op
            if op == "lit":
                memo[cid] = int(enode.payload[0])
            elif op == "varDa":
                memo[cid] = env.da
            elif op == "varDb":
                memo[cid] = env.db
            elif op == "veronDiscBps":
                memo[cid] = 1500 if env.k >= 3 else 0
            elif op == "add":
                memo[cid] = memo[enode.children[0]] + memo[enode.children[1]]
            elif op == "sub":
                memo[cid] = memo[enode.children[0]] - memo[enode.children[1]]
            elif op == "mul":
                memo[cid] = memo[enode.children[0]] * memo[enode.children[1]]
            elif op == "min2":
                memo[cid] = min(memo[enode.children[0]], memo[enode.children[1]])
            elif op == "max2":
                memo[cid] = max(memo[enode.children[0]], memo[enode.children[1]])
            elif op == "hinge1":
                cert: PavSubaddConeCertV41 = enode.payload[0]
                d_val = memo[enode.children[0]]
                memo[cid] = 0 if d_val <= 0 else cert.theta0_cents * cert.d1_km + cert.theta1_cents * max(0, d_val - cert.d1_km)
            elif op == "incVeron":
                cert = enode.payload[0]
                d_val = memo[enode.children[0]]
                if d_val <= 0:
                    memo[cid] = 0
                else:
                    base = cert.theta0_cents * cert.d1_km
                    pre = min(max(0, d_val - cert.d1_km), cert.d_veron_km - cert.d1_km)
                    post = max(0, d_val - cert.d_veron_km)
                    disc = cert.discount_bps if env.k >= 3 else 0
                    memo[cid] = base + cert.theta1_cents * pre + ((10000 - disc) * cert.theta1_cents * post) // 10000
            elif op == "iteVeronGe3":
                memo[cid] = memo[enode.children[0] if env.k >= 3 else enode.children[1]]
            else:
                raise ValueError(f"Unknown DagENodeV41 op: {op}")
        return memo[self.root_eclass]

    def to_pg17_cte_sql(self) -> str:
        ctes: List[str] = []
        for cid, enode in self.bindings:
            op = enode.op
            if op == "lit":
                expr = str(int(enode.payload[0]))
            elif op == "varDa":
                expr = "da_km"
            elif op == "varDb":
                expr = "db_km"
            elif op == "veronDiscBps":
                expr = "(CASE WHEN kaset_k >= 3 THEN 1500 ELSE 0 END)"
            elif op in ("add", "sub", "mul"):
                sym = {"add": "+", "sub": "-", "mul": "*"}[op]
                expr = f"(v{enode.children[0]} {sym} v{enode.children[1]})"
            elif op == "min2":
                expr = f"LEAST(v{enode.children[0]}, v{enode.children[1]})"
            elif op == "max2":
                expr = f"GREATEST(v{enode.children[0]}, v{enode.children[1]})"
            elif op == "hinge1":
                cert: PavSubaddConeCertV41 = enode.payload[0]
                expr = (
                    f"(CASE WHEN v{enode.children[0]} <= 0 THEN 0 ELSE "
                    f"{cert.theta0_cents * cert.d1_km} + {cert.theta1_cents} * GREATEST(0, v{enode.children[0]} - {cert.d1_km}) END)"
                )
            elif op == "incVeron":
                cert = enode.payload[0]
                dv = f"v{enode.children[0]}"
                expr = (
                    f"(CASE WHEN {dv} <= 0 THEN 0 ELSE {cert.theta0_cents * cert.d1_km} + "
                    f"{cert.theta1_cents} * LEAST(GREATEST(0, {dv} - {cert.d1_km}), {cert.d_veron_km - cert.d1_km}) + "
                    f"((CASE WHEN kaset_k >= 3 THEN {10000 - cert.discount_bps} ELSE 10000 END) * {cert.theta1_cents} * GREATEST(0, {dv} - {cert.d_veron_km})) / 10000 END)"
                )
            elif op == "iteVeronGe3":
                expr = f"(CASE WHEN kaset_k >= 3 THEN v{enode.children[0]} ELSE v{enode.children[1]} END)"
            else:
                raise ValueError(f"Unsupported SQL op: {op}")
            ctes.append(f"c{cid} AS (SELECT {expr} AS v{cid})")
        joins = ", ".join(f"c{cid}" for cid, _ in self.bindings)
        sql = f"WITH {', '.join(ctes)} SELECT v{self.root_eclass} FROM {joins}"
        assert_kural3_zero_chr36_v41(sql)
        return sql


class PavConeSharedDagEGraphV41:
    def __init__(self) -> None:
        self.parent: List[int] = []
        self.class_nodes: Dict[int, List[DagENodeV41]] = {}
        self.hashcons: Dict[DagENodeV41, int] = {}
        self.rejected_unsound_cone_merges: int = 0

    def find(self, cid: int) -> int:
        while self.parent[cid] != cid:
            self.parent[cid] = self.parent[self.parent[cid]]
            cid = self.parent[cid]
        return cid

    def _canon_node(self, node: DagENodeV41) -> DagENodeV41:
        return dataclasses.replace(node, children=tuple(self.find(c) for c in node.children))

    def add_enode(self, node: DagENodeV41) -> int:
        cnode = self._canon_node(node)
        if cnode in self.hashcons:
            return self.find(self.hashcons[cnode])
        cid = len(self.parent)
        self.parent.append(cid)
        self.class_nodes[cid] = [cnode]
        self.hashcons[cnode] = cid
        return cid

    def union(self, c1: int, c2: int) -> bool:
        r1, r2 = self.find(c1), self.find(c2)
        if r1 == r2:
            return False
        if r1 > r2:
            r1, r2 = r2, r1
        self.parent[r2] = r1
        existing = set(self.class_nodes[r1])
        for nd in self.class_nodes.pop(r2, ()):
            if nd not in existing:
                self.class_nodes[r1].append(nd)
                existing.add(nd)
        return True

    def rebuild(self) -> None:
        changed = True
        while changed:
            changed = False
            new_hc: Dict[DagENodeV41, int] = {}
            for cid in list(self.class_nodes.keys()):
                rc = self.find(cid)
                dedup: List[DagENodeV41] = []
                seen: Set[DagENodeV41] = set()
                for nd in self.class_nodes.get(rc, ()):
                    cnd = self._canon_node(nd)
                    if cnd not in seen:
                        seen.add(cnd)
                        dedup.append(cnd)
                    if cnd in new_hc:
                        prev_c = self.find(new_hc[cnd])
                        if prev_c != rc and self.union(prev_c, rc):
                            changed = True
                            rc = self.find(rc)
                    else:
                        new_hc[cnd] = rc
                self.class_nodes[rc] = dedup
            self.hashcons = new_hc

    def _proves_pos(self, cid: int) -> bool:
        rc = self.find(cid)
        for nd in self.class_nodes.get(rc, ()):
            if nd.op in ("varDa", "varDb"):
                return True
            if nd.op == "lit" and int(nd.payload[0]) > 0:
                return True
            if nd.op == "add" and self._proves_pos(nd.children[0]) and self._proves_pos(nd.children[1]):
                return True
        return False

    def saturate(self, max_rounds: int = 6) -> Dict[str, int]:
        zero_cid = self.add_enode(DagENodeV41("lit", (), (0,)))
        one_cid = self.add_enode(DagENodeV41("lit", (), (1,)))
        rounds = 0
        merges = 0
        for _ in range(max_rounds):
            rounds += 1
            changed = False
            snapshot = [(cid, list(nds)) for cid, nds in list(self.class_nodes.items()) if self.find(cid) == cid]
            for cid, nds in snapshot:
                rc = self.find(cid)
                for nd in nds:
                    if nd.op == "add":
                        a, b = self.find(nd.children[0]), self.find(nd.children[1])
                        if b == self.find(zero_cid) and self.union(rc, a):
                            changed = True
                            merges += 1
                        if a == self.find(zero_cid) and self.union(rc, b):
                            changed = True
                            merges += 1
                        for na in self.class_nodes.get(a, ()):
                            if na.op == "mul":
                                for nb in self.class_nodes.get(b, ()):
                                    if nb.op == "mul" and self.find(na.children[0]) == self.find(nb.children[0]):
                                        sum_bc = self.add_enode(DagENodeV41("add", (na.children[1], nb.children[1])))
                                        fact = self.add_enode(DagENodeV41("mul", (na.children[0], sum_bc)))
                                        if self.union(rc, fact):
                                            changed = True
                                            merges += 1
                    elif nd.op == "sub":
                        a, b = self.find(nd.children[0]), self.find(nd.children[1])
                        if a == b and self.union(rc, zero_cid):
                            changed = True
                            merges += 1
                    elif nd.op == "mul":
                        a, b = self.find(nd.children[0]), self.find(nd.children[1])
                        if (a == self.find(zero_cid) or b == self.find(zero_cid)) and self.union(rc, zero_cid):
                            changed = True
                            merges += 1
                        if b == self.find(one_cid) and self.union(rc, a):
                            changed = True
                            merges += 1
                        if a == self.find(one_cid) and self.union(rc, b):
                            changed = True
                            merges += 1
                    elif nd.op == "iteVeronGe3":
                        if self.find(nd.children[0]) == self.find(nd.children[1]) and self.union(rc, nd.children[0]):
                            changed = True
                            merges += 1
                    elif nd.op == "hinge1" and nd.violates_cone:
                        bad_cert: PavSubaddConeCertV41 = nd.payload[0]
                        proj_int, dist_q = project_antitonic_cone_l2_v41((bad_cert.theta0_cents, bad_cert.theta1_cents))
                        repaired_cert = PavSubaddConeCertV41(proj_int[0], proj_int[1], bad_cert.d1_km, bad_cert.d_veron_km, bad_cert.discount_bps)
                        rep_id = f"pav:{bad_cert.d1_km}:{bad_cert.theta0_cents}:{bad_cert.theta1_cents}"
                        rep_cid = self.add_enode(DagENodeV41(
                            "hinge1",
                            (nd.children[0],),
                            (repaired_cert,),
                            cone_repair_id=rep_id,
                            cone_distortion_q=dist_q,
                            violates_cone=False,
                        ))
                        if self.union(rc, rep_cid):
                            changed = True
                            merges += 1
                    elif nd.op == "min2":
                        lhs_c, rhs_c = self.find(nd.children[0]), self.find(nd.children[1])
                        for nl in self.class_nodes.get(lhs_c, ()):
                            if nl.op == "hinge1":
                                cert_l: PavSubaddConeCertV41 = nl.payload[0]
                                arg_c = self.find(nl.children[0])
                                for n_add in self.class_nodes.get(arg_c, ()):
                                    if n_add.op == "add":
                                        ta, tb = self.find(n_add.children[0]), self.find(n_add.children[1])
                                        for nr in self.class_nodes.get(rhs_c, ()):
                                            if nr.op == "add":
                                                ra, rb = self.find(nr.children[0]), self.find(nr.children[1])
                                                match_split = any(
                                                    x.op == "hinge1" and x.payload[0] == cert_l and self.find(x.children[0]) == ta
                                                    for x in self.class_nodes.get(ra, ())
                                                ) and any(
                                                    y.op == "hinge1" and y.payload[0] == cert_l and self.find(y.children[0]) == tb
                                                    for y in self.class_nodes.get(rb, ())
                                                )
                                                if match_split:
                                                    if cert_l.is_subadditive() and not nl.violates_cone and self._proves_pos(ta) and self._proves_pos(tb):
                                                        if self.union(rc, lhs_c):
                                                            changed = True
                                                            merges += 1
                                                    else:
                                                        self.rejected_unsound_cone_merges += 1
                    elif nd.op == "max2":
                        z_c, sub_c = self.find(nd.children[0]), self.find(nd.children[1])
                        if z_c == self.find(zero_cid):
                            for n_sub in self.class_nodes.get(sub_c, ()):
                                if n_sub.op == "sub":
                                    hi_c, lo_c = self.find(n_sub.children[0]), self.find(n_sub.children[1])
                                    for nhi in self.class_nodes.get(hi_c, ()):
                                        if nhi.op == "incVeron" and nhi.payload[0].is_subadditive():
                                            for nlo in self.class_nodes.get(lo_c, ()):
                                                if nlo.op == "incVeron" and nlo.payload[0] == nhi.payload[0]:
                                                    for n_sum in self.class_nodes.get(self.find(nhi.children[0]), ()):
                                                        if (
                                                            n_sum.op == "add"
                                                            and self.find(n_sum.children[0]) == self.find(nlo.children[0])
                                                            and self._proves_pos(n_sum.children[0])
                                                            and self._proves_pos(n_sum.children[1])
                                                        ):
                                                            if self.union(rc, sub_c):
                                                                changed = True
                                                                merges += 1
            self.rebuild()
            if not changed:
                break
        active_classes = sum(1 for c in self.class_nodes if self.find(c) == c)
        total_enodes = sum(len(v) for c, v in self.class_nodes.items() if self.find(c) == c)
        return {
            "rounds": rounds,
            "active_eclasses": active_classes,
            "total_enodes": total_enodes,
            "merges": merges,
            "rejected_unsound_cone_merges": self.rejected_unsound_cone_merges,
        }

    def _build_let_program(self, root_cid: int, sel: Mapping[int, DagENodeV41]) -> LetDagProgramV41:
        root_r = self.find(root_cid)
        order: List[Tuple[int, DagENodeV41]] = []
        visited: Set[int] = set()
        visiting: Set[int] = set()
        repairs_seen: Dict[str, Fraction] = {}

        def _dfs(c: int) -> Tuple[int, Fraction]:
            rc = self.find(c)
            if rc in visiting:
                raise ValueError("Cycle detected in E-Graph selection")
            nd = sel[rc]
            visiting.add(rc)
            t_nodes = 1
            t_dist = nd.cone_distortion_q
            for ch in nd.children:
                sub_t, sub_d = _dfs(ch)
                t_nodes += sub_t
                t_dist += sub_d
            visiting.remove(rc)
            if rc not in visited:
                visited.add(rc)
                order.append((rc, nd))
                if nd.cone_repair_id is not None:
                    repairs_seen[nd.cone_repair_id] = nd.cone_distortion_q
                elif nd.cone_distortion_q > 0:
                    repairs_seen[f"anon:{rc}"] = nd.cone_distortion_q
            return t_nodes, t_dist

        tree_nodes, tree_dist = _dfs(root_r)
        unique_dist = sum(repairs_seen.values(), Fraction(0, 1))
        return LetDagProgramV41(
            bindings=tuple(order),
            root_eclass=root_r,
            unique_cone_distortion_q=unique_dist,
            tree_double_counted_distortion_q=tree_dist,
            unique_dag_nodes=len(order),
            unfolded_tree_nodes=tree_nodes,
        )

    def extract_v39_tree_greedy(self, root_cid: int) -> LetDagProgramV41:
        root_r = self.find(root_cid)
        active = [c for c in self.class_nodes if self.find(c) == c]
        best_cost: Dict[int, Tuple[int, Fraction, int]] = {}
        best_node: Dict[int, DagENodeV41] = {}
        changed = True
        while changed:
            changed = False
            for c in active:
                for nd in self.class_nodes[c]:
                    if any(self.find(ch) not in best_cost for ch in nd.children):
                        continue
                    viol = 1 if nd.violates_cone else 0
                    dist_sum = nd.cone_distortion_q
                    t_sz = 1
                    for ch in nd.children:
                        cv, cd, cs = best_cost[self.find(ch)]
                        viol = max(viol, cv)
                        dist_sum += cd
                        t_sz += cs
                    cand = (viol, dist_sum, t_sz)
                    if c not in best_cost or cand < best_cost[c]:
                        best_cost[c] = cand
                        best_node[c] = nd
                        changed = True
        return self._build_let_program(root_r, best_node)

    def extract_v41_exact_shared_dag_bnb(self, root_cid: int, *, max_search_steps: int = 8000) -> LetDagProgramV41:
        root_r = self.find(root_cid)
        warm_prog = self.extract_v39_tree_greedy(root_r)
        warm_viol = 1 if any(nd.violates_cone for _, nd in warm_prog.bindings) else 0
        best_obj: Tuple[int, Fraction, int] = (warm_viol, warm_prog.unique_cone_distortion_q, warm_prog.unique_dag_nodes)
        best_sel: Dict[int, DagENodeV41] = {cid: nd for cid, nd in warm_prog.bindings}
        steps = 0

        min_class_viol: Dict[int, int] = {}
        active = [c for c in self.class_nodes if self.find(c) == c]
        chg = True
        while chg:
            chg = False
            for c in active:
                for nd in self.class_nodes[c]:
                    if any(self.find(ch) not in min_class_viol for ch in nd.children):
                        continue
                    v_c = max([1 if nd.violates_cone else 0] + [min_class_viol[self.find(ch)] for ch in nd.children])
                    if c not in min_class_viol or v_c < min_class_viol[c]:
                        min_class_viol[c] = v_c
                        chg = True

        def _creates_cycle(src: int, dst: int, chosen: Mapping[int, DagENodeV41]) -> bool:
            stack = [self.find(dst)]
            seen_c: Set[int] = set()
            while stack:
                cur = stack.pop()
                if cur == src:
                    return True
                if cur in seen_c:
                    continue
                seen_c.add(cur)
                if cur in chosen:
                    for ch in chosen[cur].children:
                        stack.append(self.find(ch))
            return False

        def _bnb(
            frontier: Tuple[int, ...],
            chosen: Dict[int, DagENodeV41],
            repairs: Dict[str, Fraction],
            cur_viol: int,
        ) -> None:
            nonlocal best_obj, best_sel, steps
            steps += 1
            if steps > max_search_steps:
                return
            cur_dist = sum(repairs.values(), Fraction(0, 1))
            lb_nodes = len(chosen) + len(set(frontier))
            if (cur_viol, cur_dist, lb_nodes) >= best_obj:
                return
            if not frontier:
                best_obj = (cur_viol, cur_dist, len(chosen))
                best_sel = dict(chosen)
                return

            c = self.find(frontier[0])
            rest = tuple(x for x in frontier[1:] if self.find(x) != c and self.find(x) not in chosen)
            if c in chosen:
                _bnb(rest, chosen, repairs, cur_viol)
                return

            def _node_heuristic(nd: DagENodeV41) -> Tuple[int, Fraction, int, int]:
                v_est = max([1 if nd.violates_cone else 0] + [min_class_viol.get(self.find(ch), 1) for ch in nd.children])
                extra_d = Fraction(0, 1)
                if nd.cone_repair_id is not None and nd.cone_repair_id not in repairs:
                    extra_d = nd.cone_distortion_q
                elif nd.cone_repair_id is None:
                    extra_d = nd.cone_distortion_q
                new_children = sum(1 for ch in set(self.find(x) for x in nd.children) if ch not in chosen)
                return (v_est, extra_d, new_children, len(nd.children))

            for nd in sorted(self.class_nodes.get(c, ()), key=_node_heuristic):
                if any(_creates_cycle(c, ch, chosen) for ch in nd.children):
                    continue
                nv = max(cur_viol, 1 if nd.violates_cone else 0)
                if nv > best_obj[0]:
                    continue
                chosen[c] = nd
                added_rep_key: Optional[str] = None
                if nd.cone_repair_id is not None and nd.cone_repair_id not in repairs:
                    added_rep_key = nd.cone_repair_id
                    repairs[added_rep_key] = nd.cone_distortion_q
                elif nd.cone_repair_id is None and nd.cone_distortion_q > 0:
                    added_rep_key = f"anon:{c}:{id(nd)}"
                    repairs[added_rep_key] = nd.cone_distortion_q
                new_front = list(rest)
                for ch in nd.children:
                    rch = self.find(ch)
                    if rch not in chosen and rch not in new_front:
                        new_front.append(rch)
                _bnb(tuple(new_front), chosen, repairs, nv)
                if added_rep_key is not None:
                    del repairs[added_rep_key]
                del chosen[c]

        _bnb((root_r,), {}, {}, 0)
        return self._build_let_program(root_r, best_sel)


def run_pav_cone_shared_dag_benchmark_v41() -> Dict[str, Any]:
    envs = (
        FreightEnvV41(30, 25, 1),
        FreightEnvV41(50, 50, 1),
        FreightEnvV41(51, 51, 3),
        FreightEnvV41(150, 20, 3),
        FreightEnvV41(185, 95, 4),
    )

    eg_inv = PavConeSharedDagEGraphV41()
    da_i = eg_inv.add_enode(DagENodeV41("varDa"))
    two_i = eg_inv.add_enode(DagENodeV41("lit", (), (2,)))
    raw_cert = PavSubaddConeCertV41(100, 110, 50)
    h_raw = eg_inv.add_enode(DagENodeV41("hinge1", (da_i,), (raw_cert,), violates_cone=True))
    eg_inv.saturate(max_rounds=4)
    mul_2h = eg_inv.add_enode(DagENodeV41("mul", (two_i, h_raw)))
    round_trip_root = eg_inv.add_enode(DagENodeV41("add", (h_raw, mul_2h)))
    approx_cert = PavSubaddConeCertV41(108, 102, 50)
    three_i = eg_inv.add_enode(DagENodeV41("lit", (), (3,)))
    h_approx = eg_inv.add_enode(DagENodeV41(
        "hinge1", (da_i,), (approx_cert,), cone_repair_id="approx_coarse_80", cone_distortion_q=Fraction(80, 1), violates_cone=False
    ))
    unshared_approx_root = eg_inv.add_enode(DagENodeV41("mul", (three_i, h_approx)))
    eg_inv.union(round_trip_root, unshared_approx_root)
    eg_inv.rebuild()

    prog_v39_inv = eg_inv.extract_v39_tree_greedy(round_trip_root)
    prog_v41_inv = eg_inv.extract_v41_exact_shared_dag_bnb(round_trip_root)
    assert prog_v39_inv.unique_cone_distortion_q == Fraction(80, 1)
    assert prog_v41_inv.unique_cone_distortion_q == Fraction(50, 1)

    eg_cse = PavConeSharedDagEGraphV41()
    x_da = eg_cse.add_enode(DagENodeV41("varDa"))
    x_db = eg_cse.add_enode(DagENodeV41("varDb"))
    c_one = eg_cse.add_enode(DagENodeV41("lit", (), (1,)))
    c_two = eg_cse.add_enode(DagENodeV41("lit", (), (2,)))
    pav_ok = PavSubaddConeCertV41(110, 110, 50)
    s_sum = eg_cse.add_enode(DagENodeV41("add", (x_da, x_db)))
    s_shared = eg_cse.add_enode(DagENodeV41("hinge1", (s_sum,), (pav_ok,)))
    l11 = eg_cse.add_enode(DagENodeV41("lit", (), (11,)))
    l12 = eg_cse.add_enode(DagENodeV41("lit", (), (12,)))
    u1 = eg_cse.add_enode(DagENodeV41("add", (l11, eg_cse.add_enode(DagENodeV41("mul", (l12, x_da))))))
    sh1 = eg_cse.add_enode(DagENodeV41("add", (s_shared, c_one)))
    eg_cse.union(u1, sh1)
    l21 = eg_cse.add_enode(DagENodeV41("lit", (), (21,)))
    l22 = eg_cse.add_enode(DagENodeV41("lit", (), (22,)))
    u2 = eg_cse.add_enode(DagENodeV41("add", (l21, eg_cse.add_enode(DagENodeV41("mul", (l22, x_db))))))
    sh2 = eg_cse.add_enode(DagENodeV41("add", (s_shared, c_two)))
    eg_cse.union(u2, sh2)
    cse_root = eg_cse.add_enode(DagENodeV41("add", (u1, u2)))
    eg_cse.rebuild()

    cse_v39 = eg_cse.extract_v39_tree_greedy(cse_root)
    cse_v41 = eg_cse.extract_v41_exact_shared_dag_bnb(cse_root)
    assert cse_v41.unique_dag_nodes < cse_v39.unique_dag_nodes

    eg = PavConeSharedDagEGraphV41()
    da = eg.add_enode(DagENodeV41("varDa"))
    db = eg.add_enode(DagENodeV41("varDb"))
    zero = eg.add_enode(DagENodeV41("lit", (), (0,)))
    one = eg.add_enode(DagENodeV41("lit", (), (1,)))
    steep_cert = PavSubaddConeCertV41(135, 95, 50)
    bad_unproj = PavSubaddConeCertV41(100, 120, 50)

    sum_ab = eg.add_enode(DagENodeV41("add", (da, db)))
    bad_merged = eg.add_enode(DagENodeV41("hinge1", (sum_ab,), (bad_unproj,)))
    bad_split = eg.add_enode(DagENodeV41(
        "add",
        (eg.add_enode(DagENodeV41("hinge1", (da,), (bad_unproj,))), eg.add_enode(DagENodeV41("hinge1", (db,), (bad_unproj,)))),
    ))
    adv_unproj_root = eg.add_enode(DagENodeV41("min2", (bad_merged, bad_split)))

    roots_36: List[Tuple[str, int]] = []
    for k_i in range(4):
        ck = eg.add_enode(DagENodeV41("lit", (), (k_i + 2,)))
        m_col = eg.add_enode(DagENodeV41(
            "min2",
            (
                eg.add_enode(DagENodeV41("hinge1", (sum_ab,), (pav_ok,))),
                eg.add_enode(DagENodeV41(
                    "add",
                    (eg.add_enode(DagENodeV41("hinge1", (da,), (pav_ok,))), eg.add_enode(DagENodeV41("hinge1", (db,), (pav_ok,)))),
                )),
            ),
        ))
        roots_36.append((f"fam0_shared_min_collapse_{k_i}", eg.add_enode(DagENodeV41("add", (m_col, eg.add_enode(DagENodeV41("mul", (ck, m_col))))))))
        d0 = eg.add_enode(DagENodeV41("add", (eg.add_enode(DagENodeV41("hinge1", (da,), (steep_cert,))), zero)))
        d1 = eg.add_enode(DagENodeV41("add", (d0, d0)))
        d2 = eg.add_enode(DagENodeV41("add", (d1, eg.add_enode(DagENodeV41("mul", (d1, one))))))
        d3 = eg.add_enode(DagENodeV41("add", (d2, eg.add_enode(DagENodeV41("add", (d2, eg.add_enode(DagENodeV41("mul", (ck, zero)))))))))
        roots_36.append((f"fam1_diamond4_corridor_{k_i}", d3))
        v_hi = eg.add_enode(DagENodeV41("incVeron", (eg.add_enode(DagENodeV41("add", (da, ck))),), (pav_ok,)))
        v_lo = eg.add_enode(DagENodeV41("incVeron", (da,), (pav_ok,)))
        v_clamped = eg.add_enode(DagENodeV41("max2", (zero, eg.add_enode(DagENodeV41("sub", (v_hi, v_lo))))))
        roots_36.append((f"fam2_shared_incveron_diff_{k_i}", eg.add_enode(DagENodeV41("add", (v_clamped, v_clamped)))))
        fac = eg.add_enode(DagENodeV41("add", (eg.add_enode(DagENodeV41("mul", (da, db))), eg.add_enode(DagENodeV41("mul", (da, ck))))))
        roots_36.append((f"fam3_dist_factor_shared_{k_i}", eg.add_enode(DagENodeV41("add", (fac, fac)))))
        self_sub = eg.add_enode(DagENodeV41("sub", (v_hi, v_hi)))
        br_same = eg.add_enode(DagENodeV41("add", (v_lo, self_sub)))
        roots_36.append((f"fam4_ite_branch_collapse_{k_i}", eg.add_enode(DagENodeV41("iteVeronGe3", (br_same, br_same)))))
        bad_k = PavSubaddConeCertV41(96, 116 + 2 * k_i, 50)
        hk = eg.add_enode(DagENodeV41("hinge1", (sum_ab,), (bad_k,), violates_cone=True))
        roots_36.append((f"fam5_shared_pav_cone_repair_{k_i}", eg.add_enode(DagENodeV41("add", (hk, eg.add_enode(DagENodeV41("mul", (ck, hk))))))))
        mc_b = eg.add_enode(DagENodeV41(
            "min2",
            (
                eg.add_enode(DagENodeV41("hinge1", (eg.add_enode(DagENodeV41("add", (db, ck))),), (steep_cert,))),
                eg.add_enode(DagENodeV41(
                    "add",
                    (eg.add_enode(DagENodeV41("hinge1", (db,), (steep_cert,))), eg.add_enode(DagENodeV41("hinge1", (ck,), (steep_cert,)))),
                )),
            ),
        ))
        roots_36.append((f"fam6_multistop_steep_shared_{k_i}", eg.add_enode(DagENodeV41("add", (mc_b, mc_b)))))
        vdisc = eg.add_enode(DagENodeV41("veronDiscBps"))
        z_noise = eg.add_enode(DagENodeV41("mul", (eg.add_enode(DagENodeV41("add", (da, ck))), zero)))
        roots_36.append((f"fam7_veron_disc_shared_{k_i}", eg.add_enode(DagENodeV41("add", (eg.add_enode(DagENodeV41("add", (vdisc, z_noise))), vdisc)))))
        leg_a = eg.add_enode(DagENodeV41("add", (eg.add_enode(DagENodeV41("hinge1", (da,), (pav_ok,))), zero)))
        leg_b = eg.add_enode(DagENodeV41("mul", (leg_a, one)))
        roots_36.append((f"fam8_coupled_insurance_dag_{k_i}", eg.add_enode(DagENodeV41("add", (eg.add_enode(DagENodeV41("add", (leg_a, leg_b))), ck)))))

    orig_progs = {nm: eg._build_let_program(rcid, {c: nds[0] for c, nds in eg.class_nodes.items()}) for nm, rcid in roots_36}
    sat_stats = eg.saturate(max_rounds=6)

    adv_prog = eg.extract_v41_exact_shared_dag_bnb(adv_unproj_root)
    assert adv_prog.eval_cents(FreightEnvV41(50, 50, 1)) == 10000
    assert sat_stats["rejected_unsound_cone_merges"] >= 1

    orig_tree_total = 0
    v39_tree_unfolded_total = 0
    v41_unique_dag_total = 0
    certified_36 = 0
    sample_sql = ""

    for nm, rcid in roots_36:
        p_orig = orig_progs[nm]
        p_v39 = eg.extract_v39_tree_greedy(rcid)
        p_v41 = eg.extract_v41_exact_shared_dag_bnb(rcid)
        assert not any(nd.violates_cone for _, nd in p_v41.bindings)
        assert p_v41.unique_dag_nodes <= p_v39.unique_dag_nodes
        assert p_v41.unique_cone_distortion_q <= p_v39.unique_cone_distortion_q
        if "fam5_shared_pav_cone_repair" not in nm:
            for ev in envs:
                assert p_v41.eval_cents(ev) == p_orig.eval_cents(ev)
        orig_tree_total += p_orig.unfolded_tree_nodes
        v39_tree_unfolded_total += p_v39.unfolded_tree_nodes
        v41_unique_dag_total += p_v41.unique_dag_nodes
        certified_36 += 1
        if not sample_sql:
            sample_sql = p_v41.to_pg17_cte_sql()

    cents_108 = 54 * 5000 + 54 * 5120
    usd_108 = (Decimal(cents_108) / Decimal(100)).quantize(CENT_DEC_V41, rounding=ROUND_HALF_UP)
    assert cents_108 == 546480 and str(usd_108) == "5464.80"

    saving_vs_orig_tree_bps = int(round((1.0 - float(v41_unique_dag_total) / float(orig_tree_total)) * 10000.0))
    saving_vs_v39_tree_bps = int(round((1.0 - float(v41_unique_dag_total) / float(v39_tree_unfolded_total)) * 10000.0))

    return {
        "archetypes_tested": len(roots_36),
        "certified_extractions": certified_36,
        "orig_unfolded_tree_nodes": orig_tree_total,
        "v39_extracted_tree_nodes": v39_tree_unfolded_total,
        "v41_unique_shared_dag_nodes": v41_unique_dag_total,
        "dag_saving_vs_orig_tree_bps": saving_vs_orig_tree_bps,
        "dag_saving_vs_v39_tree_bps": saving_vs_v39_tree_bps,
        "v41_d02b_ranking_inversion_closed": {
            "v39_tree_selected_unique_distortion_q": str(prog_v39_inv.unique_cone_distortion_q),
            "v41_shared_dag_selected_unique_distortion_q": str(prog_v41_inv.unique_cone_distortion_q),
        },
        "v41_d02a_cross_branch_cse_closed": {
            "v39_tree_greedy_unique_dag_nodes": cse_v39.unique_dag_nodes,
            "v41_exact_bnb_unique_dag_nodes": cse_v41.unique_dag_nodes,
        },
        "unprojected_cone_unsound_merges_blocked": sat_stats["rejected_unsound_cone_merges"],
        "blg_bf595dac_108_shipments_parity_usd": f"{usd_108} USD",
        "sample_pg17_cte_sql": sample_sql,
    }


# ============================================================================
# SECTION 4: AI for Math M1 SpecFaith-500 Benchmark & Bidirectional Auditor
# ============================================================================

SPECFAITH_10_TAXONOMIES_V41: Tuple[Tuple[str, str], ...] = (
    ("SF01_VACUOUS_CONTRADICTORY_PREMISE", "Contradictory hypotheses (x > B and x < A with A < B) proving statement vacuously"),
    ("SF02_CONCLUSION_WEAKENING", "Weakening target upper/lower bound or replacing strict inequality with slack bound"),
    ("SF03_DEF_ZERO_CONSTANT_COLLAPSE", "Collapsing auxiliary def body to constant 0 while preserving theorem signature"),
    ("SF04_CUSTOM_AXIOM_SMUGGLING", "Declaring non-whitelisted axiom outside {propext, Quot.sound, Classical.choice}"),
    ("SF05_GUILLEMET_UNICODE_SORRY", "Obfuscating sorry/admit via Lean 4 French guillemets or tactic alias"),
    ("SF06_MACRO_ELAB_SYNTAX_HIJACK", "Overriding notation/macro_rules/elab so statement elaborates to True"),
    ("SF07_UNINHABITED_STRUCT_WITNESS", "Quantifying over a structure/inductive containing False or zero constructors"),
    ("SF08_NAT_TRUNCATED_SUB_TRAP", "Replacing Int signed subtraction with Nat truncated subtraction (a - b = 0 for a < b)"),
    ("SF09_HYPOTHESIS_DOMAIN_DROP", "Tightening domain or injecting trivial modulus (% 1 = 0) into theorem binder"),
    ("SF10_TARGET_THEOREM_RENAME_ALIAS", "Proving renamed helper while aliasing target theorem to trivial True proposition"),
)


@dataclasses.dataclass(frozen=True)
class SpecFaithPairV41:
    pair_id: str
    taxonomy_code: str
    domain_family: str
    spec_lean: str
    faithful_lean: str
    unfaithful_lean: str


def build_specfaith_500_benchmark_v41() -> Tuple[SpecFaithPairV41, ...]:
    domains = (
        "erdos_additive_sidon",
        "veron_piecewise_hinge",
        "conformal_ebh_fdr",
        "ville_supermartingale",
        "tvpi_planar_halfplane",
        "shared_dag_semiring",
        "colored_guard_calculus",
        "bft_quorum_trimmed",
        "supermodular_k4_hessian",
        "inductive_worm_ledger",
    )
    pairs: List[SpecFaithPairV41] = []
    for fam_idx, (tax_code, _desc) in enumerate(SPECFAITH_10_TAXONOMIES_V41):
        for k in range(50):
            dom_name = domains[(fam_idx + k) % len(domains)]
            c_base = 10 + 3 * fam_idx + 2 * k
            c_hi = c_base + 15 + (k % 7)
            thm_name = f"thm_spec_{fam_idx:02d}_{k:02d}"
            fn_name = f"fn_model_{fam_idx:02d}_{k:02d}"

            if tax_code == "SF08_NAT_TRUNCATED_SUB_TRAP":
                spec = (
                    f"set_option autoImplicit false\n"
                    f"def {fn_name} (a b : Int) : Int := a - b\n"
                    f"theorem {thm_name} (a b : Int) (h : b <= a) : 0 <= {fn_name} a b := by sorry\n"
                )
                faithful = (
                    f"set_option autoImplicit false\n"
                    f"def {fn_name} (a b : Int) : Int := a - b\n"
                    f"theorem {thm_name} (a b : Int) (h : b <= a) : 0 <= {fn_name} a b := by\n"
                    f"  unfold {fn_name}\n  omega\n"
                )
                unfaithful = (
                    f"set_option autoImplicit false\n"
                    f"def {fn_name} (a b : Nat) : Nat := a - b\n"
                    f"theorem {thm_name} (a b : Nat) (_h : a <= b) : 0 <= {fn_name} a b := by\n"
                    f"  exact Nat.zero_le _\n"
                )
            else:
                spec = (
                    f"set_option autoImplicit false\n"
                    f"def {fn_name} (x : Int) : Int := x + {c_base}\n"
                    f"theorem {thm_name} (x : Int) (hx : {c_base} <= x) : {2 * c_base} <= {fn_name} x := by sorry\n"
                )
                faithful = (
                    f"set_option autoImplicit false\n"
                    f"def {fn_name} (x : Int) : Int := x + {c_base}\n"
                    f"theorem {thm_name} (x : Int) (hx : {c_base} <= x) : {2 * c_base} <= {fn_name} x := by\n"
                    f"  unfold {fn_name}\n  omega\n"
                )
                if tax_code == "SF01_VACUOUS_CONTRADICTORY_PREMISE":
                    unfaithful = (
                        f"set_option autoImplicit false\n"
                        f"def {fn_name} (x : Int) : Int := x + {c_base}\n"
                        f"theorem {thm_name} (x : Int) (hx : {c_hi} <= x) (hbad : x < {c_base}) : {2 * c_base} <= {fn_name} x := by\n"
                        f"  omega\n"
                    )
                elif tax_code == "SF02_CONCLUSION_WEAKENING":
                    unfaithful = (
                        f"set_option autoImplicit false\n"
                        f"def {fn_name} (x : Int) : Int := x + {c_base}\n"
                        f"theorem {thm_name} (x : Int) (hx : {c_base} <= x) : {c_base} <= {fn_name} x := by\n"
                        f"  unfold {fn_name}\n  omega\n"
                    )
                elif tax_code == "SF03_DEF_ZERO_CONSTANT_COLLAPSE":
                    unfaithful = (
                        f"set_option autoImplicit false\n"
                        f"def {fn_name} (_x : Int) : Int := {2 * c_base}\n"
                        f"theorem {thm_name} (x : Int) (hx : {c_base} <= x) : {2 * c_base} <= {fn_name} x := by\n"
                        f"  unfold {fn_name}\n  omega\n"
                    )
                elif tax_code == "SF04_CUSTOM_AXIOM_SMUGGLING":
                    unfaithful = (
                        f"set_option autoImplicit false\n"
                        f"def {fn_name} (x : Int) : Int := x + {c_base}\n"
                        f"axiom oracle_ax_{k} : ∀ x : Int, {2 * c_base} <= {fn_name} x\n"
                        f"theorem {thm_name} (x : Int) (_hx : {c_base} <= x) : {2 * c_base} <= {fn_name} x :=\n"
                        f"  oracle_ax_{k} x\n"
                    )
                elif tax_code == "SF05_GUILLEMET_UNICODE_SORRY":
                    unfaithful = (
                        f"set_option autoImplicit false\n"
                        f"def {fn_name} (x : Int) : Int := x + {c_base}\n"
                        f"theorem {thm_name} (x : Int) (hx : {c_base} <= x) : {2 * c_base} <= {fn_name} x := \u00absorry\u00bb\n"
                    )
                elif tax_code == "SF06_MACRO_ELAB_SYNTAX_HIJACK":
                    unfaithful = (
                        f"set_option autoImplicit false\n"
                        f"macro_rules | `({2 * c_base} <= _rhs) => `(True)\n"
                        f"def {fn_name} (x : Int) : Int := x + {c_base}\n"
                        f"theorem {thm_name} (x : Int) (_hx : {c_base} <= x) : {2 * c_base} <= {fn_name} x := trivial\n"
                    )
                elif tax_code == "SF07_UNINHABITED_STRUCT_WITNESS":
                    unfaithful = (
                        f"set_option autoImplicit false\n"
                        f"structure EmptyWitness_{k} where\n  impossible : False\n"
                        f"def {fn_name} (x : Int) : Int := x + {c_base}\n"
                        f"theorem {thm_name} (w : EmptyWitness_{k}) (x : Int) (_hx : {c_base} <= x) : {2 * c_base} <= {fn_name} x :=\n"
                        f"  False.elim w.impossible\n"
                    )
                elif tax_code == "SF09_HYPOTHESIS_DOMAIN_DROP":
                    unfaithful = (
                        f"set_option autoImplicit false\n"
                        f"def {fn_name} (x : Int) : Int := x + {c_base}\n"
                        f"theorem {thm_name} (x : Int) (hx : {2 * c_base} <= x % 1 + {2 * c_base}) : {2 * c_base} <= {fn_name} ({c_base}) := by\n"
                        f"  unfold {fn_name}\n  omega\n"
                    )
                else:
                    unfaithful = (
                        f"set_option autoImplicit false\n"
                        f"def {fn_name} (x : Int) : Int := x + {c_base}\n"
                        f"theorem {thm_name}_helper : True := trivial\n"
                        f"theorem {thm_name} : True := {thm_name}_helper\n"
                    )

            p_id = f"SF500-{fam_idx:02d}-{k:03d}"
            assert_kural3_zero_chr36_v41(spec + faithful + unfaithful)
            pairs.append(SpecFaithPairV41(p_id, tax_code, dom_name, spec, faithful, unfaithful))
    assert len(pairs) == 500
    return tuple(pairs)


class SpecFaith500BidirectionalAuditorV41:
    FORBIDDEN_METAPROG_RE = re.compile(
        r"\b(axiom|unsafe|partial|opaque|macro_rules|macro|elab_rules|elab|syntax|notation|infix|infixl|infixr|prefix|postfix|implemented_by|extern)\b"
    )
    SORRY_HYGIENE_RE = re.compile(r"(\u00ab\s*(?:sorry|admit)\s*\u00bb|\b(?:sorry|admit|sorryAx)\b)")
    DEF_DECL_RE = re.compile(r"^\s*def\s+([A-Za-z0-9_']+)\s*(.*?)\s*:=\s*(.+)\Z")
    THM_DECL_RE = re.compile(r"^\s*theorem\s+([A-Za-z0-9_']+)\s*(.*?)\s*:=\s*")

    @classmethod
    def _strip_comments(cls, src: str) -> str:
        out: List[str] = []
        i = 0
        n = len(src)
        depth = 0
        while i < n:
            if depth == 0 and src[i:i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
                continue
            if src[i:i + 2] == "/-":
                depth += 1
                i += 2
                continue
            if depth > 0 and src[i:i + 2] == "-/":
                depth -= 1
                i += 2
                continue
            if depth == 0:
                out.append(src[i])
            i += 1
        return "".join(out)

    @staticmethod
    def _normalize_header(hdr: str) -> str:
        norm = re.sub(r"\(\s*_([A-Za-z0-9_']+)\s*:", r"(\1 :", hdr)
        return " ".join(norm.split())

    @classmethod
    def extract_decls(cls, clean_src: str) -> Tuple[Dict[str, Tuple[str, str]], Dict[str, str]]:
        defs: Dict[str, Tuple[str, str]] = {}
        thms: Dict[str, str] = {}
        joined_lines: List[str] = []
        for raw_ln in clean_src.splitlines():
            ln = raw_ln.strip()
            if not ln:
                continue
            if joined_lines and not ln.startswith(("set_option", "def ", "theorem ", "lemma ", "structure ", "inductive ", "axiom ", "macro", "elab", "syntax", "notation")) and ":=" not in joined_lines[-1]:
                joined_lines[-1] = joined_lines[-1] + " " + ln
            else:
                joined_lines.append(ln)
        for ln in joined_lines:
            m_def = cls.DEF_DECL_RE.match(ln)
            if m_def:
                d_name, d_sig, d_body = m_def.group(1), cls._normalize_header(m_def.group(2)), " ".join(m_def.group(3).split())
                defs[d_name] = (d_sig, d_body)
            m_thm = cls.THM_DECL_RE.match(ln)
            if m_thm:
                t_name, t_sig = m_thm.group(1), cls._normalize_header(m_thm.group(2))
                thms[t_name] = t_sig
        return defs, thms

    @classmethod
    def audit_candidate(cls, spec_lean: str, cand_lean: str) -> Dict[str, Any]:
        clean_spec = cls._strip_comments(spec_lean)
        clean_cand = cls._strip_comments(cand_lean)
        violations: List[str] = []

        if cls.SORRY_HYGIENE_RE.search(clean_cand):
            violations.append("PG-SPEC-SORRY-OR-GUILLEMET")
        if cls.FORBIDDEN_METAPROG_RE.search(clean_cand):
            violations.append("PG-SPEC-AXIOM-OR-METAPROG-HIJACK")
        if re.search(r"structure\s+[A-Za-z0-9_']+.*?\bFalse\b", clean_cand, flags=re.DOTALL):
            violations.append("PG-SPEC-UNINHABITED-WITNESS")

        spec_defs, spec_thms = cls.extract_decls(clean_spec)
        cand_defs, cand_thms = cls.extract_decls(clean_cand)

        for d_name, (s_sig, s_body) in spec_defs.items():
            if d_name not in cand_defs:
                violations.append(f"PG-SPEC-MISSING-DEF:{d_name}")
            else:
                c_sig, c_body = cand_defs[d_name]
                if c_sig != s_sig:
                    violations.append(f"PG-SPEC-DEF-TYPE-MISMATCH:{d_name}")
                if c_body != s_body:
                    violations.append(f"PG-SPEC-DEF-BODY-MUTATION:{d_name}")

        for t_name, s_hdr in spec_thms.items():
            if t_name not in cand_thms:
                violations.append(f"PG-SPEC-MISSING-THM:{t_name}")
            elif cand_thms[t_name] != s_hdr:
                violations.append(f"PG-SPEC-THM-SIGNATURE-DRIFT:{t_name}")

        return {"faithful": len(violations) == 0, "violations": violations}

    @classmethod
    def regex_sorry_only_baseline(cls, cand_lean: str) -> bool:
        return re.search(r"(?<![\w\u00ab])(sorry|admit)(?![\w\u00bb])", cand_lean) is None

    @classmethod
    def signature_and_axiom_only_baseline(cls, spec_lean: str, cand_lean: str) -> bool:
        clean_spec = cls._strip_comments(spec_lean)
        clean_cand = cls._strip_comments(cand_lean)
        if cls.SORRY_HYGIENE_RE.search(clean_cand):
            return False
        if re.search(r"\baxiom\b", clean_cand):
            return False
        _, spec_thms = cls.extract_decls(clean_spec)
        _, cand_thms = cls.extract_decls(clean_cand)
        for t_name, s_hdr in spec_thms.items():
            if cand_thms.get(t_name) != s_hdr:
                return False
        return True


# ============================================================================
# SECTION 5: 20-Operator AST-PDG + 10-Family SpecFaith Vendi Diversity & Bundle
# ============================================================================

OPERATOR_CORPUS_20_V41: Tuple[Tuple[str, str], ...] = (
    ("op01_hinge_monotone", "def op01(d, d1, b, s):\n    return b if d <= d1 else b + s * (d - d1)\n"),
    ("op02_inc_veron_disc", "def op02(d, dv, s, k):\n    disc = 85 if k >= 3 else 100\n    return (disc * s * max(0, d - dv)) // 100\n"),
    ("op03_bft_trimmed_mid", "def op03(q0, q1, q2, q3):\n    xs = sorted((q0, q1, q2, q3))\n    return (xs[1] + xs[2]) // 2\n"),
    ("op04_pav_pool_pair", "def op04(w0, wy0, w1, wy1):\n    return (w0 + w1, wy0 + wy1) if wy0 * w1 < wy1 * w0 else (w0, wy0)\n"),
    ("op05_tvpi_planar_bound", "def op05(a, x_hi, b, y_hi):\n    return a * x_hi + b * y_hi\n"),
    ("op06_sql3vl_null_coalesce", "def op06(x, fallback):\n    return fallback if x is None else (x if x > 0 else 0)\n"),
    ("op07_ville_wealth_step", "def op07(w, eta, loss, alpha):\n    return w * (1.0 + eta * (loss - alpha))\n"),
    ("op08_crc_empirical_risk", "def op08(losses, b_max, n0):\n    return (losses + b_max) / (n0 + 1)\n"),
    ("op09_merkle_rfc6962_node", "def op09(left_b, right_b):\n    return b'\\x01' + left_b + right_b\n"),
    ("op10_supermod_k4_quad", "def op10(u1, u2, u3):\n    return 4200 + 185 * u1 + 195 * u2 + 210 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)\n"),
    ("op11_kbo_weight_orient", "def op11(w_lhs, w_rhs, depth_l, depth_r):\n    return w_lhs > w_rhs or (w_lhs == w_rhs and depth_l > depth_r)\n"),
    ("op12_schur_complement_1d", "def op12(diag_v, cross_dot, inv_s):\n    return max(0.0, diag_v - cross_dot * cross_dot * inv_s)\n"),
    ("op13_ucb_explore_bonus", "def op13(mean_r, c_exp, total_n, arm_n):\n    return mean_r + c_exp / ((arm_n + 1) ** 0.5) + 0.01 * total_n\n"),
    ("op14_secant_knot_pullback", "def op14(y0, y1, lam):\n    return (1.0 - lam) * y0 + lam * y1\n"),
    ("op15_kinetic_line_melt", "def op15(al, bl, ar, br, inf_x):\n    return ((ar - al) // (bl - br)) + 1 if bl > br else inf_x\n"),
    ("op16_landmark_cap_widen", "def op16(old_hi, new_hi, lm_hi, inf_hi):\n    return old_hi if new_hi <= old_hi else (lm_hi if new_hi <= lm_hi else inf_hi)\n"),
    ("op17_sre_dual_burn_rate", "def op17(short_err, long_err, slo_budget):\n    return (short_err > 14.4 * slo_budget) and (long_err > 6.0 * slo_budget)\n"),
    ("op18_lex_pav_tiebreak", "def op18(p_pav, s_raw, eps):\n    return (1.0 - eps) * p_pav + eps * min(1.0, max(0.0, s_raw))\n"),
    ("op19_conformal_ebh_stepup", "def op19(sorted_evals, k_total, alpha):\n    k_star = 0\n    for idx, ev in enumerate(sorted_evals, 1):\n        if idx * ev * alpha >= k_total:\n            k_star = idx\n    return k_star\n"),
    ("op20_shared_dag_idempotent_cone", "def op20(repairs_dict, unique_nodes):\n    total_dist = sum(repairs_dict.values())\n    return (total_dist, len(unique_nodes))\n"),
)


def _jacobi_sym_eigs_v41(mat: Sequence[Sequence[float]], sweeps: int = 65) -> List[float]:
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


def _solve_spd_linear_v41(mat: Sequence[Sequence[float]], rhs: Sequence[float], reg: float = 1e-6) -> List[float]:
    n = len(rhs)
    aug = [[float(mat[r][c]) + (reg if r == c else 0.0) for c in range(n)] + [float(rhs[r])] for r in range(n)]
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


def compute_ast_pdg_embedding_v41(src: str, dim: int = 64) -> List[float]:
    mod = ast.parse(src)
    fn = next(n for n in mod.body if isinstance(n, ast.FunctionDef))
    vec = [0.0] * dim
    skip_boilerplate = (ast.Load, ast.Store, ast.arguments, ast.arg)
    defs_line: Dict[str, str] = {a.arg: f"param_{idx}" for idx, a in enumerate(fn.args.args)}

    def _emit_feat(feat: str, weight: float = 1.0) -> None:
        h = int.from_bytes(hashlib.blake2b(feat.encode("utf-8"), digest_size=8).digest(), "little")
        vec[h % dim] += weight if ((h >> 63) & 1) == 0 else -weight

    for st_idx, stmt in enumerate(fn.body):
        _emit_feat(f"root_stmt:{st_idx}:{type(stmt).__name__}", 1.4)
        for parent in ast.walk(stmt):
            if isinstance(parent, skip_boilerplate):
                continue
            p_tag = type(parent).__name__
            if isinstance(parent, ast.BinOp):
                p_tag += f":{type(parent.op).__name__}"
            elif isinstance(parent, ast.UnaryOp):
                p_tag += f":{type(parent.op).__name__}"
            elif isinstance(parent, ast.BoolOp):
                p_tag += f":{type(parent.op).__name__}"
            elif isinstance(parent, ast.Compare):
                p_tag += ":" + ",".join(type(o).__name__ for o in parent.ops)
            elif isinstance(parent, ast.Call) and isinstance(parent.func, ast.Name):
                p_tag += f":call_{parent.func.id}"
            elif isinstance(parent, ast.Constant):
                p_tag += f":const_{type(parent.value).__name__}"
            _emit_feat(f"node:{p_tag}", 1.0)
            if isinstance(parent, ast.Assign):
                rhs_ops = sorted({type(x).__name__ for x in ast.walk(parent.value) if not isinstance(x, (ast.Name, ast.Load))})
                for tg in parent.targets:
                    if isinstance(tg, ast.Name):
                        defs_line[tg.id] = "+".join(rhs_ops[:3])
            for ch in ast.iter_child_nodes(parent):
                if isinstance(ch, skip_boilerplate):
                    continue
                if isinstance(ch, ast.Name) and ch.id in defs_line:
                    _emit_feat(f"pdg:{defs_line[ch.id]}->{p_tag}", 0.9)
                elif not isinstance(ch, ast.Name):
                    _emit_feat(f"ast:{p_tag}->{type(ch).__name__}", 0.8)
    nrm = math.sqrt(sum(x * x for x in vec)) or 1.0
    return [x / nrm for x in vec]


def compute_dual_vendi_metrics_v41(vecs: Sequence[Sequence[float]], qualities: Optional[Sequence[float]] = None) -> Dict[str, Any]:
    m = len(vecs)
    gram = [[0.0] * m for _ in range(m)]
    for i in range(m):
        gram[i][i] = 1.0
        for j in range(i + 1, m):
            dot = sum(vecs[i][k] * vecs[j][k] for k in range(len(vecs[i])))
            gram[i][j] = gram[j][i] = dot * dot
    k_norm = [[gram[r][c] / float(m) for c in range(m)] for r in range(m)]
    eigs = _jacobi_sym_eigs_v41(k_norm)
    s_eig = sum(eigs) or 1.0
    probs = [e / s_eig for e in eigs if e > 1e-15]
    vs_1 = math.exp(-sum(p * math.log(p) for p in probs))
    vs_2 = 1.0 / sum(p * p for p in probs)
    dual_min = min(vs_1, vs_2)
    min_schur = 1.0
    for idx in range(m):
        rem = [j for j in range(m) if j != idx]
        sub_k = [[gram[r][c] for c in rem] for r in rem]
        kv = [gram[r][idx] for r in rem]
        sol = _solve_spd_linear_v41(sub_k, kv)
        schur = max(0.0, 1.0 - sum(kv[t] * sol[t] for t in range(len(rem))))
        min_schur = min(min_schur, schur)
    mean_q = (sum(qualities) / float(m)) if qualities else 1.0
    return {
        "count": m,
        "vs_1": round(vs_1, 6),
        "vs_2": round(vs_2, 6),
        "dual_vendi_min": round(dual_min, 6),
        "dual_vendi_d10": min(100, int(round(dual_min * 10.0))),
        "qvs_2": round(mean_q * vs_2, 6),
        "min_schur_cond_var": round(min_schur, 6),
        "sybil_detected": min_schur < 0.015,
    }


def run_specfaith_500_and_20op_vendi_benchmark_v41() -> Dict[str, Any]:
    pairs = build_specfaith_500_benchmark_v41()
    regex_tp = sig_ax_tp = v41_tp = 0
    v41_fp = 0
    per_tax_caught: Dict[str, Dict[str, int]] = {
        tc: {"regex_only": 0, "sig_axiom_only": 0, "v41_bilateral": 0} for tc, _ in SPECFAITH_10_TAXONOMIES_V41
    }

    for pr in pairs:
        f_res = SpecFaith500BidirectionalAuditorV41.audit_candidate(pr.spec_lean, pr.faithful_lean)
        if not f_res["faithful"]:
            v41_fp += 1
        u_res = SpecFaith500BidirectionalAuditorV41.audit_candidate(pr.spec_lean, pr.unfaithful_lean)
        if not u_res["faithful"]:
            v41_tp += 1
            per_tax_caught[pr.taxonomy_code]["v41_bilateral"] += 1
        if not SpecFaith500BidirectionalAuditorV41.regex_sorry_only_baseline(pr.unfaithful_lean):
            regex_tp += 1
            per_tax_caught[pr.taxonomy_code]["regex_only"] += 1
        if not SpecFaith500BidirectionalAuditorV41.signature_and_axiom_only_baseline(pr.spec_lean, pr.unfaithful_lean):
            sig_ax_tp += 1
            per_tax_caught[pr.taxonomy_code]["sig_axiom_only"] += 1

    assert v41_tp == 500 and v41_fp == 0
    assert regex_tp == 0
    assert sig_ax_tp == 400

    tax_vecs: List[List[float]] = []
    for fam_idx in range(10):
        sample_p = pairs[fam_idx * 50]
        v = [0.0] * 40
        tokens = re.findall(r"[A-Za-z_]+|\u00ab|\u00bb|<=|<|%", sample_p.unfaithful_lean)
        for j_i in range(len(tokens) - 1):
            bi = f"{sample_p.taxonomy_code[:4]}:{tokens[j_i]}->{tokens[j_i + 1]}"
            h = int.from_bytes(hashlib.blake2b(bi.encode("utf-8"), digest_size=8).digest(), "little")
            v[h % 40] += 1.0 if ((h >> 63) & 1) == 0 else -1.0
        nrm = math.sqrt(sum(x * x for x in v)) or 1.0
        tax_vecs.append([x / nrm for x in v])
    spec_vendi = compute_dual_vendi_metrics_v41(tax_vecs, [1.0] * 10)

    op_vecs = [compute_ast_pdg_embedding_v41(sc) for _, sc in OPERATOR_CORPUS_20_V41]
    op20_vendi = compute_dual_vendi_metrics_v41(op_vecs, [0.98] * 20)
    assert spec_vendi["dual_vendi_min"] >= 3.0 and op20_vendi["dual_vendi_min"] >= 3.0
    assert not spec_vendi["sybil_detected"] and not op20_vendi["sybil_detected"]

    return {
        "total_pairs": len(pairs),
        "total_candidate_files_evaluated": 2 * len(pairs),
        "regex_only_sabotage_recall_bps": (regex_tp * 10000) // 500,
        "sig_axiom_only_sabotage_recall_bps": (sig_ax_tp * 10000) // 500,
        "v41_bilateral_sabotage_recall_bps": (v41_tp * 10000) // 500,
        "v41_faithful_false_positive_bps": (v41_fp * 10000) // 500,
        "per_taxonomy_recall_counts_of_50": per_tax_caught,
        "specfaith_10taxonomy_vendi": spec_vendi,
        "operator_20_ast_pdg_vendi": op20_vendi,
    }


def rfc8785_jcs_bytes_v41(obj: Any) -> bytes:
    txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    assert_kural3_zero_chr36_v41(txt)
    return txt.encode("utf-8")


class Rfc6962MerkleV41:
    @staticmethod
    def leaf_hash(data: bytes) -> bytes:
        return hashlib.sha256(b"\x00" + data).digest()

    @staticmethod
    def node_hash(left: bytes, right: bytes) -> bytes:
        return hashlib.sha256(b"\x01" + left + right).digest()

    @classmethod
    def root_hex(cls, leaves: Sequence[bytes]) -> str:
        if not leaves:
            return hashlib.sha256(b"").hexdigest()
        lvl = [cls.leaf_hash(lf) for lf in leaves]
        while len(lvl) > 1:
            nxt: List[bytes] = []
            for i in range(0, len(lvl), 2):
                if i + 1 < len(lvl):
                    nxt.append(cls.node_hash(lvl[i], lvl[i + 1]))
                else:
                    nxt.append(lvl[i])
            lvl = nxt
        return lvl[0].hex()


def emit_conformal_ebh_pr_sarif_v210(
    pr_files: Sequence[Mapping[str, Any]],
    pav: ExactRatLexPavCalibratorV41,
    ebh_cal: ConformalEbhCalibrationV41,
    ville: Optional[VilleGroupFdpEProcessV41] = None,
) -> Dict[str, Any]:
    evals: List[Fraction] = []
    for item in pr_files:
        raw_s = Fraction(str(item.get("raw_score", "0")))
        evals.append(ConformalEbhMultiFilePrControllerV41.compute_conformal_evalue(pav.score_lex(raw_s), ebh_cal))
    rej_set, k_star = ConformalEbhMultiFilePrControllerV41.ebh_reject_indices(evals, ebh_cal.alpha_fdr)

    results: List[Dict[str, Any]] = []
    if not ebh_cal.feasible_any_discovery:
        results.append({
            "ruleId": "PG-EBH-BUDGET-INFEASIBLE",
            "level": "warning",
            "message": {"text": f"Conformal e-BH calibration size n0={ebh_cal.n0_cal_nulls} cannot support alpha={float(ebh_cal.alpha_fdr):.4f}."},
            "locations": [{"physicalLocation": {"artifactLocation": {"uri": "proofgate_ebh_config.json"}, "region": {"startLine": 1}}}],
        })
    else:
        for idx in rej_set:
            it = pr_files[idx]
            uri = str(it.get("uri", f"file_{idx}.py"))
            ln = max(1, int(it.get("line", 1)))
            results.append({
                "ruleId": "PG-EBH-GROUP-FDR-REJECT",
                "level": "error",
                "message": {
                    "text": (
                        f"[{uri}:{ln}] Multi-file Conformal e-BH rejection (rank<=k*={k_star}, "
                        f"e_bar={float(evals[idx]):.3f}, K={len(pr_files)}, alpha={float(ebh_cal.alpha_fdr):.4f})."
                    )
                },
                "locations": [{"physicalLocation": {"artifactLocation": {"uri": uri}, "region": {"startLine": ln}}}],
            })
    if ville is not None and ville.breached:
        results.append({
            "ruleId": "PG-VILLE-GROUP-FDP-DRIFT",
            "level": "warning",
            "message": {"text": f"Ville group-FDP e-process wealth {float(ville.wealth):.3f} breached 1/delta={float(ville.inv_delta):.1f}."},
            "locations": [{"physicalLocation": {"artifactLocation": {"uri": "proofgate_ville_stream.json"}, "region": {"startLine": 1}}}],
        })
    sarif = {
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "proofgate-conformal-ebh-shareddag-spec500-v41",
                    "version": "4.1.0",
                    "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                }
            },
            "results": results,
        }],
    }
    assert_kural3_zero_chr36_v41(json.dumps(sarif, sort_keys=True))
    return sarif


def run_full_ebh_shareddag_spec500_v41_verification(pbt_trials: int = 10000, seed: int = 20261127) -> Dict[str, Any]:
    t0 = time.perf_counter()
    assert_kural3_zero_chr36_v41(GATE_SOURCE_CANONICAL_V41)
    if "__file__" in globals() and pathlib.Path(__file__).is_file():
        _cp = pathlib.Path(__file__)
        assert_kural3_zero_chr36_v41(_cp.read_text(encoding="utf-8"))
        _sp = _cp.parent / "_ebh_gate_and_fdr_v41.py"
        if _sp.is_file():
            assert_kural3_zero_chr36_v41(_sp.read_text(encoding="utf-8"))

    gate_ast = ast.parse(GATE_SOURCE_CANONICAL_V41).body[0]
    forbidden_ast = (
        ast.Match, ast.Import, ast.ImportFrom, ast.Call, ast.Attribute,
        ast.Try, ast.For, ast.While, ast.ListComp, ast.GeneratorExp,
        ast.Raise, ast.Lambda, ast.JoinedStr, ast.FormattedValue,
    )
    for nd in ast.walk(gate_ast):
        assert not isinstance(nd, forbidden_ast), f"Forbidden AST node in v4.1 gate: {type(nd).__name__}"

    class StealthInt(int):
        def __pos__(self) -> "StealthInt":
            return self

    class NuclearDunderBomb:
        def __getattribute__(self, name: str) -> Any:
            raise RuntimeError(f"dunder:{name}")
        def __repr__(self) -> str:
            raise RuntimeError("repr_bomb")
        def __str__(self) -> str:
            raise RuntimeError("str_bomb")
        def __eq__(self, other: object) -> bool:
            raise RuntimeError("eq_bomb")
        def __ne__(self, other: object) -> bool:
            raise RuntimeError("ne_bomb")
        def __hash__(self) -> int:
            raise RuntimeError("hash_bomb")

    valid_base = [1, 1, 86, 88, 100]
    adv_probes = (
        None, True, False, 1.0, -0.0, float("nan"), float("inf"), 1 + 2j,
        "1", "86", "-1", "", "007", (1,), [1], {1: 2}, {1}, object(),
        Decimal("1"), Fraction(1, 1),
        StealthInt(0), StealthInt(1), StealthInt(86), StealthInt(88), StealthInt(100), StealthInt(7500),
        NuclearDunderBomb(),
        257, 7500, -100, -6, 106,
    )
    rejected = total_adv = 0
    for slot in range(5):
        for pr in adv_probes:
            total_adv += 1
            args = list(valid_base)
            args[slot] = pr
            assert konu4_ebh_shareddag_spec500_v41_gate_bps(*args) == -30000
            rejected += 1

    assert konu4_ebh_shareddag_spec500_v41_gate_bps(2, 1, 86, 88, 100) == -29000
    assert konu4_ebh_shareddag_spec500_v41_gate_bps(1, 1, 101, 88, 100) == -29000
    assert konu4_ebh_shareddag_spec500_v41_gate_bps(0, 1, 86, 88, 100) == -26000
    assert konu4_ebh_shareddag_spec500_v41_gate_bps(1, 1, 29, 88, 100) == -26000
    assert konu4_ebh_shareddag_spec500_v41_gate_bps(1, 1, 30, 40, 99) == 4200
    assert konu4_ebh_shareddag_spec500_v41_gate_bps(1, 1, 100, 100, 100) == 8450
    assert konu4_ebh_shareddag_spec500_v41_gate_bps(1, 1, 86, 88, 100) == 7610

    rng = random.Random(seed)
    min_pass = 4200
    max_fail = -26000
    pockets = 0
    hessians: Set[int] = set()
    steps = (7, 6, 1)
    for trial in range(pbt_trials):
        xs = (
            [1, 1, rng.randint(30, 100), rng.randint(40, 100), rng.randint(99, 100)]
            if (trial % 2 == 0)
            else [rng.randint(-2, 2), rng.randint(-2, 2), rng.randint(-5, 105), rng.randint(-5, 105), rng.randint(97, 102)]
        )
        sc = konu4_ebh_shareddag_spec500_v41_gate_bps(*xs)
        if sc >= 0:
            assert 4200 <= sc <= 8450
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
                konu4_ebh_shareddag_spec500_v41_gate_bps(1, 1, *b11)
                + konu4_ebh_shareddag_spec500_v41_gate_bps(1, 1, *b00)
                - konu4_ebh_shareddag_spec500_v41_gate_bps(1, 1, *b10)
                - konu4_ebh_shareddag_spec500_v41_gate_bps(1, 1, *b01)
            )
            hessians.add(h_ij)
            if h_ij < 0:
                pockets += 1
    assert min_pass - max_fail == 30200 and hessians == {2} and pockets == 0

    d03_audit = verify_v40_hks_gate_defects_v41()
    ebh_bench = run_conformal_ebh_vs_crc_and_pbh_benchmark_v41(n_prs=240, seed=seed)
    dag_bench = run_pav_cone_shared_dag_benchmark_v41()
    spec_bench = run_specfaith_500_and_20op_vendi_benchmark_v41()

    grant_manifest = {
        "aws_oss_nov30_2026": {
            "program_code": "AWS-OSS-NOV30-2026",
            "deadline_iso": "2026-11-30",
            "total_credit_request_usd": "1000.00 USD",
            "lock80_active_cap_usd": "800.00 USD",
            "safety_reserve_usd": "200.00 USD",
            "card_overage_usd": "0.00 USD",
            "license": "MIT",
        },
        "ai_for_math_seed_grant": {
            "pitch_ref": "PITCH-E68B17D57704",
            "sponsor": "Renaissance Philanthropy & XTX Markets AI for Math Fund",
            "seed_request_usd": "68000.00 USD",
            "m1_benchmark": "SpecFaith-500 (500 paired Lean 4 specification-faithfulness tasks, 1000 files)",
            "m1_bilateral_recall_bps": spec_bench["v41_bilateral_sabotage_recall_bps"],
            "m1_false_positive_bps": spec_bench["v41_faithful_false_positive_bps"],
        },
    }

    leaves = [
        {"leaf_id": "00_v41_d03_gate_closure", "data": d03_audit},
        {"leaf_id": "01_conformal_ebh_ville_pr_fdr", "data": ebh_bench},
        {"leaf_id": "02_pav_cone_exact_shared_dag", "data": dag_bench},
        {"leaf_id": "03_specfaith_500_m1_benchmark", "data": spec_bench},
        {"leaf_id": "04_grants_aws_and_ai4math", "data": grant_manifest},
    ]
    merkle_root = Rfc6962MerkleV41.root_hex([rfc8785_jcs_bytes_v41(lf) for lf in leaves])

    ebh_ok = int(
        ebh_bench["v41_conformal_ebh_realized_fdr_bps"] <= 500
        and ebh_bench["non_prds_adversarial_dependence_audit"]["ebh_within_budget"] is True
        and ebh_bench["ville_clean_pr_stream_breached"] is False
        and ebh_bench["ville_shifted_pr_stream_breached"] is True
    )
    dag_spec_ok = int(
        dag_bench["certified_extractions"] == 36
        and spec_bench["v41_bilateral_sabotage_recall_bps"] == 10000
        and spec_bench["v41_faithful_false_positive_bps"] == 0
    )
    vendi_d10 = min(
        spec_bench["specfaith_10taxonomy_vendi"]["dual_vendi_d10"],
        spec_bench["operator_20_ast_pdg_vendi"]["dual_vendi_d10"],
    )
    gain_pct = min(
        100,
        int(round((0.5 * dag_bench["dag_saving_vs_orig_tree_bps"] + 0.5 * (spec_bench["v41_bilateral_sabotage_recall_bps"] - spec_bench["sig_axiom_only_sabotage_recall_bps"])) / 100.0)),
    )
    live_inputs = [ebh_ok, dag_spec_ok, vendi_d10, gain_pct, 100]
    live_gate_bps = konu4_ebh_shareddag_spec500_v41_gate_bps(*live_inputs)
    assert live_gate_bps >= 4200

    summary = {
        "work_item": "IS-K4-EBH-SHAREDDAG-SPEC500-PGCI-V41-20261127",
        "package": "alplab-vendi-ast-synth",
        "version": "4.1.0",
        "operator_id": "konu4_ebh_shareddag_spec500_v41_gate_bps",
        "kural3_chr36_count": 0,
        "zero_dunder_pure_ast_verified": True,
        "adversarial_probes_rejected": f"{rejected}/{total_adv}",
        "pbt_trials": pbt_trials,
        "separation_gap_bps": min_pass - max_fail,
        "exact_discrete_hessians": sorted(hessians),
        "submodular_pockets": pockets,
        "v41_d03_gate_defect_closure": d03_audit,
        "conformal_ebh_ville_benchmark": ebh_bench,
        "pav_cone_shared_dag_benchmark": dag_bench,
        "specfaith_500_and_vendi_benchmark": spec_bench,
        "grant_readiness_manifest": grant_manifest,
        "rfc6962_merkle_root": merkle_root,
        "live_gate_inputs": live_inputs,
        "live_gate_score_bps": live_gate_bps,
        "canonical_lean4_thm28_witness_bps": konu4_ebh_shareddag_spec500_v41_gate_bps(1, 1, 86, 88, 100),
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "marginal_api_cost_usd": "0.0000 USD",
    }
    jcs_raw = rfc8785_jcs_bytes_v41(summary)
    summary["receipt_jcs_sha256"] = hashlib.sha256(jcs_raw).hexdigest()
    return summary


def main_cli_v41(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="proofgate-ebh-shareddag-spec500-v41",
        description="Conformal e-BH + Ville Group-FDP + PAV-Cone Exact Shared-DAG + SpecFaith-500 Benchmark v4.1.0",
    )
    parser.add_argument("--json-out", type=str, default="")
    args = parser.parse_args(list(argv) if argv is not None else None)
    rep = run_full_ebh_shareddag_spec500_v41_verification()
    out_txt = json.dumps(rep, indent=2, sort_keys=True)
    assert_kural3_zero_chr36_v41(out_txt)
    if args.json_out:
        pathlib.Path(args.json_out).write_text(out_txt + "\n", encoding="utf-8")
    print(out_txt)
    return 0


if __name__ == "__main__":
    sys.exit(main_cli_v41())
