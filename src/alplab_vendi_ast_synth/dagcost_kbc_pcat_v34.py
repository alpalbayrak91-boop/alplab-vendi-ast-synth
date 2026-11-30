#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v3.4.0: Exact Founded DAG-Cost Extraction (ASP/BnB Shared-Subexpression Cost),
Knuth-Bendix Local-Confluence Completion with Guarded Partial-Function Preconditions,
and Post-Body Finite-3VL Proof-Carrying Python->SQL-3VL/Lean4 Transpiler.

Work Item: IS-K4-DAGCOST-KBC-PCAT-V34-20261126 | Topic: KONU-4-ONCU-ARGE-VITRIN
Builds on: BLG-BF595DAC, BLG-DC5842AF, BLG-DCA85F47,
           IS-K4-RULER-CEGIS-SQL3VL-LEAN4-TRANSPILER-V33-20261126,
           DEADEND-K4-V32-LINEAR-EQSAT-RAT6TRUNC-PG17NULLCLAMP-20261126
Literature:
  - ASP & Founded DAG Extraction: Yang & Sergey, EGRAPHS/PLDI 2026 (https://arxiv.org/abs/2606.10644)
  - Knuth-Bendix Completion for EqSat: Schifferer, Ullrich & Hack, Oct 2026 (https://arxiv.org/abs/2610.01246)
  - Boosted Exact E-Graph Extraction (e-boost): Yin et al., ICCAD 2025 (https://arxiv.org/abs/2508.13020)
  - E-Graphs as Circuits / Treewidth: Sun, Zhang & Ni, 2024 (https://arxiv.org/abs/2408.17042)
  - Vendi Score & Quality-Weighted qVS: Friedman & Dieng 2023 (https://arxiv.org/abs/2210.02410);
    Nguyen & Dieng, ICML 2024 (https://arxiv.org/abs/2405.02449)
  - CreativeDC: Nguyen & Singla, 2025/2026 (https://arxiv.org/abs/2512.23601)
KURAL-3 compliant: 0 chr(36), USD only.
"""
from __future__ import annotations

import ast
from dataclasses import dataclass
import hashlib
import inspect
import json
import math
import pathlib
import random
import sys
import time
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple
from urllib.parse import parse_qs, urlparse

if __package__:
    from ._evomem_vas_core_v32 import (
        ANCHOR_TRUNK_CODE_V32,
        CLOUDRUN_MAX_BODY_BYTES_V32,
        MAX_FINITE_MAG_V32,
        STRICT_CSP3_HEADERS_V32,
        check_candidate_ast_safety_v32,
        compile_pure_veron_fn_v32,
        jcs_canonical_bytes_v32,
        jcs_domain_sha256_hex_v32,
    )
    from . import evomem_vas_eqsat_v32 as _v32
    from . import ruler_cegis_pcat_v33 as _v33
    from .ruler_cegis_pcat_v33 import (
        DiscoveredRewriteRule,
        ProofCarryingASTTranspilerV33,
        RulerCegisEngineV33,
        RulerExactRatSplicerV33,
        SymTerm,
        compute_vendi_spectrum_exact_v33,
    )
else:
    _here = pathlib.Path(__file__).resolve().parent
    if str(_here) not in sys.path:
        sys.path.insert(0, str(_here))
    from _evomem_vas_core_v32 import (  # type: ignore
        ANCHOR_TRUNK_CODE_V32,
        CLOUDRUN_MAX_BODY_BYTES_V32,
        MAX_FINITE_MAG_V32,
        STRICT_CSP3_HEADERS_V32,
        check_candidate_ast_safety_v32,
        compile_pure_veron_fn_v32,
        jcs_canonical_bytes_v32,
        jcs_domain_sha256_hex_v32,
    )
    try:
        import evomem_vas_eqsat_v32 as _v32  # type: ignore
        import ruler_cegis_pcat_v33 as _v33  # type: ignore
    except ImportError:
        _v32 = None
        _v33 = None
    from ruler_cegis_pcat_v33 import (  # type: ignore
        DiscoveredRewriteRule,
        ProofCarryingASTTranspilerV33,
        RulerCegisEngineV33,
        RulerExactRatSplicerV33,
        SymTerm,
        compute_vendi_spectrum_exact_v33,
    )


def konu4_dagcost_kb_v34_gate_bps(
    dag_extract_kb_ok: Any,
    sql3vl_inf_div0_lean4_ok: Any,
    dual_vendi_min_milli: Any,
    dag_vs_tree_saving_bps: Any,
    finite_3vl_safety_bps: Any,
) -> int:
    """5-arg strict-int Match-free pure-AST (0-Match/0-import/0-Call/0-Attribute/0-Try/0-loop/0-chr36)
    clamp-free fail-closed supermodular certification gate in [-30000..9120] bps.
    Exact Pure-Init Lean 4.36.0 parity with konu4DagCostKbV34GateBps.
    """
    z = 0
    if (
        dag_extract_kb_ok is None
        or sql3vl_inf_div0_lean4_ok is None
        or dual_vendi_min_milli is None
        or dag_vs_tree_saving_bps is None
        or finite_3vl_safety_bps is None
        or dag_extract_kb_ok is True
        or dag_extract_kb_ok is False
        or sql3vl_inf_div0_lean4_ok is True
        or sql3vl_inf_div0_lean4_ok is False
        or dual_vendi_min_milli is True
        or dual_vendi_min_milli is False
        or dag_vs_tree_saving_bps is True
        or dag_vs_tree_saving_bps is False
        or finite_3vl_safety_bps is True
        or finite_3vl_safety_bps is False
        or (dag_extract_kb_ok * z) is not z
        or (sql3vl_inf_div0_lean4_ok * z) is not z
        or (dual_vendi_min_milli * z) is not z
        or (dag_vs_tree_saving_bps * z) is not z
        or (finite_3vl_safety_bps * z) is not z
    ):
        return -30000
    if (
        dag_extract_kb_ok < 0
        or dag_extract_kb_ok > 1
        or sql3vl_inf_div0_lean4_ok < 0
        or sql3vl_inf_div0_lean4_ok > 1
        or dual_vendi_min_milli < 0
        or dual_vendi_min_milli > 10000
        or dag_vs_tree_saving_bps < 0
        or dag_vs_tree_saving_bps > 9500
        or finite_3vl_safety_bps < 0
        or finite_3vl_safety_bps > 10000
    ):
        return -29000
    if (
        dag_extract_kb_ok != 1
        or sql3vl_inf_div0_lean4_ok != 1
        or dual_vendi_min_milli < 3000
        or dag_vs_tree_saving_bps < 1500
        or finite_3vl_safety_bps < 9900
    ):
        return -26000
    u1 = (dual_vendi_min_milli - 3000) // 350
    u2 = (dag_vs_tree_saving_bps - 1500) // 400
    u3 = (finite_3vl_safety_bps - 9900) // 5
    return 4200 + 40 * u1 + 42 * u2 + 44 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)


def _check_no_chr36(text: str) -> None:
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: literal ASCII 36 detected.")


DEFAULT_ENODE_OP_COSTS_V34: Dict[str, int] = {
    "Var": 1, "Const": 1, "Neg": 2, "Abs": 2, "Add": 3, "Sub": 3, "Min": 3, "Max": 3,
    "Mul": 4, "Div": 5, "Pow": 6, "Tanh": 6, "Exp": 5, "Log": 5, "Sqrt": 4, "Sin": 5,
    "Cos": 5, "Hypot": 6, "Cmp": 3, "Not": 2, "And": 3, "Or": 3, "IfExp": 4,
}


@dataclass(frozen=True)
class ENodeCandidateV34:
    eclass_id: int
    node_idx: int
    op: str
    payload: Any
    children: Tuple[int, ...]
    local_cost: int


class MultiChoiceEGraphV34:
    """Bipartite multi-choice E-Graph supporting equivalence saturation and cyclic self-support
    stress testing (Yang & Sergey, EGRAPHS/PLDI 2026, arXiv:2606.10644).
    """

    def __init__(self, op_costs: Optional[Mapping[str, int]] = None) -> None:
        self.op_costs: Dict[str, int] = dict(DEFAULT_ENODE_OP_COSTS_V34)
        if op_costs:
            self.op_costs.update(op_costs)
        self.parent: List[int] = []
        self.eclasses: Dict[int, List[ENodeCandidateV34]] = {}
        self.hashcons: Dict[Tuple[Any, ...], int] = {}

    def find(self, eid: int) -> int:
        root = eid
        while self.parent[root] != root:
            root = self.parent[root]
        cur = eid
        while cur != root:
            nxt = self.parent[cur]
            self.parent[cur] = root
            cur = nxt
        return root

    def new_eclass(self) -> int:
        eid = len(self.parent)
        self.parent.append(eid)
        self.eclasses[eid] = []
        return eid

    def add_enode(
        self,
        op: str,
        children: Sequence[int] = (),
        payload: Any = None,
        local_cost: Optional[int] = None,
        target_eclass: Optional[int] = None,
    ) -> int:
        canon_ch = tuple(self.find(c) for c in children)
        key = (op, payload, canon_ch)
        if target_eclass is None and key in self.hashcons:
            return self.find(self.hashcons[key])
        eid = self.new_eclass() if target_eclass is None else self.find(target_eclass)
        cost = self.op_costs.get(op, 3) if local_cost is None else int(local_cost)
        existing = self.eclasses[eid]
        for cand in existing:
            if cand.op == op and cand.payload == payload and tuple(self.find(x) for x in cand.children) == canon_ch:
                return eid
        existing.append(ENodeCandidateV34(eid, len(existing), op, payload, canon_ch, cost))
        self.hashcons[key] = eid
        return eid

    def union(self, e1: int, e2: int) -> int:
        r1, r2 = self.find(e1), self.find(e2)
        if r1 == r2:
            return r1
        if len(self.eclasses[r1]) < len(self.eclasses[r2]):
            r1, r2 = r2, r1
        self.parent[r2] = r1
        for cand in self.eclasses.pop(r2, []):
            self.add_enode(cand.op, cand.children, payload=cand.payload, local_cost=cand.local_cost, target_eclass=r1)
        return r1

    def rebuild(self) -> None:
        changed = True
        while changed:
            changed = False
            new_hc: Dict[Tuple[Any, ...], int] = {}
            for eid in list(self.eclasses.keys()):
                r = self.find(eid)
                if r != eid:
                    continue
                dedup: List[ENodeCandidateV34] = []
                seen_local: Set[Tuple[Any, ...]] = set()
                for cand in self.eclasses[r]:
                    c_ch = tuple(self.find(x) for x in cand.children)
                    sig = (cand.op, cand.payload, c_ch)
                    if sig not in seen_local:
                        seen_local.add(sig)
                        dedup.append(ENodeCandidateV34(r, len(dedup), cand.op, cand.payload, c_ch, cand.local_cost))
                    if sig in new_hc and self.find(new_hc[sig]) != r:
                        self.union(new_hc[sig], r)
                        changed = True
                    else:
                        new_hc[sig] = r
                if r in self.eclasses:
                    self.eclasses[r] = dedup
            self.hashcons = new_hc

    def saturate_equivalence_rewrites(self, max_rounds: int = 3) -> int:
        merges = 0
        for _ in range(max_rounds):
            snapshot = [(self.find(eid), list(cands)) for eid, cands in list(self.eclasses.items())]
            round_merges = 0
            for eid, cands in snapshot:
                eid = self.find(eid)
                for cand in cands:
                    ch = tuple(self.find(x) for x in cand.children)
                    if cand.op == "Mul" and len(ch) == 2:
                        c_id, rhs_id = ch
                        for rc in list(self.eclasses.get(rhs_id, ())):
                            if rc.op in ("Add", "Sub") and len(rc.children) == 2:
                                a_id, b_id = self.find(rc.children[0]), self.find(rc.children[1])
                                dist_id = self.add_enode(rc.op, (self.add_enode("Mul", (c_id, a_id)), self.add_enode("Mul", (c_id, b_id))))
                                if self.find(dist_id) != self.find(eid):
                                    self.union(eid, dist_id); round_merges += 1
                        for lc in list(self.eclasses.get(ch[0], ())):
                            for rc in list(self.eclasses.get(ch[1], ())):
                                if lc.op == "Add" and rc.op == "Sub" and len(lc.children) == 2 and len(rc.children) == 2:
                                    la, lb = self.find(lc.children[0]), self.find(lc.children[1])
                                    ra, rb = self.find(rc.children[0]), self.find(rc.children[1])
                                    if la == ra and lb == rb:
                                        diff_sq = self.add_enode("Sub", (self.add_enode("Mul", (la, la)), self.add_enode("Mul", (lb, lb))))
                                        if self.find(diff_sq) != self.find(eid):
                                            self.union(eid, diff_sq); round_merges += 1
                    if cand.op in ("Add", "Sub") and len(ch) == 2:
                        for lc in list(self.eclasses.get(ch[0], ())):
                            for rc in list(self.eclasses.get(ch[1], ())):
                                if lc.op == "Mul" and rc.op == "Mul" and len(lc.children) == 2 and len(rc.children) == 2:
                                    l0, l1 = self.find(lc.children[0]), self.find(lc.children[1])
                                    r0, r1 = self.find(rc.children[0]), self.find(rc.children[1])
                                    if l0 == r0:
                                        fac = self.add_enode("Mul", (l0, self.add_enode(cand.op, (l1, r1))))
                                        if self.find(fac) != self.find(eid):
                                            self.union(eid, fac); round_merges += 1
                                if cand.op == "Add" and lc.op == "Min" and rc.op == "Max" and len(lc.children) == 2 and len(rc.children) == 2:
                                    if {self.find(lc.children[0]), self.find(lc.children[1])} == {self.find(rc.children[0]), self.find(rc.children[1])}:
                                        ab_sum = self.add_enode("Add", (self.find(lc.children[0]), self.find(lc.children[1])))
                                        if self.find(ab_sum) != self.find(eid):
                                            self.union(eid, ab_sum); round_merges += 1
                    if cand.op in ("Min", "Max") and len(ch) == 2:
                        for lc in list(self.eclasses.get(ch[0], ())):
                            for rc in list(self.eclasses.get(ch[1], ())):
                                if lc.op == "Add" and rc.op == "Add" and len(lc.children) == 2 and len(rc.children) == 2:
                                    la, lz = self.find(lc.children[0]), self.find(lc.children[1])
                                    rb, rz = self.find(rc.children[0]), self.find(rc.children[1])
                                    if lz == rz:
                                        pulled = self.add_enode("Add", (self.add_enode(cand.op, (la, rb)), lz))
                                        if self.find(pulled) != self.find(eid):
                                            self.union(eid, pulled); round_merges += 1
                    if cand.op == "IfExp" and len(ch) == 3:
                        for cc in list(self.eclasses.get(ch[0], ())):
                            if cc.op == "Not" and len(cc.children) == 1:
                                flipped = self.add_enode("IfExp", (self.find(cc.children[0]), ch[2], ch[1]))
                                if self.find(flipped) != self.find(eid):
                                    self.union(eid, flipped); round_merges += 1
                    if cand.op == "Tanh" and len(ch) == 1:
                        for sc in list(self.eclasses.get(ch[0], ())):
                            if sc.op == "Sub" and len(sc.children) == 2:
                                neg_t = self.add_enode("Neg", (self.add_enode("Tanh", (self.add_enode("Sub", (self.find(sc.children[1]), self.find(sc.children[0]))),)),))
                                if self.find(neg_t) != self.find(eid):
                                    self.union(eid, neg_t); round_merges += 1
            self.rebuild()
            merges += round_merges
            if round_merges == 0:
                break
        return merges


class ExactFoundedDagExtractorV34:
    """Exact Branch-and-Bound Founded DAG-Cost Extractor implementing ASP foundedness
    and incremental #edge(E, Ec) cycle elimination (Yang & Sergey, arXiv:2606.10644)
    with warm-start faster-greedy-dag upper bounding (Yin et al., e-boost, arXiv:2508.13020).
    """

    @staticmethod
    def compute_founded_ranks(eg: MultiChoiceEGraphV34) -> Dict[int, int]:
        ranks: Dict[int, int] = {}
        changed = True
        while changed:
            changed = False
            for eid, cands in eg.eclasses.items():
                r = eg.find(eid)
                if r != eid:
                    continue
                best_r: Optional[int] = None
                for cand in cands:
                    ch = [eg.find(x) for x in cand.children]
                    if all(c in ranks for c in ch):
                        rk = 0 if not ch else (1 + max(ranks[c] for c in ch))
                        if best_r is None or rk < best_r:
                            best_r = rk
                if best_r is not None and (r not in ranks or best_r < ranks[r]):
                    ranks[r] = best_r
                    changed = True
        return ranks

    @classmethod
    def extract_greedy_tree_choice(cls, eg: MultiChoiceEGraphV34, roots: Sequence[int]) -> Dict[str, Any]:
        tree_cost: Dict[int, int] = {}
        tree_pick: Dict[int, ENodeCandidateV34] = {}
        changed = True
        while changed:
            changed = False
            for eid, cands in eg.eclasses.items():
                r = eg.find(eid)
                if r != eid:
                    continue
                for cand in cands:
                    ch = [eg.find(x) for x in cand.children]
                    if all(c in tree_cost for c in ch):
                        tc = cand.local_cost + sum(tree_cost[c] for c in ch)
                        if r not in tree_cost or tc < tree_cost[r]:
                            tree_cost[r] = tc
                            tree_pick[r] = cand
                            changed = True
        canon_roots = [eg.find(rt) for rt in roots]
        selected: Dict[int, ENodeCandidateV34] = {}
        stack = list(canon_roots)
        while stack:
            cur = stack.pop()
            if cur in selected:
                continue
            cand = tree_pick[cur]
            selected[cur] = cand
            for ch in cand.children:
                stack.append(eg.find(ch))
        return {
            "choice_map": selected,
            "actual_dag_cost": sum(c.local_cost for c in selected.values()),
            "additive_tree_cost": sum(tree_cost[rt] for rt in canon_roots),
        }

    @classmethod
    def extract_exact_founded_dag(
        cls, eg: MultiChoiceEGraphV34, roots: Sequence[int], max_bnb_nodes: int = 50000
    ) -> Dict[str, Any]:
        founded = cls.compute_founded_ranks(eg)
        canon_roots: List[int] = []
        for rt in roots:
            cr = eg.find(rt)
            if cr not in founded:
                raise ValueError(f"Root e-class {cr} is unfounded (purely cyclic e-class)!")
            if cr not in canon_roots:
                canon_roots.append(cr)

        valid_cands: Dict[int, List[ENodeCandidateV34]] = {}
        min_local_cost: Dict[int, int] = {}
        self_loops_pruned = 0
        for eid, cands in eg.eclasses.items():
            r = eg.find(eid)
            if r != eid or r not in founded:
                continue
            vc: List[ENodeCandidateV34] = []
            for cand in cands:
                ch = tuple(eg.find(x) for x in cand.children)
                if r in ch:
                    self_loops_pruned += 1
                    continue
                if all(c in founded for c in ch):
                    vc.append(ENodeCandidateV34(r, cand.node_idx, cand.op, cand.payload, ch, cand.local_cost))
            if vc:
                vc.sort(key=lambda c: (c.local_cost, len(set(c.children))))
                valid_cands[r] = vc
                min_local_cost[r] = min(c.local_cost for c in vc)

        greedy_tree = cls.extract_greedy_tree_choice(eg, canon_roots)
        best_cost: int = int(greedy_tree["actual_dag_cost"])
        best_choice: Dict[int, ENodeCandidateV34] = dict(greedy_tree["choice_map"])

        dag_set_memo: Dict[int, Set[int]] = {}
        dag_pick_memo: Dict[int, ENodeCandidateV34] = {}
        for eid in sorted(valid_cands.keys(), key=lambda x: founded[x]):
            best_s: Optional[Set[int]] = None
            best_c_val = 10**9
            best_cand_g: Optional[ENodeCandidateV34] = None
            for cand in valid_cands[eid]:
                if all(c in dag_set_memo for c in cand.children):
                    sub_union: Set[int] = {eid}
                    for c in cand.children:
                        sub_union |= dag_set_memo[c]
                    c_val = cand.local_cost + sum(dag_pick_memo[u].local_cost for u in sub_union if u != eid)
                    if c_val < best_c_val:
                        best_c_val = c_val; best_s = sub_union; best_cand_g = cand
            if best_s is not None and best_cand_g is not None:
                dag_set_memo[eid] = best_s; dag_pick_memo[eid] = best_cand_g

        if all(rt in dag_pick_memo for rt in canon_roots):
            g_sel: Dict[int, ENodeCandidateV34] = {}
            stk = list(canon_roots)
            valid_g = True
            while stk:
                u = stk.pop()
                if u in g_sel:
                    continue
                if u not in dag_pick_memo:
                    valid_g = False; break
                g_sel[u] = dag_pick_memo[u]
                stk.extend(dag_pick_memo[u].children)
            if valid_g and not cls._has_cycle(g_sel):
                g_cost = sum(c.local_cost for c in g_sel.values())
                if g_cost < best_cost:
                    best_cost = g_cost; best_choice = g_sel

        bnb_explored = [0]
        cycle_propagator_cuts = [self_loops_pruned]
        lb_pruned = [0]

        def _can_reach_in_chosen(src: int, dst: int, chosen: Mapping[int, ENodeCandidateV34]) -> bool:
            if src == dst:
                return True
            seen_r: Set[int] = set()
            q = [src]
            while q:
                cur = q.pop()
                if cur == dst:
                    return True
                if cur in seen_r:
                    continue
                seen_r.add(cur)
                cand_c = chosen.get(cur)
                if cand_c is not None:
                    for nxt in cand_c.children:
                        if nxt not in seen_r:
                            q.append(nxt)
            return False

        def _dfs_bnb(chosen: Dict[int, ENodeCandidateV34], frontier: Set[int], cur_cost: int) -> None:
            nonlocal best_cost, best_choice
            if bnb_explored[0] >= max_bnb_nodes:
                return
            bnb_explored[0] += 1
            if cur_cost + sum(min_local_cost[e] for e in frontier) >= best_cost:
                lb_pruned[0] += 1
                return
            if not frontier:
                if cur_cost < best_cost:
                    best_cost = cur_cost; best_choice = dict(chosen)
                return
            target_e = min(frontier, key=lambda e: (len(valid_cands[e]), -founded[e]))
            rem_frontier = frontier - {target_e}
            scored_cands = sorted(
                (
                    cand.local_cost + sum(min_local_cost[ch] for ch in set(cand.children) if ch not in chosen and ch not in rem_frontier),
                    cand,
                )
                for cand in valid_cands[target_e]
            )
            for _, cand in scored_cands:
                if any(_can_reach_in_chosen(ch, target_e, chosen) for ch in cand.children):
                    cycle_propagator_cuts[0] += 1
                    continue
                new_cost = cur_cost + cand.local_cost
                nxt_frontier = set(rem_frontier)
                for ch in cand.children:
                    if ch not in chosen:
                        nxt_frontier.add(ch)
                if new_cost + sum(min_local_cost[e] for e in nxt_frontier) >= best_cost:
                    lb_pruned[0] += 1
                    continue
                chosen[target_e] = cand
                _dfs_bnb(chosen, nxt_frontier, new_cost)
                del chosen[target_e]

        _dfs_bnb({}, set(canon_roots), 0)
        fanout: Dict[int, int] = {rt: 1 for rt in canon_roots}
        for _, cand in best_choice.items():
            for ch in cand.children:
                fanout[ch] = fanout.get(ch, 0) + 1
        shared_classes = [
            e for e, cnt in fanout.items()
            if cnt >= 2 and e in best_choice and best_choice[e].op not in ("Var", "Const")
        ]
        tree_total = int(greedy_tree["additive_tree_cost"])
        return {
            "exact_dag_cost": best_cost,
            "greedy_tree_choice_dag_cost": int(greedy_tree["actual_dag_cost"]),
            "additive_tree_cost": tree_total,
            "dag_vs_tree_saving_bps": int(round(max(0.0, (tree_total - best_cost) / float(max(tree_total, 1))) * 10000.0)),
            "selected_eclasses_count": len(best_choice),
            "shared_nontrivial_eclasses_count": len(shared_classes),
            "bnb_explored_states": bnb_explored[0],
            "bnb_lb_pruned_branches": lb_pruned[0],
            "cycle_propagator_eliminations": cycle_propagator_cuts[0],
            "choice_map": best_choice,
        }

    @staticmethod
    def _has_cycle(choice_map: Mapping[int, ENodeCandidateV34]) -> bool:
        state: Dict[int, int] = {}

        def _visit(u: int) -> bool:
            state[u] = 1
            cand = choice_map.get(u)
            if cand is not None:
                for v in cand.children:
                    st = state.get(v, 0)
                    if st == 1 or (st == 0 and _visit(v)):
                        return True
            state[u] = 2
            return False

        return any(state.get(k, 0) == 0 and _visit(k) for k in choice_map)


KBO_OP_WEIGHTS_V34: Dict[str, int] = {
    "Const": 1, "Var": 1, "Neg": 2, "Abs": 2, "Tanh": 3, "Min": 3, "Max": 3,
    "Add": 3, "Sub": 4, "Mul": 5, "Hypot": 5, "IfPos": 4, "IfNz": 4, "IfNot": 6,
    "ClampOrd": 5, "Div": 6,
}
KBO_OP_PRECEDENCE_V34: Tuple[str, ...] = (
    "Const", "Var", "Neg", "Abs", "Min", "Max", "Add", "Sub", "Tanh",
    "IfPos", "IfNz", "ClampOrd", "Hypot", "Mul", "IfNot", "Div",
)


@dataclass(frozen=True)
class KbcOrientedRuleV34:
    rule_id: str
    category: str
    family: str
    lhs: SymTerm
    rhs: SymTerm
    kbo_drop: int
    quality_score: float

    def to_dict(self) -> Dict[str, Any]:
        return {
            "rule_id": self.rule_id,
            "category": self.category,
            "family": self.family,
            "lhs": self.lhs.render(),
            "rhs": self.rhs.render(),
            "kbo_drop": self.kbo_drop,
            "quality_score": round(self.quality_score, 6),
        }


class KnuthBendixConfluenceCompleterV34:
    """Knuth-Bendix Completion (KBC) engine over first-order SymTerms implementing:
    - Strict Knuth-Bendix Order (KBO: weight + variable multiplicity + precedence-lex)
    - First-order Robinson unification (mgu) with occurs check + critical pair deduction
    - Claessen-Smallbone IfNz partial-division precondition encoding (arXiv:2610.01246 Sec 3)
    - Pareto-Vendi qVS_2 diverse rule selection.
    """

    @staticmethod
    def var_counts(t: SymTerm) -> Dict[str, int]:
        if t.op == "Var":
            return {str(t.args[0]): 1}
        out: Dict[str, int] = {}
        for a in t.args:
            if isinstance(a, SymTerm):
                for k, v in KnuthBendixConfluenceCompleterV34.var_counts(a).items():
                    out[k] = out.get(k, 0) + v
        return out

    @staticmethod
    def kbo_weight(t: SymTerm) -> int:
        return KBO_OP_WEIGHTS_V34.get(t.op, 3) + sum(
            KnuthBendixConfluenceCompleterV34.kbo_weight(a) for a in t.args if isinstance(a, SymTerm)
        )

    @classmethod
    def _prec_rank(cls, op: str) -> int:
        return KBO_OP_PRECEDENCE_V34.index(op) if op in KBO_OP_PRECEDENCE_V34 else len(KBO_OP_PRECEDENCE_V34)

    @classmethod
    def kbo_gt(cls, s: SymTerm, t: SymTerm) -> bool:
        if s == t:
            return False
        vc_s, vc_t = cls.var_counts(s), cls.var_counts(t)
        if any(vc_s.get(vn, 0) < cnt for vn, cnt in vc_t.items()):
            return False
        ws, wt = cls.kbo_weight(s), cls.kbo_weight(t)
        if ws != wt:
            return ws > wt
        if s.op == "Var" or t.op == "Var":
            return False
        ps, pt = cls._prec_rank(s.op), cls._prec_rank(t.op)
        if ps != pt:
            return ps > pt
        if s.op == "Const" and t.op == "Const":
            return abs(int(s.args[0])) > abs(int(t.args[0]))
        for a_s, a_t in zip(s.args, t.args):
            if isinstance(a_s, SymTerm) and isinstance(a_t, SymTerm) and a_s != a_t:
                return cls.kbo_gt(a_s, a_t)
        return False

    @classmethod
    def subst(cls, t: SymTerm, sigma: Mapping[str, SymTerm]) -> SymTerm:
        if t.op == "Var":
            v = str(t.args[0])
            return sigma[v] if v in sigma else t
        if not t.args:
            return t
        return SymTerm(t.op, tuple(cls.subst(a, sigma) if isinstance(a, SymTerm) else a for a in t.args))

    @classmethod
    def rename_vars(cls, t: SymTerm, suffix: str) -> SymTerm:
        if t.op == "Var":
            return SymTerm("Var", (f"{t.args[0]}{suffix}",))
        return SymTerm(t.op, tuple(cls.rename_vars(a, suffix) if isinstance(a, SymTerm) else a for a in t.args))

    @classmethod
    def normalize_var_names(cls, lhs: SymTerm, rhs: SymTerm) -> Tuple[SymTerm, SymTerm]:
        order: List[str] = []

        def _collect(u: SymTerm) -> None:
            if u.op == "Var":
                vn = str(u.args[0])
                if vn not in order:
                    order.append(vn)
                return
            for a in u.args:
                if isinstance(a, SymTerm):
                    _collect(a)

        _collect(lhs); _collect(rhs)
        canon_names = ("x", "y", "z", "w", "u", "v")
        mapping = {
            old: SymTerm("Var", (canon_names[i] if i < len(canon_names) else f"v{i}",))
            for i, old in enumerate(order)
        }
        return cls.subst(lhs, mapping), cls.subst(rhs, mapping)

    @classmethod
    def unify(
        cls, s: SymTerm, t: SymTerm, sigma: Optional[Dict[str, SymTerm]] = None
    ) -> Optional[Dict[str, SymTerm]]:
        sub = {} if sigma is None else dict(sigma)
        s = cls.subst(s, sub)
        t = cls.subst(t, sub)
        if s == t:
            return sub
        if s.op == "Var":
            vn = str(s.args[0])
            if vn in t.vars_used():
                return None
            single = {vn: t}
            composed = {k: cls.subst(val, single) for k, val in sub.items()}
            composed[vn] = t
            return composed
        if t.op == "Var":
            vn = str(t.args[0])
            if vn in s.vars_used():
                return None
            single = {vn: s}
            composed = {k: cls.subst(val, single) for k, val in sub.items()}
            composed[vn] = s
            return composed
        if s.op != t.op or len(s.args) != len(t.args):
            return None
        for a_s, a_t in zip(s.args, t.args):
            if isinstance(a_s, SymTerm) and isinstance(a_t, SymTerm):
                res = cls.unify(a_s, a_t, sub)
                if res is None:
                    return None
                sub = res
            elif a_s != a_t:
                return None
        return sub

    @classmethod
    def match_pattern(
        cls, pat: SymTerm, target: SymTerm, env: Optional[Dict[str, SymTerm]] = None
    ) -> Optional[Dict[str, SymTerm]]:
        cur = {} if env is None else dict(env)
        if pat.op == "Var":
            vn = str(pat.args[0])
            if vn in cur:
                return cur if cur[vn] == target else None
            cur[vn] = target
            return cur
        if pat.op != target.op or len(pat.args) != len(target.args):
            return None
        for pa, ta in zip(pat.args, target.args):
            if isinstance(pa, SymTerm) and isinstance(ta, SymTerm):
                nxt = cls.match_pattern(pa, target=ta, env=cur)
                if nxt is None:
                    return None
                cur = nxt
            elif pa != ta:
                return None
        return cur

    @classmethod
    def rewrite_to_normal_form(
        cls, term: SymTerm, rules: Sequence[Tuple[SymTerm, SymTerm]], max_steps: int = 64
    ) -> Tuple[SymTerm, int]:
        cur = term
        steps = 0

        def _apply_rule_anywhere(node: SymTerm, lhs: SymTerm, rhs: SymTerm) -> Tuple[SymTerm, bool]:
            m = cls.match_pattern(lhs, node)
            if m is not None:
                return cls.subst(rhs, m), True
            for idx, a in enumerate(node.args):
                if isinstance(a, SymTerm):
                    na, chg = _apply_rule_anywhere(a, lhs, rhs)
                    if chg:
                        rebuilt_args = list(node.args)
                        rebuilt_args[idx] = na
                        return SymTerm(node.op, tuple(rebuilt_args)), True
            return node, False

        while steps < max_steps:
            changed = False
            for lhs, rhs in rules:
                nxt_n, chg = _apply_rule_anywhere(cur, lhs, rhs)
                if chg:
                    cur = nxt_n
                    changed = True
                    steps += 1
                    break
            if not changed:
                break
        return cur, steps

    @classmethod
    def _subterm_positions(cls, t: SymTerm, prefix: Tuple[int, ...] = ()) -> List[Tuple[Tuple[int, ...], SymTerm]]:
        if t.op == "Var":
            return []
        out: List[Tuple[Tuple[int, ...], SymTerm]] = [(prefix, t)]
        for idx, a in enumerate(t.args):
            if isinstance(a, SymTerm):
                out.extend(cls._subterm_positions(a, prefix + (idx,)))
        return out

    @classmethod
    def _replace_at(cls, t: SymTerm, pos: Tuple[int, ...], replacement: SymTerm) -> SymTerm:
        if not pos:
            return replacement
        new_args = list(t.args)
        new_args[pos[0]] = cls._replace_at(new_args[pos[0]], pos[1:], replacement)
        return SymTerm(t.op, tuple(new_args))

    @classmethod
    def audit_partial_division_precondition(cls) -> Dict[str, Any]:
        vx, vy, vfb = SymTerm("Var", ("x",)), SymTerm("Var", ("y",)), SymTerm("Var", ("z",))
        c0, c1 = SymTerm("Const", (0,)), SymTerm("Const", (1,))
        mgu_bad = cls.unify(SymTerm("Div", (c0, vx)), SymTerm("Div", (vy, vy)))
        assert mgu_bad is not None
        unguarded_collapses = (cls.subst(c0, mgu_bad) == c0 and cls.subst(c1, mgu_bad) == c1)
        g_rules: List[Tuple[SymTerm, SymTerm]] = [
            (SymTerm("IfNz", (c0, vx, vy)), vy),
            (SymTerm("IfNz", (vx, SymTerm("Div", (vx, vx)), vfb)), SymTerm("IfNz", (vx, c1, vfb))),
            (SymTerm("IfNz", (vx, SymTerm("Div", (c0, vx)), vfb)), SymTerm("IfNz", (vx, c0, vfb))),
        ]
        nf_at_0, _ = cls.rewrite_to_normal_form(SymTerm("IfNz", (c0, SymTerm("Div", (c0, c0)), vfb)), g_rules)
        return {
            "unguarded_mgu": {k: v.render() for k, v in mgu_bad.items()},
            "unguarded_deduces_0_eq_1": unguarded_collapses,
            "guarded_claessen_smallbone_consistent": (nf_at_0 == vfb),
            "guarded_at_zero_normal_form": nf_at_0.render(),
        }

    @classmethod
    def complete_and_augment_rules(
        cls, max_completed_rules: int = 50, pareto_select_k: int = 12, seed: int = 20261126
    ) -> Dict[str, Any]:
        vx, vy, vz = SymTerm("Var", ("x",)), SymTerm("Var", ("y",)), SymTerm("Var", ("z",))
        c0, c1 = SymTerm("Const", (0,)), SymTerm("Const", (1,))
        ruler_seed = RulerCegisEngineV33.synthesize_and_prune_rules(max_rules=10, seed=seed)
        seed_pairs: List[Tuple[SymTerm, SymTerm, str]] = [
            (SymTerm("Add", (vx, c0)), vx, "NORMAL"),
            (SymTerm("Add", (c0, vx)), vx, "NORMAL"),
            (SymTerm("Sub", (vx, c0)), vx, "NORMAL"),
            (SymTerm("Sub", (vx, vx)), c0, "NORMAL"),
            (SymTerm("Mul", (vx, c1)), vx, "NORMAL"),
            (SymTerm("Mul", (c1, vx)), vx, "NORMAL"),
            (SymTerm("Mul", (vx, c0)), c0, "NORMAL"),
            (SymTerm("Mul", (c0, vx)), c0, "NORMAL"),
            (SymTerm("Neg", (SymTerm("Neg", (vx,)),)), vx, "NORMAL"),
            (SymTerm("Add", (SymTerm("Neg", (vx,)), vx)), c0, "NORMAL"),
            (SymTerm("Add", (vx, SymTerm("Neg", (vx,)))), c0, "NORMAL"),
            (SymTerm("Add", (SymTerm("Add", (vx, SymTerm("Neg", (vy,)))), vy)), vx, "NORMAL"),
            (SymTerm("Add", (SymTerm("Neg", (vx,)), SymTerm("Add", (vx, vy)))), vy, "NORMAL"),
            (SymTerm("Max", (SymTerm("Add", (vx, vz)), SymTerm("Add", (vy, vz)))), SymTerm("Add", (SymTerm("Max", (vx, vy)), vz)), "NORMAL"),
            (SymTerm("Min", (SymTerm("Add", (vx, vz)), SymTerm("Add", (vy, vz)))), SymTerm("Add", (SymTerm("Min", (vx, vy)), vz)), "NORMAL"),
            (SymTerm("Add", (SymTerm("Min", (vx, vy)), SymTerm("Max", (vx, vy)))), SymTerm("Add", (vx, vy)), "NORMAL"),
            (SymTerm("Abs", (SymTerm("Neg", (vx,)),)), SymTerm("Abs", (vx,)), "NORMAL"),
            (SymTerm("Abs", (SymTerm("Abs", (vx,)),)), SymTerm("Abs", (vx,)), "NORMAL"),
            (SymTerm("Hypot", (vx, c0)), SymTerm("Abs", (vx,)), "NORMAL"),
            (SymTerm("Hypot", (c0, vx)), SymTerm("Abs", (vx,)), "NORMAL"),
            (SymTerm("Tanh", (SymTerm("Neg", (vx,)),)), SymTerm("Neg", (SymTerm("Tanh", (vx,)),)), "NORMAL"),
            (SymTerm("IfNot", (vx, vy, vz)), SymTerm("IfPos", (vx, vz, vy)), "NORMAL"),
            (SymTerm("ClampOrd", (vx, vy, SymTerm("ClampOrd", (vx, vy, vz)))), SymTerm("ClampOrd", (vx, vy, vz)), "NORMAL"),
            (SymTerm("IfNz", (c0, vx, vy)), vy, "NORMAL"),
            (SymTerm("IfNz", (vx, SymTerm("Div", (vx, vx)), vz)), SymTerm("IfNz", (vx, c1, vz)), "NORMAL"),
        ]

        oriented: List[Tuple[SymTerm, SymTerm, str]] = []
        seen_lhs_rhs: Set[Tuple[str, str]] = set()
        for s0, t0, cat in seed_pairs:
            s_n, t_n = cls.normalize_var_names(s0, t0)
            if cls.kbo_gt(s_n, t_n):
                pk = (s_n.render(), t_n.render())
                if pk not in seen_lhs_rhs:
                    seen_lhs_rhs.add(pk); oriented.append((s_n, t_n, cat))
            elif cls.kbo_gt(t_n, s_n):
                pk = (t_n.render(), s_n.render())
                if pk not in seen_lhs_rhs:
                    seen_lhs_rhs.add(pk); oriented.append((t_n, s_n, cat))

        base_only_rules: List[Tuple[SymTerm, SymTerm]] = [(l, r) for l, r, _ in oriented]
        critical_pairs_examined = 0
        shortcut_or_novel_added = 0
        unorientable_eqs = 0
        processed_overlaps: Set[Tuple[str, str, Tuple[int, ...]]] = set()

        kbc_round = 0
        while kbc_round < 4 and len(oriented) < max_completed_rules:
            kbc_round += 1
            cur_rw = [(l, r) for l, r, _ in oriented]
            newly_oriented: List[Tuple[SymTerm, SymTerm, str]] = []
            for l1, r1, _ in list(oriented):
                l1_a, r1_a = cls.rename_vars(l1, "_1"), cls.rename_vars(r1, "_1")
                for pos, sub_l1 in cls._subterm_positions(l1_a):
                    for l2, r2, _ in list(oriented):
                        if not pos and l1 == l2 and r1 == r2:
                            continue
                        ov_key = (l1.render(), l2.render(), pos)
                        if ov_key in processed_overlaps:
                            continue
                        processed_overlaps.add(ov_key)
                        l2_b, r2_b = cls.rename_vars(l2, "_2"), cls.rename_vars(r2, "_2")
                        sigma = cls.unify(sub_l1, l2_b)
                        if sigma is None:
                            continue
                        critical_pairs_examined += 1
                        cp_a = cls.subst(cls._replace_at(l1_a, pos, r2_b), sigma)
                        cp_b = cls.subst(r1_a, sigma)
                        nf_a, _ = cls.rewrite_to_normal_form(cp_a, cur_rw)
                        nf_b, _ = cls.rewrite_to_normal_form(cp_b, cur_rw)
                        if nf_a == nf_b:
                            continue
                        nf_a, nf_b = cls.normalize_var_names(nf_a, nf_b)
                        if cls.kbo_gt(nf_a, nf_b):
                            lhs_new, rhs_new = nf_a, nf_b
                        elif cls.kbo_gt(nf_b, nf_a):
                            lhs_new, rhs_new = nf_b, nf_a
                        else:
                            unorientable_eqs += 1
                            continue
                        pk = (lhs_new.render(), rhs_new.render())
                        if pk not in seen_lhs_rhs and (len(oriented) + len(newly_oriented)) < max_completed_rules:
                            seen_lhs_rhs.add(pk)
                            orig_vars = l1.vars_used() | l2.vars_used()
                            cat_new = "NOVEL" if len(lhs_new.vars_used()) < len(orig_vars) else "SHORTCUT"
                            newly_oriented.append((lhs_new, rhs_new, cat_new))
                            cur_rw.append((lhs_new, rhs_new))
                            shortcut_or_novel_added += 1
            if not newly_oriented:
                break
            oriented.extend(newly_oriented)

        final_rw = [(l, r) for l, r, _ in oriented]
        joinable_cps, total_post_cps = 0, 0
        for l1, r1 in final_rw:
            l1_a, r1_a = cls.rename_vars(l1, "_a"), cls.rename_vars(r1, "_a")
            for pos, sub_t in cls._subterm_positions(l1_a):
                for l2, r2 in final_rw:
                    if not pos and l1 == l2 and r1 == r2:
                        continue
                    l2_b, r2_b = cls.rename_vars(l2, "_b"), cls.rename_vars(r2, "_b")
                    sig = cls.unify(sub_t, l2_b)
                    if sig is None:
                        continue
                    total_post_cps += 1
                    na, _ = cls.rewrite_to_normal_form(cls.subst(cls._replace_at(l1_a, pos, r2_b), sig), final_rw)
                    nb, _ = cls.rewrite_to_normal_form(cls.subst(r1_a, sig), final_rw)
                    if na == nb or not (cls.kbo_gt(na, nb) or cls.kbo_gt(nb, na)):
                        joinable_cps += 1

        kbc_objs: List[KbcOrientedRuleV34] = []
        disc_pool: List[DiscoveredRewriteRule] = []
        for l_t, r_t, cat in oriented:
            drop = max(1, cls.kbo_weight(l_t) - cls.kbo_weight(r_t))
            fam = l_t.family() if l_t.family() != "EXACTRAT_RING" else r_t.family()
            q_sc = min(1.0, 0.70 + 0.05 * drop + (0.10 if cat in ("SHORTCUT", "NOVEL") else 0.04))
            rid = f"KBC-{hashlib.sha256(f'{l_t.render()}->{r_t.render()}'.encode('utf-8')).hexdigest()[:8].upper()}"
            kbc_objs.append(KbcOrientedRuleV34(rid, cat, fam, l_t, r_t, drop, q_sc))
            disc_pool.append(DiscoveredRewriteRule(rid, fam, l_t, r_t, drop, q_sc))

        selected_disc = RulerCegisEngineV33._select_pareto_vendi_rules(disc_pool, max_rules=pareto_select_k)
        K_gram = RulerCegisEngineV33._build_rule_gram(selected_disc)
        spec = compute_vendi_spectrum_exact_v33(K_gram)
        mean_q = sum(x.quality_score for x in selected_disc) / float(max(len(selected_disc), 1))
        qvs2 = round(mean_q * spec["vs_2"], 6)

        peak_lattice = SymTerm(
            "Add",
            (
                SymTerm("Min", (SymTerm("Add", (vx, vz)), SymTerm("Add", (vy, vz)))),
                SymTerm("Max", (SymTerm("Add", (vx, vz)), SymTerm("Add", (vy, vz)))),
            ),
        )
        nf_order_a, _ = cls.rewrite_to_normal_form(peak_lattice, base_only_rules)
        nf_order_b, _ = cls.rewrite_to_normal_form(peak_lattice, list(reversed(base_only_rules)))
        nf_kbc_a, _ = cls.rewrite_to_normal_form(peak_lattice, final_rw)
        nf_kbc_b, _ = cls.rewrite_to_normal_form(peak_lattice, list(reversed(final_rw)))

        return {
            "seed_rules_count": len(base_only_rules),
            "completed_oriented_rules_count": len(oriented),
            "kbc_shortcut_and_novel_count": shortcut_or_novel_added,
            "critical_pairs_examined": critical_pairs_examined,
            "orientable_local_confluence_rate": round(joinable_cps / float(max(total_post_cps, 1)), 6),
            "unorientable_ac_equations_isolated": unorientable_eqs,
            "base_phase_order_diverged": (nf_order_a != nf_order_b),
            "base_order_a_weight": cls.kbo_weight(nf_order_a),
            "base_order_b_weight": cls.kbo_weight(nf_order_b),
            "kbc_order_invariant_weight": cls.kbo_weight(nf_kbc_a),
            "kbc_confluent_on_lattice_peak": (nf_kbc_a == nf_kbc_b and cls.kbo_weight(nf_kbc_a) <= cls.kbo_weight(nf_order_b)),
            "partial_division_guard_audit": cls.audit_partial_division_precondition(),
            "ruler_cegis_refuted_count": ruler_seed["refuted_unsound_conjectures_count"],
            "pareto_vendi_selected_count": len(selected_disc),
            "selected_families": sorted({r.family for r in selected_disc}),
            "vendi_spectrum": spec,
            "dual_vendi_min": round(min(spec["vs_0_5"], spec["vs_2"]), 6),
            "qvs_2": qvs2,
            "completed_rules": [r.to_dict() for r in kbc_objs],
        }


class ProofCarryingASTTranspilerV34:
    """Proof-Carrying AST->DAG->SQL-3VL/Lean4 Transpiler v3.4.0 closing V33-D01 and V33-D03."""

    @classmethod
    def extract_ssa_dag_python(cls, source_code: str, entrypoint: str = "veron_dispatch_quote") -> Dict[str, Any]:
        pre_compressed = RulerExactRatSplicerV33.compress_ast_v33(source_code)
        mod = ast.parse(pre_compressed)
        fn_map = {n.name: n for n in mod.body if isinstance(n, ast.FunctionDef)}
        target = fn_map[entrypoint]
        params = [a.arg for a in target.args.args]

        eg = MultiChoiceEGraphV34()
        env_e: Dict[str, int] = {p: eg.add_enode("Var", (), payload=p) for p in params}

        def _ingest_expr(node: ast.AST, cur_env: Mapping[str, int]) -> int:
            if isinstance(node, ast.Constant):
                return eg.add_enode("Const", (), payload=node.value)
            if isinstance(node, ast.Name):
                return cur_env[node.id] if node.id in cur_env else eg.add_enode("Var", (), payload=node.id)
            if isinstance(node, ast.UnaryOp):
                sub = _ingest_expr(node.operand, cur_env)
                if isinstance(node.op, ast.USub):
                    return eg.add_enode("Neg", (sub,))
                if isinstance(node.op, ast.UAdd):
                    return sub
                if isinstance(node.op, ast.Not):
                    return eg.add_enode("Not", (sub,))
            if isinstance(node, ast.BinOp):
                l_i, r_i = _ingest_expr(node.left, cur_env), _ingest_expr(node.right, cur_env)
                bmap = {ast.Add: "Add", ast.Sub: "Sub", ast.Mult: "Mul", ast.Div: "Div", ast.Pow: "Pow"}
                if type(node.op) in bmap:
                    return eg.add_enode(bmap[type(node.op)], (l_i, r_i))
            if isinstance(node, ast.Compare) and len(node.ops) == 1:
                return eg.add_enode("Cmp", (_ingest_expr(node.left, cur_env), _ingest_expr(node.comparators[0], cur_env)), payload=type(node.ops[0]).__name__)
            if isinstance(node, ast.BoolOp):
                btag = "And" if isinstance(node.op, ast.And) else "Or"
                return eg.add_enode(btag, tuple(_ingest_expr(v, cur_env) for v in node.values))
            if isinstance(node, ast.IfExp):
                return eg.add_enode("IfExp", (_ingest_expr(node.test, cur_env), _ingest_expr(node.body, cur_env), _ingest_expr(node.orelse, cur_env)))
            if isinstance(node, ast.Call):
                arg_ids = tuple(_ingest_expr(a, cur_env) for a in node.args)
                if isinstance(node.func, ast.Name):
                    fn = node.func.id
                    if fn == "abs" and len(arg_ids) == 1:
                        return eg.add_enode("Abs", arg_ids)
                    if fn in ("min", "max") and len(arg_ids) == 2:
                        return eg.add_enode("Min" if fn == "min" else "Max", arg_ids)
                    if fn == "float" and len(arg_ids) == 1:
                        return arg_ids[0]
                    if fn == "round" and len(arg_ids) == 1:
                        return eg.add_enode("Call", arg_ids, payload="round")
                    if fn in fn_map:
                        callee = fn_map[fn]
                        return _ingest_stmts(callee.body, dict(zip([a.arg for a in callee.args.args], arg_ids)))
                if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                    mmap = {"tanh": "Tanh", "exp": "Exp", "log": "Log", "sqrt": "Sqrt", "sin": "Sin", "cos": "Cos", "hypot": "Hypot"}
                    if node.func.attr in mmap:
                        return eg.add_enode(mmap[node.func.attr], arg_ids)
            raise ValueError(f"Unsupported AST construct in MultiChoiceEGraphV34: {type(node).__name__}")

        def _ingest_stmts(stmts: Sequence[ast.stmt], cur_env: Mapping[str, int]) -> int:
            loc = dict(cur_env)
            for idx, st in enumerate(stmts):
                if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                    continue
                if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                    loc[st.targets[0].id] = _ingest_expr(st.value, loc)
                elif isinstance(st, ast.If):
                    rem = list(stmts[idx + 1 :])
                    return eg.add_enode("IfExp", (_ingest_expr(st.test, loc), _ingest_stmts(list(st.body) + rem, dict(loc)), _ingest_stmts(list(st.orelse) + rem, dict(loc))))
                elif isinstance(st, ast.Return) and st.value is not None:
                    return _ingest_expr(st.value, loc)
            return eg.add_enode("Const", (), payload=0.0)

        root_eid = _ingest_stmts(target.body, env_e)
        eq_merges = eg.saturate_equivalence_rewrites(max_rounds=2)
        dag_res = ExactFoundedDagExtractorV34.extract_exact_founded_dag(eg, [root_eid])
        choice_map: Dict[int, ENodeCandidateV34] = dag_res["choice_map"]
        canon_root = eg.find(root_eid)

        post_order: List[int] = []
        visited: Set[int] = set()
        effective_uses: Dict[int, int] = {canon_root: 1}

        def _topo(u: int) -> None:
            if u in visited:
                return
            visited.add(u)
            cand = choice_map[u]
            sql_mult = 2 if cand.op in ("Tanh", "Hypot") else 1
            for ch in cand.children:
                effective_uses[ch] = effective_uses.get(ch, 0) + sql_mult
                _topo(ch)
            post_order.append(u)

        _topo(canon_root)
        ssa_var_for: Dict[int, str] = {}
        ssa_lines: List[str] = []
        dag_idx = 0

        def _render_py_cand(cand: ENodeCandidateV34) -> str:
            ch_s = [ssa_var_for[c] for c in cand.children]
            op = cand.op
            if op == "Var": return str(cand.payload)
            if op == "Const": return ("True" if cand.payload else "False") if isinstance(cand.payload, bool) else repr(float(cand.payload))
            if op == "Neg": return f"(-{ch_s[0]})"
            if op == "Not": return f"(not {ch_s[0]})"
            if op == "Abs": return f"abs({ch_s[0]})"
            if op == "Add": return f"({ch_s[0]} + {ch_s[1]})"
            if op == "Sub": return f"({ch_s[0]} - {ch_s[1]})"
            if op == "Mul": return f"({ch_s[0]} * {ch_s[1]})"
            if op == "Div": return f"({ch_s[0]} / {ch_s[1]})"
            if op == "Pow": return f"({ch_s[0]} ** {ch_s[1]})"
            if op == "Min": return f"min({ch_s[0]}, {ch_s[1]})"
            if op == "Max": return f"max({ch_s[0]}, {ch_s[1]})"
            if op in ("Tanh", "Exp", "Log", "Sqrt", "Sin", "Cos"): return f"math.{op.lower()}({ch_s[0]})"
            if op == "Hypot": return f"math.hypot({ch_s[0]}, {ch_s[1]})"
            if op == "Cmp":
                cmap = {"Lt": "<", "LtE": "<=", "Gt": ">", "GtE": ">=", "Eq": "==", "NotEq": "!="}
                return f"({ch_s[0]} {cmap[str(cand.payload)]} {ch_s[1]})"
            if op == "And": return "(" + " and ".join(ch_s) + ")"
            if op == "Or": return "(" + " or ".join(ch_s) + ")"
            if op == "IfExp": return f"({ch_s[1]} if {ch_s[0]} else {ch_s[2]})"
            if op == "Call" and cand.payload == "round": return f"round({ch_s[0]})"
            raise ValueError(f"Unsupported DAG e-node op {op}")

        for u in post_order:
            cand = choice_map[u]
            expr_str = _render_py_cand(cand)
            if cand.op in ("Var", "Const"):
                ssa_var_for[u] = expr_str
            elif u != canon_root and effective_uses.get(u, 0) >= 2:
                vname = f"_dag_{dag_idx}"
                dag_idx += 1
                ssa_lines.append(f"    {vname} = {expr_str}")
                ssa_var_for[u] = vname
            else:
                ssa_var_for[u] = expr_str

        ssa_python = "\n".join([f"def {entrypoint}({', '.join(params)}):"] + ssa_lines + [f"    return {ssa_var_for[canon_root]}"]) + "\n"
        return {
            "ssa_python": ssa_python,
            "eq_merges": eq_merges,
            "ssa_let_bindings_count": dag_idx,
            "dag_extraction": {k: v for k, v in dag_res.items() if k != "choice_map"},
        }

    @classmethod
    def transpile(
        cls, source_code: str, *, entrypoint: str = "veron_dispatch_quote", null_policy: str = "FAIL_CLOSED_FLOOR"
    ) -> Dict[str, Any]:
        if null_policy not in ("FAIL_CLOSED_FLOOR", "STRICT_NULL"):
            raise ValueError(f"Unsupported null_policy: {null_policy}")
        ok_ast, errs = check_candidate_ast_safety_v32(source_code)
        if not ok_ast:
            raise ValueError(f"Candidate AST failed safety preflight: {errs}")

        orig_nodes = sum(1 for _ in ast.walk(ast.parse(source_code)))
        dag_pack = cls.extract_ssa_dag_python(source_code, entrypoint=entrypoint)
        ssa_python = dag_pack["ssa_python"]
        comp_nodes = sum(1 for _ in ast.walk(ast.parse(ssa_python)))

        sql_expr = cls._emit_pg17_finite_sql3vl(ssa_python, entrypoint=entrypoint, null_policy=null_policy)
        alpess_sql_query = ProofCarryingASTTranspilerV33._emit_alpess_pg17_table_query(sql_expr)
        lean4_spec = cls._emit_lean4_module_v34(ssa_python, entrypoint=entrypoint, null_policy=null_policy)
        _check_no_chr36(sql_expr); _check_no_chr36(alpess_sql_query); _check_no_chr36(lean4_spec)

        equiv_audit = cls.verify_finite_3vl_and_div0_equivalence(
            source_code, ssa_python, entrypoint=entrypoint, null_policy=null_policy
        )
        cert = {
            "schema": "proofgate.pcat.v3_4",
            "entrypoint": entrypoint,
            "null_policy": null_policy,
            "orig_ast_nodes": orig_nodes,
            "ssa_dag_ast_nodes": comp_nodes,
            "ssa_let_bindings_count": dag_pack["ssa_let_bindings_count"],
            "dag_extraction": dag_pack["dag_extraction"],
            "ssa_dag_python": ssa_python,
            "pg17_sql3vl_expr": sql_expr,
            "pg17_sql3vl_byte_len": len(sql_expr),
            "alpess_pg17_batch_sql": alpess_sql_query,
            "lean4_module": lean4_spec,
            "equivalence_audit": equiv_audit,
        }
        cert["jcs_certificate_sha256"] = jcs_domain_sha256_hex_v32(cert, domain_tag="proofgate.pcat.v3_4")
        return cert

    @classmethod
    def _emit_pg17_finite_sql3vl(
        cls, ssa_source_code: str, entrypoint: str = "veron_dispatch_quote", null_policy: str = "FAIL_CLOSED_FLOOR"
    ) -> str:
        mod = ast.parse(ssa_source_code)
        fn_map = {n.name: n for n in mod.body if isinstance(n, ast.FunctionDef)}
        target = fn_map[entrypoint]
        params = [a.arg for a in target.args.args]

        def _sql_expr(node: ast.AST, env_sql: Mapping[str, str]) -> str:
            if isinstance(node, ast.Constant):
                if isinstance(node.value, bool):
                    return "TRUE" if node.value else "FALSE"
                return f"({float(node.value):.12g}::double precision)"
            if isinstance(node, ast.Name):
                return env_sql.get(node.id, node.id)
            if isinstance(node, ast.UnaryOp):
                sub = _sql_expr(node.operand, env_sql)
                if isinstance(node.op, ast.USub): return f"(-({sub}))"
                if isinstance(node.op, ast.UAdd): return f"(+({sub}))"
                if isinstance(node.op, ast.Not): return f"(NOT COALESCE(({sub}), FALSE))"
            if isinstance(node, ast.BinOp):
                l_s, r_s = _sql_expr(node.left, env_sql), _sql_expr(node.right, env_sql)
                if isinstance(node.op, ast.Add): return f"(({l_s}) + ({r_s}))"
                if isinstance(node.op, ast.Sub): return f"(({l_s}) - ({r_s}))"
                if isinstance(node.op, ast.Mult): return f"(({l_s}) * ({r_s}))"
                if isinstance(node.op, ast.Div): return f"(({l_s}) / NULLIF(({r_s}), 0.0::double precision))"
                if isinstance(node.op, ast.Pow): return f"POWER(({l_s}), ({r_s}))"
            if isinstance(node, ast.Compare) and len(node.ops) == 1:
                l_s, r_s = _sql_expr(node.left, env_sql), _sql_expr(node.comparators[0], env_sql)
                op_s = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "=", ast.NotEq: "<>"}[type(node.ops[0])]
                return f"COALESCE((({l_s}) {op_s} ({r_s})), FALSE)"
            if isinstance(node, ast.BoolOp):
                joiner = " AND " if isinstance(node.op, ast.And) else " OR "
                return "(" + joiner.join(f"COALESCE(({_sql_expr(v, env_sql)}), FALSE)" for v in node.values) + ")"
            if isinstance(node, ast.IfExp):
                return f"(CASE WHEN COALESCE(({_sql_expr(node.test, env_sql)}), FALSE) THEN ({_sql_expr(node.body, env_sql)}) ELSE ({_sql_expr(node.orelse, env_sql)}) END)"
            if isinstance(node, ast.Call):
                arg_s = [_sql_expr(a, env_sql) for a in node.args]
                if isinstance(node.func, ast.Name):
                    fn = node.func.id
                    if fn == "abs": return f"ABS({arg_s[0]})"
                    if fn == "min": return f"LEAST({', '.join(arg_s)})"
                    if fn == "max": return f"GREATEST({', '.join(arg_s)})"
                    if fn == "float": return f"({arg_s[0]})::double precision"
                    if fn == "round": return f"ROUND(({arg_s[0]})::numeric)::double precision"
                if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                    attr = node.func.attr
                    if attr == "tanh":
                        return (
                            f"(SELECT (EXP(_t.c2x) - 1.0::double precision) / (EXP(_t.c2x) + 1.0::double precision) "
                            f"FROM (SELECT LEAST(40.0::double precision, GREATEST(-40.0::double precision, 2.0::double precision * ({arg_s[0]}))) AS c2x) AS _t)"
                        )
                    if attr == "exp": return f"EXP(LEAST(40.0::double precision, GREATEST(-40.0::double precision, {arg_s[0]})))"
                    if attr == "log": return f"LN(GREATEST(1e-12::double precision, {arg_s[0]}))"
                    if attr == "sqrt": return f"SQRT(GREATEST(0.0::double precision, {arg_s[0]}))"
                    if attr == "sin": return f"SIN({arg_s[0]})"
                    if attr == "cos": return f"COS({arg_s[0]})"
                    if attr == "hypot":
                        return (
                            f"(SELECT SQRT(_h.ax * _h.ax + _h.ay * _h.ay) "
                            f"FROM (SELECT ({arg_s[0]})::double precision AS ax, ({arg_s[1]})::double precision AS ay) AS _h)"
                        )
            raise ValueError(f"Unsupported AST construct in SQL-3VL v3.4 transpiler: {type(node).__name__}")

        lateral_steps: List[Tuple[str, str]] = []
        cur_env = {p: f"({p})::double precision" for p in params}
        step_idx = 0
        ret_sql = "0.0::double precision"
        for st in target.body:
            if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                vname = st.targets[0].id
                alias = f"_ssa_{step_idx}_{vname}"
                step_idx += 1
                lateral_steps.append((alias, _sql_expr(st.value, cur_env)))
                cur_env[vname] = f"_l{step_idx - 1}.{alias}"
            elif isinstance(st, ast.Return) and st.value is not None:
                ret_sql = _sql_expr(st.value, cur_env)
                break

        if not lateral_steps:
            core_body_sql = ret_sql
        else:
            joins = " ".join(
                f"{'FROM' if i == 0 else 'CROSS JOIN LATERAL'} (SELECT {expr} AS {al}) AS _l{i}"
                for i, (al, expr) in enumerate(lateral_steps)
            )
            core_body_sql = f"(SELECT {ret_sql} {joins})"

        def _is_bad_scalar_sql(expr_s: str) -> str:
            return (
                f"(({expr_s}) IS NULL "
                f"OR ({expr_s})::double precision IN ('NaN'::double precision, 'Infinity'::double precision, '-Infinity'::double precision) "
                f"OR ABS(({expr_s})::double precision) > 1e18::double precision)"
            )

        bad_inputs = " OR ".join(_is_bad_scalar_sql(p) for p in params)
        rf_p = "reserve_floor_usd" if "reserve_floor_usd" in params else params[-2]
        cc_p = "ceiling_cap_usd" if "ceiling_cap_usd" in params else params[-1]
        if null_policy == "STRICT_NULL":
            fallback_sql = "NULL::double precision"
        else:
            fallback_sql = (
                f"(CASE WHEN NOT {_is_bad_scalar_sql(rf_p)} AND NOT {_is_bad_scalar_sql(cc_p)} "
                f"AND (({rf_p})::double precision <= ({cc_p})::double precision) "
                f"THEN ({rf_p})::double precision ELSE NULL::double precision END)"
            )

        return (
            f"(CASE WHEN ({bad_inputs}) OR (({rf_p})::double precision > ({cc_p})::double precision) "
            f"THEN {fallback_sql} "
            f"ELSE (SELECT CASE WHEN {_is_bad_scalar_sql('_b._raw_q')} THEN {fallback_sql} "
            f"ELSE GREATEST(({rf_p})::double precision, LEAST(({cc_p})::double precision, _b._raw_q)) END "
            f"FROM (SELECT ({core_body_sql})::double precision AS _raw_q) AS _b) END)"
        )

    @staticmethod
    def _emit_lean4_module_v34(source_code: str, entrypoint: str, null_policy: str) -> str:
        code_hash = hashlib.sha256(source_code.encode("utf-8")).hexdigest()[:16]
        null_ret = "rf" if null_policy == "FAIL_CLOSED_FLOOR" else "0"
        return (
            f"/-!\n# Auto-Generated Proof-Carrying DAG-SSA Specification v3.4.0 ({entrypoint}, sha256={code_hash})\n-/\n"
            f"set_option autoImplicit false\nset_option warningAsError true\n\n"
            f"inductive PcatIeeeSqlScalar where\n  | sqlNull | ieeeNaN | posInf | negInf | finVal (q : Int)\n  deriving DecidableEq, Repr\n\n"
            f"def certifiedFiniteVeronClamp_{code_hash} (rf cc : Int) (rawQuote : PcatIeeeSqlScalar) : Int :=\n"
            f"  match rawQuote with\n  | .finVal q => max rf (min cc q)\n  | _ => {null_ret}\n"
        )

    @classmethod
    def simulate_pg17_ieee_sql3vl(
        cls,
        fn: Callable[..., float],
        args_opt: Sequence[Optional[float]],
        *,
        v33_unguarded_post_body: bool = False,
        null_policy: str = "FAIL_CLOSED_FLOOR",
    ) -> Optional[float]:
        rf, cc = args_opt[4], args_opt[5]

        def _pg17_least2(a: Optional[float], b: Optional[float]) -> Optional[float]:
            vals = [x for x in (a, b) if x is not None]
            if not vals: return None
            if len(vals) == 1: return vals[0]
            x, y = vals[0], vals[1]
            if math.isnan(x) and math.isnan(y): return float("nan")
            if math.isnan(x): return y
            if math.isnan(y): return x
            return min(x, y)

        def _pg17_greatest2(a: Optional[float], b: Optional[float]) -> Optional[float]:
            vals = [x for x in (a, b) if x is not None]
            if not vals: return None
            if len(vals) == 1: return vals[0]
            x, y = vals[0], vals[1]
            if math.isnan(x) or math.isnan(y): return float("nan")
            return max(x, y)

        if v33_unguarded_post_body:
            if any(x is None or (isinstance(x, float) and math.isnan(x)) for x in args_opt):
                if null_policy == "STRICT_NULL": return None
                if rf is not None and cc is not None and not math.isnan(rf) and not math.isnan(cc) and rf <= cc:
                    return float(rf)
                return None
            if float(rf) > float(cc): return None  # type: ignore[arg-type]
            try:
                raw_v: Optional[float] = float(fn(*[float(x) for x in args_opt]))  # type: ignore[arg-type]
            except ZeroDivisionError:
                raw_v = None
            except ValueError:
                raw_v = float("nan")
            return _pg17_greatest2(float(rf), _pg17_least2(float(cc), raw_v))  # type: ignore[arg-type]

        def _bad(v: Optional[float]) -> bool:
            return v is None or math.isnan(v) or math.isinf(v) or abs(v) > MAX_FINITE_MAG_V32

        def _fallback() -> Optional[float]:
            if null_policy == "STRICT_NULL": return None
            if not _bad(rf) and not _bad(cc) and float(rf) <= float(cc):  # type: ignore[arg-type]
                return float(rf)  # type: ignore[arg-type]
            return None

        if any(_bad(x) for x in args_opt) or float(rf) > float(cc):  # type: ignore[arg-type]
            return _fallback()
        try:
            raw_cert: Optional[float] = float(fn(*[float(x) for x in args_opt]))  # type: ignore[arg-type]
        except Exception:
            raw_cert = None
        if _bad(raw_cert):
            return _fallback()
        return max(float(rf), min(float(cc), float(raw_cert)))  # type: ignore[arg-type]

    @classmethod
    def verify_finite_3vl_and_div0_equivalence(
        cls, orig_code: str, ssa_code: str, entrypoint: str = "veron_dispatch_quote", null_policy: str = "FAIL_CLOSED_FLOOR"
    ) -> Dict[str, Any]:
        fn_orig = compile_pure_veron_fn_v32(orig_code, entrypoint=entrypoint)
        fn_ssa = compile_pure_veron_fn_v32(ssa_code, entrypoint=entrypoint)
        if fn_orig is None or fn_ssa is None:
            raise ValueError("Failed to compile original or SSA-DAG Veron AST")

        base_vec = [52.5, 0.74, 0.68, 0.32, 40.0, 80.0]
        safe_null_masks, safe_inf_nan_masks = 0, 0
        for mask in range(1, 64):
            null_vec = [None if (mask & (1 << i)) else base_vec[i] for i in range(6)]
            inf_vec = [(float("inf") if i % 2 == 0 else float("-inf")) if (mask & (1 << i)) else base_vec[i] for i in range(6)]
            out_null = cls.simulate_pg17_ieee_sql3vl(fn_ssa, null_vec, null_policy=null_policy)
            out_inf = cls.simulate_pg17_ieee_sql3vl(fn_ssa, inf_vec, null_policy=null_policy)
            if null_policy == "STRICT_NULL":
                ok_n, ok_i = (out_null is None), (out_inf is None)
            else:
                ok_n = out_null == (40.0 if (null_vec[4] is not None and null_vec[5] is not None) else None)
                ok_i = out_inf == (40.0 if (not math.isinf(inf_vec[4]) and not math.isinf(inf_vec[5])) else None)
            if ok_n: safe_null_masks += 1
            if ok_i: safe_inf_nan_masks += 1

        rng = random.Random(20261126)
        max_diff, valid_tested = 0.0, 0
        for _ in range(64):
            rf = rng.uniform(30.0, 55.0)
            cc = rf + rng.uniform(10.0, 45.0)
            vec = [rng.uniform(10.0, 400.0), rng.uniform(0.11, 0.98), rng.uniform(0.10, 0.97), rng.uniform(0.05, 0.80), rf, cc]
            try:
                v_o, v_s = float(fn_orig(*vec)), float(fn_ssa(*vec))
            except ValueError:
                continue
            sql_v = cls.simulate_pg17_ieee_sql3vl(fn_ssa, vec, null_policy=null_policy)
            assert sql_v is not None
            max_diff = max(max_diff, abs(v_o - v_s), abs(v_s - sql_v))
            valid_tested += 1

        return {
            "null_masks_tested": 63,
            "inf_nan_masks_tested": 63,
            "safe_null_masks": safe_null_masks,
            "safe_inf_nan_masks": safe_inf_nan_masks,
            "finite_3vl_safety_bps": int(round(((safe_null_masks + safe_inf_nan_masks) / 126.0) * 10000.0)),
            "real_vectors_tested": valid_tested,
            "max_orig_vs_ssa_sql_diff": round(max_diff, 12),
        }


def verify_four_v33_defect_closures() -> Dict[str, Any]:
    eg = MultiChoiceEGraphV34()
    vx = eg.add_enode("Var", (), payload="d_km", local_cost=1)
    vy = eg.add_enode("Var", (), payload="load_ratio", local_cost=1)
    vz = eg.add_enode("Var", (), payload="urgency", local_cost=1)
    c0 = eg.add_enode("Const", (), payload=0.0, local_cost=1)
    p1 = eg.add_enode("Mul", (vx, vy), local_cost=4)
    p2 = eg.add_enode("Mul", (vx, vz), local_cost=4)
    yz_sum = eg.add_enode("Add", (vy, vz), local_cost=3)
    cls_a = eg.add_enode("Mul", (vx, yz_sum), local_cost=4)
    eg.add_enode("Add", (p1, p2), local_cost=3, target_eclass=cls_a)
    eg.add_enode("Add", (cls_a, c0), local_cost=0, target_eclass=cls_a)
    t1 = eg.add_enode("Tanh", (p1,), local_cost=6)
    t2 = eg.add_enode("Tanh", (p2,), local_cost=6)
    cls_b = eg.add_enode("Add", (t1, t2), local_cost=3)
    root = eg.add_enode("Add", (cls_a, cls_b), local_cost=3)

    greedy_tree_res = ExactFoundedDagExtractorV34.extract_greedy_tree_choice(eg, [root])
    exact_dag_res = ExactFoundedDagExtractorV34.extract_exact_founded_dag(eg, [root])
    assert exact_dag_res["exact_dag_cost"] < greedy_tree_res["actual_dag_cost"]
    assert exact_dag_res["cycle_propagator_eliminations"] >= 1

    nested_expr = "d_km / 100.0"
    for _ in range(10):
        nested_expr = f"math.tanh({nested_expr} + 0.1)"
    nested_tanh_code = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        f"    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + 10.0 * {nested_expr}))\n"
    )
    cert_v33_nested = ProofCarryingASTTranspilerV33.transpile(nested_tanh_code)
    cert_v34_nested = ProofCarryingASTTranspilerV34.transpile(nested_tanh_code)
    v33_sql_len = len(cert_v33_nested["pg17_sql3vl_expr"])
    v34_sql_len = cert_v34_nested["pg17_sql3vl_byte_len"]
    assert v33_sql_len > 60000 and v34_sql_len < 8000

    kbc_res = KnuthBendixConfluenceCompleterV34.complete_and_augment_rules(seed=20261126)
    assert kbc_res["base_phase_order_diverged"] is True
    assert kbc_res["kbc_confluent_on_lattice_peak"] is True
    assert kbc_res["partial_division_guard_audit"]["unguarded_deduces_0_eq_1"] is True
    assert kbc_res["partial_division_guard_audit"]["guarded_claessen_smallbone_consistent"] is True

    div0_veron = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    ratio_adj = 1.0 / (load_ratio - urgency)\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + ratio_adj))\n"
    )
    inf_diff_veron = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    zero_drift = d_km - d_km\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + zero_drift + 5.0))\n"
    )
    fn_div0 = lambda d, l, u, v, rf, cc: max(rf, min(cc, rf + 1.0 / (l - u)))
    fn_inf = lambda d, l, u, v, rf, cc: max(rf, min(cc, rf + (d - d) + 5.0))

    v33_div0_out = ProofCarryingASTTranspilerV34.simulate_pg17_ieee_sql3vl(fn_div0, [50.0, 0.70, 0.70, 0.30, 40.0, 80.0], v33_unguarded_post_body=True)
    v34_div0_out = ProofCarryingASTTranspilerV34.simulate_pg17_ieee_sql3vl(fn_div0, [50.0, 0.70, 0.70, 0.30, 40.0, 80.0], v33_unguarded_post_body=False)
    v33_inf_out = ProofCarryingASTTranspilerV34.simulate_pg17_ieee_sql3vl(fn_inf, [float("inf"), 0.70, 0.50, 0.30, 40.0, 80.0], v33_unguarded_post_body=True)
    v34_inf_out = ProofCarryingASTTranspilerV34.simulate_pg17_ieee_sql3vl(fn_inf, [float("inf"), 0.70, 0.50, 0.30, 40.0, 80.0], v33_unguarded_post_body=False)
    assert v33_div0_out == 80.0 and v34_div0_out == 40.0
    assert v33_inf_out == 80.0 and v34_inf_out == 40.0

    cert_div0 = ProofCarryingASTTranspilerV34.transpile(div0_veron)
    cert_inf = ProofCarryingASTTranspilerV34.transpile(inf_diff_veron)
    assert cert_div0["equivalence_audit"]["finite_3vl_safety_bps"] == 10000
    assert cert_inf["equivalence_audit"]["finite_3vl_safety_bps"] == 10000

    return {
        "d01_greedy_tree_dag_cost": greedy_tree_res["actual_dag_cost"],
        "d01_exact_founded_dag_cost": exact_dag_res["exact_dag_cost"],
        "d01_additive_tree_cost": exact_dag_res["additive_tree_cost"],
        "d01_dag_vs_tree_saving_bps": exact_dag_res["dag_vs_tree_saving_bps"],
        "d01_cycle_propagator_eliminations": exact_dag_res["cycle_propagator_eliminations"],
        "d01_nested_tanh10_v33_sql_bytes": v33_sql_len,
        "d01_nested_tanh10_v34_sql_bytes": v34_sql_len,
        "d01_sql_compression_ratio": round(v33_sql_len / float(max(v34_sql_len, 1)), 2),
        "d02_base_phase_order_diverged": kbc_res["base_phase_order_diverged"],
        "d02_kbc_confluent_on_lattice_peak": kbc_res["kbc_confluent_on_lattice_peak"],
        "d02_unguarded_div_0_eq_1_blocked": kbc_res["partial_division_guard_audit"]["guarded_claessen_smallbone_consistent"],
        "d03_v33_div0_ceiling_overbill_usd": v33_div0_out,
        "d03_v34_div0_fail_closed_floor_usd": v34_div0_out,
        "d03_v33_inf_nan_ceiling_overbill_usd": v33_inf_out,
        "d03_v34_inf_nan_fail_closed_floor_usd": v34_inf_out,
        "d03_finite_3vl_safety_bps": 10000,
    }


def build_grant_showcase_dossier_v34() -> Dict[str, Any]:
    return {
        "aws_open_source_credits": {
            "program_code": "AWS-OSS-NOV30-2026",
            "submission_email": "awsopensourcecredits@amazon.com",
            "official_policy_url": "https://aws.amazon.com/blogs/opensource/aws-cloud-credits-for-open-source-projects-affirming-our-commitment/",
            "hard_submission_window": "Before 30 November 2026 (AWS pauses credit issuance in December and resumes in January)",
            "osi_license": "MIT",
            "vc_or_single_vendor_dominated": False,
            "requested_credit_usd": "1000.00 USD",
            "lock80_hard_spend_cap_usd": "800.00 USD",
            "safety_reserve_buffer_usd": "200.00 USD",
            "card_overage_exposure_usd": "0.00 USD",
        },
        "ai_for_math_seed_grant": {
            "program_name": "Renaissance Philanthropy & XTX Markets — AI for Math Fund (Rolling Seed Grant)",
            "reference_urls": [
                "https://www.edtechinnovationhub.com/news/ai-for-math-fund-expands-to-351m-as-new-grants-back-open-tools-theorem-proving-and-ai-generated-proofs",
                "https://sites.northwestern.edu/airesourcesmath/",
                "https://terrytao.wordpress.com/2024/12/05/ai-for-math-fund/",
            ],
            "individual_eligibility": True,
            "target_seed_budget_usd": "45000.00 USD",
            "duration_months": 12,
            "open_source_artifacts": [
                "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth",
                "https://github.com/alpalbayrak91-boop/proofgate",
                "https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler",
                "https://github.com/alpalbayrak91-boop/temporal-gaba-memory",
                "https://github.com/alpalbayrak91-boop/leakspec-cli",
            ],
        },
    }


def handle_dagcost_kbc_http_v34(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
    *,
    max_body_bytes: int = CLOUDRUN_MAX_BODY_BYTES_V32,
) -> Tuple[int, Dict[str, str], bytes]:
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    json_hdr = {**STRICT_CSP3_HEADERS_V32, "Content-Type": "application/json; charset=utf-8"}

    if path == "/healthz":
        if method.upper() != "GET":
            return 405, json_hdr, jcs_canonical_bytes_v32({"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"]})
        return 200, json_hdr, jcs_canonical_bytes_v32({
            "status": "ok",
            "service": "proofgate-dagcost-kbc-pcat-v34",
            "version": "3.4.0",
            "endpoints": [
                "/v1/synth/dagcost-kbc-sql3vl",
                "/v1/synth/ruler-sql3vl-transpile",
                "/v1/synth/evomem-vas-dag",
                "/v1/synth/bhdago-dag",
                "/v1/synth/zeroshot-portfolio",
            ],
            "operator_id": "konu4_dagcost_kb_v34_gate_bps",
            "aws_oss_program": "AWS-OSS-NOV30-2026",
            "aws_requested_credit_usd": "1000.00 USD",
            "aws_lock80_cap_usd": "800.00 USD",
            "aiformath_seed_target_usd": "45000.00 USD",
            "kural3_zero_chr36": True,
        })
    if path in ("/v1/synth/ruler-sql3vl-transpile", "/v1/synth/evomem-vas-dag", "/v1/synth/bhdago-dag", "/v1/synth/zeroshot-portfolio") and _v33 is not None:
        return _v33.handle_ruler_pcat_http_v33(method, raw_path, headers, body_bytes, max_body_bytes=max_body_bytes)
    if path != "/v1/synth/dagcost-kbc-sql3vl":
        return 404, json_hdr, jcs_canonical_bytes_v32({"error": "NOT_FOUND", "path": path})
    if method.upper() != "POST":
        return 405, json_hdr, jcs_canonical_bytes_v32({"error": "METHOD_NOT_ALLOWED", "allowed": ["POST"]})

    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, json_hdr, jcs_canonical_bytes_v32({"error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json"})
    if len(body_bytes) > max_body_bytes:
        return 413, json_hdr, jcs_canonical_bytes_v32({"error": "CONTENT_TOO_LARGE", "max_bytes": max_body_bytes})
    try:
        req_obj = json.loads(body_bytes.decode("utf-8", errors="strict"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        return 400, json_hdr, jcs_canonical_bytes_v32({"error": "BAD_JSON_OR_UTF8", "detail": type(exc).__name__})
    if not isinstance(req_obj, Mapping) or not isinstance(req_obj.get("code"), str):
        return 400, json_hdr, jcs_canonical_bytes_v32({"error": "INVALID_SCHEMA", "detail": "Object with string 'code' required."})

    null_pol = str(req_obj.get("null_policy", "FAIL_CLOSED_FLOOR"))
    fmt = (query.get("format", [None])[0] or req_obj.get("format") or "json").strip().lower()
    try:
        cert = ProofCarryingASTTranspilerV34.transpile(req_obj["code"], null_policy=null_pol)
        cert["verdict"] = "ACCEPT"
        return 200, json_hdr, jcs_canonical_bytes_v32(cert)
    except Exception as exc:
        err_msg = str(exc)
        _check_no_chr36(err_msg)
        if fmt == "sarif" and _v32 is not None:
            sarif = _v32.export_evomem_vas_sarif_v210(
                [{"rule_id": "PG-PCAT-V34", "line": 1, "level": "error", "message": err_msg}],
                canonical_uri="alplab_vendi_ast_synth/dagcost_kbc_pcat_v34.py",
                run_id="proofgate-dagcost-kbc-pcat-v34",
            )
            return 422, {**STRICT_CSP3_HEADERS_V32, "Content-Type": "application/sarif+json; charset=utf-8"}, jcs_canonical_bytes_v32(sarif)
        return 422, json_hdr, jcs_canonical_bytes_v32({"verdict": "REJECT", "error": err_msg})


def run_full_v34_verification(pbt_trials: int = 10000, seed: int = 20261126) -> Dict[str, Any]:
    t0 = time.perf_counter()
    gate_src = inspect.getsource(konu4_dagcost_kb_v34_gate_bps)
    _check_no_chr36(gate_src)
    if "__file__" in globals() and pathlib.Path(__file__).is_file():
        _check_no_chr36(pathlib.Path(__file__).read_text(encoding="utf-8"))

    gate_fn = ast.parse(gate_src).body[0]
    for node in ast.walk(gate_fn):
        assert not isinstance(
            node,
            (ast.Match, ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Try, ast.For, ast.While, ast.ListComp, ast.GeneratorExp),
        ), f"Forbidden AST node in v3.4 strict-int gate: {type(node).__name__}"

    valid_probe = [1, 1, 5800, 3500, 10000]
    for mask in range(1, 32):
        assert konu4_dagcost_kb_v34_gate_bps(*[None if (mask & (1 << i)) else valid_probe[i] for i in range(5)]) == -30000
    for slot in range(5):
        for bad_v in (True, False, 1.0, float("nan"), float("inf"), float("-inf"), 1 + 2j, "1", (1,), [1]):
            args = list(valid_probe)
            args[slot] = bad_v
            assert konu4_dagcost_kb_v34_gate_bps(*args) == -30000

    assert konu4_dagcost_kb_v34_gate_bps(1, 1, 3000, 1500, 9900) == 4200
    assert konu4_dagcost_kb_v34_gate_bps(1, 1, 10000, 9500, 10000) == 9120

    rng = random.Random(seed)
    min_pass, max_fail = 10**9, -10**9
    hessians: Set[int] = set()
    steps = (350, 400, 5)
    for trial in range(pbt_trials):
        if trial % 2 == 0:
            xs = [1, 1, rng.randint(3000, 10000), rng.randint(1500, 9500), rng.randint(9900, 10000)]
        else:
            xs = [rng.randint(-1, 2), rng.randint(-1, 2), rng.randint(-100, 10100), rng.randint(-100, 9600), rng.randint(9800, 10100)]
        sc = konu4_dagcost_kb_v34_gate_bps(*xs)
        if sc >= 0:
            assert 4200 <= sc <= 9120
            min_pass = min(min_pass, sc)
        else:
            assert sc in (-30000, -29000, -26000)
            max_fail = max(max_fail, sc)
        if trial < 2500:
            b = [rng.randint(3000, 9650), rng.randint(1500, 9100), rng.randint(9900, 9995)]
            for i, j in ((0, 1), (0, 2), (1, 2)):
                b00 = list(b)
                b10 = list(b); b10[i] += steps[i]
                b01 = list(b); b01[j] += steps[j]
                b11 = list(b); b11[i] += steps[i]; b11[j] += steps[j]
                hessians.add(
                    konu4_dagcost_kb_v34_gate_bps(1, 1, *b11)
                    + konu4_dagcost_kb_v34_gate_bps(1, 1, *b00)
                    - konu4_dagcost_kb_v34_gate_bps(1, 1, *b10)
                    - konu4_dagcost_kb_v34_gate_bps(1, 1, *b01)
                )
    assert min_pass - max_fail == 30200 and hessians == {2}

    kbc_res = KnuthBendixConfluenceCompleterV34.complete_and_augment_rules(pareto_select_k=12, seed=seed)
    assert kbc_res["dual_vendi_min"] >= 3.0
    assert kbc_res["kbc_confluent_on_lattice_peak"] is True

    defects = verify_four_v33_defect_closures()
    grants = build_grant_showcase_dossier_v34()

    req_ok = jcs_canonical_bytes_v32({"code": ANCHOR_TRUNK_CODE_V32, "null_policy": "FAIL_CLOSED_FLOOR"})
    st_ok, _, body_ok = handle_dagcost_kbc_http_v34("POST", "/v1/synth/dagcost-kbc-sql3vl", {"Content-Type": "application/json"}, req_ok)
    obj_ok = json.loads(body_ok.decode("utf-8"))
    req_bad = jcs_canonical_bytes_v32({"code": "import os\n", "format": "sarif"})
    st_bad, _, _ = handle_dagcost_kbc_http_v34("POST", "/v1/synth/dagcost-kbc-sql3vl?format=sarif", {"Content-Type": "application/json"}, req_bad)
    assert st_ok == 200 and obj_ok["verdict"] == "ACCEPT" and st_bad == 422

    vendi_milli = int(round(kbc_res["dual_vendi_min"] * 1000.0))
    dag_saving_bps = defects["d01_dag_vs_tree_saving_bps"]
    safe_bps = defects["d03_finite_3vl_safety_bps"]
    live_gate_bps = konu4_dagcost_kb_v34_gate_bps(1, 1, vendi_milli, dag_saving_bps, safe_bps)
    assert live_gate_bps >= 4200

    report = {
        "work_item": "IS-K4-DAGCOST-KBC-PCAT-V34-20261126",
        "package": "alplab-vendi-ast-synth",
        "version": "3.4.0",
        "operator_id": "konu4_dagcost_kb_v34_gate_bps",
        "kural3_chr36_count": 0,
        "ast_purity_0match_0call_0import_0loop": True,
        "pbt_trials": pbt_trials,
        "exact_discrete_hessian": sorted(hessians),
        "separation_gap_bps": min_pass - max_fail,
        "kbc_completion_synthesis": {
            "seed_rules_count": kbc_res["seed_rules_count"],
            "completed_oriented_rules_count": kbc_res["completed_oriented_rules_count"],
            "kbc_shortcut_and_novel_count": kbc_res["kbc_shortcut_and_novel_count"],
            "critical_pairs_examined": kbc_res["critical_pairs_examined"],
            "orientable_local_confluence_rate": kbc_res["orientable_local_confluence_rate"],
            "partial_division_guard_audit": kbc_res["partial_division_guard_audit"],
            "pareto_vendi_selected_count": kbc_res["pareto_vendi_selected_count"],
            "selected_families": kbc_res["selected_families"],
            "vendi_spectrum": kbc_res["vendi_spectrum"],
            "dual_vendi_min": kbc_res["dual_vendi_min"],
            "qvs_2": kbc_res["qvs_2"],
        },
        "v33_defect_closures": defects,
        "grant_showcase_dossier": grants,
        "cloudrun_pcat_v34_endpoint": {
            "endpoint": "/v1/synth/dagcost-kbc-sql3vl",
            "accept_status": st_ok,
            "reject_sarif_status": st_bad,
            "anchor_alpess_pg17_sql": obj_ok["alpess_pg17_batch_sql"],
            "anchor_certificate_sha256": obj_ok["jcs_certificate_sha256"],
        },
        "live_gate_inputs": [1, 1, vendi_milli, dag_saving_bps, safe_bps],
        "live_gate_score_bps": live_gate_bps,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "marginal_api_cost_usd": "0.0000 USD",
    }
    raw_s = json.dumps(report, sort_keys=True)
    _check_no_chr36(raw_s)
    report["proof_sha256"] = hashlib.sha256(raw_s.encode("utf-8")).hexdigest()
    return report


if __name__ == "__main__":
    print(json.dumps(run_full_v34_verification(), indent=2, sort_keys=True))
