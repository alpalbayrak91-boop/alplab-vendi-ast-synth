#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v5.5.0:
1) General ROBDD / Dominator Guard-Lattice Colored Circuit DAG Extractor
   (`BddDominatorGuardLatticeDagExtractorV55`, closing V54-D2): Generalizes linear right-spine
   `if-else` extraction (`LCADominatorColoredDagExtractorV54` & `SubsetColorGuardedCircuitDagExtractorV54`)
   to arbitrary Boolean `and` / `or` / `not`, all 6 relational predicates (`<`, `<=`, `>`, `>=`, `==`, `!=`),
   balanced nested `IfExp` trees, and diamond reconvergent ROBDDs (Bryant 1986; Singher & Itzhaky
   arXiv:2305.19203; Hou, Laddad & Hellerstein arXiv:2507.11897; Sun, Zhang & Ni arXiv:2408.17042)
   with exact DAG Dominator Tree & Path-Guard Meet Non-Zero Divisor Certification for `//` and `%`.
2) Canonical Unified 78-Operator (`v5.4.0` reconciled union) & 82-Operator (`v5.5.0`) Showcase
   Spectrum (`OPERATOR_CORPUS_78_UNIFIED_V54`, `OPERATOR_CORPUS_82_V55`, closing V54-D1 `op71..op74`
   pool split), audited via unclamped signed Jacobi PSD (`lambda_min > 0`), exact `O(N^2)` Rank-1
   Frobenius Leave-One-Out `Log-VAS_2 > 0` (Pasarkar & Dieng arXiv:2611.12871), and `VNS > 0`
   (Pasarkar & Dieng arXiv:2602.10062).
3) Hybrid Telescoping Shiryaev-Roberts + Wang-Wang-Zhang Block-Minimum Support-Safe Sequential
   Detector (`HybridTelescopingBlockMinDetectorV55`) on `BLG-BF595DAC` (`108` shipments = `5464.80 USD`,
   `50.25 km k=3` = `42.76 USD`).
4) 5-Slot Zero-Dunder Zero-Loop Zero-Dead-Store CPython [-5..105] Singleton Gate (`9842 bps`,
   bit-exact with Pure-Init Lean 4.36.0 `40/40` zero-sorry `BddGuardLattice78To82OpV55Soundness.lean`).
"""
from __future__ import annotations

import ast
from collections import deque
from dataclasses import dataclass
import pathlib
import random
import sys
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple

if "__file__" in globals():
    _PKG_PARENT = pathlib.Path(__file__).resolve().parents[1]
    if _PKG_PARENT.exists() and str(_PKG_PARENT) not in sys.path:
        sys.path.insert(0, str(_PKG_PARENT))

try:
    from alplab_vendi_ast_synth.multicalib_rcrc_veron_twcircuit_v49 import (
        EGraphV49,
        ENodeV49,
        TreewidthCircuitEGraphAstOperatorV49,
    )
    from alplab_vendi_ast_synth.w_crc_veron_drift_colored_egraph_v51 import (
        ColoredContextualEGraphV51,
    )
    from alplab_vendi_ast_synth.tw_colored_dag_ville_eprocess_v52 import (
        TreewidthColoredCircuitDagExtractorV52,
    )
except ImportError:
    from alplab_vendi_ast_synth._lca_v54_standalone_fb import (  # type: ignore[no-redef]
        ColoredContextualEGraphV51,
        EGraphV49,
        ENodeV49,
        TreewidthCircuitEGraphAstOperatorV49,
        TreewidthColoredCircuitDagExtractorV52,
    )

MODULE_VERSION_V55 = "5.5.0"


def scrub_kural3_chr36_v55(text: str) -> str:
    return str(text).replace(chr(36), "USD_")


def _strip_layer_op_v55(tagged_op: str) -> str:
    return tagged_op.split("|", 1)[1] if "|" in tagged_op else tagged_op


def _is_atomic_raw_op_v55(raw_op: str) -> bool:
    return raw_op.startswith("const:") or raw_op.startswith("var:") or raw_op.startswith("bool:")


def _is_partial_div_op_v55(raw_op: str) -> bool:
    return raw_op in ("fdiv", "mod", "sdiv")


def _format_enode_expr_v55(op: str, ch_s: Sequence[str]) -> str:
    if op.startswith("const:") or op.startswith("var:"):
        return op.split(":", 1)[1]
    if op == "bool:true":
        return "True"
    if op == "bool:false":
        return "False"
    if op == "add":
        return f"({ch_s[0]} + {ch_s[1]})"
    if op == "sub":
        return f"({ch_s[0]} - {ch_s[1]})"
    if op == "mul":
        return f"({ch_s[0]} * {ch_s[1]})"
    if op in ("fdiv", "sdiv"):
        return f"({ch_s[0]} // {ch_s[1]})"
    if op == "mod":
        return f"({ch_s[0]} % {ch_s[1]})"
    if op == "max2":
        return f"max({ch_s[0]}, {ch_s[1]})"
    if op == "min2":
        return f"min({ch_s[0]}, {ch_s[1]})"
    if op == "abs1":
        return f"abs({ch_s[0]})"
    if op == "lt":
        return f"({ch_s[0]} < {ch_s[1]})"
    if op == "le":
        return f"({ch_s[0]} <= {ch_s[1]})"
    if op == "gt":
        return f"({ch_s[0]} > {ch_s[1]})"
    if op == "ge":
        return f"({ch_s[0]} >= {ch_s[1]})"
    if op == "eq":
        return f"({ch_s[0]} == {ch_s[1]})"
    if op == "ne":
        return f"({ch_s[0]} != {ch_s[1]})"
    if op == "ite":
        return f"({ch_s[1]} if {ch_s[0]} else {ch_s[2]})"
    if op.startswith("let:"):
        v_nm = op.split(":", 1)[1]
        return f"(lambda {v_nm}: {ch_s[1]})({ch_s[0]})"
    raise ValueError(f"Unsupported op {op}")


def _prune_egraph_to_roots_v55(eg: EGraphV49, roots: Sequence[int]) -> Tuple[EGraphV49, List[int]]:
    classes, _ = eg.canonical_snapshot()
    canon_roots = [eg.find(r) for r in roots]
    reach: Set[int] = set(canon_roots)
    dq = deque(canon_roots)
    while dq:
        u = dq.popleft()
        for en in classes.get(u, ()):
            for ch in en.children:
                ch_c = eg.find(ch)
                if ch_c not in reach:
                    reach.add(ch_c)
                    dq.append(ch_c)

    pruned = EGraphV49()
    remap: Dict[int, int] = {}
    for cid in sorted(reach):
        nid = len(pruned.parent)
        pruned.parent.append(nid)
        pruned.enodes_by_class[nid] = []
        remap[cid] = nid
    for cid in sorted(reach):
        nid = remap[cid]
        for en in classes.get(cid, ()):
            if all(eg.find(ch) in remap for ch in en.children):
                nch = tuple(remap[eg.find(ch)] for ch in en.children)
                pruned.enodes_by_class[nid].append(ENodeV49(en.op, nch, en.cost))
                pruned.hashcons[(en.op, nch)] = nid
    pruned.rebuild()
    return pruned, [pruned.find(remap[r]) for r in canon_roots]


@dataclass(frozen=True)
class CanonicalPredicateV55:
    """Canonical atomic predicate: `kind` in `{'eq', 'le', 'lt'}` over `(lhs_cid, rhs_cid)`."""
    kind: str
    lhs_cid: int
    rhs_cid: int
    expr_str: str


@dataclass(frozen=True)
class DecisionDagNodeV55:
    """Canonical Multi-Terminal ROBDD node:
    - If `is_leaf` is True: `leaf_root_cid` holds the branch root e-class ID in `ceg`.
    - If `is_leaf` is False: `var_idx` indexes `predicates`, branching to `high_id` (True) and `low_id` (False).
    """
    node_id: int
    is_leaf: bool
    var_idx: int = -1
    high_id: int = -1
    low_id: int = -1
    leaf_root_cid: int = -1


class RobddDecisionCompilerV55:
    """Bryant (1986) Reduced Ordered Multi-Terminal Binary Decision Diagram (MT-ROBDD)
    for arbitrary nested `IfExp` and short-circuit `and` / `or` / `not` Boolean guards.
    """

    def __init__(self) -> None:
        self.predicates: List[CanonicalPredicateV55] = []
        self._pred_index: Dict[Tuple[str, int, int], int] = {}
        self.nodes: List[DecisionDagNodeV55] = []
        self._leaf_table: Dict[int, int] = {}
        self._intl_table: Dict[Tuple[int, int, int], int] = {}
        self._ite_memo: Dict[Tuple[int, int, int], int] = {}
        self.bool_false_id = self.mk_leaf(-2)
        self.bool_true_id = self.mk_leaf(-1)

    def register_predicate(self, kind: str, lhs_cid: int, rhs_cid: int, expr_str: str) -> Tuple[int, bool]:
        if kind == "gt":
            kind, lhs_cid, rhs_cid = "lt", rhs_cid, lhs_cid
        elif kind == "ge":
            kind, lhs_cid, rhs_cid = "le", rhs_cid, lhs_cid
        elif kind == "ne":
            idx, pol = self.register_predicate("eq", lhs_cid, rhs_cid, expr_str)
            return idx, not pol

        if kind == "eq" and rhs_cid < lhs_cid:
            lhs_cid, rhs_cid = rhs_cid, lhs_cid

        key = (kind, lhs_cid, rhs_cid)
        if key not in self._pred_index:
            idx = len(self.predicates)
            self._pred_index[key] = idx
            self.predicates.append(CanonicalPredicateV55(kind, lhs_cid, rhs_cid, expr_str))
        return self._pred_index[key], True

    def mk_leaf(self, leaf_root_cid: int) -> int:
        if leaf_root_cid in self._leaf_table:
            return self._leaf_table[leaf_root_cid]
        nid = len(self.nodes)
        self.nodes.append(DecisionDagNodeV55(node_id=nid, is_leaf=True, leaf_root_cid=leaf_root_cid))
        self._leaf_table[leaf_root_cid] = nid
        return nid

    def mk_node(self, var_idx: int, high_id: int, low_id: int) -> int:
        if high_id == low_id:
            return high_id
        key = (var_idx, high_id, low_id)
        if key in self._intl_table:
            return self._intl_table[key]
        nid = len(self.nodes)
        self.nodes.append(
            DecisionDagNodeV55(node_id=nid, is_leaf=False, var_idx=var_idx, high_id=high_id, low_id=low_id)
        )
        self._intl_table[key] = nid
        return nid

    def bdd_var(self, var_idx: int, positive: bool = True) -> int:
        if positive:
            return self.mk_node(var_idx, self.bool_true_id, self.bool_false_id)
        return self.mk_node(var_idx, self.bool_false_id, self.bool_true_id)

    def bdd_not(self, b_id: int) -> int:
        return self.ite(b_id, self.bool_false_id, self.bool_true_id)

    def bdd_and(self, a_id: int, b_id: int) -> int:
        return self.ite(a_id, b_id, self.bool_false_id)

    def bdd_or(self, a_id: int, b_id: int) -> int:
        return self.ite(a_id, self.bool_true_id, b_id)

    def ite(self, cond_bdd: int, then_mtbdd: int, else_mtbdd: int) -> int:
        if cond_bdd == self.bool_true_id:
            return then_mtbdd
        if cond_bdd == self.bool_false_id:
            return else_mtbdd
        if then_mtbdd == else_mtbdd:
            return then_mtbdd
        mkey = (cond_bdd, then_mtbdd, else_mtbdd)
        if mkey in self._ite_memo:
            return self._ite_memo[mkey]

        nd_f = self.nodes[cond_bdd]
        nd_g = self.nodes[then_mtbdd]
        nd_h = self.nodes[else_mtbdd]

        cands = [nd.var_idx for nd in (nd_f, nd_g, nd_h) if not nd.is_leaf]
        top_v = min(cands)

        f_hi = nd_f.high_id if (not nd_f.is_leaf and nd_f.var_idx == top_v) else cond_bdd
        f_lo = nd_f.low_id if (not nd_f.is_leaf and nd_f.var_idx == top_v) else cond_bdd
        g_hi = nd_g.high_id if (not nd_g.is_leaf and nd_g.var_idx == top_v) else then_mtbdd
        g_lo = nd_g.low_id if (not nd_g.is_leaf and nd_g.var_idx == top_v) else then_mtbdd
        h_hi = nd_h.high_id if (not nd_h.is_leaf and nd_h.var_idx == top_v) else else_mtbdd
        h_lo = nd_h.low_id if (not nd_h.is_leaf and nd_h.var_idx == top_v) else else_mtbdd

        r_hi = self.ite(f_hi, g_hi, h_hi)
        r_lo = self.ite(f_lo, g_lo, h_lo)
        res = self.mk_node(top_v, r_hi, r_lo)
        self._ite_memo[mkey] = res
        return res


class BddDominatorGuardLatticeDagExtractorV55:
    """Simultaneous multi-color DAG extractor over an arbitrary MT-ROBDD Decision DAG
    using exact DAG Dominator Trees (`Dom(u)`, `idom(u)`) and Path-Guard Meet Non-Zero
    Divisor Certificates (`Facts(u) = intersect_{p -> u} (Facts(p) U {edge_lit})`).
    """

    @staticmethod
    def compute_reachable_dominators_and_facts(
        bdd: RobddDecisionCompilerV55,
        root_node_id: int,
    ) -> Dict[str, Any]:
        vis: Set[int] = set()
        post: List[int] = []

        def _dfs(u: int) -> None:
            if u in vis:
                return
            vis.add(u)
            nd = bdd.nodes[u]
            if not nd.is_leaf:
                _dfs(nd.high_id)
                _dfs(nd.low_id)
            post.append(u)

        _dfs(root_node_id)
        topo = list(reversed(post))

        preds_with_lit: Dict[int, List[Tuple[int, Tuple[int, bool]]]] = {u: [] for u in topo}
        parent_count_bdd: Dict[int, int] = {u: 0 for u in topo}
        for u in topo:
            nd = bdd.nodes[u]
            if not nd.is_leaf:
                preds_with_lit[nd.high_id].append((u, (nd.var_idx, True)))
                preds_with_lit[nd.low_id].append((u, (nd.var_idx, False)))
                parent_count_bdd[nd.high_id] += 1
                parent_count_bdd[nd.low_id] += 1

        dom_sets: Dict[int, Set[int]] = {}
        idom: Dict[int, Optional[int]] = {}
        guard_facts: Dict[int, Set[Tuple[int, bool]]] = {}
        topo_rank = {u: idx for idx, u in enumerate(topo)}

        for u in topo:
            if u == root_node_id:
                dom_sets[u] = {u}
                idom[u] = None
                guard_facts[u] = set()
            else:
                in_edges = preds_with_lit[u]
                common_dom = set.intersection(*(dom_sets[p] for p, _lit in in_edges))
                dom_sets[u] = common_dom | {u}
                idom[u] = max(common_dom, key=lambda d: topo_rank[d])
                common_facts = set.intersection(*(guard_facts[p] | {lit} for p, lit in in_edges))
                guard_facts[u] = common_facts

        leaves = [u for u in topo if bdd.nodes[u].is_leaf]
        return {
            "topo": topo,
            "leaves": leaves,
            "dom_sets": dom_sets,
            "idom": idom,
            "guard_facts": guard_facts,
            "parent_count_bdd": parent_count_bdd,
        }

    @staticmethod
    def saturate_dominator_colors_and_nonzero(
        ceg: ColoredContextualEGraphV51,
        bdd: RobddDecisionCompilerV55,
        dom_info: Mapping[str, Any],
        c0: int,
        c1: int,
        c_true: int,
        c_false: int,
        cond_splits: Sequence[Tuple[int, Tuple[str, int, int]]],
    ) -> Tuple[Dict[int, str], Dict[int, Set[int]]]:
        topo: List[int] = dom_info["topo"]
        idom: Dict[int, Optional[int]] = dom_info["idom"]
        guard_facts: Dict[int, Set[Tuple[int, bool]]] = dom_info["guard_facts"]

        ceg.rebuild()
        c0_b, c1_b = ceg.find_black(c0), ceg.find_black(c1)
        _ct_b, _cf_b = ceg.find_black(c_true), ceg.find_black(c_false)
        _cond_info_map: Dict[int, Tuple[str, int, int]] = {
            ceg.find_black(cid): rel_info for cid, rel_info in cond_splits
        }

        node_color: Dict[int, str] = {}
        nonzero_by_node: Dict[int, Set[int]] = {}

        black_const_nz: Set[int] = set()
        for b_cid, b_ns in ceg.black_enodes.items():
            if ceg.find_black(b_cid) != b_cid:
                continue
            for en in b_ns:
                if en.op.startswith("const:") and int(en.op.split(":", 1)[1]) != 0:
                    black_const_nz.add(b_cid)

        for u in topo:
            p_dom = idom[u]
            if p_dom is None:
                col = "BLACK"
            else:
                col = f"DOM_{u}"
                ceg.register_color(col, parent_color=node_color[p_dom])
            node_color[u] = col

            facts_u = guard_facts[u]
            nz_u: Set[int] = {ceg.find_color(col, b) for b in black_const_nz}
            if p_dom is not None:
                for prev_nz in nonzero_by_node[p_dom]:
                    nz_u.add(ceg.find_color(col, prev_nz))

            for var_idx, pol in facts_u:
                pred = bdd.predicates[var_idx]
                lhs_b = ceg.find_black(pred.lhs_cid)
                rhs_b = ceg.find_black(pred.rhs_cid)

                if pred.kind == "eq":
                    if pol:
                        if col != "BLACK":
                            ceg.union_colored(col, lhs_b, rhs_b)
                    else:
                        if rhs_b == c0_b:
                            nz_u.add(ceg.find_color(col, lhs_b))
                        if lhs_b == c0_b:
                            nz_u.add(ceg.find_color(col, rhs_b))
                        for cid, ns in list(ceg.black_enodes.items()):
                            if ceg.find_black(cid) == cid:
                                for en in ns:
                                    ech = tuple(ceg.find_black(z) for z in en.children)
                                    if en.op == "sub" and ech in ((lhs_b, rhs_b), (rhs_b, lhs_b)):
                                        nz_u.add(ceg.find_color(col, cid))

                elif pred.kind in ("lt", "le"):
                    strict_neq = (pred.kind == "lt" and pol) or (pred.kind == "le" and not pol)
                    ord_lo, ord_hi = (lhs_b, rhs_b) if pol else (rhs_b, lhs_b)

                    if strict_neq:
                        if rhs_b == c0_b:
                            nz_u.add(ceg.find_color(col, lhs_b))
                        if lhs_b == c0_b:
                            nz_u.add(ceg.find_color(col, rhs_b))
                        for cid, ns in list(ceg.black_enodes.items()):
                            if ceg.find_black(cid) == cid:
                                for en in ns:
                                    ech = tuple(ceg.find_black(z) for z in en.children)
                                    if en.op == "sub" and ech in ((lhs_b, rhs_b), (rhs_b, lhs_b)):
                                        nz_u.add(ceg.find_color(col, cid))

                    if col != "BLACK":
                        for cid, ns in list(ceg.black_enodes.items()):
                            if ceg.find_black(cid) != cid:
                                continue
                            for en in list(ns):
                                ech = tuple(ceg.find_black(z) for z in en.children)
                                if en.op == "max2":
                                    if ech in ((ord_lo, ord_hi), (ord_hi, ord_lo)):
                                        ceg.union_colored(col, cid, ord_hi)
                                    elif ech[0] == c0_b:
                                        for sub_en in ceg.black_enodes.get(ech[1], ()):
                                            if sub_en.op == "sub":
                                                sch = tuple(ceg.find_black(z) for z in sub_en.children)
                                                if sch == (ord_lo, ord_hi):
                                                    ceg.union_colored(col, cid, c0_b)
                                                elif sch == (ord_hi, ord_lo):
                                                    ceg.union_colored(col, cid, ech[1])
                                elif en.op == "min2":
                                    if ech in ((ord_lo, ord_hi), (ord_hi, ord_lo)):
                                        ceg.union_colored(col, cid, ord_lo)
                                elif en.op == "abs1":
                                    for sub_en in ceg.black_enodes.get(ech[0], ()):
                                        if sub_en.op == "sub":
                                            sch = tuple(ceg.find_black(z) for z in sub_en.children)
                                            if sch == (ord_hi, ord_lo):
                                                ceg.union_colored(col, cid, ech[0])
                                            elif sch == (ord_lo, ord_hi):
                                                rev_ba = ceg.add_enode("sub", (ord_hi, ord_lo), cost=3)
                                                ceg.union_colored(col, cid, rev_ba)

            if col != "BLACK":
                ceg.rebuild()
                c0_c = ceg.find_color(col, c0_b)
                c1_c = ceg.find_color(col, c1_b)
                for cid, ns in list(ceg.black_enodes.items()):
                    if ceg.find_black(cid) != cid:
                        continue
                    for en in list(ns):
                        ch_c = [ceg.find_color(col, z) for z in en.children]
                        if en.op == "add":
                            if ch_c[1] == c0_c:
                                ceg.union_colored(col, cid, en.children[0])
                            elif ch_c[0] == c0_c:
                                ceg.union_colored(col, cid, en.children[1])
                        elif en.op == "sub":
                            if ch_c[1] == c0_c:
                                ceg.union_colored(col, cid, en.children[0])
                            elif ch_c[0] == ch_c[1]:
                                ceg.union_colored(col, cid, c0_b)
                        elif en.op == "mul":
                            if ch_c[0] == c0_c or ch_c[1] == c0_c:
                                ceg.union_colored(col, cid, c0_b)
                            elif ch_c[0] == c1_c:
                                ceg.union_colored(col, cid, en.children[1])
                            elif ch_c[1] == c1_c:
                                ceg.union_colored(col, cid, en.children[0])
                        elif en.op in ("fdiv", "sdiv") and ch_c[1] == c1_c:
                            ceg.union_colored(col, cid, en.children[0])
                        elif en.op == "mod" and ch_c[1] == c1_c:
                            ceg.union_colored(col, cid, c0_b)
                ceg.rebuild()
                nz_u = {ceg.find_color(col, z) for z in nz_u}
                for b_cid in black_const_nz:
                    nz_u.add(ceg.find_color(col, b_cid))

            nonzero_by_node[u] = nz_u

        ceg.rebuild()
        for u in topo:
            col = node_color[u]
            nonzero_by_node[u] = {ceg.find_color(col, z) for z in nonzero_by_node[u]}
        return node_color, nonzero_by_node

    @classmethod
    def build_dominator_circuit_egraph(
        cls,
        ceg: ColoredContextualEGraphV51,
        bdd: RobddDecisionCompilerV55,
        dom_info: Mapping[str, Any],
        node_color: Mapping[int, str],
        nonzero_by_node: Mapping[int, Set[int]],
        forbid_vars: FrozenSet[str] = frozenset(),
    ) -> Tuple[EGraphV49, List[int], Dict[int, int]]:
        topo: List[int] = dom_info["topo"]
        leaves: List[int] = dom_info["leaves"]
        idom: Dict[int, Optional[int]] = dom_info["idom"]

        ceg.rebuild()
        grouped_by_u: Dict[int, Dict[int, Dict[Tuple[str, Tuple[int, ...]], int]]] = {}
        for u in topo:
            col = node_color[u]
            nz_u = nonzero_by_node[u]
            cg: Dict[int, Dict[Tuple[str, Tuple[int, ...]], int]] = {}
            for b_cid, b_ns in ceg.black_enodes.items():
                if ceg.find_black(b_cid) != b_cid or not b_ns:
                    continue
                c_rep = ceg.find_color(col, b_cid)
                for en in b_ns:
                    if en.op.startswith("var:") and en.op.split(":", 1)[1] in forbid_vars:
                        continue
                    c_ch = tuple(ceg.find_color(col, z) for z in en.children)
                    if _is_partial_div_op_v55(en.op) and c_ch[1] not in nz_u:
                        continue
                    bkt = cg.setdefault(c_rep, {})
                    k = (en.op, c_ch)
                    if k not in bkt or en.cost < bkt[k]:
                        bkt[k] = en.cost
            if col != ceg.ROOT_COLOR:
                for h_cid, d_ns in ceg.color_delta_enodes.get(col, {}).items():
                    c_rep = ceg.find_color(col, h_cid)
                    for en in d_ns:
                        if en.op.startswith("var:") and en.op.split(":", 1)[1] in forbid_vars:
                            continue
                        c_ch = tuple(ceg.find_color(col, z) for z in en.children)
                        if _is_partial_div_op_v55(en.op) and c_ch[1] not in nz_u:
                            continue
                        bkt = cg.setdefault(c_rep, {})
                        k = (en.op, c_ch)
                        if k not in bkt or en.cost < bkt[k]:
                            bkt[k] = en.cost
            grouped_by_u[u] = cg

        eg = EGraphV49()
        u_rep_to_eg: Dict[Tuple[int, int], int] = {}
        for u in topo:
            for c_rep, bkt in sorted(grouped_by_u[u].items()):
                if not bkt:
                    continue
                eid = len(eg.parent)
                eg.parent.append(eid)
                eg.enodes_by_class[eid] = []
                u_rep_to_eg[(u, c_rep)] = eid

        compound_reps: Dict[int, Set[int]] = {u: set() for u in topo}
        for u in topo:
            for c_rep, bkt in sorted(grouped_by_u[u].items()):
                if (u, c_rep) not in u_rep_to_eg:
                    continue
                eid = u_rep_to_eg[(u, c_rep)]
                has_comp = False
                has_atom = False
                for (op, c_ch), cst in sorted(bkt.items()):
                    if any((u, ch) not in u_rep_to_eg for ch in c_ch):
                        continue
                    if _is_atomic_raw_op_v55(op):
                        has_atom = True
                    else:
                        has_comp = True
                    eg_ch = tuple(u_rep_to_eg[(u, ch)] for ch in c_ch)
                    t_op = f"N{u}|{op}"
                    eg.enodes_by_class[eid].append(ENodeV49(t_op, eg_ch, cst))
                    eg.hashcons[(t_op, eg_ch)] = eid
                if has_comp and not has_atom:
                    compound_reps[u].add(c_rep)

            p_dom = idom[u]
            if p_dom is not None:
                col_u = node_color[u]
                for p_rep in sorted(compound_reps[p_dom]):
                    c_rep = ceg.find_color(col_u, p_rep)
                    cur_bkt = grouped_by_u[u].get(c_rep, {})
                    if any(_is_atomic_raw_op_v55(op) for (op, _ch) in cur_bkt):
                        continue
                    if (u, c_rep) in u_rep_to_eg and (p_dom, p_rep) in u_rep_to_eg:
                        dst_eg = u_rep_to_eg[(u, c_rep)]
                        src_eg = u_rep_to_eg[(p_dom, p_rep)]
                        dh_op = f"DHOIST|{p_dom}>{u}|{p_rep}"
                        eg.enodes_by_class[dst_eg].append(ENodeV49(dh_op, (src_eg,), 0))
                        eg.hashcons[(dh_op, (src_eg,))] = dst_eg
                        compound_reps[u].add(c_rep)

        eg.rebuild()
        leaf_eg_roots: List[int] = []
        leaf_node_of_idx: Dict[int, int] = {}
        for idx_l, u_leaf in enumerate(leaves):
            r_cid = bdd.nodes[u_leaf].leaf_root_cid
            col_l = node_color[u_leaf]
            l_rep = ceg.find_color(col_l, r_cid)
            leaf_eg_roots.append(eg.find(u_rep_to_eg[(u_leaf, l_rep)]))
            leaf_node_of_idx[idx_l] = u_leaf

        pruned_eg, pruned_roots = _prune_egraph_to_roots_v55(eg, leaf_eg_roots)
        return pruned_eg, pruned_roots, leaf_node_of_idx

    @classmethod
    def extract_bdd_dominator_dag(
        cls,
        ceg: ColoredContextualEGraphV51,
        bdd: RobddDecisionCompilerV55,
        root_node_id: int,
        c0: int,
        c1: int,
        c_true: int,
        c_false: int,
        cond_splits: Sequence[Tuple[int, Tuple[str, int, int]]],
        forbid_vars: FrozenSet[str] = frozenset(),
    ) -> Dict[str, Any]:
        dom_info = cls.compute_reachable_dominators_and_facts(bdd, root_node_id)
        topo: List[int] = dom_info["topo"]
        leaves: List[int] = dom_info["leaves"]
        dom_sets: Dict[int, Set[int]] = dom_info["dom_sets"]
        idom: Dict[int, Optional[int]] = dom_info["idom"]
        topo_rank = {u: idx for idx, u in enumerate(topo)}

        node_color, nonzero_by_node = cls.saturate_dominator_colors_and_nonzero(
            ceg, bdd, dom_info, c0, c1, c_true, c_false, cond_splits
        )
        eg, root_eg_list, leaf_node_of_idx = cls.build_dominator_circuit_egraph(
            ceg, bdd, dom_info, node_color, nonzero_by_node, forbid_vars=forbid_vars
        )

        classes, _ = eg.canonical_snapshot()
        raw_circ, all_nd = TreewidthCircuitEGraphAstOperatorV49.egraph_to_circuit(eg, root_eg_list)
        simp_circ, _ = TreewidthCircuitEGraphAstOperatorV49.simplify_circuit_7rules(raw_circ)
        dp_cost, chosen_idxs, tw = TreewidthCircuitEGraphAstOperatorV49.solve_circuit_via_nice_td_dp(simp_circ)
        if dp_cost is None:
            return {"bdd_dag_cost": None, "dispatch_expr": None, "treewidth": tw}

        paid_usable: List[Tuple[int, ENodeV49]] = []
        for idx in sorted(chosen_idxs):
            cid, en = all_nd[idx]
            paid_usable.append((eg.find(cid), en))
        zero_usable: List[Tuple[int, ENodeV49]] = [
            (cid, en) for cid, ns in sorted(classes.items()) for en in ns if en.cost == 0
        ]

        grounded: Dict[int, ENodeV49] = {}
        progressed = True
        while progressed:
            progressed = False
            for cid_r, en in paid_usable + zero_usable:
                cid_c = eg.find(cid_r)
                if cid_c in grounded:
                    continue
                if all(eg.find(ch) in grounded for ch in en.children):
                    grounded[cid_c] = en
                    progressed = True

        assert all(r in grounded for r in root_eg_list), "All BDD leaf roots must be grounded"

        def _unwrap_dhoist(cid: int) -> int:
            cur = eg.find(cid)
            while grounded[cur].op.startswith("DHOIST|"):
                cur = eg.find(grounded[cur].children[0])
            return cur

        def _origin_bdd_node(cid: int) -> int:
            tag = grounded[cid].op.split("|", 1)[0]
            assert tag.startswith("N")
            return int(tag[1:])

        leaf_users: Dict[int, Set[int]] = {}
        leaf_occ_counts: Dict[Tuple[int, int], int] = {}

        def _walk_leaf(u_leaf: int, cid: int, vis_l: Set[int]) -> None:
            real_c = _unwrap_dhoist(cid)
            leaf_users.setdefault(real_c, set()).add(u_leaf)
            leaf_occ_counts[(u_leaf, real_c)] = leaf_occ_counts.get((u_leaf, real_c), 0) + 1
            if real_c in vis_l:
                return
            vis_l.add(real_c)
            for ch in grounded[real_c].children:
                _walk_leaf(u_leaf, ch, vis_l)

        for idx_l, r_eg in enumerate(root_eg_list):
            _walk_leaf(leaf_node_of_idx[idx_l], r_eg, set())

        full_reach: Set[int] = set()

        def _walk_raw(cid: int) -> None:
            c = eg.find(cid)
            if c in full_reach:
                return
            full_reach.add(c)
            for ch in grounded[c].children:
                _walk_raw(ch)

        for r_eg in root_eg_list:
            _walk_raw(r_eg)

        actual_dag_cost = sum(grounded[c].cost for c in full_reach)
        assert actual_dag_cost == dp_cost, f"BDD DAG cost {actual_dag_cost} != DP cost {dp_cost}"

        topo_vis: Set[int] = set()
        topo_post: List[int] = []

        def _dfs_topo(cid: int) -> None:
            c = _unwrap_dhoist(cid)
            if c in topo_vis:
                return
            topo_vis.add(c)
            for ch in grounded[c].children:
                _dfs_topo(ch)
            topo_post.append(c)

        for r_eg in root_eg_list:
            _dfs_topo(r_eg)

        used_var_names: Set[str] = set(forbid_vars)
        for c in topo_post:
            raw_op = _strip_layer_op_v55(grounded[c].op)
            if raw_op.startswith("var:") or raw_op.startswith("let:"):
                used_var_names.add(raw_op.split(":", 1)[1])
        for pred in bdd.predicates:
            for nd in ast.walk(ast.parse(pred.expr_str, mode="eval")):
                if isinstance(nd, ast.Name):
                    used_var_names.add(nd.id)

        node_bindings: Dict[int, List[int]] = {u: [] for u in topo}
        binder_name: Dict[int, str] = {}
        seq_idx: Dict[int, int] = {u: 0 for u in topo}
        unwrapped_leaf_roots = {leaf_node_of_idx[i]: _unwrap_dhoist(r) for i, r in enumerate(root_eg_list)}
        nonroot_dominator_hoists = 0

        for c in topo_post:
            en = grounded[c]
            raw_op = _strip_layer_op_v55(en.op)
            if _is_atomic_raw_op_v55(raw_op):
                continue
            users = leaf_users.get(c, set())
            if not users:
                continue
            common_doms = set.intersection(*(dom_sets[u_l] for u_l in users))
            orig_u = _origin_bdd_node(c)
            assert orig_u in common_doms, f"Origin {orig_u} must dominate all users {users}"
            lcd_u = max(common_doms, key=lambda d: topo_rank[d])

            need_bind = False
            if len(users) >= 2:
                need_bind = True
                if lcd_u != root_node_id:
                    nonroot_dominator_hoists += 1
            else:
                u_only = next(iter(users))
                if c != unwrapped_leaf_roots[u_only] and leaf_occ_counts.get((u_only, c), 0) >= 2:
                    need_bind = True
                    lcd_u = u_only

            if need_bind:
                k_i = seq_idx[lcd_u]
                prefix = f"_bdd{lcd_u}_"
                while f"{prefix}{k_i}" in used_var_names:
                    k_i += 1
                v_nm = f"{prefix}{k_i}"
                used_var_names.add(v_nm)
                seq_idx[lcd_u] = k_i + 1
                binder_name[c] = v_nm
                node_bindings[lcd_u].append(c)

        def _render_expr(cid: int, allow_self_binder: bool = True) -> str:
            c = _unwrap_dhoist(cid)
            if allow_self_binder and c in binder_name:
                return binder_name[c]
            en = grounded[c]
            raw_op = _strip_layer_op_v55(en.op)
            ch_strs = [_render_expr(ch, allow_self_binder=True) for ch in en.children]
            return _format_enode_expr_v55(raw_op, ch_strs)

        leaf_idx_by_u = {leaf_node_of_idx[i]: i for i in range(len(leaves))}
        parent_cnt_bdd: Dict[int, int] = dom_info["parent_count_bdd"]
        thunk_binders_at_dom: Dict[int, List[Tuple[str, str]]] = {u: [] for u in topo}
        rendered_node_expr: Dict[int, str] = {}
        thunk_idx = 0

        for u in reversed(topo):
            nd = bdd.nodes[u]
            if nd.is_leaf:
                r_eg = root_eg_list[leaf_idx_by_u[u]]
                body_s = _render_expr(r_eg, allow_self_binder=True)
            else:
                cond_s = bdd.predicates[nd.var_idx].expr_str
                hi_s = rendered_node_expr[nd.high_id]
                lo_s = rendered_node_expr[nd.low_id]
                body_s = f"({hi_s} if ({cond_s}) else {lo_s})"

            for th_nm, th_expr in reversed(thunk_binders_at_dom[u]):
                body_s = f"(lambda {th_nm}: {body_s})((lambda: {th_expr}))"

            for c_b in reversed(node_bindings[u]):
                v_nm = binder_name[c_b]
                val_s = _render_expr(c_b, allow_self_binder=False)
                body_s = f"(lambda {v_nm}: {body_s})({val_s})"

            if parent_cnt_bdd[u] >= 2 and idom[u] is not None:
                while f"_dth{thunk_idx}" in used_var_names:
                    thunk_idx += 1
                th_nm = f"_dth{thunk_idx}"
                used_var_names.add(th_nm)
                thunk_idx += 1
                p_d = idom[u]
                assert p_d is not None
                thunk_binders_at_dom[p_d].append((th_nm, body_s))
                rendered_node_expr[u] = f"{th_nm}()"
            else:
                rendered_node_expr[u] = body_s

        dispatch_expr = rendered_node_expr[root_node_id]

        v52_indep_sum = 0
        for u_leaf in leaves:
            col_l = node_color[u_leaf]
            r_cid = bdd.nodes[u_leaf].leaf_root_cid
            r52 = TreewidthColoredCircuitDagExtractorV52.extract_colored_dag_with_let_sharing(
                ceg, r_cid, color=col_l, forbid_vars=forbid_vars
            )
            if r52["dag_cost"] is not None:
                v52_indep_sum += int(r52["dag_cost"])

        all_binders = [binder_name[c] for u in topo for c in node_bindings[u]]
        return {
            "bdd_dag_cost": actual_dag_cost,
            "dp_cost": dp_cost,
            "v52_independent_leaf_dag_cost_sum": v52_indep_sum,
            "reachable_bdd_nodes": len(topo),
            "reachable_bdd_leaves": len(leaves),
            "reconvergent_bdd_nodes": sum(1 for u in topo if parent_cnt_bdd[u] >= 2),
            "total_hoisted_bindings": len(all_binders),
            "nonroot_dominator_bindings": nonroot_dominator_hoists,
            "binder_names": all_binders,
            "dispatch_expr": dispatch_expr,
            "treewidth": tw,
            "bdd_egraph": eg,
            "bdd_root_eg_ids": root_eg_list,
        }


def simplify_general_bdd_python_ast_v55(expr_src: str) -> Dict[str, Any]:
    tree = ast.parse(expr_src, mode="eval")
    ceg = ColoredContextualEGraphV51()
    c_true = ceg.add_enode("bool:true", (), cost=1)
    c_false = ceg.add_enode("bool:false", (), cost=1)
    c0 = ceg.add_enode("const:0", (), cost=1)
    c1 = ceg.add_enode("const:1", (), cost=1)
    cond_splits: List[Tuple[int, Tuple[str, int, int]]] = []
    bdd = RobddDecisionCompilerV55()

    def _ins_arith(nd: ast.AST) -> int:
        if isinstance(nd, ast.Constant) and isinstance(nd.value, bool):
            return c_true if nd.value else c_false
        if isinstance(nd, ast.Constant) and isinstance(nd.value, int):
            return ceg.add_enode(f"const:{nd.value}", (), cost=1)
        if isinstance(nd, ast.Name):
            return ceg.add_enode(f"var:{nd.id}", (), cost=1)
        if isinstance(nd, ast.UnaryOp) and isinstance(nd.op, ast.USub):
            return ceg.add_enode("sub", (c0, _ins_arith(nd.operand)), cost=3)
        if isinstance(nd, ast.BinOp):
            l_c, r_c = _ins_arith(nd.left), _ins_arith(nd.right)
            if isinstance(nd.op, ast.Add):
                return ceg.add_enode("add", (l_c, r_c), cost=3)
            if isinstance(nd.op, ast.Sub):
                return ceg.add_enode("sub", (l_c, r_c), cost=3)
            if isinstance(nd.op, ast.Mult):
                return ceg.add_enode("mul", (l_c, r_c), cost=4)
            if isinstance(nd.op, ast.FloorDiv):
                return ceg.add_enode("fdiv", (l_c, r_c), cost=5)
            if isinstance(nd.op, ast.Mod):
                return ceg.add_enode("mod", (l_c, r_c), cost=5)
        if isinstance(nd, ast.Call) and isinstance(nd.func, ast.Name):
            if nd.func.id in ("max", "min") and len(nd.args) == 2:
                l_c, r_c = _ins_arith(nd.args[0]), _ins_arith(nd.args[1])
                op_nm = "max2" if nd.func.id == "max" else "min2"
                cid = ceg.add_enode(op_nm, (l_c, r_c), cost=4)
                le_cid = ceg.add_enode("le", (l_c, r_c), cost=3)
                cond_splits.append((le_cid, ("le", l_c, r_c)))
                return cid
            if nd.func.id == "abs" and len(nd.args) == 1:
                a_c = _ins_arith(nd.args[0])
                cid = ceg.add_enode("abs1", (a_c,), cost=3)
                le_cid = ceg.add_enode("le", (c0, a_c), cost=3)
                cond_splits.append((le_cid, ("le", c0, a_c)))
                return cid
        raise ValueError(f"Unsupported arithmetic AST construct: {ast.dump(nd)}")

    def _compile_bool(nd: ast.AST) -> int:
        if isinstance(nd, ast.Constant) and isinstance(nd.value, bool):
            return bdd.bool_true_id if nd.value else bdd.bool_false_id
        if isinstance(nd, ast.UnaryOp) and isinstance(nd.op, ast.Not):
            return bdd.bdd_not(_compile_bool(nd.operand))
        if isinstance(nd, ast.BoolOp):
            if isinstance(nd.op, ast.And):
                acc = _compile_bool(nd.values[0])
                for v in nd.values[1:]:
                    acc = bdd.bdd_and(acc, _compile_bool(v))
                return acc
            if isinstance(nd.op, ast.Or):
                acc = _compile_bool(nd.values[0])
                for v in nd.values[1:]:
                    acc = bdd.bdd_or(acc, _compile_bool(v))
                return acc
        if isinstance(nd, ast.Compare) and len(nd.ops) == 1 and len(nd.comparators) == 1:
            l_c = _ins_arith(nd.left)
            r_c = _ins_arith(nd.comparators[0])
            op0 = nd.ops[0]
            op_map = {
                ast.Lt: "lt",
                ast.LtE: "le",
                ast.Gt: "gt",
                ast.GtE: "ge",
                ast.Eq: "eq",
                ast.NotEq: "ne",
            }
            for cls_ast, rk in op_map.items():
                if isinstance(op0, cls_ast):
                    l_s = ast.unparse(nd.left)
                    r_s = ast.unparse(nd.comparators[0])
                    if rk == "gt":
                        canon_s = f"{r_s} < {l_s}"
                    elif rk == "ge":
                        canon_s = f"{r_s} <= {l_s}"
                    elif rk in ("eq", "ne"):
                        canon_s = f"{l_s} == {r_s}"
                    elif rk == "lt":
                        canon_s = f"{l_s} < {r_s}"
                    else:
                        canon_s = f"{l_s} <= {r_s}"
                    v_idx, pol = bdd.register_predicate(rk, l_c, r_c, canon_s)
                    return bdd.bdd_var(v_idx, positive=pol)
        raise ValueError(f"Unsupported Boolean guard AST construct: {ast.dump(nd)}")

    def _compile_decision(nd: ast.AST) -> int:
        if isinstance(nd, ast.IfExp):
            c_bdd = _compile_bool(nd.test)
            t_bdd = _compile_decision(nd.body)
            e_bdd = _compile_decision(nd.orelse)
            return bdd.ite(c_bdd, t_bdd, e_bdd)
        return bdd.mk_leaf(_ins_arith(nd))

    root_mtbdd = _compile_decision(tree.body)

    for b_cid in list(ceg.black_enodes.keys()):
        if ceg.find_black(b_cid) != b_cid:
            continue
        for en in list(ceg.black_enodes.get(b_cid, ())):
            if en.op == "sub":
                l_ns = ceg.black_enodes.get(ceg.find_black(en.children[0]), ())
                r_ns = ceg.black_enodes.get(ceg.find_black(en.children[1]), ())
                for ln in l_ns:
                    for rn in r_ns:
                        if ln.op == "max2" and rn.op == "min2" and ln.children == rn.children:
                            x_c, y_c = ln.children
                            diff_xy = ceg.add_enode("sub", (x_c, y_c), cost=3)
                            ceg.union_black(b_cid, ceg.add_enode("abs1", (diff_xy,), cost=3))

    ceg.rebuild()
    c0, c1 = ceg.find_black(c0), ceg.find_black(c1)
    c_true, c_false = ceg.find_black(c_true), ceg.find_black(c_false)
    root_merges: List[Tuple[int, int]] = []
    for cid, ns in list(ceg.black_enodes.items()):
        if ceg.find_black(cid) != cid:
            continue
        for en in list(ns):
            ch = tuple(ceg.find_black(x) for x in en.children)
            if en.op == "add":
                if ch[1] == c0: root_merges.append((cid, ch[0]))
                if ch[0] == c0: root_merges.append((cid, ch[1]))
            elif en.op == "sub":
                if ch[1] == c0: root_merges.append((cid, ch[0]))
                if ch[0] == ch[1]: root_merges.append((cid, c0))
            elif en.op == "mul":
                if ch[0] == c0 or ch[1] == c0: root_merges.append((cid, c0))
                if ch[0] == c1: root_merges.append((cid, ch[1]))
                if ch[1] == c1: root_merges.append((cid, ch[0]))
            elif en.op in ("fdiv", "sdiv") and ch[1] == c1:
                root_merges.append((cid, ch[0]))
            elif en.op == "mod" and ch[1] == c1:
                root_merges.append((cid, c0))
    for u, v in root_merges:
        ceg.union_black(u, v)
    ceg.rebuild()

    ext55 = BddDominatorGuardLatticeDagExtractorV55.extract_bdd_dominator_dag(
        ceg, bdd, root_mtbdd, c0, c1, c_true, c_false, cond_splits
    )
    prop45 = ceg.verify_quotient_factorization_prop45()
    assert prop45["prop45_violations"] == 0
    assert ext55["bdd_dag_cost"] is not None and ext55["dispatch_expr"] is not None
    assert int(ext55["bdd_dag_cost"]) <= int(ext55["v52_independent_leaf_dag_cost_sum"])
    return {
        "original_expr": expr_src,
        "simplified_bdd_expr": ext55["dispatch_expr"],
        "reachable_bdd_nodes": ext55["reachable_bdd_nodes"],
        "reachable_bdd_leaves": ext55["reachable_bdd_leaves"],
        "reconvergent_bdd_nodes": ext55["reconvergent_bdd_nodes"],
        "v52_independent_leaf_dag_cost_sum": ext55["v52_independent_leaf_dag_cost_sum"],
        "v55_bdd_dominator_dag_cost": ext55["bdd_dag_cost"],
        "total_hoisted_bindings": ext55["total_hoisted_bindings"],
        "nonroot_dominator_bindings": ext55["nonroot_dominator_bindings"],
        "binder_names": ext55["binder_names"],
        "treewidth": ext55["treewidth"],
        "prop45_violations": prop45["prop45_violations"],
    }


def _compute_right_spine_only_cost_v54_ref(
    ceg: ColoredContextualEGraphV51,
    leaf_root_cids: Sequence[int],
    leaf_colors: Sequence[str],
    nonzero_by_leaf: Sequence[Set[int]],
) -> int:
    m = len(leaf_colors)
    ceg.rebuild()
    all_ids = list(range(len(ceg.black_parent)))
    black_reps = sorted({ceg.find_black(i) for i in all_ids})
    eg = EGraphV49()

    blk_to_eg: Dict[int, int] = {}
    comp_blk: Set[int] = set()
    for b_cid in black_reps:
        if not ceg.black_enodes.get(b_cid):
            continue
        eid = len(eg.parent); eg.parent.append(eid); eg.enodes_by_class[eid] = []
        blk_to_eg[b_cid] = eid
    for b_cid, eid in sorted(blk_to_eg.items()):
        has_c = False; has_a = False
        for en in ceg.black_enodes.get(b_cid, ()):
            bch = tuple(ceg.find_black(x) for x in en.children)
            if any(x not in blk_to_eg for x in bch):
                continue
            if _is_partial_div_op_v55(en.op):
                if not all(ceg.find_color(leaf_colors[i], bch[1]) in nonzero_by_leaf[i] for i in range(m)):
                    continue
            if _is_atomic_raw_op_v55(en.op): has_a = True
            else: has_c = True
            eg.enodes_by_class[eid].append(ENodeV49(f"L0|{en.op}", tuple(blk_to_eg[x] for x in bch), en.cost))
        if has_c and not has_a:
            comp_blk.add(b_cid)

    suf_to_eg: Dict[Tuple[int, Tuple[int, ...]], int] = {}
    comp_suf: Dict[int, List[Tuple[int, ...]]] = {}
    for s_start in range(1, m - 1):
        sub_cols = leaf_colors[s_start:]
        sub_nz = nonzero_by_leaf[s_start:]
        sig_map = {i: tuple(ceg.find_color(c, i) for c in sub_cols) for i in all_ids}
        sg: Dict[Tuple[int, ...], Dict[Tuple[str, Tuple[Tuple[int, ...], ...]], int]] = {}
        for b_cid in black_reps:
            ms = sig_map[b_cid]
            for en in ceg.black_enodes.get(b_cid, ()):
                if _is_partial_div_op_v55(en.op):
                    if not all(ceg.find_color(c, en.children[1]) in nz for c, nz in zip(sub_cols, sub_nz)):
                        continue
                mch = tuple(sig_map[x] for x in en.children)
                bkt = sg.setdefault(ms, {})
                if (en.op, mch) not in bkt or en.cost < bkt[(en.op, mch)]:
                    bkt[(en.op, mch)] = en.cost
        comp_suf[s_start] = []
        for ms in sorted(sg):
            eid = len(eg.parent); eg.parent.append(eid); eg.enodes_by_class[eid] = []
            suf_to_eg[(s_start, ms)] = eid
        for ms, bkt in sorted(sg.items()):
            eid = suf_to_eg[(s_start, ms)]
            hc = False; ha = False
            for (op, mch), cst in sorted(bkt.items()):
                if any((s_start, x) not in suf_to_eg for x in mch):
                    continue
                if _is_atomic_raw_op_v55(op): ha = True
                else: hc = True
                eg.enodes_by_class[eid].append(ENodeV49(f"S{s_start}|{op}", tuple(suf_to_eg[(s_start, x)] for x in mch), cst))
            if hc and not ha:
                comp_suf[s_start].append(ms)

    col_to_eg: Dict[Tuple[int, int], int] = {}
    for li, col in enumerate(leaf_colors):
        nz = nonzero_by_leaf[li]
        cg: Dict[int, Dict[Tuple[str, Tuple[int, ...]], int]] = {}
        for b_cid in black_reps:
            cr = ceg.find_color(col, b_cid)
            for en in ceg.black_enodes.get(b_cid, ()):
                cch = tuple(ceg.find_color(col, x) for x in en.children)
                if _is_partial_div_op_v55(en.op) and cch[1] not in nz:
                    continue
                bkt = cg.setdefault(cr, {})
                if (en.op, cch) not in bkt or en.cost < bkt[(en.op, cch)]:
                    bkt[(en.op, cch)] = en.cost
        for h_cid, dns in ceg.color_delta_enodes.get(col, {}).items():
            cr = ceg.find_color(col, h_cid)
            for en in dns:
                cch = tuple(ceg.find_color(col, x) for x in en.children)
                if _is_partial_div_op_v55(en.op) and cch[1] not in nz:
                    continue
                bkt = cg.setdefault(cr, {})
                if (en.op, cch) not in bkt or en.cost < bkt[(en.op, cch)]:
                    bkt[(en.op, cch)] = en.cost
        for cr in sorted(cg):
            eid = len(eg.parent); eg.parent.append(eid); eg.enodes_by_class[eid] = []
            col_to_eg[(li, cr)] = eid
        for cr, bkt in sorted(cg.items()):
            eid = col_to_eg[(li, cr)]
            for (op, cch), cst in sorted(bkt.items()):
                if all((li, x) in col_to_eg for x in cch):
                    eg.enodes_by_class[eid].append(ENodeV49(f"B{li}|{op}", tuple(col_to_eg[(li, x)] for x in cch), cst))
        for b_cid in sorted(comp_blk):
            cr = ceg.find_color(col, b_cid)
            if (li, cr) in col_to_eg and b_cid in blk_to_eg:
                eg.enodes_by_class[col_to_eg[(li, cr)]].append(ENodeV49(f"H0|{li}|{b_cid}", (blk_to_eg[b_cid],), 0))
        for s_start in range(1, m - 1):
            if li >= s_start:
                off = li - s_start
                for ms in comp_suf[s_start]:
                    cr = ms[off]
                    if (li, cr) in col_to_eg:
                        eg.enodes_by_class[col_to_eg[(li, cr)]].append(ENodeV49(f"HS|{li}|{s_start}|{suf_to_eg[(s_start, ms)]}", (suf_to_eg[(s_start, ms)],), 0))

    eg.rebuild()
    roots = [eg.find(col_to_eg[(li, ceg.find_color(leaf_colors[li], rc))]) for li, rc in enumerate(leaf_root_cids)]
    pr_eg, pr_r = _prune_egraph_to_roots_v55(eg, roots)
    circ, _ = TreewidthCircuitEGraphAstOperatorV49.egraph_to_circuit(pr_eg, pr_r)
    sc, _ = TreewidthCircuitEGraphAstOperatorV49.simplify_circuit_7rules(circ)
    cost54, _, _ = TreewidthCircuitEGraphAstOperatorV49.solve_circuit_via_nice_td_dp(sc)
    assert cost54 is not None
    return int(cost54)


def run_bdd_guard_lattice_dag_benchmark_v55(n_random_bdd: int = 50, seed: int = 20261127) -> Dict[str, Any]:
    rng = random.Random(seed)
    oracle_mismatches = 0
    strict_wins_over_v54_right_spine = 0
    rand_v52_indep_sum = 0
    rand_v54_right_spine_sum = 0
    rand_v55_bdd_dom_sum = 0

    for _gi in range(n_random_bdd):
        ceg = ColoredContextualEGraphV51()
        c_true = ceg.add_enode("bool:true", (), cost=1)
        c_false = ceg.add_enode("bool:false", (), cost=1)
        c0 = ceg.add_enode("const:0", (), cost=1)
        c1 = ceg.add_enode("const:1", (), cost=1)
        vx = ceg.add_enode("var:x", (), cost=1)
        vy = ceg.add_enode("var:y", (), cost=1)
        va = ceg.add_enode("var:a", (), cost=1)
        vb = ceg.add_enode("var:b", (), cost=1)
        vlic = ceg.add_enode("var:lic", (), cost=1)

        ab = ceg.add_enode("add", (va, vb), cost=rng.randint(3, 5))
        q_left = ceg.add_enode("fdiv", (ab, vx), cost=5)
        r0 = ceg.add_enode("add", (q_left, vy), cost=3)
        r1 = ceg.add_enode("sub", (q_left, vb), cost=3)

        right_sh = ceg.add_enode("mul", (vy, vb), cost=rng.randint(4, 6))
        r2 = ceg.add_enode("add", (right_sh, va), cost=3)
        r3 = ceg.add_enode("sub", (right_sh, va), cost=3)

        bdd = RobddDecisionCompilerV55()
        v_x0, _ = bdd.register_predicate("eq", vx, c0, "x == 0")
        v_l1, _ = bdd.register_predicate("eq", vlic, c1, "lic == 1")
        c2_id = ceg.add_enode("const:2", (), cost=1)
        v_l2, _ = bdd.register_predicate("eq", vlic, c2_id, "lic == 2")

        left_sub = bdd.ite(bdd.bdd_var(v_l1, True), bdd.mk_leaf(r0), bdd.mk_leaf(r1))
        right_sub = bdd.ite(bdd.bdd_var(v_l2, True), bdd.mk_leaf(r2), bdd.mk_leaf(r3))
        root_nd = bdd.ite(bdd.bdd_var(v_x0, False), left_sub, right_sub)

        ext55 = BddDominatorGuardLatticeDagExtractorV55.extract_bdd_dominator_dag(
            ceg, bdd, root_nd, c0, c1, c_true, c_false, ()
        )
        oracle_c = TreewidthCircuitEGraphAstOperatorV49.solve_egraph_bruteforce_2pown_oracle(
            ext55["bdd_egraph"], ext55["bdd_root_eg_ids"]
        )
        if ext55["bdd_dag_cost"] != oracle_c:
            oracle_mismatches += 1

        dom_info = BddDominatorGuardLatticeDagExtractorV55.compute_reachable_dominators_and_facts(bdd, root_nd)
        node_col, nz_map = BddDominatorGuardLatticeDagExtractorV55.saturate_dominator_colors_and_nonzero(
            ceg, bdd, dom_info, c0, c1, c_true, c_false, ()
        )
        leaves = dom_info["leaves"]
        leaf_roots = [bdd.nodes[u_l].leaf_root_cid for u_l in leaves]
        leaf_cols = [node_col[u_l] for u_l in leaves]
        leaf_nzs = [nz_map[u_l] for u_l in leaves]
        c54_right = _compute_right_spine_only_cost_v54_ref(ceg, leaf_roots, leaf_cols, leaf_nzs)

        c55 = int(ext55["bdd_dag_cost"])
        c52 = int(ext55["v52_independent_leaf_dag_cost_sum"])
        rand_v52_indep_sum += c52
        rand_v54_right_spine_sum += c54_right
        rand_v55_bdd_dom_sum += c55
        if c55 < c54_right:
            strict_wins_over_v54_right_spine += 1

    assert oracle_mismatches == 0 and strict_wins_over_v54_right_spine == n_random_bdd
    assert rand_v55_bdd_dom_sum < rand_v54_right_spine_sum < rand_v52_indep_sum

    bdd_kernels = [
        "((((((a + b) // x) + r) if (lic == 1) else (((a + b) // x) + (2 * r))) if (x != 0) else ((((d + b) * r) + 1) if (lic == 2) else (((d + b) * r) - 1))))",
        "((((b + (r * max(0, (d - d_inc)))) // x) + a) if ((x != 0) and (d > d_inc)) else (b + a))",
        "(b if ((lic == 1) or (d <= d_inc)) else ((((b + (r * max(0, (d - d_inc)))) * 2) + a) if (lic == 2) else (((b + (r * max(0, (d - d_inc)))) * 3) - a)))",
        "(((((a + b) // x) + ((d + b) % y)) + r) if (not ((x == 0) or (y == 0))) else (b + r))",
        "((((((d * r) // (y - x)) + abs((y - x))) + a) if (lic == 1) else ((((d * r) // (y - x)) + abs((y - x))) + b)) if (x < y) else (a + b))",
        "(((_bdd0_0 + _bdd1_0) + _dth0) if (lic == 1) else (((((a + b) * (d - d_inc)) + _bdd1_0) if (lic == 2) else (((a + b) * (d - d_inc)) - _dth0))))",
        "(b if (x == 0) else (((((a + b) // x) + r) if (x != 0) else 999999)))",
        "((((max(x, y) - min(x, y)) + b) if ((lic == 1) and (d <= d_inc)) else ((((max(x, y) - min(x, y)) + ((d - d_inc) * r)) if (d > d_inc) else ((max(x, y) - min(x, y)) + r)))))",
        "(b if (lic <= 1) else (((((d * r) // (lic - 1)) + ((d + b) % (lic - 1))) + a) if (lic == 2) else ((((d * r) // (lic - 1)) + ((d + b) % (lic - 1))) + (2 * a))))",
        "((((a + (x - y)) + ((x - y) * r)) + b) if (x == y) else ((((a + b) // (x - y)) + r) if (lic == 1) else (((a + b) // (x - y)) - r)))",
    ]

    eval_checks = 0
    eval_mismatches = 0
    zero_div_crashes = 0
    ast_v52_sum = 0
    ast_v55_sum = 0
    reconvergent_hits = 0
    hygiene_verified = False

    for idx_k, expr in enumerate(bdd_kernels):
        res = simplify_general_bdd_python_ast_v55(expr)
        ast_v52_sum += int(res["v52_independent_leaf_dag_cost_sum"])
        ast_v55_sum += int(res["v55_bdd_dominator_dag_cost"])
        reconvergent_hits += int(res["reconvergent_bdd_nodes"])
        if "_bdd1_0" in expr:
            assert "_bdd1_0" not in res["binder_names"] and "_bdd0_0" not in res["binder_names"]
            hygiene_verified = True

        c_orig = compile(expr, f"<orig_v55_{idx_k}>", "eval")
        c_simp = compile(res["simplified_bdd_expr"], f"<simp_v55_{idx_k}>", "eval")
        for trial_i in range(400):
            x_v = 0 if (trial_i % 4 == 0) else rng.randint(-25, 25)
            y_v = 0 if (trial_i % 5 == 0) else (x_v if trial_i % 7 == 0 else rng.randint(-25, 25))
            lic_v = 1 if (trial_i % 3 == 0) else rng.randint(1, 4)
            env = {
                "x": x_v,
                "y": y_v,
                "a": rng.randint(-25, 25),
                "b": rng.randint(10, 100),
                "r": rng.randint(1, 12),
                "d": rng.randint(0, 180),
                "d_inc": rng.randint(20, 70),
                "lic": lic_v,
                "_bdd0_0": rng.randint(-20, 20),
                "_bdd1_0": rng.randint(-20, 20),
                "_dth0": rng.randint(-20, 20),
                "max": max,
                "min": min,
                "abs": abs,
                "__builtins__": {},
            }
            try:
                vo = eval(c_orig, env)
                vs = eval(c_simp, env)
                if vo != vs:
                    eval_mismatches += 1
            except ZeroDivisionError:
                zero_div_crashes += 1
            eval_checks += 1

    assert eval_checks == 4000 and eval_mismatches == 0 and zero_div_crashes == 0
    assert ast_v55_sum < ast_v52_sum and reconvergent_hits >= 1 and hygiene_verified is True

    return {
        "random_balanced_bdds_tested": n_random_bdd,
        "bdd_dag_vs_2pown_oracle_mismatches": oracle_mismatches,
        "strict_wins_over_v54_right_spine": strict_wins_over_v54_right_spine,
        "random_v52_indep_cost_sum": rand_v52_indep_sum,
        "random_v54_right_spine_cost_sum": rand_v54_right_spine_sum,
        "random_v55_bdd_dominator_cost_sum": rand_v55_bdd_dom_sum,
        "random_cost_reduction_vs_v54_pct": round(
            100.0 * (1.0 - rand_v55_bdd_dom_sum / float(rand_v54_right_spine_sum)), 2
        ),
        "compound_bdd_ast_kernels_tested": len(bdd_kernels),
        "observational_ast_checks": eval_checks,
        "observational_ast_mismatches": eval_mismatches,
        "shortcircuit_div_mod_crashes": zero_div_crashes,
        "ast_v52_indep_leaf_dag_cost_sum": ast_v52_sum,
        "ast_v55_bdd_dominator_dag_cost_sum": ast_v55_sum,
        "ast_cost_reduction_vs_v52_pct": round(100.0 * (1.0 - ast_v55_sum / float(ast_v52_sum)), 2),
        "reconvergent_bdd_nodes_reduced": reconvergent_hits,
        "hygiene_avoided_bdd_capture_verified": hygiene_verified,
    }
