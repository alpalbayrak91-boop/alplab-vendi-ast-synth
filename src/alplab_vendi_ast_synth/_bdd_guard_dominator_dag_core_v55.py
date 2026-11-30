# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""General BDD / Guard-DAG Immediate Dominator & Must-Nonzero Short-Circuit Extractor for v5.5.0 (closing V54-D2)."""
from __future__ import annotations

import ast
from collections import deque
import dataclasses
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
    from alplab_vendi_ast_synth.tw_colored_dag_ville_eprocess_v52 import (
        TreewidthColoredCircuitDagExtractorV52,
    )
    from alplab_vendi_ast_synth.w_crc_veron_drift_colored_egraph_v51 import (
        ColoredContextualEGraphV51,
    )
except ImportError:
    from alplab_vendi_ast_synth._bdd_v55_standalone_fb import (  # type: ignore[no-redef]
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
    if "|" in tagged_op:
        return tagged_op.split("|", 1)[1]
    return tagged_op


def _is_atomic_raw_op_v55(raw_op: str) -> bool:
    return raw_op.startswith("const:") or raw_op.startswith("var:") or raw_op.startswith("bool:")


def _is_partial_div_op_v55(raw_op: str) -> bool:
    return raw_op in ("sdiv", "fdiv", "mod")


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
    if op in ("sdiv", "fdiv"):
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


@dataclasses.dataclass(frozen=True)
class BddNodeV55:
    node_id: int
    kind: str  # "leaf" or "dec"
    leaf_cid: int = -1
    cond_cid: int = -1
    cond_str: str = ""
    hi_id: int = -1
    lo_id: int = -1


class BddGuardDominatorColoredDagExtractorV55:
    """Generalizes linear m-branch spines (`v5.4.0`) to reduced hash-consed Boolean Decision
    Diagrams / Guard DAGs (`and`, `or`, `not`, nested `IfExp` in both branches, reconvergent
    diamonds) with Cooper-Harvey-Kennedy immediate dominators (`idom`) and path-intersected
    `must_nonzero` short-circuit `sdiv`/`mod` safety certification.
    """

    @staticmethod
    def compute_dominator_tree(
        root_id: int,
        bdd_nodes: Mapping[int, BddNodeV55],
    ) -> Dict[str, Any]:
        vis: Set[int] = set()
        post: List[int] = []
        preds: Dict[int, List[int]] = {root_id: []}
        in_edges: Dict[int, List[Tuple[int, bool]]] = {root_id: []}

        def _dfs(u: int) -> None:
            if u in vis:
                return
            vis.add(u)
            nd = bdd_nodes[u]
            if nd.kind == "dec":
                for branch_val, nxt in ((True, nd.hi_id), (False, nd.lo_id)):
                    preds.setdefault(nxt, [])
                    if u not in preds[nxt]:
                        preds[nxt].append(u)
                    in_edges.setdefault(nxt, []).append((u, branch_val))
                    _dfs(nxt)
            post.append(u)

        _dfs(root_id)
        rpo = list(reversed(post))
        rpo_idx = {u: idx for idx, u in enumerate(rpo)}

        all_reach = set(rpo)
        dom_sets: Dict[int, Set[int]] = {u: set(all_reach) for u in rpo}
        dom_sets[root_id] = {root_id}
        changed = True
        while changed:
            changed = False
            for u in rpo[1:]:
                p_list = preds.get(u, [])
                inter = set.intersection(*(dom_sets[p] for p in p_list)) if p_list else set()
                new_dom = {u} | inter
                if new_dom != dom_sets[u]:
                    dom_sets[u] = new_dom
                    changed = True

        idom: Dict[int, Optional[int]] = {root_id: None}
        dom_children: Dict[int, List[int]] = {u: [] for u in rpo}
        for u in rpo[1:]:
            strict_doms = dom_sets[u] - {u}
            parent_d = max(strict_doms, key=lambda d: rpo_idx[d])
            idom[u] = parent_d
            dom_children[parent_d].append(u)

        dom_depth: Dict[int, int] = {root_id: 0}
        for u in rpo[1:]:
            p_d = idom[u]
            assert p_d is not None
            dom_depth[u] = dom_depth[p_d] + 1

        def _dom_lca(u: int, v: int) -> int:
            a, b = u, v
            while dom_depth[a] > dom_depth[b]:
                a = int(idom[a])  # type: ignore[arg-type]
            while dom_depth[b] > dom_depth[a]:
                b = int(idom[b])  # type: ignore[arg-type]
            while a != b:
                a = int(idom[a])  # type: ignore[arg-type]
                b = int(idom[b])  # type: ignore[arg-type]
            return a

        def _dom_lca_set(nodes_set: Set[int]) -> int:
            it = iter(sorted(nodes_set, key=lambda z: rpo_idx[z]))
            acc = next(it)
            for nxt in it:
                acc = _dom_lca(acc, nxt)
            return acc

        reconvergent_nodes = [u for u in rpo if len(in_edges.get(u, ())) >= 2]
        leaf_ids = [u for u in rpo if bdd_nodes[u].kind == "leaf"]
        return {
            "rpo": rpo,
            "rpo_idx": rpo_idx,
            "preds": preds,
            "in_edges": in_edges,
            "dom_sets": dom_sets,
            "idom": idom,
            "dom_children": dom_children,
            "dom_depth": dom_depth,
            "dom_lca": _dom_lca,
            "dom_lca_set": _dom_lca_set,
            "reconvergent_nodes": reconvergent_nodes,
            "leaf_ids": leaf_ids,
        }

    @staticmethod
    def _edge_derived_facts(
        ceg: ColoredContextualEGraphV51,
        cond_cid: int,
        branch_taken: bool,
        cond_info_map: Mapping[int, Tuple[str, int, int]],
        c0_blk: int,
        const_val_by_blk: Mapping[int, int],
    ) -> Tuple[Set[int], Set[int], Set[int]]:
        b_cond = ceg.find_black(cond_cid)
        t_set: Set[int] = {b_cond} if branch_taken else set()
        f_set: Set[int] = set() if branch_taken else {b_cond}
        nz: Set[int] = set()

        info = cond_info_map.get(b_cond)
        if info is None:
            return t_set, f_set, nz

        rk, lhs_raw, rhs_raw = info
        lhs_c, rhs_c = ceg.find_black(lhs_raw), ceg.find_black(rhs_raw)
        proves_neq = (
            (rk == "ne" and branch_taken)
            or (rk == "eq" and not branch_taken)
            or (rk == "gt" and branch_taken)
            or (rk == "lt" and branch_taken)
            or (rk == "le" and not branch_taken)
            or (rk == "ge" and not branch_taken)
        )
        if proves_neq:
            if rhs_c == c0_blk:
                nz.add(lhs_c)
            if lhs_c == c0_blk:
                nz.add(rhs_c)
            for cid, ns in ceg.black_enodes.items():
                if ceg.find_black(cid) != cid:
                    continue
                for en in ns:
                    ech = tuple(ceg.find_black(x) for x in en.children)
                    if en.op == "sub" and ech in ((lhs_c, rhs_c), (rhs_c, lhs_c)):
                        nz.add(cid)

        lhs_k = const_val_by_blk.get(lhs_c)
        rhs_k = const_val_by_blk.get(rhs_c)
        if rk == "eq" and branch_taken:
            if rhs_k is not None and rhs_k != 0:
                nz.add(lhs_c)
            if lhs_k is not None and lhs_k != 0:
                nz.add(rhs_c)
        elif (rk == "ge" and branch_taken) or (rk == "lt" and not branch_taken):
            if rhs_k is not None and rhs_k >= 1:
                nz.add(lhs_c)
            if lhs_k is not None and lhs_k <= -1:
                nz.add(rhs_c)
        elif (rk == "le" and branch_taken) or (rk == "gt" and not branch_taken):
            if rhs_k is not None and rhs_k <= -1:
                nz.add(lhs_c)
            if lhs_k is not None and lhs_k >= 1:
                nz.add(rhs_c)

        return t_set, f_set, nz

    @classmethod
    def compute_must_guard_lattice(
        cls,
        ceg: ColoredContextualEGraphV51,
        root_id: int,
        dom_info: Mapping[str, Any],
        bdd_nodes: Mapping[int, BddNodeV55],
        cond_info_map: Mapping[int, Tuple[str, int, int]],
        c0_cid: int,
    ) -> Dict[str, Any]:
        ceg.rebuild()
        c0_blk = ceg.find_black(c0_cid)
        const_val_by_blk: Dict[int, int] = {}
        root_nz: Set[int] = set()
        for b_cid, b_ns in ceg.black_enodes.items():
            if ceg.find_black(b_cid) != b_cid:
                continue
            for en in b_ns:
                if en.op.startswith("const:"):
                    kv = int(en.op.split(":", 1)[1])
                    const_val_by_blk[b_cid] = kv
                    if kv != 0:
                        root_nz.add(b_cid)

        rpo: List[int] = dom_info["rpo"]
        in_edges: Mapping[int, List[Tuple[int, bool]]] = dom_info["in_edges"]

        must_true: Dict[int, Set[int]] = {root_id: set()}
        must_false: Dict[int, Set[int]] = {root_id: set()}
        must_nonzero: Dict[int, Set[int]] = {root_id: set(root_nz)}

        for u in rpo[1:]:
            edges = in_edges.get(u, [])
            edge_t_list: List[Set[int]] = []
            edge_f_list: List[Set[int]] = []
            edge_nz_list: List[Set[int]] = []
            for p_id, br_val in edges:
                p_nd = bdd_nodes[p_id]
                dt, df, dnz = cls._edge_derived_facts(
                    ceg, p_nd.cond_cid, br_val, cond_info_map, c0_blk, const_val_by_blk
                )
                edge_t_list.append(must_true[p_id] | dt)
                edge_f_list.append(must_false[p_id] | df)
                edge_nz_list.append(must_nonzero[p_id] | dnz)
            must_true[u] = set.intersection(*edge_t_list) if edge_t_list else set()
            must_false[u] = set.intersection(*edge_f_list) if edge_f_list else set()
            must_nonzero[u] = (set.intersection(*edge_nz_list) if edge_nz_list else set()) | root_nz

        return {
            "must_true": must_true,
            "must_false": must_false,
            "must_nonzero": must_nonzero,
            "const_val_by_blk": const_val_by_blk,
        }

    @classmethod
    def extract_bdd_dominator_dag(
        cls,
        ceg: ColoredContextualEGraphV51,
        root_id: int,
        bdd_nodes: Mapping[int, BddNodeV55],
        cond_info_map: Mapping[int, Tuple[str, int, int]],
        c0_cid: int,
        c1_cid: int,
        c_true_cid: int,
        c_false_cid: int,
        forbid_vars: FrozenSet[str] = frozenset(),
    ) -> Dict[str, Any]:
        dom_info = cls.compute_dominator_tree(root_id, bdd_nodes)
        rpo: List[int] = dom_info["rpo"]
        idom: Mapping[int, Optional[int]] = dom_info["idom"]
        dom_lca_set = dom_info["dom_lca_set"]
        leaf_ids: List[int] = dom_info["leaf_ids"]

        guard_lat = cls.compute_must_guard_lattice(
            ceg, root_id, dom_info, bdd_nodes, cond_info_map, c0_cid
        )
        must_true = guard_lat["must_true"]
        must_false = guard_lat["must_false"]
        must_nonzero = guard_lat["must_nonzero"]

        c0_blk = ceg.find_black(c0_cid)
        c1_blk = ceg.find_black(c1_cid)
        ct_blk = ceg.find_black(c_true_cid)
        cf_blk = ceg.find_black(c_false_cid)

        node_color: Dict[int, str] = {}
        for u in rpo:
            col = "BLACK" if u == root_id else f"BDD_{u}"
            node_color[u] = col
            if u != root_id:
                p_dom = idom[u]
                assert p_dom is not None
                ceg.register_color(col, parent_color=node_color[p_dom])
                for tc in sorted(must_true[u]):
                    ceg.union_colored(col, tc, ct_blk)
                for fc in sorted(must_false[u]):
                    ceg.union_colored(col, fc, cf_blk)
                for _ in range(2):
                    ceg.rebuild()
                    for cond_b, (rk, lhs_o, rhs_o) in list(cond_info_map.items()):
                        lhs_c, rhs_c = ceg.find_black(lhs_o), ceg.find_black(rhs_o)
                        is_t = ceg.find_color(col, cond_b) == ceg.find_color(col, ct_blk)
                        is_f = ceg.find_color(col, cond_b) == ceg.find_color(col, cf_blk)
                        if not is_t and not is_f:
                            continue
                        if rk == "eq" and is_t:
                            ceg.union_colored(col, lhs_c, rhs_c)
                        for cid, ns in list(ceg.black_enodes.items()):
                            if ceg.find_black(cid) != cid:
                                continue
                            for en in list(ns):
                                ech = tuple(ceg.find_black(x) for x in en.children)
                                if en.op == "ite":
                                    if ceg.find_color(col, ech[0]) == ceg.find_color(col, ct_blk):
                                        ceg.union_colored(col, cid, ech[1])
                                    elif ceg.find_color(col, ech[0]) == ceg.find_color(col, cf_blk):
                                        ceg.union_colored(col, cid, ech[2])
                                if rk in ("le", "lt"):
                                    if en.op == "max2" and ech == (lhs_c, rhs_c):
                                        ceg.union_colored(col, cid, rhs_c if is_t else lhs_c)
                                    elif en.op == "min2" and ech == (lhs_c, rhs_c):
                                        ceg.union_colored(col, cid, lhs_c if is_t else rhs_c)
                                    elif en.op == "max2" and ech[0] == c0_blk:
                                        for sub_en in ceg.black_enodes.get(ech[1], ()):
                                            if sub_en.op == "sub":
                                                sch = tuple(ceg.find_black(z) for z in sub_en.children)
                                                if sch == (lhs_c, rhs_c):
                                                    ceg.union_colored(col, cid, c0_blk if is_t else ech[1])
                                                elif sch == (rhs_c, lhs_c) and rk == "le":
                                                    ceg.union_colored(col, cid, ech[1] if is_t else c0_blk)
                                    elif en.op == "abs1":
                                        for sub_en in ceg.black_enodes.get(ech[0], ()):
                                            if sub_en.op == "sub":
                                                sch = tuple(ceg.find_black(z) for z in sub_en.children)
                                                if sch == (lhs_c, rhs_c):
                                                    rev_yx = ceg.add_enode("sub", (rhs_c, lhs_c), cost=3)
                                                    ceg.union_colored(col, cid, rev_yx if is_t else ech[0])
                    c0_col = ceg.find_color(col, c0_blk)
                    c1_col = ceg.find_color(col, c1_blk)
                    for cid, ns in list(ceg.black_enodes.items()):
                        if ceg.find_black(cid) != cid:
                            continue
                        for en in list(ns):
                            c_ch0 = ceg.find_color(col, en.children[0]) if len(en.children) >= 1 else -1
                            c_ch1 = ceg.find_color(col, en.children[1]) if len(en.children) >= 2 else -1
                            if en.op == "mul":
                                if c_ch0 == c0_col or c_ch1 == c0_col:
                                    ceg.union_colored(col, cid, c0_blk)
                                elif c_ch0 == c1_col:
                                    ceg.union_colored(col, cid, en.children[1])
                                elif c_ch1 == c1_col:
                                    ceg.union_colored(col, cid, en.children[0])
                            elif en.op == "add":
                                if c_ch1 == c0_col:
                                    ceg.union_colored(col, cid, en.children[0])
                                elif c_ch0 == c0_col:
                                    ceg.union_colored(col, cid, en.children[1])
                            elif en.op == "sub":
                                if c_ch1 == c0_col:
                                    ceg.union_colored(col, cid, en.children[0])
                                elif c_ch0 == c_ch1:
                                    ceg.union_colored(col, cid, c0_blk)
                    ceg.rebuild()

        prop45 = ceg.verify_quotient_factorization_prop45()
        assert prop45["prop45_violations"] == 0

        col_nz_reps: Dict[int, Set[int]] = {}
        for u in rpo:
            col = node_color[u]
            nz_reps = {ceg.find_color(col, b_nz) for b_nz in must_nonzero[u]}
            for b_cid, b_ns in ceg.black_enodes.items():
                if ceg.find_black(b_cid) != b_cid:
                    continue
                cr = ceg.find_color(col, b_cid)
                for en in b_ns:
                    if en.op.startswith("const:") and int(en.op.split(":", 1)[1]) != 0:
                        nz_reps.add(cr)
            col_nz_reps[u] = nz_reps

        def _collect_safe_color_groups(u: int) -> Dict[int, Dict[Tuple[str, Tuple[int, ...]], int]]:
            col = node_color[u]
            nz_u = col_nz_reps[u]
            cg: Dict[int, Dict[Tuple[str, Tuple[int, ...]], int]] = {}
            for b_cid, b_ns in ceg.black_enodes.items():
                if ceg.find_black(b_cid) != b_cid or not b_ns:
                    continue
                c_rep = ceg.find_color(col, b_cid)
                bkt = cg.setdefault(c_rep, {})
                for en in b_ns:
                    if en.op.startswith("var:") and en.op.split(":", 1)[1] in forbid_vars:
                        continue
                    c_ch = tuple(ceg.find_color(col, x) for x in en.children)
                    if _is_partial_div_op_v55(en.op) and c_ch[1] not in nz_u:
                        continue
                    k = (en.op, c_ch)
                    if k not in bkt or en.cost < bkt[k]:
                        bkt[k] = en.cost
            if col != ceg.ROOT_COLOR:
                for h_cid, d_ns in ceg.color_delta_enodes.get(col, {}).items():
                    c_rep = ceg.find_color(col, h_cid)
                    bkt = cg.setdefault(c_rep, {})
                    for en in d_ns:
                        if en.op.startswith("var:") and en.op.split(":", 1)[1] in forbid_vars:
                            continue
                        c_ch = tuple(ceg.find_color(col, x) for x in en.children)
                        if _is_partial_div_op_v55(en.op) and c_ch[1] not in nz_u:
                            continue
                        k = (en.op, c_ch)
                        if k not in bkt or en.cost < bkt[k]:
                            bkt[k] = en.cost
            return cg

        grouped_by_u = {u: _collect_safe_color_groups(u) for u in rpo}
        eg = EGraphV49()
        layer_to_eg: Dict[Tuple[int, int], int] = {}
        for u in rpo:
            for c_rep, bkt in sorted(grouped_by_u[u].items()):
                if not bkt:
                    continue
                eid = len(eg.parent)
                eg.parent.append(eid)
                eg.enodes_by_class[eid] = []
                layer_to_eg[(u, c_rep)] = eid

        compound_reps_by_u: Dict[int, Set[int]] = {u: set() for u in rpo}
        for u in rpo:
            for c_rep, bkt in sorted(grouped_by_u[u].items()):
                if (u, c_rep) not in layer_to_eg:
                    continue
                eid = layer_to_eg[(u, c_rep)]
                has_comp = False
                has_atom = False
                for (op, c_ch), cost in sorted(bkt.items()):
                    if any((u, ch) not in layer_to_eg for ch in c_ch):
                        continue
                    if _is_atomic_raw_op_v55(op):
                        has_atom = True
                    else:
                        has_comp = True
                    ech = tuple(layer_to_eg[(u, ch)] for ch in c_ch)
                    t_op = f"N{u}|{op}"
                    eg.enodes_by_class[eid].append(ENodeV49(t_op, ech, cost))
                    eg.hashcons[(t_op, ech)] = eid
                if has_comp and not has_atom:
                    compound_reps_by_u[u].add(c_rep)

            p_dom = idom[u]
            if p_dom is not None:
                col_u = node_color[u]
                for p_rep in sorted(compound_reps_by_u[p_dom]):
                    u_rep = ceg.find_color(col_u, p_rep)
                    u_bkt = grouped_by_u[u].get(u_rep, {})
                    if any(_is_atomic_raw_op_v55(op) for (op, _ch) in u_bkt):
                        continue
                    if (u, u_rep) in layer_to_eg and (p_dom, p_rep) in layer_to_eg:
                        dst_eg = layer_to_eg[(u, u_rep)]
                        src_eg = layer_to_eg[(p_dom, p_rep)]
                        dh_op = f"DHOIST|{u}|{p_dom}|{p_rep}"
                        eg.enodes_by_class[dst_eg].append(ENodeV49(dh_op, (src_eg,), 0))
                        eg.hashcons[(dh_op, (src_eg,))] = dst_eg
                        compound_reps_by_u[u].add(u_rep)

        eg.rebuild()
        leaf_root_eg_ids: List[int] = []
        leaf_id_to_root_idx: Dict[int, int] = {}
        for idx_l, u_leaf in enumerate(leaf_ids):
            nd_l = bdd_nodes[u_leaf]
            col_l = node_color[u_leaf]
            rep_l = ceg.find_color(col_l, nd_l.leaf_cid)
            leaf_root_eg_ids.append(eg.find(layer_to_eg[(u_leaf, rep_l)]))
            leaf_id_to_root_idx[u_leaf] = idx_l

        pruned_eg, pruned_roots = _prune_egraph_to_roots_v55(eg, leaf_root_eg_ids)
        classes, _ = pruned_eg.canonical_snapshot()
        raw_circ, all_nd = TreewidthCircuitEGraphAstOperatorV49.egraph_to_circuit(pruned_eg, pruned_roots)
        simp_circ, _ = TreewidthCircuitEGraphAstOperatorV49.simplify_circuit_7rules(raw_circ)
        dp_cost, chosen_idxs, tw = TreewidthCircuitEGraphAstOperatorV49.solve_circuit_via_nice_td_dp(simp_circ)
        assert dp_cost is not None

        paid_usable: List[Tuple[int, ENodeV49]] = []
        for idx in sorted(chosen_idxs):
            cid, en = all_nd[idx]
            paid_usable.append((pruned_eg.find(cid), en))
        zero_usable: List[Tuple[int, ENodeV49]] = [
            (cid, en) for cid, ns in sorted(classes.items()) for en in ns if en.cost == 0
        ]

        grounded: Dict[int, ENodeV49] = {}
        progressed = True
        while progressed:
            progressed = False
            for cid_r, en in paid_usable + zero_usable:
                cid_c = pruned_eg.find(cid_r)
                if cid_c in grounded:
                    continue
                if all(pruned_eg.find(ch) in grounded for ch in en.children):
                    grounded[cid_c] = en
                    progressed = True

        assert all(r in grounded for r in pruned_roots)

        def _unwrap(cid: int) -> int:
            cur = pruned_eg.find(cid)
            while grounded[cur].op.startswith("DHOIST|"):
                cur = pruned_eg.find(grounded[cur].children[0])
            return cur

        def _origin_bdd_node(cid: int) -> int:
            op_tag = grounded[cid].op.split("|", 1)[0]
            assert op_tag.startswith("N")
            return int(op_tag[1:])

        leaf_users: Dict[int, Set[int]] = {}
        leaf_occ_counts: Dict[Tuple[int, int], int] = {}

        def _walk_leaf(u_leaf: int, cid: int, vis_l: Set[int]) -> None:
            rc = _unwrap(cid)
            leaf_users.setdefault(rc, set()).add(u_leaf)
            leaf_occ_counts[(u_leaf, rc)] = leaf_occ_counts.get((u_leaf, rc), 0) + 1
            if rc in vis_l:
                return
            vis_l.add(rc)
            for ch in grounded[rc].children:
                _walk_leaf(u_leaf, ch, vis_l)

        for u_leaf, r_eg in zip(leaf_ids, pruned_roots):
            _walk_leaf(u_leaf, r_eg, set())

        full_reach: Set[int] = set()

        def _walk_raw(cid: int) -> None:
            c = pruned_eg.find(cid)
            if c in full_reach:
                return
            full_reach.add(c)
            for ch in grounded[c].children:
                _walk_raw(ch)

        for r_eg in pruned_roots:
            _walk_raw(r_eg)

        actual_dag_cost = sum(grounded[c].cost for c in full_reach)
        assert actual_dag_cost == dp_cost

        topo_vis: Set[int] = set()
        topo_post: List[int] = []

        def _dfs_topo(cid: int) -> None:
            c = _unwrap(cid)
            if c in topo_vis:
                return
            topo_vis.add(c)
            for ch in grounded[c].children:
                _dfs_topo(ch)
            topo_post.append(c)

        for r_eg in pruned_roots:
            _dfs_topo(r_eg)

        used_var_names: Set[str] = set(forbid_vars)
        for c in topo_post:
            raw_op = _strip_layer_op_v55(grounded[c].op)
            if raw_op.startswith("var:") or raw_op.startswith("let:"):
                used_var_names.add(raw_op.split(":", 1)[1])
        for u in rpo:
            nd_u = bdd_nodes[u]
            if nd_u.kind == "dec" and nd_u.cond_str:
                for ast_n in ast.walk(ast.parse(nd_u.cond_str, mode="eval")):
                    if isinstance(ast_n, ast.Name):
                        used_var_names.add(ast_n.id)

        dom_bindings_by_u: Dict[int, List[int]] = {u: [] for u in rpo}
        binder_name: Dict[int, str] = {}
        seq_by_u: Dict[int, int] = {u: 0 for u in rpo}
        unwrapped_leaf_roots = {u_leaf: _unwrap(r_eg) for u_leaf, r_eg in zip(leaf_ids, pruned_roots)}
        dom_sets: Mapping[int, Set[int]] = dom_info["dom_sets"]

        for c in topo_post:
            en = grounded[c]
            raw_op = _strip_layer_op_v55(en.op)
            if _is_atomic_raw_op_v55(raw_op):
                continue
            users = leaf_users.get(c, set())
            orig_u = _origin_bdd_node(c)
            if len(users) >= 2:
                cand_d = dom_lca_set(users)
                target_u = cand_d if orig_u in dom_sets[cand_d] else orig_u
                idx_s = seq_by_u[target_u]
                while f"_dsh{target_u}_{idx_s}" in used_var_names:
                    idx_s += 1
                v_nm = f"_dsh{target_u}_{idx_s}"
                used_var_names.add(v_nm)
                seq_by_u[target_u] = idx_s + 1
                binder_name[c] = v_nm
                dom_bindings_by_u[target_u].append(c)
            elif len(users) == 1:
                u_only = next(iter(users))
                if c != unwrapped_leaf_roots[u_only] and leaf_occ_counts.get((u_only, c), 0) >= 2:
                    idx_b = seq_by_u[u_only]
                    while f"_lsh{u_only}_{idx_b}" in used_var_names:
                        idx_b += 1
                    v_nm = f"_lsh{u_only}_{idx_b}"
                    used_var_names.add(v_nm)
                    seq_by_u[u_only] = idx_b + 1
                    binder_name[c] = v_nm
                    dom_bindings_by_u[u_only].append(c)

        def _render_val(cid: int, allow_self: bool = True) -> str:
            c = _unwrap(cid)
            if allow_self and c in binder_name:
                return binder_name[c]
            en = grounded[c]
            raw_op = _strip_layer_op_v55(en.op)
            ch_strs = [_render_val(ch, allow_self=True) for ch in en.children]
            return _format_enode_expr_v55(raw_op, ch_strs)

        memo_bdd_expr: Dict[int, str] = {}

        def _emit_bdd(u: int) -> str:
            if u in memo_bdd_expr:
                return memo_bdd_expr[u]
            nd_u = bdd_nodes[u]
            if nd_u.kind == "leaf":
                r_eg = pruned_roots[leaf_id_to_root_idx[u]]
                body_s = _render_val(r_eg, allow_self=True)
            else:
                hi_s = _emit_bdd(nd_u.hi_id)
                lo_s = _emit_bdd(nd_u.lo_id)
                body_s = hi_s if hi_s == lo_s else f"({hi_s} if {nd_u.cond_str} else {lo_s})"
            for c_bind in reversed(dom_bindings_by_u[u]):
                v_nm = binder_name[c_bind]
                val_s = _render_val(c_bind, allow_self=False)
                body_s = f"(lambda {v_nm}: {body_s})({val_s})"
            memo_bdd_expr[u] = body_s
            return body_s

        dispatch_expr = _emit_bdd(root_id)

        v52_indep_leaf_cost = 0
        v51_indep_tree_cost = 0
        for u_leaf in leaf_ids:
            nd_l = bdd_nodes[u_leaf]
            col_l = node_color[u_leaf]
            r52 = TreewidthColoredCircuitDagExtractorV52.extract_colored_dag_with_let_sharing(
                ceg, nd_l.leaf_cid, color=col_l, forbid_vars=forbid_vars
            )
            if r52["dag_cost"] is not None:
                v52_indep_leaf_cost += int(r52["dag_cost"])
            if r52["v51_tree_cost"] is not None:
                v51_indep_tree_cost += int(r52["v51_tree_cost"])

        nonroot_dom_hoists = sum(len(dom_bindings_by_u[u]) for u in rpo if u != root_id and bdd_nodes[u].kind == "dec")
        root_dom_hoists = len(dom_bindings_by_u[root_id]) if bdd_nodes[root_id].kind == "dec" else 0
        leaf_local_hoists = sum(len(dom_bindings_by_u[u]) for u in leaf_ids)

        return {
            "bdd_dominator_dag_cost": actual_dag_cost,
            "dp_cost": dp_cost,
            "v52_independent_leaf_dag_cost_sum": v52_indep_leaf_cost,
            "v51_independent_leaf_tree_cost_sum": v51_indep_tree_cost,
            "dispatch_expr": dispatch_expr,
            "num_bdd_nodes": len(rpo),
            "num_bdd_leaves": len(leaf_ids),
            "num_reconvergent_merges": len(dom_info["reconvergent_nodes"]),
            "root_dom_hoists": root_dom_hoists,
            "nonroot_dom_hoists": nonroot_dom_hoists,
            "leaf_local_hoists": leaf_local_hoists,
            "all_binder_names": [binder_name[c] for u in rpo for c in dom_bindings_by_u[u]],
            "must_nonzero_counts": {f"N{u}": len(must_nonzero[u]) for u in rpo},
            "treewidth": tw,
            "prop45_violations": prop45["prop45_violations"],
            "pruned_egraph": pruned_eg,
            "pruned_roots": pruned_roots,
        }


def simplify_bdd_guarded_python_ast_v55(expr_src: str) -> Dict[str, Any]:
    tree = ast.parse(expr_src, mode="eval")
    ceg = ColoredContextualEGraphV51()
    c_true = ceg.add_enode("bool:true", (), cost=1)
    c_false = ceg.add_enode("bool:false", (), cost=1)
    c0 = ceg.add_enode("const:0", (), cost=1)
    c1 = ceg.add_enode("const:1", (), cost=1)
    cond_splits: List[Tuple[int, Tuple[str, int, int]]] = []

    def _ins_val(nd: ast.AST) -> int:
        if isinstance(nd, ast.Constant) and isinstance(nd.value, bool):
            return c_true if nd.value else c_false
        if isinstance(nd, ast.Constant) and isinstance(nd.value, int):
            return ceg.add_enode(f"const:{nd.value}", (), cost=1)
        if isinstance(nd, ast.Name):
            return ceg.add_enode(f"var:{nd.id}", (), cost=1)
        if isinstance(nd, ast.UnaryOp) and isinstance(nd.op, ast.USub):
            return ceg.add_enode("sub", (c0, _ins_val(nd.operand)), cost=3)
        if isinstance(nd, ast.BinOp):
            l_c, r_c = _ins_val(nd.left), _ins_val(nd.right)
            if isinstance(nd.op, ast.Add):
                return ceg.add_enode("add", (l_c, r_c), cost=3)
            if isinstance(nd.op, ast.Sub):
                return ceg.add_enode("sub", (l_c, r_c), cost=3)
            if isinstance(nd.op, ast.Mult):
                return ceg.add_enode("mul", (l_c, r_c), cost=4)
            if isinstance(nd.op, ast.FloorDiv):
                return ceg.add_enode("sdiv", (l_c, r_c), cost=5)
            if isinstance(nd.op, ast.Mod):
                return ceg.add_enode("mod", (l_c, r_c), cost=5)
        if isinstance(nd, ast.Compare) and len(nd.ops) == 1 and len(nd.comparators) == 1:
            l_c, r_c = _ins_val(nd.left), _ins_val(nd.comparators[0])
            op0 = nd.ops[0]
            for ast_cls, op_nm in (
                (ast.Lt, "lt"),
                (ast.LtE, "le"),
                (ast.Gt, "gt"),
                (ast.GtE, "ge"),
                (ast.Eq, "eq"),
                (ast.NotEq, "ne"),
            ):
                if isinstance(op0, ast_cls):
                    cid = ceg.add_enode(op_nm, (l_c, r_c), cost=3)
                    cond_splits.append((cid, (op_nm, l_c, r_c)))
                    return cid
        if isinstance(nd, ast.Call) and isinstance(nd.func, ast.Name):
            if nd.func.id in ("max", "min") and len(nd.args) == 2:
                l_c, r_c = _ins_val(nd.args[0]), _ins_val(nd.args[1])
                op_nm = "max2" if nd.func.id == "max" else "min2"
                cid = ceg.add_enode(op_nm, (l_c, r_c), cost=4)
                le_cid = ceg.add_enode("le", (l_c, r_c), cost=3)
                cond_splits.append((le_cid, ("le", l_c, r_c)))
                return cid
            if nd.func.id == "abs" and len(nd.args) == 1:
                a_c = _ins_val(nd.args[0])
                cid = ceg.add_enode("abs1", (a_c,), cost=3)
                le_cid = ceg.add_enode("le", (c0, a_c), cost=3)
                cond_splits.append((le_cid, ("le", c0, a_c)))
                return cid
        if isinstance(nd, ast.IfExp):
            return ceg.add_enode("ite", (_ins_val(nd.test), _ins_val(nd.body), _ins_val(nd.orelse)), cost=6)
        raise ValueError(f"Unsupported value AST construct in {expr_src}: {ast.dump(nd)}")

    bdd_nodes: Dict[int, BddNodeV55] = {}
    leaf_hc: Dict[int, int] = {}
    dec_hc: Dict[Tuple[int, int, int], int] = {}

    def _mk_leaf(val_cid: int) -> int:
        b_cid = ceg.find_black(val_cid)
        if b_cid in leaf_hc:
            return leaf_hc[b_cid]
        nid = len(bdd_nodes)
        bdd_nodes[nid] = BddNodeV55(node_id=nid, kind="leaf", leaf_cid=b_cid)
        leaf_hc[b_cid] = nid
        return nid

    def _mk_dec(cond_cid: int, cond_str: str, hi_id: int, lo_id: int) -> int:
        if hi_id == lo_id:
            return hi_id
        b_cond = ceg.find_black(cond_cid)
        key = (b_cond, hi_id, lo_id)
        if key in dec_hc:
            return dec_hc[key]
        nid = len(bdd_nodes)
        bdd_nodes[nid] = BddNodeV55(
            node_id=nid, kind="dec", cond_cid=b_cond, cond_str=cond_str, hi_id=hi_id, lo_id=lo_id
        )
        dec_hc[key] = nid
        return nid

    def _compile_bool_guard(b_ast: ast.AST, t_target: int, f_target: int) -> int:
        if isinstance(b_ast, ast.Constant) and isinstance(b_ast.value, bool):
            return t_target if b_ast.value else f_target
        if isinstance(b_ast, ast.UnaryOp) and isinstance(b_ast.op, ast.Not):
            return _compile_bool_guard(b_ast.operand, f_target, t_target)
        if isinstance(b_ast, ast.BoolOp) and isinstance(b_ast.op, ast.And):
            cur_t = t_target
            for sub_g in reversed(b_ast.values):
                cur_t = _compile_bool_guard(sub_g, cur_t, f_target)
            return cur_t
        if isinstance(b_ast, ast.BoolOp) and isinstance(b_ast.op, ast.Or):
            cur_f = f_target
            for sub_g in reversed(b_ast.values):
                cur_f = _compile_bool_guard(sub_g, t_target, cur_f)
            return cur_f
        if isinstance(b_ast, ast.IfExp):
            hi_b = _compile_bool_guard(b_ast.body, t_target, f_target)
            lo_b = _compile_bool_guard(b_ast.orelse, t_target, f_target)
            return _compile_bool_guard(b_ast.test, hi_b, lo_b)
        c_cid = _ins_val(b_ast)
        return _mk_dec(c_cid, f"({ast.unparse(b_ast)})", t_target, f_target)

    def _compile_expr_bdd(e_ast: ast.AST) -> int:
        if isinstance(e_ast, ast.IfExp):
            hi_id = _compile_expr_bdd(e_ast.body)
            lo_id = _compile_expr_bdd(e_ast.orelse)
            return _compile_bool_guard(e_ast.test, hi_id, lo_id)
        return _mk_leaf(_ins_val(e_ast))

    syntax_leaf_cids: List[int] = []

    def _collect_syntax_paths(e_ast: ast.AST, b_mult: int = 1) -> None:
        if isinstance(e_ast, ast.IfExp):
            def _count_true_paths(g_ast: ast.AST) -> Tuple[int, int]:
                if isinstance(g_ast, ast.UnaryOp) and isinstance(g_ast.op, ast.Not):
                    f_p, t_p = _count_true_paths(g_ast.operand)
                    return t_p, f_p
                if isinstance(g_ast, ast.BoolOp) and isinstance(g_ast.op, ast.And):
                    t_acc = 1
                    f_acc = 0
                    for sub in g_ast.values:
                        st, sf = _count_true_paths(sub)
                        f_acc += t_acc * sf
                        t_acc *= st
                    return t_acc, f_acc
                if isinstance(g_ast, ast.BoolOp) and isinstance(g_ast.op, ast.Or):
                    f_acc = 1
                    t_acc = 0
                    for sub in g_ast.values:
                        st, sf = _count_true_paths(sub)
                        t_acc += f_acc * st
                        f_acc *= sf
                    return t_acc, f_acc
                return 1, 1
            tp, fp = _count_true_paths(e_ast.test)
            _collect_syntax_paths(e_ast.body, b_mult * tp)
            _collect_syntax_paths(e_ast.orelse, b_mult * fp)
        else:
            cid_v = _ins_val(e_ast)
            for _ in range(max(1, b_mult)):
                syntax_leaf_cids.append(cid_v)

    _collect_syntax_paths(tree.body, 1)
    root_bdd_id = _compile_expr_bdd(tree.body)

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
            elif en.op in ("sdiv", "fdiv"):
                if ch[1] == c1: root_merges.append((cid, ch[0]))
    for u_m, v_m in root_merges:
        ceg.union_black(u_m, v_m)
    ceg.rebuild()

    cond_info_map: Dict[int, Tuple[str, int, int]] = {
        ceg.find_black(cid): rel_info for cid, rel_info in cond_splits
    }

    ext55 = BddGuardDominatorColoredDagExtractorV55.extract_bdd_dominator_dag(
        ceg,
        root_bdd_id,
        bdd_nodes,
        cond_info_map,
        c0_cid=c0,
        c1_cid=c1,
        c_true_cid=c_true,
        c_false_cid=c_false,
    )
    v52_unreduced_syntax_cost = 0
    for scid in syntax_leaf_cids:
        r52_s = TreewidthColoredCircuitDagExtractorV52.extract_colored_dag_with_let_sharing(
            ceg, scid, color="BLACK"
        )
        if r52_s["dag_cost"] is not None:
            v52_unreduced_syntax_cost += int(r52_s["dag_cost"])
    v52_unreduced_syntax_cost = max(v52_unreduced_syntax_cost, int(ext55["v52_independent_leaf_dag_cost_sum"]))
    assert ext55["bdd_dominator_dag_cost"] <= ext55["v52_independent_leaf_dag_cost_sum"] <= ext55["v51_independent_leaf_tree_cost_sum"]
    assert ext55["bdd_dominator_dag_cost"] <= v52_unreduced_syntax_cost
    return {
        "original_expr": expr_src,
        "simplified_bdd_expr": ext55["dispatch_expr"],
        "v51_independent_leaf_tree_cost_sum": ext55["v51_independent_leaf_tree_cost_sum"],
        "v52_independent_leaf_dag_cost_sum": ext55["v52_independent_leaf_dag_cost_sum"],
        "v52_unreduced_syntax_path_dag_cost_sum": v52_unreduced_syntax_cost,
        "v55_bdd_dominator_dag_cost": ext55["bdd_dominator_dag_cost"],
        "num_bdd_nodes": ext55["num_bdd_nodes"],
        "num_bdd_leaves": ext55["num_bdd_leaves"],
        "num_reconvergent_merges": ext55["num_reconvergent_merges"],
        "root_dom_hoists": ext55["root_dom_hoists"],
        "nonroot_dom_hoists": ext55["nonroot_dom_hoists"],
        "leaf_local_hoists": ext55["leaf_local_hoists"],
        "all_binder_names": ext55["all_binder_names"],
        "treewidth": ext55["treewidth"],
        "prop45_violations": ext55["prop45_violations"],
    }


def run_bdd_guard_dominator_dag_benchmark_v55(n_random_diamond: int = 40, seed: int = 20261127) -> Dict[str, Any]:
    rng = random.Random(seed)
    oracle_mismatches = 0
    strict_wins_over_v52 = 0
    rand_v52_sum = 0
    rand_v55_sum = 0

    for _i in range(n_random_diamond):
        ceg = ColoredContextualEGraphV51()
        vx = ceg.add_enode("var:x", (), cost=1)
        vy = ceg.add_enode("var:y", (), cost=1)
        vz = ceg.add_enode("var:z", (), cost=1)
        c0 = ceg.add_enode("const:0", (), cost=1)
        c1 = ceg.add_enode("const:1", (), cost=1)
        ct = ceg.add_enode("bool:true", (), cost=1)
        cf = ceg.add_enode("bool:false", (), cost=1)

        cond_fast = ceg.add_enode("eq", (vx, c0), cost=3)
        cond_left = ceg.add_enode("gt", (vy, c0), cost=3)
        cond_right = ceg.add_enode("gt", (vz, c0), cost=3)
        cond_info = {
            ceg.find_black(cond_fast): ("eq", vx, c0),
            ceg.find_black(cond_left): ("gt", vy, c0),
            ceg.find_black(cond_right): ("gt", vz, c0),
        }

        div_xy = ceg.add_enode("sdiv", (ceg.add_enode("add", (vy, vz), cost=rng.randint(3, 5)), vx), cost=5)
        shared_dom = ceg.add_enode("mul", (div_xy, vy), cost=4)
        leaf0 = vx
        leaf1 = ceg.add_enode("add", (shared_dom, vx), cost=3)
        leaf2 = ceg.add_enode("sub", (shared_dom, vz), cost=3)
        ceg.rebuild()

        bdd_nodes = {
            0: BddNodeV55(node_id=0, kind="dec", cond_cid=ceg.find_black(cond_fast), cond_str="(x == 0)", hi_id=3, lo_id=1),
            1: BddNodeV55(node_id=1, kind="dec", cond_cid=ceg.find_black(cond_left), cond_str="(y > 0)", hi_id=4, lo_id=2),
            2: BddNodeV55(node_id=2, kind="dec", cond_cid=ceg.find_black(cond_right), cond_str="(z > 0)", hi_id=4, lo_id=5),
            3: BddNodeV55(node_id=3, kind="leaf", leaf_cid=ceg.find_black(leaf0)),
            4: BddNodeV55(node_id=4, kind="leaf", leaf_cid=ceg.find_black(leaf1)),
            5: BddNodeV55(node_id=5, kind="leaf", leaf_cid=ceg.find_black(leaf2)),
        }
        ext55 = BddGuardDominatorColoredDagExtractorV55.extract_bdd_dominator_dag(
            ceg, 0, bdd_nodes, cond_info, c0, c1, ct, cf
        )
        oracle_c = TreewidthCircuitEGraphAstOperatorV49.solve_egraph_bruteforce_2pown_oracle(
            ext55["pruned_egraph"], ext55["pruned_roots"]
        )
        if ext55["bdd_dominator_dag_cost"] != oracle_c:
            oracle_mismatches += 1
        c52 = int(ext55["v52_independent_leaf_dag_cost_sum"])
        c55 = int(ext55["bdd_dominator_dag_cost"])
        rand_v52_sum += c52
        rand_v55_sum += c55
        if c55 < c52:
            strict_wins_over_v52 += 1

    assert oracle_mismatches == 0 and strict_wins_over_v52 == n_random_diamond

    bdd_guarded_kernels = [
        "((((a + b) // x) + ((a + b) % x)) + (((a + b) // x) * 2)) if ((x != 0) and (lic > 1)) else b",
        "((((d * r) // x) + ((d + b) % x)) + (((d * r) // x) * 3)) if (((x != 0) and (lic == 2)) or ((x != 0) and (lic == 3))) else b",
        "((((a + b) // x) + ((d + r) % y)) + (((a + b) // x) - ((d + r) % y))) if (not ((x == 0) or (y == 0))) else (b + r)",
        "b if (d <= d_inc) else (((((b + (r * max(0, (d - d_inc)))) * 90) if (y > 0) else ((b + (r * max(0, (d - d_inc)))) * 88)) if (lic == 1) else ((((b + (r * max(0, (d - d_inc)))) * 85) if (y > 0) else ((b + (r * max(0, (d - d_inc)))) * 82)))))",
        "b if (not (lic > 1)) else (((((d * r) // (lic - 1)) + ((d + b) % (lic - 1))) if (x <= y) else ((((d * r) // (lic - 1)) * 2) + ((d + b) % (lic - 1)))))",
        "(b if (x == 0) else (((a + b) // x) + (((a + b) // x) * r))) if ((x != 0) or (y != 0)) else 0",
        "(_dsh0_0 + _dsh1_0) if (d <= d_inc) else (((((r * abs((d - d_inc))) + _dsh1_0) + a) if ((lic == 2) or (lic == 3)) else (((r * abs((d - d_inc))) + _dsh1_0) + b)))",
        "0 if ((x <= y) and (d <= d_inc)) else ((((max(x, y) - min(x, y)) * r) + a) if (lic == 1) else ((((max(x, y) - min(x, y)) * r) + b) if (lic == 2) else (((max(x, y) - min(x, y)) * r) - a)))",
        "((((d * r) // x) + ((a + b) % y)) * (((d * r) // x) + 1)) if ((x > 0) and (y < 0)) else (b + d)",
        "b if (lic <= 1) else (((((d * r) // (lic - 1)) + a) if (lic == 2) else ((((d * r) // (lic - 1)) + (2 * a)) if (lic == 3) else (((d * r) // (lic - 1)) + (3 * a)))))",
        "((((a + b) * (d + 1)) + r) if ((lic == 1) or (lic == 2)) else ((((a + b) * (d + 1)) + (2 * r)) if (lic == 3) else (((a + b) * (d + 1)) - r)))",
        "b if (not (x != 0)) else (((((d + b) // x) + ((d + b) % x)) if (not (lic == 1)) else ((((d + b) // x) * 2) - ((d + b) % x))))",
    ]

    eval_checks = 0
    eval_mismatches = 0
    zero_div_crashes = 0
    zero_divisor_adversarial_checks = 0
    ast_v51_sum = 0
    ast_v52_sum = 0
    ast_v55_sum = 0
    total_reconvergent_merges = 0
    total_nonroot_dom_hoists = 0
    hygiene_verified = False

    k0_res = simplify_bdd_guarded_python_ast_v55(bdd_guarded_kernels[0])
    assert not k0_res["simplified_bdd_expr"].startswith("(lambda "), "Fast-path must not hoist partial // above x != 0!"
    k1_res = simplify_bdd_guarded_python_ast_v55(bdd_guarded_kernels[1])
    assert k1_res["num_reconvergent_merges"] >= 1

    for idx_k, expr in enumerate(bdd_guarded_kernels):
        res = simplify_bdd_guarded_python_ast_v55(expr)
        ast_v51_sum += int(res["v51_independent_leaf_tree_cost_sum"])
        ast_v52_sum += int(res["v52_independent_leaf_dag_cost_sum"])
        ast_v55_sum += int(res["v55_bdd_dominator_dag_cost"])
        total_reconvergent_merges += int(res["num_reconvergent_merges"])
        total_nonroot_dom_hoists += int(res["nonroot_dom_hoists"])

        if "_dsh0_0" in expr:
            assert "_dsh0_0" not in res["all_binder_names"] and "_dsh1_0" not in res["all_binder_names"]
            hygiene_verified = True

        c_orig = compile(expr, f"<orig_v55_{idx_k}>", "eval")
        c_simp = compile(res["simplified_bdd_expr"], f"<simp_v55_{idx_k}>", "eval")
        for trial_i in range(400):
            x_val = 0 if (trial_i % 4 == 0) else rng.choice([-25, -7, -1, 1, 3, 8, 19])
            y_val = 0 if (trial_i % 5 == 0) else rng.choice([-20, -4, -1, 1, 5, 14])
            lic_val = 1 if (trial_i % 3 == 0) else rng.randint(1, 4)
            env = {
                "x": x_val,
                "y": y_val,
                "z": rng.randint(-20, 20),
                "a": rng.randint(-25, 25),
                "b": rng.randint(10, 100),
                "r": rng.randint(1, 12),
                "d": rng.randint(0, 180),
                "d_inc": rng.randint(20, 70),
                "lic": lic_val,
                "_dsh0_0": rng.randint(-30, 30),
                "_dsh1_0": rng.randint(-30, 30),
                "max": max,
                "min": min,
                "abs": abs,
                "__builtins__": {},
            }
            try:
                v_o = eval(c_orig, env)
                v_s = eval(c_simp, env)
                if v_o != v_s:
                    eval_mismatches += 1
            except ZeroDivisionError:
                zero_div_crashes += 1
            if x_val == 0 or y_val == 0 or lic_val == 1:
                zero_divisor_adversarial_checks += 1
            eval_checks += 1

    assert eval_checks == 4800 and eval_mismatches == 0 and zero_div_crashes == 0
    assert ast_v55_sum < ast_v52_sum < ast_v51_sum
    assert total_reconvergent_merges >= 6 and total_nonroot_dom_hoists >= 6 and hygiene_verified is True

    return {
        "random_diamond_bdd_egraphs_tested": n_random_diamond,
        "bdd_dag_vs_2pown_oracle_mismatches": oracle_mismatches,
        "strict_wins_over_v52_indep": strict_wins_over_v52,
        "random_v52_indep_cost_sum": rand_v52_sum,
        "random_v55_bdd_dominator_cost_sum": rand_v55_sum,
        "random_cost_reduction_vs_v52_pct": round(100.0 * (1.0 - rand_v55_sum / float(rand_v52_sum)), 2),
        "bdd_guarded_kernels_tested": len(bdd_guarded_kernels),
        "observational_ast_checks": eval_checks,
        "observational_ast_mismatches": eval_mismatches,
        "zero_div_crashes_v55": zero_div_crashes,
        "zero_divisor_adversarial_checks": zero_divisor_adversarial_checks,
        "ast_v51_leaf_tree_cost_sum": ast_v51_sum,
        "ast_v52_leaf_dag_cost_sum": ast_v52_sum,
        "ast_v55_bdd_dominator_dag_cost_sum": ast_v55_sum,
        "ast_cost_reduction_vs_v52_pct": round(100.0 * (1.0 - ast_v55_sum / float(ast_v52_sum)), 2),
        "ast_cost_reduction_vs_v51_pct": round(100.0 * (1.0 - ast_v55_sum / float(ast_v51_sum)), 2),
        "total_reconvergent_bdd_merges": total_reconvergent_merges,
        "total_nonroot_dominator_hoists": total_nonroot_dom_hoists,
        "hygiene_avoided_dsh_capture_verified": hygiene_verified,
    }
