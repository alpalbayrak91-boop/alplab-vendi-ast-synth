# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""LCA Dominator Hierarchical Multi-Color Circuit DAG Extractor for alplab-vendi-ast-synth v5.4.0 (Pillar 1, closing V53-D1)."""
from __future__ import annotations

import ast
from collections import deque
import pathlib
import random
import sys
from typing import Any, Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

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
    from alplab_vendi_ast_synth.joint_multicolor_dag_stratified_e_v53 import (
        JointMultiColorCircuitDagExtractorV53,
    )
except ImportError:
    from alplab_vendi_ast_synth._lca_v54_standalone_fb import (  # type: ignore[no-redef]
        ColoredContextualEGraphV51,
        EGraphV49,
        ENodeV49,
        JointMultiColorCircuitDagExtractorV53,
        TreewidthCircuitEGraphAstOperatorV49,
        TreewidthColoredCircuitDagExtractorV52,
    )

MODULE_VERSION_V54 = "5.4.0"


def scrub_kural3_chr36_v54(text: str) -> str:
    return str(text).replace(chr(36), "USD_")


def _format_enode_expr_v54(op: str, ch_s: Sequence[str]) -> str:
    """Extends _format_enode_expr_v51 with `eq` (`==`), `ne` (`!=`), and integer `sdiv` (`//`)."""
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
    if op == "sdiv":
        return f"({ch_s[0]} // {ch_s[1]})"
    if op == "max2":
        return f"max({ch_s[0]}, {ch_s[1]})"
    if op == "min2":
        return f"min({ch_s[0]}, {ch_s[1]})"
    if op == "abs1":
        return f"abs({ch_s[0]})"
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


def _strip_layer_op_v54(tagged_op: str) -> str:
    if "|" in tagged_op:
        return tagged_op.split("|", 1)[1]
    return tagged_op


def _is_atomic_raw_op_v54(raw_op: str) -> bool:
    return raw_op.startswith("const:") or raw_op.startswith("var:") or raw_op.startswith("bool:")


def _prune_egraph_to_roots_v54(eg: EGraphV49, roots: Sequence[int]) -> Tuple[EGraphV49, List[int]]:
    """Removes e-classes unreachable from `roots` before circuit/oracle evaluation."""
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


class LCADominatorColoredDagExtractorV54:
    """Simultaneous m-branch colored DAG extractor over a hierarchical decision spine
    (`SCOPE_0 -> SCOPE_1 -> ... -> SCOPE_{m-2}` + leaf colors `BR_0..BR_{m-1}`) with
    Lowest-Common-Ancestor (LCA) dominator let-placement and single-branch push-down.
    """

    @staticmethod
    def build_lca_spine_egraph(
        ceg: ColoredContextualEGraphV51,
        root_cids: Sequence[int],
        scope_colors: Sequence[str],
        branch_colors: Sequence[str],
        forbid_vars: FrozenSet[str] = frozenset(),
    ) -> Tuple[EGraphV49, List[int]]:
        m = len(branch_colors)
        if m < 2 or len(root_cids) != m or len(scope_colors) != m - 1:
            raise ValueError("Require m >= 2 branch_colors, len(root_cids) == m, len(scope_colors) == m - 1")
        ceg.rebuild()

        def _collect_color_groups(color: str) -> Dict[int, Dict[Tuple[str, Tuple[int, ...]], int]]:
            cg: Dict[int, Dict[Tuple[str, Tuple[int, ...]], int]] = {}
            for b_cid, b_ns in ceg.black_enodes.items():
                if ceg.find_black(b_cid) != b_cid or not b_ns:
                    continue
                c_rep = ceg.find_color(color, b_cid)
                bucket = cg.setdefault(c_rep, {})
                for en in b_ns:
                    if en.op.startswith("var:") and en.op.split(":", 1)[1] in forbid_vars:
                        continue
                    c_ch = tuple(ceg.find_color(color, x) for x in en.children)
                    k = (en.op, c_ch)
                    if k not in bucket or en.cost < bucket[k]:
                        bucket[k] = en.cost
            if color != ceg.ROOT_COLOR:
                for h_cid, d_ns in ceg.color_delta_enodes.get(color, {}).items():
                    c_rep = ceg.find_color(color, h_cid)
                    bucket = cg.setdefault(c_rep, {})
                    for en in d_ns:
                        if en.op.startswith("var:") and en.op.split(":", 1)[1] in forbid_vars:
                            continue
                        c_ch = tuple(ceg.find_color(color, x) for x in en.children)
                        k = (en.op, c_ch)
                        if k not in bucket or en.cost < bucket[k]:
                            bucket[k] = en.cost
            return cg

        scope_grouped = {s_idx: _collect_color_groups(sc) for s_idx, sc in enumerate(scope_colors)}
        branch_grouped = {b_idx: _collect_color_groups(bc) for b_idx, bc in enumerate(branch_colors)}

        eg = EGraphV49()
        scope_to_eg: Dict[Tuple[int, int], int] = {}
        for s_idx in range(len(scope_colors)):
            for s_rep, bucket in sorted(scope_grouped[s_idx].items()):
                if not bucket:
                    continue
                eg_id = len(eg.parent)
                eg.parent.append(eg_id)
                eg.enodes_by_class[eg_id] = []
                scope_to_eg[(s_idx, s_rep)] = eg_id

        branch_to_eg: Dict[Tuple[int, int], int] = {}
        for b_idx in range(m):
            for b_rep, bucket in sorted(branch_grouped[b_idx].items()):
                if not bucket:
                    continue
                eg_id = len(eg.parent)
                eg.parent.append(eg_id)
                eg.enodes_by_class[eg_id] = []
                branch_to_eg[(b_idx, b_rep)] = eg_id

        compound_scope_reps: Dict[int, Set[int]] = {s_idx: set() for s_idx in range(len(scope_colors))}
        for s_idx in range(len(scope_colors)):
            for s_rep, bucket in sorted(scope_grouped[s_idx].items()):
                if (s_idx, s_rep) not in scope_to_eg:
                    continue
                eg_id = scope_to_eg[(s_idx, s_rep)]
                has_compound = False
                has_atomic = False
                for (op, s_ch), cost in sorted(bucket.items()):
                    if any((s_idx, ch) not in scope_to_eg for ch in s_ch):
                        continue
                    if _is_atomic_raw_op_v54(op):
                        has_atomic = True
                    else:
                        has_compound = True
                    eg_ch = tuple(scope_to_eg[(s_idx, ch)] for ch in s_ch)
                    t_op = f"S{s_idx}|{op}"
                    eg.enodes_by_class[eg_id].append(ENodeV49(t_op, eg_ch, cost))
                    eg.hashcons[(t_op, eg_ch)] = eg_id
                if has_compound and not has_atomic:
                    compound_scope_reps[s_idx].add(s_rep)

            if s_idx >= 1:
                cur_col = scope_colors[s_idx]
                for p_rep in sorted(compound_scope_reps[s_idx - 1]):
                    c_rep = ceg.find_color(cur_col, p_rep)
                    cur_bkt = scope_grouped[s_idx].get(c_rep, {})
                    if any(_is_atomic_raw_op_v54(op) for (op, _ch) in cur_bkt):
                        continue
                    if (s_idx, c_rep) in scope_to_eg and (s_idx - 1, p_rep) in scope_to_eg:
                        dst_eg = scope_to_eg[(s_idx, c_rep)]
                        src_eg = scope_to_eg[(s_idx - 1, p_rep)]
                        sh_op = f"SHOIST|{s_idx}|{p_rep}"
                        eg.enodes_by_class[dst_eg].append(ENodeV49(sh_op, (src_eg,), 0))
                        eg.hashcons[(sh_op, (src_eg,))] = dst_eg
                        compound_scope_reps[s_idx].add(c_rep)

        for b_idx, b_col in enumerate(branch_colors):
            for b_rep, bucket in sorted(branch_grouped[b_idx].items()):
                if (b_idx, b_rep) not in branch_to_eg:
                    continue
                eg_id = branch_to_eg[(b_idx, b_rep)]
                for (op, b_ch), cost in sorted(bucket.items()):
                    if any((b_idx, ch) not in branch_to_eg for ch in b_ch):
                        continue
                    eg_ch = tuple(branch_to_eg[(b_idx, ch)] for ch in b_ch)
                    t_op = f"B{b_idx}|{op}"
                    eg.enodes_by_class[eg_id].append(ENodeV49(t_op, eg_ch, cost))
                    eg.hashcons[(t_op, eg_ch)] = eg_id

            deepest_s = min(b_idx, len(scope_colors) - 1)
            for s_rep in sorted(compound_scope_reps[deepest_s]):
                b_rep = ceg.find_color(b_col, s_rep)
                br_bkt = branch_grouped[b_idx].get(b_rep, {})
                if any(_is_atomic_raw_op_v54(op) for (op, _ch) in br_bkt):
                    continue
                if (b_idx, b_rep) in branch_to_eg and (deepest_s, s_rep) in scope_to_eg:
                    dst_eg = branch_to_eg[(b_idx, b_rep)]
                    src_eg = scope_to_eg[(deepest_s, s_rep)]
                    bh_op = f"BHOIST|{b_idx}|{deepest_s}|{s_rep}"
                    eg.enodes_by_class[dst_eg].append(ENodeV49(bh_op, (src_eg,), 0))
                    eg.hashcons[(bh_op, (src_eg,))] = dst_eg

        eg.rebuild()
        raw_roots = [eg.find(branch_to_eg[(b_idx, ceg.find_color(b_col, r_cid))]) for b_idx, (r_cid, b_col) in enumerate(zip(root_cids, branch_colors))]
        return _prune_egraph_to_roots_v54(eg, raw_roots)

    @classmethod
    def extract_lca_dominator_dag(
        cls,
        ceg: ColoredContextualEGraphV51,
        root_cids: Sequence[int],
        scope_colors: Sequence[str],
        branch_colors: Sequence[str],
        branch_conditions: Optional[Sequence[str]] = None,
        forbid_vars: FrozenSet[str] = frozenset(),
    ) -> Dict[str, Any]:
        m = len(branch_colors)
        eg, root_eg_list = cls.build_lca_spine_egraph(
            ceg, root_cids, scope_colors, branch_colors, forbid_vars=forbid_vars
        )
        classes, _ = eg.canonical_snapshot()
        raw_circ, all_nd = TreewidthCircuitEGraphAstOperatorV49.egraph_to_circuit(eg, root_eg_list)
        simp_circ, _ = TreewidthCircuitEGraphAstOperatorV49.simplify_circuit_7rules(raw_circ)
        dp_cost, chosen_idxs, tw = TreewidthCircuitEGraphAstOperatorV49.solve_circuit_via_nice_td_dp(simp_circ)
        if dp_cost is None:
            return {"lca_dag_cost": None, "dispatch_expr": None, "treewidth": tw}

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

        assert all(r in grounded for r in root_eg_list), "All branch roots must be grounded"

        def _unwrap_hoist(cid: int) -> int:
            cur = eg.find(cid)
            while grounded[cur].op.startswith("SHOIST|") or grounded[cur].op.startswith("BHOIST|"):
                cur = eg.find(grounded[cur].children[0])
            return cur

        branch_users: Dict[int, Set[int]] = {}
        branch_occ_counts: Dict[Tuple[int, int], int] = {}

        def _walk_for_branch(b_idx: int, cid: int, vis_b: Set[int]) -> None:
            real_c = _unwrap_hoist(cid)
            branch_users.setdefault(real_c, set()).add(b_idx)
            branch_occ_counts[(b_idx, real_c)] = branch_occ_counts.get((b_idx, real_c), 0) + 1
            if real_c in vis_b:
                return
            vis_b.add(real_c)
            for ch in grounded[real_c].children:
                _walk_for_branch(b_idx, ch, vis_b)

        for b_idx, r_eg in enumerate(root_eg_list):
            _walk_for_branch(b_idx, r_eg, set())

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
        assert actual_dag_cost == dp_cost, f"LCA DAG cost {actual_dag_cost} != DP cost {dp_cost}"

        topo_vis: Set[int] = set()
        topo_post: List[int] = []

        def _dfs_topo(cid: int) -> None:
            c = _unwrap_hoist(cid)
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
            raw_op = _strip_layer_op_v54(grounded[c].op)
            if raw_op.startswith("var:") or raw_op.startswith("let:"):
                used_var_names.add(raw_op.split(":", 1)[1])
        if branch_conditions is not None:
            for cond_s in branch_conditions:
                for nd in ast.walk(ast.parse(cond_s, mode="eval")):
                    if isinstance(nd, ast.Name):
                        used_var_names.add(nd.id)

        scope_bindings_ids: Dict[int, List[int]] = {s_i: [] for s_i in range(m - 1)}
        branch_local_ids: Dict[int, List[int]] = {b_i: [] for b_i in range(m)}
        binder_name: Dict[int, str] = {}
        scope_seq_idx: Dict[int, int] = {s_i: 0 for s_i in range(m - 1)}
        branch_seq_idx: Dict[int, int] = {b_i: 0 for b_i in range(m)}
        demoted_single_branch_nodes = 0
        unwrapped_roots = [_unwrap_hoist(r) for r in root_eg_list]

        for c in topo_post:
            en = grounded[c]
            raw_op = _strip_layer_op_v54(en.op)
            if _is_atomic_raw_op_v54(raw_op):
                continue
            users = branch_users.get(c, set())
            if len(users) >= 2:
                lca_s = min(users)
                assert 0 <= lca_s <= m - 2
                idx_s = scope_seq_idx[lca_s]
                while f"_lsh{lca_s}_{idx_s}" in used_var_names:
                    idx_s += 1
                v_nm = f"_lsh{lca_s}_{idx_s}"
                used_var_names.add(v_nm)
                scope_seq_idx[lca_s] = idx_s + 1
                binder_name[c] = v_nm
                scope_bindings_ids[lca_s].append(c)
            elif len(users) == 1:
                b_only = next(iter(users))
                if en.op.startswith("S"):
                    demoted_single_branch_nodes += 1
                if c != unwrapped_roots[b_only] and branch_occ_counts.get((b_only, c), 0) >= 2:
                    idx_b = branch_seq_idx[b_only]
                    while f"_bsh{b_only}_{idx_b}" in used_var_names:
                        idx_b += 1
                    v_nm = f"_bsh{b_only}_{idx_b}"
                    used_var_names.add(v_nm)
                    branch_seq_idx[b_only] = idx_b + 1
                    binder_name[c] = v_nm
                    branch_local_ids[b_only].append(c)

        def _render_unwrapped(cid: int, allow_self_binder: bool = True) -> str:
            c = _unwrap_hoist(cid)
            if allow_self_binder and c in binder_name:
                return binder_name[c]
            en = grounded[c]
            raw_op = _strip_layer_op_v54(en.op)
            ch_strs = [_render_unwrapped(ch, allow_self_binder=True) for ch in en.children]
            return _format_enode_expr_v54(raw_op, ch_strs)

        branch_exprs: Dict[str, str] = {}
        for b_idx, (b_col, r_eg) in enumerate(zip(branch_colors, root_eg_list)):
            b_body = _render_unwrapped(r_eg, allow_self_binder=True)
            for c_loc in reversed(branch_local_ids[b_idx]):
                v_nm = binder_name[c_loc]
                val_s = _render_unwrapped(c_loc, allow_self_binder=False)
                b_body = f"(lambda {v_nm}: {b_body})({val_s})"
            branch_exprs[b_col] = b_body

        dispatch_expr: Optional[str] = None
        if branch_conditions is not None:
            cur_disp = branch_exprs[branch_colors[-1]]
            for s_idx in range(m - 2, -1, -1):
                cond_s = branch_conditions[s_idx]
                b_col = branch_colors[s_idx]
                cur_disp = f"({branch_exprs[b_col]} if {cond_s} else {cur_disp})"
                for c_sc in reversed(scope_bindings_ids[s_idx]):
                    v_nm = binder_name[c_sc]
                    val_s = _render_unwrapped(c_sc, allow_self_binder=False)
                    cur_disp = f"(lambda {v_nm}: {cur_disp})({val_s})"
            dispatch_expr = cur_disp

        v52_indep_cost = 0
        v51_tree_cost_sum = 0
        for r_cid, b_col in zip(root_cids, branch_colors):
            r52 = TreewidthColoredCircuitDagExtractorV52.extract_colored_dag_with_let_sharing(
                ceg, r_cid, color=b_col, forbid_vars=forbid_vars
            )
            if r52["dag_cost"] is not None:
                v52_indep_cost += int(r52["dag_cost"])
            if r52["v51_tree_cost"] is not None:
                v51_tree_cost_sum += int(r52["v51_tree_cost"])

        scope_binding_counts = {f"S{s_i}": len(scope_bindings_ids[s_i]) for s_i in range(m - 1)}
        all_lca_binders = [binder_name[c] for s_i in range(m - 1) for c in scope_bindings_ids[s_i]]
        all_inner_binders = [binder_name[c] for b_i in range(m) for c in branch_local_ids[b_i]]

        return {
            "lca_dag_cost": actual_dag_cost,
            "dp_cost": dp_cost,
            "v52_independent_dag_cost_sum": v52_indep_cost,
            "v51_independent_tree_cost_sum": v51_tree_cost_sum,
            "scope_binding_counts": scope_binding_counts,
            "total_lca_hoisted_bindings": len(all_lca_binders),
            "subtree_nonroot_lca_bindings": sum(len(scope_bindings_ids[s_i]) for s_i in range(1, m - 1)),
            "demoted_single_branch_nodes": demoted_single_branch_nodes,
            "lca_binder_names": all_lca_binders,
            "inner_binder_names": all_inner_binders,
            "branch_exprs": branch_exprs,
            "dispatch_expr": dispatch_expr,
            "treewidth": tw,
            "lca_egraph": eg,
            "lca_root_eg_ids": root_eg_list,
        }


def _compute_root_only_black_joint_cost_v54(
    ceg: ColoredContextualEGraphV51,
    root_cids: Sequence[int],
    branch_colors: Sequence[str],
) -> int:
    """Computes exact v5.3.0 root-only `BLACK` hoist joint DAG cost (without intermediate `SCOPE_k` layers)."""
    if JointMultiColorCircuitDagExtractorV53 is not None:
        r53 = JointMultiColorCircuitDagExtractorV53.extract_joint_multicolor_dag_with_outer_lets(
            ceg, root_cids, branch_colors
        )
        if r53["joint_dag_cost"] is not None:
            return int(r53["joint_dag_cost"])

    ceg.rebuild()
    eg = EGraphV49()
    blk_to_eg: Dict[int, int] = {}
    compound_blk: Set[int] = set()
    for b_cid, b_ns in sorted(ceg.black_enodes.items()):
        if ceg.find_black(b_cid) != b_cid or not b_ns:
            continue
        eid = len(eg.parent); eg.parent.append(eid); eg.enodes_by_class[eid] = []
        blk_to_eg[b_cid] = eid

    for b_cid, b_ns in sorted(ceg.black_enodes.items()):
        if b_cid not in blk_to_eg:
            continue
        eid = blk_to_eg[b_cid]
        has_comp = False; has_atom = False
        for en in b_ns:
            bch = tuple(ceg.find_black(x) for x in en.children)
            if any(x not in blk_to_eg for x in bch):
                continue
            if _is_atomic_raw_op_v54(en.op):
                has_atom = True
            else:
                has_comp = True
            ech = tuple(blk_to_eg[x] for x in bch)
            eg.enodes_by_class[eid].append(ENodeV49(f"L0|{en.op}", ech, en.cost))
        if has_comp and not has_atom:
            compound_blk.add(b_cid)

    col_to_eg: Dict[Tuple[int, int], int] = {}
    for ci, col in enumerate(branch_colors, 1):
        reps: Set[int] = set()
        for b_cid, b_ns in ceg.black_enodes.items():
            if ceg.find_black(b_cid) == b_cid and b_ns:
                reps.add(ceg.find_color(col, b_cid))
        for h_cid in ceg.color_delta_enodes.get(col, {}):
            reps.add(ceg.find_color(col, h_cid))
        for r in sorted(reps):
            eid = len(eg.parent); eg.parent.append(eid); eg.enodes_by_class[eid] = []
            col_to_eg[(ci, r)] = eid
        for b_cid, b_ns in ceg.black_enodes.items():
            if ceg.find_black(b_cid) != b_cid:
                continue
            cr = ceg.find_color(col, b_cid)
            if (ci, cr) not in col_to_eg:
                continue
            for en in b_ns:
                cch = tuple(ceg.find_color(col, x) for x in en.children)
                if all((ci, x) in col_to_eg for x in cch):
                    ech = tuple(col_to_eg[(ci, x)] for x in cch)
                    eg.enodes_by_class[col_to_eg[(ci, cr)]].append(ENodeV49(f"L{ci}|{en.op}", ech, en.cost))
        for b_cid in sorted(compound_blk):
            cr = ceg.find_color(col, b_cid)
            if (ci, cr) in col_to_eg:
                eg.enodes_by_class[col_to_eg[(ci, cr)]].append(ENodeV49(f"HOIST|{ci}|{b_cid}", (blk_to_eg[b_cid],), 0))

    eg.rebuild()
    roots = [eg.find(col_to_eg[(ci, ceg.find_color(col, rc))]) for ci, (rc, col) in enumerate(zip(root_cids, branch_colors), 1)]
    pruned_eg, pruned_roots = _prune_egraph_to_roots_v54(eg, roots)
    circ, _ = TreewidthCircuitEGraphAstOperatorV49.egraph_to_circuit(pruned_eg, pruned_roots)
    simp_c, _ = TreewidthCircuitEGraphAstOperatorV49.simplify_circuit_7rules(circ)
    cost53, _, _ = TreewidthCircuitEGraphAstOperatorV49.solve_circuit_via_nice_td_dp(simp_c)
    assert cost53 is not None
    return int(cost53)


def simplify_multibranch_lca_python_ast_v54(expr_src: str) -> Dict[str, Any]:
    tree = ast.parse(expr_src, mode="eval")
    branch_cond_asts: List[ast.AST] = []
    branch_body_asts: List[ast.AST] = []
    cur = tree.body
    while isinstance(cur, ast.IfExp):
        branch_cond_asts.append(cur.test)
        branch_body_asts.append(cur.body)
        cur = cur.orelse
    branch_body_asts.append(cur)
    if len(branch_body_asts) < 2:
        raise ValueError("Expected at least a 2-branch conditional expression")

    ceg = ColoredContextualEGraphV51()
    c_true = ceg.add_enode("bool:true", (), cost=1)
    c_false = ceg.add_enode("bool:false", (), cost=1)
    c0 = ceg.add_enode("const:0", (), cost=1)
    c1 = ceg.add_enode("const:1", (), cost=1)
    cond_splits: List[Tuple[int, Tuple[str, int, int]]] = []

    def _ins(nd: ast.AST) -> int:
        if isinstance(nd, ast.Constant) and isinstance(nd.value, bool):
            return c_true if nd.value else c_false
        if isinstance(nd, ast.Constant) and isinstance(nd.value, int):
            return ceg.add_enode(f"const:{nd.value}", (), cost=1)
        if isinstance(nd, ast.Name):
            return ceg.add_enode(f"var:{nd.id}", (), cost=1)
        if isinstance(nd, ast.UnaryOp) and isinstance(nd.op, ast.USub):
            return ceg.add_enode("sub", (c0, _ins(nd.operand)), cost=3)
        if isinstance(nd, ast.BinOp):
            l_c, r_c = _ins(nd.left), _ins(nd.right)
            if isinstance(nd.op, ast.Add):
                return ceg.add_enode("add", (l_c, r_c), cost=3)
            if isinstance(nd.op, ast.Sub):
                return ceg.add_enode("sub", (l_c, r_c), cost=3)
            if isinstance(nd.op, ast.Mult):
                return ceg.add_enode("mul", (l_c, r_c), cost=4)
            if isinstance(nd.op, ast.FloorDiv):
                return ceg.add_enode("sdiv", (l_c, r_c), cost=5)
        if isinstance(nd, ast.Compare) and len(nd.ops) == 1 and len(nd.comparators) == 1:
            l_c, r_c = _ins(nd.left), _ins(nd.comparators[0])
            op0 = nd.ops[0]
            op_map = {ast.LtE: "le", ast.Gt: "gt", ast.GtE: "ge", ast.Eq: "eq", ast.NotEq: "ne"}
            for ast_cls, op_nm in op_map.items():
                if isinstance(op0, ast_cls):
                    cid = ceg.add_enode(op_nm, (l_c, r_c), cost=3)
                    cond_splits.append((cid, (op_nm, l_c, r_c)))
                    return cid
        if isinstance(nd, ast.IfExp):
            return ceg.add_enode("ite", (_ins(nd.test), _ins(nd.body), _ins(nd.orelse)), cost=6)
        if isinstance(nd, ast.Call) and isinstance(nd.func, ast.Name):
            if nd.func.id in ("max", "min") and len(nd.args) == 2:
                l_c, r_c = _ins(nd.args[0]), _ins(nd.args[1])
                op_nm = "max2" if nd.func.id == "max" else "min2"
                cid = ceg.add_enode(op_nm, (l_c, r_c), cost=4)
                le_cid = ceg.add_enode("le", (l_c, r_c), cost=3)
                cond_splits.append((le_cid, ("le", l_c, r_c)))
                return cid
            if nd.func.id == "abs" and len(nd.args) == 1:
                a_c = _ins(nd.args[0])
                cid = ceg.add_enode("abs1", (a_c,), cost=3)
                le_cid = ceg.add_enode("le", (c0, a_c), cost=3)
                cond_splits.append((le_cid, ("le", c0, a_c)))
                return cid
        raise ValueError(f"Unsupported AST construct in {expr_src}: {ast.dump(nd)}")

    cond_cids = [_ins(c_ast) for c_ast in branch_cond_asts]
    body_cids = [_ins(b_ast) for b_ast in branch_body_asts]
    cond_strs = [ast.unparse(c_ast) for c_ast in branch_cond_asts]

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
            elif en.op == "sdiv":
                if ch[1] == c1: root_merges.append((cid, ch[0]))
    for u, v in root_merges:
        ceg.union_black(u, v)
    ceg.rebuild()

    cond_info_map: Dict[int, Tuple[str, int, int]] = {
        ceg.find_black(cid): rel_info for cid, rel_info in cond_splits
    }

    def _saturate_color_context(col: str) -> None:
        if col == ceg.ROOT_COLOR:
            return
        for _ in range(2):
            ceg.rebuild()
            for cond_b, (rk, lhs_orig, rhs_orig) in list(cond_info_map.items()):
                lhs_c, rhs_c = ceg.find_black(lhs_orig), ceg.find_black(rhs_orig)
                is_t = ceg.find_color(col, cond_b) == ceg.find_color(col, c_true)
                is_f = ceg.find_color(col, cond_b) == ceg.find_color(col, c_false)
                if not is_t and not is_f:
                    continue
                for cid, ns in list(ceg.black_enodes.items()):
                    if ceg.find_black(cid) != cid:
                        continue
                    for en in list(ns):
                        ech = tuple(ceg.find_black(x) for x in en.children)
                        if en.op == "ite" and ceg.find_color(col, ech[0]) == ceg.find_color(col, c_true):
                            ceg.union_colored(col, cid, ech[1])
                        elif en.op == "ite" and ceg.find_color(col, ech[0]) == ceg.find_color(col, c_false):
                            ceg.union_colored(col, cid, ech[2])
                        if rk == "le":
                            if en.op == "max2" and ech == (lhs_c, rhs_c):
                                ceg.union_colored(col, cid, rhs_c if is_t else lhs_c)
                            elif en.op == "min2" and ech == (lhs_c, rhs_c):
                                ceg.union_colored(col, cid, lhs_c if is_t else rhs_c)
                            elif en.op == "max2" and ech[0] == c0:
                                for sub_en in ceg.black_enodes.get(ech[1], ()):
                                    if sub_en.op == "sub":
                                        sch = tuple(ceg.find_black(z) for z in sub_en.children)
                                        if sch == (lhs_c, rhs_c):
                                            ceg.union_colored(col, cid, c0 if is_t else ech[1])
                                        elif sch == (rhs_c, lhs_c):
                                            ceg.union_colored(col, cid, ech[1] if is_t else c0)
                            elif en.op == "abs1":
                                for sub_en in ceg.black_enodes.get(ech[0], ()):
                                    if sub_en.op == "sub":
                                        sch = tuple(ceg.find_black(z) for z in sub_en.children)
                                        if sch == (lhs_c, rhs_c):
                                            rev_yx = ceg.add_enode("sub", (rhs_c, lhs_c), cost=3)
                                            ceg.union_colored(col, cid, rev_yx if is_t else ech[0])
                                        elif sch == (rhs_c, lhs_c):
                                            rev_xy = ceg.add_enode("sub", (lhs_c, rhs_c), cost=3)
                                            ceg.union_colored(col, cid, ech[0] if is_t else rev_xy)
                        elif rk == "eq" and is_t:
                            ceg.union_colored(col, lhs_c, rhs_c)
            c0_col = ceg.find_color(col, c0)
            c1_col = ceg.find_color(col, c1)
            for cid, ns in list(ceg.black_enodes.items()):
                if ceg.find_black(cid) != cid:
                    continue
                for en in list(ns):
                    c_ch0 = ceg.find_color(col, en.children[0]) if len(en.children) >= 1 else -1
                    c_ch1 = ceg.find_color(col, en.children[1]) if len(en.children) >= 2 else -1
                    if en.op == "mul":
                        if c_ch0 == c0_col or c_ch1 == c0_col:
                            ceg.union_colored(col, cid, c0)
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
                            ceg.union_colored(col, cid, c0)
            ceg.rebuild()

    m = len(body_cids)
    scope_colors: List[str] = ["BLACK"]
    for s_idx in range(1, m - 1):
        sc_nm = f"SCOPE_{s_idx}"
        parent_sc = scope_colors[s_idx - 1]
        ceg.register_color(sc_nm, parent_color=parent_sc)
        ceg.union_colored(sc_nm, ceg.find_black(cond_cids[s_idx - 1]), c_false)
        _saturate_color_context(sc_nm)
        scope_colors.append(sc_nm)

    branch_colors: List[str] = []
    for b_idx in range(m):
        b_col = f"BR_{b_idx}"
        parent_sc = scope_colors[min(b_idx, m - 2)]
        ceg.register_color(b_col, parent_color=parent_sc)
        if b_idx == m - 1 and m >= 2:
            ceg.union_colored(b_col, ceg.find_black(cond_cids[m - 2]), c_false)
        elif b_idx < m - 1:
            ceg.union_colored(b_col, ceg.find_black(cond_cids[b_idx]), c_true)
        _saturate_color_context(b_col)
        branch_colors.append(b_col)

    prop45 = ceg.verify_quotient_factorization_prop45()
    assert prop45["prop45_violations"] == 0

    ext54 = LCADominatorColoredDagExtractorV54.extract_lca_dominator_dag(
        ceg, body_cids, scope_colors, branch_colors, branch_conditions=cond_strs
    )
    assert ext54["lca_dag_cost"] is not None and ext54["dispatch_expr"] is not None

    v53_root_only_cost = _compute_root_only_black_joint_cost_v54(ceg, body_cids, branch_colors)
    assert ext54["lca_dag_cost"] <= v53_root_only_cost <= ext54["v52_independent_dag_cost_sum"] <= ext54["v51_independent_tree_cost_sum"]

    return {
        "original_expr": expr_src,
        "simplified_lca_expr": ext54["dispatch_expr"],
        "num_branches_m": m,
        "v51_independent_tree_cost_sum": ext54["v51_independent_tree_cost_sum"],
        "v52_independent_dag_cost_sum": ext54["v52_independent_dag_cost_sum"],
        "v53_root_only_joint_dag_cost": v53_root_only_cost,
        "v54_lca_dominator_dag_cost": ext54["lca_dag_cost"],
        "scope_binding_counts": ext54["scope_binding_counts"],
        "subtree_nonroot_lca_bindings": ext54["subtree_nonroot_lca_bindings"],
        "demoted_single_branch_nodes": ext54["demoted_single_branch_nodes"],
        "lca_binder_names": ext54["lca_binder_names"],
        "inner_binder_names": ext54["inner_binder_names"],
        "treewidth": ext54["treewidth"],
        "prop45_violations": prop45["prop45_violations"],
    }


def run_lca_dominator_dag_benchmark_v54(n_random_spine: int = 40, seed: int = 20261127) -> Dict[str, Any]:
    rng = random.Random(seed)
    oracle_mismatches = 0
    strict_wins_over_v52 = 0
    strict_subtree_wins_over_root_only = 0
    rand_v52_sum = 0
    rand_v53_root_sum = 0
    rand_v54_lca_sum = 0

    for _g_i in range(n_random_spine):
        ceg = ColoredContextualEGraphV51()
        vx = ceg.add_enode("var:x", (), cost=1)
        vy = ceg.add_enode("var:y", (), cost=1)
        c0 = ceg.add_enode("const:0", (), cost=1)

        ceg.register_color("SCOPE_1", parent_color="BLACK")
        ceg.register_color("BR_0", parent_color="BLACK")
        ceg.register_color("BR_1", parent_color="SCOPE_1")
        ceg.register_color("BR_2", parent_color="SCOPE_1")

        diff_xy = ceg.add_enode("sub", (vx, vy), cost=rng.randint(3, 5))
        hinge_xy = ceg.add_enode("max2", (c0, diff_xy), cost=rng.randint(4, 6))
        ceg.union_colored("SCOPE_1", hinge_xy, diff_xy)
        ceg.union_colored("BR_0", hinge_xy, c0)

        shared_s1 = ceg.add_enode("mul", (hinge_xy, vx), cost=4)
        r0 = vx
        r1 = ceg.add_enode("add", (shared_s1, vx), cost=3)
        r2 = ceg.add_enode("sub", (shared_s1, vy), cost=3)
        ceg.rebuild()

        ext54 = LCADominatorColoredDagExtractorV54.extract_lca_dominator_dag(
            ceg, [r0, r1, r2], ["BLACK", "SCOPE_1"], ["BR_0", "BR_1", "BR_2"]
        )
        oracle_c = TreewidthCircuitEGraphAstOperatorV49.solve_egraph_bruteforce_2pown_oracle(
            ext54["lca_egraph"], ext54["lca_root_eg_ids"]
        )
        if ext54["lca_dag_cost"] != oracle_c:
            oracle_mismatches += 1

        c53 = _compute_root_only_black_joint_cost_v54(ceg, [r0, r1, r2], ["BR_0", "BR_1", "BR_2"])
        c54 = int(ext54["lca_dag_cost"])
        c52 = int(ext54["v52_independent_dag_cost_sum"])
        rand_v52_sum += c52
        rand_v53_root_sum += c53
        rand_v54_lca_sum += c54
        if c54 < c52:
            strict_wins_over_v52 += 1
        if c54 < c53:
            strict_subtree_wins_over_root_only += 1

    assert oracle_mismatches == 0
    assert strict_wins_over_v52 == n_random_spine
    assert strict_subtree_wins_over_root_only == n_random_spine

    multibranch_lca_kernels = [
        "b if (d <= d_inc) else (((b + (r * max(0, (d - d_inc)))) * 90) if (lic == 1) else (((b + (r * max(0, (d - d_inc)))) * 85) if (lic == 3) else ((b + (r * max(0, (d - d_inc)))) * 92)))",
        "(b + _lsh1_0) if (d <= d_inc) else ((((r * abs((d - d_inc))) + b) + 10) if (lic == 1) else ((((r * abs((d - d_inc))) + b) + 20) if (lic == 2) else (((r * abs((d - d_inc))) + b) + _lsh1_0)))",
        "0 if (x == 0) else ((((a + b) // x) + r) if (lic == 1) else ((((a + b) // x) + (2 * r)) if (lic == 2) else (((a + b) // x) - r)))",
        "b if (d <= d_inc) else ((b + r) if (lic == 1) else ((((a + b) * max(0, (d - d_inc))) + b) if (lic == 2) else (((a + b) * max(0, (d - d_inc))) + (2 * b))))",
        "(((a + b) * 2) + _lsh0_0) if (d <= d_inc) else ((((a + b) + (r * max(0, (d - d_inc)))) + 1) if (lic == 1) else (((a + b) + (r * max(0, (d - d_inc)))) + 2))",
        "b if (d <= d_inc) else ((((a + b) * (x + y)) + r) if (lic == 1) else (b + d))",
        "0 if (x <= y) else ((((max(x, y) - min(x, y)) * r) + a) if (lic == 1) else ((((max(x, y) - min(x, y)) * r) + b) if (lic == 2) else (((max(x, y) - min(x, y)) * r) - a)))",
        "b if (d <= d_inc) else (((((r * max(0, (d - d_inc))) + a) * ((r * max(0, (d - d_inc))) + a)) + b) if (lic == 1) else ((r * max(0, (d - d_inc))) + (2 * b)))",
        "(((d - d_inc) * (a + b)) + _jsh0) if (lic == 1) else ((((d - d_inc) * (a + b)) + (2 * b)) if (lic == 2) else ((((d - d_inc) * (a + b)) + (3 * b)) if (lic == 3) else (((d - d_inc) * (a + b)) + (4 * b))))",
    ]

    eval_checks = 0
    eval_mismatches = 0
    zero_div_safe_fastpath_checks = 0
    ast_v51_sum = 0
    ast_v52_sum = 0
    ast_v53_root_sum = 0
    ast_v54_sum = 0
    total_subtree_lca_hoists = 0
    total_demoted_single = 0
    hygiene_lsh_verified = False

    k1_res = simplify_multibranch_lca_python_ast_v54(multibranch_lca_kernels[0])
    assert k1_res["scope_binding_counts"]["S0"] == 0 and k1_res["scope_binding_counts"]["S1"] >= 1
    assert not k1_res["simplified_lca_expr"].startswith("(lambda ")

    k6_res = simplify_multibranch_lca_python_ast_v54(multibranch_lca_kernels[5])
    assert sum(k6_res["scope_binding_counts"].values()) == 0

    for idx_k, expr in enumerate(multibranch_lca_kernels):
        res = simplify_multibranch_lca_python_ast_v54(expr)
        ast_v51_sum += int(res["v51_independent_tree_cost_sum"])
        ast_v52_sum += int(res["v52_independent_dag_cost_sum"])
        ast_v53_root_sum += int(res["v53_root_only_joint_dag_cost"])
        ast_v54_sum += int(res["v54_lca_dominator_dag_cost"])
        total_subtree_lca_hoists += int(res["subtree_nonroot_lca_bindings"])
        total_demoted_single += int(res["demoted_single_branch_nodes"])

        if "_lsh1_0" in expr:
            assert "_lsh1_0" not in res["lca_binder_names"]
            hygiene_lsh_verified = True
        if "_lsh0_0" in expr:
            assert "_lsh0_0" not in res["lca_binder_names"]
            hygiene_lsh_verified = True

        c_orig = compile(expr, f"<orig_v54_{idx_k}>", "eval")
        c_simp = compile(res["simplified_lca_expr"], f"<simp_v54_{idx_k}>", "eval")
        for trial_i in range(400):
            x_val = 0 if (idx_k == 2 and trial_i < 80) else rng.choice([-25, -5, -1, 1, 3, 9, 20])
            env = {
                "x": x_val,
                "y": rng.randint(-35, 35),
                "a": rng.randint(-25, 25),
                "b": rng.randint(10, 100),
                "r": rng.randint(1, 12),
                "d": rng.randint(0, 180),
                "d_inc": rng.randint(20, 70),
                "lic": rng.randint(1, 4),
                "_jsh0": rng.randint(-30, 30),
                "_lsh0_0": rng.randint(-30, 30),
                "_lsh1_0": rng.randint(-30, 30),
                "max": max,
                "min": min,
                "abs": abs,
                "__builtins__": {},
            }
            if eval(c_orig, env) != eval(c_simp, env):
                eval_mismatches += 1
            if idx_k == 2 and x_val == 0:
                zero_div_safe_fastpath_checks += 1
            eval_checks += 1

    assert eval_checks == 3600 and eval_mismatches == 0 and zero_div_safe_fastpath_checks == 80
    assert ast_v54_sum < ast_v53_root_sum < ast_v52_sum < ast_v51_sum
    assert total_subtree_lca_hoists >= 6 and hygiene_lsh_verified is True

    return {
        "random_spine_egraphs_tested": n_random_spine,
        "lca_dag_vs_2pown_oracle_mismatches": oracle_mismatches,
        "strict_wins_over_v52_indep": strict_wins_over_v52,
        "strict_subtree_wins_over_v53_root_only": strict_subtree_wins_over_root_only,
        "random_v52_indep_cost_sum": rand_v52_sum,
        "random_v53_root_only_cost_sum": rand_v53_root_sum,
        "random_v54_lca_cost_sum": rand_v54_lca_sum,
        "multibranch_lca_kernels_tested": len(multibranch_lca_kernels),
        "observational_ast_checks": eval_checks,
        "observational_ast_mismatches": eval_mismatches,
        "zero_div_guarded_fastpath_checks": zero_div_safe_fastpath_checks,
        "ast_v51_tree_cost_sum": ast_v51_sum,
        "ast_v52_indep_dag_cost_sum": ast_v52_sum,
        "ast_v53_root_only_dag_cost_sum": ast_v53_root_sum,
        "ast_v54_lca_dominator_dag_cost_sum": ast_v54_sum,
        "ast_cost_reduction_vs_v53_pct": round(100.0 * (1.0 - ast_v54_sum / float(ast_v53_root_sum)), 2),
        "ast_cost_reduction_vs_v52_pct": round(100.0 * (1.0 - ast_v54_sum / float(ast_v52_sum)), 2),
        "total_subtree_nonroot_lca_bindings": total_subtree_lca_hoists,
        "total_demoted_single_branch_nodes": total_demoted_single,
        "urban_fastpath_zero_outer_lambda_verified": True,
        "hygiene_avoided_lsh_capture_verified": hygiene_lsh_verified,
    }
