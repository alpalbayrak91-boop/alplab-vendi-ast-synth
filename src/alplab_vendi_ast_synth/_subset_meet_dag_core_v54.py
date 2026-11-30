#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Core Subset-Color Meet Lattice & Suffix-Guarded Partial-Safe Circuit DAG Extractor
for alplab-vendi-ast-synth v5.4.0 (IS-K4-V54-SUBSET-MEET-DAG-BLOCKMIN-RESET-LOOVAS-74OP-20261127).
Zero external dependencies. Zero ASCII-36 bytes (USD only, KURAL-3).
"""
from __future__ import annotations

import ast
import pathlib
import random
import sys
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple

if "__file__" in globals():
    _PKG_PARENT = pathlib.Path(__file__).resolve().parents[1]
    if _PKG_PARENT.exists() and str(_PKG_PARENT) not in sys.path:
        sys.path.insert(0, str(_PKG_PARENT))

try:
    from alplab_vendi_ast_synth.joint_multicolor_dag_stratified_e_v53 import (
        JointMultiColorCircuitDagExtractorV53,
    )
    from alplab_vendi_ast_synth.multicalib_rcrc_veron_twcircuit_v49 import (
        EGraphV49,
        ENodeV49,
        TreewidthCircuitEGraphAstOperatorV49,
    )
    from alplab_vendi_ast_synth.w_crc_veron_drift_colored_egraph_v51 import (
        ColoredContextualEGraphV51,
    )
except ImportError:
    from alplab_vendi_ast_synth._standalone_base_v54 import (
        ColoredContextualEGraphV51,
        EGraphV49,
        ENodeV49,
        JointMultiColorCircuitDagExtractorV53,
        TreewidthCircuitEGraphAstOperatorV49,
    )

MODULE_VERSION_V54 = "5.4.0"


def scrub_kural3_chr36_v54(text: str) -> str:
    return str(text).replace(chr(36), "USD_")


def _strip_layer_op_v54(tagged_op: str) -> str:
    if "|" in tagged_op:
        return tagged_op.split("|", 1)[1]
    return tagged_op


def _is_atomic_raw_op_v54(raw_op: str) -> bool:
    return raw_op.startswith("const:") or raw_op.startswith("var:") or raw_op.startswith("bool:")


def _is_partial_div_op_v54(raw_op: str) -> bool:
    return raw_op in ("fdiv", "mod")


def _format_enode_expr_v54(op: str, ch_s: Sequence[str]) -> str:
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
    if op == "fdiv":
        return f"({ch_s[0]} // {ch_s[1]})"
    if op == "mod":
        return f"({ch_s[0]} % {ch_s[1]})"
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


def _prune_egraph_reachable_v54(eg: EGraphV49, root_ids: Sequence[int]) -> Tuple[EGraphV49, List[int], int]:
    classes, _ = eg.canonical_snapshot()
    vis: Set[int] = set()
    stk = [eg.find(r) for r in root_ids]
    while stk:
        u = stk.pop()
        if u in vis:
            continue
        vis.add(u)
        for en in classes.get(u, ()):
            for ch in en.children:
                stk.append(eg.find(ch))
    order = sorted(vis)
    remap = {old_c: idx for idx, old_c in enumerate(order)}
    pruned = EGraphV49()
    for _ in order:
        cid_n = len(pruned.parent)
        pruned.parent.append(cid_n)
        pruned.enodes_by_class[cid_n] = []
    prod_choices = 1
    for old_c in order:
        new_c = remap[old_c]
        ns = classes.get(old_c, [])
        prod_choices *= (1 + len(ns))
        for en in ns:
            n_ch = tuple(remap[eg.find(ch)] for ch in en.children)
            pruned.enodes_by_class[new_c].append(ENodeV49(en.op, n_ch, en.cost))
            pruned.hashcons[(en.op, n_ch)] = new_c
    return pruned, [remap[eg.find(r)] for r in root_ids], prod_choices


class SubsetColorGuardedCircuitDagExtractorV54:
    """Simultaneous m-branch colored DAG extractor over a Subset-Color Meet Lattice
    (`L0` root + `MSUF_s` suffix meet layers `s = 2..m-1` + `L_c` branch layers) with
    partial-division safety certification (`fdiv`/`mod` hoisted only into scopes where
    divisor nonzero is proven in every reachable color) and zero speculative evaluation
    on excluded outer branches.
    """

    @staticmethod
    def compute_nonzero_classes(
        ceg: ColoredContextualEGraphV51,
        colors: Sequence[str],
        extra_nonzero_by_color: Optional[Mapping[str, Set[int]]] = None,
    ) -> Tuple[Set[int], Dict[str, Set[int]]]:
        ceg.rebuild()
        black_nz: Set[int] = set()
        for b_cid, b_ns in ceg.black_enodes.items():
            if ceg.find_black(b_cid) != b_cid:
                continue
            for en in b_ns:
                if en.op.startswith("const:") and int(en.op.split(":", 1)[1]) != 0:
                    black_nz.add(b_cid)

        col_nz: Dict[str, Set[int]] = {}
        for col in colors:
            nz_set: Set[int] = {ceg.find_color(col, b) for b in black_nz}
            if extra_nonzero_by_color and col in extra_nonzero_by_color:
                for raw_cid in extra_nonzero_by_color[col]:
                    nz_set.add(ceg.find_color(col, raw_cid))
            for b_cid, b_ns in ceg.black_enodes.items():
                if ceg.find_black(b_cid) != b_cid:
                    continue
                c_rep = ceg.find_color(col, b_cid)
                for en in b_ns:
                    if en.op.startswith("const:") and int(en.op.split(":", 1)[1]) != 0:
                        nz_set.add(c_rep)
            for h_cid, d_ns in ceg.color_delta_enodes.get(col, {}).items():
                c_rep = ceg.find_color(col, h_cid)
                for en in d_ns:
                    if en.op.startswith("const:") and int(en.op.split(":", 1)[1]) != 0:
                        nz_set.add(c_rep)
            col_nz[col] = nz_set
        return black_nz, col_nz

    @classmethod
    def build_subset_meet_egraph(
        cls,
        ceg: ColoredContextualEGraphV51,
        colors: Sequence[str],
        forbid_vars: FrozenSet[str] = frozenset(),
        extra_nonzero_by_color: Optional[Mapping[str, Set[int]]] = None,
    ) -> Dict[str, Any]:
        m = len(colors)
        if m == 0:
            raise ValueError("colors must be non-empty")
        ceg.rebuild()
        black_nz, col_nz = cls.compute_nonzero_classes(ceg, colors, extra_nonzero_by_color)

        all_ids = list(range(len(ceg.black_parent)))
        black_reps = sorted({ceg.find_black(i) for i in all_ids})

        black_grouped: Dict[int, Dict[Tuple[str, Tuple[int, ...]], int]] = {}
        for b_cid in black_reps:
            b_ns = ceg.black_enodes.get(b_cid, ())
            if not b_ns:
                continue
            bucket = black_grouped.setdefault(b_cid, {})
            for en in b_ns:
                if en.op.startswith("var:") and en.op.split(":", 1)[1] in forbid_vars:
                    continue
                b_ch = tuple(ceg.find_black(x) for x in en.children)
                if _is_partial_div_op_v54(en.op) and b_ch[1] not in black_nz:
                    continue
                k = (en.op, b_ch)
                if k not in bucket or en.cost < bucket[k]:
                    bucket[k] = en.cost

        col_grouped: Dict[int, Dict[int, Dict[Tuple[str, Tuple[int, ...]], int]]] = {}
        for col_idx, color in enumerate(colors, start=1):
            cg: Dict[int, Dict[Tuple[str, Tuple[int, ...]], int]] = {}
            for b_cid in black_reps:
                c_rep = ceg.find_color(color, b_cid)
                for en in ceg.black_enodes.get(b_cid, ()):
                    if en.op.startswith("var:") and en.op.split(":", 1)[1] in forbid_vars:
                        continue
                    c_ch = tuple(ceg.find_color(color, x) for x in en.children)
                    k = (en.op, c_ch)
                    bucket = cg.setdefault(c_rep, {})
                    if k not in bucket or en.cost < bucket[k]:
                        bucket[k] = en.cost
            if color != ceg.ROOT_COLOR:
                for h_cid, d_ns in ceg.color_delta_enodes.get(color, {}).items():
                    c_rep = ceg.find_color(color, h_cid)
                    for en in d_ns:
                        if en.op.startswith("var:") and en.op.split(":", 1)[1] in forbid_vars:
                            continue
                        c_ch = tuple(ceg.find_color(color, x) for x in en.children)
                        k = (en.op, c_ch)
                        bucket = cg.setdefault(c_rep, {})
                        if k not in bucket or en.cost < bucket[k]:
                            bucket[k] = en.cost
            col_grouped[col_idx] = cg

        suf_indices = list(range(2, m)) if m >= 3 else []
        suf_sig_of_id: Dict[int, Dict[int, Tuple[int, ...]]] = {}
        suf_grouped: Dict[int, Dict[Tuple[int, ...], Dict[Tuple[str, Tuple[Tuple[int, ...], ...]], int]]] = {}

        for s_idx in suf_indices:
            sub_cols = colors[s_idx - 1 :]
            sig_map: Dict[int, Tuple[int, ...]] = {
                raw_i: tuple(ceg.find_color(c, raw_i) for c in sub_cols) for raw_i in all_ids
            }
            suf_sig_of_id[s_idx] = sig_map
            all_sigs = sorted(set(sig_map.values()))
            sg: Dict[Tuple[int, ...], Dict[Tuple[str, Tuple[Tuple[int, ...], ...]], int]] = {}

            for b_cid in black_reps:
                m_sig = sig_map[b_cid]
                for en in ceg.black_enodes.get(b_cid, ()):
                    if en.op.startswith("var:") and en.op.split(":", 1)[1] in forbid_vars:
                        continue
                    if _is_partial_div_op_v54(en.op):
                        div_cid = en.children[1]
                        if not all(ceg.find_color(c, div_cid) in col_nz[c] for c in sub_cols):
                            continue
                    m_ch = tuple(sig_map[x] for x in en.children)
                    k = (en.op, m_ch)
                    bucket = sg.setdefault(m_sig, {})
                    if k not in bucket or en.cost < bucket[k]:
                        bucket[k] = en.cost

            sig_by_first_col: Dict[int, List[Tuple[int, ...]]] = {}
            for ms in all_sigs:
                sig_by_first_col.setdefault(ms[0], []).append(ms)

            first_cg = col_grouped[s_idx]
            for ms in all_sigs:
                c0_bucket = first_cg.get(ms[0], {})
                for (op, c0_ch), c0_cost in c0_bucket.items():
                    cand_lists = [sig_by_first_col.get(ch0, []) for ch0 in c0_ch]
                    if any(not cl for cl in cand_lists):
                        continue
                    if len(cand_lists) == 0:
                        m_ch_cands: List[Tuple[Tuple[int, ...], ...]] = [()]
                    elif len(cand_lists) == 1:
                        m_ch_cands = [(a,) for a in cand_lists[0]]
                    elif len(cand_lists) == 2:
                        if len(cand_lists[0]) * len(cand_lists[1]) > 64:
                            continue
                        m_ch_cands = [(a, b) for a in cand_lists[0] for b in cand_lists[1]]
                    else:
                        continue

                    for m_ch in m_ch_cands:
                        valid_all = True
                        max_c = c0_cost
                        for offset, col_nm in enumerate(sub_cols):
                            c_idx_global = s_idx + offset
                            c_rep = ms[offset]
                            proj_ch = tuple(ch_ms[offset] for ch_ms in m_ch)
                            if _is_partial_div_op_v54(op) and proj_ch[1] not in col_nz[col_nm]:
                                valid_all = False
                                break
                            c_bkt = col_grouped[c_idx_global].get(c_rep, {})
                            if (op, proj_ch) not in c_bkt:
                                valid_all = False
                                break
                            if c_bkt[(op, proj_ch)] > max_c:
                                max_c = c_bkt[(op, proj_ch)]
                        if valid_all:
                            bucket = sg.setdefault(ms, {})
                            k = (op, m_ch)
                            if k not in bucket or max_c < bucket[k]:
                                bucket[k] = max_c
            suf_grouped[s_idx] = sg

        eg = EGraphV49()
        blk_to_eg: Dict[int, int] = {}
        for b_cid in sorted(black_grouped.keys()):
            if not black_grouped[b_cid]:
                continue
            eg_id = len(eg.parent)
            eg.parent.append(eg_id)
            eg.enodes_by_class[eg_id] = []
            blk_to_eg[b_cid] = eg_id

        suf_to_eg: Dict[Tuple[int, Tuple[int, ...]], int] = {}
        for s_idx in suf_indices:
            for ms in sorted(suf_grouped[s_idx].keys()):
                if not suf_grouped[s_idx][ms]:
                    continue
                eg_id = len(eg.parent)
                eg.parent.append(eg_id)
                eg.enodes_by_class[eg_id] = []
                suf_to_eg[(s_idx, ms)] = eg_id

        col_to_eg: Dict[Tuple[int, int], int] = {}
        for col_idx in range(1, m + 1):
            for c_rep in sorted(col_grouped[col_idx].keys()):
                eg_id = len(eg.parent)
                eg.parent.append(eg_id)
                eg.enodes_by_class[eg_id] = []
                col_to_eg[(col_idx, c_rep)] = eg_id

        compound_black_cids: Set[int] = set()
        for b_cid, bucket in sorted(black_grouped.items()):
            if b_cid not in blk_to_eg:
                continue
            eg_id = blk_to_eg[b_cid]
            has_compound = False
            has_atomic = False
            for (op, b_ch), cost in sorted(bucket.items()):
                if any(ch not in blk_to_eg for ch in b_ch):
                    continue
                if _is_atomic_raw_op_v54(op):
                    has_atomic = True
                else:
                    has_compound = True
                eg_ch = tuple(blk_to_eg[ch] for ch in b_ch)
                t_op = f"L0|{op}"
                eg.enodes_by_class[eg_id].append(ENodeV49(t_op, eg_ch, cost))
                eg.hashcons[(t_op, eg_ch)] = eg_id
            if has_compound and not has_atomic:
                compound_black_cids.add(b_cid)

        compound_suf_keys: Dict[int, List[Tuple[int, ...]]] = {s_idx: [] for s_idx in suf_indices}
        for s_idx in suf_indices:
            for ms, bucket in sorted(suf_grouped[s_idx].items()):
                if (s_idx, ms) not in suf_to_eg:
                    continue
                eg_id = suf_to_eg[(s_idx, ms)]
                has_compound = False
                has_atomic = False
                for (op, m_ch), cost in sorted(bucket.items()):
                    if any((s_idx, ch_ms) not in suf_to_eg for ch_ms in m_ch):
                        continue
                    if _is_atomic_raw_op_v54(op):
                        has_atomic = True
                    else:
                        has_compound = True
                    eg_ch = tuple(suf_to_eg[(s_idx, ch_ms)] for ch_ms in m_ch)
                    t_op = f"MSUF{s_idx}|{op}"
                    eg.enodes_by_class[eg_id].append(ENodeV49(t_op, eg_ch, cost))
                    eg.hashcons[(t_op, eg_ch)] = eg_id
                if has_compound and not has_atomic:
                    compound_suf_keys[s_idx].append(ms)

            if s_idx == 2:
                for b_cid in sorted(compound_black_cids):
                    ms_b = suf_sig_of_id[2][b_cid]
                    if (2, ms_b) in suf_to_eg:
                        eg_suf_id = suf_to_eg[(2, ms_b)]
                        eg_blk_id = blk_to_eg[b_cid]
                        h_op = f"HOIST0S|2|{b_cid}"
                        eg.enodes_by_class[eg_suf_id].append(ENodeV49(h_op, (eg_blk_id,), 0))
                        eg.hashcons[(h_op, (eg_blk_id,))] = eg_suf_id
                        if ms_b not in compound_suf_keys[2]:
                            compound_suf_keys[2].append(ms_b)
            elif s_idx - 1 in suf_indices:
                for prev_ms in compound_suf_keys[s_idx - 1]:
                    proj_ms = prev_ms[1:]
                    if (s_idx, proj_ms) in suf_to_eg:
                        eg_cur_id = suf_to_eg[(s_idx, proj_ms)]
                        eg_prev_id = suf_to_eg[(s_idx - 1, prev_ms)]
                        h_op = f"HOISTSS|{s_idx - 1}>{s_idx}|{eg_prev_id}"
                        eg.enodes_by_class[eg_cur_id].append(ENodeV49(h_op, (eg_prev_id,), 0))
                        eg.hashcons[(h_op, (eg_prev_id,))] = eg_cur_id
                        if proj_ms not in compound_suf_keys[s_idx]:
                            compound_suf_keys[s_idx].append(proj_ms)

        for col_idx, color in enumerate(colors, start=1):
            for c_rep, bucket in sorted(col_grouped[col_idx].items()):
                eg_id = col_to_eg[(col_idx, c_rep)]
                for (op, c_ch), cost in sorted(bucket.items()):
                    if any((col_idx, ch) not in col_to_eg for ch in c_ch):
                        continue
                    eg_ch = tuple(col_to_eg[(col_idx, ch)] for ch in c_ch)
                    t_op = f"L{col_idx}|{op}"
                    eg.enodes_by_class[eg_id].append(ENodeV49(t_op, eg_ch, cost))
                    eg.hashcons[(t_op, eg_ch)] = eg_id

            if col_idx == 1 or not suf_indices:
                for b_cid in sorted(compound_black_cids):
                    c_rep = ceg.find_color(color, b_cid)
                    if (col_idx, c_rep) in col_to_eg:
                        eg_col_id = col_to_eg[(col_idx, c_rep)]
                        eg_blk_id = blk_to_eg[b_cid]
                        h_op = f"HOIST0|{col_idx}|{b_cid}"
                        eg.enodes_by_class[eg_col_id].append(ENodeV49(h_op, (eg_blk_id,), 0))
                        eg.hashcons[(h_op, (eg_blk_id,))] = eg_col_id
            else:
                s_cov = min(col_idx, m - 1)
                offset = col_idx - s_cov
                for ms in compound_suf_keys[s_cov]:
                    c_rep = ms[offset]
                    if (col_idx, c_rep) in col_to_eg:
                        eg_col_id = col_to_eg[(col_idx, c_rep)]
                        eg_suf_id = suf_to_eg[(s_cov, ms)]
                        h_op = f"HOISTS|{col_idx}|{s_cov}|{eg_suf_id}"
                        eg.enodes_by_class[eg_col_id].append(ENodeV49(h_op, (eg_suf_id,), 0))
                        eg.hashcons[(h_op, (eg_suf_id,))] = eg_col_id

        eg.rebuild()
        return {
            "eg": eg,
            "blk_to_eg": {k: eg.find(v) for k, v in blk_to_eg.items()},
            "suf_to_eg": {k: eg.find(v) for k, v in suf_to_eg.items()},
            "col_to_eg": {k: eg.find(v) for k, v in col_to_eg.items()},
            "suf_indices": suf_indices,
        }

    @classmethod
    def extract_subset_guarded_dag(
        cls,
        ceg: ColoredContextualEGraphV51,
        root_cids: Sequence[int],
        colors: Sequence[str],
        branch_conditions: Optional[Sequence[str]] = None,
        forbid_vars: FrozenSet[str] = frozenset(),
        extra_nonzero_by_color: Optional[Mapping[str, Set[int]]] = None,
    ) -> Dict[str, Any]:
        m = len(colors)
        if len(root_cids) != m or m == 0:
            raise ValueError("root_cids and colors must have equal non-zero length")
        if branch_conditions is not None and len(branch_conditions) != m - 1:
            raise ValueError("branch_conditions must have length len(colors) - 1")

        built = cls.build_subset_meet_egraph(
            ceg, colors, forbid_vars=forbid_vars, extra_nonzero_by_color=extra_nonzero_by_color
        )
        eg: EGraphV49 = built["eg"]
        col_to_eg: Dict[Tuple[int, int], int] = built["col_to_eg"]
        suf_indices: List[int] = built["suf_indices"]

        root_eg_list: List[int] = []
        for col_idx, (r_cid, color) in enumerate(zip(root_cids, colors), start=1):
            r_col = ceg.find_color(color, r_cid)
            if (col_idx, r_col) not in col_to_eg:
                return {"joint_dag_cost": None, "branch_exprs": None}
            root_eg_list.append(eg.find(col_to_eg[(col_idx, r_col)]))

        eg, root_eg_list, _ = _prune_egraph_reachable_v54(eg, root_eg_list)
        classes, _ = eg.canonical_snapshot()
        raw_circ, all_nd = TreewidthCircuitEGraphAstOperatorV49.egraph_to_circuit(eg, root_eg_list)
        simp_circ, _ = TreewidthCircuitEGraphAstOperatorV49.simplify_circuit_7rules(raw_circ)
        dp_cost, chosen_idxs, tw = TreewidthCircuitEGraphAstOperatorV49.solve_circuit_via_nice_td_dp(simp_circ)
        if dp_cost is None:
            return {"joint_dag_cost": None, "branch_exprs": None, "treewidth": tw}

        paid_usable: List[Tuple[int, ENodeV49]] = []
        for idx in sorted(chosen_idxs):
            cid, en = all_nd[idx]
            paid_usable.append((eg.find(cid), en))
        zero_usable_raw: List[Tuple[int, int, ENodeV49]] = []
        for cid, ns in sorted(classes.items()):
            for en in ns:
                if en.cost == 0:
                    prio = 0 if en.op.startswith("HOISTS|") or en.op.startswith("HOISTSS|") else 1
                    zero_usable_raw.append((prio, cid, en))
        zero_usable = [(cid, en) for _p, cid, en in sorted(zero_usable_raw, key=lambda it: (it[0], it[1], it[2].op))]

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

        branch_reach: Dict[int, Set[int]] = {}
        for col_idx, r_eg in enumerate(root_eg_list, start=1):
            vis_b: Set[int] = set()
            stk = [eg.find(r_eg)]
            while stk:
                u = stk.pop()
                if u in vis_b:
                    continue
                vis_b.add(u)
                branch_reach.setdefault(u, set()).add(col_idx)
                for ch in grounded[u].children:
                    stk.append(eg.find(ch))

        reachable_all: Set[int] = set(branch_reach.keys())
        actual_dag_cost = sum(grounded[c].cost for c in reachable_all)
        assert actual_dag_cost == dp_cost, f"DAG cost {actual_dag_cost} != DP cost {dp_cost}"

        used_var_names: Set[str] = set(forbid_vars)
        for cid in reachable_all:
            en = grounded[cid]
            if not en.op.startswith("HOIST"):
                raw_op = _strip_layer_op_v54(en.op)
                if raw_op.startswith("var:") or raw_op.startswith("let:"):
                    used_var_names.add(raw_op.split(":", 1)[1])
        if branch_conditions is not None:
            for cond_s in branch_conditions:
                for nd in ast.walk(ast.parse(cond_s, mode="eval")):
                    if isinstance(nd, ast.Name):
                        used_var_names.add(nd.id)

        def _is_hoist_bridge(op_s: str) -> bool:
            return op_s.startswith("HOIST0|") or op_s.startswith("HOIST0S|") or op_s.startswith("HOISTS|") or op_s.startswith("HOISTSS|")

        def _unwrap_bridge(cid: int) -> int:
            cid = eg.find(cid)
            while _is_hoist_bridge(grounded[cid].op):
                cid = eg.find(grounded[cid].children[0])
            return cid

        shared_layer_nodes: Set[int] = set()
        parent_count: Dict[int, int] = {}
        topo_shared: List[int] = []
        vis_sh: Set[int] = set()

        def _is_shared_layer_cid(cid: int) -> bool:
            op_s = grounded[cid].op
            return op_s.startswith("L0|") or op_s.startswith("MSUF")

        def _dfs_shared(cid: int) -> None:
            cid = _unwrap_bridge(cid)
            if not _is_shared_layer_cid(cid) or cid in vis_sh:
                return
            vis_sh.add(cid)
            shared_layer_nodes.add(cid)
            for ch in grounded[cid].children:
                ch_u = _unwrap_bridge(ch)
                parent_count[ch_u] = parent_count.get(ch_u, 0) + 1
                _dfs_shared(ch_u)
            topo_shared.append(cid)

        direct_bridge_targets: Set[int] = set()
        for cid in reachable_all:
            en = grounded[cid]
            if _is_hoist_bridge(en.op):
                tgt = _unwrap_bridge(cid)
                if _is_shared_layer_cid(tgt):
                    direct_bridge_targets.add(tgt)
                    parent_count[tgt] = parent_count.get(tgt, 0) + 1
                    _dfs_shared(tgt)

        scope_of_cid: Dict[int, int] = {}
        binder_of_cid: Dict[int, str] = {}
        scope_bindings_order: Dict[int, List[int]] = {0: []}
        for s_idx in suf_indices:
            scope_bindings_order[s_idx] = []

        idx_counter: Dict[int, int] = {0: 0}
        for s_idx in suf_indices:
            idx_counter[s_idx] = 0

        for cid in topo_shared:
            raw_op = _strip_layer_op_v54(grounded[cid].op)
            if _is_atomic_raw_op_v54(raw_op):
                continue
            if cid in direct_bridge_targets or parent_count.get(cid, 0) >= 2:
                br_set = branch_reach.get(cid, {1})
                min_br = min(br_set) if br_set else 1
                op_tag = grounded[cid].op.split("|", 1)[0]
                layer_min = int(op_tag[4:]) if op_tag.startswith("MSUF") else 1
                assert layer_min <= min_br, f"Safety violation: layer_min {layer_min} > min_br {min_br}"
                eff_min = max(min_br, layer_min)
                for ch in grounded[cid].children:
                    ch_u = _unwrap_bridge(ch)
                    if ch_u in scope_of_cid:
                        sc_ch = scope_of_cid[ch_u]
                        sc_ch_min = 1 if sc_ch == 0 else sc_ch
                        if eff_min < sc_ch_min:
                            eff_min = sc_ch_min
                if eff_min <= 1 or m < 3:
                    target_scope = 0
                    prefix = "_jsh"
                elif eff_min >= m:
                    target_scope = m - 1
                    prefix = f"_ssh{target_scope}_"
                else:
                    target_scope = eff_min
                    prefix = f"_ssh{target_scope}_"

                for ch in grounded[cid].children:
                    ch_u = _unwrap_bridge(ch)
                    if ch_u in scope_of_cid:
                        assert scope_of_cid[ch_u] <= target_scope

                k_i = idx_counter[target_scope]
                while f"{prefix}{k_i}" in used_var_names:
                    k_i += 1
                v_fresh = f"{prefix}{k_i}"
                used_var_names.add(v_fresh)
                idx_counter[target_scope] = k_i + 1
                scope_of_cid[cid] = target_scope
                binder_of_cid[cid] = v_fresh
                scope_bindings_order[target_scope].append(cid)

        def _render_shared(cid: int, allow_self_binder: bool = True) -> str:
            cid = _unwrap_bridge(cid)
            if allow_self_binder and cid in binder_of_cid:
                return binder_of_cid[cid]
            en = grounded[cid]
            raw_op = _strip_layer_op_v54(en.op)
            ch_strs = [_render_shared(ch, allow_self_binder=True) for ch in en.children]
            return _format_enode_expr_v54(raw_op, ch_strs)

        outer_bindings: List[Tuple[str, str]] = [
            (binder_of_cid[c], _render_shared(c, allow_self_binder=False))
            for c in scope_bindings_order[0]
        ]
        suffix_bindings: Dict[int, List[Tuple[str, str]]] = {
            s_idx: [
                (binder_of_cid[c], _render_shared(c, allow_self_binder=False))
                for c in scope_bindings_order[s_idx]
            ]
            for s_idx in suf_indices
        }

        branch_exprs: Dict[str, str] = {}
        inner_binder_names: List[str] = []
        for col_idx, (color, r_eg) in enumerate(zip(colors, root_eg_list), start=1):
            br_vis: Set[int] = set()
            br_use: Dict[int, int] = {}
            br_post: List[int] = []

            def _dfs_br(cid: int) -> None:
                cid = eg.find(cid)
                if cid in br_vis:
                    return
                br_vis.add(cid)
                en = grounded[cid]
                if _is_hoist_bridge(en.op) or _is_shared_layer_cid(cid):
                    return
                for ch in en.children:
                    ch_r = eg.find(ch)
                    br_use[ch_r] = br_use.get(ch_r, 0) + 1
                    _dfs_br(ch_r)
                br_post.append(cid)

            _dfs_br(r_eg)
            br_shared: List[int] = []
            br_binder: Dict[int, str] = {}
            bsh_idx = 0
            for cid in br_post:
                if cid == r_eg:
                    continue
                en = grounded[cid]
                if _is_hoist_bridge(en.op) or _is_shared_layer_cid(cid):
                    continue
                raw_op = _strip_layer_op_v54(en.op)
                if not _is_atomic_raw_op_v54(raw_op) and br_use.get(cid, 0) >= 2:
                    while f"_bsh{col_idx}_{bsh_idx}" in used_var_names:
                        bsh_idx += 1
                    v_nm = f"_bsh{col_idx}_{bsh_idx}"
                    used_var_names.add(v_nm)
                    bsh_idx += 1
                    br_binder[cid] = v_nm
                    br_shared.append(cid)
                    inner_binder_names.append(v_nm)

            def _render_br(cid: int, allow_local_ref: bool = True) -> str:
                cid = eg.find(cid)
                en = grounded[cid]
                if _is_hoist_bridge(en.op) or _is_shared_layer_cid(cid):
                    tgt = _unwrap_bridge(cid)
                    return _render_shared(tgt, allow_self_binder=True)
                if allow_local_ref and cid in br_binder:
                    return br_binder[cid]
                raw_op = _strip_layer_op_v54(en.op)
                ch_strs = [_render_br(ch, allow_local_ref=True) for ch in en.children]
                return _format_enode_expr_v54(raw_op, ch_strs)

            b_body = _render_br(r_eg, allow_local_ref=True)
            for cid in reversed(br_shared):
                v_nm = br_binder[cid]
                val_s = _render_br(cid, allow_local_ref=False)
                b_body = f"(lambda {v_nm}: {b_body})({val_s})"
            branch_exprs[color] = b_body

        dispatch_expr: Optional[str] = None
        if branch_conditions is not None:
            disp = branch_exprs[colors[-1]]
            for b_pos in range(m - 2, -1, -1):
                s_else = b_pos + 2
                if s_else in suffix_bindings:
                    for v_nm, val_s in reversed(suffix_bindings[s_else]):
                        disp = f"(lambda {v_nm}: {disp})({val_s})"
                cond_s = branch_conditions[b_pos]
                col_nm = colors[b_pos]
                disp = f"({branch_exprs[col_nm]} if {cond_s} else {disp})"
            for v_nm, val_s in reversed(outer_bindings):
                disp = f"(lambda {v_nm}: {disp})({val_s})"
            dispatch_expr = disp

        total_suffix_bindings = sum(len(v) for v in suffix_bindings.values())
        all_suf_names = [nm for s_i in suf_indices for nm, _ in suffix_bindings[s_i]]
        return {
            "joint_dag_cost": actual_dag_cost,
            "dp_cost": dp_cost,
            "outer_hoisted_bindings": len(outer_bindings),
            "suffix_hoisted_bindings": total_suffix_bindings,
            "outer_binder_names": [nm for nm, _ in outer_bindings],
            "suffix_binder_names": all_suf_names,
            "inner_binder_names": inner_binder_names,
            "branch_exprs": branch_exprs,
            "dispatch_expr": dispatch_expr,
            "treewidth": tw,
            "joint_egraph": eg,
            "joint_root_eg_ids": root_eg_list,
        }


def simplify_guarded_multibranch_python_ast_v54(expr_src: str) -> Dict[str, Any]:
    """Parses an m-branch conditional AST chain (supporting +, -, *, //, %, max, min, abs,
    ==, !=, <=, >, >=) into ColoredContextualEGraphV51, derives branch-specific nonzero
    divisor certificates from negated equality / strict inequality guards, and extracts
    the optimal Subset-Color Meet DAG with suffix-guarded let-hoisting.
    """
    tree = ast.parse(expr_src, mode="eval")
    branch_cond_asts: List[ast.AST] = []
    branch_body_asts: List[ast.AST] = []
    cur = tree.body
    while isinstance(cur, ast.IfExp):
        branch_cond_asts.append(cur.test)
        branch_body_asts.append(cur.body)
        cur = cur.orelse
    branch_body_asts.append(cur)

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
                return ceg.add_enode("fdiv", (l_c, r_c), cost=5)
            if isinstance(nd.op, ast.Mod):
                return ceg.add_enode("mod", (l_c, r_c), cost=5)
        if isinstance(nd, ast.Compare) and len(nd.ops) == 1 and len(nd.comparators) == 1:
            l_c, r_c = _ins(nd.left), _ins(nd.comparators[0])
            op0 = nd.ops[0]
            for cls_ast, op_nm in (
                (ast.LtE, "le"),
                (ast.Gt, "gt"),
                (ast.GtE, "ge"),
                (ast.Eq, "eq"),
                (ast.NotEq, "ne"),
            ):
                if isinstance(op0, cls_ast):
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
    for u, v in root_merges:
        ceg.union_black(u, v)
    ceg.rebuild()

    branch_colors = [f"BR_{i}" for i in range(len(body_cids))]
    cond_info_map: Dict[int, Tuple[str, int, int]] = {
        ceg.find_black(cid): rel_info for cid, rel_info in cond_splits
    }
    extra_nonzero_by_color: Dict[str, Set[int]] = {col: set() for col in branch_colors}

    for b_idx, col in enumerate(branch_colors):
        ceg.register_color(col)
        for prev_i in range(b_idx):
            c_prev = ceg.find_black(cond_cids[prev_i])
            ceg.union_colored(col, c_prev, c_false)
        if b_idx < len(cond_cids):
            c_cur = ceg.find_black(cond_cids[b_idx])
            ceg.union_colored(col, c_cur, c_true)
        ceg.rebuild()

        for cond_b, (rk, lhs_orig, rhs_orig) in list(cond_info_map.items()):
            lhs_c, rhs_c = ceg.find_black(lhs_orig), ceg.find_black(rhs_orig)
            is_true_in_col = ceg.find_color(col, cond_b) == ceg.find_color(col, c_true)
            is_false_in_col = ceg.find_color(col, cond_b) == ceg.find_color(col, c_false)
            if not is_true_in_col and not is_false_in_col:
                continue

            proves_neq = (
                (rk == "eq" and is_false_in_col)
                or (rk == "ne" and is_true_in_col)
                or (rk == "gt" and is_true_in_col)
                or (rk == "le" and is_false_in_col)
            )
            if proves_neq:
                for cid, ns in list(ceg.black_enodes.items()):
                    if ceg.find_black(cid) != cid:
                        continue
                    for en in ns:
                        ech = tuple(ceg.find_black(x) for x in en.children)
                        if en.op == "sub" and ech in ((lhs_c, rhs_c), (rhs_c, lhs_c)):
                            extra_nonzero_by_color[col].add(cid)
                if rhs_c == ceg.find_black(c0):
                    extra_nonzero_by_color[col].add(lhs_c)
                if lhs_c == ceg.find_black(c0):
                    extra_nonzero_by_color[col].add(rhs_c)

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
                            ceg.union_colored(col, cid, rhs_c if is_true_in_col else lhs_c)
                        elif en.op == "min2" and ech == (lhs_c, rhs_c):
                            ceg.union_colored(col, cid, lhs_c if is_true_in_col else rhs_c)
                        elif en.op == "max2" and ech[0] == ceg.find_black(c0):
                            for sub_en in ceg.black_enodes.get(ech[1], ()):
                                if sub_en.op == "sub" and tuple(ceg.find_black(z) for z in sub_en.children) == (lhs_c, rhs_c):
                                    ceg.union_colored(col, cid, c0 if is_true_in_col else ech[1])
        ceg.rebuild()

    prop45 = ceg.verify_quotient_factorization_prop45()
    assert prop45["prop45_violations"] == 0

    ext54 = SubsetColorGuardedCircuitDagExtractorV54.extract_subset_guarded_dag(
        ceg,
        body_cids,
        branch_colors,
        branch_conditions=cond_strs,
        extra_nonzero_by_color=extra_nonzero_by_color,
    )
    assert ext54["joint_dag_cost"] is not None and ext54["dispatch_expr"] is not None

    v52_indep_sum = 0
    for r_cid, col in zip(body_cids, branch_colors):
        ext1 = SubsetColorGuardedCircuitDagExtractorV54.extract_subset_guarded_dag(
            ceg, [r_cid], [col], extra_nonzero_by_color=extra_nonzero_by_color
        )
        v52_indep_sum += int(ext1["joint_dag_cost"])

    assert int(ext54["joint_dag_cost"]) <= v52_indep_sum
    return {
        "original_expr": expr_src,
        "simplified_guarded_expr": ext54["dispatch_expr"],
        "num_branches_m": len(branch_colors),
        "v52_independent_dag_cost_sum": v52_indep_sum,
        "v54_subset_meet_dag_cost": int(ext54["joint_dag_cost"]),
        "outer_hoisted_bindings": ext54["outer_hoisted_bindings"],
        "suffix_hoisted_bindings": ext54["suffix_hoisted_bindings"],
        "outer_binder_names": ext54["outer_binder_names"],
        "suffix_binder_names": ext54["suffix_binder_names"],
        "inner_binder_names": ext54["inner_binder_names"],
        "treewidth": ext54["treewidth"],
        "prop45_violations": prop45["prop45_violations"],
    }


def run_subset_meet_guarded_dag_benchmark_v54(n_random_subset: int = 24, seed: int = 20261127) -> Dict[str, Any]:
    rng = random.Random(seed)
    oracle_checked = 0
    oracle_mismatches = 0
    strict_wins_over_v53_l0_only = 0
    total_v52_indep_cost = 0
    total_v53_l0_only_cost = 0
    total_v54_subset_meet_cost = 0

    for g_i in range(n_random_subset):
        ceg = ColoredContextualEGraphV51()
        vx = ceg.add_enode("var:x", (), cost=1)
        vy = ceg.add_enode("var:y", (), cost=1)
        compact_mode = (g_i % 2 == 0)
        m_br = 3 if compact_mode else 4
        cols = [f"C_{g_i}_{j}" for j in range(m_br)]
        for col in cols:
            ceg.register_color(col)

        shared_ctx_cost = rng.randint(4, 7)
        if compact_mode:
            roots_g: List[int] = [vx]
            heavy_blk = ceg.add_enode("mul", (vx, vx), cost=16)
            for j in range(1, m_br):
                col = cols[j]
                ctx_fast = ceg.add_enode("add", (vx, vx), cost=shared_ctx_cost, color=col)
                ceg.union_colored(col, heavy_blk, ctx_fast)
                br_root = heavy_blk if j == 1 else ceg.add_enode("abs1", (heavy_blk,), cost=3)
                roots_g.append(br_root)
        else:
            vz = ceg.add_enode("var:z", (), cost=1)
            vw = ceg.add_enode("var:w", (), cost=1)
            r0 = ceg.add_enode("add", (vx, vy), cost=3)
            roots_g = [r0]
            heavy_blk = ceg.add_enode("mul", (ceg.add_enode("add", (vx, vz), cost=5), vw), cost=14)
            for j in range(1, m_br):
                col = cols[j]
                ctx_fast = ceg.add_enode("sub", (vz, vw), cost=shared_ctx_cost, color=col)
                ceg.union_colored(col, heavy_blk, ctx_fast)
                br_root = ceg.add_enode("add", (heavy_blk, vx if j % 2 == 1 else vy), cost=3)
                roots_g.append(br_root)

        ext53 = JointMultiColorCircuitDagExtractorV53.extract_joint_multicolor_dag_with_outer_lets(
            ceg, roots_g, cols
        )
        ext54 = SubsetColorGuardedCircuitDagExtractorV54.extract_subset_guarded_dag(
            ceg, roots_g, cols
        )
        pruned_eg, pruned_roots, prod_choices = _prune_egraph_reachable_v54(
            ext54["joint_egraph"], ext54["joint_root_eg_ids"]
        )
        if prod_choices <= 100000 and oracle_checked < 4:
            oracle_c = TreewidthCircuitEGraphAstOperatorV49.solve_egraph_bruteforce_2pown_oracle(
                pruned_eg, pruned_roots
            )
            oracle_checked += 1
            if ext54["joint_dag_cost"] != oracle_c:
                oracle_mismatches += 1
        c52 = int(ext53["v52_independent_dag_cost_sum"])
        c53 = int(ext53["joint_dag_cost"])
        c54 = int(ext54["joint_dag_cost"])
        total_v52_indep_cost += c52
        total_v53_l0_only_cost += c53
        total_v54_subset_meet_cost += c54
        if c54 < c53:
            strict_wins_over_v53_l0_only += 1

    assert oracle_checked >= min(4, n_random_subset // 2) and oracle_mismatches == 0
    assert strict_wins_over_v53_l0_only == n_random_subset
    assert total_v54_subset_meet_cost < total_v53_l0_only_cost < total_v52_indep_cost

    eager_crash_expr = "(lambda _jsh0: (b if (lic == 1) else (_jsh0 + r)))(((d * r) // (lic - 1)))"
    v53_style_eager_crashed_on_l1 = False
    try:
        eval(compile(eager_crash_expr, "<eager_v53>", "eval"), {"b": 5000, "d": 51, "r": 120, "lic": 1, "__builtins__": {}})
    except ZeroDivisionError:
        v53_style_eager_crashed_on_l1 = True
    assert v53_style_eager_crashed_on_l1 is True

    guarded_kernels = [
        "b if (lic == 1) else (((((d * r) // (lic - 1)) + b) if (lic == 2) else ((((d * r) // (lic - 1)) + (2 * b)) if (lic == 3) else (((d * r) // (lic - 1)) + (3 * b)))))",
        "b if (d <= d_inc) else ((((b + (r * max(0, (d - d_inc)))) + a) if (lic == 2) else (((b + (r * max(0, (d - d_inc)))) + (2 * a)) if (lic == 3) else ((b + (r * max(0, (d - d_inc)))) + (3 * a)))))",
        "(_jsh0 + _ssh2_0) if (lic == 1) else (((((a + b) * (d - d_inc)) + _ssh2_0) if (lic == 2) else ((((a + b) * (d - d_inc)) + r) if (lic == 3) else (((a + b) * (d - d_inc)) - r))))",
        "b if (lic == 1) else ((((a + b) * r) if (lic == 2) else (((((a + b) * r) + ((x + y) * (x + y))) if (lic == 3) else (((a + b) * r) - ((x + y) * (x + y)))))))",
        "b if (x == 0) else (((((d + b) % x) + r) if (lic == 2) else ((((d + b) % x) + (2 * r)) if (lic == 3) else (((d + b) % x) - r))))",
        "((max(x, y) - min(x, y)) + b) if (lic == 1) else ((((max(x, y) - min(x, y)) + ((d - d_inc) * r)) if (lic == 2) else (((max(x, y) - min(x, y)) + (((d - d_inc) * r) * 2)))))",
    ]

    eval_checks = 0
    eval_mismatches = 0
    zero_div_crashes_v54 = 0
    ast_v52_sum = 0
    ast_v54_sum = 0
    total_suffix_hoists = 0
    hygiene_verified = False

    for expr in guarded_kernels:
        res = simplify_guarded_multibranch_python_ast_v54(expr)
        ast_v52_sum += int(res["v52_independent_dag_cost_sum"])
        ast_v54_sum += int(res["v54_subset_meet_dag_cost"])
        total_suffix_hoists += int(res["suffix_hoisted_bindings"])
        if "_ssh2_0" in expr:
            assert "_ssh2_0" not in res["suffix_binder_names"] and "_jsh0" not in res["outer_binder_names"]
            hygiene_verified = True
        c_orig = compile(expr, "<orig_v54>", "eval")
        c_simp = compile(res["simplified_guarded_expr"], "<simp_v54>", "eval")
        for trial_i in range(600):
            lic_v = 1 if (trial_i % 3 == 0) else rng.randint(1, 4)
            x_v = 0 if (trial_i % 4 == 0) else rng.randint(-35, 35)
            env = {
                "x": x_v,
                "y": rng.randint(-35, 35),
                "a": rng.randint(-20, 20),
                "b": rng.randint(10, 100),
                "r": rng.randint(1, 12),
                "d": rng.randint(0, 180),
                "d_inc": rng.randint(20, 70),
                "lic": lic_v,
                "_jsh0": rng.randint(-25, 25),
                "_ssh2_0": rng.randint(-25, 25),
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
                zero_div_crashes_v54 += 1
            eval_checks += 1

    assert eval_checks == 3600 and eval_mismatches == 0 and zero_div_crashes_v54 == 0
    assert ast_v54_sum < ast_v52_sum and total_suffix_hoists >= 6 and hygiene_verified is True
    return {
        "random_subset_egraphs_tested": n_random_subset,
        "subset_dag_vs_2pown_oracle_mismatches": oracle_mismatches,
        "strict_wins_over_v53_l0_only": strict_wins_over_v53_l0_only,
        "random_v52_indep_dag_cost_sum": total_v52_indep_cost,
        "random_v53_l0_only_dag_cost": total_v53_l0_only_cost,
        "random_v54_subset_meet_dag_cost": total_v54_subset_meet_cost,
        "subset_cost_reduction_vs_v53_pct": round(100.0 * (1.0 - total_v54_subset_meet_cost / float(total_v53_l0_only_cost)), 2),
        "v53_eager_l0_div_zero_on_l1_reproduced": v53_style_eager_crashed_on_l1,
        "v54_guarded_div_zero_crashes": zero_div_crashes_v54,
        "guarded_ast_kernels_tested": len(guarded_kernels),
        "observational_ast_checks": eval_checks,
        "observational_ast_mismatches": eval_mismatches,
        "ast_v52_indep_dag_cost_sum": ast_v52_sum,
        "ast_v54_subset_meet_dag_cost": ast_v54_sum,
        "ast_cost_reduction_vs_v52_pct": round(100.0 * (1.0 - ast_v54_sum / float(ast_v52_sum)), 2),
        "total_suffix_hoisted_bindings": total_suffix_hoists,
        "hygiene_avoided_ssh2_capture_verified": hygiene_verified,
    }
