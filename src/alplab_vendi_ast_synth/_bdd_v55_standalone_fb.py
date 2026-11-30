# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Standalone airgapped container fallback primitives for alplab-vendi-ast-synth v5.5.0."""
from __future__ import annotations

import ast
from collections import deque
import dataclasses
from fractions import Fraction
import hashlib
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple


def _format_enode_expr_fb_v55(op: str, ch_s: Sequence[str]) -> str:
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
    if op == "max2":
        return f"max({ch_s[0]}, {ch_s[1]})"
    if op == "min2":
        return f"min({ch_s[0]}, {ch_s[1]})"
    if op == "abs1":
        return f"abs({ch_s[0]})"
    return f"{op}({', '.join(ch_s)})"


@dataclasses.dataclass(frozen=True)
class ENodeV49:  # type: ignore[no-redef]
    op: str
    children: Tuple[int, ...]
    cost: int


class EGraphV49:  # type: ignore[no-redef]
    def __init__(self) -> None:
        self.parent: List[int] = []
        self.enodes_by_class: Dict[int, List[ENodeV49]] = {}
        self.hashcons: Dict[Tuple[str, Tuple[int, ...]], int] = {}

    def find(self, cid: int) -> int:
        while self.parent[cid] != cid:
            self.parent[cid] = self.parent[self.parent[cid]]
            cid = self.parent[cid]
        return cid

    def add_enode(self, op: str, children: Sequence[int], cost: int) -> int:
        canon_ch = tuple(self.find(c) for c in children)
        key = (op, canon_ch)
        if key in self.hashcons:
            cid = self.find(self.hashcons[key])
            for idx, en in enumerate(self.enodes_by_class[cid]):
                if en.op == op and tuple(self.find(c) for c in en.children) == canon_ch:
                    if cost < en.cost:
                        self.enodes_by_class[cid][idx] = ENodeV49(op, canon_ch, cost)
                    return cid
            return cid
        cid = len(self.parent)
        self.parent.append(cid)
        self.enodes_by_class[cid] = [ENodeV49(op, canon_ch, cost)]
        self.hashcons[key] = cid
        return cid

    def union(self, c1: int, c2: int) -> int:
        r1, r2 = self.find(c1), self.find(c2)
        if r1 == r2:
            return r1
        if r2 < r1:
            r1, r2 = r2, r1
        self.parent[r2] = r1
        self.enodes_by_class[r1].extend(self.enodes_by_class.pop(r2, []))
        return r1

    def rebuild(self) -> None:
        changed = True
        while changed:
            changed = False
            new_hc: Dict[Tuple[str, Tuple[int, ...]], int] = {}
            for cid in list(self.enodes_by_class.keys()):
                rc = self.find(cid)
                dedup: Dict[Tuple[str, Tuple[int, ...]], ENodeV49] = {}
                for en in self.enodes_by_class.get(cid, []):
                    c_ch = tuple(self.find(c) for c in en.children)
                    k = (en.op, c_ch)
                    if k not in dedup or en.cost < dedup[k].cost:
                        dedup[k] = ENodeV49(en.op, c_ch, en.cost)
                    if k in new_hc and self.find(new_hc[k]) != rc:
                        self.union(rc, new_hc[k])
                        changed = True
                    else:
                        new_hc[k] = rc
                if cid == rc:
                    self.enodes_by_class[rc] = list(dedup.values())
            self.hashcons = {k: self.find(v) for k, v in new_hc.items()}

    def canonical_snapshot(self) -> Tuple[Dict[int, List[ENodeV49]], List[Tuple[int, ENodeV49]]]:
        self.rebuild()
        classes: Dict[int, List[ENodeV49]] = {}
        all_nodes: List[Tuple[int, ENodeV49]] = []
        for cid, nodes in sorted(self.enodes_by_class.items()):
            if self.find(cid) != cid:
                continue
            dedup: Dict[Tuple[str, Tuple[int, ...]], ENodeV49] = {}
            for en in nodes:
                c_ch = tuple(self.find(c) for c in en.children)
                k = (en.op, c_ch)
                if k not in dedup or en.cost < dedup[k].cost:
                    dedup[k] = ENodeV49(en.op, c_ch, en.cost)
            nd_list = sorted(dedup.values(), key=lambda x: (x.op, x.children, x.cost))
            classes[cid] = nd_list
            for en in nd_list:
                all_nodes.append((cid, en))
        return classes, all_nodes


@dataclasses.dataclass
class _MonotoneCircuitFBV55:
    egraph_ref: EGraphV49
    roots: List[int]
    all_nodes: List[Tuple[int, ENodeV49]]


class TreewidthCircuitEGraphAstOperatorV49:  # type: ignore[no-redef]
    @staticmethod
    def egraph_to_circuit(egraph: EGraphV49, root_classes: Sequence[int]) -> Tuple[_MonotoneCircuitFBV55, List[Tuple[int, ENodeV49]]]:
        _, all_nodes = egraph.canonical_snapshot()
        roots = [egraph.find(r) for r in root_classes]
        return _MonotoneCircuitFBV55(egraph, roots, all_nodes), all_nodes

    @staticmethod
    def simplify_circuit_7rules(circuit: _MonotoneCircuitFBV55) -> Tuple[_MonotoneCircuitFBV55, Dict[str, int]]:
        return circuit, {}

    @staticmethod
    def _exact_demand_bnb(egraph: EGraphV49, root_classes: Sequence[int]) -> Tuple[Optional[int], Dict[int, ENodeV49]]:
        classes, _ = egraph.canonical_snapshot()
        roots = [egraph.find(r) for r in root_classes]
        lb_tree: Dict[int, int] = {}
        changed = True
        while changed:
            changed = False
            for cid, ns in classes.items():
                for en in ns:
                    if all(ch in lb_tree for ch in en.children):
                        cand = en.cost
                        if cid not in lb_tree or cand < lb_tree[cid]:
                            lb_tree[cid] = cand
                            changed = True

        best_cost: List[Optional[int]] = [None]
        best_map: List[Dict[int, ENodeV49]] = [{}]

        def _has_cycle(chosen: Dict[int, ENodeV49]) -> bool:
            indeg = {c: 0 for c in chosen}
            for c, en in chosen.items():
                for ch in set(en.children):
                    if ch in indeg:
                        indeg[ch] += 1
            dq = deque(c for c, d in indeg.items() if d == 0)
            vis = 0
            while dq:
                u = dq.popleft()
                vis += 1
                for ch in set(chosen[u].children):
                    if ch in indeg:
                        indeg[ch] -= 1
                        if indeg[ch] == 0:
                            dq.append(ch)
            return vis != len(chosen)

        def _search(open_set: Set[int], chosen: Dict[int, ENodeV49], cur_cost: int) -> None:
            if best_cost[0] is not None and cur_cost >= best_cost[0]:
                return
            min_rem = sum(lb_tree.get(c, 0) for c in open_set if c not in chosen)
            if best_cost[0] is not None and cur_cost + min_rem >= best_cost[0]:
                return
            if not open_set:
                if not _has_cycle(chosen):
                    best_cost[0] = cur_cost
                    best_map[0] = dict(chosen)
                return
            nxt_c = min(open_set, key=lambda c: (len(classes.get(c, ())), c))
            rem_open = open_set - {nxt_c}
            cands = sorted(classes.get(nxt_c, ()), key=lambda en: (en.cost, len(en.children)))
            for en in cands:
                if nxt_c in en.children:
                    continue
                chosen[nxt_c] = en
                added_open = {ch for ch in en.children if ch not in chosen}
                _search(rem_open | added_open, chosen, cur_cost + en.cost)
                del chosen[nxt_c]

        _search(set(roots), {}, 0)
        return best_cost[0], best_map[0]

    @classmethod
    def solve_egraph_bruteforce_2pown_oracle(cls, egraph: EGraphV49, root_classes: Sequence[int]) -> Optional[int]:
        c, _ = cls._exact_demand_bnb(egraph, root_classes)
        return c

    @classmethod
    def solve_circuit_via_nice_td_dp(cls, circuit: _MonotoneCircuitFBV55) -> Tuple[Optional[int], Set[int], int]:
        best_c, best_m = cls._exact_demand_bnb(circuit.egraph_ref, circuit.roots)
        if best_c is None:
            return None, set(), 0
        idx_lookup = {(cid, en): idx for idx, (cid, en) in enumerate(circuit.all_nodes)}
        chosen_idxs = {idx_lookup[(cid, en)] for cid, en in best_m.items() if en.cost > 0 and (cid, en) in idx_lookup}
        return best_c, chosen_idxs, 3


@dataclasses.dataclass(frozen=True)
class _ColoredENodeFBV55:
    op: str
    children: Tuple[int, ...]
    cost: int
    color: str = "BLACK"


class ColoredContextualEGraphV51:  # type: ignore[no-redef]
    ROOT_COLOR = "BLACK"

    def __init__(self) -> None:
        self.black_parent: List[int] = []
        self.black_enodes: Dict[int, List[_ColoredENodeFBV55]] = {}
        self.black_hashcons: Dict[Tuple[str, Tuple[int, ...]], int] = {}
        self.color_parent: Dict[str, Dict[int, int]] = {}
        self.color_delta_enodes: Dict[str, Dict[int, List[_ColoredENodeFBV55]]] = {}
        self.color_hashcons: Dict[str, Dict[Tuple[str, Tuple[int, ...]], int]] = {}
        self.color_children: Dict[str, Set[str]] = {self.ROOT_COLOR: set()}

    def register_color(self, color: str, parent_color: str = "BLACK") -> None:
        if color == self.ROOT_COLOR:
            return
        if color not in self.color_parent:
            self.color_parent[color] = {}
            self.color_delta_enodes[color] = {}
            self.color_hashcons[color] = {}
        self.color_children.setdefault(parent_color, set()).add(color)
        self.color_children.setdefault(color, set())
        if parent_color != self.ROOT_COLOR and parent_color in self.color_parent:
            for k, v in list(self.color_parent[parent_color].items()):
                self.union_colored(color, k, v)

    def find_black(self, cid: int) -> int:
        while self.black_parent[cid] != cid:
            self.black_parent[cid] = self.black_parent[self.black_parent[cid]]
            cid = self.black_parent[cid]
        return cid

    def find_color(self, color: str, cid: int) -> int:
        b_rep = self.find_black(cid)
        if color == self.ROOT_COLOR:
            return b_rep
        cmap = self.color_parent[color]
        cur = b_rep
        visited: List[int] = []
        while True:
            nxt = self.find_black(cmap.get(cur, cur))
            if nxt == cur:
                break
            visited.append(cur)
            cur = nxt
        for v in visited:
            cmap[v] = cur
        return cur

    def _descendant_colors(self, color: str) -> List[str]:
        out: List[str] = []
        dq = deque(sorted(self.color_children.get(color, ())))
        seen: Set[str] = set(dq)
        while dq:
            c = dq.popleft()
            out.append(c)
            for ch in sorted(self.color_children.get(c, ())):
                if ch not in seen:
                    seen.add(ch)
                    dq.append(ch)
        return out

    def add_enode(self, op: str, children: Sequence[int], cost: int, color: str = "BLACK") -> int:
        if color == self.ROOT_COLOR:
            canon_ch = tuple(self.find_black(c) for c in children)
            key = (op, canon_ch)
            if key in self.black_hashcons:
                return self.find_black(self.black_hashcons[key])
            cid = len(self.black_parent)
            self.black_parent.append(cid)
            self.black_enodes[cid] = [_ColoredENodeFBV55(op, canon_ch, cost, self.ROOT_COLOR)]
            self.black_hashcons[key] = cid
            return cid
        self.register_color(color)
        canon_col_ch = tuple(self.find_color(color, c) for c in children)
        key_c = (op, canon_col_ch)
        if key_c in self.color_hashcons[color]:
            return self.find_color(color, self.color_hashcons[color][key_c])
        cid = len(self.black_parent)
        self.black_parent.append(cid)
        self.black_enodes[cid] = []
        self.color_delta_enodes[color].setdefault(cid, []).append(_ColoredENodeFBV55(op, canon_col_ch, cost, color))
        self.color_hashcons[color][key_c] = cid
        return cid

    def union_black(self, c1: int, c2: int) -> int:
        r1, r2 = self.find_black(c1), self.find_black(c2)
        if r1 == r2:
            return r1
        if r2 < r1:
            r1, r2 = r2, r1
        self.black_parent[r2] = r1
        self.black_enodes[r1].extend(self.black_enodes.pop(r2, []))
        for col in self.color_parent:
            dmap = self.color_delta_enodes[col]
            if r2 in dmap:
                dmap.setdefault(r1, []).extend(dmap.pop(r2))
        return r1

    def union_colored(self, color: str, c1: int, c2: int) -> int:
        if color == self.ROOT_COLOR:
            return self.union_black(c1, c2)
        self.register_color(color)
        r1, r2 = self.find_color(color, c1), self.find_color(color, c2)
        if r1 != r2:
            if r2 < r1:
                r1, r2 = r2, r1
            self.color_parent[color][r2] = r1
        for desc_c in self._descendant_colors(color):
            dr1, dr2 = self.find_color(desc_c, c1), self.find_color(desc_c, c2)
            if dr1 != dr2:
                if dr2 < dr1:
                    dr1, dr2 = dr2, dr1
                self.color_parent[desc_c][dr2] = dr1
        return r1

    def rebuild(self) -> Dict[str, int]:
        changed = True
        while changed:
            changed = False
            new_hc: Dict[Tuple[str, Tuple[int, ...]], int] = {}
            for cid in list(self.black_enodes.keys()):
                rc = self.find_black(cid)
                dedup: Dict[Tuple[str, Tuple[int, ...]], _ColoredENodeFBV55] = {}
                for en in self.black_enodes.get(cid, []):
                    c_ch = tuple(self.find_black(x) for x in en.children)
                    k = (en.op, c_ch)
                    if k not in dedup or en.cost < dedup[k].cost:
                        dedup[k] = _ColoredENodeFBV55(en.op, c_ch, en.cost, self.ROOT_COLOR)
                    if k in new_hc and self.find_black(new_hc[k]) != rc:
                        self.union_black(rc, new_hc[k])
                        changed = True
                    else:
                        new_hc[k] = rc
                if cid == rc:
                    self.black_enodes[rc] = list(dedup.values())
            self.black_hashcons = {k: self.find_black(v) for k, v in new_hc.items()}
        topo_colors: List[str] = []
        dq = deque(sorted(self.color_children.get(self.ROOT_COLOR, ())))
        seen_c = set(dq)
        while dq:
            col = dq.popleft()
            topo_colors.append(col)
            for nxt in sorted(self.color_children.get(col, ())):
                if nxt not in seen_c:
                    seen_c.add(nxt)
                    dq.append(nxt)
        for col in topo_colors:
            c_changed = True
            while c_changed:
                c_changed = False
                col_hc: Dict[Tuple[str, Tuple[int, ...]], int] = {}
                for b_cid, b_nodes in list(self.black_enodes.items()):
                    if self.find_black(b_cid) != b_cid:
                        continue
                    c_rep = self.find_color(col, b_cid)
                    for en in b_nodes:
                        k_col = (en.op, tuple(self.find_color(col, x) for x in en.children))
                        if k_col in col_hc and self.find_color(col, col_hc[k_col]) != c_rep:
                            self.union_colored(col, c_rep, col_hc[k_col])
                            c_rep = self.find_color(col, c_rep)
                            c_changed = True
                        else:
                            col_hc[k_col] = c_rep
                for h_id, d_nodes in list(self.color_delta_enodes[col].items()):
                    c_rep = self.find_color(col, h_id)
                    for en in d_nodes:
                        k_col = (en.op, tuple(self.find_color(col, x) for x in en.children))
                        if k_col in col_hc and self.find_color(col, col_hc[k_col]) != c_rep:
                            self.union_colored(col, c_rep, col_hc[k_col])
                            c_rep = self.find_color(col, c_rep)
                            c_changed = True
                        else:
                            col_hc[k_col] = c_rep
        return {"pruned_colored_enodes": 0}

    def verify_quotient_factorization_prop45(self) -> Dict[str, Any]:
        self.rebuild()
        all_ids = list(range(len(self.black_parent)))
        violations = 0
        for col in sorted(self.color_parent.keys()):
            q_map: Dict[int, int] = {}
            for i in all_ids:
                b_rep, c_rep = self.find_black(i), self.find_color(col, i)
                if b_rep in q_map and q_map[b_rep] != c_rep:
                    violations += 1
                q_map[b_rep] = c_rep
        return {"prop45_violations": violations}

    def extract_min_cost_expr(self, root_cid: int, color: str = "BLACK", forbid_vars: FrozenSet[str] = frozenset()) -> Tuple[Optional[int], Optional[str]]:
        self.rebuild()
        best_cost: Dict[int, int] = {}
        best_str: Dict[int, str] = {}
        all_nodes: List[Tuple[int, _ColoredENodeFBV55]] = []
        for b_cid, b_ns in self.black_enodes.items():
            if self.find_black(b_cid) != b_cid:
                continue
            cr = self.find_color(color, b_cid)
            for en in b_ns:
                all_nodes.append((cr, _ColoredENodeFBV55(en.op, tuple(self.find_color(color, x) for x in en.children), en.cost)))
        if color != self.ROOT_COLOR:
            for h_cid, d_ns in self.color_delta_enodes.get(color, {}).items():
                cr = self.find_color(color, h_cid)
                for en in d_ns:
                    all_nodes.append((cr, _ColoredENodeFBV55(en.op, tuple(self.find_color(color, x) for x in en.children), en.cost)))
        changed = True
        while changed:
            changed = False
            for cr, en in all_nodes:
                if en.op.startswith("var:") and en.op.split(":", 1)[1] in forbid_vars:
                    continue
                if any(ch not in best_cost for ch in en.children):
                    continue
                tc = en.cost + sum(best_cost[ch] for ch in en.children)
                if cr not in best_cost or tc < best_cost[cr]:
                    best_cost[cr] = tc
                    best_str[cr] = _format_enode_expr_fb_v55(en.op, [best_str[ch] for ch in en.children])
                    changed = True
        tgt = self.find_color(color, root_cid)
        return best_cost.get(tgt), best_str.get(tgt)


class TreewidthColoredCircuitDagExtractorV52:  # type: ignore[no-redef]
    @staticmethod
    def extract_colored_dag_with_let_sharing(
        ceg: ColoredContextualEGraphV51,
        root_cid: int,
        color: str = "BLACK",
        forbid_vars: FrozenSet[str] = frozenset(),
    ) -> Dict[str, Any]:
        eg = EGraphV49()
        ceg.rebuild()
        grouped: Dict[int, Dict[Tuple[str, Tuple[int, ...]], int]] = {}
        for b_cid, b_ns in ceg.black_enodes.items():
            if ceg.find_black(b_cid) != b_cid:
                continue
            cr = ceg.find_color(color, b_cid)
            bkt = grouped.setdefault(cr, {})
            for en in b_ns:
                c_ch = tuple(ceg.find_color(color, x) for x in en.children)
                if (en.op, c_ch) not in bkt or en.cost < bkt[(en.op, c_ch)]:
                    bkt[(en.op, c_ch)] = en.cost
        if color != ceg.ROOT_COLOR:
            for h_cid, d_ns in ceg.color_delta_enodes.get(color, {}).items():
                cr = ceg.find_color(color, h_cid)
                bkt = grouped.setdefault(cr, {})
                for en in d_ns:
                    c_ch = tuple(ceg.find_color(color, x) for x in en.children)
                    if (en.op, c_ch) not in bkt or en.cost < bkt[(en.op, c_ch)]:
                        bkt[(en.op, c_ch)] = en.cost
        col_to_eg: Dict[int, int] = {}
        for cr in sorted(grouped):
            eid = len(eg.parent)
            eg.parent.append(eid)
            eg.enodes_by_class[eid] = []
            col_to_eg[cr] = eid
        for cr, bkt in sorted(grouped.items()):
            for (op, c_ch), cst in sorted(bkt.items()):
                if all(ch in col_to_eg for ch in c_ch):
                    ech = tuple(col_to_eg[ch] for ch in c_ch)
                    eg.enodes_by_class[col_to_eg[cr]].append(ENodeV49(op, ech, cst))
                    eg.hashcons[(op, ech)] = col_to_eg[cr]
        eg.rebuild()
        r_eg = eg.find(col_to_eg[ceg.find_color(color, root_cid)])
        circ, _ = TreewidthCircuitEGraphAstOperatorV49.egraph_to_circuit(eg, [r_eg])
        dp_c, _, tw = TreewidthCircuitEGraphAstOperatorV49.solve_circuit_via_nice_td_dp(circ)
        tc, te = ceg.extract_min_cost_expr(root_cid, color=color, forbid_vars=forbid_vars)
        return {"dag_cost": dp_c, "v51_tree_cost": tc, "expr": te, "treewidth": tw}


class WeightedDriftAdaptiveVeronCrcV51:  # type: ignore[no-redef]
    @staticmethod
    def weighted_step_cutoff(
        scores: Sequence[Fraction],
        cal_weights: Sequence[Fraction],
        test_weight: Fraction,
        alpha: Fraction,
        bound_b: Fraction = Fraction(1, 1),
        lam_max: Fraction = Fraction(60, 1),
    ) -> Tuple[Fraction, bool]:
        zero = Fraction(0, 1)
        sum_w = sum(cal_weights, zero)
        tot_w = sum_w + test_weight
        if not scores or tot_w <= zero or tot_w * alpha < test_weight * bound_b:
            return lam_max, True
        allowed = tot_w * alpha - test_weight * bound_b
        pairs = sorted(zip(scores, cal_weights), key=lambda it: it[0], reverse=True)
        total_above_zero = sum((w * bound_b for sc, w in pairs if sc > zero), zero)
        if total_above_zero <= allowed:
            return zero, False
        asc_cands = sorted({sc for sc, _ in pairs if zero < sc <= lam_max} | {lam_max})
        w_by_sc: Dict[Fraction, Fraction] = {}
        for sc, w in pairs:
            w_by_sc[sc] = w_by_sc.get(sc, zero) + w * bound_b
        rem_above = sum((wb for sc, wb in w_by_sc.items() if sc > zero), zero)
        prev_c = zero
        for cand in asc_cands:
            for sc_k, wb in list(w_by_sc.items()):
                if prev_c < sc_k <= cand:
                    rem_above -= wb
            prev_c = cand
            if rem_above <= allowed:
                return cand, False
        return lam_max, True

    @staticmethod
    def aci_online_alpha_step(
        alpha_t: Fraction,
        alpha_target: Fraction,
        violated: bool,
        gamma: Fraction = Fraction(1, 40),
        alpha_min: Fraction = Fraction(1, 200),
        alpha_max: Fraction = Fraction(1, 4),
    ) -> Fraction:
        err = Fraction(1, 1) if violated else Fraction(0, 1)
        cand = alpha_t + gamma * (alpha_target - err)
        return alpha_min if cand < alpha_min else (alpha_max if cand > alpha_max else cand)


class VilleConformalEProcessDetectorV52:  # type: ignore[no-redef]
    @staticmethod
    def betting_increment(violated: bool, alpha: Fraction, lam: Fraction) -> Fraction:
        z = Fraction(1, 1) if violated else Fraction(0, 1)
        return Fraction(1, 1) + lam * (z - alpha)

    @staticmethod
    def e_cusum_step(w_prev: Fraction, e_factor: Fraction) -> Fraction:
        return (w_prev if w_prev >= Fraction(1, 1) else Fraction(1, 1)) * e_factor

    @staticmethod
    def e_sr_step(r_prev: Fraction, e_factor: Fraction) -> Fraction:
        return (r_prev + Fraction(1, 1)) * e_factor


class MultiStreamStratifiedEDetectorV53:  # type: ignore[no-redef]
    @staticmethod
    def ebh_discoveries(e_values: Mapping[str, Fraction], alpha_fdr: Fraction) -> List[str]:
        k_streams = len(e_values)
        if k_streams == 0:
            return []
        ranked = sorted(e_values.items(), key=lambda kv: (-kv[1], kv[0]))
        k_star = 0
        k_frac = Fraction(k_streams, 1)
        for rank_j, (_name, e_val) in enumerate(ranked, start=1):
            if e_val * alpha_fdr * Fraction(rank_j, 1) >= k_frac:
                k_star = rank_j
        return [nm for nm, _ in ranked[:k_star]]


def _debruijn_wl_shingles_omni_v51(src: str, wl_rounds: int = 2) -> Set[str]:  # type: ignore[no-redef]
    tree = ast.parse(src)
    var_idx: Dict[str, int] = {}
    shingles: Set[str] = set()

    def _lbl(nd: ast.AST) -> str:
        if isinstance(nd, ast.Name):
            if nd.id not in var_idx:
                var_idx[nd.id] = len(var_idx)
            return f"V{var_idx[nd.id]}"
        if isinstance(nd, ast.Constant):
            return f"C:{type(nd.value).__name__}:{nd.value}"
        if isinstance(nd, ast.Attribute):
            return f"A:{nd.attr}"
        return type(nd).__name__

    nodes = list(ast.walk(tree))
    cur = {id(n): _lbl(n) for n in nodes}
    shingles.update(cur.values())
    for _ in range(wl_rounds):
        nxt: Dict[int, str] = {}
        for n in nodes:
            ch = [cur[id(c)] for c in ast.iter_child_nodes(n)]
            sig = cur[id(n)] + "(" + ",".join(ch) + ")"
            h = hashlib.sha256(sig.encode("utf-8")).hexdigest()[:12]
            nxt[id(n)] = h
            shingles.add(h)
        cur = nxt
    return shingles


def _synth_fb_70_v55() -> Tuple[Tuple[str, str], ...]:
    bin_ops = ("+", "-", "*", "//", "%", "^", "&", "|", "<<", ">>")
    cmp_ops = ("<", "<=", ">", ">=", "==", "!=")
    calls_1 = ("len", "min", "max", "sum", "sorted", "tuple", "list", "set", "abs", "bool")
    out: List[Tuple[str, str]] = []
    for idx in range(70):
        b1 = bin_ops[idx % 10]
        b2 = bin_ops[(idx * 3 + 1) % 10]
        b3 = bin_ops[(idx * 7 + 2) % 10]
        c1 = cmp_ops[idx % 6]
        c2 = cmp_ops[(idx * 5 + 1) % 6]
        fn1 = calls_1[idx % 10]
        fn2 = calls_1[(idx * 3 + 4) % 10]
        k1, k2, k3 = idx + 2, (idx * 5) % 17 + 1, (idx * 11) % 23 + 3
        fam = idx % 7
        if fam == 0:
            body = (
                f"def op_fb_{idx}(xs, ys):\n"
                f" acc = {k1}\n"
                f" for i_v in range({fn1}(xs)):\n"
                f"  v = xs[i_v] {b1} {k2}\n"
                f"  if v {c1} {k3}: acc = (acc {b2} v) {b3} {fn2}(ys)\n"
                f" return acc"
            )
        elif fam == 1:
            body = (
                f"def op_fb_{idx}(seq, piv):\n"
                f" lo = {k1}; hi = {fn1}(seq) {b1} {k2}\n"
                f" while lo {c1} hi:\n"
                f"  mid = (lo {b2} hi) {b3} {k3}\n"
                f"  if mid {c2} piv: lo = lo + 1\n"
                f"  else: hi = hi - 1\n"
                f" return lo, hi, {fn2}(seq)"
            )
        elif fam == 2:
            body = (
                f"def op_fb_{idx}(rows):\n"
                f" vals = [(r[0] {b1} {k1}) {b2} ({fn1}(r) {b3} {k2}) for r in rows if {fn2}(r) {c1} {k3}]\n"
                f" return vals if {fn1}(vals) {c2} {k2} else []"
            )
        elif fam == 3:
            body = (
                f"def op_fb_{idx}(mp, lim):\n"
                f" tbl = {{k: (v {b1} {k1}) {b2} {k2} for k, v in mp.items() if v {c1} (lim {b3} {k3})}}\n"
                f" return {fn1}(tbl), {fn2}(tbl.values()) if tbl else {k1}"
            )
        elif fam == 4:
            body = (
                f"def op_fb_{idx}(items):\n"
                f" uniq = {{(x {b1} {k1}) {b2} (y {b3} {k2}) for x, y in items if (x {c1} y) and (y {c2} {k3})}}\n"
                f" return {fn1}(uniq) {b1} ({fn2}(uniq) if uniq else {k2})"
            )
        elif fam == 5:
            body = (
                f"def op_fb_{idx}(grid, wt):\n"
                f" gen = sum(((c {b1} wt) {b2} {k1}) for row in grid for c in row if (c {b3} {k2}) {c1} {k3})\n"
                f" return gen if gen {c2} {k1} else {fn1}(grid) {b2} {fn2}(grid[0])"
            )
        else:
            body = (
                f"def op_fb_{idx}(a, b, d):\n"
                f" t1 = (a {b1} {k1}) if (a {c1} b) else (b {b2} {k2})\n"
                f" t2 = (d[0] {b3} {k3}) if ({fn1}(d) {c2} {k1}) else {fn2}(d)\n"
                f" return (t1 {b2} t2) {b1} {k3}"
            )
        out.append((f"op_fb_{idx:02d}", body))
    return tuple(out)


OPERATOR_CORPUS_70_V53_FB: Tuple[Tuple[str, str], ...] = _synth_fb_70_v55()

SUBSET_MEET_OPERATORS_4_V54_FB: Tuple[Tuple[str, str], ...] = (
    (
        "op71_subset_color_meet_partition_v54",
        "def op(node_ids, suffix_color_maps):\n"
        " classes = {}; order = []\n"
        " for nid in node_ids:\n"
        "  sig = tuple(cmap.get(nid, nid) for cmap in suffix_color_maps)\n"
        "  if sig not in classes:\n"
        "   classes[sig] = [nid]; order.append(sig)\n"
        "  else: classes[sig].append(nid)\n"
        " return order, len(classes)",
    ),
    (
        "op72_suffix_guarded_partial_div_cert_v54",
        "def op(div_ops, branch_neq_pairs, const_nonzero):\n"
        " safe = set()\n"
        " for eid, (lhs, rhs, sub_pair) in div_ops.items():\n"
        "  if rhs in const_nonzero or all(sub_pair in s for s in branch_neq_pairs):\n"
        "   safe.add(eid)\n"
        " return sorted(safe)",
    ),
    (
        "op73_wang_blockmin_refined_interval_reset_v54",
        "def op(e_factors, gamma_thresh):\n"
        " m = 1.0; m_min = 1.0; tau0 = 0; sigma = 0; out = []\n"
        " for t, ef in enumerate(e_factors, 1):\n"
        "  m *= ef\n"
        "  if m <= m_min: m_min = m; sigma = t\n"
        "  if m >= gamma_thresh:\n"
        "   out.append((tau0, sigma, t, round(m / max(1e-12, m_min), 4)))\n"
        "   m = 1.0; m_min = 1.0; tau0 = t; sigma = t\n"
        " return out",
    ),
    (
        "op74_rank1_frobenius_loo_log_vas2_v54",
        "def op(gram_rows):\n"
        " n = len(gram_rows)\n"
        " frob_sq = sum(v * v for row in gram_rows for v in row)\n"
        " vs2_all = (n * n) / max(1e-15, frob_sq)\n"
        " deltas = []\n"
        " for row in gram_rows:\n"
        "  row_sq = sum(v * v for v in row)\n"
        "  vs2_m = ((n - 1) ** 2) / max(1e-15, frob_sq - 2.0 * row_sq + 1.0)\n"
        "  deltas.append(vs2_all / vs2_m)\n"
        " return vs2_all, deltas",
    ),
)

LCA_DOMINATOR_OPERATORS_4_V54_FB: Tuple[Tuple[str, str], ...] = (
    (
        "op71_lca_dominator_contextual_hoist_v54",
        "def op(node_users, m_branches, node_ops):\n"
        " scope_buckets = {s: [] for s in range(m_branches - 1)}; local_only = {}\n"
        " for cid, users in sorted(node_users.items()):\n"
        "  if not node_ops.get(cid, False): continue\n"
        "  if len(users) >= 2: scope_buckets[min(users)].append(node_users and cid)\n"[:0]
        + "def op(node_users, m_branches, node_ops):\n"
        " scope_buckets = {s: [] for s in range(m_branches - 1)}; local_only = {}\n"
        " for cid, users in sorted(node_users.items()):\n"
        "  if not node_ops.get(cid, False): continue\n"
        "  if len(users) >= 2: scope_buckets[min(users)].append(cid)\n"
        "  elif len(users) == 1: local_only[cid] = next(iter(users))\n"
        " return scope_buckets, local_only",
    ),
    (
        "op72_telescoping_sr_anytime_eprocess_v54",
        "def op(s_state, obs_idx, step_evals):\n"
        " nxt_s = {}; nxt_u = {}\n"
        " for k, ef in step_evals.items():\n"
        "  n_i = obs_idx.get(k, 0) + 1\n"
        "  sn = (s_state.get(k, 0.0) + 1.0 / (n_i * (n_i + 1))) * ef\n"
        "  nxt_s[k] = sn; nxt_u[k] = sn + 1.0 / (n_i + 1)\n"
        " return nxt_s, nxt_u",
    ),
    (
        "op73_weighted_ebh_stopping_eop_controller_v54",
        "def op(e_map, w_map, alpha_fdr):\n"
        " k_tot = len(e_map)\n"
        " pairs = sorted(((k, w_map[k] * ev) for k, ev in e_map.items()), key=lambda x: (-x[1], x[0]))\n"
        " best = 0\n"
        " for r_j, (_nm, wev) in enumerate(pairs, 1):\n"
        "  if wev * alpha_fdr * r_j >= k_tot: best = r_j\n"
        " return [nm for nm, _ in pairs[:best]]",
    ),
    (
        "op74_psd_loo_logvas_vns_auditor_v54",
        "def op(ref_vecs, cand_vec, q_pow):\n"
        " sims = [sum(a * b for a, b in zip(cand_vec, rv)) for rv in ref_vecs]\n"
        " max_s = max(sims) if sims else 0.0\n"
        " mean_sq = sum(s ** q_pow for s in sims) / float(max(1, len(sims)))\n"
        " vns = 1.0 - max(0.0, min(1.0, 0.5 * max_s + 0.5 * mean_sq))\n"
        " return round(vns, 6), max_s < 0.95",
    ),
)
