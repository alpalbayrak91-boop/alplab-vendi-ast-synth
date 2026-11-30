#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""Pillar 3 & Pillar 4 of alplab-vendi-ast-synth v3.7.0:
Root-Scoped Semi-Naive Expanding-Cone Equality Saturation (closes V37-D03) and
AST Program-Dependency-Graph Vendi Novelty Score Detector (closes V37-D05).
Zero literal ASCII-36 characters (KURAL-3: strictly USD).
"""
from __future__ import annotations

import ast
from dataclasses import dataclass
import hashlib
import math
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple


# ---------------------------------------------------------------------------
# Pillar 3: Root-Scoped Semi-Naive Expanding-Cone Equality Saturation (Closes V37-D03)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class RootScopedENodeV37:
    op: str
    children: Tuple[int, ...]
    payload: Any = None
    local_cost: int = 1


class RootScopedCongruenceEGraphV37:
    OP_COST: Dict[str, int] = {
        "Var": 1, "Const": 1, "Neg": 2, "Abs": 2, "Add": 3, "Sub": 3,
        "Mul": 5, "Div": 6, "Min": 4, "Max": 4, "Tanh": 9, "Hypot": 8, "Sqrt": 7, "ScaleL": 2, "ScaleR": 2,
    }

    def __init__(self) -> None:
        self.parent: Dict[int, int] = {}
        self.eclasses: Dict[int, List[RootScopedENodeV37]] = {}
        self.memo: Dict[Tuple[str, Tuple[int, ...], Any], int] = {}
        self._next_id = 0
        self.expanded_root_keys: Dict[int, Set[Tuple[str, Tuple[int, ...], Any]]] = {}
        self.parent_child_watermarks: Dict[Tuple[int, Tuple[str, Tuple[int, ...], Any]], Tuple[Set[Any], Set[Any]]] = {}
        self.v36_buggy_old_keys: Dict[int, Set[Tuple[str, Tuple[int, ...], Any]]] = {}

    def clone(self) -> "RootScopedCongruenceEGraphV37":
        cp = RootScopedCongruenceEGraphV37()
        cp.parent = dict(self.parent)
        cp.eclasses = {k: list(v) for k, v in self.eclasses.items()}
        cp.memo = dict(self.memo)
        cp._next_id = self._next_id
        cp.expanded_root_keys = {k: set(v) for k, v in self.expanded_root_keys.items()}
        cp.parent_child_watermarks = {k: (set(v[0]), set(v[1])) for k, v in self.parent_child_watermarks.items()}
        cp.v36_buggy_old_keys = {k: set(v) for k, v in self.v36_buggy_old_keys.items()}
        return cp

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

    def node_key(self, nd: RootScopedENodeV37) -> Tuple[str, Tuple[int, ...], Any]:
        return (nd.op, tuple(self.find(c) for c in nd.children), nd.payload)

    def add_enode(
        self,
        op: str,
        children: Sequence[int] = (),
        *,
        payload: Any = None,
        local_cost: Optional[int] = None,
        target_eclass: Optional[int] = None,
    ) -> int:
        c_ch = tuple(self.find(c) for c in children)
        key = (op, c_ch, payload)
        cost = self.OP_COST.get(op, 4) if local_cost is None else int(local_cost)
        if key in self.memo:
            existing = self.find(self.memo[key])
            if target_eclass is not None:
                self.union(existing, target_eclass)
                return self.find(existing)
            return existing
        node = RootScopedENodeV37(op, c_ch, payload, cost)
        if target_eclass is not None:
            root_t = self.find(target_eclass)
            self.memo[key] = root_t
            self.eclasses[root_t].append(node)
            return root_t
        eid = self._next_id
        self._next_id += 1
        self.parent[eid] = eid
        self.eclasses[eid] = [node]
        self.memo[key] = eid
        return eid

    def union(self, a: int, b: int) -> bool:
        ra, rb = self.find(a), self.find(b)
        if ra == rb:
            return False
        if ra > rb:
            ra, rb = rb, ra
        self.parent[rb] = ra
        self.eclasses[ra].extend(self.eclasses.get(rb, ()))
        self.eclasses.pop(rb, None)
        self.expanded_root_keys.pop(rb, None)
        self.v36_buggy_old_keys.pop(rb, None)
        return True

    def rebuild(self) -> int:
        congruence_merges = 0
        changed = True
        while changed:
            changed = False
            new_memo: Dict[Tuple[str, Tuple[int, ...], Any], int] = {}
            for r in [eid for eid in list(self.eclasses.keys()) if self.find(eid) == eid]:
                r_can = self.find(r)
                dedup_nodes: List[RootScopedENodeV37] = []
                seen_local: Set[Tuple[str, Tuple[int, ...], Any]] = set()
                for nd in list(self.eclasses.get(r_can, ())):
                    c_ch = tuple(self.find(c) for c in nd.children)
                    k = (nd.op, c_ch, nd.payload)
                    if k not in seen_local:
                        seen_local.add(k)
                        dedup_nodes.append(RootScopedENodeV37(nd.op, c_ch, nd.payload, nd.local_cost))
                    if k in new_memo:
                        prev_r = self.find(new_memo[k])
                        if prev_r != self.find(r_can):
                            self.union(prev_r, r_can)
                            congruence_merges += 1
                            changed = True
                    else:
                        new_memo[k] = self.find(r_can)
                if self.find(r_can) == r_can:
                    self.eclasses[r_can] = dedup_nodes
            self.memo = {k: self.find(v) for k, v in new_memo.items()}
        return congruence_merges

    def live_stats(self) -> Tuple[int, int]:
        roots = [eid for eid in self.eclasses if self.find(eid) == eid]
        return len(roots), sum(len(self.eclasses[r]) for r in roots)


class RootScopedSemiNaiveSaturatorV37:
    """Root-Scoped Semi-Naive Delta Saturation Modulo Demand Cone (Closes V37-D03)."""

    @staticmethod
    def compute_founded_levels_and_lb(eg: RootScopedCongruenceEGraphV37) -> Tuple[Dict[int, int], Dict[int, int]]:
        rank: Dict[int, int] = {}
        opt_lb: Dict[int, int] = {}
        live_roots = [eid for eid in eg.eclasses if eg.find(eid) == eid]
        changed = True
        while changed:
            changed = False
            for r in live_roots:
                for nd in eg.eclasses[r]:
                    if r not in nd.children and all(ch in rank for ch in nd.children):
                        cand_rk = 0 if not nd.children else (1 + max(rank[ch] for ch in nd.children))
                        cand_lb = nd.local_cost + (0 if not nd.children else min(opt_lb[ch] for ch in nd.children))
                        if r not in rank or cand_rk < rank[r]:
                            rank[r] = cand_rk
                            changed = True
                        if r not in opt_lb or cand_lb < opt_lb[r]:
                            opt_lb[r] = cand_lb
                            changed = True
        return rank, opt_lb

    @classmethod
    def verify_founded_acyclic_choice(
        cls,
        eg: RootScopedCongruenceEGraphV37,
        root_eid: int,
        choice: Mapping[int, RootScopedENodeV37],
    ) -> Tuple[bool, Set[int], Dict[int, int]]:
        r0 = eg.find(root_eid)
        visiting: Set[int] = set()
        visited: Set[int] = set()
        level: Dict[int, int] = {}

        def _dfs(u: int) -> bool:
            if u in visiting:
                return False
            if u in visited:
                return True
            nd = choice.get(u)
            if nd is None:
                return False
            visiting.add(u)
            mx = 0
            for ch in nd.children:
                c_can = eg.find(ch)
                if not _dfs(c_can):
                    return False
                mx = max(mx, level[c_can] + 1)
            visiting.remove(u)
            visited.add(u)
            level[u] = mx
            return True

        if not _dfs(r0):
            return False, set(), {}
        for u in visited:
            for ch in choice[u].children:
                if level[u] <= level[eg.find(ch)]:
                    return False, set(), {}
        return True, visited, level

    @classmethod
    def extract_founded_exact_dag(cls, eg: RootScopedCongruenceEGraphV37, root_eid: int) -> Dict[str, Any]:
        eg.rebuild()
        r0 = eg.find(root_eid)
        founded_rk, _ = cls.compute_founded_levels_and_lb(eg)
        if r0 not in founded_rk:
            raise ValueError(f"Root e-class {r0} has no founded acyclic grounding!")
        best_tree: Dict[int, int] = {}
        best_tree_nd: Dict[int, RootScopedENodeV37] = {}
        chg = True
        while chg:
            chg = False
            for r in founded_rk:
                for nd in eg.eclasses.get(r, ()):
                    if r not in nd.children and all(ch in best_tree for ch in nd.children):
                        tc = nd.local_cost + sum(best_tree[ch] for ch in nd.children)
                        if r not in best_tree or tc < best_tree[r]:
                            best_tree[r], best_tree_nd[r], chg = tc, nd, True
        ok_t, reached_t, _ = cls.verify_founded_acyclic_choice(eg, r0, best_tree_nd)
        assert ok_t
        tree_pick_dag_cost = sum(best_tree_nd[u].local_cost for u in reached_t)
        best_cost = tree_pick_dag_cost
        best_choice: Dict[int, RootScopedENodeV37] = {u: best_tree_nd[u] for u in reached_t}

        valid_nodes: Dict[int, List[RootScopedENodeV37]] = {}
        min_local: Dict[int, int] = {}
        for u in founded_rk:
            cands = sorted(
                [nd for nd in eg.eclasses.get(u, ()) if u not in nd.children and all(ch in founded_rk for ch in nd.children)],
                key=lambda n: (n.local_cost, len(set(n.children)), n.op),
            )
            kept: List[RootScopedENodeV37] = []
            for nd in cands:
                s_ch = set(nd.children)
                if not any(k.local_cost <= nd.local_cost and set(k.children).issubset(s_ch) for k in kept):
                    kept.append(nd)
            valid_nodes[u] = kept
            min_local[u] = min(n.local_cost for n in kept)

        def _reaches(src: int, dst: int, chosen: Mapping[int, RootScopedENodeV37]) -> bool:
            if src == dst:
                return True
            stk, seen = [src], {src}
            while stk:
                nd = chosen.get(stk.pop())
                if nd is not None:
                    for ch in nd.children:
                        if ch == dst:
                            return True
                        if ch not in seen:
                            seen.add(ch)
                            stk.append(ch)
            return False

        explored = 0

        def _bnb(open_set: Set[int], chosen: Dict[int, RootScopedENodeV37], paid: int) -> None:
            nonlocal best_cost, best_choice, explored
            explored += 1
            if paid + sum(min_local[u] for u in open_set) >= best_cost:
                return
            if not open_set:
                ok, rch, _ = cls.verify_founded_acyclic_choice(eg, r0, chosen)
                if ok:
                    dc = sum(chosen[u].local_cost for u in rch)
                    if dc < best_cost:
                        best_cost, best_choice = dc, {u: chosen[u] for u in rch}
                return
            nxt_u = min(open_set, key=lambda u: (len(valid_nodes[u]), -min_local[u], u))
            rem = set(open_set)
            rem.remove(nxt_u)
            for nd in valid_nodes[nxt_u]:
                if any(ch == nxt_u or _reaches(ch, nxt_u, chosen) for ch in nd.children):
                    continue
                n_paid = paid + nd.local_cost
                n_open = set(rem) | {ch for ch in nd.children if ch not in chosen}
                if n_paid + sum(min_local[u] for u in n_open) >= best_cost:
                    continue
                chosen[nxt_u] = nd
                _bnb(n_open, chosen, n_paid)
                del chosen[nxt_u]

        _bnb({r0}, {}, 0)
        ok_f, rch_f, lvl_f = cls.verify_founded_acyclic_choice(eg, r0, best_choice)
        assert ok_f
        return {
            "exact_dag_cost": best_cost,
            "tree_warmstart_dag_cost": tree_pick_dag_cost,
            "additive_tree_cost": best_tree[r0],
            "selected_eclasses": len(rch_f),
            "topological_levels": lvl_f,
            "bnb_explored": explored,
            "choice": best_choice,
        }

    @classmethod
    def compute_demand_cone(cls, eg: RootScopedCongruenceEGraphV37, root_eid: int, cost_cap: int) -> List[int]:
        r0 = eg.find(root_eid)
        _, opt_lb = cls.compute_founded_levels_and_lb(eg)
        dist_paid: Dict[int, int] = {r0: 0}
        stk, cone = [r0], set()
        while stk:
            u_can = eg.find(stk.pop())
            cone.add(u_can)
            cur_d = dist_paid[u_can]
            for nd in eg.eclasses.get(u_can, ()):
                if u_can not in nd.children:
                    nxt_d = cur_d + nd.local_cost
                    for ch in nd.children:
                        c_can = eg.find(ch)
                        if nxt_d + opt_lb.get(c_can, 1) <= cost_cap and (c_can not in dist_paid or nxt_d < dist_paid[c_can]):
                            dist_paid[c_can] = nxt_d
                            stk.append(c_can)
        return sorted(cone)

    @classmethod
    def step_saturation(
        cls,
        eg: RootScopedCongruenceEGraphV37,
        active_classes: Sequence[int],
        *,
        mode: str,
        seen_history: Set[Tuple[Any, ...]],
    ) -> Tuple[int, int, int]:
        merges = evals = dups = 0
        z_eid: Optional[int] = None

        def _zero() -> int:
            nonlocal z_eid
            if z_eid is None:
                z_eid = eg.add_enode("Const", (), payload=0.0)
            return eg.find(z_eid)

        def _probe(sig: Tuple[Any, ...]) -> None:
            nonlocal evals, dups
            evals += 1
            if sig in seen_history:
                dups += 1
            else:
                seen_history.add(sig)

        active_roots = [eg.find(cid) for cid in dict.fromkeys(active_classes)]
        pending_ops: List[Tuple[str, Any]] = []

        if mode in ("FULL_SCAN", "V36_PREMATURE_CHILD_COMMIT"):
            semi = mode == "V36_PREMATURE_CHILD_COMMIT"
            needed: Set[int] = set(active_roots)
            for rc in active_roots:
                for nd in eg.eclasses.get(rc, ()):
                    for ch in nd.children:
                        needed.add(eg.find(ch))
            old_map: Dict[int, List[RootScopedENodeV37]] = {}
            delta_map: Dict[int, List[RootScopedENodeV37]] = {}
            for rc in needed:
                seen_old = eg.v36_buggy_old_keys.get(rc, set()) if semi else set()
                o_l, d_l = [], []
                for nd in eg.eclasses.get(rc, ()):
                    (o_l if eg.node_key(nd) in seen_old else d_l).append(nd)
                old_map[rc], delta_map[rc] = o_l, d_l

            for rc in active_roots:
                for nd in delta_map.get(rc, []):
                    ch = tuple(eg.find(c) for c in nd.children)
                    if nd.op in ("Add", "Mul", "Min", "Max") and len(ch) == 2 and ch[0] != ch[1]:
                        _probe(("comm", rc, nd.op, ch))
                        pending_ops.append(("comm", (rc, nd.op, ch[1], ch[0], nd.local_cost)))
                    if nd.op == "Sub" and len(ch) == 2:
                        _probe(("sub_norm", rc, ch))
                        pending_ops.append(("sub_norm", (rc, ch[0], ch[1])))
                    if nd.op == "Neg" and len(ch) == 1:
                        for nc in old_map.get(ch[0], []) + delta_map.get(ch[0], []):
                            _probe(("neg_child", rc, ch[0], eg.node_key(nc)))
                            pending_ops.append(("neg_child", (rc, nc)))
                    if nd.op == "Add" and len(ch) == 2:
                        c0_all = old_map.get(ch[0], []) + delta_map.get(ch[0], [])
                        c1_all = old_map.get(ch[1], []) + delta_map.get(ch[1], [])
                        for lc in c0_all:
                            _probe(("add_l", rc, ch, eg.node_key(lc)))
                            pending_ops.append(("add_l", (rc, ch, lc)))
                        for rc_nd in c1_all:
                            _probe(("add_r", rc, ch, eg.node_key(rc_nd)))
                            pending_ops.append(("add_r", (rc, ch, rc_nd)))
                        for lc in c0_all:
                            lk = eg.node_key(lc)
                            for rc_nd in c1_all:
                                _probe(("add_join", rc, ch, lk, eg.node_key(rc_nd)))
                                pending_ops.append(("add_join", (rc, lc, rc_nd)))
                if semi:
                    for nd in old_map.get(rc, []):
                        ch = tuple(eg.find(c) for c in nd.children)
                        if nd.op == "Neg" and len(ch) == 1:
                            for nc in delta_map.get(ch[0], []):
                                _probe(("neg_child", rc, ch[0], eg.node_key(nc)))
                                pending_ops.append(("neg_child", (rc, nc)))
                        elif nd.op == "Add" and len(ch) == 2:
                            l_old, l_del = old_map.get(ch[0], []), delta_map.get(ch[0], [])
                            r_old, r_del = old_map.get(ch[1], []), delta_map.get(ch[1], [])
                            for lc in l_del:
                                _probe(("add_l", rc, ch, eg.node_key(lc)))
                                pending_ops.append(("add_l", (rc, ch, lc)))
                            for rc_nd in r_del:
                                _probe(("add_r", rc, ch, eg.node_key(rc_nd)))
                                pending_ops.append(("add_r", (rc, ch, rc_nd)))
                            for lc in l_del:
                                lk = eg.node_key(lc)
                                for rc_nd in r_old + r_del:
                                    _probe(("add_join", rc, ch, lk, eg.node_key(rc_nd)))
                                    pending_ops.append(("add_join", (rc, lc, rc_nd)))
                            for lc in l_old:
                                lk = eg.node_key(lc)
                                for rc_nd in r_del:
                                    _probe(("add_join", rc, ch, lk, eg.node_key(rc_nd)))
                                    pending_ops.append(("add_join", (rc, lc, rc_nd)))
            if semi:
                for cid in sorted(needed):
                    s = eg.v36_buggy_old_keys.setdefault(cid, set())
                    for nd in eg.eclasses.get(cid, ()):
                        s.add(eg.node_key(nd))
        else:
            for rc in active_roots:
                seen_root = eg.expanded_root_keys.setdefault(rc, set())
                for nd in list(eg.eclasses.get(rc, ())):
                    pk = eg.node_key(nd)
                    ch = pk[1]
                    is_new_parent = pk not in seen_root
                    if is_new_parent:
                        seen_root.add(pk)
                        if nd.op in ("Add", "Mul", "Min", "Max") and len(ch) == 2 and ch[0] != ch[1]:
                            _probe(("comm", rc, nd.op, ch))
                            pending_ops.append(("comm", (rc, nd.op, ch[1], ch[0], nd.local_cost)))
                        if nd.op == "Sub" and len(ch) == 2:
                            _probe(("sub_norm", rc, ch))
                            pending_ops.append(("sub_norm", (rc, ch[0], ch[1])))

                    if nd.op == "Neg" and len(ch) == 1:
                        wm_l, _ = eg.parent_child_watermarks.setdefault((rc, pk), (set(), set()))
                        for nc in list(eg.eclasses.get(ch[0], ())):
                            ck = eg.node_key(nc)
                            if ck not in wm_l:
                                wm_l.add(ck)
                                _probe(("neg_child", rc, ch[0], ck))
                                pending_ops.append(("neg_child", (rc, nc)))
                    elif nd.op == "Add" and len(ch) == 2:
                        wm_l, wm_r = eg.parent_child_watermarks.setdefault((rc, pk), (set(), set()))
                        c0_nodes = list(eg.eclasses.get(ch[0], ()))
                        c1_nodes = list(eg.eclasses.get(ch[1], ()))
                        l_old_n = [n for n in c0_nodes if eg.node_key(n) in wm_l]
                        l_del_n = [n for n in c0_nodes if eg.node_key(n) not in wm_l]
                        r_old_n = [n for n in c1_nodes if eg.node_key(n) in wm_r]
                        r_del_n = [n for n in c1_nodes if eg.node_key(n) not in wm_r]
                        for lc in l_del_n:
                            lk = eg.node_key(lc)
                            wm_l.add(lk)
                            _probe(("add_l", rc, ch, lk))
                            pending_ops.append(("add_l", (rc, ch, lc)))
                        for rc_nd in r_del_n:
                            rk = eg.node_key(rc_nd)
                            wm_r.add(rk)
                            _probe(("add_r", rc, ch, rk))
                            pending_ops.append(("add_r", (rc, ch, rc_nd)))
                        for lc in l_del_n:
                            lk = eg.node_key(lc)
                            for rc_nd in r_old_n + r_del_n:
                                _probe(("add_join", rc, ch, lk, eg.node_key(rc_nd)))
                                pending_ops.append(("add_join", (rc, lc, rc_nd)))
                        for lc in l_old_n:
                            lk = eg.node_key(lc)
                            for rc_nd in r_del_n:
                                _probe(("add_join", rc, ch, lk, eg.node_key(rc_nd)))
                                pending_ops.append(("add_join", (rc, lc, rc_nd)))

        for kind, args in pending_ops:
            if kind == "comm":
                rc, op_nm, c1, c0, lcost = args
                if eg.union(rc, eg.add_enode(op_nm, (c1, c0), local_cost=lcost)):
                    merges += 1
            elif kind == "sub_norm":
                rc, c0, c1 = args
                if eg.find(c0) == eg.find(c1) and eg.union(rc, _zero()):
                    merges += 1
                if eg.union(rc, eg.add_enode("Add", (c0, eg.add_enode("Neg", (c1,))))):
                    merges += 1
            elif kind == "neg_child":
                rc, nc = args
                if nc.op == "Neg" and len(nc.children) == 1 and eg.union(rc, eg.find(nc.children[0])):
                    merges += 1
                elif nc.op == "Tanh" and len(nc.children) == 1 and eg.union(rc, eg.add_enode("Tanh", (eg.add_enode("Neg", (eg.find(nc.children[0]),)),))):
                    merges += 1
            elif kind == "add_l":
                rc, ch, lc = args
                if lc.op == "Const" and lc.payload == 0.0 and eg.union(rc, ch[1]):
                    merges += 1
                elif lc.op == "Neg" and len(lc.children) == 1 and eg.find(lc.children[0]) == eg.find(ch[1]) and eg.union(rc, _zero()):
                    merges += 1
            elif kind == "add_r":
                rc, ch, rc_nd = args
                if rc_nd.op == "Const" and rc_nd.payload == 0.0 and eg.union(rc, ch[0]):
                    merges += 1
                elif rc_nd.op == "Neg" and len(rc_nd.children) == 1 and eg.find(rc_nd.children[0]) == eg.find(ch[0]) and eg.union(rc, _zero()):
                    merges += 1
            elif kind == "add_join":
                rc, lc, rc_nd = args
                if lc.op == "Mul" and rc_nd.op == "Mul" and len(lc.children) == 2 and len(rc_nd.children) == 2:
                    l0, l1 = eg.find(lc.children[0]), eg.find(lc.children[1])
                    r0, r1 = eg.find(rc_nd.children[0]), eg.find(rc_nd.children[1])
                    if l0 == r0 and eg.union(rc, eg.add_enode("Mul", (l0, eg.add_enode("Add", (l1, r1))))):
                        merges += 1
                elif lc.op == "Min" and rc_nd.op == "Max" and len(lc.children) == 2 and len(rc_nd.children) == 2:
                    if {eg.find(lc.children[0]), eg.find(lc.children[1])} == {eg.find(rc_nd.children[0]), eg.find(rc_nd.children[1])}:
                        if eg.union(rc, eg.add_enode("Add", (eg.find(lc.children[0]), eg.find(lc.children[1])))):
                            merges += 1
        merges += eg.rebuild()
        return merges, evals, dups

    @classmethod
    def run_expanding_cone_schedule(
        cls,
        eg_in: RootScopedCongruenceEGraphV37,
        root_eid: int,
        *,
        mode: str,
        horizon_Caps: Sequence[int],
    ) -> Dict[str, Any]:
        eg = eg_in.clone()
        total_evals = duplicate_evals = 0
        seen_history: Set[Tuple[Any, ...]] = set()
        for cap in horizon_Caps:
            cone = cls.compute_demand_cone(eg, root_eid, cap)
            _, ev, dp = cls.step_saturation(eg, cone, mode=mode, seen_history=seen_history)
            total_evals += ev
            duplicate_evals += dp
        n_cls, n_nodes = eg.live_stats()
        ex = cls.extract_founded_exact_dag(eg, root_eid)
        return {
            "mode": mode,
            "materialized_eclasses": n_cls,
            "materialized_enodes": n_nodes,
            "total_match_probes": total_evals,
            "duplicate_cross_round_probes": duplicate_evals,
            "exact_dag_cost": ex["exact_dag_cost"],
            "tree_warmstart_dag_cost": ex["tree_warmstart_dag_cost"],
        }

    @classmethod
    def run_16_instance_expanding_cone_benchmark(cls) -> Dict[str, Any]:
        full_probes = full_dups = v36_probes = v37_probes = v37_dups = 0
        v36_parity = v37_parity = 0
        full_dag_sum = v36_dag_sum = v37_dag_sum = tree_dag_sum = 0

        for idx in range(16):
            eg = RootScopedCongruenceEGraphV37()
            va = eg.add_enode("Var", (), payload="d_km", local_cost=1)
            vb = eg.add_enode("Var", (), payload="load_ratio", local_cost=1)
            vz = eg.add_enode("Var", (), payload="urgency", local_cost=1)
            vw = eg.add_enode("Var", (), payload="volatility", local_cost=1)
            ck = eg.add_enode("Const", (), payload=float(idx + 2), local_cost=1)

            m1 = eg.add_enode("Mul", (ck, va), local_cost=5)
            m2 = eg.add_enode("Mul", (ck, vb), local_cost=5)
            dist_child = eg.add_enode("Add", (m1, m2), local_cost=3)
            sub_zz = eg.add_enode("Sub", (vz, vz), local_cost=3)
            sum_child = eg.add_enode("Add", (dist_child, sub_zz), local_cost=3)
            lat_child = eg.add_enode(
                "Add",
                (eg.add_enode("Min", (vz, vw), local_cost=4), eg.add_enode("Max", (vz, vw), local_cost=4)),
                local_cost=3,
            )
            _ = eg.add_enode("Add", (sum_child, lat_child), local_cost=3)

            combined_direct = eg.add_enode("Add", (dist_child, lat_child), local_cost=3)
            root = eg.add_enode("Add", (sub_zz, combined_direct), local_cost=3)
            eg.add_enode("Const", (), payload=999.0 + idx, local_cost=21, target_eclass=root)

            for d_i in range(3 + (idx % 2)):
                dv1 = eg.add_enode("Var", (), payload=f"aux1_{idx}_{d_i}", local_cost=1)
                dv2 = eg.add_enode("Var", (), payload=f"aux2_{idx}_{d_i}", local_cost=1)
                _ = eg.add_enode("Mul", (ck, eg.add_enode("Add", (dv1, dv2), local_cost=3)), local_cost=5)

            schedule = (6, 12, 32, 32, 32, 32)
            r_full = cls.run_expanding_cone_schedule(eg, root, mode="FULL_SCAN", horizon_Caps=schedule)
            r_v36 = cls.run_expanding_cone_schedule(eg, root, mode="V36_PREMATURE_CHILD_COMMIT", horizon_Caps=schedule)
            r_v37 = cls.run_expanding_cone_schedule(eg, root, mode="V37_ROOT_SCOPED", horizon_Caps=schedule)

            full_probes += r_full["total_match_probes"]
            full_dups += r_full["duplicate_cross_round_probes"]
            v36_probes += r_v36["total_match_probes"]
            v37_probes += r_v37["total_match_probes"]
            v37_dups += r_v37["duplicate_cross_round_probes"]

            full_dag_sum += r_full["exact_dag_cost"]
            v36_dag_sum += r_v36["exact_dag_cost"]
            v37_dag_sum += r_v37["exact_dag_cost"]
            tree_dag_sum += r_full["tree_warmstart_dag_cost"]

            if r_v36["exact_dag_cost"] == r_full["exact_dag_cost"]:
                v36_parity += 1
            if r_v37["exact_dag_cost"] == r_full["exact_dag_cost"]:
                v37_parity += 1

        probe_saving_bps = int(round(((full_probes - v37_probes) / float(max(1, full_probes))) * 10000.0))
        return {
            "instances_count": 16,
            "v36_expanding_cone_parity_matches": v36_parity,
            "v37_expanding_cone_parity_matches": v37_parity,
            "v36_starved_instances": 16 - v36_parity,
            "fullscan_total_probes": full_probes,
            "fullscan_duplicate_probes": full_dups,
            "v36_total_probes": v36_probes,
            "v37_total_probes": v37_probes,
            "v37_duplicate_probes": v37_dups,
            "probe_reduction_bps": probe_saving_bps,
            "fullscan_optimal_dag_cost": full_dag_sum,
            "v36_starved_dag_cost": v36_dag_sum,
            "v37_optimal_dag_cost": v37_dag_sum,
            "tree_warmstart_dag_cost": tree_dag_sum,
        }


# ---------------------------------------------------------------------------
# Pillar 4: AST Program-Dependency-Graph (PDG) Vendi Novelty Score (Closes V37-D05)
# ---------------------------------------------------------------------------

def _jacobi_sym_eigs_v37(K: Sequence[Sequence[float]], max_sweeps: int = 35, tol: float = 1e-13) -> Tuple[List[float], float]:
    n = len(K)
    if n == 0:
        return [], 0.0
    A = [[0.5 * (float(K[i][j]) + float(K[j][i])) for j in range(n)] for i in range(n)]

    def _max_off() -> float:
        m = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                if abs(A[i][j]) > m:
                    m = abs(A[i][j])
        return m

    for _ in range(max_sweeps):
        if _max_off() < tol:
            break
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) < tol:
                    continue
                diff = A[q][q] - A[p][p]
                if abs(diff) < 1e-30:
                    t = 1.0 if apq >= 0.0 else -1.0
                else:
                    phi = diff / (2.0 * apq)
                    t = (1.0 / (abs(phi) + math.sqrt(phi * phi + 1.0))) * (1.0 if phi >= 0.0 else -1.0)
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] -= t * apq
                A[q][q] += t * apq
                A[p][q] = A[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = c * A[r][p] - s * A[r][q]
                        arq = s * A[r][p] + c * A[r][q]
                        A[r][p] = A[p][r] = arp
                        A[r][q] = A[q][r] = arq
    return sorted([max(0.0, A[i][i]) for i in range(n)], reverse=True), _max_off()


def _solve_spd_linear_v37(A_in: Sequence[Sequence[float]], b_in: Sequence[float]) -> List[float]:
    m = len(b_in)
    M = [list(map(float, A_in[i])) + [float(b_in[i])] for i in range(m)]
    for col in range(m):
        piv = max(range(col, m), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        diag = M[col][col] if abs(M[col][col]) > 1e-15 else 1e-15
        for j in range(col, m + 1):
            M[col][j] /= diag
        for r in range(m):
            if r != col and abs(M[r][col]) > 0.0:
                fac = M[r][col]
                for j in range(col, m + 1):
                    M[r][j] -= fac * M[col][j]
    return [M[i][m] for i in range(m)]


def compute_schur_sybil_vendi_v37(K: Sequence[Sequence[float]], ridge: float = 1e-9) -> Dict[str, Any]:
    n = len(K)
    eigs, max_off = _jacobi_sym_eigs_v37(K)
    tr = sum(eigs)
    probs = [lam / tr for lam in eigs if tr > 1e-15 and lam > 1e-14]
    vs_05 = (sum(math.sqrt(p) for p in probs)) ** 2 if probs else 1.0
    vs_1 = math.exp(-sum(p * math.log(p) for p in probs)) if probs else 1.0
    frob_sq = sum(float(K[i][j]) ** 2 for i in range(n) for j in range(n))
    vs_2 = float(n * n) / max(1e-12, frob_sq)

    vas2_list: List[float] = []
    schur_list: List[float] = []
    max_offdiag_sim = 0.0
    for i in range(n):
        row_sq = sum(float(K[i][j]) ** 2 for j in range(n))
        sub_frob = max(1e-12, frob_sq - 2.0 * row_sq + float(K[i][i]) ** 2)
        vs2_mi = float((n - 1) * (n - 1)) / sub_frob if n > 1 else 0.0
        vas2_list.append(vs_2 - vs2_mi)
        others = [j for j in range(n) if j != i]
        if not others:
            schur_list.append(1.0)
        else:
            for j in others:
                max_offdiag_sim = max(max_offdiag_sim, abs(float(K[i][j])))
            K_sub = [[float(K[r][c]) + (ridge if r == c else 0.0) for c in others] for r in others]
            k_vec = [float(K[i][j]) for j in others]
            sol = _solve_spd_linear_v37(K_sub, k_vec)
            quad = sum(k_vec[idx] * sol[idx] for idx in range(len(others)))
            schur_list.append(max(0.0, float(K[i][i]) - quad))

    min_vas2 = min(vas2_list) if vas2_list else 0.0
    min_schur = min(schur_list) if schur_list else 1.0
    sybil_detected = (min_schur < 0.05) or (min_vas2 <= 0.0)
    return {
        "vs_0_5": round(vs_05, 6),
        "vs_1": round(vs_1, 6),
        "vs_2": round(vs_2, 6),
        "dual_vendi_min": round(min(vs_05, vs_2), 6),
        "min_vas_2": round(min_vas2, 6),
        "min_schur_residual": round(min_schur, 6),
        "max_offdiag_similarity": round(max_offdiag_sim, 6),
        "max_jacobi_off_diag": max_off,
        "sybil_detected": sybil_detected,
    }


OPERATOR_AST_CORPUS_16_V37: Tuple[Tuple[str, str], ...] = (
    ("OP01_TVPI_WEIGHTED_MARGIN", "def f(a, b):\n    m = a - 2.0 * b\n    return 1.0 / m"),
    ("OP02_FOURIER_MOTZKIN_ELIM", "def f(a1, b1, c1, b2, d2, c2):\n    lhs = b2 * a1 + b1 * d2\n    rhs = b2 * c1 + b1 * c2\n    return rhs - lhs"),
    ("OP03_OPEN_ENDPOINT_GUARD", "def f(x, fl):\n    return (1.0 / x) if x > 0.0 else fl"),
    ("OP04_MONNIAUX_EVEN_SQUARE", "def f(u, v):\n    s = u * u + 1.0\n    return v / s"),
    ("OP05_VERON_BFT_QUORUM", "def f(n, flt):\n    q = n - 3 * flt\n    return (2 * flt + 1) // q if q >= 1 else 0"),
    ("OP06_ALPESS_ARBITRAGE_RAD", "def f(tb, dk):\n    rad = 5.0 * tb - 4.0 * dk\n    return math.sqrt(rad)"),
    ("OP07_TANH_LOGISTIC_SURGE", "def f(d, d0):\n    z = (d - d0) / 12.0\n    return 0.5 * (1.0 + math.tanh(z))"),
    ("OP08_MODULAR_LATTICE_CLAMP", "def f(lo, hi, q):\n    return max(lo, min(hi, q))"),
    ("OP09_EUCLIDEAN_HYPOT_NORM", "def f(dx, dy):\n    h = math.hypot(dx, dy)\n    return abs(dx) / (1.0 + h)"),
    ("OP10_PADE_RATIONAL_APPROX", "def f(x):\n    x2 = x * x\n    num = x * (27.0 + x2)\n    den = 27.0 + 9.0 * x2\n    return num / den"),
    ("OP11_BOOLEAN_XOR_PARITY", "def f(a, b, c):\n    p = (a ^ b) ^ c\n    return p & 1"),
    ("OP12_AFFINE_CONVEX_BLEND", "def f(u, v, w, t):\n    return (1.0 - t) * u + t * (0.6 * v + 0.4 * w)"),
    ("OP13_SYMMETRIC_DIFF_CANCEL", "def f(a, b):\n    d = abs(a - b) - abs(b - a)\n    return d"),
    ("OP14_DISCRETE_SUPERMOD_QUAD", "def f(u1, u2, u3):\n    q1 = u1 // 7\n    q2 = u2 // 6\n    return 4200 + 180 * q1 + 190 * q2 + 2 * q1 * q2 + u3"),
    ("OP15_HARMONIC_LOAD_DAMP", "def f(w, k, urg):\n    wn = w / 24000.0\n    return (urg * wn) / (1.0 + k)"),
    ("OP16_DEAD_BRANCH_TERNARY", "def f(d, dk, rf, cc):\n    return rf if d < dk else min(cc, rf + 1.2 * (d - dk))"),
)


class AstPdgVendiNoveltyDetectorV37:
    DIM = 96

    @classmethod
    def canonical_pdg_tokens(cls, py_src: str) -> List[str]:
        mod = ast.parse(py_src)
        fn = next(n for n in mod.body if isinstance(n, ast.FunctionDef))
        assigns: List[Tuple[str, ast.AST]] = []
        ret_exprs: List[ast.AST] = []
        for st in fn.body:
            if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                assigns.append((st.targets[0].id, st.value))
            elif isinstance(st, ast.Return) and st.value is not None:
                ret_exprs.append(st.value)

        def _used_names(nd: ast.AST) -> Set[str]:
            return {x.id for x in ast.walk(nd) if isinstance(x, ast.Name)}

        live_vars: Set[str] = set()
        for rx in ret_exprs:
            live_vars |= _used_names(rx)
        live_assigns: List[Tuple[str, ast.AST]] = []
        for lhs, rhs in reversed(assigns):
            if lhs in live_vars:
                live_assigns.append((lhs, rhs))
                live_vars |= _used_names(rhs)
        live_assigns.reverse()

        param_rank: Dict[str, str] = {a.arg: f"P{idx}" for idx, a in enumerate(fn.args.args)}
        def_expr_canon: Dict[str, str] = {}
        tokens: List[str] = []

        def _canon_expr(nd: ast.AST, ctrl_depth: int) -> str:
            if isinstance(nd, ast.Constant):
                if isinstance(nd.value, (int, float)) and not isinstance(nd.value, bool):
                    fv = float(nd.value)
                    bucket = "ZERO" if fv == 0.0 else ("ONE" if fv == 1.0 else ("SMALL" if abs(fv) <= 10.0 else "LARGE"))
                    tokens.append(f"CONST:{bucket}@D{ctrl_depth}")
                    return f"K({bucket})"
                return f"B({nd.value!r})"
            if isinstance(nd, ast.Name):
                if nd.id in def_expr_canon:
                    tokens.append(f"PDG_DEFUSE:{def_expr_canon[nd.id][:24]}@D{ctrl_depth}")
                    return def_expr_canon[nd.id]
                p_tag = param_rank.get(nd.id, "P_EXT")
                tokens.append(f"PARAM_USE:{p_tag}@D{ctrl_depth}")
                return p_tag
            if isinstance(nd, ast.UnaryOp):
                sub = _canon_expr(nd.operand, ctrl_depth)
                op_nm = type(nd.op).__name__
                tokens.append(f"UNARY:{op_nm}({sub[:16]})@D{ctrl_depth}")
                return f"{op_nm}({sub})"
            if isinstance(nd, ast.BinOp):
                l_c = _canon_expr(nd.left, ctrl_depth)
                r_c = _canon_expr(nd.right, ctrl_depth)
                op_nm = type(nd.op).__name__
                if isinstance(nd.op, (ast.Add, ast.Mult, ast.BitXor, ast.BitAnd, ast.BitOr)):
                    a_s, b_s = sorted((l_c, r_c))
                    sig = f"{op_nm}({a_s},{b_s})"
                else:
                    sig = f"{op_nm}({l_c},{r_c})"
                tokens.append(f"BINOP:{op_nm}@D{ctrl_depth}")
                tokens.append(f"MOTIF:{sig[:36]}")
                return sig
            if isinstance(nd, ast.Compare) and len(nd.ops) == 1:
                l_c = _canon_expr(nd.left, ctrl_depth)
                r_c = _canon_expr(nd.comparators[0], ctrl_depth)
                op_nm = type(nd.ops[0]).__name__
                if isinstance(nd.ops[0], ast.Gt):
                    op_nm, l_c, r_c = "Lt", r_c, l_c
                elif isinstance(nd.ops[0], ast.GtE):
                    op_nm, l_c, r_c = "LtE", r_c, l_c
                tokens.append(f"CMP:{op_nm}@D{ctrl_depth}")
                return f"Cmp:{op_nm}({l_c},{r_c})"
            if isinstance(nd, ast.IfExp):
                c_c = _canon_expr(nd.test, ctrl_depth)
                t_c = _canon_expr(nd.body, ctrl_depth + 1)
                f_c = _canon_expr(nd.orelse, ctrl_depth + 1)
                tokens.append(f"CTRL_IFEXP@D{ctrl_depth}:{c_c[:20]}")
                return f"If({c_c},{t_c},{f_c})"
            if isinstance(nd, ast.Call):
                arg_cs = [_canon_expr(a, ctrl_depth) for a in nd.args]
                if isinstance(nd.func, ast.Name):
                    fn_nm = nd.func.id
                elif isinstance(nd.func, ast.Attribute):
                    fn_nm = f"attr:{nd.func.attr}"
                else:
                    fn_nm = "call"
                if fn_nm in ("min", "max", "attr:hypot"):
                    arg_cs = sorted(arg_cs)
                sig = f"Call:{fn_nm}({','.join(arg_cs)})"
                tokens.append(f"CALL:{fn_nm}@D{ctrl_depth}")
                tokens.append(f"CALL_MOTIF:{sig[:36]}")
                return sig
            return type(nd).__name__

        for lhs, rhs in live_assigns:
            def_expr_canon[lhs] = _canon_expr(rhs, 0)
        for rx in ret_exprs:
            final_sig = _canon_expr(rx, 0)
            tokens.append(f"RET_ROOT:{final_sig[:48]}")
        return tokens

    @classmethod
    def embed_ast(cls, py_src: str) -> List[float]:
        toks = cls.canonical_pdg_tokens(py_src)
        vec = [0.0] * cls.DIM
        counts: Dict[str, int] = {}
        for t in toks:
            counts[t] = counts.get(t, 0) + 1
        for tok, cnt in counts.items():
            w = 1.0 + math.log1p(float(cnt))
            digest = hashlib.blake2b(tok.encode("utf-8"), digest_size=16).digest()
            h1 = int.from_bytes(digest[:8], "little")
            h2 = int.from_bytes(digest[8:], "little")
            idx1 = h1 % cls.DIM
            idx2 = h2 % cls.DIM
            sgn1 = 1.0 if ((h1 >> 63) & 1) == 0 else -1.0
            sgn2 = 1.0 if ((h2 >> 63) & 1) == 0 else -1.0
            vec[idx1] += sgn1 * w
            vec[idx2] += 0.5 * sgn2 * w
        nrm = math.sqrt(sum(x * x for x in vec))
        if nrm < 1e-12:
            vec[0] = 1.0
            return vec
        return [x / nrm for x in vec]

    @staticmethod
    def build_psd_gram_from_embeddings(vecs: Sequence[Sequence[float]]) -> List[List[float]]:
        n = len(vecs)
        dim = len(vecs[0]) if n > 0 else 0
        K = [[0.0] * n for _ in range(n)]
        for i in range(n):
            K[i][i] = 1.0
            for j in range(i + 1, n):
                dot = sum(vecs[i][d] * vecs[j][d] for d in range(dim))
                K[i][j] = K[j][i] = dot * dot
        return K

    @classmethod
    def compute_vendi_novelty_score(
        cls,
        reference_vecs: Sequence[Sequence[float]],
        candidate_py_src: str,
    ) -> Dict[str, Any]:
        cand_v = cls.embed_ast(candidate_py_src)
        K_base = cls.build_psd_gram_from_embeddings(reference_vecs)
        base_vendi = compute_schur_sybil_vendi_v37(K_base)

        aug_vecs = list(reference_vecs) + [cand_v]
        K_aug = cls.build_psd_gram_from_embeddings(aug_vecs)
        aug_vendi = compute_schur_sybil_vendi_v37(K_aug)

        dim = len(cand_v)
        max_sim = max((sum(cand_v[d] * rv[d] for d in range(dim)) ** 2) for rv in reference_vecs) if reference_vecs else 0.0
        vns_1 = aug_vendi["vs_1"] - base_vendi["vs_1"]
        vns_2 = aug_vendi["vs_2"] - base_vendi["vs_2"]
        is_novel = (vns_1 >= 0.20) and (max_sim < 0.85)
        return {
            "vns_order_1": round(vns_1, 6),
            "vns_order_2": round(vns_2, 6),
            "max_reference_similarity": round(max_sim, 6),
            "augmented_vs_1": aug_vendi["vs_1"],
            "augmented_vs_2": aug_vendi["vs_2"],
            "novel_operator_accepted": is_novel,
        }

    @classmethod
    def run_16_operator_corpus_and_vns_benchmark(cls) -> Dict[str, Any]:
        op_names = [nm for nm, _ in OPERATOR_AST_CORPUS_16_V37]
        ref_vecs = [cls.embed_ast(src) for _, src in OPERATOR_AST_CORPUS_16_V37]
        K16 = cls.build_psd_gram_from_embeddings(ref_vecs)
        vendi16 = compute_schur_sybil_vendi_v37(K16)

        clone_candidates = [
            "def g_clone1(alpha, beta):\n    dead_z = 999.0 * alpha\n    diff_m = alpha - 2.0 * beta\n    return 1.0 / diff_m",
            "def g_clone2(p, q):\n    unused = p + q\n    s = 1.0 + p * p\n    return q / s",
            "def g_clone3(val_x, floor_v):\n    return (1.0 / val_x) if 0.0 < val_x else floor_v",
            "def g_clone4(lo_b, hi_b, raw):\n    return max(lo_b, min(raw, hi_b))",
            "def g_clone5(tb_u, dk_u):\n    junk = tb_u * 42.0\n    r = 5.0 * tb_u - 4.0 * dk_u\n    return math.sqrt(r)",
            "def g_clone6(x_in):\n    sq = x_in * x_in\n    return (x_in * (sq + 27.0)) / (9.0 * sq + 27.0)",
            "def g_clone7(b1, b2, b3):\n    return ((b2 ^ b1) ^ b3) & 1",
            "def g_clone8(dx0, dy0):\n    hp = math.hypot(dy0, dx0)\n    return abs(dx0) / (hp + 1.0)",
        ]
        novel_candidates = [
            "def n_op1_horner_cubic(x, c0, c1, c2, c3):\n    return c0 + x * (c1 + x * (c2 + x * c3))",
            "def n_op2_softsign_damped(x, scale):\n    return (scale * x) / (1.0 + abs(x))",
            "def n_op3_nested_piecewise_tier(d, t1, t2, r1, r2):\n    return r1 * d if d <= t1 else (r1 * t1 + r2 * (d - t1) if d <= t2 else r2 * d)",
            "def n_op4_bitmask_pop_parity(m, k):\n    s1 = (m >> 1) ^ (m << 2)\n    return (s1 | k) - (s1 & k)",
            "def n_op5_cauchy_lorentz_kernel(u, v, gamma):\n    diff = u - v\n    return (gamma * gamma) / (diff * diff + gamma * gamma)",
            "def n_op6_heron_one_step_sqrt(s, g):\n    return 0.5 * (g + s / (1.0 + abs(g)))",
            "def n_op7_double_hinge_corridor(x, a, b, slope):\n    low = max(0.0, a - x)\n    high = max(0.0, x - b)\n    return slope * (low + high)",
            "def n_op8_log_odds_barycenter(p1, p2, w):\n    num = w * p1 * p2\n    den = 1.0 + p1 * p1 + p2 * p2\n    return math.tanh(num / den)",
        ]

        clone_scores = [cls.compute_vendi_novelty_score(ref_vecs, c) for c in clone_candidates]
        novel_scores = [cls.compute_vendi_novelty_score(ref_vecs, c) for c in novel_candidates]
        clones_rejected = sum(1 for s in clone_scores if not s["novel_operator_accepted"])
        novels_accepted = sum(1 for s in novel_scores if s["novel_operator_accepted"])
        max_clone_vns1 = max(s["vns_order_1"] for s in clone_scores)
        min_novel_vns1 = min(s["vns_order_1"] for s in novel_scores)
        auroc_pairs = sum(
            1 if nv["vns_order_1"] > cl["vns_order_1"] else (0.5 if nv["vns_order_1"] == cl["vns_order_1"] else 0)
            for nv in novel_scores
            for cl in clone_scores
        ) / float(len(novel_scores) * len(clone_scores))

        return {
            "operator_names": op_names,
            "gram_16": K16,
            "corpus_16_vendi": vendi16,
            "clones_tested": len(clone_candidates),
            "clones_rejected": clones_rejected,
            "novels_tested": len(novel_candidates),
            "novels_accepted": novels_accepted,
            "max_clone_vns_1": round(max_clone_vns1, 6),
            "min_novel_vns_1": round(min_novel_vns1, 6),
            "vns_auroc": round(auroc_pairs, 6),
        }
