#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
from __future__ import annotations

"""Root-Scoped Semi-Naive Expanding-Cone EqSat & AST-PDG Vendi Novelty Score (v3.7.0)."""
import ast
from dataclasses import dataclass
import math
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple


@dataclass(frozen=True)
class RootScopedENodeV37:
    op: str
    children: Tuple[int, ...]
    payload: Any = None
    local_cost: int = 1


class RootScopedCongruenceEGraphV37:
    """E-graph with root-scoped semi-naive frontier tracking (closes V37-D03 child starvation)."""

    OP_COST: Dict[str, int] = {
        "Var": 1, "Const": 1, "Neg": 2, "Abs": 2, "Add": 3, "Sub": 3, "Mul": 5,
        "Div": 6, "Min": 4, "Max": 4, "Tanh": 9, "Hypot": 8, "Sqrt": 7, "ScaleL": 2, "ScaleR": 2,
    }

    def __init__(self) -> None:
        self.parent: Dict[int, int] = {}
        self.eclasses: Dict[int, List[RootScopedENodeV37]] = {}
        self.memo: Dict[Tuple[str, Tuple[int, ...], Any], int] = {}
        self._next_id = 0
        self.root_old_keys: Dict[int, Set[Tuple[str, Tuple[int, ...], Any]]] = {}
        self.join_site_seen: Dict[Tuple[Any, ...], Set[Tuple[str, Tuple[int, ...], Any]]] = {}

    def clone(self) -> "RootScopedCongruenceEGraphV37":
        cp = RootScopedCongruenceEGraphV37()
        cp.parent = dict(self.parent)
        cp.eclasses = {k: list(v) for k, v in self.eclasses.items()}
        cp.memo = dict(self.memo)
        cp._next_id = self._next_id
        cp.root_old_keys = {k: set(v) for k, v in self.root_old_keys.items()}
        cp.join_site_seen = {k: set(v) for k, v in self.join_site_seen.items()}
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

    def add_enode(self, op: str, children: Sequence[int] = (), *, payload: Any = None, local_cost: Optional[int] = None, target_eclass: Optional[int] = None) -> int:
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
        if rb in self.root_old_keys:
            self.root_old_keys.setdefault(ra, set()).update(self.root_old_keys.pop(rb))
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
        new_root_old: Dict[int, Set[Tuple[str, Tuple[int, ...], Any]]] = {}
        for r_id, kset in self.root_old_keys.items():
            rc = self.find(r_id)
            if rc in self.eclasses:
                dst = new_root_old.setdefault(rc, set())
                for op_nm, ch_t, pay in kset:
                    dst.add((op_nm, tuple(self.find(c) for c in ch_t), pay))
        self.root_old_keys = new_root_old
        return congruence_merges

    def live_stats(self) -> Tuple[int, int]:
        roots = [eid for eid in self.eclasses if self.find(eid) == eid]
        return len(roots), sum(len(self.eclasses[r]) for r in roots)


class RootScopedSemiNaiveSaturatorV37:
    """Root-scoped semi-naive equality saturator with expanding-cone completeness (arXiv:2606.10644, arXiv:2304.04332)."""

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
    def verify_founded_acyclic_choice(cls, eg: RootScopedCongruenceEGraphV37, root_eid: int, choice: Mapping[int, RootScopedENodeV37]) -> Tuple[bool, Set[int], Dict[int, int]]:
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
    def compute_depth_cone(cls, eg: RootScopedCongruenceEGraphV37, root_eid: int, max_depth: int) -> List[int]:
        r0 = eg.find(root_eid)
        dist: Dict[int, int] = {r0: 0}
        queue, idx = [r0], 0
        while idx < len(queue):
            u = queue[idx]
            idx += 1
            d_u = dist[u]
            if d_u >= max_depth:
                continue
            for nd in eg.eclasses.get(u, ()):
                if u not in nd.children:
                    for ch in nd.children:
                        c_can = eg.find(ch)
                        if c_can not in dist:
                            dist[c_can] = d_u + 1
                            queue.append(c_can)
        return sorted(dist.keys())

    @classmethod
    def _step_saturation(cls, eg: RootScopedCongruenceEGraphV37, active_classes: Sequence[int], *, mode: str, seen_history: Set[Tuple[Any, ...]]) -> Tuple[int, int, int]:
        merges = evals = dups = 0
        z_eid: Optional[int] = None

        def _zero() -> int:
            nonlocal z_eid
            if z_eid is None:
                z_eid = eg.add_enode("Const", (), payload=0.0)
            return eg.find(z_eid)

        def _probe(sig: Tuple[Any, ...]) -> bool:
            nonlocal evals, dups
            evals += 1
            if sig in seen_history:
                dups += 1
                return False
            seen_history.add(sig)
            return True

        active_roots = [eg.find(cid) for cid in dict.fromkeys(active_classes)]
        pending_ops: List[Tuple[str, Any]] = []
        if mode == "fullscan":
            for rc in active_roots:
                for nd in list(eg.eclasses.get(rc, ())):
                    ch = tuple(eg.find(c) for c in nd.children)
                    if nd.op in ("Add", "Mul", "Min", "Max") and len(ch) == 2 and ch[0] != ch[1]:
                        _probe(("comm", rc, nd.op, ch))
                        pending_ops.append(("comm", (rc, nd.op, ch[1], ch[0], nd.local_cost)))
                    if nd.op == "Sub" and len(ch) == 2:
                        _probe(("sub_norm", rc, ch))
                        pending_ops.append(("sub_norm", (rc, ch[0], ch[1])))
                    if nd.op == "Neg" and len(ch) == 1:
                        for nc in list(eg.eclasses.get(ch[0], ())):
                            _probe(("neg_child", rc, ch[0], eg.node_key(nc)))
                            pending_ops.append(("neg_child", (rc, nc)))
                    if nd.op == "Add" and len(ch) == 2:
                        c0_all, c1_all = list(eg.eclasses.get(ch[0], ())), list(eg.eclasses.get(ch[1], ()))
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
        elif mode == "v36_buggy_child_commit":
            old_map: Dict[int, List[RootScopedENodeV37]] = {}
            delta_map: Dict[int, List[RootScopedENodeV37]] = {}
            needed: Set[int] = set(active_roots)
            for rc in active_roots:
                for nd in eg.eclasses.get(rc, ()):
                    for c in nd.children:
                        needed.add(eg.find(c))
            for cid in needed:
                seen_old = eg.root_old_keys.get(cid, set())
                old_map[cid], delta_map[cid] = [], []
                for nd in eg.eclasses.get(cid, ()):
                    (old_map[cid] if eg.node_key(nd) in seen_old else delta_map[cid]).append(nd)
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
                for nd in old_map.get(rc, []):
                    ch = tuple(eg.find(c) for c in nd.children)
                    if nd.op == "Add" and len(ch) == 2:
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
            for cid in sorted(needed):
                s = eg.root_old_keys.setdefault(cid, set())
                for nd in eg.eclasses.get(cid, ()):
                    s.add(eg.node_key(nd))
        else:
            for rc in active_roots:
                seen_root = eg.root_old_keys.setdefault(rc, set())
                for nd in list(eg.eclasses.get(rc, ())):
                    nk = eg.node_key(nd)
                    ch = nk[1]
                    if nk not in seen_root:
                        seen_root.add(nk)
                        if nd.op in ("Add", "Mul", "Min", "Max") and len(ch) == 2 and ch[0] != ch[1]:
                            _probe(("comm", rc, nd.op, ch))
                            pending_ops.append(("comm", (rc, nd.op, ch[1], ch[0], nd.local_cost)))
                        if nd.op == "Sub" and len(ch) == 2:
                            _probe(("sub_norm", rc, ch))
                            pending_ops.append(("sub_norm", (rc, ch[0], ch[1])))
                    if nd.op == "Neg" and len(ch) == 1:
                        seen_c0 = eg.join_site_seen.setdefault(("neg", rc, ch[0]), set())
                        for nc in list(eg.eclasses.get(ch[0], ())):
                            nck = eg.node_key(nc)
                            if nck not in seen_c0:
                                seen_c0.add(nck)
                                _probe(("neg_child", rc, ch[0], nck))
                                pending_ops.append(("neg_child", (rc, nc)))
                    if nd.op == "Add" and len(ch) == 2:
                        seen_l = eg.join_site_seen.setdefault(("add_l", rc, ch), set())
                        seen_r = eg.join_site_seen.setdefault(("add_r", rc, ch), set())
                        c0_nodes, c1_nodes = list(eg.eclasses.get(ch[0], ())), list(eg.eclasses.get(ch[1], ()))
                        l_old_nds = [x for x in c0_nodes if eg.node_key(x) in seen_l]
                        l_del_nds = [x for x in c0_nodes if eg.node_key(x) not in seen_l]
                        r_old_nds = [x for x in c1_nodes if eg.node_key(x) in seen_r]
                        r_del_nds = [x for x in c1_nodes if eg.node_key(x) not in seen_r]
                        for lc in l_del_nds:
                            lk = eg.node_key(lc)
                            seen_l.add(lk)
                            _probe(("add_l", rc, ch, lk))
                            pending_ops.append(("add_l", (rc, ch, lc)))
                        for rc_nd in r_del_nds:
                            rk = eg.node_key(rc_nd)
                            seen_r.add(rk)
                            _probe(("add_r", rc, ch, rk))
                            pending_ops.append(("add_r", (rc, ch, rc_nd)))
                        for lc in l_del_nds:
                            lk = eg.node_key(lc)
                            for rc_nd in r_old_nds + r_del_nds:
                                _probe(("add_join", rc, ch, lk, eg.node_key(rc_nd)))
                                pending_ops.append(("add_join", (rc, lc, rc_nd)))
                        for lc in l_old_nds:
                            lk = eg.node_key(lc)
                            for rc_nd in r_del_nds:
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
    def saturate_expanding_cone(cls, eg_in: RootScopedCongruenceEGraphV37, root_eid: int, *, mode: str, depth_schedule: Sequence[int] = (2, 3, 6, 6, 6, 6)) -> Dict[str, Any]:
        eg = eg_in.clone()
        total_evals = duplicate_evals = 0
        seen_history: Set[Tuple[Any, ...]] = set()
        for d_cap in depth_schedule:
            cone = cls.compute_depth_cone(eg, root_eid, d_cap)
            _, ev, dp = cls._step_saturation(eg, cone, mode=mode, seen_history=seen_history)
            total_evals += ev
            duplicate_evals += dp
        ex = cls.extract_founded_exact_dag(eg, root_eid)
        n_cls, n_nodes = eg.live_stats()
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
        v36_matches = v36_starved = v37_matches = 0
        full_dag_cost = v36_dag_cost = v37_dag_cost = 0
        for idx in range(16):
            eg = RootScopedCongruenceEGraphV37()
            vx = eg.add_enode("Var", (), payload="d_km", local_cost=1)
            vy = eg.add_enode("Var", (), payload="load_ratio", local_cost=1)
            vz = eg.add_enode("Var", (), payload="urgency", local_cost=1)
            vw = eg.add_enode("Var", (), payload="volatility", local_cost=1)
            c_k = eg.add_enode("Const", (), payload=float(idx + 2), local_cost=1)
            self_cancel = eg.add_enode("Sub", (vz, vz), local_cost=3)
            m1 = eg.add_enode("Mul", (c_k, vx), local_cost=5)
            m2 = eg.add_enode("Mul", (c_k, vy), local_cost=5)
            dist_sum = eg.add_enode("Add", (m1, m2), local_cost=3)
            inner_sum = eg.add_enode("Add", (dist_sum, self_cancel), local_cost=3)
            br_l = eg.add_enode("ScaleL", (inner_sum,), local_cost=2)
            br_r = eg.add_enode("ScaleR", (inner_sum,), local_cost=2)
            lat_pair = eg.add_enode("Add", (eg.add_enode("Min", (vz, vw), local_cost=4), eg.add_enode("Max", (vz, vw), local_cost=4)), local_cost=3)
            root_core = eg.add_enode("Add", (br_l, br_r), local_cost=3)
            root_full = eg.add_enode("Add", (root_core, lat_pair), local_cost=3)
            for d_i in range(3):
                dv1 = eg.add_enode("Var", (), payload=f"aux_a_{idx}_{d_i}", local_cost=1)
                dv2 = eg.add_enode("Var", (), payload=f"aux_b_{idx}_{d_i}", local_cost=1)
                _ = eg.add_enode("Mul", (c_k, eg.add_enode("Add", (dv1, dv2), local_cost=3)), local_cost=5)
            schedule = (2, 3, 6, 6, 6, 6)
            r_full = cls.saturate_expanding_cone(eg, root_full, mode="fullscan", depth_schedule=schedule)
            r_v36 = cls.saturate_expanding_cone(eg, root_full, mode="v36_buggy_child_commit", depth_schedule=schedule)
            r_v37 = cls.saturate_expanding_cone(eg, root_full, mode="v37_root_scoped", depth_schedule=schedule)
            full_probes += r_full["total_match_probes"]
            full_dups += r_full["duplicate_cross_round_probes"]
            v36_probes += r_v36["total_match_probes"]
            v37_probes += r_v37["total_match_probes"]
            v37_dups += r_v37["duplicate_cross_round_probes"]
            full_dag_cost += r_full["exact_dag_cost"]
            v36_dag_cost += r_v36["exact_dag_cost"]
            v37_dag_cost += r_v37["exact_dag_cost"]
            if r_v36["exact_dag_cost"] == r_full["exact_dag_cost"]:
                v36_matches += 1
            else:
                v36_starved += 1
            if r_v37["exact_dag_cost"] == r_full["exact_dag_cost"]:
                v37_matches += 1
        probe_saving_bps = int(round(((full_probes - v37_probes) / float(max(1, full_probes))) * 10000.0))
        return {
            "instances_count": 16,
            "v36_expanding_cone_parity_matches": v36_matches,
            "v36_starved_instances": v36_starved,
            "v37_expanding_cone_parity_matches": v37_matches,
            "fullscan_total_probes": full_probes,
            "fullscan_duplicate_probes": full_dups,
            "v36_total_probes": v36_probes,
            "v37_total_probes": v37_probes,
            "v37_duplicate_probes": v37_dups,
            "probe_reduction_bps": probe_saving_bps,
            "fullscan_optimal_dag_cost": full_dag_cost,
            "v36_starved_dag_cost": v36_dag_cost,
            "v37_optimal_dag_cost": v37_dag_cost,
        }


def _jacobi_eigensystem_v37(K: Sequence[Sequence[float]], max_sweeps: int = 35, tol: float = 1e-13) -> Tuple[List[float], List[List[float]], float]:
    n = len(K)
    if n == 0:
        return [], [], 0.0
    A = [[0.5 * (float(K[i][j]) + float(K[j][i])) for j in range(n)] for i in range(n)]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]

    def _mo() -> float:
        m = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                if abs(A[i][j]) > m:
                    m = abs(A[i][j])
        return m

    for _ in range(max_sweeps):
        if _mo() < tol:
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
                    vrp = c * V[r][p] - s * V[r][q]
                    vrq = s * V[r][p] + c * V[r][q]
                    V[r][p], V[r][q] = vrp, vrq
    order = sorted(range(n), key=lambda idx: A[idx][idx], reverse=True)
    eigs = [max(0.0, A[idx][idx]) for idx in order]
    vecs = [[V[r][idx] for idx in order] for r in range(n)]
    return eigs, vecs, _mo()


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


def compute_isospec_projector_commutator_v37(K_a: Sequence[Sequence[float]], K_b: Sequence[Sequence[float]], top_k: int = 4) -> float:
    n = len(K_a)
    if n == 0 or len(K_b) != n:
        return 0.0
    k = max(1, min(top_k, n))
    _, va, _ = _jacobi_eigensystem_v37(K_a)
    _, vb, _ = _jacobi_eigensystem_v37(K_b)
    P_a = [[sum(va[i][r] * va[j][r] for r in range(k)) for j in range(n)] for i in range(n)]
    P_b = [[sum(vb[i][r] * vb[j][r] for r in range(k)) for j in range(n)] for i in range(n)]
    frob_sq = 0.0
    for i in range(n):
        for j in range(n):
            ab_ij = sum(P_a[i][t] * P_b[t][j] for t in range(n))
            ba_ij = sum(P_b[i][t] * P_a[t][j] for t in range(n))
            diff = ab_ij - ba_ij
            frob_sq += diff * diff
    return round(math.sqrt(frob_sq) / math.sqrt(2.0 * float(k)), 6)


def gamma_xcc_kemeny_rank_v37(ballots: Sequence[Sequence[str]], certified_items: Optional[Set[str]] = None) -> List[str]:
    if not ballots:
        return []
    items = sorted({it for b in ballots for it in b})
    pos_maps = [{it: idx for idx, it in enumerate(b)} for b in ballots]
    cert = certified_items if certified_items is not None else set(items)
    scores: Dict[str, int] = {it: 0 for it in items}
    for i, a in enumerate(items):
        for b in items[i + 1 :]:
            wins_a = sum(1 for pm in pos_maps if pm.get(a, 10**6) < pm.get(b, 10**6))
            wins_b = sum(1 for pm in pos_maps if pm.get(b, 10**6) < pm.get(a, 10**6))
            if wins_a > wins_b:
                scores[a] += 2
            elif wins_b > wins_a:
                scores[b] += 2
            else:
                scores[a] += 1
                scores[b] += 1
    return sorted(items, key=lambda x: (0 if x in cert else 1, -scores[x], x))


def compute_schur_sybil_vendi_v37(K: Sequence[Sequence[float]], ridge: float = 1e-9) -> Dict[str, Any]:
    n = len(K)
    eigs, _, max_off = _jacobi_eigensystem_v37(K)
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
                if abs(float(K[i][j])) > max_offdiag_sim:
                    max_offdiag_sim = abs(float(K[i][j]))
            K_sub = [[float(K[r][c]) + (ridge if r == c else 0.0) for c in others] for r in others]
            k_vec = [float(K[i][j]) for j in others]
            sol = _solve_spd_linear_v37(K_sub, k_vec)
            quad = sum(k_vec[idx] * sol[idx] for idx in range(len(others)))
            schur_list.append(max(0.0, float(K[i][i]) - quad))
    min_vas2 = min(vas2_list) if vas2_list else 0.0
    min_schur = min(schur_list) if schur_list else 1.0
    sybil_detected = (min_schur < 0.05) or (min_vas2 <= 0.0)
    K_perm = [[K[(i + 1) % n][(j + 1) % n] for j in range(n)] for i in range(n)] if n >= 2 else [list(r) for r in K]
    isospec_perm_ratio = compute_isospec_projector_commutator_v37(K, K_perm, top_k=min(4, max(1, n // 2)))
    return {
        "vs_0_5": round(vs_05, 6),
        "vs_1": round(vs_1, 6),
        "vs_2": round(vs_2, 6),
        "dual_vendi_min": round(min(vs_05, vs_2), 6),
        "min_vas_2": round(min_vas2, 6),
        "min_schur_residual": round(min_schur, 6),
        "max_offdiag_similarity": round(max_offdiag_sim, 6),
        "normalized_isospec_perm_ratio": isospec_perm_ratio,
        "max_jacobi_off_diag": max_off,
        "sybil_detected": sybil_detected,
    }


OPERATOR_AST_CORPUS_16_V37: Tuple[Tuple[str, str], ...] = (
    ("op01_tvpi_fourier_motzkin", "def op01(a1, b1, c1, b2, d2, c2):\n    lhs_x = b2 * a1\n    lhs_z = b1 * d2\n    rhs = b2 * c1 + b1 * c2\n    return (lhs_x, lhs_z, rhs)\n"),
    ("op02_open_endpoint_excludes_zero", "def op02(lo, hi, lo_strict, hi_strict):\n    if lo > 0 or (lo == 0 and lo_strict):\n        return True\n    return hi < 0 or (hi == 0 and hi_strict)\n"),
    ("op03_seminaive_delta_card", "def op03(l_old, d_l, r_old, d_r):\n    r_tot = r_old + d_r\n    return d_l * r_tot + l_old * d_r\n"),
    ("op04_veron_continuous_hinge", "def op04(d_km, d0, base_usd, rate_usd):\n    excess = d_km - d0 if d_km > d0 else 0.0\n    return base_usd + rate_usd * excess\n"),
    ("op05_bft_trimmed_mean", "def op05(vals, f_cut):\n    ordered = sorted(vals)\n    core = ordered[f_cut : len(ordered) - f_cut]\n    return sum(core) / len(core)\n"),
    ("op06_monniaux_square_damping", "def op06(load_ratio, volatility):\n    denom = 1.0 + volatility * volatility\n    return load_ratio / denom\n"),
    ("op07_kleene_corridor_clamp", "def op07(rf, cc, candidate, is_valid):\n    if not is_valid:\n        return rf\n    return max(rf, min(cc, candidate))\n"),
    ("op08_rfc6962_leaf_domain", "def op08(payload_bytes, h_fn):\n    tagged = b'\\x00' + payload_bytes\n    return h_fn(tagged)\n"),
    ("op09_jacobi_rotation_tangent", "def op09(app, aqq, apq):\n    phi = (aqq - app) / (2.0 * apq)\n    sgn = 1.0 if phi >= 0.0 else -1.0\n    return sgn / (abs(phi) + (phi * phi + 1.0) ** 0.5)\n"),
    ("op10_vendi_q2_frobenius", "def op10(n_items, frob_sq):\n    num = float(n_items * n_items)\n    return num / max(1e-12, frob_sq)\n"),
    ("op11_octagon_unary_tighten", "def op11(dbm_ii_bar, dbm_bar_jj):\n    sum_bounds = dbm_ii_bar + dbm_bar_jj\n    return sum_bounds // 2\n"),
    ("op12_supermodular_quad_gate", "def op12(u1, u2, u3):\n    lin = 180 * u1 + 190 * u2 + 200 * u3\n    cross = 2 * (u1 * u2 + u1 * u3 + u2 * u3)\n    return 4200 + lin + cross\n"),
    ("op13_ewma_hazard_tracker", "def op13(prev_rate, obs, alpha):\n    keep = (1.0 - alpha) * prev_rate\n    return keep + alpha * obs\n"),
    ("op14_wilson_lower_bound", "def op14(wins, total, z_val):\n    phat = wins / total\n    z2 = z_val * z_val\n    return (phat + z2 / (2.0 * total)) / (1.0 + z2 / total)\n"),
    ("op15_gcra_tat_step", "def op15(tat_prev, now_ts, emission_interval, burst_tol):\n    base = tat_prev if tat_prev > now_ts else now_ts\n    ok = (base - now_ts) <= burst_tol\n    return (ok, base + emission_interval if ok else tat_prev)\n"),
    ("op16_manhattan_hypot_upper", "def op16(dx, dy):\n    ax = -dx if dx < 0 else dx\n    ay = -dy if dy < 0 else dy\n    return ax + ay\n"),
)


class AstPdgVendiNoveltyDetectorV37:
    """Live-slice De Bruijn AST Program-Dependency-Graph (PDG) Vendi Novelty Score (VNS)
    Clone & Out-of-Distribution Detector (arXiv:2610.19157 + arXiv:2602.10062, closes V37-D05).
    """

    COMMUTATIVE_BINOPS = (ast.Add, ast.Mult, ast.BitAnd, ast.BitOr, ast.BitXor)

    @classmethod
    def extract_canonical_pdg_tokens(cls, source_code: str) -> Dict[str, float]:
        mod = ast.parse(source_code)
        fns = [n for n in mod.body if isinstance(n, ast.FunctionDef)]
        if not fns:
            raise ValueError("Expected at least one FunctionDef for PDG feature extraction")
        fn = fns[0]
        params = [a.arg for a in fn.args.args]
        stmts = [st for st in fn.body if not (isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str))]
        live_vars: Set[str] = set()
        live_stmt_indices: List[int] = []
        for idx in range(len(stmts) - 1, -1, -1):
            st = stmts[idx]
            if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                tgt = st.targets[0].id
                if tgt not in live_vars:
                    continue
                live_vars.discard(tgt)
                for sub in ast.walk(st.value):
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                        live_vars.add(sub.id)
                live_stmt_indices.append(idx)
            else:
                for sub in ast.walk(st):
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                        live_vars.add(sub.id)
                live_stmt_indices.append(idx)
        live_stmts = [stmts[i] for i in reversed(live_stmt_indices)]

        bound_map: Dict[str, str] = {p: f"P{i}" for i, p in enumerate(params)}
        store_counts: Dict[str, int] = {}
        local_counter = 0
        for st in live_stmts:
            for sub in ast.walk(st):
                if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store):
                    store_counts[sub.id] = store_counts.get(sub.id, 0) + 1
                    if sub.id not in bound_map:
                        bound_map[sub.id] = f"L{local_counter}"
                        local_counter += 1

        feats: Dict[str, float] = {}
        ssa_def_sig: Dict[str, str] = {f"P{i}": f"P{i}" for i in range(len(params))}

        def _bump(tok: str, w: float = 1.0) -> None:
            feats[tok] = feats.get(tok, 0.0) + w

        def _flatten_assoc(nd: ast.AST, op_cls: type) -> List[ast.AST]:
            if isinstance(nd, ast.BinOp) and isinstance(nd.op, op_cls):
                return _flatten_assoc(nd.left, op_cls) + _flatten_assoc(nd.right, op_cls)
            return [nd]

        def _canon_expr(nd: ast.AST, ctrl_tag: str) -> str:
            if isinstance(nd, ast.Constant):
                if isinstance(nd.value, bool):
                    return f"CB_{int(nd.value)}"
                if isinstance(nd.value, (int, float)):
                    v = float(nd.value)
                    if v == 0.0:
                        return "CN_0"
                    if v == 1.0:
                        return "CN_1"
                    if v == -1.0:
                        return "CN_NEG1"
                    if v == 2.0:
                        return "CN_2"
                    return f"CN_{round(v, 6)}"
                return f"CS_{type(nd.value).__name__}"
            if isinstance(nd, ast.Name):
                cname = bound_map.get(nd.id, f"GLOBAL:{nd.id}")
                if cname.startswith("L") and store_counts.get(nd.id, 0) == 1 and cname in ssa_def_sig:
                    return ssa_def_sig[cname]
                return ssa_def_sig.get(cname, cname)
            if isinstance(nd, ast.UnaryOp):
                s0 = _canon_expr(nd.operand, ctrl_tag)
                sig = f"U({type(nd.op).__name__},{s0})"
                _bump(f"PDG_UNARY:{sig}@{ctrl_tag}", 1.1)
                return sig
            if isinstance(nd, ast.BinOp):
                op_nm = type(nd.op).__name__
                if isinstance(nd.op, (ast.Add, ast.Mult, ast.BitAnd, ast.BitOr, ast.BitXor)):
                    parts = [_canon_expr(p, ctrl_tag) for p in _flatten_assoc(nd, type(nd.op))]
                    parts.sort()
                    sig = f"ASSOC({op_nm},{','.join(parts)})"
                    _bump(f"PDG_ASSOC:{sig}@{ctrl_tag}", 1.5)
                    for part in parts:
                        _bump(f"PDG_FLOW:{part}->{op_nm}@{ctrl_tag}", 0.7)
                    return sig
                sl, sr = _canon_expr(nd.left, ctrl_tag), _canon_expr(nd.right, ctrl_tag)
                sig = f"BIN({op_nm},{sl},{sr})"
                _bump(f"PDG_BIN:{sig}@{ctrl_tag}", 1.5)
                _bump(f"PDG_FLOWL:{sl}->{op_nm}@{ctrl_tag}", 0.7)
                _bump(f"PDG_FLOWR:{sr}->{op_nm}@{ctrl_tag}", 0.7)
                return sig
            if isinstance(nd, ast.BoolOp):
                parts = [_canon_expr(v, ctrl_tag) for v in nd.values]
                parts.sort()
                sig = f"BOOL({type(nd.op).__name__},{','.join(parts)})"
                _bump(f"PDG_BOOL:{sig}@{ctrl_tag}", 1.4)
                return sig
            if isinstance(nd, ast.Compare) and len(nd.ops) == 1:
                sl, sr = _canon_expr(nd.left, ctrl_tag), _canon_expr(nd.comparators[0], ctrl_tag)
                op_t = nd.ops[0]
                if isinstance(op_t, ast.Lt):
                    op_nm, sl, sr = "Gt", sr, sl
                elif isinstance(op_t, ast.LtE):
                    op_nm, sl, sr = "GtE", sr, sl
                elif isinstance(op_t, (ast.Eq, ast.NotEq)) and sl > sr:
                    op_nm, sl, sr = type(op_t).__name__, sr, sl
                else:
                    op_nm = type(op_t).__name__
                sig = f"CMP({op_nm},{sl},{sr})"
                _bump(f"PDG_CMP:{sig}@{ctrl_tag}", 1.4)
                return sig
            if isinstance(nd, ast.IfExp):
                sc = _canon_expr(nd.test, ctrl_tag)
                st_b = _canon_expr(nd.body, f"{ctrl_tag}>IFT")
                sf_b = _canon_expr(nd.orelse, f"{ctrl_tag}>IFF")
                sig = f"IFEXP({sc},{st_b},{sf_b})"
                _bump(f"PDG_IFEXP:{sig}@{ctrl_tag}", 1.8)
                return sig
            if isinstance(nd, ast.Call):
                fn_nm = nd.func.id if isinstance(nd.func, ast.Name) else (f"{nd.func.value.id}.{nd.func.attr}" if isinstance(nd.func, ast.Attribute) and isinstance(nd.func.value, ast.Name) else "CALL")
                fn_can = bound_map.get(fn_nm, f"GLOBAL:{fn_nm}" if fn_nm not in ("min", "max", "abs", "len", "sum", "sorted", "float") else fn_nm)
                arg_sigs = [_canon_expr(a, ctrl_tag) for a in nd.args]
                if fn_can in ("min", "max"):
                    arg_sigs.sort()
                sig = f"CALL({fn_can},{','.join(arg_sigs)})"
                _bump(f"PDG_CALL:{sig}@{ctrl_tag}", 1.7)
                return sig
            if isinstance(nd, ast.Subscript):
                sig = f"SUB({_canon_expr(nd.value, ctrl_tag)},{_canon_expr(nd.slice, ctrl_tag)})"
                _bump(f"PDG_SUB:{sig}@{ctrl_tag}", 1.5)
                return sig
            if isinstance(nd, ast.Slice):
                sig = f"SL({_canon_expr(nd.lower, ctrl_tag) if nd.lower else 'N'}:{_canon_expr(nd.upper, ctrl_tag) if nd.upper else 'N'})"
                _bump(f"PDG_SLICE:{sig}@{ctrl_tag}", 1.3)
                return sig
            if isinstance(nd, ast.Tuple):
                sig = f"TUP({','.join(_canon_expr(e, ctrl_tag) for e in nd.elts)})"
                _bump(f"PDG_TUP:{sig}@{ctrl_tag}", 1.4)
                return sig
            sig_g = type(nd).__name__
            _bump(f"PDG_AST:{sig_g}@{ctrl_tag}", 0.8)
            return sig_g

        def _walk_block(block: Sequence[ast.stmt], ctrl_tag: str) -> None:
            for st in block:
                if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                    cname = bound_map[st.targets[0].id]
                    rsig = _canon_expr(st.value, ctrl_tag)
                    ssa_def_sig[cname] = rsig
                    _bump(f"PDG_DEF:{rsig}@{ctrl_tag}", 1.2)
                elif isinstance(st, ast.AugAssign) and isinstance(st.target, ast.Name):
                    cname = bound_map.get(st.target.id, st.target.id)
                    rsig = _canon_expr(st.value, ctrl_tag)
                    aug_s = f"AUG({type(st.op).__name__},{ssa_def_sig.get(cname, cname)},{rsig})"
                    ssa_def_sig[cname] = aug_s
                    _bump(f"PDG_AUG:{aug_s}@{ctrl_tag}", 1.6)
                elif isinstance(st, ast.Return) and st.value is not None:
                    rsig = _canon_expr(st.value, ctrl_tag)
                    _bump(f"PDG_RET:{rsig}@{ctrl_tag}", 2.2)
                elif isinstance(st, ast.If):
                    csig = _canon_expr(st.test, ctrl_tag)
                    _bump(f"PDG_CTRL_IF:{csig}@{ctrl_tag}", 1.8)
                    _walk_block(st.body, f"{ctrl_tag}>IFT")
                    if st.orelse:
                        _walk_block(st.orelse, f"{ctrl_tag}>IFF")
                elif isinstance(st, ast.While):
                    csig = _canon_expr(st.test, ctrl_tag)
                    _bump(f"PDG_CTRL_WHILE:{csig}@{ctrl_tag}", 2.2)
                    _walk_block(st.body, f"{ctrl_tag}>WHILE")
                elif isinstance(st, ast.For):
                    it_sig = _canon_expr(st.iter, ctrl_tag)
                    if isinstance(st.target, ast.Name):
                        ssa_def_sig[bound_map.get(st.target.id, st.target.id)] = f"ITER({it_sig})"
                    _bump(f"PDG_CTRL_FOR:{it_sig}@{ctrl_tag}", 2.2)
                    _walk_block(st.body, f"{ctrl_tag}>FOR")

        _walk_block(live_stmts, "ROOT")
        nrm = math.sqrt(sum(v * v for v in feats.values())) or 1.0
        return {k: v / nrm for k, v in feats.items()}

    @staticmethod
    def pdg_cosine_sq_similarity(fa: Mapping[str, float], fb: Mapping[str, float]) -> float:
        if len(fa) > len(fb):
            fa, fb = fb, fa
        dot = sum(val * fb.get(k, 0.0) for k, val in fa.items())
        return min(1.0, max(0.0, dot * dot))

    @classmethod
    def build_gram_matrix(cls, sources: Sequence[str]) -> Tuple[List[Dict[str, float]], List[List[float]]]:
        vecs = [cls.extract_canonical_pdg_tokens(s) for s in sources]
        n = len(vecs)
        K = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                K[i][j] = K[j][i] = cls.pdg_cosine_sq_similarity(vecs[i], vecs[j])
        return vecs, K

    @classmethod
    def score_candidate_novelty(cls, candidate_src: str, corpus_vecs: Sequence[Mapping[str, float]], corpus_K: Sequence[Sequence[float]], *, ridge: float = 1e-8) -> Dict[str, Any]:
        m = len(corpus_vecs)
        c_vec = cls.extract_canonical_pdg_tokens(candidate_src)
        k_cross = [cls.pdg_cosine_sq_similarity(c_vec, v) for v in corpus_vecs]
        max_sim = max(k_cross) if k_cross else 0.0
        frob_base = sum(corpus_K[i][j] ** 2 for i in range(m) for j in range(m))
        vs2_base = float(m * m) / max(1e-12, frob_base)
        frob_aug = frob_base + 2.0 * sum(x * x for x in k_cross) + 1.0
        vs2_aug = float((m + 1) * (m + 1)) / max(1e-12, frob_aug)
        delta_vs2 = vs2_aug - vs2_base
        K_reg = [[corpus_K[r][c] + (ridge if r == c else 0.0) for c in range(m)] for r in range(m)]
        sol = _solve_spd_linear_v37(K_reg, k_cross)
        schur_res = max(0.0, 1.0 - sum(k_cross[i] * sol[i] for i in range(m)))
        vns_combined = 0.5 * delta_vs2 + 0.5 * schur_res
        accepted = (delta_vs2 > 0.05) and (schur_res > 0.25) and (max_sim < 0.92)
        return {
            "delta_vs_2": round(delta_vs2, 6),
            "schur_novelty_residual": round(schur_res, 6),
            "max_corpus_similarity": round(max_sim, 6),
            "vns_score": round(vns_combined, 6),
            "accepted_as_novel": accepted,
        }

    @classmethod
    def run_16_operator_corpus_and_vns_benchmark(cls) -> Dict[str, Any]:
        names = [nm for nm, _ in OPERATOR_AST_CORPUS_16_V37]
        srcs = [sc for _, sc in OPERATOR_AST_CORPUS_16_V37]
        vecs, K16 = cls.build_gram_matrix(srcs)
        corpus_vendi = compute_schur_sybil_vendi_v37(K16)
        clone_probes: List[Tuple[str, str]] = [
            ("clone01_alpha_tvpi", "def renamed_fm(u1, v1, w1, v2, z2, w2):\n    p_x = v2 * u1\n    p_z = v1 * z2\n    cap = v2 * w1 + v1 * w2\n    return (p_x, p_z, cap)\n"),
            ("clone02_deadcode_hinge", "def hinge_dup(dist, threshold, floor_u, slope_u):\n    dead_a = 42.0 * dist\n    dead_b = dead_a - 19.0\n    delta = dist - threshold if threshold < dist else 0.0\n    return slope_u * delta + floor_u\n"),
            ("clone03_commuted_seminaive", "def semi_dup(lo, dl, ro, dr):\n    dead_z = lo * 999\n    tot = dr + ro\n    return lo * dr + tot * dl\n"),
            ("clone04_commuted_damping", "def damp_dup(lr, vol):\n    unused_tag = 'noop'\n    d = vol * vol + 1.0\n    return lr / d\n"),
            ("clone05_commuted_clamp", "def clamp_dup(lo_f, hi_c, val, ok_flag):\n    if not ok_flag:\n        return lo_f\n    return max(min(val, hi_c), lo_f)\n"),
            ("clone06_alpha_ewma", "def ewma_dup(r_old, sample, lam):\n    unused = sample + r_old\n    retained = r_old * (1.0 - lam)\n    return lam * sample + retained\n"),
            ("clone07_alpha_supermod", "def gate_dup(a, b, c):\n    l_part = 180 * a + 190 * b + 200 * c\n    q_part = (b * a + c * a + c * b) * 2\n    return q_part + l_part + 4200\n"),
            ("clone08_reversed_manhattan", "def l1_dup(x0, y0):\n    nx = -x0 if 0 > x0 else x0\n    ny = -y0 if 0 > y0 else y0\n    return ny + nx\n"),
        ]
        novel_probes: List[Tuple[str, str]] = [
            ("novel01_kadane_subarray", "def kadane_max(arr):\n    best = 0.0\n    cur = 0.0\n    for x in arr:\n        cur = x if cur + x < x else cur + x\n        if cur > best:\n            best = cur\n    return best\n"),
            ("novel02_binary_search_lb", "def lower_bound_idx(sorted_xs, target):\n    lo = 0\n    hi = len(sorted_xs)\n    while lo < hi:\n        mid = (lo + hi) // 2\n        if sorted_xs[mid] < target:\n            lo = mid + 1\n        else:\n            hi = mid\n    return lo\n"),
            ("novel03_gcd_euclid_loop", "def euclid_gcd(a, b):\n    x = a\n    y = b\n    while y != 0:\n        rem = x - (x // y) * y\n        x = y\n        y = rem\n    return x\n"),
            ("novel04_horner_poly_eval", "def horner_eval(coeffs, x_val):\n    acc = 0.0\n    for c in coeffs:\n        acc = acc * x_val + c\n    return acc\n"),
            ("novel05_boyer_moore_vote", "def majority_candidate(items):\n    cand = 0\n    count = 0\n    for v in items:\n        if count == 0:\n            cand = v\n            count = 1\n        elif v == cand:\n            count += 1\n        else:\n            count -= 1\n    return cand\n"),
            ("novel06_kahan_compensated_sum", "def kahan_sum(values):\n    total = 0.0\n    comp = 0.0\n    for item in values:\n        y = item - comp\n        t = total + y\n        comp = (t - total) - y\n        total = t\n    return total\n"),
            ("novel07_fenwick_prefix_sum", "def fenwick_query(tree, idx):\n    s = 0\n    cur = idx\n    while cur > 0:\n        s += tree[cur]\n        cur = cur & (cur - 1)\n    return s\n"),
            ("novel08_welford_online_var", "def welford_m2(samples):\n    n = 0\n    mean = 0.0\n    m2 = 0.0\n    for x in samples:\n        n += 1\n        d1 = x - mean\n        mean = mean + d1 / n\n        m2 = m2 + d1 * (x - mean)\n    return m2\n"),
        ]
        clone_scores: List[float] = []
        novel_scores: List[float] = []
        clones_rejected = novels_accepted = 0
        for _, c_src in clone_probes:
            sc = cls.score_candidate_novelty(c_src, vecs, K16)
            clone_scores.append(sc["vns_score"])
            if not sc["accepted_as_novel"]:
                clones_rejected += 1
        for _, n_src in novel_probes:
            sc = cls.score_candidate_novelty(n_src, vecs, K16)
            novel_scores.append(sc["vns_score"])
            if sc["accepted_as_novel"]:
                novels_accepted += 1
        pairs_ok = sum(1.0 if nv > cl else (0.5 if nv == cl else 0.0) for nv in novel_scores for cl in clone_scores)
        auroc = pairs_ok / float(len(novel_scores) * len(clone_scores))
        return {
            "operator_names": names,
            "corpus_16_vendi": corpus_vendi,
            "clones_tested": len(clone_probes),
            "clones_rejected": clones_rejected,
            "novels_tested": len(novel_probes),
            "novels_accepted": novels_accepted,
            "max_clone_vns": round(max(clone_scores), 6),
            "min_novel_vns": round(min(novel_scores), 6),
            "vns_auroc": round(auroc, 6),
        }
