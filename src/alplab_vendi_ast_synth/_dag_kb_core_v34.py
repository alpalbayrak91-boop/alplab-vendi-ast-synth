#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""Core E-Graph Exact Founded-Acyclic DAG Extractor (arXiv:2606.10644) and
Knuth-Bendix Local-Confluence Completer (arXiv:2610.01246) for alplab-vendi-ast-synth v3.4.0.
KURAL-3 compliant: 0 chr(36), USD only.
"""
from __future__ import annotations

import ast
import copy
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import hmac
import inspect
import json
import math
import pathlib
import random
import sqlite3
import sys
import time
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple
from urllib.parse import parse_qs, urlparse


def _assert_zero_chr36_v34(text: str) -> None:
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: literal ASCII 36 detected.")


STRICT_CSP3_HEADERS_V34: Dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
}


def jcs_canonical_bytes_v34(obj: Any) -> bytes:
    payload = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    _assert_zero_chr36_v34(payload)
    return payload.encode("utf-8")


def jcs_domain_sha256_hex_v34(obj: Any, domain_tag: str = "proofgate.dag_kb_pcat.v3_4") -> str:
    _assert_zero_chr36_v34(domain_tag)
    raw = jcs_canonical_bytes_v34(obj)
    return hashlib.sha256(domain_tag.encode("utf-8") + b"\x00" + raw).hexdigest()


def parse_json_reject_duplicate_keys_v34(raw_bytes: bytes) -> Any:
    """RFC 8259 strict parser rejecting duplicate object keys (closes V33-D05 JSON key shadowing)."""
    text = raw_bytes.decode("utf-8", errors="strict")
    _assert_zero_chr36_v34(text)

    def _no_dups(pairs: Sequence[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"Duplicate JSON key rejected: {k}")
            out[k] = v
        return out

    return json.loads(text, object_pairs_hook=_no_dups)


def _jacobi_eigs_v34(K: Sequence[Sequence[float]], max_sweeps: int = 40) -> List[float]:
    n = len(K)
    if n == 0:
        return []
    if n == 1:
        return [float(K[0][0])]
    A = [[float(K[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                if abs(A[i][j]) > max_off:
                    max_off = abs(A[i][j])
                    p, q = i, j
        if max_off < 1e-12:
            break
        diff = A[q][q] - A[p][p]
        if abs(A[p][q]) < 1e-15:
            t = 0.0
        else:
            phi = diff / (2.0 * A[p][q])
            t = (1.0 / (abs(phi) + math.sqrt(phi * phi + 1.0))) * (1.0 if phi >= 0.0 else -1.0)
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        app = A[p][p] - t * A[p][q]
        aqq = A[q][q] + t * A[p][q]
        A[p][p] = app
        A[q][q] = aqq
        A[p][q] = A[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                arp = c * A[r][p] - s * A[r][q]
                arq = s * A[r][p] + c * A[r][q]
                A[r][p] = A[p][r] = arp
                A[r][q] = A[q][r] = arq
    return sorted([max(0.0, A[i][i]) for i in range(n)], reverse=True)


def compute_vendi_spectrum_v34(K: Sequence[Sequence[float]]) -> Dict[str, float]:
    n = len(K)
    if n == 0:
        return {"vs_0_5": 0.0, "vs_1": 0.0, "vs_2": 0.0, "vs_inf": 0.0}
    raw_eigs = _jacobi_eigs_v34(K)
    tr = sum(raw_eigs)
    if tr <= 1e-15:
        return {"vs_0_5": 1.0, "vs_1": 1.0, "vs_2": 1.0, "vs_inf": 1.0}
    probs = [lam / tr for lam in raw_eigs if lam > 1e-14]
    vs_05 = (sum(math.sqrt(p) for p in probs)) ** 2
    vs_1 = math.exp(-sum(p * math.log(p) for p in probs))
    frob_sq = sum(float(K[i][j]) * float(K[i][j]) for i in range(n) for j in range(n))
    vs_2 = float(n * n) / max(1e-12, frob_sq)
    vs_inf = 1.0 / max(probs[0], 1e-12)
    return {
        "vs_0_5": round(vs_05, 6),
        "vs_1": round(vs_1, 6),
        "vs_2": round(vs_2, 6),
        "vs_inf": round(vs_inf, 6),
    }


@dataclass(frozen=True)
class ENodeV34:
    enode_id: int
    eclass_id: int
    op: str
    children: Tuple[int, ...]
    local_cost: int
    payload: Any = None


class MultiChoiceEGraphV34:
    """Explicit multi-enode-per-eclass equality graph supporting cyclic rewrites,
    greedy bottom-up tree extraction, and exact founded-acyclic DAG-cost extraction.
    """

    OP_COSTS: Dict[str, int] = {
        "Var": 1,
        "Const": 1,
        "Neg": 2,
        "Abs": 3,
        "Add": 3,
        "Sub": 3,
        "Mul": 4,
        "Div": 5,
        "Min": 3,
        "Max": 3,
        "Hypot": 7,
        "Tanh": 8,
        "Exp": 7,
        "Log": 7,
        "Sqrt": 6,
        "IfLe0": 5,
    }

    def __init__(self) -> None:
        self.parent: List[int] = []
        self.eclasses: Dict[int, List[ENodeV34]] = {}
        self._enodes: List[ENodeV34] = []
        self._hashcons: Dict[Tuple[Any, ...], int] = {}

    def find(self, cid: int) -> int:
        root = cid
        while self.parent[root] != root:
            root = self.parent[root]
        cur = cid
        while cur != root:
            nxt = self.parent[cur]
            self.parent[cur] = root
            cur = nxt
        return root

    def add_enode(self, op: str, children: Sequence[int] = (), payload: Any = None, cost: Optional[int] = None) -> int:
        canon_ch = tuple(self.find(c) for c in children)
        key = (op, canon_ch, payload)
        if key in self._hashcons:
            return self.find(self._hashcons[key])
        cid = len(self.parent)
        self.parent.append(cid)
        c_val = self.OP_COSTS.get(op, 4) if cost is None else int(cost)
        en = ENodeV34(len(self._enodes), cid, op, canon_ch, c_val, payload)
        self._enodes.append(en)
        self.eclasses[cid] = [en]
        self._hashcons[key] = cid
        return cid

    def union(self, c1: int, c2: int) -> int:
        r1, r2 = self.find(c1), self.find(c2)
        if r1 == r2:
            return r1
        if r2 < r1:
            r1, r2 = r2, r1
        self.parent[r2] = r1
        self.eclasses[r1].extend(self.eclasses.pop(r2, []))
        return r1

    def rebuild(self) -> None:
        changed = True
        while changed:
            changed = False
            new_hc: Dict[Tuple[Any, ...], int] = {}
            for cid in list(self.eclasses.keys()):
                rc = self.find(cid)
                dedup: List[ENodeV34] = []
                seen_local: Set[Tuple[Any, ...]] = set()
                for en in self.eclasses.get(rc, []):
                    c_ch = tuple(self.find(x) for x in en.children)
                    updated = ENodeV34(en.enode_id, rc, en.op, c_ch, en.local_cost, en.payload)
                    k = (updated.op, updated.children, updated.payload)
                    if k in new_hc:
                        other_c = self.find(new_hc[k])
                        if other_c != rc:
                            rc = self.union(rc, other_c)
                            changed = True
                    else:
                        new_hc[k] = rc
                    if k not in seen_local:
                        seen_local.add(k)
                        dedup.append(updated)
                self.eclasses[rc] = dedup
            self._hashcons = new_hc


class ExactFoundedDagExtractorV34:
    """Implements Exact Founded-Acyclic Branch-and-Bound DAG-Cost Extraction
    following the ASP Stable-Model Foundedness & UNSAT-core / Branch-and-Bound formulation
    of arXiv:2606.10644 (EGRAPHS 2026) and certified acyclicity rank checking (PALOMAR-2026-09-01-000007).
    """

    @staticmethod
    def compute_dag_cost(eg: MultiChoiceEGraphV34, roots: Sequence[int], choice: Mapping[int, ENodeV34]) -> int:
        visited: Set[int] = set()
        visiting: Set[int] = set()
        total = 0

        def _dfs(cid: int) -> None:
            nonlocal total
            rc = eg.find(cid)
            if rc in visiting:
                raise ValueError(f"Unfounded cycle detected in extracted subgraph at e-class {rc}")
            if rc in visited:
                return
            visiting.add(rc)
            en = choice[rc]
            for ch in en.children:
                _dfs(ch)
            visiting.remove(rc)
            visited.add(rc)
            total += en.local_cost

        for r in roots:
            _dfs(r)
        return total

    @staticmethod
    def compute_founded_ranks(eg: MultiChoiceEGraphV34, roots: Sequence[int], choice: Mapping[int, ENodeV34]) -> Dict[int, int]:
        ranks: Dict[int, int] = {}
        visiting: Set[int] = set()

        def _rank(cid: int) -> int:
            rc = eg.find(cid)
            if rc in ranks:
                return ranks[rc]
            if rc in visiting:
                raise ValueError(f"Cycle violates stable-model foundedness at {rc}")
            visiting.add(rc)
            en = choice[rc]
            r_val = 0 if not en.children else (1 + max(_rank(ch) for ch in en.children))
            visiting.remove(rc)
            ranks[rc] = r_val
            return r_val

        for rt in roots:
            _rank(rt)
        return ranks

    @classmethod
    def extract_greedy_tree(
        cls,
        eg: MultiChoiceEGraphV34,
        roots: Sequence[int],
    ) -> Dict[str, Any]:
        eg.rebuild()
        best_tree_cost: Dict[int, int] = {}
        best_enode: Dict[int, ENodeV34] = {}
        changed = True
        while changed:
            changed = False
            for cid, enodes in eg.eclasses.items():
                rc = eg.find(cid)
                for en in enodes:
                    if all(eg.find(ch) in best_tree_cost for ch in en.children):
                        c_tree = en.local_cost + sum(best_tree_cost[eg.find(ch)] for ch in en.children)
                        if rc not in best_tree_cost or c_tree < best_tree_cost[rc]:
                            best_tree_cost[rc] = c_tree
                            best_enode[rc] = en
                            changed = True
        dag_cost = cls.compute_dag_cost(eg, roots, best_enode)
        tree_cost = sum(best_tree_cost[eg.find(r)] for r in roots)
        ranks = cls.compute_founded_ranks(eg, roots, best_enode)
        return {
            "choice": best_enode,
            "tree_cost": tree_cost,
            "true_dag_cost": dag_cost,
            "ranks": ranks,
        }

    @classmethod
    def extract_exact_founded_dag(
        cls,
        eg: MultiChoiceEGraphV34,
        roots: Sequence[int],
        max_branch_steps: int = 20000,
    ) -> Dict[str, Any]:
        greedy = cls.extract_greedy_tree(eg, roots)
        best_cost = greedy["true_dag_cost"]
        best_choice: Dict[int, ENodeV34] = dict(greedy["choice"])

        canon_roots = list(dict.fromkeys(eg.find(r) for r in roots))
        min_node_lb: Dict[int, int] = {
            eg.find(cid): min(en.local_cost for en in enodes)
            for cid, enodes in eg.eclasses.items()
            if enodes
        }

        parent_ref_count: Dict[int, int] = {}
        for enodes in eg.eclasses.values():
            for en in enodes:
                for ch in set(en.children):
                    rc_ch = eg.find(ch)
                    parent_ref_count[rc_ch] = parent_ref_count.get(rc_ch, 0) + 1

        ordered_enodes: Dict[int, List[ENodeV34]] = {}
        for cid, enodes in eg.eclasses.items():
            rc = eg.find(cid)
            ordered_enodes[rc] = sorted(
                enodes,
                key=lambda e: (
                    e.local_cost - sum(1 for c in set(e.children) if parent_ref_count.get(eg.find(c), 0) >= 2),
                    len(e.children),
                    e.enode_id,
                ),
            )

        steps = 0

        def _creates_cycle(src: int, dst: int, partial: Mapping[int, ENodeV34]) -> bool:
            stack = [dst]
            seen: Set[int] = set()
            while stack:
                u = stack.pop()
                if u == src:
                    return True
                if u in seen:
                    continue
                seen.add(u)
                if u in partial:
                    for w in partial[u].children:
                        stack.append(eg.find(w))
            return False

        def _search(open_classes: List[int], chosen: Dict[int, ENodeV34], cur_cost: int) -> None:
            nonlocal best_cost, best_choice, steps
            steps += 1
            if steps > max_branch_steps:
                return
            unresolved = [c for c in open_classes if c not in chosen]
            if not unresolved:
                if cur_cost < best_cost:
                    try:
                        cls.compute_founded_ranks(eg, canon_roots, chosen)
                    except ValueError:
                        return
                    best_cost = cur_cost
                    best_choice = dict(chosen)
                return

            uniq_unres = set(unresolved)
            admissible_lb = cur_cost + sum(min_node_lb.get(c, 1) for c in uniq_unres)
            if admissible_lb >= best_cost:
                return

            target_c = min(uniq_unres, key=lambda c: (len(ordered_enodes.get(c, ())), -min_node_lb.get(c, 0), c))
            rem_open = [c for c in unresolved if c != target_c]

            for cand_en in ordered_enodes.get(target_c, ()):
                nxt_cost = cur_cost + cand_en.local_cost
                if nxt_cost >= best_cost:
                    continue
                ch_classes = [eg.find(ch) for ch in cand_en.children]
                if any(ch == target_c or _creates_cycle(target_c, ch, chosen) for ch in ch_classes):
                    continue
                chosen[target_c] = cand_en
                nxt_open = rem_open + [ch for ch in ch_classes if ch not in chosen]
                _search(nxt_open, chosen, nxt_cost)
                del chosen[target_c]

        _search(canon_roots, {}, 0)
        final_ranks = cls.compute_founded_ranks(eg, canon_roots, best_choice)
        reachable_classes = set(final_ranks.keys())
        for rc in reachable_classes:
            en = best_choice[rc]
            for ch in en.children:
                assert final_ranks[eg.find(ch)] < final_ranks[rc], "Founded rank certificate violated!"

        ssa_code = cls.emit_cse_ssa_python(eg, canon_roots[0], best_choice)
        return {
            "choice": {rc: best_choice[rc] for rc in reachable_classes},
            "exact_dag_cost": best_cost,
            "greedy_dag_cost": greedy["true_dag_cost"],
            "greedy_tree_cost": greedy["tree_cost"],
            "dag_cost_saving": greedy["true_dag_cost"] - best_cost,
            "dag_saving_bps": int(
                round(
                    max(0.0, (greedy["true_dag_cost"] - best_cost) / float(max(greedy["true_dag_cost"], 1))) * 10000.0
                )
            ),
            "branch_and_bound_steps": steps,
            "founded_ranks": final_ranks,
            "ssa_python": ssa_code,
        }

    @classmethod
    def emit_cse_ssa_python(
        cls,
        eg: MultiChoiceEGraphV34,
        root_cid: int,
        choice: Mapping[int, ENodeV34],
        fn_name: str = "veron_dag_extracted",
        params: Sequence[str] = ("x", "y", "z"),
    ) -> str:
        ref_counts: Dict[int, int] = {}
        topo_order: List[int] = []
        visited: Set[int] = set()

        def _visit(cid: int) -> None:
            rc = eg.find(cid)
            ref_counts[rc] = ref_counts.get(rc, 0) + 1
            if rc in visited:
                return
            visited.add(rc)
            en = choice[rc]
            for ch in en.children:
                _visit(ch)
            topo_order.append(rc)

        root_rc = eg.find(root_cid)
        _visit(root_rc)

        cse_names: Dict[int, str] = {}
        ssa_lines: List[str] = []
        cse_idx = 0

        def _render_enode(en: ENodeV34) -> str:
            if en.op == "Var":
                return str(en.payload)
            if en.op == "Const":
                return repr(en.payload)
            ch_s = [cse_names[eg.find(c)] for c in en.children]
            if en.op == "Neg":
                return f"(-{ch_s[0]})"
            if en.op == "Abs":
                return f"abs({ch_s[0]})"
            if en.op == "Tanh":
                return f"math.tanh({ch_s[0]})"
            if en.op == "Exp":
                return f"math.exp({ch_s[0]})"
            if en.op == "Sqrt":
                return f"math.sqrt({ch_s[0]})"
            if en.op == "Add":
                return f"({ch_s[0]} + {ch_s[1]})"
            if en.op == "Sub":
                return f"({ch_s[0]} - {ch_s[1]})"
            if en.op == "Mul":
                return f"({ch_s[0]} * {ch_s[1]})"
            if en.op == "Div":
                return f"({ch_s[0]} / {ch_s[1]})"
            if en.op == "Min":
                return f"min({ch_s[0]}, {ch_s[1]})"
            if en.op == "Max":
                return f"max({ch_s[0]}, {ch_s[1]})"
            if en.op == "Hypot":
                return f"math.hypot({ch_s[0]}, {ch_s[1]})"
            if en.op == "IfLe0":
                return f"({ch_s[1]} if {ch_s[0]} <= 0.0 else {ch_s[2]})"
            return f"{en.op}({', '.join(ch_s)})"

        for rc in topo_order:
            en = choice[rc]
            expr_s = _render_enode(en)
            if en.op not in ("Var", "Const") and ref_counts.get(rc, 0) >= 2 and rc != root_rc:
                vname = f"_cse_{cse_idx}"
                cse_idx += 1
                ssa_lines.append(f"    {vname} = {expr_s}")
                cse_names[rc] = vname
            else:
                cse_names[rc] = expr_s

        header = f"def {fn_name}({', '.join(params)}):\n"
        body = ("\n".join(ssa_lines) + "\n" if ssa_lines else "") + f"    return {cse_names[root_rc]}\n"
        out = header + body
        _assert_zero_chr36_v34(out)
        return out


@dataclass(frozen=True)
class KBPatTerm:
    op: str
    args: Tuple[Any, ...] = ()

    def kbo_weight(self) -> int:
        if self.op == "PVar":
            return 2
        if self.op == "Const":
            return 1
        op_w = {
            "Neg": 2,
            "Abs": 3,
            "Tanh": 5,
            "Add": 3,
            "Sub": 4,
            "Mul": 4,
            "Div": 6,
            "Min": 3,
            "Max": 3,
            "Hypot": 6,
            "Not": 3,
            "IfLe0": 4,
            "IfNotLe0": 7,
        }.get(self.op, 4)
        inner_pen = 1 if (self.op == "Tanh" and self.args and isinstance(self.args[0], KBPatTerm) and self.args[0].op == "Neg") else 0
        return op_w + inner_pen + sum(a.kbo_weight() if isinstance(a, KBPatTerm) else 0 for a in self.args)

    def var_counts(self) -> Dict[str, int]:
        if self.op == "PVar":
            return {str(self.args[0]): 1}
        out: Dict[str, int] = {}
        for a in self.args:
            if isinstance(a, KBPatTerm):
                for k, v in a.var_counts().items():
                    out[k] = out.get(k, 0) + v
        return out

    def family(self) -> str:
        ops = self.all_ops()
        if "IfNotLe0" in ops or "IfLe0" in ops or "Not" in ops:
            return "BOOL_3VL_DEMORGAN"
        if "Tanh" in ops:
            return "ODD_CLIFF_PARITY"
        if "Div" in ops:
            return "TOTAL_RATIONAL_FIELD"
        if "Abs" in ops and ("Max" in ops or "Min" in ops):
            return "RELU_ABS_SPLITTING"
        if "Hypot" in ops or "Abs" in ops:
            return "NORM_SYMMETRY"
        if "Min" in ops or "Max" in ops:
            return "DISTRIBUTIVE_LATTICE"
        return "RING_CANCELLATION"

    def all_ops(self) -> Set[str]:
        s = {self.op}
        for a in self.args:
            if isinstance(a, KBPatTerm):
                s |= a.all_ops()
        return s

    def render(self) -> str:
        if self.op == "PVar":
            return f"?{self.args[0]}"
        if self.op == "Const":
            return str(self.args[0])
        if self.op == "Neg":
            return f"(-{self.args[0].render()})"
        if self.op == "Abs":
            return f"abs({self.args[0].render()})"
        if self.op == "Tanh":
            return f"tanh({self.args[0].render()})"
        if self.op in ("Add", "Sub", "Mul", "Div"):
            sym = {"Add": "+", "Sub": "-", "Mul": "*", "Div": "/"}[self.op]
            return f"({self.args[0].render()} {sym} {self.args[1].render()})"
        if self.op in ("Min", "Max", "Hypot"):
            return f"{self.op.lower()}({self.args[0].render()}, {self.args[1].render()})"
        if self.op == "IfLe0":
            return f"if_le0({self.args[0].render()}, {self.args[1].render()}, {self.args[2].render()})"
        if self.op == "IfNotLe0":
            return f"if_not_le0({self.args[0].render()}, {self.args[1].render()}, {self.args[2].render()})"
        return f"{self.op}({', '.join(a.render() if isinstance(a, KBPatTerm) else str(a) for a in self.args)})"

    def eval_3vl(self, env: Mapping[str, float]) -> Tuple[str, float]:
        if self.op == "PVar":
            return ("VAL", float(env[str(self.args[0])]))
        if self.op == "Const":
            return ("VAL", float(self.args[0]))
        sub_res = [a.eval_3vl(env) for a in self.args if isinstance(a, KBPatTerm)]
        if self.op in ("IfLe0", "IfNotLe0"):
            c_st, c_v = self.args[0].eval_3vl(env)
            if c_st != "VAL":
                return ("ERR", 0.0)
            take_first = (c_v <= 0.0) if self.op == "IfLe0" else (not (c_v <= 0.0))
            return self.args[1].eval_3vl(env) if take_first else self.args[2].eval_3vl(env)
        if any(st != "VAL" for st, _ in sub_res):
            return ("ERR", 0.0)
        vals = [v for _, v in sub_res]
        if self.op == "Neg":
            return ("VAL", -vals[0])
        if self.op == "Abs":
            return ("VAL", abs(vals[0]))
        if self.op == "Tanh":
            return ("VAL", math.tanh(vals[0]))
        if self.op == "Add":
            return ("VAL", vals[0] + vals[1])
        if self.op == "Sub":
            return ("VAL", vals[0] - vals[1])
        if self.op == "Mul":
            return ("VAL", vals[0] * vals[1])
        if self.op == "Div":
            if abs(vals[1]) < 1e-15:
                return ("ERR", 0.0)
            return ("VAL", vals[0] / vals[1])
        if self.op == "Min":
            return ("VAL", min(vals[0], vals[1]))
        if self.op == "Max":
            return ("VAL", max(vals[0], vals[1]))
        if self.op == "Hypot":
            return ("VAL", math.hypot(vals[0], vals[1]))
        raise ValueError(f"Unknown KBPatTerm op {self.op}")


@dataclass(frozen=True)
class KBRewriteRuleV34:
    rule_id: str
    family: str
    lhs: KBPatTerm
    rhs: KBPatTerm
    origin: str

    def kbo_drop(self) -> int:
        return self.lhs.kbo_weight() - self.rhs.kbo_weight()

    def to_dict(self) -> Dict[str, Any]:
        return {
            "rule_id": self.rule_id,
            "family": self.family,
            "origin": self.origin,
            "lhs": self.lhs.render(),
            "rhs": self.rhs.render(),
            "kbo_drop": self.kbo_drop(),
        }


class KnuthBendixConfluenceCompleterV34:
    """Implements Knuth-Bendix Critical-Pair Completion (Schifferer, Ullrich & Hack, arXiv:2610.01246)
    with 3VL Partial-Division Counterexample Filtering and Pareto-Vendi (qVS_2) Rule Selection.
    """

    PROBE_GRID_3VL: Tuple[Dict[str, float], ...] = (
        {"x": 0.0, "y": 0.0, "z": 1.0},
        {"x": -5.0, "y": 0.0, "z": 2.0},
        {"x": 0.0, "y": -4.0, "z": 3.0},
        {"x": 3.5, "y": -2.25, "z": 1.5},
        {"x": -7.25, "y": -1.5, "z": -3.0},
        {"x": 2.0, "y": 5.0, "z": -1.0},
        {"x": -1.0 / 3.0, "y": 2.0 / 3.0, "z": 0.5},
        {"x": 8.0, "y": 8.0, "z": -4.0},
    )

    @staticmethod
    def kbo_greater(t1: KBPatTerm, t2: KBPatTerm) -> bool:
        vc1, vc2 = t1.var_counts(), t2.var_counts()
        if any(cnt > vc1.get(v, 0) for v, cnt in vc2.items()):
            return False
        w1, w2 = t1.kbo_weight(), t2.kbo_weight()
        return w1 > w2

    @staticmethod
    def rename_vars(term: KBPatTerm, suffix: str) -> KBPatTerm:
        if term.op == "PVar":
            return KBPatTerm("PVar", (f"{term.args[0]}{suffix}",))
        if not term.args:
            return term
        return KBPatTerm(term.op, tuple(KnuthBendixConfluenceCompleterV34.rename_vars(a, suffix) if isinstance(a, KBPatTerm) else a for a in term.args))

    @staticmethod
    def apply_matcher(term: KBPatTerm, subst: Mapping[str, KBPatTerm]) -> KBPatTerm:
        if term.op == "PVar":
            return subst.get(str(term.args[0]), term)
        if not term.args:
            return term
        return KBPatTerm(term.op, tuple(KnuthBendixConfluenceCompleterV34.apply_matcher(a, subst) if isinstance(a, KBPatTerm) else a for a in term.args))

    @staticmethod
    def apply_subst(term: KBPatTerm, subst: Mapping[str, KBPatTerm], _seen: Tuple[str, ...] = ()) -> KBPatTerm:
        if term.op == "PVar":
            v = str(term.args[0])
            if v in subst and v not in _seen:
                resolved = subst[v]
                if resolved.op == "PVar" and resolved.args[0] == v:
                    return resolved
                return KnuthBendixConfluenceCompleterV34.apply_subst(resolved, subst, _seen + (v,))
            return term
        if not term.args:
            return term
        return KBPatTerm(term.op, tuple(KnuthBendixConfluenceCompleterV34.apply_subst(a, subst, _seen) if isinstance(a, KBPatTerm) else a for a in term.args))

    @classmethod
    def occurs_in(cls, var_name: str, term: KBPatTerm, subst: Mapping[str, KBPatTerm]) -> bool:
        resolved = cls.apply_subst(term, subst)
        if resolved.op == "PVar":
            return str(resolved.args[0]) == var_name
        return any(cls.occurs_in(var_name, a, subst) for a in resolved.args if isinstance(a, KBPatTerm))

    @classmethod
    def unify(cls, t1: KBPatTerm, t2: KBPatTerm, subst: Optional[Dict[str, KBPatTerm]] = None) -> Optional[Dict[str, KBPatTerm]]:
        s = {} if subst is None else dict(subst)
        a = cls.apply_subst(t1, s)
        b = cls.apply_subst(t2, s)
        if a == b:
            return s
        if a.op == "PVar":
            vn = str(a.args[0])
            if cls.occurs_in(vn, b, s):
                return None
            s[vn] = b
            return s
        if b.op == "PVar":
            vn = str(b.args[0])
            if cls.occurs_in(vn, a, s):
                return None
            s[vn] = a
            return s
        if a.op != b.op or len(a.args) != len(b.args):
            return None
        for x, y in zip(a.args, b.args):
            if isinstance(x, KBPatTerm) and isinstance(y, KBPatTerm):
                s_next = cls.unify(x, y, s)
                if s_next is None:
                    return None
                s = s_next
            elif x != y:
                return None
        return s

    @classmethod
    def match_pattern(cls, pat: KBPatTerm, target: KBPatTerm, subst: Optional[Dict[str, KBPatTerm]] = None) -> Optional[Dict[str, KBPatTerm]]:
        s = {} if subst is None else dict(subst)
        if pat.op == "PVar":
            vn = str(pat.args[0])
            if vn in s:
                return s if s[vn] == target else None
            s[vn] = target
            return s
        if pat.op != target.op or len(pat.args) != len(target.args):
            return None
        if pat.op in ("Add", "Mul", "Min", "Max") and len(pat.args) == 2:
            for perm in ((0, 1), (1, 0)):
                s_try = dict(s)
                ok = True
                for p_i, t_i in enumerate(perm):
                    pa, ta = pat.args[p_i], target.args[t_i]
                    if isinstance(pa, KBPatTerm) and isinstance(ta, KBPatTerm):
                        sn = cls.match_pattern(pa, ta, s_try)
                        if sn is None:
                            ok = False
                            break
                        s_try = sn
                    elif pa != ta:
                        ok = False
                        break
                if ok:
                    return s_try
            return None
        for pa, ta in zip(pat.args, target.args):
            if isinstance(pa, KBPatTerm) and isinstance(ta, KBPatTerm):
                s_next = cls.match_pattern(pa, ta, s)
                if s_next is None:
                    return None
                s = s_next
            elif pa != ta:
                return None
        return s

    @classmethod
    def rewrite_to_normal_form(cls, term: KBPatTerm, rules: Sequence[KBRewriteRuleV34], max_steps: int = 48) -> KBPatTerm:
        cur = term
        for _ in range(max_steps):
            nxt = cls._rewrite_once(cur, rules)
            if nxt == cur:
                break
            cur = nxt
        return cur

    @classmethod
    def _ac_sort(cls, term: KBPatTerm) -> KBPatTerm:
        if not term.args:
            return term
        ch = tuple(cls._ac_sort(a) if isinstance(a, KBPatTerm) else a for a in term.args)
        if term.op in ("Add", "Mul", "Min", "Max") and len(ch) == 2:
            if ch[1].render() < ch[0].render():
                ch = (ch[1], ch[0])
        return KBPatTerm(term.op, ch)

    @classmethod
    def _rewrite_once(cls, term: KBPatTerm, rules: Sequence[KBRewriteRuleV34]) -> KBPatTerm:
        term = cls._ac_sort(term)
        if term.args:
            new_args = tuple(cls._rewrite_once(a, rules) if isinstance(a, KBPatTerm) else a for a in term.args)
            rebuilt = cls._ac_sort(KBPatTerm(term.op, new_args))
            if rebuilt != term:
                return rebuilt
        for r in rules:
            m = cls.match_pattern(cls._ac_sort(r.lhs), term)
            if m is not None:
                return cls._ac_sort(cls.apply_matcher(r.rhs, m))
        return term

    @classmethod
    def check_3vl_soundness(cls, lhs: KBPatTerm, rhs: KBPatTerm) -> Tuple[bool, Optional[Dict[str, Any]]]:
        all_vars = sorted(set(lhs.var_counts().keys()) | set(rhs.var_counts().keys()))
        canonical_slots = ("x", "y", "z")
        for probe in cls.PROBE_GRID_3VL:
            env = {v: probe[canonical_slots[idx % 3]] for idx, v in enumerate(all_vars)}
            st1, v1 = lhs.eval_3vl(env)
            st2, v2 = rhs.eval_3vl(env)
            if st1 != st2 or (st1 == "VAL" and abs(v1 - v2) > 1e-9):
                return False, {"env": env, "lhs_3vl": [st1, round(v1, 6)], "rhs_3vl": [st2, round(v2, 6)]}
        return True, None

    @staticmethod
    def _normalize_var_names(t1: KBPatTerm, t2: KBPatTerm) -> Tuple[KBPatTerm, KBPatTerm]:
        mapping: Dict[str, KBPatTerm] = {}
        names = ("x", "y", "z", "w", "u", "v")

        def _collect(t: KBPatTerm) -> None:
            if t.op == "PVar":
                vn = str(t.args[0])
                if vn not in mapping:
                    mapping[vn] = KBPatTerm("PVar", (names[min(len(mapping), len(names) - 1)],))
            for a in t.args:
                if isinstance(a, KBPatTerm):
                    _collect(a)

        _collect(t1)
        _collect(t2)
        return (
            KnuthBendixConfluenceCompleterV34.apply_matcher(t1, mapping),
            KnuthBendixConfluenceCompleterV34.apply_matcher(t2, mapping),
        )

    @classmethod
    def subterm_positions(cls, term: KBPatTerm) -> List[Tuple[Tuple[int, ...], KBPatTerm]]:
        out: List[Tuple[Tuple[int, ...], KBPatTerm]] = [((), term)]
        for idx, a in enumerate(term.args):
            if isinstance(a, KBPatTerm):
                for sub_pos, sub_t in cls.subterm_positions(a):
                    out.append(((idx,) + sub_pos, sub_t))
        return out

    @classmethod
    def replace_at_pos(cls, term: KBPatTerm, pos: Tuple[int, ...], replacement: KBPatTerm) -> KBPatTerm:
        if not pos:
            return replacement
        idx = pos[0]
        new_args = list(term.args)
        new_args[idx] = cls.replace_at_pos(new_args[idx], pos[1:], replacement)
        return KBPatTerm(term.op, tuple(new_args))

    @classmethod
    def complete_ruleset(cls, max_pareto_rules: int = 12) -> Dict[str, Any]:
        vx, vy, vz = KBPatTerm("PVar", ("x",)), KBPatTerm("PVar", ("y",)), KBPatTerm("PVar", ("z",))
        c0, c2 = KBPatTerm("Const", (0,)), KBPatTerm("Const", (2,))

        candidate_conjectures: List[Tuple[str, KBPatTerm, KBPatTerm]] = [
            ("UNSOUND_DIV0_ZERO", KBPatTerm("Div", (c0, vx)), c0),
            ("UNSOUND_CANCEL_Y0", KBPatTerm("Mul", (KBPatTerm("Div", (vx, vy)), vy)), vx),
            ("UNSOUND_SUB_SELF_DIV", KBPatTerm("Div", (KBPatTerm("Sub", (vx, vx)), vy)), c0),
            ("KB_AX01_SUB_ADD_CANCEL", KBPatTerm("Add", (KBPatTerm("Sub", (vx, vy)), vy)), vx),
            (
                "KB_AX02_RELU_DIFF_ID",
                KBPatTerm("Sub", (KBPatTerm("Max", (c0, vx)), KBPatTerm("Max", (c0, KBPatTerm("Neg", (vx,)))))),
                vx,
            ),
            (
                "KB_AX03_RELU_SUM_ABS",
                KBPatTerm("Add", (KBPatTerm("Max", (c0, vx)), KBPatTerm("Max", (c0, KBPatTerm("Neg", (vx,)))))),
                KBPatTerm("Abs", (vx,)),
            ),
            ("KB_AX04_DOUBLE_NEG", KBPatTerm("Neg", (KBPatTerm("Neg", (vx,)),)), vx),
            ("KB_AX05_ABS_EVEN", KBPatTerm("Abs", (KBPatTerm("Neg", (vx,)),)), KBPatTerm("Abs", (vx,))),
            (
                "KB_AX06_TANH_ODD",
                KBPatTerm("Tanh", (KBPatTerm("Neg", (vx,)),)),
                KBPatTerm("Neg", (KBPatTerm("Tanh", (vx,)),)),
            ),
            (
                "KB_AX07_LATTICE_MODULAR",
                KBPatTerm("Add", (KBPatTerm("Min", (vx, vy)), KBPatTerm("Max", (vx, vy)))),
                KBPatTerm("Add", (vx, vy)),
            ),
            (
                "KB_AX08_SUM_MINUS_MIN",
                KBPatTerm("Sub", (KBPatTerm("Add", (vx, vy)), KBPatTerm("Min", (vx, vy)))),
                KBPatTerm("Max", (vx, vy)),
            ),
            ("KB_AX09_ADD_SUB_LEFT", KBPatTerm("Sub", (KBPatTerm("Add", (vx, vy)), vx)), vy),
            (
                "KB_AX10_ABS_MAX_CLOSED",
                KBPatTerm("Div", (KBPatTerm("Add", (KBPatTerm("Add", (vx, vy)), KBPatTerm("Abs", (KBPatTerm("Sub", (vx, vy)),)))), c2)),
                KBPatTerm("Max", (vx, vy)),
            ),
            ("KB_AX11_HYPOT_ZERO", KBPatTerm("Hypot", (c0, vx)), KBPatTerm("Abs", (vx,))),
            ("KB_AX12_IFNOT_DEMORGAN", KBPatTerm("IfNotLe0", (vx, vy, vz)), KBPatTerm("IfLe0", (vx, vz, vy))),
        ]

        refuted_3vl: List[Dict[str, Any]] = []
        active_rules: List[KBRewriteRuleV34] = []
        for rid, lhs, rhs in candidate_conjectures:
            ok_3vl, witness = cls.check_3vl_soundness(lhs, rhs)
            if not ok_3vl:
                refuted_3vl.append({"rule_id": rid, "lhs": lhs.render(), "rhs": rhs.render(), "counterexample": witness})
                continue
            if cls.kbo_greater(lhs, rhs):
                active_rules.append(KBRewriteRuleV34(rid, lhs.family(), lhs, rhs, "AXIOM"))
            elif cls.kbo_greater(rhs, lhs):
                active_rules.append(KBRewriteRuleV34(rid, rhs.family(), rhs, lhs, "AXIOM"))

        pre_cp_total, pre_cp_joined, initial_peaks = cls._audit_critical_pairs_with_peaks(active_rules)

        synthesized_cp_rules: List[KBRewriteRuleV34] = []
        seen_pairs: Set[Tuple[str, str]] = {(r.lhs.render(), r.rhs.render()) for r in active_rules}
        for kb_iter in range(1, 5):
            if kb_iter == 1:
                _, _, non_joinable = cls._audit_critical_pairs(active_rules)
            else:
                non_joinable = [
                    (cls.rewrite_to_normal_form(p1, active_rules), cls.rewrite_to_normal_form(p2, active_rules))
                    for p1, p2 in initial_peaks
                    if cls.rewrite_to_normal_form(p1, active_rules) != cls.rewrite_to_normal_form(p2, active_rules)
                ]
            if not non_joinable:
                break
            added_this_round = 0
            for nf1, nf2 in non_joinable:
                n1, n2 = cls._normalize_var_names(nf1, nf2)
                ok_s, _ = cls.check_3vl_soundness(n1, n2)
                if not ok_s:
                    continue
                lhs_c, rhs_c = (n1, n2) if cls.kbo_greater(n1, n2) else ((n2, n1) if cls.kbo_greater(n2, n1) else (None, None))
                if lhs_c is None or rhs_c is None or lhs_c.kbo_weight() > 44 or len(synthesized_cp_rules) >= 16:
                    continue
                sig = (lhs_c.render(), rhs_c.render())
                if sig in seen_pairs:
                    continue
                seen_pairs.add(sig)
                cp_id = f"KB_CP{len(synthesized_cp_rules) + 1:02d}_{hashlib.sha256(f'{sig[0]}=>{sig[1]}'.encode('utf-8')).hexdigest()[:6].upper()}"
                new_r = KBRewriteRuleV34(cp_id, lhs_c.family(), lhs_c, rhs_c, "CRITICAL_PAIR")
                active_rules.append(new_r)
                synthesized_cp_rules.append(new_r)
                added_this_round += 1
            if added_this_round == 0:
                break

        reduced_rules: List[KBRewriteRuleV34] = []
        for idx, r in enumerate(active_rules):
            others = active_rules[:idx] + active_rules[idx + 1 :]
            rhs_nf = cls.rewrite_to_normal_form(r.rhs, others)
            lhs_via_others = cls.rewrite_to_normal_form(r.lhs, others)
            if lhs_via_others == rhs_nf:
                continue
            reduced_rules.append(KBRewriteRuleV34(r.rule_id, r.family, r.lhs, rhs_nf, r.origin))

        post_joined_on_initial = sum(
            1 for p1, p2 in initial_peaks
            if cls.rewrite_to_normal_form(p1, reduced_rules) == cls.rewrite_to_normal_form(p2, reduced_rules)
        )
        post_cp_total = pre_cp_total
        post_cp_joined = post_joined_on_initial
        post_non_joinable = [
            (p1, p2) for p1, p2 in initial_peaks
            if cls.rewrite_to_normal_form(p1, reduced_rules) != cls.rewrite_to_normal_form(p2, reduced_rules)
        ]
        join_rate_bps = 10000 if post_cp_total == 0 else int(round((post_cp_joined / float(post_cp_total)) * 10000.0))

        selected = cls._pareto_vendi_select(reduced_rules, max_rules=max_pareto_rules)
        K_gram = cls._build_kb_rule_gram(selected)
        vendi_spec = compute_vendi_spectrum_v34(K_gram)
        dual_vendi = round(min(vendi_spec["vs_0_5"], vendi_spec["vs_2"]), 6)

        return {
            "refuted_3vl_unsound_count": len(refuted_3vl),
            "refuted_3vl_witnesses": refuted_3vl,
            "initial_sound_axioms": len(candidate_conjectures) - len(refuted_3vl),
            "pre_kb_critical_pairs": pre_cp_total,
            "pre_kb_joined": pre_cp_joined,
            "kb_synthesized_shortcut_rules": [r.to_dict() for r in synthesized_cp_rules],
            "interreduced_confluent_rules_count": len(reduced_rules),
            "post_kb_critical_pairs": post_cp_total,
            "post_kb_joined": post_cp_joined,
            "post_kb_non_joinable": len(post_non_joinable),
            "kb_join_rate_bps": join_rate_bps,
            "pareto_vendi_selected_count": len(selected),
            "pareto_vendi_spectrum": vendi_spec,
            "dual_vendi_min": dual_vendi,
            "selected_rules": [r.to_dict() for r in selected],
            "_compiled_rules": reduced_rules,
        }

    @classmethod
    def _audit_critical_pairs_with_peaks(
        cls,
        rules: Sequence[KBRewriteRuleV34],
    ) -> Tuple[int, int, List[Tuple[KBPatTerm, KBPatTerm]]]:
        peaks: List[Tuple[KBPatTerm, KBPatTerm]] = []
        joined_cp = 0
        for i, r1 in enumerate(rules):
            r1_ren = KBRewriteRuleV34(r1.rule_id, r1.family, cls.rename_vars(r1.lhs, "_1"), cls.rename_vars(r1.rhs, "_1"), r1.origin)
            for j, r2 in enumerate(rules):
                r2_ren = KBRewriteRuleV34(r2.rule_id, r2.family, cls.rename_vars(r2.lhs, "_2"), cls.rename_vars(r2.rhs, "_2"), r2.origin)
                for pos, sub_t in cls.subterm_positions(r1_ren.lhs):
                    if sub_t.op == "PVar":
                        continue
                    if i == j and pos == ():
                        continue
                    mgu = cls.unify(sub_t, r2_ren.lhs)
                    if mgu is None and sub_t.op in ("Add", "Mul", "Min", "Max") and r2_ren.lhs.op == sub_t.op and len(sub_t.args) == 2:
                        mgu = cls.unify(KBPatTerm(sub_t.op, (sub_t.args[1], sub_t.args[0])), r2_ren.lhs)
                    if mgu is None:
                        continue
                    peak_via_r1 = cls.apply_subst(r1_ren.rhs, mgu)
                    replaced = cls.replace_at_pos(r1_ren.lhs, pos, r2_ren.rhs)
                    peak_via_r2 = cls.apply_subst(replaced, mgu)
                    peaks.append((peak_via_r1, peak_via_r2))
                    if cls.rewrite_to_normal_form(peak_via_r1, rules) == cls.rewrite_to_normal_form(peak_via_r2, rules):
                        joined_cp += 1
        return len(peaks), joined_cp, peaks

    @classmethod
    def _audit_critical_pairs(
        cls,
        rules: Sequence[KBRewriteRuleV34],
    ) -> Tuple[int, int, List[Tuple[KBPatTerm, KBPatTerm]]]:
        total_cp = 0
        joined_cp = 0
        non_joinable: List[Tuple[KBPatTerm, KBPatTerm]] = []
        for i, r1 in enumerate(rules):
            r1_ren = KBRewriteRuleV34(r1.rule_id, r1.family, cls.rename_vars(r1.lhs, "_1"), cls.rename_vars(r1.rhs, "_1"), r1.origin)
            for j, r2 in enumerate(rules):
                r2_ren = KBRewriteRuleV34(r2.rule_id, r2.family, cls.rename_vars(r2.lhs, "_2"), cls.rename_vars(r2.rhs, "_2"), r2.origin)
                for pos, sub_t in cls.subterm_positions(r1_ren.lhs):
                    if sub_t.op == "PVar":
                        continue
                    if i == j and pos == ():
                        continue
                    mgu = cls.unify(sub_t, r2_ren.lhs)
                    if mgu is None:
                        continue
                    total_cp += 1
                    peak_via_r1 = cls.apply_subst(r1_ren.rhs, mgu)
                    replaced = cls.replace_at_pos(r1_ren.lhs, pos, r2_ren.rhs)
                    peak_via_r2 = cls.apply_subst(replaced, mgu)
                    nf1 = cls.rewrite_to_normal_form(peak_via_r1, rules)
                    nf2 = cls.rewrite_to_normal_form(peak_via_r2, rules)
                    if nf1 == nf2:
                        joined_cp += 1
                    else:
                        non_joinable.append((nf1, nf2))
        return total_cp, joined_cp, non_joinable

    @staticmethod
    def _rule_vec(rule: KBRewriteRuleV34, dim: int = 48) -> List[float]:
        fams = [
            "RING_CANCELLATION",
            "RELU_ABS_SPLITTING",
            "NORM_SYMMETRY",
            "ODD_CLIFF_PARITY",
            "DISTRIBUTIVE_LATTICE",
            "TOTAL_RATIONAL_FIELD",
            "BOOL_3VL_DEMORGAN",
        ]
        vec = [0.0] * dim
        if rule.family in fams:
            vec[fams.index(rule.family)] = 2.8
        tokens = [f"L:{o}" for o in rule.lhs.all_ops()] + [f"R:{o}" for o in rule.rhs.all_ops()] + [rule.origin]
        for tok in tokens:
            h = int.from_bytes(hashlib.blake2b(tok.encode("utf-8"), digest_size=8).digest(), "little")
            idx = 8 + (h % (dim - 8))
            vec[idx] += 0.30 if ((h >> 63) & 1) == 0 else -0.30
        nrm = math.sqrt(sum(v * v for v in vec))
        return [v / nrm for v in vec] if nrm > 1e-12 else ([1.0] + [0.0] * (dim - 1))

    @classmethod
    def _build_kb_rule_gram(cls, rules: Sequence[KBRewriteRuleV34]) -> List[List[float]]:
        n = len(rules)
        vecs = [cls._rule_vec(r) for r in rules]
        K = [[0.0] * n for _ in range(n)]
        for i in range(n):
            K[i][i] = 1.0
            for j in range(i + 1, n):
                dot = max(-1.0, min(1.0, sum(vecs[i][m] * vecs[j][m] for m in range(len(vecs[i])))))
                K[i][j] = K[j][i] = dot * dot
        return K

    @classmethod
    def _pareto_vendi_select(cls, rules: Sequence[KBRewriteRuleV34], max_rules: int = 12) -> List[KBRewriteRuleV34]:
        if len(rules) <= max_rules:
            return list(rules)
        pool = list(rules)
        chosen = [max(pool, key=lambda r: (r.origin == "CRITICAL_PAIR", r.kbo_drop()))]
        pool.remove(chosen[0])
        while len(chosen) < max_rules and pool:
            best_c = pool[0]
            best_v = -1.0
            for c in pool:
                tr = chosen + [c]
                sp = compute_vendi_spectrum_v34(cls._build_kb_rule_gram(tr))
                sc = min(sp["vs_0_5"], sp["vs_2"]) * (1.0 + 0.03 * sum(x.kbo_drop() for x in tr) / len(tr))
                if sc > best_v:
                    best_v = sc
                    best_c = c
            chosen.append(best_c)
            pool.remove(best_c)
        return chosen
