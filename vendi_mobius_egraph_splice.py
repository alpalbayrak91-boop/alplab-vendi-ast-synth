# SPDX-License-Identifier: MIT
"""
vendi_mobius_egraph_splice.py -- KONU-4-ONCU-ARGE-VITRIN (v1.2.0 Hardened)
Multivariate Mobius Inclusion-Exclusion Marginal Delta Splice (Op_MobiusMarginalDeltaSplice)
coupled with a soundness-guarded egg-style E-Graph Equality Saturation engine
(Willsey et al., arXiv:2004.03082) and Vendi Score diversity extraction
(Friedman & Dieng, arXiv:2210.02410).

v1.1.0 Hardening (FLEX-202611291406-42374E):
  - M1: E-Graph Rule R8 (mobius_sum7 -> sub(D_x, D_a)) guarded against unclamped
        mixed-sign marginals.
  - M2: EClassAnalysis.join fails closed on conflicting constants or
        negative-constant + non_negative contradictions.
  - M3: op_mobius_marginal_delta_splice fails closed on bool/non-int coords,
        negative weights_bps, and unknown subset keys.
  - M4: vendi_score_from_trees validates non-empty tree tuples and PSD eigenvalues,
        and extract_best guards against cyclic/unextractable e-classes.

v1.2.0 Independent Recovery & Deep Soundness Closure (KOMUTAN-KURTAR-9c24f3741f):
  - M5: Monotone inductive intrinsic_non_negative invariant in EClassAnalysis closes
        the R1+R8 laundering bypass where add(max0(d_neg), 0) falsely satisfied
        1-step non-max0 enode inspection in v1.1.0.
  - M6: Canonical 7-marginal symbol binding on Rule R8 prevents arbitrary
        non-negative mobius_sum7 tuples (e.g. all-0 vs all-1) from collapsing
        into the same symbolic D_x - D_a equivalence class; constant tuples fold
        to their exact integer sum.
  - M7: Fail-closed exact-int return-type validation for base(x) and donor(x)
        callbacks prevents float/bool/NaN silent corruption.

Zero external dependencies (pure Python 3 stdlib + math). Zero chr(36) characters.
"""
from __future__ import annotations

import itertools
import json
import math
from dataclasses import dataclass, field
from typing import Callable, Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

Point3D = Tuple[int, int, int]  # (d_km, agirlik_kg, k_cas)
Subset = FrozenSet[int]  # subset of {0, 1, 2}

ALL_NONEMPTY_SUBSETS: Tuple[Subset, ...] = (
    frozenset({0}),
    frozenset({1}),
    frozenset({2}),
    frozenset({0, 1}),
    frozenset({0, 2}),
    frozenset({1, 2}),
    frozenset({0, 1, 2}),
)
_VALID_SUBSET_SET: FrozenSet[Subset] = frozenset(ALL_NONEMPTY_SUBSETS)
CANONICAL_MOBIUS_SYMBOLS: Tuple[str, ...] = (
    "d0",
    "d1",
    "d2",
    "d01",
    "d02",
    "d12",
    "d012",
)


def _is_exact_int(val: object) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _eval_exact_int_fn(fn: Callable[[Point3D], int], pt: Point3D, label: str) -> int:
    val = fn(pt)
    if not _is_exact_int(val):
        raise TypeError(f"{label} callback must return exact int (got {type(val).__name__})")
    return val


def _validate_point3d(p: Point3D, name: str) -> None:
    if not isinstance(p, tuple) or len(p) != 3:
        raise TypeError(f"{name} must be a 3-tuple of exact int")
    for idx, coord in enumerate(p):
        if not _is_exact_int(coord):
            raise TypeError(f"{name}[{idx}] must be exact int (got {type(coord).__name__})")


def _validate_weights_bps(weights_bps: Dict[Subset, int]) -> None:
    if not isinstance(weights_bps, dict):
        raise TypeError("weights_bps must be a dict mapping non-empty Subset to non-negative int")
    for s, w in weights_bps.items():
        if s not in _VALID_SUBSET_SET:
            raise ValueError(f"Invalid subset key in weights_bps: {s!r}")
        if not _is_exact_int(w):
            raise TypeError(f"weights_bps[{s!r}] must be exact int (got {type(w).__name__})")
        if w < 0:
            raise ValueError(f"weights_bps[{s!r}] must be non-negative (got {w})")


def project_point(x: Point3D, anchor: Point3D, subset: Subset) -> Point3D:
    """Project x onto anchor outside subset: coord i is x[i] if i in subset else anchor[i]."""
    return (
        x[0] if 0 in subset else anchor[0],
        x[1] if 1 in subset else anchor[1],
        x[2] if 2 in subset else anchor[2],
    )


def mobius_delta_subset(
    donor: Callable[[Point3D], int],
    x: Point3D,
    anchor: Point3D,
    subset: Subset,
) -> int:
    """Exact Boolean-lattice Mobius marginal interaction in exact integer arithmetic."""
    _validate_point3d(x, "x")
    _validate_point3d(anchor, "anchor")
    if subset not in _VALID_SUBSET_SET:
        raise ValueError(f"subset must be a non-empty subset of {{0, 1, 2}} (got {subset!r})")
    s_list = sorted(subset)
    k = len(s_list)
    total = 0
    for r in range(k + 1):
        sign = 1 if (k - r) % 2 == 0 else -1
        for comb in itertools.combinations(s_list, r):
            t_set = frozenset(comb)
            total += sign * _eval_exact_int_fn(donor, project_point(x, anchor, t_set), "donor")
    return total


def mobius_decompose_3d(
    donor: Callable[[Point3D], int],
    x: Point3D,
    anchor: Point3D,
) -> Dict[Subset, int]:
    """Compute all 7 non-empty Mobius marginal components Delta_S D(x; a)."""
    _validate_point3d(x, "x")
    _validate_point3d(anchor, "anchor")
    return {s: mobius_delta_subset(donor, x, anchor, s) for s in ALL_NONEMPTY_SUBSETS}


def op_mobius_marginal_delta_splice(
    base: Callable[[Point3D], int],
    donor: Callable[[Point3D], int],
    x: Point3D,
    anchor: Point3D,
    weights_bps: Optional[Dict[Subset, int]] = None,
) -> Tuple[int, Dict[str, int]]:
    """
    Op_MobiusMarginalDeltaSplice (Anchor-Exact Multivariate Non-Negative Recombinator).

    Computes (in exact integer arithmetic; if weights_bps is None, unit weights = 1):
        Splice(B, D; x, a) = B(x) + sum_{S != empty} max(0, Delta_S D(x; a))

    Guarantees:
      1. Anchor-exactness: Splice(B, D; a, a) == B(a)
      2. Non-degradation:  Splice(B, D; x, a) >= B(x) for all x
      3. 1D Reduction:     Fixing 2 coords to anchor collapses to OP-K4-SYMBOLIC-MARGINAL-DELTA-SPLICE-V11
      4. Supermodular iff: Splice == B(x) + D(x) - D(a) iff all 7 Delta_S >= 0 (unit weights)
    """
    _validate_point3d(x, "x")
    _validate_point3d(anchor, "anchor")
    if weights_bps is not None:
        _validate_weights_bps(weights_bps)
    base_val = _eval_exact_int_fn(base, x, "base")
    anchor_donor_val = _eval_exact_int_fn(donor, anchor, "donor")
    x_donor_val = _eval_exact_int_fn(donor, x, "donor")
    deltas = mobius_decompose_3d(donor, x, anchor)
    added = 0
    detail: Dict[str, int] = {"base_val": base_val}
    for s in ALL_NONEMPTY_SUBSETS:
        d_s = deltas[s]
        clamped = d_s if d_s > 0 else 0
        if weights_bps is not None:
            w = weights_bps.get(s, 10000)
            contrib = (w * clamped) // 10000
        else:
            contrib = clamped
        key = "delta_" + "".join(str(i) for i in sorted(s))
        detail[key] = d_s
        detail["pos_" + key] = contrib
        added += contrib
    spliced = base_val + added
    detail["spliced_val"] = spliced
    detail["raw_mobius_reconstruction"] = anchor_donor_val + sum(deltas.values())
    detail["donor_val"] = x_donor_val
    return spliced, detail


@dataclass(frozen=True)
class ENode:
    op: str
    children: Tuple[int, ...] = ()

    def canonicalize(self, uf: "UnionFind") -> "ENode":
        return ENode(self.op, tuple(uf.find(c) for c in self.children))


class UnionFind:
    def __init__(self) -> None:
        self.parent: List[int] = []

    def make_set(self) -> int:
        eid = len(self.parent)
        self.parent.append(eid)
        return eid

    def find(self, x: int) -> int:
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def union(self, a: int, b: int) -> int:
        ra, rb = self.find(a), self.find(b)
        if ra == rb:
            return ra
        if ra < rb:
            self.parent[rb] = ra
            return ra
        self.parent[ra] = rb
        return rb


@dataclass
class EClassAnalysis:
    """
    Domain-specific lattice analysis:
      - const_val: exact integer value when constant-foldable
      - non_negative: expression is >= 0 (possibly via max0 clamping)
      - intrinsic_non_negative: expression is >= 0 WITHOUT relying on max0 clamping
    """
    const_val: Optional[int] = None
    non_negative: bool = False
    intrinsic_non_negative: bool = False

    def __post_init__(self) -> None:
        if self.intrinsic_non_negative and not self.non_negative:
            raise ValueError(
                "EClassAnalysis contradiction: intrinsic_non_negative requires non_negative=True"
            )
        if self.const_val is not None and self.const_val < 0 and self.non_negative:
            raise ValueError(
                f"EClassAnalysis contradiction: negative constant {self.const_val} cannot be non_negative"
            )

    def join(self, other: "EClassAnalysis") -> "EClassAnalysis":
        if (
            self.const_val is not None
            and other.const_val is not None
            and self.const_val != other.const_val
        ):
            raise ValueError(
                f"EClassAnalysis contradiction: conflicting constants {self.const_val} vs {other.const_val}"
            )
        c = self.const_val if self.const_val is not None else other.const_val
        inn = (
            self.intrinsic_non_negative
            or other.intrinsic_non_negative
            or (c is not None and c >= 0)
        )
        nn = self.non_negative or other.non_negative or inn
        if c is not None and c < 0 and nn:
            raise ValueError(
                f"EClassAnalysis contradiction: negative constant {c} cannot be non_negative"
            )
        return EClassAnalysis(const_val=c, non_negative=nn, intrinsic_non_negative=inn)


@dataclass
class EClass:
    eid: int
    nodes: Set[ENode] = field(default_factory=set)
    parents: Set[Tuple[ENode, int]] = field(default_factory=set)
    data: EClassAnalysis = field(default_factory=EClassAnalysis)


class EGraph:
    """Minimal, deterministic egg-style E-Graph with soundness-guarded Mobius rules."""

    def __init__(
        self,
        nonneg_symbols: Optional[Set[str]] = None,
        mobius_symbols: Tuple[str, ...] = CANONICAL_MOBIUS_SYMBOLS,
    ) -> None:
        if len(mobius_symbols) != 7 or len(set(mobius_symbols)) != 7:
            raise ValueError("mobius_symbols must be 7 distinct canonical marginal names")
        self.uf = UnionFind()
        self.classes: Dict[int, EClass] = {}
        self.hashcons: Dict[ENode, int] = {}
        self.worklist: List[int] = []
        self.nonneg_symbols: Set[str] = set(nonneg_symbols or ())
        self.mobius_symbols: Tuple[str, ...] = tuple(mobius_symbols)

    def find(self, eid: int) -> int:
        return self.uf.find(eid)

    def _make_analysis(self, node: ENode) -> EClassAnalysis:
        if node.op.startswith("const:"):
            val = int(node.op.split(":", 1)[1])
            ok = val >= 0
            return EClassAnalysis(const_val=val, non_negative=ok, intrinsic_non_negative=ok)
        if node.op in self.nonneg_symbols and len(node.children) == 0:
            return EClassAnalysis(const_val=None, non_negative=True, intrinsic_non_negative=True)
        if node.op == "max0" and len(node.children) == 1:
            c_data = self.classes[self.find(node.children[0])].data
            if c_data.const_val is not None:
                v = max(0, c_data.const_val)
                return EClassAnalysis(
                    const_val=v,
                    non_negative=True,
                    intrinsic_non_negative=(c_data.const_val >= 0),
                )
            return EClassAnalysis(
                const_val=None,
                non_negative=True,
                intrinsic_non_negative=c_data.intrinsic_non_negative,
            )
        if node.op == "add" and len(node.children) == 2:
            d0 = self.classes[self.find(node.children[0])].data
            d1 = self.classes[self.find(node.children[1])].data
            c = (
                (d0.const_val + d1.const_val)
                if (d0.const_val is not None and d1.const_val is not None)
                else None
            )
            inn = (d0.intrinsic_non_negative and d1.intrinsic_non_negative) or (
                c is not None and c >= 0
            )
            nn = (d0.non_negative and d1.non_negative) or inn
            return EClassAnalysis(const_val=c, non_negative=nn, intrinsic_non_negative=inn)
        if node.op == "sub" and len(node.children) == 2:
            d0 = self.classes[self.find(node.children[0])].data
            d1 = self.classes[self.find(node.children[1])].data
            c = (
                (d0.const_val - d1.const_val)
                if (d0.const_val is not None and d1.const_val is not None)
                else None
            )
            inn = c is not None and c >= 0
            return EClassAnalysis(const_val=c, non_negative=inn, intrinsic_non_negative=inn)
        if node.op == "mobius_sum7" and len(node.children) == 7:
            child_data = [self.classes[self.find(ch)].data for ch in node.children]
            c = (
                sum(d.const_val for d in child_data if d.const_val is not None)
                if all(d.const_val is not None for d in child_data)
                else None
            )
            inn = all(d.intrinsic_non_negative for d in child_data) or (
                c is not None and c >= 0
            )
            nn = all(d.non_negative for d in child_data) or inn
            return EClassAnalysis(const_val=c, non_negative=nn, intrinsic_non_negative=inn)
        return EClassAnalysis()

    def _is_unclamped_nonneg(self, eid: int) -> bool:
        """
        Inductive soundness guard for Rule R8 (M1 + M5 closure): returns True iff
        e-class eid has intrinsic_non_negative=True (never fabricated by max0 clamping
        or laundered via add(max0(d_neg), 0)).
        """
        r = self.find(eid)
        eclass = self.classes.get(r)
        return bool(eclass is not None and eclass.data.intrinsic_non_negative)

    def _matches_canonical_mobius_children(self, children: Tuple[int, ...]) -> bool:
        """
        Canonical marginal guard for Rule R8 (M6 closure): verifies that the 7 children
        belong to the 7 distinct canonical Mobius marginal e-classes (d0..d012) AND
        each is proven intrinsically non-negative.
        """
        if len(children) != 7:
            return False
        for idx, ch in enumerate(children):
            r = self.find(ch)
            eclass = self.classes.get(r)
            if eclass is None or not eclass.data.intrinsic_non_negative:
                return False
            if ENode(self.mobius_symbols[idx], ()) not in eclass.nodes:
                return False
        return True

    def add(self, node: ENode) -> int:
        cnode = node.canonicalize(self.uf)
        if cnode in self.hashcons:
            return self.find(self.hashcons[cnode])
        eid = self.uf.make_set()
        data = self._make_analysis(cnode)
        eclass = EClass(eid=eid, nodes={cnode}, parents=set(), data=data)
        self.classes[eid] = eclass
        self.hashcons[cnode] = eid
        for ch in cnode.children:
            self.classes[self.find(ch)].parents.add((cnode, eid))
        return eid

    def add_expr(self, expr: object) -> int:
        if isinstance(expr, str):
            return self.add(ENode(expr, ()))
        if _is_exact_int(expr):
            return self.add(ENode(f"const:{expr}", ()))
        if not isinstance(expr, tuple) or len(expr) == 0:
            raise TypeError("Expression must be str, exact int, or non-empty tuple")
        op = expr[0]
        if not isinstance(op, str):
            raise TypeError("Operator head must be str")
        children = tuple(self.add_expr(c) for c in expr[1:])
        return self.add(ENode(op, children))

    def merge(self, id1: int, id2: int) -> int:
        r1, r2 = self.find(id1), self.find(id2)
        if r1 == r2:
            return r1
        merged_data = self.classes[r1].data.join(self.classes[r2].data)
        root = self.uf.union(r1, r2)
        other = r2 if root == r1 else r1
        c_root = self.classes[root]
        c_other = self.classes.pop(other)
        c_root.nodes |= c_other.nodes
        c_root.parents |= c_other.parents
        c_root.data = merged_data
        self.worklist.append(root)
        return root

    def rebuild(self) -> int:
        merges = 0
        while self.worklist:
            todo = {self.find(e) for e in self.worklist}
            self.worklist.clear()
            for eid in sorted(todo):
                if eid not in self.classes:
                    continue
                merges += self._repair(eid)
        return merges

    def _repair(self, eid: int) -> int:
        eclass = self.classes[eid]
        new_parents: Dict[ENode, int] = {}
        merges = 0
        for pnode, peid in list(eclass.parents):
            self.hashcons.pop(pnode, None)
            cpnode = pnode.canonicalize(self.uf)
            cpeid = self.find(peid)
            self.hashcons[cpnode] = cpeid
            if cpnode in new_parents:
                prev_eid = self.find(new_parents[cpnode])
                if prev_eid != cpeid:
                    self.merge(prev_eid, cpeid)
                    merges += 1
            new_parents[cpnode] = self.find(cpeid)
        eclass.parents = {(n, self.find(e)) for n, e in new_parents.items()}
        canon_nodes = {n.canonicalize(self.uf) for n in eclass.nodes}
        eclass.nodes = canon_nodes
        for n in canon_nodes:
            eclass.data = eclass.data.join(self._make_analysis(n))
        return merges

    def saturate_mobius_rules(self, max_iters: int = 3) -> Dict[str, int]:
        stats = {
            "iters": 0,
            "rewrites_applied": 0,
            "rebuilds": 0,
            "r8_guarded_fires": 0,
            "r8_blocked": 0,
        }
        zero_id = self.add(ENode("const:0", ()))
        for it in range(max_iters):
            stats["iters"] = it + 1
            pending_merges: List[Tuple[int, int]] = []
            snapshot = list(self.classes.items())

            for eid, eclass in snapshot:
                if eclass.data.const_val is not None:
                    cid = self.add(ENode(f"const:{eclass.data.const_val}", ()))
                    if self.find(cid) != self.find(eid):
                        pending_merges.append((eid, cid))

                for node in list(eclass.nodes):
                    if node.op == "add" and len(node.children) == 2:
                        a, b = self.find(node.children[0]), self.find(node.children[1])
                        if a == self.find(zero_id):
                            pending_merges.append((eid, b))
                        if b == self.find(zero_id):
                            pending_merges.append((eid, a))
                        comm = self.add(ENode("add", (b, a)))
                        if self.find(comm) != self.find(eid):
                            pending_merges.append((eid, comm))
                        if a in self.classes:
                            for anode in list(self.classes[a].nodes):
                                if anode.op == "add" and len(anode.children) == 2:
                                    x1, y1 = anode.children
                                    rhs = self.add(
                                        ENode("add", (x1, self.add(ENode("add", (y1, b)))))
                                    )
                                    if self.find(rhs) != self.find(eid):
                                        pending_merges.append((eid, rhs))
                        if b in self.classes:
                            for bnode in list(self.classes[b].nodes):
                                if bnode.op == "add" and len(bnode.children) == 2:
                                    y1, z1 = bnode.children
                                    lhs = self.add(
                                        ENode("add", (self.add(ENode("add", (a, y1))), z1))
                                    )
                                    if self.find(lhs) != self.find(eid):
                                        pending_merges.append((eid, lhs))

                    elif node.op == "max0" and len(node.children) == 1:
                        c = self.find(node.children[0])
                        if c in self.classes and self.classes[c].data.non_negative:
                            if self.find(c) != self.find(eid):
                                pending_merges.append((eid, c))
                        if c in self.classes:
                            for cnode in list(self.classes[c].nodes):
                                if cnode.op == "max0":
                                    pending_merges.append((eid, c))
                        if c == self.find(zero_id):
                            pending_merges.append((eid, zero_id))

                    elif node.op == "mobius_sum7" and len(node.children) == 7:
                        if self._matches_canonical_mobius_children(node.children):
                            dx = self.add(ENode("D_x", ()))
                            da = self.add(ENode("D_a", ()))
                            fused = self.add(ENode("sub", (dx, da)))
                            if self.find(fused) != self.find(eid):
                                pending_merges.append((eid, fused))
                                stats["r8_guarded_fires"] += 1
                        else:
                            stats["r8_blocked"] += 1

            applied = 0
            for u, v in pending_merges:
                if self.find(u) != self.find(v):
                    self.merge(u, v)
                    applied += 1
            stats["rewrites_applied"] += applied
            if applied == 0:
                break
            self.rebuild()
            stats["rebuilds"] += 1
        return stats

    def extract_best(self, root_eid: int) -> Tuple[int, Tuple]:
        cost: Dict[int, int] = {}
        best_node: Dict[int, ENode] = {}
        for _ in range(len(self.classes) + 2):
            changed = False
            for eid, eclass in self.classes.items():
                for node in eclass.nodes:
                    if all(self.find(c) in cost for c in node.children):
                        c_val = 1 + sum(cost[self.find(c)] for c in node.children)
                        if eid not in cost or c_val < cost[eid]:
                            cost[eid] = c_val
                            best_node[eid] = node
                            changed = True
            if not changed:
                break

        def build(eid: int, seen: Set[int]) -> Tuple:
            r = self.find(eid)
            if r in seen or r not in best_node:
                raise ValueError(f"Cyclic or unextractable e-class: {r}")
            n = best_node[r]
            if not n.children:
                return (n.op,)
            return (n.op,) + tuple(build(c, seen | {r}) for c in n.children)

        r = self.find(root_eid)
        if r not in cost:
            raise ValueError(f"Root e-class {r} has no finite-cost extraction")
        return cost[r], build(r, set())

    def extract_diverse_variants(self, root_eid: int, limit: int = 12) -> List[Tuple]:
        variants: List[Tuple] = []
        seen_strs: Set[str] = set()

        def dfs(eid: int, depth: int, path: Set[int]) -> List[Tuple]:
            r = self.find(eid)
            if r in path or depth > 6:
                return []
            eclass = self.classes[r]
            out: List[Tuple] = []
            nodes_sorted = sorted(
                eclass.nodes, key=lambda n: (len(n.children), n.op, n.children)
            )
            for n in nodes_sorted:
                if not n.children:
                    out.append((n.op,))
                else:
                    child_opts = [dfs(c, depth + 1, path | {r})[:3] for c in n.children]
                    if any(not opts for opts in child_opts):
                        continue
                    for prod in itertools.product(*child_opts):
                        out.append((n.op,) + prod)
                        if len(out) >= limit * 2:
                            break
                if len(out) >= limit * 2:
                    break
            return out

        for tree in dfs(root_eid, 0, set()):
            s = repr(tree)
            if s not in seen_strs:
                seen_strs.add(s)
                variants.append(tree)
                if len(variants) >= limit:
                    break
        return variants


def ast_subtrees(tree: Tuple) -> Set[str]:
    if not isinstance(tree, tuple) or len(tree) == 0:
        raise ValueError("AST tree node must be a non-empty tuple")
    sigs: Set[str] = set()

    def walk(t: Tuple) -> str:
        if not isinstance(t, tuple) or len(t) == 0:
            raise ValueError("AST tree node must be a non-empty tuple")
        if len(t) == 1:
            s = str(t[0])
            sigs.add(s)
            return s
        child_s = [walk(c) for c in t[1:]]
        s = f"({t[0]} " + " ".join(child_s) + ")"
        sigs.add(s)
        sigs.add(f"op:{t[0]}/{len(t)-1}")
        return s

    walk(tree)
    return sigs


def jaccard_ast_kernel(t1: Tuple, t2: Tuple) -> float:
    s1, s2 = ast_subtrees(t1), ast_subtrees(t2)
    if not s1 and not s2:
        return 1.0
    return len(s1 & s2) / float(len(s1 | s2))


def jacobi_eigenvalues_symmetric(
    mat: List[List[float]], max_sweeps: int = 100, tol: float = 1e-12
) -> List[float]:
    n = len(mat)
    if n == 0:
        return []
    if n == 1:
        return [float(mat[0][0])]
    a = [row[:] for row in mat]
    for _ in range(max_sweeps):
        max_off = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                if abs(a[i][j]) > max_off:
                    max_off = abs(a[i][j])
                    p, q = i, j
        if max_off < tol:
            break
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        if abs(app - aqq) < 1e-15:
            theta = math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * apq, aqq - app)
        c, s = math.cos(theta), math.sin(theta)
        for i in range(n):
            if i != p and i != q:
                aip, aiq = a[i][p], a[i][q]
                a[i][p] = a[p][i] = c * aip - s * aiq
                a[i][q] = a[q][i] = s * aip + c * aiq
        a[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        a[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        a[p][q] = a[q][p] = 0.0
    return [a[i][i] for i in range(n)]


def vendi_score_from_trees(trees: Sequence[Tuple]) -> float:
    n = len(trees)
    if n == 0:
        return 0.0
    for t in trees:
        ast_subtrees(t)
    if n == 1:
        return 1.0
    k_mat = [[jaccard_ast_kernel(trees[i], trees[j]) for j in range(n)] for i in range(n)]
    eigs = jacobi_eigenvalues_symmetric(k_mat)
    for lam in eigs:
        if not math.isfinite(lam) or lam < -1e-9:
            raise ValueError(f"Non-PSD or non-finite Gram eigenvalue detected: {lam}")
    entropy = 0.0
    for lam in eigs:
        p = lam / float(n)
        if p > 1e-12:
            entropy -= p * math.log(p)
    return math.exp(entropy)


def alpess_base_tariff_cents(p: Point3D) -> int:
    d_km, w_kg, k_cas = p
    return 1500 + 35 * d_km + 2 * w_kg + 100 * k_cas


def alpess_supermodular_donor_cents(p: Point3D) -> int:
    d_km, w_kg, k_cas = p
    return (
        20 * d_km
        + 3 * w_kg
        + 150 * k_cas
        + (d_km * w_kg) // 100
        + 5 * d_km * k_cas
        + (w_kg * k_cas) // 10
        + (d_km * w_kg * k_cas) // 500
    )


def alpess_mixed_sign_donor_cents(p: Point3D) -> int:
    d_km, w_kg, k_cas = p
    return (
        25 * d_km
        + 4 * w_kg
        + 120 * k_cas
        - (d_km * w_kg) // 50
        + 6 * d_km * k_cas
    )


def run_benchmark() -> Dict[str, object]:
    anchor: Point3D = (50, 500, 3)
    test_points: List[Point3D] = [
        anchor,
        (50, 750, 3),
        (80, 500, 3),
        (50, 500, 5),
        (80, 750, 3),
        (80, 750, 5),
        (40, 400, 2),
    ]
    supermod_rows = []
    for pt in test_points:
        sp, det = op_mobius_marginal_delta_splice(
            alpess_base_tariff_cents, alpess_supermodular_donor_cents, pt, anchor
        )
        supermod_rows.append({
            "point": pt,
            "base_usd": round(det["base_val"] / 100.0, 2),
            "spliced_usd": round(sp / 100.0, 2),
            "exact_mobius_recon": det["raw_mobius_reconstruction"] == det["donor_val"],
            "non_degrading": sp >= det["base_val"],
        })

    eg_super = EGraph(nonneg_symbols={"d0", "d1", "d2", "d01", "d02", "d12", "d012"})
    clamped_sum = (
        "add",
        "B_x",
        (
            "mobius_sum7",
            ("max0", "d0"),
            ("max0", "d1"),
            ("max0", "d2"),
            ("max0", "d01"),
            ("max0", "d02"),
            ("max0", "d12"),
            ("max0", "d012"),
        ),
    )
    root_super = eg_super.add_expr(clamped_sum)
    expanded_sum = (
        "add",
        "B_x",
        (
            "add",
            ("max0", "d0"),
            (
                "add",
                ("max0", "d1"),
                (
                    "add",
                    ("max0", "d2"),
                    (
                        "add",
                        ("max0", "d01"),
                        (
                            "add",
                            ("max0", "d02"),
                            ("add", ("max0", "d12"), ("max0", "d012")),
                        ),
                    ),
                ),
            ),
        ),
    )
    eg_super.merge(root_super, eg_super.add_expr(expanded_sum))
    eg_super.rebuild()
    sat_stats = eg_super.saturate_mobius_rules(max_iters=4)
    best_cost, best_ast = eg_super.extract_best(root_super)
    diverse_variants = eg_super.extract_diverse_variants(root_super, limit=12)
    vs_score = vendi_score_from_trees(diverse_variants)

    eg_1d = EGraph(nonneg_symbols={"d1"})
    slice_expr = (
        "add",
        "B_x",
        (
            "add",
            ("max0", 0),
            (
                "add",
                ("max0", "d1"),
                (
                    "add",
                    ("max0", 0),
                    (
                        "add",
                        ("max0", 0),
                        ("add", ("max0", 0), ("add", ("max0", 0), ("max0", 0))),
                    ),
                ),
            ),
        ),
    )
    root_1d = eg_1d.add_expr(slice_expr)
    sat_1d = eg_1d.saturate_mobius_rules(max_iters=6)
    best_cost_1d, best_ast_1d = eg_1d.extract_best(root_1d)

    return {
        "anchor": anchor,
        "supermodular_rows": supermod_rows,
        "egraph_supermodular": {
            "saturation_stats": sat_stats,
            "initial_ast_nodes": 17,
            "extracted_best_cost": best_cost,
            "extracted_best_ast": best_ast,
            "diverse_variant_count": len(diverse_variants),
            "vendi_score_vs1": round(vs_score, 4),
            "vendi_gate_ge_3_0": vs_score >= 3.0,
        },
        "egraph_1d_reduction": {
            "saturation_stats": sat_1d,
            "initial_ast_nodes": 22,
            "extracted_best_cost": best_cost_1d,
            "extracted_best_ast": best_ast_1d,
        },
    }


if __name__ == "__main__":
    print(json.dumps(run_benchmark(), indent=2))
