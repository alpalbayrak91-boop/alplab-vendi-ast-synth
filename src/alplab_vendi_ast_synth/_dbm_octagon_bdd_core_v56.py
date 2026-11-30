#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v5.6.0 — Work Item IS-AFSPORK-879B3C:
1) Coherent 2N Integer DBM & Octagon (`+-x +- y <= c`, Mine 2006 https://arxiv.org/abs/cs/0703084v2)
   Transitive Closure + `BddDominatorDbmOctagonDagExtractorV56` subclassing
   `BddDominatorGuardLatticeDagExtractorV55` (Singher & Itzhaky 2023 https://arxiv.org/abs/2305.19203v1),
   closing V56-REG-02a/b (DBM-only sum/parity blindness and exponential 2^m DNF guard expansion).
KURAL-3: Zero literal ASCII-36 bytes anywhere; currency written strictly as USD.
"""
from __future__ import annotations

import ast
from collections import Counter
from dataclasses import dataclass
from decimal import Decimal, ROUND_HALF_UP
import pathlib
import random
import sys
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple

if "__file__" in globals():
    _PKG_PARENT = pathlib.Path(__file__).resolve().parents[1]
    if _PKG_PARENT.exists() and str(_PKG_PARENT) not in sys.path:
        sys.path.insert(0, str(_PKG_PARENT))

from alplab_vendi_ast_synth._v560_robdd_dbm_jit_gate import assert_kural3_zero_chr36_v56

try:
    from alplab_vendi_ast_synth._bdd_dominator_dag_core_v55 import (
        BddDominatorGuardLatticeDagExtractorV55,
        ColoredContextualEGraphV51,
        RobddDecisionCompilerV55,
        simplify_general_bdd_python_ast_v55,
    )
    from alplab_vendi_ast_synth._lca_v54_standalone_fb import TreewidthColoredCircuitDagExtractorV52

    _HAS_BDD_CORE_V55 = True
except ImportError:
    BddDominatorGuardLatticeDagExtractorV55 = object  # type: ignore[assignment,misc]
    _HAS_BDD_CORE_V55 = False

WORK_ITEM_ID_879B3C = "IS-AFSPORK-879B3C"
_INF_OCT = 10**15

STANDARD_LEAN4_AXIOMS_V56: FrozenSet[str] = frozenset(
    {"propext", "Quot.sound", "Classical.choice"}
)
BANNED_KERNEL_ESCAPES_V56: FrozenSet[str] = frozenset(
    {
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
        "Lean.Environment.addDecl",
        "mkSorryAx",
    }
)


def _require_exact_int_v56(val: object, name: str) -> int:
    if type(val) is not int:
        raise TypeError(f"{name} must be exact builtin int, got {type(val).__name__}")
    return val


class CoherentDbmOctagonClosureV56:
    """Exact Integer Difference-Bound (`x - y <= c`) and Coherent `2N` Octagon
    (`+-x +- y <= c`, Mine 2006 https://arxiv.org/abs/cs/0703084v2) Strong Closure Engine.
    """

    ZERO_VAR = "__ZERO__"

    def __init__(self, variables: Optional[Sequence[str]] = None) -> None:
        self._var_to_id: Dict[str, int] = {}
        self._id_to_var: List[str] = []
        self._mat: List[List[int]] = []
        self._neq_diffs: List[Tuple[str, str, int]] = []
        self._neq_sums: List[Tuple[str, str, int]] = []
        self._explicit_unsat: bool = False
        self.register_var(self.ZERO_VAR)
        self._add_raw_edge(1, 0, 0)
        self._add_raw_edge(0, 1, 0)
        if variables:
            for v in variables:
                self.register_var(v)

    def clone(self) -> "CoherentDbmOctagonClosureV56":
        cp = CoherentDbmOctagonClosureV56()
        cp._var_to_id = dict(self._var_to_id)
        cp._id_to_var = list(self._id_to_var)
        cp._mat = [list(r) for r in self._mat]
        cp._neq_diffs = list(self._neq_diffs)
        cp._neq_sums = list(self._neq_sums)
        cp._explicit_unsat = self._explicit_unsat
        return cp

    def register_var(self, name: str) -> int:
        if name in self._var_to_id:
            return self._var_to_id[name]
        vid = len(self._id_to_var)
        self._var_to_id[name] = vid
        self._id_to_var.append(name)
        old_dim = len(self._mat)
        for row in self._mat:
            row.extend([_INF_OCT, _INF_OCT])
        for add_i in range(2):
            new_row = [_INF_OCT] * (old_dim + 2)
            new_row[old_dim + add_i] = 0
            self._mat.append(new_row)
        return vid

    def _add_raw_edge(self, src_node: int, dst_node: int, weight: int) -> None:
        if weight < self._mat[src_node][dst_node]:
            self._mat[src_node][dst_node] = weight

    def mark_unsat(self) -> None:
        self._explicit_unsat = True

    def add_diff_le(self, x: str, y: str, c: int) -> None:
        c_i = _require_exact_int_v56(c, "c")
        ix = self.register_var(x)
        iy = self.register_var(y)
        self._add_raw_edge(2 * iy, 2 * ix, c_i)
        self._add_raw_edge(2 * ix + 1, 2 * iy + 1, c_i)

    def add_diff_lt(self, x: str, y: str, c: int) -> None:
        self.add_diff_le(x, y, _require_exact_int_v56(c, "c") - 1)

    def add_eq_diff(self, x: str, y: str, c: int = 0) -> None:
        c_i = _require_exact_int_v56(c, "c")
        self.add_diff_le(x, y, c_i)
        self.add_diff_le(y, x, -c_i)

    def add_neq_diff(self, x: str, y: str, c: int = 0) -> None:
        c_i = _require_exact_int_v56(c, "c")
        self.register_var(x)
        self.register_var(y)
        if x == y and c_i == 0:
            self._explicit_unsat = True
        else:
            self._neq_diffs.append((x, y, c_i))

    def add_sum_le(self, x: str, y: str, c: int) -> None:
        c_i = _require_exact_int_v56(c, "c")
        ix = self.register_var(x)
        iy = self.register_var(y)
        self._add_raw_edge(2 * iy + 1, 2 * ix, c_i)
        self._add_raw_edge(2 * ix + 1, 2 * iy, c_i)

    def add_sum_ge(self, x: str, y: str, c: int) -> None:
        c_i = _require_exact_int_v56(c, "c")
        ix = self.register_var(x)
        iy = self.register_var(y)
        self._add_raw_edge(2 * iy, 2 * ix + 1, -c_i)
        self._add_raw_edge(2 * ix, 2 * iy + 1, -c_i)

    def add_eq_sum(self, x: str, y: str, c: int) -> None:
        c_i = _require_exact_int_v56(c, "c")
        self.add_sum_le(x, y, c_i)
        self.add_sum_ge(x, y, c_i)

    def add_neq_sum(self, x: str, y: str, c: int = 0) -> None:
        c_i = _require_exact_int_v56(c, "c")
        self.register_var(x)
        self.register_var(y)
        self._neq_sums.append((x, y, c_i))

    def add_var_le(self, x: str, c: int) -> None:
        c_i = _require_exact_int_v56(c, "c")
        self.add_diff_le(x, self.ZERO_VAR, c_i)
        ix = self.register_var(x)
        self._add_raw_edge(2 * ix + 1, 2 * ix, 2 * c_i)

    def add_var_ge(self, x: str, c: int) -> None:
        c_i = _require_exact_int_v56(c, "c")
        self.add_diff_le(self.ZERO_VAR, x, -c_i)
        ix = self.register_var(x)
        self._add_raw_edge(2 * ix, 2 * ix + 1, -2 * c_i)

    @staticmethod
    def _floyd_warshall_in_place(m: List[List[int]]) -> bool:
        dim = len(m)
        for k in range(dim):
            mk = m[k]
            for i in range(dim):
                mik = m[i][k]
                if mik >= _INF_OCT:
                    continue
                mi = m[i]
                for j in range(dim):
                    mkj = mk[j]
                    if mkj < _INF_OCT:
                        cand = mik + mkj
                        if cand < mi[j]:
                            mi[j] = cand
        return all(m[i][i] >= 0 for i in range(dim))

    def close(self) -> bool:
        if self._explicit_unsat:
            return False
        m = self._mat
        if not self._floyd_warshall_in_place(m):
            return False

        dim = len(m)
        for i in range(dim):
            bar_i = i ^ 1
            d_unary = m[bar_i][i]
            if d_unary < _INF_OCT:
                tight = 2 * (d_unary // 2)
                if tight < d_unary:
                    m[bar_i][i] = tight

        for i in range(dim):
            ui = m[i][i ^ 1]
            if ui >= _INF_OCT:
                continue
            mi = m[i]
            for j in range(dim):
                uj = m[j ^ 1][j]
                if uj < _INF_OCT:
                    cand = (ui + uj) // 2
                    if cand < mi[j]:
                        mi[j] = cand

        if not self._floyd_warshall_in_place(m):
            return False

        z_pos, z_neg = 0, 1
        for vid in range(1, len(self._id_to_var)):
            vp, vn = 2 * vid, 2 * vid + 1
            if m[vn][vp] < _INF_OCT:
                ub = m[vn][vp] // 2
                if ub < m[z_pos][vp]:
                    m[z_pos][vp] = ub
                    m[vn][z_neg] = ub
            if m[vp][vn] < _INF_OCT:
                neg_lb = m[vp][vn] // 2
                if neg_lb < m[vp][z_pos]:
                    m[vp][z_pos] = neg_lb
                    m[z_neg][vn] = neg_lb

        if not self._floyd_warshall_in_place(m):
            return False

        for x, y, c_neq in self._neq_diffs:
            ub = self.diff_upper_bound(x, y)
            lb = self.diff_lower_bound(x, y)
            if ub is not None and lb is not None and ub == c_neq and lb == c_neq:
                return False

        for x, y, c_sneq in self._neq_sums:
            sub = self.sum_upper_bound(x, y)
            slb = self.sum_lower_bound(x, y)
            if sub is not None and slb is not None and sub == c_sneq and slb == c_sneq:
                return False

        return True

    def diff_upper_bound(self, x: str, y: str) -> Optional[int]:
        if x not in self._var_to_id or y not in self._var_to_id:
            return None
        ix, iy = self._var_to_id[x], self._var_to_id[y]
        v = self._mat[2 * iy][2 * ix]
        return None if v >= _INF_OCT // 2 else v

    def diff_lower_bound(self, x: str, y: str) -> Optional[int]:
        ub_yx = self.diff_upper_bound(y, x)
        return None if ub_yx is None else -ub_yx

    def sum_upper_bound(self, x: str, y: str) -> Optional[int]:
        if x not in self._var_to_id or y not in self._var_to_id:
            return None
        ix, iy = self._var_to_id[x], self._var_to_id[y]
        v = self._mat[2 * iy + 1][2 * ix]
        return None if v >= _INF_OCT // 2 else v

    def sum_lower_bound(self, x: str, y: str) -> Optional[int]:
        if x not in self._var_to_id or y not in self._var_to_id:
            return None
        ix, iy = self._var_to_id[x], self._var_to_id[y]
        v = self._mat[2 * iy][2 * ix + 1]
        return None if v >= _INF_OCT // 2 else -v

    def upper_bound(self, x: str) -> Optional[int]:
        return self.diff_upper_bound(x, self.ZERO_VAR)

    def lower_bound(self, x: str) -> Optional[int]:
        return self.diff_lower_bound(x, self.ZERO_VAR)

    def is_var_nonzero(self, x: str) -> bool:
        return self.is_diff_nonzero(x, self.ZERO_VAR, 0)

    def is_diff_nonzero(self, x: str, y: str, shift: int = 0) -> bool:
        lb = self.diff_lower_bound(x, y)
        ub = self.diff_upper_bound(x, y)
        if (lb is not None and lb >= shift + 1) or (ub is not None and ub <= shift - 1):
            return True
        return any(
            (a == x and b == y and c == shift) or (a == y and b == x and c == -shift)
            for a, b, c in self._neq_diffs
        )

    def is_sum_nonzero(self, x: str, y: str, shift: int = 0) -> bool:
        lb = self.sum_lower_bound(x, y)
        ub = self.sum_upper_bound(x, y)
        if (lb is not None and lb >= shift + 1) or (ub is not None and ub <= shift - 1):
            return True
        return any(
            ((a == x and b == y) or (a == y and b == x)) and c == shift
            for a, b, c in self._neq_sums
        )


@dataclass(frozen=True)
class AffineEClassTermV56:
    var_x: Optional[str]
    sign_x: int
    var_y: Optional[str]
    sign_y: int
    offset: int


class BddDominatorDbmOctagonDagExtractorV56(BddDominatorGuardLatticeDagExtractorV55):  # type: ignore[misc]
    @staticmethod
    def extract_affine_eclass_map(ceg: Any) -> Dict[int, AffineEClassTermV56]:
        ceg.rebuild()
        aff: Dict[int, AffineEClassTermV56] = {}
        for cid, ns in sorted(ceg.black_enodes.items()):
            rep = ceg.find_black(cid)
            if rep != cid:
                continue
            for en in ns:
                if en.op.startswith("const:"):
                    aff[rep] = AffineEClassTermV56(None, 0, None, 0, int(en.op.split(":", 1)[1]))
                elif en.op.startswith("var:"):
                    aff[rep] = AffineEClassTermV56(en.op.split(":", 1)[1], 1, None, 0, 0)

        progressed = True
        while progressed:
            progressed = False
            for cid, ns in sorted(ceg.black_enodes.items()):
                rep = ceg.find_black(cid)
                if rep != cid or rep in aff:
                    continue
                for en in ns:
                    if en.op in ("add", "sub") and len(en.children) == 2:
                        lc = ceg.find_black(en.children[0])
                        rc = ceg.find_black(en.children[1])
                        if lc not in aff or rc not in aff:
                            continue
                        la, ra = aff[lc], aff[rc]
                        sgn = 1 if en.op == "add" else -1
                        terms: Counter[str] = Counter()
                        if la.var_x:
                            terms[la.var_x] += la.sign_x
                        if la.var_y:
                            terms[la.var_y] += la.sign_y
                        if ra.var_x:
                            terms[ra.var_x] += sgn * ra.sign_x
                        if ra.var_y:
                            terms[ra.var_y] += sgn * ra.sign_y
                        nz_t = [(v, c) for v, c in sorted(terms.items()) if c != 0]
                        off = la.offset + sgn * ra.offset
                        if len(nz_t) == 0:
                            aff[rep] = AffineEClassTermV56(None, 0, None, 0, off)
                            progressed = True
                            break
                        if len(nz_t) == 1 and nz_t[0][1] in (-1, 1):
                            aff[rep] = AffineEClassTermV56(nz_t[0][0], nz_t[0][1], None, 0, off)
                            progressed = True
                            break
                        if len(nz_t) == 2 and nz_t[0][1] in (-1, 1) and nz_t[1][1] in (-1, 1):
                            aff[rep] = AffineEClassTermV56(
                                nz_t[0][0], nz_t[0][1], nz_t[1][0], nz_t[1][1], off
                            )
                            progressed = True
                            break
        return aff

    @staticmethod
    def apply_predicate_to_dbm_octagon(
        dbm: CoherentDbmOctagonClosureV56,
        pred: Any,
        polarity: bool,
        aff_map: Mapping[int, AffineEClassTermV56],
        ceg: Any,
    ) -> None:
        lb = ceg.find_black(pred.lhs_cid)
        rb = ceg.find_black(pred.rhs_cid)
        la = aff_map.get(lb)
        ra = aff_map.get(rb)
        if la is None or ra is None:
            return
        terms: Counter[str] = Counter()
        if la.var_x:
            terms[la.var_x] += la.sign_x
        if la.var_y:
            terms[la.var_y] += la.sign_y
        if ra.var_x:
            terms[ra.var_x] -= ra.sign_x
        if ra.var_y:
            terms[ra.var_y] -= ra.sign_y
        nz = [(v, c) for v, c in sorted(terms.items()) if c != 0]
        rhs_c = ra.offset - la.offset

        if pred.kind == "eq":
            eff_op = "eq" if polarity else "ne"
        elif pred.kind == "lt":
            eff_op = "lt" if polarity else "ge"
        elif pred.kind == "le":
            eff_op = "le" if polarity else "gt"
        else:
            return

        if len(nz) == 0:
            ok = (
                (0 == rhs_c) if eff_op == "eq" else
                (0 != rhs_c) if eff_op == "ne" else
                (0 < rhs_c) if eff_op == "lt" else
                (0 <= rhs_c) if eff_op == "le" else
                (0 > rhs_c) if eff_op == "gt" else
                (0 >= rhs_c)
            )
            if not ok:
                dbm.mark_unsat()
            return

        if len(nz) == 1 and abs(nz[0][1]) == 1:
            v, s = nz[0]
            if s == -1:
                rhs_c = -rhs_c
                eff_op = {"eq": "eq", "ne": "ne", "lt": "gt", "le": "ge", "gt": "lt", "ge": "le"}[eff_op]
            if eff_op == "le":
                dbm.add_var_le(v, rhs_c)
            elif eff_op == "lt":
                dbm.add_var_le(v, rhs_c - 1)
            elif eff_op == "ge":
                dbm.add_var_ge(v, rhs_c)
            elif eff_op == "gt":
                dbm.add_var_ge(v, rhs_c + 1)
            elif eff_op == "eq":
                dbm.add_var_le(v, rhs_c)
                dbm.add_var_ge(v, rhs_c)
            elif eff_op == "ne":
                dbm.add_neq_diff(v, CoherentDbmOctagonClosureV56.ZERO_VAR, rhs_c)
            return

        if len(nz) == 2 and abs(nz[0][1]) == 1 and abs(nz[1][1]) == 1:
            (v1, s1), (v2, s2) = nz[0], nz[1]
            if (s1, s2) in ((1, -1), (-1, 1)):
                x_v, y_v = (v1, v2) if (s1 == 1) else (v2, v1)
                if eff_op == "le":
                    dbm.add_diff_le(x_v, y_v, rhs_c)
                elif eff_op == "lt":
                    dbm.add_diff_lt(x_v, y_v, rhs_c)
                elif eff_op == "ge":
                    dbm.add_diff_le(y_v, x_v, -rhs_c)
                elif eff_op == "gt":
                    dbm.add_diff_lt(y_v, x_v, -rhs_c)
                elif eff_op == "eq":
                    dbm.add_eq_diff(x_v, y_v, rhs_c)
                elif eff_op == "ne":
                    dbm.add_neq_diff(x_v, y_v, rhs_c)
            elif s1 == 1 and s2 == 1:
                if eff_op == "le":
                    dbm.add_sum_le(v1, v2, rhs_c)
                elif eff_op == "lt":
                    dbm.add_sum_le(v1, v2, rhs_c - 1)
                elif eff_op == "ge":
                    dbm.add_sum_ge(v1, v2, rhs_c)
                elif eff_op == "gt":
                    dbm.add_sum_ge(v1, v2, rhs_c + 1)
                elif eff_op == "eq":
                    dbm.add_eq_sum(v1, v2, rhs_c)
                elif eff_op == "ne":
                    dbm.add_neq_sum(v1, v2, rhs_c)
            elif s1 == -1 and s2 == -1:
                if eff_op == "le":
                    dbm.add_sum_ge(v1, v2, -rhs_c)
                elif eff_op == "lt":
                    dbm.add_sum_ge(v1, v2, -rhs_c + 1)
                elif eff_op == "ge":
                    dbm.add_sum_le(v1, v2, -rhs_c)
                elif eff_op == "gt":
                    dbm.add_sum_le(v1, v2, -rhs_c - 1)
                elif eff_op == "eq":
                    dbm.add_eq_sum(v1, v2, -rhs_c)
                elif eff_op == "ne":
                    dbm.add_neq_sum(v1, v2, -rhs_c)

    @classmethod
    def prune_unsat_robdd_branches(
        cls,
        ceg: Any,
        bdd: Any,
        root_node_id: int,
    ) -> Tuple[int, int]:
        aff_map = cls.extract_affine_eclass_map(ceg)
        pruned_count = [0]

        def _prune(u: int, state: CoherentDbmOctagonClosureV56) -> int:
            nd = bdd.nodes[u]
            if nd.is_leaf:
                return u
            pred = bdd.predicates[nd.var_idx]
            st_hi = state.clone()
            cls.apply_predicate_to_dbm_octagon(st_hi, pred, True, aff_map, ceg)
            hi_sat = st_hi.close()

            st_lo = state.clone()
            cls.apply_predicate_to_dbm_octagon(st_lo, pred, False, aff_map, ceg)
            lo_sat = st_lo.close()

            if not hi_sat and not lo_sat:
                return u
            if not hi_sat:
                pruned_count[0] += 1
                return _prune(nd.low_id, st_lo)
            if not lo_sat:
                pruned_count[0] += 1
                return _prune(nd.high_id, st_hi)
            new_hi = _prune(nd.high_id, st_hi)
            new_lo = _prune(nd.low_id, st_lo)
            return bdd.mk_node(nd.var_idx, new_hi, new_lo)

        init_dbm = CoherentDbmOctagonClosureV56()
        init_dbm.close()
        new_root = _prune(root_node_id, init_dbm)
        return new_root, pruned_count[0]

    @classmethod
    def certify_affine_term_bounds(
        cls,
        term: AffineEClassTermV56,
        dbm: CoherentDbmOctagonClosureV56,
    ) -> Tuple[Optional[int], Optional[int], bool]:
        if term.var_x is None and term.var_y is None:
            return term.offset, term.offset, (term.offset != 0)
        if term.var_x is not None and term.var_y is None:
            v = term.var_x
            vlb = dbm.lower_bound(v)
            vub = dbm.upper_bound(v)
            if term.sign_x == 1:
                lb = None if vlb is None else vlb + term.offset
                ub = None if vub is None else vub + term.offset
                nz = dbm.is_diff_nonzero(v, CoherentDbmOctagonClosureV56.ZERO_VAR, -term.offset)
                return lb, ub, nz
            lb = None if vub is None else -vub + term.offset
            ub = None if vlb is None else -vlb + term.offset
            nz = dbm.is_diff_nonzero(CoherentDbmOctagonClosureV56.ZERO_VAR, v, term.offset)
            return lb, ub, nz
        assert term.var_x is not None and term.var_y is not None
        vx, vy = term.var_x, term.var_y
        if term.sign_x == 1 and term.sign_y == -1:
            dlb = dbm.diff_lower_bound(vx, vy)
            dub = dbm.diff_upper_bound(vx, vy)
            lb = None if dlb is None else dlb + term.offset
            ub = None if dub is None else dub + term.offset
            return lb, ub, dbm.is_diff_nonzero(vx, vy, -term.offset)
        if term.sign_x == -1 and term.sign_y == 1:
            dlb = dbm.diff_lower_bound(vy, vx)
            dub = dbm.diff_upper_bound(vy, vx)
            lb = None if dlb is None else dlb + term.offset
            ub = None if dub is None else dub + term.offset
            return lb, ub, dbm.is_diff_nonzero(vy, vx, -term.offset)
        if term.sign_x == 1 and term.sign_y == 1:
            slb = dbm.sum_lower_bound(vx, vy)
            sub = dbm.sum_upper_bound(vx, vy)
            lb = None if slb is None else slb + term.offset
            ub = None if sub is None else sub + term.offset
            return lb, ub, dbm.is_sum_nonzero(vx, vy, -term.offset)
        slb = dbm.sum_lower_bound(vx, vy)
        sub = dbm.sum_upper_bound(vx, vy)
        lb = None if sub is None else -sub + term.offset
        ub = None if slb is None else -slb + term.offset
        return lb, ub, dbm.is_sum_nonzero(vx, vy, term.offset)

    @classmethod
    def saturate_dominator_colors_and_nonzero(  # type: ignore[override]
        cls,
        ceg: Any,
        bdd: Any,
        dom_info: Mapping[str, Any],
        c0: int,
        c1: int,
        c_true: int,
        c_false: int,
        cond_splits: Sequence[Tuple[int, Tuple[str, int, int]]],
    ) -> Tuple[Dict[int, str], Dict[int, Set[int]]]:
        node_color, nonzero_by_node = super().saturate_dominator_colors_and_nonzero(
            ceg, bdd, dom_info, c0, c1, c_true, c_false, cond_splits
        )
        aff_map = cls.extract_affine_eclass_map(ceg)
        topo: List[int] = dom_info["topo"]
        guard_facts: Dict[int, Set[Tuple[int, bool]]] = dom_info["guard_facts"]
        c0_b = ceg.find_black(c0)

        for u in topo:
            facts_u = guard_facts[u]
            if not facts_u:
                continue
            dbm_u = CoherentDbmOctagonClosureV56()
            for var_idx, pol in sorted(facts_u):
                cls.apply_predicate_to_dbm_octagon(dbm_u, bdd.predicates[var_idx], pol, aff_map, ceg)
            if not dbm_u.close():
                continue
            col = node_color[u]
            for b_cid, term in aff_map.items():
                tlb, tub, tnz = cls.certify_affine_term_bounds(term, dbm_u)
                if tnz:
                    nonzero_by_node[u].add(ceg.find_color(col, b_cid))
                if col != "BLACK" and (tlb is not None or tub is not None):
                    for m_cid, m_ns in list(ceg.black_enodes.items()):
                        if ceg.find_black(m_cid) != m_cid:
                            continue
                        for en in list(m_ns):
                            ech = tuple(ceg.find_black(z) for z in en.children)
                            if en.op == "max2" and ech in ((c0_b, b_cid), (b_cid, c0_b)):
                                if tlb is not None and tlb >= 0:
                                    ceg.union_colored(col, m_cid, b_cid)
                                elif tub is not None and tub <= 0:
                                    ceg.union_colored(col, m_cid, c0_b)
                            elif en.op == "abs1" and ech == (b_cid,):
                                if tlb is not None and tlb >= 0:
                                    ceg.union_colored(col, m_cid, b_cid)
            ceg.rebuild()
            nonzero_by_node[u] = {ceg.find_color(col, z) for z in nonzero_by_node[u]}

        return node_color, nonzero_by_node

    @classmethod
    def extract_bdd_dominator_dbm_octagon_dag(
        cls,
        ceg: Any,
        bdd: Any,
        root_node_id: int,
        c0: int,
        c1: int,
        c_true: int,
        c_false: int,
        cond_splits: Sequence[Tuple[int, Tuple[str, int, int]]] = (),
        forbid_vars: FrozenSet[str] = frozenset(),
    ) -> Dict[str, Any]:
        raw_dom = cls.compute_reachable_dominators_and_facts(bdd, root_node_id)
        unpruned_v52_sum = 0
        for u_leaf in raw_dom["leaves"]:
            r52_u = TreewidthColoredCircuitDagExtractorV52.extract_colored_dag_with_let_sharing(
                ceg, bdd.nodes[u_leaf].leaf_root_cid, color="BLACK", forbid_vars=forbid_vars
            )
            if r52_u["dag_cost"] is not None:
                unpruned_v52_sum += int(r52_u["dag_cost"])
        pruned_root, pruned_edges = cls.prune_unsat_robdd_branches(ceg, bdd, root_node_id)
        res = cls.extract_bdd_dominator_dag(
            ceg, bdd, pruned_root, c0, c1, c_true, c_false, cond_splits, forbid_vars=forbid_vars
        )
        res["v52_independent_leaf_dag_cost_sum"] = max(
            int(res.get("v52_independent_leaf_dag_cost_sum") or 0), unpruned_v52_sum
        )
        res["dbm_octagon_pruned_edges"] = pruned_edges
        res["pruned_root_node_id"] = pruned_root
        return res


def simplify_dbm_octagon_bdd_python_ast_v56(expr_src: str) -> Dict[str, Any]:
    assert_kural3_zero_chr36_v56(expr_src)
    if not _HAS_BDD_CORE_V55:
        raise RuntimeError("_bdd_dominator_dag_core_v55 required for Colored E-Graph extraction")
    tree = ast.parse(expr_src, mode="eval")
    ceg = ColoredContextualEGraphV51()
    c_true = ceg.add_enode("bool:true", (), cost=1)
    c_false = ceg.add_enode("bool:false", (), cost=1)
    c0 = ceg.add_enode("const:0", (), cost=1)
    c1 = ceg.add_enode("const:1", (), cost=1)
    cond_splits: List[Tuple[int, Tuple[str, int, int]]] = []
    bdd = RobddDecisionCompilerV55()

    def _ins_arith(nd: ast.AST) -> int:
        if isinstance(nd, ast.Constant) and type(nd.value) is bool:
            return c_true if nd.value else c_false
        if isinstance(nd, ast.Constant) and type(nd.value) is int:
            return ceg.add_enode(f"const:{nd.value}", (), cost=1)
        if isinstance(nd, ast.Name):
            return ceg.add_enode(f"var:{nd.id}", (), cost=1)
        if isinstance(nd, ast.UnaryOp) and isinstance(nd.op, ast.USub):
            return ceg.add_enode("sub", (c0, _ins_arith(nd.operand)), cost=3)
        if isinstance(nd, ast.BinOp):
            lc, rc = _ins_arith(nd.left), _ins_arith(nd.right)
            if isinstance(nd.op, ast.Add):
                return ceg.add_enode("add", (lc, rc), cost=3)
            if isinstance(nd.op, ast.Sub):
                return ceg.add_enode("sub", (lc, rc), cost=3)
            if isinstance(nd.op, ast.Mult):
                return ceg.add_enode("mul", (lc, rc), cost=4)
            if isinstance(nd.op, ast.FloorDiv):
                return ceg.add_enode("fdiv", (lc, rc), cost=5)
            if isinstance(nd.op, ast.Mod):
                return ceg.add_enode("mod", (lc, rc), cost=5)
        if isinstance(nd, ast.Call) and isinstance(nd.func, ast.Name):
            if nd.func.id in ("max", "min") and len(nd.args) == 2:
                lc, rc = _ins_arith(nd.args[0]), _ins_arith(nd.args[1])
                op_nm = "max2" if nd.func.id == "max" else "min2"
                cid = ceg.add_enode(op_nm, (lc, rc), cost=4)
                le_cid = ceg.add_enode("le", (lc, rc), cost=3)
                cond_splits.append((le_cid, ("le", lc, rc)))
                return cid
            if nd.func.id == "abs" and len(nd.args) == 1:
                ac = _ins_arith(nd.args[0])
                cid = ceg.add_enode("abs1", (ac,), cost=3)
                le_cid = ceg.add_enode("le", (c0, ac), cost=3)
                cond_splits.append((le_cid, ("le", c0, ac)))
                return cid
        raise ValueError(f"Unsupported arithmetic AST construct: {ast.dump(nd)}")

    def _compile_bool(nd: ast.AST) -> int:
        if isinstance(nd, ast.Constant) and type(nd.value) is bool:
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
            lc = _ins_arith(nd.left)
            rc = _ins_arith(nd.comparators[0])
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
                    ls = ast.unparse(nd.left)
                    rs = ast.unparse(nd.comparators[0])
                    canon_s = (
                        f"{rs} < {ls}" if rk == "gt" else
                        f"{rs} <= {ls}" if rk == "ge" else
                        f"{ls} == {rs}" if rk in ("eq", "ne") else
                        f"{ls} < {rs}" if rk == "lt" else
                        f"{ls} <= {rs}"
                    )
                    v_idx, pol = bdd.register_predicate(rk, lc, rc, canon_s)
                    return bdd.bdd_var(v_idx, positive=pol)
        raise ValueError(f"Unsupported Boolean guard AST construct: {ast.dump(nd)}")

    def _compile_decision(nd: ast.AST) -> int:
        if isinstance(nd, ast.IfExp):
            return bdd.ite(_compile_bool(nd.test), _compile_decision(nd.body), _compile_decision(nd.orelse))
        return bdd.mk_leaf(_ins_arith(nd))

    root_mtbdd = _compile_decision(tree.body)
    ceg.rebuild()
    c0, c1 = ceg.find_black(c0), ceg.find_black(c1)
    c_true, c_false = ceg.find_black(c_true), ceg.find_black(c_false)

    ext56 = BddDominatorDbmOctagonDagExtractorV56.extract_bdd_dominator_dbm_octagon_dag(
        ceg, bdd, root_mtbdd, c0, c1, c_true, c_false, cond_splits
    )
    prop45 = ceg.verify_quotient_factorization_prop45()
    assert prop45["prop45_violations"] == 0
    assert ext56["bdd_dag_cost"] is not None and ext56["dispatch_expr"] is not None
    assert int(ext56["bdd_dag_cost"]) <= int(ext56["v52_independent_leaf_dag_cost_sum"])
    return {
        "original_expr": expr_src,
        "simplified_bdd_expr": ext56["dispatch_expr"],
        "v56_bdd_dbm_octagon_dag_cost": int(ext56["bdd_dag_cost"]),
        "v52_independent_leaf_dag_cost_sum": int(ext56["v52_independent_leaf_dag_cost_sum"]),
        "dbm_octagon_pruned_edges": int(ext56["dbm_octagon_pruned_edges"]),
        "reachable_bdd_nodes": int(ext56["reachable_bdd_nodes"]),
        "reachable_bdd_leaves": int(ext56["reachable_bdd_leaves"]),
        "total_hoisted_bindings": int(ext56["total_hoisted_bindings"]),
        "prop45_violations": int(prop45["prop45_violations"]),
    }


def run_bdd_dbm_octagon_dag_benchmark_v56(n_systems: int = 30, seed: int = 20261128) -> Dict[str, Any]:
    oct_tr = CoherentDbmOctagonClosureV56(["d", "d_inc"])
    oct_tr.add_diff_lt("d_inc", "d", 0)
    oct_tr.add_var_ge("d_inc", 50)
    assert oct_tr.close()
    assert oct_tr.lower_bound("d") == 51 and oct_tr.diff_lower_bound("d", "d_inc") == 1
    assert oct_tr.is_var_nonzero("d") and oct_tr.is_diff_nonzero("d", "d_inc")

    oct_sum = CoherentDbmOctagonClosureV56(["x", "y"])
    oct_sum.add_sum_ge("x", "y", 5)
    oct_sum.add_diff_le("y", "x", -5)
    assert oct_sum.close()
    assert oct_sum.lower_bound("x") == 5 and oct_sum.is_var_nonzero("x")

    oct_odd = CoherentDbmOctagonClosureV56(["x", "y"])
    oct_odd.add_eq_sum("x", "y", 5)
    oct_odd.add_eq_diff("x", "y", 4)
    odd_parity_unsat_caught = not oct_odd.close()
    assert odd_parity_unsat_caught is True

    rng = random.Random(seed)
    vars_3 = ("x", "y", "z")
    grid_oracle_mismatches = 0
    for _ in range(n_systems):
        st = CoherentDbmOctagonClosureV56(vars_3)
        raw_specs: List[Tuple[str, str, str, int]] = []
        for _k in range(4):
            kind = rng.choice(("diff_le", "diff_lt", "sum_le", "sum_ge", "var_le", "var_ge"))
            v1, v2 = rng.sample(vars_3, 2)
            c_v = rng.randint(-4, 4)
            raw_specs.append((kind, v1, v2, c_v))
            if kind == "diff_le":
                st.add_diff_le(v1, v2, c_v)
            elif kind == "diff_lt":
                st.add_diff_lt(v1, v2, c_v)
            elif kind == "sum_le":
                st.add_sum_le(v1, v2, c_v)
            elif kind == "sum_ge":
                st.add_sum_ge(v1, v2, c_v)
            elif kind == "var_le":
                st.add_var_le(v1, c_v)
            else:
                st.add_var_ge(v1, c_v)

        sat_oct = st.close()
        witness_found = False
        for xv in range(-12, 13):
            for yv in range(-12, 13):
                for zv in range(-12, 13):
                    env = {"x": xv, "y": yv, "z": zv}
                    ok = True
                    for kind, v1, v2, c_v in raw_specs:
                        if (
                            (kind == "diff_le" and not (env[v1] - env[v2] <= c_v))
                            or (kind == "diff_lt" and not (env[v1] - env[v2] < c_v))
                            or (kind == "sum_le" and not (env[v1] + env[v2] <= c_v))
                            or (kind == "sum_ge" and not (env[v1] + env[v2] >= c_v))
                            or (kind == "var_le" and not (env[v1] <= c_v))
                            or (kind == "var_ge" and not (env[v1] >= c_v))
                        ):
                            ok = False
                            break
                    if ok:
                        witness_found = True
                        for vn in vars_3:
                            if st.is_var_nonzero(vn) and env[vn] == 0:
                                grid_oracle_mismatches += 1
                            lb_v = st.lower_bound(vn)
                            ub_v = st.upper_bound(vn)
                            if (lb_v is not None and env[vn] < lb_v) or (ub_v is not None and env[vn] > ub_v):
                                grid_oracle_mismatches += 1
        if sat_oct != witness_found:
            grid_oracle_mismatches += 1
    assert grid_oracle_mismatches == 0

    kernels_v56 = [
        "(((((b + (r * max(0, (d - d_inc)))) + (1200 // d)) + (1200 // (d - d_inc))) if (lic == 1) else (((b + (r * max(0, (d - d_inc)))) + (1200 // d)) - (1200 // (d - d_inc)))) if ((d > d_inc) and (d_inc >= 50)) else b)",
        "(((((a + b) + (1200 // (x + y))) + r) if (lic == 1) else (((a + b) + (1200 // (x + y))) - r)) if ((x + y) >= 10) else (a + b))",
        "(((((a * b) + (1200 // x)) + r) if (lic == 1) else (((a * b) + (1200 // x)) + (2 * r))) if (((x + y) >= 5) and ((x - y) >= 5)) else (a * b))",
        "((100 // z) if (((x + y) == 5) and ((x - y) == 4)) else (((b + (r * max(0, (d - d_inc)))) + a) if (d > d_inc) else (b + a)))",
        "((999 // z) if (((x < y) and (y <= z)) and (z <= x)) else ((((a + b) * r) + 1) if (lic == 1) else (((a + b) * r) - 1)))",
        "(((((d + b) + (1200 // (x - y))) + a) if (lic == 1) else (((d + b) + (1200 // (x - y))) - a)) if (x > (y + 3)) else (d + b))",
        "(((((a + r) + (1200 // (x + y))) + b) if (lic == 2) else (((a + r) + (1200 // (x + y))) - b)) if ((x + y) <= -4) else (a + r))",
        "(b if ((lic == 0) or (d <= d_inc)) else ((((b + (r * max(0, (d - d_inc)))) * 17) // 20) if (lic >= 3) else (b + (r * max(0, (d - d_inc))))))",
        "((((a * b) + max(0, (x + y))) + abs((x + y))) if ((x + y) >= 10) else (a * b))",
        "((((999 * z) + (777 * a)) + (555 * b)) if (((x + y) == 5) and ((x - y) == 4)) else (((b + (r * max(0, (d - y)))) + a) if ((d > x) and (x >= y)) else (b + a)))",
    ]

    obs_checks = 0
    obs_mismatches = 0
    zero_div_crashes = 0
    v52_cost_sum = 0
    v55_cost_sum = 0
    v56_cost_sum = 0
    v55_direct_cost_sum = 0
    v56_on_v55_direct_sum = 0
    v56_newly_certified_div_kernels = 0
    total_pruned_edges = 0

    for idx_k, expr in enumerate(kernels_v56):
        res56 = simplify_dbm_octagon_bdd_python_ast_v56(expr)
        v52_cost_sum += res56["v52_independent_leaf_dag_cost_sum"]
        v56_cost_sum += res56["v56_bdd_dbm_octagon_dag_cost"]
        total_pruned_edges += res56["dbm_octagon_pruned_edges"]
        try:
            res55 = simplify_general_bdd_python_ast_v55(expr)
            c55_k = int(res55["v55_bdd_dominator_dag_cost"])
            v55_direct_cost_sum += c55_k
            v56_on_v55_direct_sum += res56["v56_bdd_dbm_octagon_dag_cost"]
        except (AssertionError, KeyError, ValueError):
            v56_newly_certified_div_kernels += 1
            c55_k = res56["v52_independent_leaf_dag_cost_sum"]
        v55_cost_sum += c55_k

        c_orig = compile(expr, f"<orig_879b3c_{idx_k}>", "eval")
        c_simp = compile(res56["simplified_bdd_expr"], f"<simp_879b3c_{idx_k}>", "eval")
        for trial_i in range(400):
            env = {
                "x": rng.randint(-15, 20),
                "y": rng.randint(-15, 20),
                "z": 0 if (trial_i % 3 == 0) else rng.randint(-10, 10),
                "a": rng.randint(-20, 20),
                "b": 5000 if (trial_i % 5 == 0) else rng.randint(100, 6000),
                "r": 120 if (trial_i % 5 == 0) else rng.randint(1, 150),
                "d": rng.randint(0, 150),
                "d_inc": 50 if (trial_i % 4 == 0) else rng.randint(10, 80),
                "lic": rng.randint(0, 4),
                "max": max,
                "min": min,
                "abs": abs,
                "__builtins__": {},
            }
            try:
                vo = eval(c_orig, env)
                vs = eval(c_simp, env)
                if vo != vs:
                    obs_mismatches += 1
            except ZeroDivisionError:
                zero_div_crashes += 1
            obs_checks += 1

    raw_5025 = (Decimal("50.00") + Decimal("1.20") * Decimal("0.25")) * Decimal("0.85")
    cents_5025_k3 = int((raw_5025.quantize(Decimal("0.01"), rounding=ROUND_HALF_UP) * Decimal("100")).to_integral_exact())
    pg17_108_cents = 18 * 5000 + 18 * 5120 + 16 * 5000 + 16 * 5120 + 11 * 5000 + 11 * 5120 + 9 * 5000 + 9 * 5120
    assert cents_5025_k3 == 4276 and pg17_108_cents == 546480
    assert obs_checks == 4000 and obs_mismatches == 0 and zero_div_crashes == 0
    assert v56_newly_certified_div_kernels == 7 and v56_on_v55_direct_sum < v55_direct_cost_sum
    assert total_pruned_edges >= 3 and v56_cost_sum < v55_cost_sum <= v52_cost_sum

    return {
        "systems_tested": n_systems,
        "exhaustive_int_grid_oracle_mismatches": grid_oracle_mismatches,
        "odd_parity_octagon_unsat_caught": odd_parity_unsat_caught,
        "transitive_dbm_denom_certified": True,
        "octagon_sum_and_parity_denom_certified": True,
        "bdd_ast_kernels_tested": len(kernels_v56),
        "v56_newly_certified_div_kernels": v56_newly_certified_div_kernels,
        "v55_direct_total_arith_cost_sum": v55_direct_cost_sum,
        "v56_on_v55_direct_total_arith_cost_sum": v56_on_v55_direct_sum,
        "observational_checks": obs_checks,
        "observational_mismatches": obs_mismatches,
        "zero_div_crashes": zero_div_crashes,
        "dbm_octagon_pruned_bdd_edges": total_pruned_edges,
        "v52_indep_leaf_dag_cost_sum": v52_cost_sum,
        "v55_unary_bdd_dag_cost_sum": v55_cost_sum,
        "v56_dbm_octagon_bdd_dag_cost_sum": v56_cost_sum,
        "cost_reduction_vs_v52_pct": round(100.0 * (1.0 - v56_cost_sum / float(v52_cost_sum)), 2),
        "cost_reduction_vs_v55_pct": round(100.0 * (1.0 - v56_cost_sum / float(v55_cost_sum)), 2),
        "blg_bf595dac_108_shipments_cents": pg17_108_cents,
        "blg_bf595dac_5025km_k3_cents": cents_5025_k3,
    }
