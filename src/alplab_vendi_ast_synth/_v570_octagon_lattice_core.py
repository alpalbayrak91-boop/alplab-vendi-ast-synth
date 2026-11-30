#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Miné (2006) Integer Octagon (`+-x +- y <= c`) Tight Closure + ROBDD Lattice,
Alpha-Normalized Depth-2 Ruzicka Kernel, Hardened Cyclic Signed Jacobi, and
CPython 3.13/3.14 PEP 744/836 `_GUARD_IP` Stencil Cost Core for v5.7.0 (IS-AFSPORK-E3CC4B).
Zero ASCII-36 bytes (USD only).
"""
from __future__ import annotations

import ast
from dataclasses import dataclass
import dis
import inspect
import math
import pathlib
import sys
import types
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

if "__file__" in globals():
    _PKG_PARENT = pathlib.Path(__file__).resolve().parents[1]
    if _PKG_PARENT.exists() and str(_PKG_PARENT) not in sys.path:
        sys.path.insert(0, str(_PKG_PARENT))

try:
    from alplab_vendi_ast_synth._v570_axiomsplicer_octagon_gate import assert_kural3_zero_chr36_v57
except ImportError:
    from _v570_axiomsplicer_octagon_gate import assert_kural3_zero_chr36_v57  # type: ignore

_INF_OCT = 10**15


def _require_exact_int_v57(val: Any, name: str) -> int:
    """Rejects bool, float, None, str, and int subclasses (EvilInt) with 0 dunders."""
    if type(val) is not int:
        raise TypeError(f"{name} must be exact builtin int, got {type(val).__name__}")
    return val


# ============================================================================
# 1. Miné (2006) Integer Octagon (+-x +- y <= c) Tight Closure + ROBDD Lattice
# ============================================================================


@dataclass(frozen=True)
class OctagonConstraintV57:
    """Represents c1 * v1 + c2 * v2 <= bound (or != bound when is_neq=True), c1, c2 in {-1, 0, +1}."""

    var1: str
    coeff1: int
    var2: Optional[str]
    coeff2: int
    bound: int
    is_neq: bool = False


class OctagonTightClosureRobddLatticeV57:
    """Integer Octagon Abstract Domain (`+-x +- y <= c`, Miné 2006 HOSC 19(1):31-100)
    with `2n x 2n` coherent potential matrix, Strong Closure, and Integer Tight Closure
    (`M[p][p^1] = 2 * (M[p][p^1] // 2)` and `M*[p][q] = min(M[p][q], (M[p][p^1] + M[q^1][q]) // 2)`).
    """

    @staticmethod
    def _neg_idx(p: int) -> int:
        return p ^ 1

    @classmethod
    def solve_conjunctive_octagon_int_guards(
        cls,
        constraints: Sequence[OctagonConstraintV57],
    ) -> Dict[str, Any]:
        vars_set: Set[str] = set()
        for con in constraints:
            _require_exact_int_v57(con.coeff1, "coeff1")
            _require_exact_int_v57(con.coeff2, "coeff2")
            _require_exact_int_v57(con.bound, "bound")
            if con.coeff1 not in (-1, 0, 1) or con.coeff2 not in (-1, 0, 1):
                raise ValueError("Octagon coefficients must be in {-1, 0, 1}")
            if con.coeff1 != 0:
                vars_set.add(con.var1)
            if con.var2 is not None and con.coeff2 != 0:
                vars_set.add(con.var2)

        var_list = sorted(vars_set)
        v_idx = {nm: i for i, nm in enumerate(var_list)}
        n = len(var_list)
        m = 2 * n
        mat = [[0 if p == q else _INF_OCT for q in range(m)] for p in range(m)]
        neq_checks: List[OctagonConstraintV57] = []
        trivial_contradiction = False

        def _tighten_edge(p: int, q: int, w: int) -> None:
            if w < mat[p][q]:
                mat[p][q] = w
            bp, bq = q ^ 1, p ^ 1
            if w < mat[bp][bq]:
                mat[bp][bq] = w

        def _form_idx(v_nm: str, sign: int) -> int:
            base = 2 * v_idx[v_nm]
            return base if sign == 1 else (base + 1)

        for con in constraints:
            if con.is_neq:
                neq_checks.append(con)
                continue
            terms: List[Tuple[str, int]] = []
            if con.coeff1 != 0:
                terms.append((con.var1, con.coeff1))
            if con.var2 is not None and con.coeff2 != 0:
                if terms and terms[0][0] == con.var2:
                    merged_c = terms[0][1] + con.coeff2
                    if merged_c == 0:
                        if 0 > con.bound:
                            trivial_contradiction = True
                        continue
                    elif merged_c in (2, -2):
                        s_i = 1 if merged_c == 2 else -1
                        q_f = _form_idx(con.var1, s_i)
                        _tighten_edge(q_f ^ 1, q_f, con.bound)
                        continue
                    else:
                        terms = [(con.var1, merged_c)]
                else:
                    terms.append((con.var2, con.coeff2))

            if len(terms) == 0:
                if 0 > con.bound:
                    trivial_contradiction = True
            elif len(terms) == 1:
                v_nm, sgn = terms[0]
                q_f = _form_idx(v_nm, sgn)
                _tighten_edge(q_f ^ 1, q_f, 2 * con.bound)
            else:
                (v1, s1), (v2, s2) = terms
                q_f = _form_idx(v1, s1)
                p_f = _form_idx(v2, -s2)
                _tighten_edge(p_f, q_f, con.bound)

        for k in range(m):
            bk = k ^ 1
            for i in range(m):
                dik = mat[i][k]
                dibk = mat[i][bk]
                for j in range(m):
                    if dik < _INF_OCT and mat[k][j] < _INF_OCT:
                        c1 = dik + mat[k][j]
                        if c1 < mat[i][j]:
                            mat[i][j] = c1
                    if dik < _INF_OCT and mat[k][bk] < _INF_OCT and mat[bk][j] < _INF_OCT:
                        c2 = dik + mat[k][bk] + mat[bk][j]
                        if c2 < mat[i][j]:
                            mat[i][j] = c2
                    if dibk < _INF_OCT and mat[bk][k] < _INF_OCT and mat[k][j] < _INF_OCT:
                        c3 = dibk + mat[bk][k] + mat[k][j]
                        if c3 < mat[i][j]:
                            mat[i][j] = c3

        has_neg_cycle = trivial_contradiction or any(mat[p][p] < 0 for p in range(m))

        if not has_neg_cycle:
            for p in range(m):
                bp = p ^ 1
                if mat[p][bp] < _INF_OCT:
                    mat[p][bp] = 2 * (mat[p][bp] // 2)
            for p in range(m):
                bp = p ^ 1
                mpb = mat[p][bp]
                if mpb >= _INF_OCT:
                    continue
                for q in range(m):
                    bq = q ^ 1
                    mbq = mat[bq][q]
                    if mbq < _INF_OCT:
                        tight_cand = (mpb + mbq) // 2
                        if tight_cand < mat[p][q]:
                            mat[p][q] = tight_cand
            if any(mat[p][p] < 0 for p in range(m)):
                has_neg_cycle = True

        def _oct_upper_bound(c1: int, nm1: str, c2: int, nm2: Optional[str]) -> Optional[int]:
            if has_neg_cycle:
                return None
            if c2 == 0 or nm2 is None:
                if c1 == 0 or nm1 not in v_idx:
                    return 0 if c1 == 0 else None
                qf = _form_idx(nm1, c1)
                ub2 = mat[qf ^ 1][qf]
                return (ub2 // 2) if ub2 < _INF_OCT else None
            if nm1 == nm2:
                csum = c1 + c2
                if csum == 0:
                    return 0
                if nm1 not in v_idx:
                    return None
                qf = _form_idx(nm1, 1 if csum > 0 else -1)
                ub2 = mat[qf ^ 1][qf]
                return ub2 if ub2 < _INF_OCT else None
            if nm1 not in v_idx or nm2 not in v_idx:
                return None
            qf = _form_idx(nm1, c1)
            pf = _form_idx(nm2, -c2)
            ub = mat[pf][qf]
            return ub if ub < _INF_OCT else None

        forced_eq_violation = False
        if not has_neg_cycle:
            for ncon in neq_checks:
                ub = _oct_upper_bound(ncon.coeff1, ncon.var1, ncon.coeff2, ncon.var2)
                neg_ub = _oct_upper_bound(-ncon.coeff1, ncon.var1, -ncon.coeff2, ncon.var2)
                if ub is not None and neg_ub is not None and ub == ncon.bound and neg_ub == -ncon.bound:
                    forced_eq_violation = True
                    break

        unsat = has_neg_cycle or forced_eq_violation
        lower_bounds: Dict[str, int] = {}
        upper_bounds: Dict[str, int] = {}
        nonzero_vars: Set[str] = set()
        nonzero_diff_pairs: Set[Tuple[str, str]] = set()
        nonzero_sum_pairs: Set[Tuple[str, str]] = set()

        if not unsat:
            for nm in var_list:
                ub_x = _oct_upper_bound(1, nm, 0, None)
                ub_nx = _oct_upper_bound(-1, nm, 0, None)
                if ub_x is not None:
                    upper_bounds[nm] = ub_x
                    if ub_x <= -1:
                        nonzero_vars.add(nm)
                if ub_nx is not None:
                    lb_x = -ub_nx
                    lower_bounds[nm] = lb_x
                    if lb_x >= 1:
                        nonzero_vars.add(nm)
            for ncon in neq_checks:
                if (ncon.var2 is None or ncon.coeff2 == 0) and ncon.bound == 0 and abs(ncon.coeff1) == 1:
                    nonzero_vars.add(ncon.var1)
                elif ncon.var2 is not None and ncon.bound == 0:
                    if (ncon.coeff1, ncon.coeff2) in ((1, -1), (-1, 1)):
                        nonzero_diff_pairs.add((ncon.var1, ncon.var2))
                        nonzero_diff_pairs.add((ncon.var2, ncon.var1))
                    elif (ncon.coeff1, ncon.coeff2) in ((1, 1), (-1, -1)):
                        nonzero_sum_pairs.add((ncon.var1, ncon.var2))
                        nonzero_sum_pairs.add((ncon.var2, ncon.var1))

            for i_a, a_nm in enumerate(var_list):
                for j_b in range(i_a + 1, len(var_list)):
                    b_nm = var_list[j_b]
                    ub_diff = _oct_upper_bound(1, a_nm, -1, b_nm)
                    ub_rdiff = _oct_upper_bound(-1, a_nm, 1, b_nm)
                    if (ub_diff is not None and ub_diff <= -1) or (ub_rdiff is not None and ub_rdiff <= -1):
                        nonzero_diff_pairs.add((a_nm, b_nm))
                        nonzero_diff_pairs.add((b_nm, a_nm))
                    ub_sum = _oct_upper_bound(1, a_nm, 1, b_nm)
                    ub_nsum = _oct_upper_bound(-1, a_nm, -1, b_nm)
                    if (ub_sum is not None and ub_sum <= -1) or (ub_nsum is not None and ub_nsum <= -1):
                        nonzero_sum_pairs.add((a_nm, b_nm))
                        nonzero_sum_pairs.add((b_nm, a_nm))

        return {
            "unsatisfiable": unsat,
            "has_negative_cycle": has_neg_cycle,
            "forced_eq_violation": forced_eq_violation,
            "variables": var_list,
            "lower_bounds": lower_bounds,
            "upper_bounds": upper_bounds,
            "nonzero_vars": sorted(nonzero_vars),
            "nonzero_diff_pairs": sorted(nonzero_diff_pairs),
            "nonzero_sum_pairs": sorted(nonzero_sum_pairs),
            "octagon_matrix": mat,
            "_query_upper_bound": _oct_upper_bound,
        }

    @staticmethod
    def _parse_linear_oct_expr(nd: ast.AST) -> Optional[Tuple[Dict[str, int], int]]:
        if isinstance(nd, ast.Constant) and type(nd.value) is int:
            return ({}, int(nd.value))
        if isinstance(nd, ast.Name):
            return ({nd.id: 1}, 0)
        if isinstance(nd, ast.UnaryOp) and isinstance(nd.op, (ast.USub, ast.UAdd)):
            sub = OctagonTightClosureRobddLatticeV57._parse_linear_oct_expr(nd.operand)
            if sub is None:
                return None
            vc, c0 = sub
            if isinstance(nd.op, ast.UAdd):
                return (dict(vc), c0)
            return ({k: -v for k, v in vc.items()}, -c0)
        if isinstance(nd, ast.BinOp) and isinstance(nd.op, (ast.Add, ast.Sub)):
            ls = OctagonTightClosureRobddLatticeV57._parse_linear_oct_expr(nd.left)
            rs = OctagonTightClosureRobddLatticeV57._parse_linear_oct_expr(nd.right)
            if ls is None or rs is None:
                return None
            lv, lc = ls
            rv, rc = rs
            sgn = 1 if isinstance(nd.op, ast.Add) else -1
            out = dict(lv)
            for k, v in rv.items():
                nv = out.get(k, 0) + sgn * v
                if nv == 0:
                    out.pop(k, None)
                else:
                    out[k] = nv
            return (out, lc + sgn * rc)
        if isinstance(nd, ast.BinOp) and isinstance(nd.op, ast.Mult):
            if isinstance(nd.left, ast.Constant) and type(nd.left.value) is int and int(nd.left.value) in (-2, -1, 1, 2):
                m_val = int(nd.left.value)
                rs = OctagonTightClosureRobddLatticeV57._parse_linear_oct_expr(nd.right)
                if rs is not None:
                    rv, rc = rs
                    return ({k: m_val * v for k, v in rv.items()}, m_val * rc)
            if isinstance(nd.right, ast.Constant) and type(nd.right.value) is int and int(nd.right.value) in (-2, -1, 1, 2):
                m_val = int(nd.right.value)
                ls = OctagonTightClosureRobddLatticeV57._parse_linear_oct_expr(nd.left)
                if ls is not None:
                    lv, lc = ls
                    return ({k: m_val * v for k, v in lv.items()}, m_val * lc)
        return None

    @classmethod
    def _parse_guard_atom_octagon(cls, g_ast: ast.AST, branch_taken: bool) -> Optional[List[OctagonConstraintV57]]:
        if not (isinstance(g_ast, ast.Compare) and len(g_ast.ops) == 1 and len(g_ast.comparators) == 1):
            return None
        op_map = {
            ast.Lt: ("<", ">="),
            ast.LtE: ("<=", ">"),
            ast.Gt: (">", "<="),
            ast.GtE: (">=", "<"),
            ast.Eq: ("==", "!="),
            ast.NotEq: ("!=", "=="),
        }
        rel = None
        for cls_op, (pos_s, neg_s) in op_map.items():
            if isinstance(g_ast.ops[0], cls_op):
                rel = pos_s if branch_taken else neg_s
                break
        if rel is None:
            return None

        lp = cls._parse_linear_oct_expr(g_ast.left)
        rp = cls._parse_linear_oct_expr(g_ast.comparators[0])
        if lp is None or rp is None:
            return None
        lv, lc = lp
        rv, rc = rp
        diff_v = dict(lv)
        for k, v in rv.items():
            nv = diff_v.get(k, 0) - v
            if nv == 0:
                diff_v.pop(k, None)
            else:
                diff_v[k] = nv
        rhs_c = rc - lc

        items = sorted(diff_v.items())
        if len(items) == 0:
            v1, c1, v2, c2 = "__const__", 0, None, 0
        elif len(items) == 1:
            v_nm, cf = items[0]
            if cf in (-1, 1):
                v1, c1, v2, c2 = v_nm, cf, None, 0
            elif cf in (-2, 2):
                s = 1 if cf == 2 else -1
                v1, c1, v2, c2 = v_nm, s, v_nm, s
            else:
                return None
        elif len(items) == 2 and items[0][1] in (-1, 1) and items[1][1] in (-1, 1):
            (v1, c1), (v2, c2) = items[0], items[1]
        else:
            return None

        if rel == "<=":
            return [OctagonConstraintV57(v1, c1, v2, c2, rhs_c, False)]
        if rel == "<":
            return [OctagonConstraintV57(v1, c1, v2, c2, rhs_c - 1, False)]
        if rel == ">=":
            return [OctagonConstraintV57(v1, -c1, v2, -c2, -rhs_c, False)]
        if rel == ">":
            return [OctagonConstraintV57(v1, -c1, v2, -c2, -rhs_c - 1, False)]
        if rel == "==":
            return [
                OctagonConstraintV57(v1, c1, v2, c2, rhs_c, False),
                OctagonConstraintV57(v1, -c1, v2, -c2, -rhs_c, False),
            ]
        if rel == "!=":
            return [OctagonConstraintV57(v1, c1, v2, c2, rhs_c, True)]
        return None

    @classmethod
    def certify_robdd_octagon_expr_safety_v57(cls, expr_src: str) -> Dict[str, Any]:
        assert_kural3_zero_chr36_v57(expr_src)
        tree = ast.parse(expr_src, mode="eval")

        def _expand_dnf(g_nd: ast.AST, pol: bool) -> List[List[OctagonConstraintV57]]:
            if isinstance(g_nd, ast.Constant) and type(g_nd.value) is bool:
                return [[]] if (g_nd.value == pol) else []
            if isinstance(g_nd, ast.UnaryOp) and isinstance(g_nd.op, ast.Not):
                return _expand_dnf(g_nd.operand, not pol)
            if isinstance(g_nd, ast.BoolOp):
                is_conj = (isinstance(g_nd.op, ast.And) and pol) or (isinstance(g_nd.op, ast.Or) and not pol)
                subs = [_expand_dnf(v, pol) for v in g_nd.values]
                if is_conj:
                    acc: List[List[OctagonConstraintV57]] = [[]]
                    for s_d in subs:
                        acc = [p + q for p in acc for q in s_d]
                    return acc
                return [cube for s_d in subs for cube in s_d]
            atoms = cls._parse_guard_atom_octagon(g_nd, pol)
            return [atoms] if atoms is not None else [[]]

        def _denom_certified(d_nd: ast.AST, oct_rep: Mapping[str, Any], cube: Sequence[OctagonConstraintV57]) -> bool:
            parsed = cls._parse_linear_oct_expr(d_nd)
            if parsed is None:
                return False
            vc, c0 = parsed
            items = sorted(vc.items())
            q_ub = oct_rep["_query_upper_bound"]
            if len(items) == 0:
                return c0 != 0
            if len(items) == 1:
                v_nm, cf = items[0]
                if cf in (-1, 1):
                    ub_pos = q_ub(cf, v_nm, 0, None)
                    ub_neg = q_ub(-cf, v_nm, 0, None)
                    if (ub_pos is not None and ub_pos + c0 <= -1) or (ub_neg is not None and (-ub_neg) + c0 >= 1):
                        return True
                    for c_atom in cube:
                        if c_atom.is_neq and c_atom.var2 is None and c_atom.var1 == v_nm:
                            if c_atom.coeff1 * c0 + c_atom.bound == 0:
                                return True
                    return False
                if cf in (-2, 2):
                    if c0 % 2 != 0:
                        return True
                    s = 1 if cf == 2 else -1
                    ub_pos = q_ub(s, v_nm, s, v_nm)
                    ub_neg = q_ub(-s, v_nm, -s, v_nm)
                    return (ub_pos is not None and ub_pos + c0 <= -1) or (ub_neg is not None and (-ub_neg) + c0 >= 1)
                return False
            if len(items) == 2 and items[0][1] in (-1, 1) and items[1][1] in (-1, 1):
                (v1, c1), (v2, c2) = items[0], items[1]
                ub_pos = q_ub(c1, v1, c2, v2)
                ub_neg = q_ub(-c1, v1, -c2, v2)
                if (ub_pos is not None and ub_pos + c0 <= -1) or (ub_neg is not None and (-ub_neg) + c0 >= 1):
                    return True
                if c0 == 0:
                    if (c1, c2) in ((1, -1), (-1, 1)) and (v1, v2) in oct_rep["nonzero_diff_pairs"]:
                        return True
                    if (c1, c2) in ((1, 1), (-1, -1)) and (v1, v2) in oct_rep["nonzero_sum_pairs"]:
                        return True
                return False
            return False

        reachable_leaves: List[Dict[str, Any]] = []
        pruned_unsat_paths = 0
        unguarded_divisors: List[str] = []

        def _walk(nd: ast.AST, cube: List[OctagonConstraintV57]) -> None:
            nonlocal pruned_unsat_paths
            if isinstance(nd, ast.IfExp):
                for tc in _expand_dnf(nd.test, True):
                    _walk(nd.body, cube + tc)
                for fc in _expand_dnf(nd.test, False):
                    _walk(nd.orelse, cube + fc)
                return
            oct_rep = cls.solve_conjunctive_octagon_int_guards(cube)
            if oct_rep["unsatisfiable"]:
                pruned_unsat_paths += 1
                return
            leaf_divs: List[str] = []
            for sub in ast.walk(nd):
                if isinstance(sub, ast.BinOp) and isinstance(sub.op, (ast.FloorDiv, ast.Mod)):
                    d_str = ast.unparse(sub.right)
                    leaf_divs.append(d_str)
                    if not _denom_certified(sub.right, oct_rep, cube):
                        unguarded_divisors.append(d_str)
            reachable_leaves.append(
                {
                    "leaf_expr": ast.unparse(nd),
                    "nonzero_vars": oct_rep["nonzero_vars"],
                    "nonzero_diff_pairs": [f"{a}-{b}" for a, b in oct_rep["nonzero_diff_pairs"]],
                    "nonzero_sum_pairs": [f"{a}+{b}" for a, b in oct_rep["nonzero_sum_pairs"]],
                    "divisors_checked": leaf_divs,
                }
            )

        _walk(tree.body, [])
        return {
            "expr": expr_src,
            "reachable_paths": len(reachable_leaves),
            "pruned_unsat_paths": pruned_unsat_paths,
            "unguarded_divisors": unguarded_divisors,
            "all_partial_divs_safe": len(unguarded_divisors) == 0,
            "leaves": reachable_leaves,
        }


def _const_bucket_v57(val: Any) -> str:
    if val is None:
        return "None"
    if type(val) is bool:
        return f"Bool:{int(val)}"
    if type(val) is int:
        if val == 0:
            return "Int:0"
        if val == 1:
            return "Int:1"
        if val < 0:
            return "Int:Neg"
        if val <= 32:
            return f"Int:{val}"
        return "Int:Large"
    if isinstance(val, float):
        if math.isnan(val) or math.isinf(val):
            return "Flt:NonFin"
        return "Flt:0" if val == 0.0 else ("Flt:1" if val == 1.0 else "Flt:Val")
    if isinstance(val, str):
        return "Str"
    return type(val).__name__


class AlphaDepth2RuzickaKernelV57:
    _SKIP_CTX = (ast.Load, ast.Store, ast.Del)

    @staticmethod
    def _scrub_stmts(stmts: Sequence[ast.stmt], is_doc_scope: bool) -> List[ast.stmt]:
        out: List[ast.stmt] = []
        for idx, st in enumerate(stmts):
            if (
                is_doc_scope
                and idx == 0
                and isinstance(st, ast.Expr)
                and isinstance(st.value, ast.Constant)
                and isinstance(st.value.value, str)
            ):
                continue
            if isinstance(st, ast.Pass):
                continue
            if isinstance(st, ast.AnnAssign) and st.value is None:
                continue
            out.append(st)
        return out

    @classmethod
    def _collect_scope_env(cls, root: ast.AST, parent_env: Mapping[str, str]) -> Dict[str, str]:
        env: Dict[str, str] = dict(parent_env)
        arg_idx = [0]
        loc_idx = [0]

        def _bind_arg(nm: str) -> None:
            if nm not in env:
                env[nm] = f"ARG_{arg_idx[0]}"
                arg_idx[0] += 1

        def _bind_loc(nm: str) -> None:
            if nm not in env:
                env[nm] = f"LOC_{loc_idx[0]}"
                loc_idx[0] += 1

        if isinstance(root, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
            for a in list(root.args.posonlyargs) + list(root.args.args) + list(root.args.kwonlyargs):
                _bind_arg(a.arg)
            if root.args.vararg is not None:
                _bind_arg(root.args.vararg.arg)
            if root.args.kwarg is not None:
                _bind_arg(root.args.kwarg.arg)

        def _scan_stores(nd: ast.AST) -> None:
            if nd is not root and isinstance(
                nd,
                (
                    ast.FunctionDef,
                    ast.AsyncFunctionDef,
                    ast.Lambda,
                    ast.ListComp,
                    ast.SetComp,
                    ast.DictComp,
                    ast.GeneratorExp,
                ),
            ):
                if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    _bind_loc(nd.name)
                return
            if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Store):
                _bind_loc(nd.id)
            elif isinstance(nd, ast.ExceptHandler) and nd.name:
                _bind_loc(nd.name)
            for ch in ast.iter_child_nodes(nd):
                _scan_stores(ch)

        if isinstance(root, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
            for gen in root.generators:
                for sub in ast.walk(gen.target):
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store):
                        _bind_loc(sub.id)
        _scan_stores(root)
        return env

    @classmethod
    def extract_multiset(cls, source: str, max_depth: int = 2) -> Dict[str, int]:
        tree = ast.parse(source)
        counts: Dict[str, int] = {}

        def _visit(nd: ast.AST, cur_env: Mapping[str, str]) -> Tuple[str, str]:
            if isinstance(
                nd,
                (
                    ast.Module,
                    ast.FunctionDef,
                    ast.AsyncFunctionDef,
                    ast.Lambda,
                    ast.ListComp,
                    ast.SetComp,
                    ast.DictComp,
                    ast.GeneratorExp,
                ),
            ):
                active_env = cls._collect_scope_env(nd, cur_env)
            else:
                active_env = cur_env

            if isinstance(nd, ast.AnnAssign) and nd.value is not None:
                t_c0, t_c1 = _visit(nd.target, active_env)
                v_c0, v_c1 = _visit(nd.value, active_env)
                lbl = "Bind1"
                child_d0 = [f"target={t_c0}", f"value={v_c0}"]
                child_d1 = [f"target={t_c1}", f"value={v_c1}"]
            elif isinstance(nd, ast.Assign) and len(nd.targets) == 1:
                t_c0, t_c1 = _visit(nd.targets[0], active_env)
                v_c0, v_c1 = _visit(nd.value, active_env)
                lbl = "Bind1"
                child_d0 = [f"target={t_c0}", f"value={v_c0}"]
                child_d1 = [f"target={t_c1}", f"value={v_c1}"]
            else:
                if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    lbl = "FnDef"
                elif isinstance(nd, ast.Name):
                    lbl = f"Name:{active_env.get(nd.id, 'GBL_' + nd.id)}"
                elif isinstance(nd, ast.arg):
                    lbl = f"Arg:{active_env.get(nd.arg, nd.arg)}"
                elif isinstance(nd, ast.Constant):
                    lbl = f"Const:{_const_bucket_v57(nd.value)}"
                elif isinstance(nd, ast.Attribute):
                    lbl = f"Attr:{nd.attr}"
                elif isinstance(nd, ast.BinOp):
                    lbl = f"BinOp:{type(nd.op).__name__}"
                elif isinstance(nd, ast.AugAssign):
                    lbl = f"AugAssign:{type(nd.op).__name__}"
                elif isinstance(nd, ast.UnaryOp):
                    lbl = f"UnaryOp:{type(nd.op).__name__}"
                elif isinstance(nd, ast.BoolOp):
                    lbl = f"BoolOp:{type(nd.op).__name__}"
                elif isinstance(nd, ast.Compare):
                    lbl = f"Compare:{','.join(type(op).__name__ for op in nd.ops)}"
                else:
                    lbl = type(nd).__name__

                child_d0 = []
                child_d1 = []
                is_doc = isinstance(nd, (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))
                for f_nm, f_val in ast.iter_fields(nd):
                    if isinstance(nd, (ast.BinOp, ast.AugAssign, ast.UnaryOp, ast.BoolOp)) and f_nm == "op":
                        continue
                    if isinstance(nd, ast.Compare) and f_nm == "ops":
                        continue
                    if isinstance(nd, ast.Name) and f_nm == "ctx":
                        continue
                    if isinstance(nd, ast.arg) and f_nm == "annotation":
                        continue
                    if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef)) and f_nm == "returns":
                        continue
                    if isinstance(f_val, list):
                        if all(isinstance(x, ast.stmt) for x in f_val):
                            items: Sequence[ast.AST] = cls._scrub_stmts(
                                f_val, is_doc_scope=(is_doc and f_nm == "body")
                            )
                        else:
                            items = [x for x in f_val if isinstance(x, ast.AST) and not isinstance(x, cls._SKIP_CTX)]
                        for it in items:
                            c0, c1 = _visit(it, active_env)
                            child_d0.append(f"{f_nm}={c0}")
                            child_d1.append(f"{f_nm}={c1}")
                    elif isinstance(f_val, ast.AST) and not isinstance(f_val, cls._SKIP_CTX):
                        c0, c1 = _visit(f_val, active_env)
                        child_d0.append(f"{f_nm}={c0}")
                        child_d1.append(f"{f_nm}={c1}")

            s0 = f"D0:{lbl}"
            counts[s0] = counts.get(s0, 0) + 1
            if max_depth >= 1 and child_d0:
                s1 = f"D1:{lbl}({';'.join(child_d0)})"
                counts[s1] = counts.get(s1, 0) + 1
            if max_depth >= 2 and child_d1:
                s2 = f"D2:{lbl}({';'.join(child_d1)})"
                counts[s2] = counts.get(s2, 0) + 1
            d1_compact = f"{lbl}[{','.join(child_d0)}]" if child_d0 else lbl
            return lbl, d1_compact

        _visit(tree, {})
        return counts

    @staticmethod
    def ruzicka_minmax_kernel(ma: Mapping[str, int], mb: Mapping[str, int]) -> float:
        keys = set(ma.keys()) | set(mb.keys())
        if not keys:
            return 1.0
        inter = 0
        union = 0
        for k in keys:
            va = ma.get(k, 0)
            vb = mb.get(k, 0)
            if va <= vb:
                inter += va
                union += vb
            else:
                inter += vb
                union += va
        return float(inter) / float(union) if union > 0 else 1.0

    @staticmethod
    def extract_bytecode_vec(src: str) -> Tuple[Dict[str, float], float]:
        co = compile(src, "<v57_bc>", "exec")
        bag: Dict[str, float] = {}
        fn_codes = [cv for cv in co.co_consts if isinstance(cv, types.CodeType)]
        roots = fn_codes if fn_codes else [co]

        def _walk_co(c_obj: types.CodeType) -> None:
            for ins in dis.get_instructions(c_obj):
                if ins.opname in ("RESUME", "CACHE", "NOP"):
                    continue
                bag[ins.opname] = bag.get(ins.opname, 0.0) + 1.0
            for cv in c_obj.co_consts:
                if isinstance(cv, types.CodeType):
                    _walk_co(cv)

        for r_co in roots:
            _walk_co(r_co)
        norm_sq = sum(v * v for v in bag.values())
        return bag, math.sqrt(norm_sq)

    @staticmethod
    def bytecode_vec_cosine(
        vec_a: Tuple[Dict[str, float], float],
        vec_b: Tuple[Dict[str, float], float],
    ) -> float:
        ba, na = vec_a
        bb, nb = vec_b
        if na <= 0.0 or nb <= 0.0:
            return 1.0 if (na <= 0.0 and nb <= 0.0) else 0.0
        dot = sum(v * bb.get(k, 0.0) for k, v in ba.items())
        return max(0.0, min(1.0, dot / (na * nb)))


def cyclic_signed_jacobi_v57(mat: Sequence[Sequence[float]], max_sweeps: int = 15) -> Tuple[List[float], float]:
    n = len(mat)
    if n == 0:
        return [], 0.0
    a: List[List[float]] = []
    for r_i, row in enumerate(mat):
        if len(row) != n:
            raise ValueError("Matrix must be square")
        crow: List[float] = []
        for val in row:
            if type(val) is bool or not isinstance(val, (int, float)):
                raise TypeError("Matrix entries must be finite real numbers")
            fv = float(val)
            if math.isnan(fv) or math.isinf(fv):
                raise ValueError("Non-finite matrix entry")
            crow.append(fv)
        a.append(crow)
    for i in range(n):
        for j in range(i + 1, n):
            if abs(a[i][j] - a[j][i]) > 1e-9:
                raise ValueError("Matrix must be symmetric")
            mid = 0.5 * (a[i][j] + a[j][i])
            a[i][j] = a[j][i] = mid
    if n == 1:
        return [a[0][0]], 0.0

    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            ap = a[p]
            for q in range(p + 1, n):
                apq = ap[q]
                abs_apq = abs(apq)
                if abs_apq > max_off:
                    max_off = abs_apq
                if abs_apq < 1e-15:
                    continue
                diff = a[q][q] - ap[p]
                phi = diff / (2.0 * apq)
                t = (1.0 / (abs(phi) + math.sqrt(phi * phi + 1.0))) * (1.0 if phi >= 0.0 else -1.0)
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                tau = s / (1.0 + c)
                ap[q] = 0.0
                a[q][p] = 0.0
                ap[p] -= t * apq
                a[q][q] += t * apq
                aq = a[q]
                for k in range(p):
                    akp, akq = a[k][p], a[k][q]
                    a[k][p] = ap[k] = akp - s * (akq + tau * akp)
                    a[k][q] = aq[k] = akq + s * (akp - tau * akq)
                for k in range(p + 1, q):
                    apk, akq = ap[k], a[k][q]
                    ap[k] = a[k][p] = apk - s * (akq + tau * apk)
                    a[k][q] = aq[k] = akq + s * (apk - tau * akq)
                for k in range(q + 1, n):
                    apk, aqk = ap[k], aq[k]
                    ap[k] = a[k][p] = apk - s * (aqk + tau * apk)
                    aq[k] = a[k][q] = aqk + s * (apk - tau * aqk)
        if max_off < 1e-14:
            break
    off_frob = math.sqrt(sum(a[i][j] * a[i][j] for i in range(n) for j in range(n) if i != j))
    return sorted([a[i][i] for i in range(n)], reverse=True), off_frob


def pep744_guard_ip_stencil_cost_v57(
    source: str,
    k_exponent: int = 4,
    polymorphic_types: int = 1,
) -> Dict[str, Any]:
    assert_kural3_zero_chr36_v57(source)
    k_val = _require_exact_int_v57(k_exponent, "k_exponent")
    p_val = _require_exact_int_v57(polymorphic_types, "polymorphic_types")
    if k_val < 0 or p_val < 1:
        raise ValueError("Invalid PEP 659 / PEP 744 parameters")

    tree = ast.parse(source)
    int_binops = 0
    guard_branches = 0
    guard_ip_checks = 0
    deopt_hazards = 0
    loop_weighted_uops = 0

    def _walk(nd: ast.AST, depth: int) -> None:
        nonlocal int_binops, guard_branches, guard_ip_checks, deopt_hazards, loop_weighted_uops
        nd_depth = depth + (1 if isinstance(nd, (ast.For, ast.While, ast.comprehension)) else 0)
        if isinstance(nd, ast.BinOp):
            int_binops += 1
            if isinstance(nd.op, (ast.Div, ast.Pow)):
                deopt_hazards += 1
            if nd_depth > 0:
                loop_weighted_uops += (1 << min(nd_depth, 4))
        elif isinstance(nd, (ast.If, ast.IfExp)):
            guard_branches += 1
            guard_ip_checks += 1
        elif isinstance(nd, ast.Call):
            guard_ip_checks += 1
            if any(isinstance(a, ast.Starred) for a in nd.args) or any(kw.arg is None for kw in nd.keywords):
                deopt_hazards += 2
            elif isinstance(nd.func, ast.Name) and nd.func.id in ("eval", "exec", "getattr", "setattr"):
                deopt_hazards += 3
        elif isinstance(nd, (ast.Try, ast.With, ast.Yield, ast.YieldFrom)):
            deopt_hazards += 2
        for ch in ast.iter_child_nodes(nd):
            _walk(ch, nd_depth)

    _walk(tree, 0)
    co = compile(source, "<v57_pep744>", "exec")
    has_show_caches = "show_caches" in inspect.signature(dis.get_instructions).parameters

    def _count_bc(c_obj: types.CodeType) -> Tuple[int, int]:
        ops = 0
        caches = 0
        it = dis.get_instructions(c_obj, show_caches=True) if has_show_caches else dis.get_instructions(c_obj)
        for ins in it:
            if ins.opname == "CACHE":
                caches += 1
            else:
                ops += 1
        for cv in c_obj.co_consts:
            if isinstance(cv, types.CodeType):
                so, sc = _count_bc(cv)
                ops += so
                caches += sc
        return ops, caches

    bc_ops, cache_words = _count_bc(co)
    capped_k = k_val if k_val <= 12 else 12
    backoff_ticks = 1 << capped_k
    pep659_backoff_bps = min(6000, backoff_ticks * 55) if p_val > 1 else 0
    guard_ip_bps = guard_ip_checks * (65 + 15 * capped_k) * p_val
    deopt_exit_bps = deopt_hazards * (320 + 45 * capped_k)
    total_penalty_bps = min(8500, pep659_backoff_bps + (p_val - 1) * 240 + guard_ip_bps + deopt_exit_bps)
    stencil_uop_cost = max(
        1,
        8 * bc_ops + 5 * loop_weighted_uops + 14 * guard_ip_checks + 40 * deopt_hazards - min(24, 3 * cache_words),
    )
    return {
        "python_runtime": sys.version.split()[0],
        "bytecode_ops": bc_ops,
        "inline_cache_words": cache_words,
        "int_binops": int_binops,
        "guard_branches": guard_branches,
        "pep744_guard_ip_uops": guard_ip_checks,
        "pep836_deopt_exit_sites": deopt_hazards,
        "pep659_backoff_ticks": backoff_ticks,
        "total_jit_penalty_bps": total_penalty_bps,
        "copy_and_patch_uop_stencil_cost": stencil_uop_cost,
        "tier2_trace_closed": deopt_hazards == 0,
    }
