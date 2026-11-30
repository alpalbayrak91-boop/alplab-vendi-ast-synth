#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v5.8.0 (IS-K4-VENDI-AST-SYNTH-V580-20261128):
1) CRT-Congruence x Coherent 2N Integer Octagon Bidirectional Reduced Product Lattice
   (`CrtOctagonReducedProductLatticeV58`), integrating Granger (1989, 1991) modular congruence
   analysis + Extended Euclidean Bezout CRT meet with Miné (2006) 2N signed potential graph and
   Bagnara-Hill-Zaffanella (2007) O(N^3) tight closure. Closes V57-D2 modular/CRT blind spots
   (`x % 4 == 1 and x % 6 == 2` CRT-UNSAT, unbounded `x + y` modular non-zero denominators,
   and bidirectional congruence-to-octagon interval tightening cascading to partner variables).
2) CPython 3.14 PEP 744 Side-Exit Trace-Tree Bridge Stitcher (`Pep744SideExitTraceTreeStitcherV58`),
   combining PEP 744 / Xu-Kjolstad (OOPSLA 2021) Copy-and-Patch stencils with Gal-Franz (PLDI 2009)
   Trace-Tree side-exit bridge stitching (`_EXIT_TRACE -> _BRIDGE_TRACE -> _JUMP_TO_TOP`) and
   fanout-explosion guarding above 8 sub-traces (closing V57-D4).

KURAL-3: Zero literal ASCII-36 bytes; currency strictly written as USD.
"""
from __future__ import annotations

import ast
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

from alplab_vendi_ast_synth._v580_crt_octagon_tracetree_gate import assert_kural3_zero_chr36_v58

MODULE_VERSION_V58 = "5.8.0"
WORK_ITEM_V58 = "IS-K4-VENDI-AST-SYNTH-V580-20261128"
CANONICAL_NLNET_GENAI_URL = "https://nlnet.nl/foundation/policies/generativeAI/"
_INF_OCT = 10**15
_TW_INFEASIBLE = 1_000_000
_MAX_MODULUS_CAP = 10**9


def _require_exact_int_v58(val: Any, name: str) -> int:
    """Rejects bool, float, None, and int subclasses (EvilInt) without invoking dunders."""
    if type(val) is not int:
        raise TypeError(f"{name} must be exact builtin int, got {type(val).__name__}")
    return val


def _ext_gcd(a: int, b: int) -> Tuple[int, int, int]:
    """Extended Euclidean algorithm returning (g, x, y) with a*x + b*y == g and g >= 0."""
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def _crt_merge_pair(r1: int, m1: int, r2: int, m2: int) -> Optional[Tuple[int, int]]:
    """Exact Bezout CRT meet: merges x == r1 (mod m1) and x == r2 (mod m2).
    Returns None iff gcd(m1, m2) does not divide (r2 - r1).
    """
    if m1 <= 0 or m2 <= 0:
        raise ValueError("Moduli must be strictly positive")
    r1 %= m1
    r2 %= m2
    g, s, _ = _ext_gcd(m1, m2)
    diff = r2 - r1
    if diff % g != 0:
        return None
    lcm_m = (m1 // g) * m2
    if lcm_m > _MAX_MODULUS_CAP:
        return (r1, m1) if m1 >= m2 else (r2, m2)
    step = (diff // g) * s
    merged_r = (r1 + m1 * step) % lcm_m
    return merged_r, lcm_m


class CrtOctagonReducedProductLatticeV58:
    """Bidirectional Reduced Product (`CRT-Congruence x Coherent 2N Integer Octagon`)
    implementing Granger (1989, 1991) + Miné (2006) + Bagnara-Hill-Zaffanella (2007).
    """

    @staticmethod
    def _pos(idx: int) -> int:
        return 2 * idx

    @staticmethod
    def _neg(idx: int) -> int:
        return 2 * idx + 1

    @staticmethod
    def _canon_form_key(cmap: Mapping[str, int]) -> Optional[Tuple[Tuple[Tuple[str, int], ...], int]]:
        nz = sorted((k, v) for k, v in cmap.items() if v != 0)
        if not nz or len(nz) > 2:
            return None
        if len(nz) == 1:
            nm, cf = nz[0]
            if abs(cf) != 1:
                return None
            return (((nm, 1),), 1 if cf == 1 else -1)
        (n1, c1), (n2, c2) = nz
        if abs(c1) != 1 or abs(c2) != 1:
            return None
        if c1 == 1:
            return (((n1, 1), (n2, c2)), 1)
        return (((n1, 1), (n2, -c2)), -1)

    @classmethod
    def solve_crt_octagon_guards(
        cls,
        constraints: Sequence[Tuple[Any, ...]],
    ) -> Dict[str, Any]:
        vars_set: Set[str] = set()
        oct_cons: List[Tuple[str, Dict[str, int], int]] = []
        crt_map: Dict[Tuple[Tuple[str, int], ...], Tuple[int, int]] = {}
        mod_neq_list: List[Tuple[Tuple[Tuple[str, int], ...], int, int]] = []
        trivial_unsat = False
        crt_incompat_unsat = False

        def _merge_congruence(key: Tuple[Tuple[str, int], ...], r_val: int, m_val: int) -> bool:
            nonlocal crt_incompat_unsat
            if m_val <= 1:
                return True
            r_norm = r_val % m_val
            if key not in crt_map:
                crt_map[key] = (r_norm, m_val)
                return True
            cur_r, cur_m = crt_map[key]
            merged = _crt_merge_pair(cur_r, cur_m, r_norm, m_val)
            if merged is None:
                crt_incompat_unsat = True
                return False
            crt_map[key] = merged
            return True

        for raw_atom in constraints:
            if len(raw_atom) == 3 and raw_atom[0] in ("UNSAT_CONST", "TRUE_CONST"):
                if raw_atom[0] == "UNSAT_CONST":
                    trivial_unsat = True
                continue
            if len(raw_atom) == 4 and raw_atom[0] in ("MOD_EQ", "MOD_NEQ"):
                kind_m, raw_terms, r_raw, m_raw = raw_atom
                r_i = _require_exact_int_v58(r_raw, "residue")
                m_i = _require_exact_int_v58(m_raw, "modulus")
                if m_i < 2:
                    if kind_m == "MOD_EQ" and r_i != 0:
                        trivial_unsat = True
                    continue
                cmap_m: Dict[str, int] = {}
                for cf_r, v_nm in raw_terms:
                    cf = _require_exact_int_v58(cf_r, "coeff")
                    if not isinstance(v_nm, str) or not v_nm:
                        raise TypeError("var_name must be non-empty str")
                    vars_set.add(v_nm)
                    cmap_m[v_nm] = cmap_m.get(v_nm, 0) + cf
                cmap_m = {k: v for k, v in cmap_m.items() if v != 0}
                if len(cmap_m) == 0:
                    if kind_m == "MOD_EQ" and (0 % m_i) != (r_i % m_i):
                        trivial_unsat = True
                    elif kind_m == "MOD_NEQ" and (0 % m_i) == (r_i % m_i):
                        trivial_unsat = True
                    continue
                if len(cmap_m) == 1:
                    nm_only, cf_only = next(iter(cmap_m.items()))
                    if abs(cf_only) > 1 and kind_m == "MOD_EQ":
                        g_c, inv_s, _ = _ext_gcd(cf_only % m_i, m_i)
                        if (r_i % m_i) % g_c != 0:
                            crt_incompat_unsat = True
                            continue
                        m_red = m_i // g_c
                        if m_red >= 2:
                            r_red = (((r_i % m_i) // g_c) * inv_s) % m_red
                            _merge_congruence(((nm_only, 1),), r_red, m_red)
                        continue
                canon_info = cls._canon_form_key(cmap_m)
                if canon_info is None:
                    continue
                c_key, sgn_f = canon_info
                eff_r = (sgn_f * r_i) % m_i
                if kind_m == "MOD_EQ":
                    if m_i == 2:
                        _merge_congruence(c_key, eff_r, 2)
                    else:
                        _merge_congruence(c_key, eff_r, m_i)
                else:
                    if m_i == 2:
                        _merge_congruence(c_key, 1 - eff_r, 2)
                    else:
                        mod_neq_list.append((c_key, eff_r, m_i))
                continue

            if len(raw_atom) == 3:
                op, raw_terms, rhs_raw = raw_atom
                rhs = _require_exact_int_v58(rhs_raw, "rhs")
                if op not in ("<=", "<", ">=", ">", "==", "!="):
                    raise ValueError(f"Unsupported relational op: {op}")
                cmap: Dict[str, int] = {}
                for cf_raw, v_nm in raw_terms:
                    cf = _require_exact_int_v58(cf_raw, "coeff")
                    if not isinstance(v_nm, str) or not v_nm:
                        raise TypeError("var_name must be non-empty str")
                    vars_set.add(v_nm)
                    cmap[v_nm] = cmap.get(v_nm, 0) + cf
                cmap = {k: v for k, v in cmap.items() if v != 0}
                oct_cons.append((op, cmap, rhs))
                continue
            raise ValueError(f"Malformed guard atom: {raw_atom}")

        var_names = sorted(vars_set)
        v_idx = {nm: i for i, nm in enumerate(var_names)}
        n_vars = len(var_names)
        dim = 2 * n_vars
        m = [[0 if a == b else _INF_OCT for b in range(dim)] for a in range(dim)]
        neq_checks: List[Tuple[Dict[str, int], int]] = []

        def _add_leq(coeffs: Mapping[str, int], bound: int) -> None:
            nonlocal trivial_unsat
            items = list(coeffs.items())
            if len(items) == 0:
                if 0 > bound:
                    trivial_unsat = True
                return
            if len(items) == 1:
                nm, cf = items[0]
                i = v_idx[nm]
                p_n, n_n = cls._pos(i), cls._neg(i)
                if cf == 1:
                    w = 2 * bound
                    if w < m[n_n][p_n]:
                        m[n_n][p_n] = w
                elif cf == -1:
                    w = 2 * bound
                    if w < m[p_n][n_n]:
                        m[p_n][n_n] = w
                elif cf == 2:
                    if bound < m[n_n][p_n]:
                        m[n_n][p_n] = bound
                elif cf == -2:
                    if bound < m[p_n][n_n]:
                        m[p_n][n_n] = bound
                elif cf > 0:
                    w = 2 * (bound // cf)
                    if w < m[n_n][p_n]:
                        m[n_n][p_n] = w
                else:
                    abs_cf = -cf
                    w = 2 * (bound // abs_cf)
                    if w < m[p_n][n_n]:
                        m[p_n][n_n] = w
                return
            if len(items) == 2:
                (nm1, cf1), (nm2, cf2) = items[0], items[1]
                if abs(cf1) != 1 or abs(cf2) != 1:
                    raise ValueError(f"Octagon binary constraint requires +-1 coefficients, got {items}")
                i1, i2 = v_idx[nm1], v_idx[nm2]
                dst1 = cls._pos(i1) if cf1 == 1 else cls._neg(i1)
                src1 = cls._neg(i2) if cf2 == 1 else cls._pos(i2)
                dst2 = cls._pos(i2) if cf2 == 1 else cls._neg(i2)
                src2 = cls._neg(i1) if cf1 == 1 else cls._pos(i1)
                if bound < m[src1][dst1]:
                    m[src1][dst1] = bound
                if bound < m[src2][dst2]:
                    m[src2][dst2] = bound
                return
            raise ValueError(f"Octagon domain supports at most 2 variables per atom, got {items}")

        for op, cmap, rhs in oct_cons:
            neg_cmap = {k: -v for k, v in cmap.items()}
            if op == "<=":
                _add_leq(cmap, rhs)
            elif op == "<":
                _add_leq(cmap, rhs - 1)
            elif op == ">=":
                _add_leq(neg_cmap, -rhs)
            elif op == ">":
                _add_leq(neg_cmap, -(rhs + 1))
            elif op == "==":
                _add_leq(cmap, rhs)
                _add_leq(neg_cmap, -rhs)
            elif op == "!=":
                if len(cmap) == 0:
                    if rhs == 0:
                        trivial_unsat = True
                else:
                    neq_checks.append((dict(cmap), rhs))

        def _close_octagon_tight() -> Tuple[bool, bool]:
            for k in range(dim):
                mk = m[k]
                for a in range(dim):
                    mak = m[a][k]
                    if mak >= _INF_OCT:
                        continue
                    ma = m[a]
                    for b in range(dim):
                        mkb = mk[b]
                        if mkb < _INF_OCT:
                            cand = mak + mkb
                            if cand < ma[b]:
                                ma[b] = cand
            rat_neg = any(m[a][a] < 0 for a in range(dim))
            if not rat_neg:
                for a in range(dim):
                    bar_a = a ^ 1
                    if m[a][bar_a] < _INF_OCT:
                        m[a][bar_a] = 2 * (m[a][bar_a] // 2)
                half_u = [
                    (m[a ^ 1][a] // 2) if m[a ^ 1][a] < _INF_OCT else _INF_OCT
                    for a in range(dim)
                ]
                for a in range(dim):
                    neg_a_h = (m[a][a ^ 1] // 2) if m[a][a ^ 1] < _INF_OCT else _INF_OCT
                    if neg_a_h >= _INF_OCT:
                        continue
                    ma = m[a]
                    for b in range(dim):
                        pos_b_h = half_u[b]
                        if pos_b_h < _INF_OCT:
                            sc = pos_b_h + neg_a_h
                            if sc < ma[b]:
                                ma[b] = sc
            tight_neg = any(m[a][a] < 0 for a in range(dim))
            return rat_neg, tight_neg

        def _propagate_congruences() -> bool:
            changed_c = True
            iters_c = 0
            while changed_c and iters_c < 4 and not crt_incompat_unsat:
                changed_c = False
                iters_c += 1
                for i in range(n_vars):
                    n1 = var_names[i]
                    k1 = ((n1, 1),)
                    if k1 not in crt_map:
                        continue
                    r1, m1 = crt_map[k1]
                    for j in range(i + 1, n_vars):
                        n2 = var_names[j]
                        k2 = ((n2, 1),)
                        if k2 not in crt_map:
                            continue
                        r2, m2 = crt_map[k2]
                        g = math.gcd(m1, m2)
                        if g >= 2:
                            ksum = ((n1, 1), (n2, 1))
                            prev_s = crt_map.get(ksum)
                            if not _merge_congruence(ksum, (r1 + r2) % g, g):
                                return False
                            if crt_map.get(ksum) != prev_s:
                                changed_c = True
                            kdiff = ((n1, 1), (n2, -1))
                            prev_d = crt_map.get(kdiff)
                            if not _merge_congruence(kdiff, (r1 - r2) % g, g):
                                return False
                            if crt_map.get(kdiff) != prev_d:
                                changed_c = True

                for key_p, (rp, mp_mod) in list(crt_map.items()):
                    if len(key_p) != 2:
                        continue
                    (n1, _), (n2, c2) = key_p
                    k1 = ((n1, 1),)
                    k2 = ((n2, 1),)
                    if k1 in crt_map:
                        r1, m1 = crt_map[k1]
                        g = math.gcd(mp_mod, m1)
                        if g >= 2:
                            r2_inf = (c2 * (rp - r1)) % g
                            prev2 = crt_map.get(k2)
                            if not _merge_congruence(k2, r2_inf, g):
                                return False
                            if crt_map.get(k2) != prev2:
                                changed_c = True
                    if k2 in crt_map:
                        r2, m2 = crt_map[k2]
                        g = math.gcd(mp_mod, m2)
                        if g >= 2:
                            r1_inf = (rp - c2 * r2) % g
                            prev1 = crt_map.get(k1)
                            if not _merge_congruence(k1, r1_inf, g):
                                return False
                            if crt_map.get(k1) != prev1:
                                changed_c = True

                pair_items = [(kp, rv) for kp, rv in list(crt_map.items()) if len(kp) == 2]
                for idx_a in range(len(pair_items)):
                    ka, (ra, ma_mod) = pair_items[idx_a]
                    (a1, _), (a2, sa2) = ka
                    for idx_b in range(idx_a + 1, len(pair_items)):
                        kb, (rb, mb_mod) = pair_items[idx_b]
                        g = math.gcd(ma_mod, mb_mod)
                        if g < 2:
                            continue
                        da = {a1: 1, a2: sa2}
                        db = {kb[0][0]: 1, kb[1][0]: kb[1][1]}
                        shared = set(da.keys()) & set(db.keys())
                        if len(shared) == 1:
                            sv = next(iter(shared))
                            mult_b = -(da[sv] * db[sv])
                            comb = {}
                            for vk in set(da.keys()) | set(db.keys()):
                                cv = da.get(vk, 0) + mult_b * db.get(vk, 0)
                                if cv != 0:
                                    comb[vk] = cv
                            c_inf = cls._canon_form_key(comb)
                            if c_inf is not None:
                                ck_new, sf_new = c_inf
                                r_new = (sf_new * (ra + mult_b * rb)) % g
                                prev_n = crt_map.get(ck_new)
                                if not _merge_congruence(ck_new, r_new, g):
                                    return False
                                if crt_map.get(ck_new) != prev_n:
                                    changed_c = True
            return not crt_incompat_unsat

        def _lin_bounds(cmap: Mapping[str, int]) -> Tuple[Optional[int], Optional[int]]:
            items = list(cmap.items())
            if len(items) == 0:
                return 0, 0
            if len(items) == 1:
                nm, cf = items[0]
                i = v_idx[nm]
                p_n, n_n = cls._pos(i), cls._neg(i)
                ub_v = (m[n_n][p_n] // 2) if m[n_n][p_n] < _INF_OCT else None
                lb_v = -(m[p_n][n_n] // 2) if m[p_n][n_n] < _INF_OCT else None
                if cf > 0:
                    return (
                        cf * lb_v if lb_v is not None else None,
                        cf * ub_v if ub_v is not None else None,
                    )
                return (
                    cf * ub_v if ub_v is not None else None,
                    cf * lb_v if lb_v is not None else None,
                )
            if len(items) == 2:
                (nm1, cf1), (nm2, cf2) = items[0], items[1]
                if abs(cf1) == 1 and abs(cf2) == 1:
                    i1, i2 = v_idx[nm1], v_idx[nm2]
                    dst = cls._pos(i1) if cf1 == 1 else cls._neg(i1)
                    src = cls._neg(i2) if cf2 == 1 else cls._pos(i2)
                    ub = m[src][dst] if m[src][dst] < _INF_OCT else None
                    dst_neg = cls._neg(i1) if cf1 == 1 else cls._pos(i1)
                    src_neg = cls._pos(i2) if cf2 == 1 else cls._neg(i2)
                    lb = -m[src_neg][dst_neg] if m[src_neg][dst_neg] < _INF_OCT else None
                    return lb, ub
            return None, None

        has_rat_neg, tight_neg_0 = _close_octagon_tight()
        pure_oct_unsat = trivial_unsat or tight_neg_0
        reduced_product_unsat = False

        if not trivial_unsat:
            _propagate_congruences()

        if not trivial_unsat and not crt_incompat_unsat and not tight_neg_0:
            for _red_pass in range(6):
                tightened_any = False

                candidate_forms: List[Tuple[Tuple[str, int], ...]] = [
                    ((nm, 1),) for nm in var_names
                ]
                for i in range(n_vars):
                    for j in range(i + 1, n_vars):
                        candidate_forms.append(((var_names[i], 1), (var_names[j], 1)))
                        candidate_forms.append(((var_names[i], 1), (var_names[j], -1)))

                for f_key in candidate_forms:
                    f_dict = dict(f_key)
                    lb_f, ub_f = _lin_bounds(f_dict)
                    if lb_f is not None and ub_f is not None and lb_f == ub_f:
                        val_eq = lb_f
                        if f_key in crt_map:
                            r_c, m_c = crt_map[f_key]
                            if (val_eq % m_c) != r_c:
                                reduced_product_unsat = True
                                break
                        active_mods = {mc for _, mc in crt_map.values()}
                        for am in active_mods:
                            prev_m = crt_map.get(f_key)
                            if not _merge_congruence(f_key, val_eq % am, am):
                                reduced_product_unsat = True
                                break
                            if crt_map.get(f_key) != prev_m:
                                tightened_any = True
                        if reduced_product_unsat:
                            break

                if reduced_product_unsat or crt_incompat_unsat:
                    break

                if tightened_any:
                    if not _propagate_congruences():
                        reduced_product_unsat = True
                        break

                for f_key in candidate_forms:
                    f_dict = dict(f_key)
                    neg_f_dict = {k: -v for k, v in f_dict.items()}
                    lb_f, ub_f = _lin_bounds(f_dict)
                    new_lb, new_ub = lb_f, ub_f

                    if f_key in crt_map:
                        r_c, m_c = crt_map[f_key]
                        if new_lb is not None:
                            new_lb = new_lb + ((r_c - new_lb) % m_c)
                        if new_ub is not None:
                            new_ub = new_ub - ((new_ub - r_c) % m_c)

                    neq_for_key = [(rn, mn) for (kf, rn, mn) in mod_neq_list if kf == f_key]
                    if neq_for_key:
                        peel_guard = 0
                        while new_lb is not None and any((new_lb % mn) == rn for rn, mn in neq_for_key) and peel_guard < 16:
                            new_lb += 1
                            peel_guard += 1
                            if f_key in crt_map:
                                rc2, mc2 = crt_map[f_key]
                                new_lb = new_lb + ((rc2 - new_lb) % mc2)
                        peel_guard = 0
                        while new_ub is not None and any((new_ub % mn) == rn for rn, mn in neq_for_key) and peel_guard < 16:
                            new_ub -= 1
                            peel_guard += 1
                            if f_key in crt_map:
                                rc2, mc2 = crt_map[f_key]
                                new_ub = new_ub - ((new_ub - rc2) % mc2)

                    if new_lb is not None and new_ub is not None and new_lb > new_ub:
                        reduced_product_unsat = True
                        break
                    if new_lb is not None and (lb_f is None or new_lb > lb_f):
                        _add_leq(neg_f_dict, -new_lb)
                        tightened_any = True
                    if new_ub is not None and (ub_f is None or new_ub < ub_f):
                        _add_leq(f_dict, new_ub)
                        tightened_any = True

                if reduced_product_unsat:
                    break
                if not tightened_any:
                    break
                _, tight_after = _close_octagon_tight()
                if tight_after:
                    reduced_product_unsat = True
                    break

        if not trivial_unsat and not crt_incompat_unsat and not reduced_product_unsat and not tight_neg_0:
            for kf, r_forbid, m_forbid in mod_neq_list:
                if kf in crt_map:
                    r_act, m_act = crt_map[kf]
                    if m_act % m_forbid == 0 and (r_act % m_forbid) == r_forbid:
                        reduced_product_unsat = True
                        break

        forced_eq_violation = False
        if not trivial_unsat and not crt_incompat_unsat and not reduced_product_unsat and not tight_neg_0:
            for cmap, neq_rhs in neq_checks:
                lb_c, ub_c = _lin_bounds(cmap)
                if lb_c is not None and ub_c is not None and lb_c == neq_rhs and ub_c == neq_rhs:
                    forced_eq_violation = True
                    break

        unsat = (
            trivial_unsat
            or crt_incompat_unsat
            or tight_neg_0
            or reduced_product_unsat
            or forced_eq_violation
        )

        lower_bounds: Dict[str, int] = {}
        upper_bounds: Dict[str, int] = {}
        nonzero_vars: Set[str] = set()
        nonzero_diffs: Set[Tuple[str, str]] = set()
        nonzero_sums: Set[Tuple[str, str]] = set()
        sum_bounds: Dict[str, Tuple[Optional[int], Optional[int]]] = {}
        diff_bounds: Dict[str, Tuple[Optional[int], Optional[int]]] = {}
        congruence_summary: Dict[str, Tuple[int, int]] = {}

        if not unsat:
            for f_key, (rv, mv) in sorted(crt_map.items()):
                if len(f_key) == 1:
                    nm_k = f_key[0][0]
                    congruence_summary[nm_k] = (rv, mv)
                    if rv % mv != 0:
                        nonzero_vars.add(nm_k)
                elif len(f_key) == 2:
                    (n1, _), (n2, c2) = f_key
                    lbl_f = f"{n1}+{n2}" if c2 == 1 else f"{n1}-{n2}"
                    congruence_summary[lbl_f] = (rv, mv)
                    if rv % mv != 0:
                        if c2 == 1:
                            nonzero_sums.add((n1, n2))
                            nonzero_sums.add((n2, n1))
                        else:
                            nonzero_diffs.add((n1, n2))
                            nonzero_diffs.add((n2, n1))

            for kf, r_fb, _m_fb in mod_neq_list:
                if r_fb == 0:
                    if len(kf) == 1:
                        nonzero_vars.add(kf[0][0])
                    elif len(kf) == 2:
                        (n1, _), (n2, c2) = kf
                        if c2 == 1:
                            nonzero_sums.add((n1, n2))
                            nonzero_sums.add((n2, n1))
                        else:
                            nonzero_diffs.add((n1, n2))
                            nonzero_diffs.add((n2, n1))

            for nm in var_names:
                lb_v, ub_v = _lin_bounds({nm: 1})
                if lb_v is not None:
                    lower_bounds[nm] = lb_v
                    if lb_v >= 1:
                        nonzero_vars.add(nm)
                if ub_v is not None:
                    upper_bounds[nm] = ub_v
                    if ub_v <= -1:
                        nonzero_vars.add(nm)

            for cmap, neq_rhs in neq_checks:
                if len(cmap) == 1 and neq_rhs == 0:
                    nm, cf = next(iter(cmap.items()))
                    if cf != 0:
                        nonzero_vars.add(nm)
                elif len(cmap) == 2 and neq_rhs == 0:
                    (a_nm, cf_a), (b_nm, cf_b) = list(cmap.items())
                    if (cf_a, cf_b) in ((1, -1), (-1, 1)):
                        nonzero_diffs.add((a_nm, b_nm))
                        nonzero_diffs.add((b_nm, a_nm))
                    elif (cf_a, cf_b) in ((1, 1), (-1, -1)):
                        nonzero_sums.add((a_nm, b_nm))
                        nonzero_sums.add((b_nm, a_nm))

            for i in range(n_vars):
                n1 = var_names[i]
                for j in range(i + 1, n_vars):
                    n2 = var_names[j]
                    lb_d, ub_d = _lin_bounds({n1: 1, n2: -1})
                    diff_bounds[f"{n1}-{n2}"] = (lb_d, ub_d)
                    diff_bounds[f"{n2}-{n1}"] = (-ub_d if ub_d is not None else None, -lb_d if lb_d is not None else None)
                    if (lb_d is not None and lb_d >= 1) or (ub_d is not None and ub_d <= -1):
                        nonzero_diffs.add((n1, n2))
                        nonzero_diffs.add((n2, n1))
                    lb_s, ub_s = _lin_bounds({n1: 1, n2: 1})
                    sum_bounds[f"{n1}+{n2}"] = (lb_s, ub_s)
                    sum_bounds[f"{n2}+{n1}"] = (lb_s, ub_s)
                    if (lb_s is not None and lb_s >= 1) or (ub_s is not None and ub_s <= -1):
                        nonzero_sums.add((n1, n2))
                        nonzero_sums.add((n2, n1))

        return {
            "unsatisfiable": unsat,
            "pure_octagon_unsat": pure_oct_unsat,
            "caught_by_crt_incompatibility": crt_incompat_unsat,
            "caught_by_reduced_product": (not pure_oct_unsat) and (not crt_incompat_unsat) and reduced_product_unsat,
            "caught_by_int_tight_closure": (not has_rat_neg) and tight_neg_0,
            "forced_eq_violation": forced_eq_violation,
            "var_names": var_names,
            "lower_bounds": lower_bounds,
            "upper_bounds": upper_bounds,
            "nonzero_vars": sorted(nonzero_vars),
            "nonzero_diff_pairs": sorted(nonzero_diffs),
            "nonzero_sum_pairs": sorted(nonzero_sums),
            "sum_bounds": sum_bounds,
            "diff_bounds": diff_bounds,
            "congruences": congruence_summary,
            "crt_raw_map": crt_map,
            "mod_neq_list": mod_neq_list,
        }

    @classmethod
    def _extract_affine_int_expr(cls, nd: ast.AST) -> Optional[Tuple[Dict[str, int], int]]:
        if isinstance(nd, ast.Constant) and type(nd.value) is int:
            return {}, int(nd.value)
        if isinstance(nd, ast.Name):
            return {nd.id: 1}, 0
        if isinstance(nd, ast.UnaryOp) and isinstance(nd.op, (ast.UAdd, ast.USub)):
            sub = cls._extract_affine_int_expr(nd.operand)
            if sub is None:
                return None
            mp, cst = sub
            if isinstance(nd.op, ast.UAdd):
                return dict(mp), cst
            return {k: -v for k, v in mp.items()}, -cst
        if isinstance(nd, ast.BinOp) and isinstance(nd.op, (ast.Add, ast.Sub)):
            l_res = cls._extract_affine_int_expr(nd.left)
            r_res = cls._extract_affine_int_expr(nd.right)
            if l_res is None or r_res is None:
                return None
            l_mp, l_c = l_res
            r_mp, r_c = r_res
            sgn = 1 if isinstance(nd.op, ast.Add) else -1
            out = dict(l_mp)
            for k, v in r_mp.items():
                out[k] = out.get(k, 0) + sgn * v
            out = {k: v for k, v in out.items() if v != 0}
            return out, l_c + sgn * r_c
        if isinstance(nd, ast.BinOp) and isinstance(nd.op, ast.Mult):
            l_res = cls._extract_affine_int_expr(nd.left)
            r_res = cls._extract_affine_int_expr(nd.right)
            if l_res is None or r_res is None:
                return None
            l_mp, l_c = l_res
            r_mp, r_c = r_res
            if not l_mp:
                return {k: l_c * v for k, v in r_mp.items() if l_c * v != 0}, l_c * r_c
            if not r_mp:
                return {k: r_c * v for k, v in l_mp.items() if r_c * v != 0}, l_c * r_c
        return None

    @classmethod
    def _extract_const_int(cls, nd: ast.AST) -> Optional[int]:
        aff = cls._extract_affine_int_expr(nd)
        if aff is not None and len(aff[0]) == 0:
            return aff[1]
        return None

    @classmethod
    def _parse_crt_or_octagon_atom(
        cls, g_ast: ast.AST, branch_taken: bool
    ) -> Optional[Tuple[Any, ...]]:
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
        matched = None
        for cls_op, (pos_s, neg_s) in op_map.items():
            if isinstance(g_ast.ops[0], cls_op):
                matched = pos_s if branch_taken else neg_s
                break
        if matched is None:
            return None

        lhs_nd, rhs_nd = g_ast.left, g_ast.comparators[0]
        if (
            matched in ("==", "!=")
            and isinstance(lhs_nd, ast.BinOp)
            and isinstance(lhs_nd.op, ast.Mod)
        ):
            m_val = cls._extract_const_int(lhs_nd.right)
            r_val = cls._extract_const_int(rhs_nd)
            inner_aff = cls._extract_affine_int_expr(lhs_nd.left)
            if m_val is not None and m_val >= 2 and r_val is not None and inner_aff is not None:
                i_mp, i_cst = inner_aff
                if r_val < 0 or r_val >= m_val:
                    return ("UNSAT_CONST", [], 0) if matched == "==" else ("TRUE_CONST", [], 0)
                adj_r = (r_val - i_cst) % m_val
                kind_str = "MOD_EQ" if matched == "==" else "MOD_NEQ"
                if len(i_mp) <= 2:
                    return (kind_str, [(cf, k) for k, cf in sorted(i_mp.items())], adj_r, m_val)

        l_aff = cls._extract_affine_int_expr(lhs_nd)
        r_aff = cls._extract_affine_int_expr(rhs_nd)
        if l_aff is None or r_aff is None:
            return None
        l_mp, l_c = l_aff
        r_mp, r_c = r_aff
        diff_mp = dict(l_mp)
        for k, v in r_mp.items():
            diff_mp[k] = diff_mp.get(k, 0) - v
        diff_mp = {k: v for k, v in diff_mp.items() if v != 0}
        rhs = r_c - l_c
        if len(diff_mp) > 2:
            return None
        if len(diff_mp) == 2 and any(abs(cf) != 1 for cf in diff_mp.values()):
            return None
        return (matched, [(cf, k) for k, cf in sorted(diff_mp.items())], rhs)

    @classmethod
    def certify_crt_octagon_robdd_expr_safety_v58(cls, expr_src: str) -> Dict[str, Any]:
        assert_kural3_zero_chr36_v58(expr_src)
        tree = ast.parse(expr_src, mode="eval")

        def _expand_dnf(g_nd: ast.AST, polarity: bool) -> List[List[Tuple[Any, ...]]]:
            if isinstance(g_nd, ast.Constant) and type(g_nd.value) is bool:
                return [[]] if (g_nd.value == polarity) else []
            if isinstance(g_nd, ast.UnaryOp) and isinstance(g_nd.op, ast.Not):
                return _expand_dnf(g_nd.operand, not polarity)
            if isinstance(g_nd, ast.BoolOp):
                is_conj = (isinstance(g_nd.op, ast.And) and polarity) or (
                    isinstance(g_nd.op, ast.Or) and not polarity
                )
                subs = [_expand_dnf(v, polarity) for v in g_nd.values]
                if is_conj:
                    acc: List[List[Tuple[Any, ...]]] = [[]]
                    for s_d in subs:
                        acc = [p + q for p in acc for q in s_d]
                    return acc
                return [cube for s_d in subs for cube in s_d]
            atom = cls._parse_crt_or_octagon_atom(g_nd, polarity)
            return [[atom]] if atom is not None else [[]]

        reachable_leaves: List[Dict[str, Any]] = []
        pruned_unsat_paths = 0
        pruned_crt_paths = 0
        pruned_reduced_product_paths = 0
        unguarded_divisors: List[str] = []

        def _denom_certified(d_nd: ast.AST, rep: Mapping[str, Any]) -> bool:
            aff = cls._extract_affine_int_expr(d_nd)
            if aff is None:
                return False
            mp, cst = aff
            if len(mp) == 0:
                return cst != 0

            c_info = cls._canon_form_key(mp)
            if c_info is not None:
                ck_d, sgn_d = c_info
                crt_raw = rep["crt_raw_map"]
                if ck_d in crt_raw:
                    r_c, m_c = crt_raw[ck_d]
                    if (sgn_d * r_c + cst) % m_c != 0:
                        return True
                for kf_n, r_fb, m_fb in rep["mod_neq_list"]:
                    if kf_n == ck_d and ((-sgn_d * cst) % m_fb) == r_fb:
                        return True

            if len(mp) == 1:
                nm, cf = next(iter(mp.items()))
                if cf == 0:
                    return cst != 0
                if cst == 0 and nm in rep["nonzero_vars"]:
                    return True
                lb = rep["lower_bounds"].get(nm)
                ub = rep["upper_bounds"].get(nm)
                lo_e = (cf * lb + cst) if (cf > 0 and lb is not None) else ((cf * ub + cst) if (cf < 0 and ub is not None) else None)
                hi_e = (cf * ub + cst) if (cf > 0 and ub is not None) else ((cf * lb + cst) if (cf < 0 and lb is not None) else None)
                return (lo_e is not None and lo_e >= 1) or (hi_e is not None and hi_e <= -1)
            if len(mp) == 2:
                (n1, c1), (n2, c2) = list(mp.items())
                if (c1, c2) == (1, 1):
                    if cst == 0 and (n1, n2) in rep["nonzero_sum_pairs"]:
                        return True
                    lb_s, ub_s = rep["sum_bounds"].get(f"{n1}+{n2}", (None, None))
                    return (lb_s is not None and lb_s + cst >= 1) or (ub_s is not None and ub_s + cst <= -1)
                if (c1, c2) == (-1, -1):
                    if cst == 0 and (n1, n2) in rep["nonzero_sum_pairs"]:
                        return True
                    lb_s, ub_s = rep["sum_bounds"].get(f"{n1}+{n2}", (None, None))
                    return (ub_s is not None and -ub_s + cst >= 1) or (lb_s is not None and -lb_s + cst <= -1)
                if (c1, c2) in ((1, -1), (-1, 1)):
                    pos_n, neg_n = (n1, n2) if c1 == 1 else (n2, n1)
                    if cst == 0 and (pos_n, neg_n) in rep["nonzero_diff_pairs"]:
                        return True
                    lb_d, ub_d = rep["diff_bounds"].get(f"{pos_n}-{neg_n}", (None, None))
                    return (lb_d is not None and lb_d + cst >= 1) or (ub_d is not None and ub_d + cst <= -1)
            return False

        def _walk(nd: ast.AST, cube: List[Tuple[Any, ...]]) -> None:
            nonlocal pruned_unsat_paths, pruned_crt_paths, pruned_reduced_product_paths
            if isinstance(nd, ast.IfExp):
                for tc in _expand_dnf(nd.test, True):
                    _walk(nd.body, cube + tc)
                for fc in _expand_dnf(nd.test, False):
                    _walk(nd.orelse, cube + fc)
                return

            rep = cls.solve_crt_octagon_guards(cube)
            if rep["unsatisfiable"]:
                pruned_unsat_paths += 1
                if rep["caught_by_crt_incompatibility"]:
                    pruned_crt_paths += 1
                if rep["caught_by_reduced_product"]:
                    pruned_reduced_product_paths += 1
                return

            leaf_divs: List[str] = []
            for sub in ast.walk(nd):
                if isinstance(sub, ast.BinOp) and isinstance(sub.op, (ast.FloorDiv, ast.Mod)):
                    d_str = ast.unparse(sub.right)
                    leaf_divs.append(d_str)
                    if not _denom_certified(sub.right, rep):
                        unguarded_divisors.append(d_str)

            reachable_leaves.append(
                {
                    "leaf_expr": ast.unparse(nd),
                    "nonzero_vars": rep["nonzero_vars"],
                    "congruences": {k: list(v) for k, v in rep["congruences"].items()},
                    "divisors_checked": leaf_divs,
                }
            )

        _walk(tree.body, [])
        return {
            "expr": expr_src,
            "reachable_paths": len(reachable_leaves),
            "pruned_unsat_paths": pruned_unsat_paths,
            "pruned_crt_incompatibility_paths": pruned_crt_paths,
            "pruned_reduced_product_paths": pruned_reduced_product_paths,
            "unguarded_divisors": unguarded_divisors,
            "all_partial_divs_safe": len(unguarded_divisors) == 0,
            "leaves": reachable_leaves,
        }


def pep744_tracetree_cost_bps(
    k_exponent: int,
    stitched_exits: int,
    hard_deopts: int = 0,
    trace_fanout: int = 1,
    reg_spills: int = 0,
) -> int:
    k_val = _require_exact_int_v58(k_exponent, "k_exponent")
    st_val = _require_exact_int_v58(stitched_exits, "stitched_exits")
    hd_val = _require_exact_int_v58(hard_deopts, "hard_deopts")
    fn_val = _require_exact_int_v58(trace_fanout, "trace_fanout")
    sp_val = _require_exact_int_v58(reg_spills, "reg_spills")
    if k_val < 0 or st_val < 0 or hd_val < 0 or fn_val < 1 or sp_val < 0:
        raise ValueError("Invalid PEP 744 Trace-Tree parameters")
    if st_val == 0 and hd_val == 0 and sp_val == 0 and fn_val <= 1:
        return 0
    ck = k_val if k_val <= 12 else 12
    bridge_header = 140 if st_val > 0 else 0
    stitched_cost = st_val * (45 + 15 * ck)
    deopt_cost = hd_val * (360 + 75 * ck)
    fanout_pen = 0 if fn_val <= 8 else min(6, fn_val - 8) * 420
    spill_cost = sp_val * 85
    raw = bridge_header + stitched_cost + deopt_cost + fanout_pen + spill_cost
    return 9000 if raw > 9000 else raw


class Pep744SideExitTraceTreeStitcherV58:
    @staticmethod
    def _subtree_has_hard_bailout(nd: ast.AST) -> bool:
        for sub in ast.walk(nd):
            if isinstance(sub, (ast.Try, ast.With, ast.AsyncWith, ast.Yield, ast.YieldFrom)):
                return True
            if isinstance(sub, ast.Call):
                if any(isinstance(a, ast.Starred) for a in sub.args) or any(kw.arg is None for kw in sub.keywords):
                    return True
                if isinstance(sub.func, ast.Name) and sub.func.id in ("getattr", "setattr", "eval", "exec"):
                    return True
        return False

    @classmethod
    def analyze_source(cls, source: str) -> Dict[str, Any]:
        assert_kural3_zero_chr36_v58(source)
        tree = ast.parse(source)
        hoistable_guards = 0
        stitchable_side_exits = 0
        hard_deopts = 0
        hot_loop_ops = 0

        def _loop_stores(loop_nd: ast.AST) -> Set[str]:
            return {
                sub.id
                for sub in ast.walk(loop_nd)
                if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store)
            }

        def _walk(nd: ast.AST, loop_mut: Optional[Set[str]], depth: int) -> None:
            nonlocal hoistable_guards, stitchable_side_exits, hard_deopts, hot_loop_ops
            cur_mut = loop_mut
            next_d = depth
            if isinstance(nd, (ast.For, ast.While)):
                cur_mut = _loop_stores(nd)
                next_d = depth + 1
            elif isinstance(nd, ast.BinOp) and depth > 0:
                hot_loop_ops += (1 << min(depth, 4))
            elif isinstance(nd, (ast.If, ast.IfExp)) and depth > 0 and cur_mut is not None:
                test_vars = {s.id for s in ast.walk(nd.test) if isinstance(s, ast.Name)}
                if test_vars and test_vars.isdisjoint(cur_mut):
                    hoistable_guards += 1
                elif cls._subtree_has_hard_bailout(nd):
                    hard_deopts += 1
                else:
                    stitchable_side_exits += 1
            elif isinstance(nd, (ast.Try, ast.With, ast.AsyncWith, ast.Yield, ast.YieldFrom)):
                hard_deopts += 2
            elif isinstance(nd, ast.Call):
                if any(isinstance(a, ast.Starred) for a in nd.args) or any(kw.arg is None for kw in nd.keywords):
                    hard_deopts += 2
                elif isinstance(nd.func, ast.Name) and nd.func.id in ("getattr", "setattr", "eval", "exec"):
                    hard_deopts += 3
            for ch in ast.iter_child_nodes(nd):
                _walk(ch, cur_mut, next_d)

        _walk(tree, None, 0)
        co = compile(source, "<v58_pep744_tracetree>", "exec")
        has_show_caches = "show_caches" in inspect.signature(dis.get_instructions).parameters
        max_locals = co.co_nlocals
        bytecode_ops = 0
        inline_caches = 0

        def _scan_co(c_obj: types.CodeType) -> None:
            nonlocal max_locals, bytecode_ops, inline_caches
            if c_obj.co_nlocals > max_locals:
                max_locals = c_obj.co_nlocals
            ins_it = (
                dis.get_instructions(c_obj, show_caches=True)
                if has_show_caches
                else dis.get_instructions(c_obj)
            )
            for ins in ins_it:
                if ins.opname == "CACHE":
                    inline_caches += 1
                else:
                    bytecode_ops += 1
            for cv in c_obj.co_consts:
                if isinstance(cv, types.CodeType):
                    _scan_co(cv)

        _scan_co(co)
        spills = max(0, max_locals - 8)
        fanout = 1 + min(12, stitchable_side_exits)
        stitched_bps = pep744_tracetree_cost_bps(
            k_exponent=4,
            stitched_exits=stitchable_side_exits,
            hard_deopts=hard_deopts,
            trace_fanout=fanout,
            reg_spills=spills,
        )
        flat_deopt_bps = pep744_tracetree_cost_bps(
            k_exponent=4,
            stitched_exits=0,
            hard_deopts=hard_deopts + stitchable_side_exits,
            trace_fanout=1,
            reg_spills=spills,
        )
        return {
            "python_runtime": sys.version.split()[0],
            "bytecode_ops": bytecode_ops,
            "pep659_inline_caches": inline_caches,
            "hoistable_loop_invariant_guards": hoistable_guards,
            "stitchable_side_exits": stitchable_side_exits,
            "hard_deopt_bailouts": hard_deopts,
            "trace_tree_fanout": fanout,
            "estimated_reg_spills": spills,
            "tracetree_stitched_cost_bps": stitched_bps,
            "unbridged_flat_deopt_cost_bps": flat_deopt_bps,
            "bridge_stitching_saved_bps": flat_deopt_bps - stitched_bps,
            "trace_tree_within_fanout_cap": fanout <= 8 and hard_deopts == 0,
        }
