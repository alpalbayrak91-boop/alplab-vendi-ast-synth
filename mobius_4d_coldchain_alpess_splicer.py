# SPDX-License-Identifier: MIT
"""
KONU-4 / IS-K4-MOBIUS-4D-COLDCHAIN-ALPESS-20261129
Flex Closure: FLEX-202611291406-649788
Deadend Closure: DEADEND-K4-SINGLE-ANCHOR-MOBIUS-CROSS-REGIME-LEAKAGE-20261129
Debate Closure: TRT-60864E0D (Post-Lock SHA-256 Idempotency Guard)

KURAL-3 Compliance: Strictly zero ASCII-36 characters in code, docstrings, and outputs.
All monetary figures are expressed in integer cents and USD strings ("0.00 USD").

Primary Scientific References:
- Haynes, J. D. (1971). J. Pharm. Sci., 60(6), 927-929. https://pubmed.ncbi.nlm.nih.gov/5128949/
- USP <1079.2> Mean Kinetic Temperature (DeltaH = 83.144 kJ/mol).
  https://www.usp.org/sites/default/files/usp/document/supply-chain/apec-toolkit/USP%20GC1079.2.pdf
- Rota, G.-C. (1964). Z. Wahrscheinlichkeitstheorie verw. Gebiete, 2, 340-368.
  https://www.semanticscholar.org/paper/On-the-foundations-of-combinatorial-theory-I.-of-Rota/1bc3cba950514de60e5df389dfc83c38d63f9976
- Willsey, M. et al. (2021). egg: Fast and Extensible Equality Saturation. https://arxiv.org/abs/2004.03082
- Friedman, D., & Dieng, A. B. (2022). The Vendi Score. https://arxiv.org/abs/2210.02410
"""

from __future__ import annotations

import ast
import asyncio
import copy
import dataclasses
import hashlib
import itertools
import json
import math
import re
import types
from dataclasses import dataclass
from typing import Any, Callable, Dict, FrozenSet, Iterable, List, Optional, Sequence, Set, Tuple

# ============================================================================
# 1. Constants & Haynes (1971) / USP <1079.2> Mean Kinetic Temperature (MKT)
# ============================================================================

GAS_CONSTANT_R_KJ_MOL_K: float = 8.314462618e-3
DEFAULT_DELTA_H_KJ_MOL: float = 83.144
KELVIN_OFFSET: float = 273.15
GDP_COLD_LOWER_MKT_DC: int = 20   # 2.0 C
GDP_COLD_UPPER_MKT_DC: int = 80   # 8.0 C
DISTANCE_KNOT_KM: int = 50
CONSOLIDATION_KNOT_CAS: int = 3

VAR_NAMES_4D: Tuple[str, str, str, str] = ("d_km", "agirlik_kg", "k_cas", "mkt_dc")
ALL_NONEMPTY_SUBSETS_4D: Tuple[Tuple[int, ...], ...] = tuple(
    subset for r in range(1, 5) for subset in itertools.combinations(range(4), r)
)
SINGLE_GLOBAL_ANCHOR_V12: Tuple[int, int, int, int] = (30, 250, 2, 50)
IDEMPOTENCY_KEY_PATTERN = re.compile(r"\A[A-Za-z0-9_.:-]{4,128}\Z")

RegimeKey = Tuple[int, int, int]
Point4D = Tuple[int, int, int, int]


def format_cents_usd(cents: int) -> str:
    """Format integer cents as a KURAL-3 compliant USD string without ASCII-36."""
    sign = "-" if cents < 0 else ""
    abs_cents = abs(int(cents))
    return f"{sign}{abs_cents // 100}.{abs_cents % 100:02d} USD"


def _validate_real_number(val: Any, name: str) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise TypeError(f"{name} must be a real int or float, got {type(val).__name__}")
    fval = float(val)
    if math.isnan(fval) or math.isinf(fval):
        raise ValueError(f"{name} must be finite, got {val!r}")
    return fval


def _validate_int_coord(val: Any, name: str, min_value: int = 0) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise TypeError(f"{name} must be an integer, got {type(val).__name__}")
    if val < min_value:
        raise ValueError(f"{name} must be >= {min_value}, got {val}")
    return val


def compute_haynes_mkt_celsius(
    temps_c: Sequence[float],
    delta_h_kj: float = DEFAULT_DELTA_H_KJ_MOL,
) -> float:
    """Arrhenius Mean Kinetic Temperature in Celsius per Haynes (1971) / USP <1079.2>."""
    if not temps_c:
        raise ValueError("temps_c must contain at least one temperature reading")
    dh = _validate_real_number(delta_h_kj, "delta_h_kj")
    if dh <= 0.0:
        raise ValueError(f"delta_h_kj must be > 0, got {dh}")
    dh_over_r = dh / GAS_CONSTANT_R_KJ_MOL_K
    exponents: List[float] = []
    for idx, raw_t in enumerate(temps_c):
        tc = _validate_real_number(raw_t, f"temps_c[{idx}]")
        tk = tc + KELVIN_OFFSET
        if tk <= 0.0:
            raise ValueError(f"Temperature at index {idx} ({tc} C) is at or below 0 K")
        exponents.append(-dh_over_r / tk)
    max_exp = max(exponents)
    mean_scaled = sum(math.exp(u - max_exp) for u in exponents) / float(len(exponents))
    neg_ln_mean = -(max_exp + math.log(mean_scaled))
    if neg_ln_mean <= 0.0:
        raise ValueError("Invalid negative log-mean Arrhenius factor")
    return (dh_over_r / neg_ln_mean) - KELVIN_OFFSET


def compute_haynes_mkt_dc(
    temps_c: Sequence[float],
    delta_h_kj: float = DEFAULT_DELTA_H_KJ_MOL,
) -> int:
    """Haynes (1971) / USP <1079.2> MKT in tenths of Celsius (e.g., 8.0 C -> 80, 2.0 C -> 20)."""
    return int(round(compute_haynes_mkt_celsius(temps_c, delta_h_kj=delta_h_kj) * 10.0))


# ============================================================================
# 2. 4D Cold-Chain Regime Space, Canonical Anchors & Reference Tariff Oracle
# ============================================================================

def classify_coldchain_regime(d_km: int, k_cas: int, mkt_dc: int) -> RegimeKey:
    return (
        0 if d_km <= DISTANCE_KNOT_KM else 1,
        0 if k_cas < CONSOLIDATION_KNOT_CAS else 1,
        0 if mkt_dc <= GDP_COLD_UPPER_MKT_DC else 1,
    )


def get_canonical_regime_anchor(regime: RegimeKey) -> Point4D:
    """Zero-weight-origin canonical anchor a^(r) = (d0^(r), 0, k0^(r), mkt0^(r)) inside cell r."""
    r_d, r_k, r_m = regime
    return (0 if r_d == 0 else 51, 0, 1 if r_k == 0 else 3, 20 if r_m == 0 else 81)


ALL_REGIME_KEYS_8: Tuple[RegimeKey, ...] = tuple(
    (r_d, r_k, r_m) for r_d in (0, 1) for r_k in (0, 1) for r_m in (0, 1)
)
CANONICAL_REGIME_ANCHORS_8: Dict[RegimeKey, Point4D] = {
    rk: get_canonical_regime_anchor(rk) for rk in ALL_REGIME_KEYS_8
}


def get_regime_variable_bounds(regime: Optional[RegimeKey]) -> Dict[str, Tuple[Optional[int], Optional[int]]]:
    if regime is None:
        return {"d_km": (0, None), "agirlik_kg": (0, None), "k_cas": (1, None), "mkt_dc": (0, None)}
    r_d, r_k, r_m = regime
    return {
        "d_km": (0, 50) if r_d == 0 else (51, None),
        "agirlik_kg": (0, None),
        "k_cas": (1, 2) if r_k == 0 else (3, None),
        "mkt_dc": (0, 80) if r_m == 0 else (81, None),
    }


def raw_coldchain_cell_cents(regime: RegimeKey, d_km: int, agirlik_kg: int, k_cas: int, mkt_dc: int) -> int:
    """Raw regime-cell cold-chain tariff in cents before knot-floor locking."""
    r_d, r_k, r_m = regime
    k_cap = k_cas if k_cas <= 8 else 8
    if r_d == 0:
        l_dw = 4200 + 28 * d_km + 14 * agirlik_kg + (d_km * agirlik_kg) // 25 + 95 * (agirlik_kg // 50)
    else:
        l_dw = 4600 + 22 * d_km + 15 * agirlik_kg + (d_km * agirlik_kg) // 20 + 115 * (agirlik_kg // 50)

    if r_k == 0:
        v_dwk = 350 * (k_cas - 1) + 4 * d_km * (k_cas - 1) + (d_km * agirlik_kg * k_cas) // 2500
    elif r_d == 0:
        v_dwk = -750 - 95 * k_cap - 4 * d_km - 2 * agirlik_kg + (d_km * (agirlik_kg // 50) * k_cap) // 6
    else:
        v_dwk = -1450 - 110 * k_cap - 6 * d_km - 2 * agirlik_kg + (d_km * (agirlik_kg // 50) * k_cap) // 5

    if r_m == 0:
        m_dwkm = 3 * mkt_dc + (agirlik_kg * mkt_dc) // 250
    else:
        ex = mkt_dc - 80
        if r_k == 0:
            carry = (d_km * (agirlik_kg // 25) * ex) // 12 if r_d == 1 else 0
            m_dwkm = 180 + 18 * ex + (d_km * ex) // 4 + (agirlik_kg * ex) // 40 + carry
        else:
            m_dwkm = 40 + 14 * ex + (d_km * ex) // 5 + (agirlik_kg * ex) // 50 + (25 * k_cap * ex) // 10
    return l_dw + v_dwk + m_dwkm


def oracle_coldchain_tariff_4d_cents(d_km: int, agirlik_kg: int, k_cas: int, mkt_dc: int) -> int:
    """Ground-truth 4D Cold-Chain Tariff with max(knot_floor, raw_cell) locks at d=50->51 & mkt=80->81."""
    _validate_int_coord(d_km, "d_km", 0)
    _validate_int_coord(agirlik_kg, "agirlik_kg", 0)
    _validate_int_coord(k_cas, "k_cas", 1)
    _validate_int_coord(mkt_dc, "mkt_dc", 0)
    r_d, r_k, r_m = classify_coldchain_regime(d_km, k_cas, mkt_dc)
    if r_d == 0 and r_m == 0:
        return raw_coldchain_cell_cents((0, r_k, 0), d_km, agirlik_kg, k_cas, mkt_dc)
    if r_d == 1 and r_m == 0:
        kf = raw_coldchain_cell_cents((0, r_k, 0), 50, agirlik_kg, k_cas, mkt_dc)
        rv = raw_coldchain_cell_cents((1, r_k, 0), d_km, agirlik_kg, k_cas, mkt_dc)
        return kf if kf >= rv else rv
    if r_d == 0 and r_m == 1:
        kf = raw_coldchain_cell_cents((0, r_k, 0), d_km, agirlik_kg, k_cas, 80)
        rv = raw_coldchain_cell_cents((0, r_k, 1), d_km, agirlik_kg, k_cas, mkt_dc)
        return kf if kf >= rv else rv
    f00 = raw_coldchain_cell_cents((0, r_k, 0), 50, agirlik_kg, k_cas, 80)
    f_d50_raw = raw_coldchain_cell_cents((0, r_k, 1), 50, agirlik_kg, k_cas, mkt_dc)
    f_d50 = f00 if f00 >= f_d50_raw else f_d50_raw
    f_m80_raw = raw_coldchain_cell_cents((1, r_k, 0), d_km, agirlik_kg, k_cas, 80)
    f_m80 = f00 if f00 >= f_m80_raw else f_m80_raw
    kf = f_d50 if f_d50 >= f_m80 else f_m80
    rv = raw_coldchain_cell_cents((1, r_k, 1), d_km, agirlik_kg, k_cas, mkt_dc)
    return kf if kf >= rv else rv


# ============================================================================
# 3. Rota (1964) 4D Boolean Cube Mobius Operators & Specialist AST Parents
# ============================================================================

def splice_point_4d(x: Point4D, anchor: Point4D, active_indices: Iterable[int]) -> Point4D:
    active = set(active_indices)
    return (
        x[0] if 0 in active else anchor[0],
        x[1] if 1 in active else anchor[1],
        x[2] if 2 in active else anchor[2],
        x[3] if 3 in active else anchor[3],
    )


def mobius_delta_4d_numeric(
    func: Callable[[int, int, int, int], int], subset: Tuple[int, ...], x: Point4D, anchor: Point4D
) -> int:
    s_len = len(subset)
    total = 0
    for r in range(s_len + 1):
        sign = 1 if ((s_len - r) % 2 == 0) else -1
        for sub_t in itertools.combinations(subset, r):
            pt = splice_point_4d(x, anchor, sub_t)
            total += sign * func(pt[0], pt[1], pt[2], pt[3])
    return total


def mobius_reconstruct_4d_numeric(
    func: Callable[[int, int, int, int], int], x: Point4D, anchor: Point4D
) -> Tuple[int, Dict[Tuple[int, ...], int]]:
    acc = func(anchor[0], anchor[1], anchor[2], anchor[3])
    deltas: Dict[Tuple[int, ...], int] = {}
    for subset in ALL_NONEMPTY_SUBSETS_4D:
        val = mobius_delta_4d_numeric(func, subset, x, anchor)
        deltas[subset] = val
        acc += val
    return acc, deltas


SPECIALIST_PARENT_SOURCES: Dict[str, str] = {
    "P_linehaul_dw": """
def cand(d_km, agirlik_kg, k_cas, mkt_dc):
    l_dw = (
        4200 + 28 * d_km + 14 * agirlik_kg + (d_km * agirlik_kg) // 25 + 95 * (agirlik_kg // 50)
        if d_km <= 50
        else 4600 + 22 * d_km + 15 * agirlik_kg + (d_km * agirlik_kg) // 20 + 115 * (agirlik_kg // 50)
    )
    return l_dw + 60 + 200 * (k_cas - 1) + 2 * (mkt_dc - 20)
""".strip(),
    "P_veron_consolidation_dwk": """
def cand(d_km, agirlik_kg, k_cas, mkt_dc):
    k_cap = k_cas if k_cas <= 8 else 8
    l_dw = (
        4200 + 28 * d_km + 14 * agirlik_kg + (d_km * agirlik_kg) // 25 + 95 * (agirlik_kg // 50)
        if d_km <= 50
        else 4600 + 22 * d_km + 15 * agirlik_kg + (d_km * agirlik_kg) // 20 + 115 * (agirlik_kg // 50)
    )
    v_dwk = (
        350 * (k_cas - 1) + 4 * d_km * (k_cas - 1) + (d_km * agirlik_kg * k_cas) // 2500
        if k_cas < 3
        else (
            -750 - 95 * k_cap - 4 * d_km - 2 * agirlik_kg + (d_km * (agirlik_kg // 50) * k_cap) // 6
            if d_km <= 50
            else -1450 - 110 * k_cap - 6 * d_km - 2 * agirlik_kg + (d_km * (agirlik_kg // 50) * k_cap) // 5
        )
    )
    m_approx = 3 * mkt_dc if mkt_dc <= 80 else 240 + 12 * (mkt_dc - 80)
    return l_dw + v_dwk + m_approx
""".strip(),
    "P_arrhenius_excursion_dwm": """
def cand(d_km, agirlik_kg, k_cas, mkt_dc):
    l_dw = (
        4200 + 28 * d_km + 14 * agirlik_kg + (d_km * agirlik_kg) // 25 + 95 * (agirlik_kg // 50)
        if d_km <= 50
        else 4600 + 22 * d_km + 15 * agirlik_kg + (d_km * agirlik_kg) // 20 + 115 * (agirlik_kg // 50)
    )
    ex = mkt_dc - 80
    m_dwm = (
        3 * mkt_dc + (agirlik_kg * mkt_dc) // 250
        if mkt_dc <= 80
        else (
            180 + 18 * ex + (d_km * ex) // 4 + (agirlik_kg * ex) // 40
            if d_km <= 50
            else 180 + 18 * ex + (d_km * ex) // 4 + (agirlik_kg * ex) // 40 + (d_km * (agirlik_kg // 25) * ex) // 12
        )
    )
    k_approx = 350 * (k_cas - 1) if k_cas < 3 else -500 - 60 * k_cas
    return l_dw + m_dwm + k_approx
""".strip(),
    "P_cryo_pallet_excursion_dwkm": """
def cand(d_km, agirlik_kg, k_cas, mkt_dc):
    k_cap = k_cas if k_cas <= 8 else 8
    ex = mkt_dc - 80
    l_dw = (
        4200 + 28 * d_km + 14 * agirlik_kg + (d_km * agirlik_kg) // 25 + 95 * (agirlik_kg // 50)
        if d_km <= 50
        else 4600 + 22 * d_km + 15 * agirlik_kg + (d_km * agirlik_kg) // 20 + 115 * (agirlik_kg // 50)
    )
    v_approx = 300 * (k_cas - 1) if k_cas < 3 else -900 - 100 * k_cap
    m_cryo = (
        3 * mkt_dc + (agirlik_kg * mkt_dc) // 250
        if mkt_dc <= 80
        else 40 + 14 * ex + (d_km * ex) // 5 + (agirlik_kg * ex) // 50 + (25 * k_cap * ex) // 10
    )
    return l_dw + v_approx + m_cryo
""".strip(),
}


class _VarSubstituter(ast.NodeTransformer):
    def __init__(self, subst_map: Dict[str, ast.expr]) -> None:
        super().__init__()
        self.subst_map = subst_map

    def visit_Name(self, node: ast.Name) -> ast.AST:
        if isinstance(node.ctx, ast.Load) and node.id in self.subst_map:
            return copy.deepcopy(self.subst_map[node.id])
        return node


def _subst_consts(expr: ast.expr, mapping: Dict[str, int]) -> ast.expr:
    out = _VarSubstituter({k: ast.Constant(value=int(v)) for k, v in mapping.items()}).visit(copy.deepcopy(expr))
    ast.fix_missing_locations(out)
    return out


def extract_pure_return_expr(func_src: str) -> ast.expr:
    mod = ast.parse(func_src)
    if len(mod.body) != 1 or not isinstance(mod.body[0], ast.FunctionDef):
        raise ValueError("Expected single FunctionDef")
    env: Dict[str, ast.expr] = {}
    for stmt in mod.body[0].body:
        if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
            env[stmt.targets[0].id] = _VarSubstituter(env).visit(copy.deepcopy(stmt.value))
        elif isinstance(stmt, ast.Return) and stmt.value is not None:
            out_expr = _VarSubstituter(env).visit(copy.deepcopy(stmt.value))
            ast.fix_missing_locations(out_expr)
            return out_expr
        else:
            raise ValueError(f"Unsupported statement: {type(stmt).__name__}")
    raise ValueError("FunctionDef missing return statement")


def substitute_cube_vertex_ast(expr: ast.expr, anchor: Point4D, active_indices: Iterable[int]) -> ast.expr:
    active = set(active_indices)
    return _subst_consts(expr, {v: anchor[i] for i, v in enumerate(VAR_NAMES_4D) if i not in active})


def build_mobius_delta_ast(parent_expr: ast.expr, subset: Tuple[int, ...], anchor: Point4D) -> ast.expr:
    s_len = len(subset)
    signed_terms: List[Tuple[int, ast.expr]] = []
    for r in range(s_len + 1):
        sign = 1 if ((s_len - r) % 2 == 0) else -1
        for sub_t in itertools.combinations(subset, r):
            signed_terms.append((sign, substitute_cube_vertex_ast(parent_expr, anchor, sub_t)))
    first_sign, first_expr = signed_terms[0]
    acc: ast.expr = first_expr if first_sign > 0 else ast.BinOp(ast.Constant(0), ast.Sub(), first_expr)
    for sign, term in signed_terms[1:]:
        acc = ast.BinOp(left=acc, op=ast.Add() if sign > 0 else ast.Sub(), right=term)
    ast.fix_missing_locations(acc)
    return acc


def count_ast_nodes(node: ast.AST) -> int:
    return sum(1 for _ in ast.walk(node))


def compile_pure_ast_function(
    func_def: ast.FunctionDef, expected_name: str = "synthesized_tariff"
) -> Tuple[Callable[[int, int, int, int], int], types.CodeType]:
    mod = ast.Module(body=[func_def], type_ignores=[])
    ast.fix_missing_locations(mod)
    ns: Dict[str, Any] = {"__builtins__": {}}
    exec(compile(mod, filename="<pure_ast_mobius4d>", mode="exec"), ns, ns)
    fn = ns[expected_name]
    return fn, fn.__code__


def compose_specialist_cell_expr(parent_exprs: Dict[str, ast.expr], regime: Optional[RegimeKey]) -> ast.expr:
    """Inclusion-exclusion composition of specialist AST parents inside regime cell r."""
    p_line = parent_exprs["P_linehaul_dw"]
    p_veron = parent_exprs["P_veron_consolidation_dwk"]
    therm = (
        parent_exprs["P_cryo_pallet_excursion_dwkm"]
        if (regime is not None and regime[1] == 1 and regime[2] == 1)
        else parent_exprs["P_arrhenius_excursion_dwm"]
    )
    d_ref = 0 if (regime is None or regime[0] == 0) else 51
    l_dw = ast.BinOp(_subst_consts(p_line, {"k_cas": 1, "mkt_dc": 20}), ast.Sub(), ast.Constant(60))
    lv_dwk = _subst_consts(p_veron, {"mkt_dc": 0})
    therm_k = _subst_consts(therm, {"d_km": d_ref, "agirlik_kg": 0, "mkt_dc": 0})
    l_ref = _subst_consts(l_dw, {"d_km": d_ref, "agirlik_kg": 0})
    k_approx = ast.BinOp(therm_k, ast.Sub(), l_ref)
    m_pure = ast.BinOp(ast.BinOp(copy.deepcopy(therm), ast.Sub(), l_dw), ast.Sub(), k_approx)
    combined = ast.BinOp(lv_dwk, ast.Add(), m_pure)
    ast.fix_missing_locations(combined)
    return combined


# ============================================================================
# 4. 4D Egg-Style E-Graph Equality Saturation Engine (Willsey et al., 2021)
# ============================================================================

@dataclass(frozen=True)
class ENode:
    op: str
    children: Tuple[int, ...] = ()
    literal: Optional[Any] = None


@dataclass(frozen=True)
class EClassAnalysisData:
    const_val: Optional[int]
    lo: Optional[int]
    hi: Optional[int]
    free_vars: FrozenSet[str]


class Mobius4DEGraphSaturator:
    """Egg-style equality saturation with deferred rebuild() and interval/constant e-class analysis."""

    def __init__(self, regime: Optional[RegimeKey] = None) -> None:
        self.regime = regime
        self.var_bounds = get_regime_variable_bounds(regime)
        self.parents_uf: List[int] = []
        self.eclasses: Dict[int, Set[ENode]] = {}
        self.hashcons: Dict[ENode, int] = {}
        self.parent_uses: Dict[int, List[Tuple[ENode, int]]] = {}
        self.analysis: Dict[int, EClassAnalysisData] = {}
        self.worklist: List[int] = []

    def find(self, eclass_id: int) -> int:
        root = eclass_id
        while self.parents_uf[root] != root:
            root = self.parents_uf[root]
        curr = eclass_id
        while self.parents_uf[curr] != root:
            nxt = self.parents_uf[curr]
            self.parents_uf[curr] = root
            curr = nxt
        return root

    def canonicalize(self, enode: ENode) -> ENode:
        if not enode.children:
            return enode
        return ENode(enode.op, tuple(self.find(c) for c in enode.children), enode.literal)

    def _make_analysis(self, enode: ENode) -> EClassAnalysisData:
        if enode.op == "const":
            v = int(enode.literal)
            return EClassAnalysisData(v, v, v, frozenset())
        if enode.op == "var":
            vname = str(enode.literal)
            lo, hi = self.var_bounds.get(vname, (None, None))
            cval = lo if (lo is not None and hi is not None and lo == hi) else None
            return EClassAnalysisData(cval, lo, hi, frozenset() if cval is not None else frozenset([vname]))

        cd = [self.analysis[self.find(cid)] for cid in enode.children]
        fvars: Set[str] = set().union(*(d.free_vars for d in cd))
        cval: Optional[int] = None
        lo: Optional[int] = None
        hi: Optional[int] = None

        if enode.op == "+" and len(cd) == 2:
            lo = (cd[0].lo + cd[1].lo) if (cd[0].lo is not None and cd[1].lo is not None) else None
            hi = (cd[0].hi + cd[1].hi) if (cd[0].hi is not None and cd[1].hi is not None) else None
            if cd[0].const_val is not None and cd[1].const_val is not None:
                cval = cd[0].const_val + cd[1].const_val
        elif enode.op == "-" and len(cd) == 2:
            lo = (cd[0].lo - cd[1].hi) if (cd[0].lo is not None and cd[1].hi is not None) else None
            hi = (cd[0].hi - cd[1].lo) if (cd[0].hi is not None and cd[1].lo is not None) else None
            if cd[0].const_val is not None and cd[1].const_val is not None:
                cval = cd[0].const_val - cd[1].const_val
        elif enode.op == "*" and len(cd) == 2:
            if cd[0].const_val is not None and cd[1].const_val is not None:
                cval = cd[0].const_val * cd[1].const_val
            elif cd[0].const_val == 0 or cd[1].const_val == 0:
                cval = 0
        elif enode.op == "//" and len(cd) == 2:
            if cd[0].const_val is not None and cd[1].const_val not in (None, 0):
                cval = cd[0].const_val // int(cd[1].const_val)
        elif enode.op == "ifexp" and len(cd) == 3 and cd[0].const_val is not None:
            return cd[1] if cd[0].const_val != 0 else cd[2]
        elif enode.op in ("<=", "<", ">=", ">", "==") and len(cd) == 2:
            d0, d1 = cd[0], cd[1]
            lo, hi = 0, 1
            if d0.const_val is not None and d1.const_val is not None:
                a, b = d0.const_val, d1.const_val
                cval = int(
                    (enode.op == "<=" and a <= b)
                    or (enode.op == "<" and a < b)
                    or (enode.op == ">=" and a >= b)
                    or (enode.op == ">" and a > b)
                    or (enode.op == "==" and a == b)
                )
            elif enode.op == "<=":
                if d0.hi is not None and d1.lo is not None and d0.hi <= d1.lo:
                    cval = 1
                elif d0.lo is not None and d1.hi is not None and d0.lo > d1.hi:
                    cval = 0
            elif enode.op == "<":
                if d0.hi is not None and d1.lo is not None and d0.hi < d1.lo:
                    cval = 1
                elif d0.lo is not None and d1.hi is not None and d0.lo >= d1.hi:
                    cval = 0
            elif enode.op == ">=":
                if d0.lo is not None and d1.hi is not None and d0.lo >= d1.hi:
                    cval = 1
                elif d0.hi is not None and d1.lo is not None and d0.hi < d1.lo:
                    cval = 0
            elif enode.op == ">":
                if d0.lo is not None and d1.hi is not None and d0.lo > d1.hi:
                    cval = 1
                elif d0.hi is not None and d1.lo is not None and d0.hi <= d1.lo:
                    cval = 0

        if cval is None and lo is not None and hi is not None and lo == hi:
            cval = lo
        if cval is not None:
            return EClassAnalysisData(cval, cval, cval, frozenset())
        return EClassAnalysisData(None, lo, hi, frozenset(fvars))

    @staticmethod
    def _join_analysis(d1: EClassAnalysisData, d2: EClassAnalysisData) -> EClassAnalysisData:
        if d1.const_val is not None and d2.const_val is not None and d1.const_val != d2.const_val:
            raise AssertionError(f"E-Graph constant conflict: {d1.const_val} != {d2.const_val}")
        cval = d1.const_val if d1.const_val is not None else d2.const_val
        lo = max(d1.lo, d2.lo) if (d1.lo is not None and d2.lo is not None) else (d1.lo if d1.lo is not None else d2.lo)
        hi = min(d1.hi, d2.hi) if (d1.hi is not None and d2.hi is not None) else (d1.hi if d1.hi is not None else d2.hi)
        if cval is None and lo is not None and hi is not None and lo == hi:
            cval = lo
        if cval is not None:
            return EClassAnalysisData(cval, cval, cval, frozenset())
        return EClassAnalysisData(None, lo, hi, d1.free_vars & d2.free_vars)

    def _modify_analysis(self, eclass_id: int) -> None:
        cid = self.find(eclass_id)
        cval = self.analysis[cid].const_val
        if cval is not None:
            cnode = ENode("const", (), cval)
            if cnode not in self.eclasses[cid]:
                self.merge(cid, self.add(cnode))

    def add(self, enode: ENode) -> int:
        canon = self.canonicalize(enode)
        if canon in self.hashcons:
            return self.find(self.hashcons[canon])
        nid = len(self.parents_uf)
        self.parents_uf.append(nid)
        self.eclasses[nid] = {canon}
        self.parent_uses[nid] = []
        self.hashcons[canon] = nid
        for ch_id in canon.children:
            self.parent_uses[self.find(ch_id)].append((canon, nid))
        self.analysis[nid] = self._make_analysis(canon)
        self._modify_analysis(nid)
        return self.find(nid)

    def merge(self, id1: int, id2: int) -> int:
        r1, r2 = self.find(id1), self.find(id2)
        if r1 == r2:
            return r1
        self.parents_uf[r2] = r1
        self.eclasses[r1].update(self.eclasses.pop(r2))
        self.parent_uses[r1].extend(self.parent_uses.pop(r2))
        self.analysis[r1] = self._join_analysis(self.analysis[r1], self.analysis.pop(r2))
        self.worklist.append(r1)
        return r1

    def rebuild(self) -> None:
        while self.worklist:
            todo = {self.find(cid) for cid in self.worklist}
            self.worklist.clear()
            for cid in todo:
                self._repair(cid)

    def _repair(self, eclass_id: int) -> None:
        cid = self.find(eclass_id)
        uses = self.parent_uses.get(cid, [])
        for p_node, p_ec in uses:
            self.hashcons.pop(p_node, None)
            self.hashcons[self.canonicalize(p_node)] = self.find(p_ec)
        dedup: Dict[ENode, int] = {}
        for p_node, p_ec in uses:
            cp = self.canonicalize(p_node)
            pr = self.find(p_ec)
            if cp in dedup:
                self.merge(pr, dedup[cp])
            dedup[cp] = self.find(pr)
        cid = self.find(cid)
        self.parent_uses[cid] = [(n, self.find(ec)) for n, ec in dedup.items()]
        self._modify_analysis(cid)
        cid = self.find(cid)
        for p_node, p_ec in list(self.parent_uses.get(cid, [])):
            pr = self.find(p_ec)
            joined = self._join_analysis(self.analysis[pr], self._make_analysis(p_node))
            if joined != self.analysis[pr]:
                self.analysis[pr] = joined
                self.worklist.append(pr)

    def add_ast(self, expr: ast.expr) -> int:
        if isinstance(expr, ast.Constant) and isinstance(expr.value, int) and not isinstance(expr.value, bool):
            return self.add(ENode("const", literal=int(expr.value)))
        if isinstance(expr, ast.Name):
            return self.add(ENode("var", literal=expr.id))
        if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.USub):
            return self.add(ENode("-", (self.add(ENode("const", literal=0)), self.add_ast(expr.operand))))
        if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.UAdd):
            return self.add_ast(expr.operand)
        if isinstance(expr, ast.BinOp):
            lid, rid = self.add_ast(expr.left), self.add_ast(expr.right)
            for cls_t, sym in ((ast.Add, "+"), (ast.Sub, "-"), (ast.Mult, "*"), (ast.FloorDiv, "//")):
                if isinstance(expr.op, cls_t):
                    return self.add(ENode(sym, (lid, rid)))
        if isinstance(expr, ast.IfExp):
            return self.add(ENode("ifexp", (self.add_ast(expr.test), self.add_ast(expr.body), self.add_ast(expr.orelse))))
        if isinstance(expr, ast.Compare) and len(expr.ops) == 1 and len(expr.comparators) == 1:
            lid, rid = self.add_ast(expr.left), self.add_ast(expr.comparators[0])
            for cls_t, sym in ((ast.LtE, "<="), (ast.Lt, "<"), (ast.GtE, ">="), (ast.Gt, ">"), (ast.Eq, "==")):
                if isinstance(expr.ops[0], cls_t):
                    return self.add(ENode(sym, (lid, rid)))
        raise ValueError(f"Unsupported AST node in EGraph: {ast.dump(expr)}")

    def is_zero(self, eclass_id: int) -> bool:
        return self.analysis[self.find(eclass_id)].const_val == 0

    def _linear_form_memo(
        self,
        eclass_id: int,
        memo: Dict[int, Tuple[Dict[int, int], int]],
        active: Set[int],
    ) -> Tuple[Dict[int, int], int]:
        cid = self.find(eclass_id)
        if cid in memo:
            return memo[cid]
        cval = self.analysis[cid].const_val
        if cval is not None:
            res: Tuple[Dict[int, int], int] = ({}, cval)
            memo[cid] = res
            return res
        if cid not in active:
            nxt_active = active | {cid}
            ordered = sorted(self.eclasses[cid], key=lambda n: (n.op, n.children))
            for en in ordered:
                if en.op in ("+", "-") and len(en.children) == 2:
                    lc_map, l_off = self._linear_form_memo(en.children[0], memo, nxt_active)
                    rc_map, r_off = self._linear_form_memo(en.children[1], memo, nxt_active)
                    merged = dict(lc_map)
                    sgn = 1 if en.op == "+" else -1
                    for k_id, v_cnt in rc_map.items():
                        nv = merged.get(k_id, 0) + sgn * v_cnt
                        if nv == 0:
                            merged.pop(k_id, None)
                        else:
                            merged[k_id] = nv
                    res = (merged, l_off + sgn * r_off)
                    memo[cid] = res
                    return res
            for en in ordered:
                if en.op == "*" and len(en.children) == 2:
                    l_id, r_id = self.find(en.children[0]), self.find(en.children[1])
                    lc, rc = self.analysis[l_id].const_val, self.analysis[r_id].const_val
                    if lc is not None and rc is None:
                        res = ({r_id: lc} if lc != 0 else {}, 0)
                        memo[cid] = res
                        return res
                    if rc is not None and lc is None:
                        res = ({l_id: rc} if rc != 0 else {}, 0)
                        memo[cid] = res
                        return res
        res = ({cid: 1}, 0)
        return res

    def _build_linear_combination(self, coeffs: Dict[int, int], const_offset: int) -> int:
        pos_terms: List[int] = []
        neg_terms: List[int] = []
        for cid in sorted(coeffs):
            k = coeffs[cid]
            if k == 0:
                continue
            tid = cid if abs(k) == 1 else self.add(ENode("*", (self.add(ENode("const", literal=abs(k))), cid)))
            (pos_terms if k > 0 else neg_terms).append(tid)
        if not pos_terms and not neg_terms:
            return self.add(ENode("const", literal=const_offset))
        acc: Optional[int] = self.add(ENode("const", literal=const_offset)) if const_offset > 0 else None
        for tid in pos_terms:
            acc = tid if acc is None else self.add(ENode("+", (acc, tid)))
        if acc is None:
            acc = self.add(ENode("const", literal=const_offset))
            for tid in neg_terms:
                acc = self.add(ENode("-", (acc, tid)))
            return acc
        for tid in neg_terms:
            acc = self.add(ENode("-", (acc, tid)))
        if const_offset < 0:
            acc = self.add(ENode("-", (acc, self.add(ENode("const", literal=-const_offset)))))
        return acc

    def saturate(self, max_iters: int = 12) -> int:
        self.rebuild()
        zero_id, one_id = self.add(ENode("const", literal=0)), self.add(ENode("const", literal=1))
        self.rebuild()
        iters = 0
        for _ in range(max_iters):
            iters += 1
            zero_id, one_id = self.find(zero_id), self.find(one_id)
            pending_nodes: List[Tuple[int, ENode]] = []
            pending_merges: List[Tuple[int, int]] = []
            lin_rewrites: List[Tuple[int, Dict[int, int], int]] = []
            lin_memo: Dict[int, Tuple[Dict[int, int], int]] = {}

            for cid in sorted(self.eclasses):
                c_root = self.find(cid)
                has_add_sub = False
                for en in list(self.eclasses[c_root]):
                    op, ch = en.op, en.children
                    if op in ("+", "-"):
                        has_add_sub = True
                    if op == "+" and len(ch) == 2:
                        a, b = self.find(ch[0]), self.find(ch[1])
                        if b == zero_id:
                            pending_merges.append((c_root, a))
                        if a == zero_id:
                            pending_merges.append((c_root, b))
                    elif op == "-" and len(ch) == 2:
                        a, b = self.find(ch[0]), self.find(ch[1])
                        if b == zero_id:
                            pending_merges.append((c_root, a))
                        if a == b:
                            pending_merges.append((c_root, zero_id))
                    elif op == "*" and len(ch) == 2:
                        a, b = self.find(ch[0]), self.find(ch[1])
                        if a == zero_id or b == zero_id:
                            pending_merges.append((c_root, zero_id))
                        elif b == one_id:
                            pending_merges.append((c_root, a))
                        elif a == one_id:
                            pending_merges.append((c_root, b))
                        if a > b:
                            pending_nodes.append((c_root, ENode("*", (b, a))))
                    elif op == "//" and len(ch) == 2:
                        a, b = self.find(ch[0]), self.find(ch[1])
                        if a == zero_id and self.analysis[b].const_val not in (None, 0):
                            pending_merges.append((c_root, zero_id))
                        elif b == one_id:
                            pending_merges.append((c_root, a))
                    elif op == "ifexp" and len(ch) == 3:
                        cc, tb, eb = self.find(ch[0]), self.find(ch[1]), self.find(ch[2])
                        cv = self.analysis[cc].const_val
                        if cv is not None:
                            pending_merges.append((c_root, tb if cv != 0 else eb))
                        elif tb == eb:
                            pending_merges.append((c_root, tb))

                if has_add_sub and self.analysis[c_root].const_val is None:
                    c_map, coff = self._linear_form_memo(c_root, lin_memo, set())
                    lin_rewrites.append((c_root, dict(c_map), coff))

            changed = False
            before_sig = (len(self.eclasses), len(self.hashcons))
            for t_cid, new_en in pending_nodes:
                nid = self.add(new_en)
                if self.find(t_cid) != self.find(nid):
                    self.merge(t_cid, nid)
                    changed = True
            for c1, c2 in pending_merges:
                if self.find(c1) != self.find(c2):
                    self.merge(c1, c2)
                    changed = True
            for t_cid, coeffs, coff in lin_rewrites:
                lid = self._build_linear_combination(coeffs, coff)
                if self.find(t_cid) != self.find(lid):
                    self.merge(t_cid, lid)
                    changed = True
            self.rebuild()
            if not changed and (len(self.eclasses), len(self.hashcons)) == before_sig:
                break
        return iters

    def extract_best_ast(self, root_eclass: int) -> ast.expr:
        self.rebuild()
        best_cost: Dict[int, int] = {}
        best_node: Dict[int, ENode] = {}
        changed = True
        while changed:
            changed = False
            for cid, enodes in self.eclasses.items():
                c_root = self.find(cid)
                for en in enodes:
                    canon = self.canonicalize(en)
                    if any(ch_id not in best_cost for ch_id in canon.children):
                        continue
                    cost = 1 + sum(best_cost[ch_id] for ch_id in canon.children)
                    if c_root not in best_cost or cost < best_cost[c_root]:
                        best_cost[c_root] = cost
                        best_node[c_root] = canon
                        changed = True

        bin_map = {"+": ast.Add, "-": ast.Sub, "*": ast.Mult, "//": ast.FloorDiv}
        cmp_map = {"<=": ast.LtE, "<": ast.Lt, ">=": ast.GtE, ">": ast.Gt, "==": ast.Eq}

        def _to_ast(cid: int) -> ast.expr:
            en = best_node[self.find(cid)]
            if en.op == "const":
                v = int(en.literal)
                return ast.Constant(v) if v >= 0 else ast.BinOp(ast.Constant(0), ast.Sub(), ast.Constant(-v))
            if en.op == "var":
                return ast.Name(id=str(en.literal), ctx=ast.Load())
            if en.op in bin_map:
                return ast.BinOp(_to_ast(en.children[0]), bin_map[en.op](), _to_ast(en.children[1]))
            if en.op == "ifexp":
                return ast.IfExp(_to_ast(en.children[0]), _to_ast(en.children[1]), _to_ast(en.children[2]))
            if en.op in cmp_map:
                return ast.Compare(_to_ast(en.children[0]), [cmp_map[en.op]()], [_to_ast(en.children[1])])
            raise ValueError(f"Cannot extract AST for e-node: {en}")

        extracted = _to_ast(root_eclass)
        ast.fix_missing_locations(extracted)
        return extracted


# ============================================================================
# 5. Single-Anchor Deadend vs Regime-Charted Multi-Anchor 4D Mobius Splicer
# ============================================================================

@dataclass
class CellMobiusSynthesisReport:
    regime: RegimeKey
    anchor: Point4D
    raw_mobius_ast_nodes: int
    saturated_ast_nodes: int
    node_reduction_pct: float
    zero_interaction_subsets: Tuple[Tuple[int, ...], ...]
    active_interaction_subsets: Tuple[Tuple[int, ...], ...]
    saturation_iters: int


@dataclass
class Mobius4DSynthesisArtifact:
    operator_id: str
    function_def_raw: ast.FunctionDef
    function_def_saturated: ast.FunctionDef
    compiled_raw_fn: Callable[[int, int, int, int], int]
    compiled_saturated_fn: Callable[[int, int, int, int], int]
    raw_code_co_names: Tuple[str, ...]
    saturated_code_co_names: Tuple[str, ...]
    total_raw_mobius_nodes: int
    total_saturated_nodes: int
    overall_node_reduction_pct: float
    cell_reports: Dict[RegimeKey, CellMobiusSynthesisReport]


def _make_pure_max_ifexp(lhs: ast.expr, rhs: ast.expr) -> ast.expr:
    return ast.IfExp(
        test=ast.Compare(copy.deepcopy(lhs), [ast.GtE()], [copy.deepcopy(rhs)]),
        body=copy.deepcopy(lhs),
        orelse=copy.deepcopy(rhs),
    )


def _assign_local(name: str, val: ast.expr) -> ast.Assign:
    return ast.Assign(targets=[ast.Name(id=name, ctx=ast.Store())], value=val)


def _load_local(name: str) -> ast.Name:
    return ast.Name(id=name, ctx=ast.Load())


def _wrap_4d_func(name: str, body: List[ast.stmt]) -> ast.FunctionDef:
    fdef = ast.FunctionDef(
        name=name,
        args=ast.arguments([], [ast.arg(arg=v) for v in VAR_NAMES_4D], None, [], [], None, []),
        body=body,
        decorator_list=[],
    )
    ast.fix_missing_locations(fdef)
    return fdef


class Op_SingleAnchorMobius4DSplice:
    """DEADEND-K4-SINGLE-ANCHOR-MOBIUS-CROSS-REGIME-LEAKAGE-20261129 baseline at a0=(30,250,2,50)."""

    OPERATOR_ID = "OP-K4-SINGLE-ANCHOR-MOBIUS4D-V12-DEADEND"

    def __init__(self, anchor: Point4D = SINGLE_GLOBAL_ANCHOR_V12) -> None:
        self.anchor = anchor
        self.parent_exprs = {k: extract_pure_return_expr(v) for k, v in SPECIALIST_PARENT_SOURCES.items()}

    def synthesize(
        self, func_name: str = "single_anchor_mobius4d_v12"
    ) -> Tuple[ast.FunctionDef, Callable[[int, int, int, int], int], types.CodeType]:
        base = substitute_cube_vertex_ast(self.parent_exprs["P_veron_consolidation_dwk"], self.anchor, ())
        acc: ast.expr = ast.BinOp(base, ast.Add(), ast.Constant((self.anchor[1] * self.anchor[3]) // 250))
        for subset in ALL_NONEMPTY_SUBSETS_4D:
            owner = "P_veron_consolidation_dwk" if 3 not in subset else ("P_cryo_pallet_excursion_dwkm" if 2 in subset else "P_arrhenius_excursion_dwm")
            acc = ast.BinOp(acc, ast.Add(), build_mobius_delta_ast(self.parent_exprs[owner], subset, self.anchor))
        eg = Mobius4DEGraphSaturator(regime=None)
        rid = eg.add_ast(acc)
        eg.saturate(max_iters=10)
        fdef = _wrap_4d_func(func_name, [ast.Return(value=eg.extract_best_ast(rid))])
        fn, code_obj = compile_pure_ast_function(fdef, expected_name=func_name)
        return fdef, fn, code_obj


class Op_RegimeChartedMobius4DColdChainSplice:
    """FLEX-202611291406-649788 8-Cell Multi-Anchor 4D Mobius AST Splicer + Knot-Floor Arbitrage Lock."""

    OPERATOR_ID = "OP-K4-REGIME-CHARTED-MOBIUS4D-COLDCHAIN-SPLICE-V13"

    def __init__(self) -> None:
        self.parent_exprs = {k: extract_pure_return_expr(v) for k, v in SPECIALIST_PARENT_SOURCES.items()}

    def _build_cell_raw_mobius_sum(self, regime: RegimeKey) -> Tuple[ast.expr, ast.expr, CellMobiusSynthesisReport]:
        anchor = CANONICAL_REGIME_ANCHORS_8[regime]
        pre_eg = Mobius4DEGraphSaturator(regime=regime)
        pre_id = pre_eg.add_ast(compose_specialist_cell_expr(self.parent_exprs, regime))
        pre_eg.saturate(max_iters=8)
        clean_cell = pre_eg.extract_best_ast(pre_id)

        egraph = Mobius4DEGraphSaturator(regime=regime)
        delta_cids: Dict[Tuple[int, ...], int] = {}
        raw_sum: ast.expr = substitute_cube_vertex_ast(clean_cell, anchor, ())
        for subset in ALL_NONEMPTY_SUBSETS_4D:
            d_ast = build_mobius_delta_ast(clean_cell, subset, anchor)
            delta_cids[subset] = egraph.add_ast(d_ast)
            raw_sum = ast.BinOp(raw_sum, ast.Add(), d_ast)

        raw_nodes = count_ast_nodes(raw_sum)
        root_cid = egraph.add_ast(raw_sum)
        iters = egraph.saturate(max_iters=12)
        sat_expr = egraph.extract_best_ast(root_cid)
        sat_nodes = count_ast_nodes(sat_expr)

        zeros = tuple(s for s in ALL_NONEMPTY_SUBSETS_4D if egraph.is_zero(delta_cids[s]))
        actives = tuple(s for s in ALL_NONEMPTY_SUBSETS_4D if not egraph.is_zero(delta_cids[s]))
        red_pct = (100.0 * float(raw_nodes - sat_nodes) / float(raw_nodes)) if raw_nodes > 0 else 0.0
        return raw_sum, sat_expr, CellMobiusSynthesisReport(regime, anchor, raw_nodes, sat_nodes, red_pct, zeros, actives, iters)

    @staticmethod
    def _assemble_regime_locked_function(cell_exprs: Dict[RegimeKey, ast.expr], func_name: str) -> ast.FunctionDef:
        def _rk_branch(r_k: int) -> List[ast.stmt]:
            c00, c10, c01, c11 = cell_exprs[(0, r_k, 0)], cell_exprs[(1, r_k, 0)], cell_exprs[(0, r_k, 1)], cell_exprs[(1, r_k, 1)]
            b00 = [ast.Return(value=copy.deepcopy(c00))]
            b10 = [
                _assign_local("knot_floor", _subst_consts(c00, {"d_km": 50})),
                _assign_local("raw_cell", copy.deepcopy(c10)),
                ast.Return(value=_make_pure_max_ifexp(_load_local("knot_floor"), _load_local("raw_cell"))),
            ]
            b01 = [
                _assign_local("knot_floor", _subst_consts(c00, {"mkt_dc": 80})),
                _assign_local("raw_cell", copy.deepcopy(c01)),
                ast.Return(value=_make_pure_max_ifexp(_load_local("knot_floor"), _load_local("raw_cell"))),
            ]
            b11 = [
                _assign_local("f_corner", _subst_consts(c00, {"d_km": 50, "mkt_dc": 80})),
                _assign_local("f_d50_raw", _subst_consts(c01, {"d_km": 50})),
                _assign_local("f_d50", _make_pure_max_ifexp(_load_local("f_corner"), _load_local("f_d50_raw"))),
                _assign_local("f_m80_raw", _subst_consts(c10, {"mkt_dc": 80})),
                _assign_local("f_m80", _make_pure_max_ifexp(_load_local("f_corner"), _load_local("f_m80_raw"))),
                _assign_local("knot_floor", _make_pure_max_ifexp(_load_local("f_d50"), _load_local("f_m80"))),
                _assign_local("raw_cell", copy.deepcopy(c11)),
                ast.Return(value=_make_pure_max_ifexp(_load_local("knot_floor"), _load_local("raw_cell"))),
            ]
            d_le_50 = ast.Compare(_load_local("d_km"), [ast.LtE()], [ast.Constant(50)])
            m_le_80 = ast.Compare(_load_local("mkt_dc"), [ast.LtE()], [ast.Constant(80)])
            return [ast.If(d_le_50, [ast.If(m_le_80, b00, b01)], [ast.If(copy.deepcopy(m_le_80), b10, b11)])]

        k_lt_3 = ast.Compare(_load_local("k_cas"), [ast.Lt()], [ast.Constant(3)])
        return _wrap_4d_func(func_name, [ast.If(k_lt_3, _rk_branch(0), _rk_branch(1))])

    def synthesize(self) -> Mobius4DSynthesisArtifact:
        raw_cells: Dict[RegimeKey, ast.expr] = {}
        sat_cells: Dict[RegimeKey, ast.expr] = {}
        reports: Dict[RegimeKey, CellMobiusSynthesisReport] = {}
        for rk in ALL_REGIME_KEYS_8:
            raw_cells[rk], sat_cells[rk], reports[rk] = self._build_cell_raw_mobius_sum(rk)
        total_raw = sum(r.raw_mobius_ast_nodes for r in reports.values())
        total_sat = sum(r.saturated_ast_nodes for r in reports.values())
        fdef_raw = self._assemble_regime_locked_function(raw_cells, "regime_mobius4d_raw")
        fdef_sat = self._assemble_regime_locked_function(sat_cells, "regime_mobius4d_saturated")
        fn_raw, code_raw = compile_pure_ast_function(fdef_raw, "regime_mobius4d_raw")
        fn_sat, code_sat = compile_pure_ast_function(fdef_sat, "regime_mobius4d_saturated")
        red = (100.0 * float(total_raw - total_sat) / float(total_raw)) if total_raw > 0 else 0.0
        return Mobius4DSynthesisArtifact(
            self.OPERATOR_ID, fdef_raw, fdef_sat, fn_raw, fn_sat,
            tuple(code_raw.co_names), tuple(code_sat.co_names), total_raw, total_sat, red, reports,
        )


# ============================================================================
# 6. Train (40 cases) & OOD (400 cases) Benchmarks + 1500 Deterministic PBT
# ============================================================================

def build_40_train_cases() -> List[Point4D]:
    d_ch = {0: [8, 20, 32, 44, 50], 1: [51, 68, 95, 130, 165]}
    w_ch = [0, 75, 180, 340, 520]
    k_ch = {0: [1, 2, 1, 2, 2], 1: [3, 4, 5, 6, 4]}
    m_ch = {0: [20, 38, 55, 72, 80], 1: [81, 86, 92, 98, 105]}
    return [
        (d_ch[rk[0]][i], w_ch[(i + r_idx) % 5], k_ch[rk[1]][i], m_ch[rk[2]][i])
        for r_idx, rk in enumerate(ALL_REGIME_KEYS_8)
        for i in range(5)
    ]


def build_400_ood_cases() -> List[Point4D]:
    cases: List[Point4D] = []
    knot_ds = [0, 49, 50, 51, 52, 180, 360, 640]
    knot_ms = [15, 79, 80, 81, 82, 96, 118, 140]
    for idx in range(80):
        cases.append((knot_ds[idx % 8], (idx * 37) % 2400, 1 + (idx % 11), knot_ms[(idx // 8) % 8]))
    state = 0x20261129
    for _ in range(320):
        state = (1664525 * state + 1013904223) & 0xFFFFFFFF
        d = state % 681
        state = (1664525 * state + 1013904223) & 0xFFFFFFFF
        w = state % 2801
        state = (1664525 * state + 1013904223) & 0xFFFFFFFF
        k = 1 + (state % 12)
        state = (1664525 * state + 1013904223) & 0xFFFFFFFF
        m = 15 + (state % 131)
        cases.append((d, w, k, m))
    return cases


def evaluate_rmse_cents(
    candidate_fn: Callable[[int, int, int, int], int], cases: Sequence[Point4D]
) -> Tuple[float, int, int]:
    sq_sum, max_err, exact = 0.0, 0, 0
    for d, w, k, m in cases:
        err = abs(int(candidate_fn(d, w, k, m)) - oracle_coldchain_tariff_4d_cents(d, w, k, m))
        sq_sum += float(err * err)
        max_err = max(max_err, err)
        exact += int(err == 0)
    return math.sqrt(sq_sum / float(len(cases))), max_err, exact


@dataclass
class PBTVerificationSummary:
    total_trials: int
    reconstruction_mismatches: int
    egraph_equivalence_mismatches: int
    distance_arbitrage_violations: int
    weight_arbitrage_violations: int
    mkt_arbitrage_violations: int
    knot_50_51_violations: int
    knot_80_81_violations: int

    @property
    def total_failures(self) -> int:
        return (
            self.reconstruction_mismatches + self.egraph_equivalence_mismatches
            + self.distance_arbitrage_violations + self.weight_arbitrage_violations
            + self.mkt_arbitrage_violations + self.knot_50_51_violations + self.knot_80_81_violations
        )


def run_deterministic_1500_pbt(
    artifact: Mobius4DSynthesisArtifact, num_trials: int = 1500, seed: int = 20261129
) -> PBTVerificationSummary:
    state = seed & 0xFFFFFFFF

    def _next_int(mod: int) -> int:
        nonlocal state
        state = (1664525 * state + 1013904223) & 0xFFFFFFFF
        return int(state % mod)

    rec_err = eg_err = d_arb = w_arb = m_arb = k50_arb = k80_arb = 0
    fn_raw, fn_sat = artifact.compiled_raw_fn, artifact.compiled_saturated_fn

    for idx in range(num_trials):
        d = (48 + (idx % 6)) if (idx % 5 == 0) else _next_int(750)
        m = (78 + ((idx // 5) % 6)) if (idx % 5 == 0) else _next_int(150)
        w, k = _next_int(3000), 1 + _next_int(12)

        truth = oracle_coldchain_tariff_4d_cents(d, w, k, m)
        val_raw, val_sat = fn_raw(d, w, k, m), fn_sat(d, w, k, m)
        rk = classify_coldchain_regime(d, k, m)
        cell_fn = lambda dd, ww, kk, mm, _rk=rk: raw_coldchain_cell_cents(_rk, dd, ww, kk, mm)
        rec_cell, _ = mobius_reconstruct_4d_numeric(cell_fn, (d, w, k, m), CANONICAL_REGIME_ANCHORS_8[rk])

        rec_err += int(rec_cell != raw_coldchain_cell_cents(rk, d, w, k, m) or val_sat != truth)
        eg_err += int(val_raw != val_sat)
        d_arb += int(fn_sat(d + 1 + _next_int(25), w, k, m) < val_sat)
        w_arb += int(fn_sat(d, w + 1 + _next_int(80), k, m) < val_sat)
        m_arb += int(fn_sat(d, w, k, m + 1 + _next_int(15)) < val_sat)
        k50_arb += int(fn_sat(51, w, k, m) < fn_sat(50, w, k, m))
        k80_arb += int(fn_sat(d, w, k, 81) < fn_sat(d, w, k, 80))

    return PBTVerificationSummary(num_trials, rec_err, eg_err, d_arb, w_arb, m_arb, k50_arb, k80_arb)


# ============================================================================
# 7. 14-Variant AST Operator Pool, Schur-PSD Vendi (VS_1, VS_2) & 6-Ring Gate
# ============================================================================

def jacobi_symmetric_eigenvalues(matrix: Sequence[Sequence[float]], max_sweeps: int = 80) -> List[float]:
    n = len(matrix)
    a = [[float(matrix[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        if max((abs(a[p][q]) for p in range(n) for q in range(p + 1, n)), default=0.0) < 1e-14:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < 1e-15:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0.0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                a[p][p] -= t * apq
                a[q][q] += t * apq
                a[p][q] = a[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp, arq = a[r][p], a[r][q]
                        a[r][p] = a[p][r] = c * arp - s * arq
                        a[r][q] = a[q][r] = s * arp + c * arq
    return sorted([a[i][i] for i in range(n)], reverse=True)


@dataclass
class ASTPoolCandidate:
    variant_id: str
    family: str
    func_def: ast.FunctionDef
    compiled_fn: Callable[[int, int, int, int], int]
    co_names: Tuple[str, ...]


def build_14_ast_operator_variant_pool(
    champion_artifact: Optional[Mobius4DSynthesisArtifact] = None,
) -> List[ASTPoolCandidate]:
    if champion_artifact is None:
        champion_artifact = Op_RegimeChartedMobius4DColdChainSplice().synthesize()
    single_fdef, single_fn, single_code = Op_SingleAnchorMobius4DSplice().synthesize()
    specs: List[Tuple[str, str, str]] = [
        ("V01_MetroDistanceLinear", "1D_Marginal", "def cand(d_km, agirlik_kg, k_cas, mkt_dc):\n    return 4200 + 36 * d_km"),
        ("V02_AxleWeightStepOnly", "1D_StepFloor", "def cand(d_km, agirlik_kg, k_cas, mkt_dc):\n    return 4000 + 16 * agirlik_kg + 140 * (agirlik_kg // 50)"),
        ("V03_VeronStepConsolidator", "2D_Consolidation", "def cand(d_km, agirlik_kg, k_cas, mkt_dc):\n    return (4400 + 24 * d_km + 400 * k_cas) if k_cas < 3 else (3200 + 18 * d_km - 115 * (k_cas if k_cas <= 8 else 8))"),
        ("V04_ArrheniusThermalCliff", "2D_Thermal", "def cand(d_km, agirlik_kg, k_cas, mkt_dc):\n    return (4300 + 3 * mkt_dc) if mkt_dc <= 80 else (4540 + 26 * (mkt_dc - 80) + ((agirlik_kg * (mkt_dc - 80)) // 25))"),
        ("V05_LinehaulBilinearReefer", "2D_Bilinear", "def cand(d_km, agirlik_kg, k_cas, mkt_dc):\n    return 4250 + 25 * d_km + 14 * agirlik_kg + (d_km * agirlik_kg) // 18"),
        ("V06_SpecialistLinehaulParent", "Specialist_Parent", SPECIALIST_PARENT_SOURCES["P_linehaul_dw"]),
        ("V07_SpecialistVeron3DParent", "3D_Mobius_V12", SPECIALIST_PARENT_SOURCES["P_veron_consolidation_dwk"]),
        ("V08_SpecialistArrhenius3DParent", "3D_Thermal_Slice", SPECIALIST_PARENT_SOURCES["P_arrhenius_excursion_dwm"]),
        ("V09_SpecialistCryoPalletParent", "4D_Cryo_Slice", SPECIALIST_PARENT_SOURCES["P_cryo_pallet_excursion_dwkm"]),
        ("V10_PureMultiplicativeReeferCube", "HighOrder_Cube", "def cand(d_km, agirlik_kg, k_cas, mkt_dc):\n    return 4100 + ((d_km + 10) * (agirlik_kg + 40) * k_cas) // 400 + ((d_km * mkt_dc) // 20)"),
        ("V11_ModuloBucketColdDispatcher", "Modulo_Bucket", "def cand(d_km, agirlik_kg, k_cas, mkt_dc):\n    return 4350 + 20 * d_km + 12 * agirlik_kg - 65 * (agirlik_kg % 50) + 190 * ((mkt_dc // 20) * (mkt_dc // 20))"),
        ("V12_UnlockedPiecewiseThreshold", "Unlocked_Regime", "def cand(d_km, agirlik_kg, k_cas, mkt_dc):\n    b = 4200 + 28 * d_km if d_km <= 50 else 3600 + 20 * d_km\n    c = 300 * k_cas if k_cas < 3 else -1200 - 90 * k_cas\n    t = 3 * mkt_dc if mkt_dc <= 80 else 60 + 22 * (mkt_dc - 80)\n    return b + 14 * agirlik_kg + c + t"),
    ]
    pool: List[ASTPoolCandidate] = []
    for vid, fam, src in specs:
        fdef = ast.parse(src).body[0]
        assert isinstance(fdef, ast.FunctionDef)
        fn, code_obj = compile_pure_ast_function(fdef, expected_name=fdef.name)
        pool.append(ASTPoolCandidate(vid, fam, fdef, fn, tuple(code_obj.co_names)))
    pool.append(ASTPoolCandidate("V13_SingleAnchorMobius4DV12Deadend", "SingleAnchor_4D_Deadend", single_fdef, single_fn, tuple(single_code.co_names)))
    pool.append(ASTPoolCandidate("V14_RegimeChartedMobius4DEGraphChampion", "RegimeCharted_4D_Champion", champion_artifact.function_def_saturated, champion_artifact.compiled_saturated_fn, champion_artifact.saturated_code_co_names))
    return pool


def _ast_structural_feature_vector(
    cand: ASTPoolCandidate, probe_anchor: Point4D = (60, 200, 3, 85), probe_target: Point4D = (120, 550, 5, 102)
) -> List[float]:
    buckets = (ast.BinOp, ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod, ast.IfExp, ast.If, ast.Compare, ast.Assign, ast.Constant, ast.Name)
    counts = [0.0] * len(buckets)
    for node in ast.walk(cand.func_def):
        for idx, cls_t in enumerate(buckets):
            if isinstance(node, cls_t):
                counts[idx] += 1.0
    n_s = math.sqrt(sum(c * c for c in counts)) or 1.0
    vec_s = [math.sqrt(0.5) * (c / n_s) for c in counts]
    _, deltas = mobius_reconstruct_4d_numeric(cand.compiled_fn, probe_target, probe_anchor)
    mvals = [float(deltas[s]) for s in ALL_NONEMPTY_SUBSETS_4D]
    n_m = math.sqrt(sum(v * v for v in mvals))
    vec_m = ([math.sqrt(0.5)] + [0.0] * len(mvals)) if n_m < 1e-9 else ([0.0] + [math.sqrt(0.5) * (v / n_m) for v in mvals])
    full = vec_s + vec_m
    tot = math.sqrt(sum(x * x for x in full)) or 1.0
    return [x / tot for x in full]


def _behavioral_gradient_feature_vector(cand: ASTPoolCandidate, probes: Sequence[Point4D]) -> List[float]:
    diffs: List[float] = []
    fn = cand.compiled_fn
    for d, w, k, m in probes:
        b = float(fn(d, w, k, m))
        diffs.extend((float(fn(d + 35, w, k, m)) - b, float(fn(d, w + 150, k, m)) - b, float(fn(d, w, k + 2, m)) - b, float(fn(d, w, k, m + 18)) - b))
    mean_d = sum(diffs) / float(len(diffs))
    cent = [v - mean_d for v in diffs]
    nc = math.sqrt(sum(v * v for v in cent))
    return [0.0] * len(cent) if nc < 1e-9 else [v / nc for v in cent]


@dataclass
class SchurVendiReport:
    pool_size: int
    vs_1: float
    vs_2: float
    min_eigenvalue: float
    trace_normalized: float
    max_off_diagonal_similarity: float
    kernel_matrix: List[List[float]]
    eigenvalues_normalized: List[float]


def compute_schur_psd_vendi_scores(pool: Sequence[ASTPoolCandidate], rbf_sigma: float = 0.55) -> SchurVendiReport:
    n = len(pool)
    if n == 0:
        raise ValueError("AST pool must be non-empty")
    probes = build_40_train_cases()[:16]
    ast_vecs = [_ast_structural_feature_vector(c) for c in pool]
    beh_vecs = [_behavioral_gradient_feature_vector(c, probes) for c in pool]
    two_s2 = 2.0 * rbf_sigma * rbf_sigma
    k_mat = [[0.0] * n for _ in range(n)]
    max_off = 0.0
    for i in range(n):
        k_mat[i][i] = 1.0
        for j in range(i + 1, n):
            k_ast = 0.5 * (1.0 + max(-1.0, min(1.0, sum(a * b for a, b in zip(ast_vecs[i], ast_vecs[j])))))
            k_beh = math.exp(-sum((a - b) ** 2 for a, b in zip(beh_vecs[i], beh_vecs[j])) / two_s2)
            val = k_ast * k_beh
            k_mat[i][j] = k_mat[j][i] = val
            max_off = max(max_off, val)
    raw_eigs = jacobi_symmetric_eigenvalues(k_mat)
    probs_raw = [max(0.0, ev / float(n)) for ev in raw_eigs]
    psum = sum(probs_raw) or 1.0
    probs = [p / psum for p in probs_raw]
    vs_1 = math.exp(-sum(p * math.log(p) for p in probs if p > 1e-15))
    vs_2 = 1.0 / sum(p * p for p in probs)
    return SchurVendiReport(n, vs_1, vs_2, min(raw_eigs), sum(raw_eigs) / float(n), max_off, k_mat, probs)


RING_BASE_WEIGHTS_BPS: Tuple[int, int, int, int, int, int] = (9000, 10500, 11000, 12000, 9500, 10000)
RING_PAIR_SYNERGY_BPS: int = 1200
RING_FULL_LOCK_BONUS_BPS: int = 20000


def supermodular_6ring_score_bps(ring_mask: Tuple[bool, bool, bool, bool, bool, bool]) -> int:
    bits = [1 if flag else 0 for flag in ring_mask]
    cnt = sum(bits)
    return sum(w * b for w, b in zip(RING_BASE_WEIGHTS_BPS, bits)) + ((cnt * (cnt - 1)) // 2) * RING_PAIR_SYNERGY_BPS + (RING_FULL_LOCK_BONUS_BPS if cnt == 6 else 0)


def verify_pure_ast_zero_call(func_def: ast.FunctionDef, code_obj: types.CodeType) -> bool:
    forbidden = (ast.Call, ast.Import, ast.ImportFrom, ast.Attribute, ast.Lambda, ast.Try, ast.Global, ast.Nonlocal)
    if any(isinstance(node, forbidden) for node in ast.walk(func_def)):
        return False
    stack = [code_obj]
    while stack:
        c = stack.pop()
        if c.co_names != ():
            return False
        stack.extend(const for const in c.co_consts if isinstance(const, types.CodeType))
    return True


@dataclass
class SixRingGateResult:
    passed: bool
    ring_flags: Dict[str, bool]
    ring_tuple: Tuple[bool, bool, bool, bool, bool, bool]
    gate_score_bps: int
    train_rmse_cents: float
    ood_rmse_cents: float
    node_reduction_pct: float
    vs_1: float
    vs_2: float


def coldchain_mobius4d_6ring_gate(
    artifact: Mobius4DSynthesisArtifact,
    pool: Optional[Sequence[ASTPoolCandidate]] = None,
    pbt_trials: int = 1500,
) -> SixRingGateResult:
    if pool is None:
        pool = build_14_ast_operator_variant_pool(artifact)
    _, code_sat = compile_pure_ast_function(artifact.function_def_saturated, artifact.function_def_saturated.name)
    r1 = verify_pure_ast_zero_call(artifact.function_def_saturated, code_sat) and all(c.co_names == () for c in pool)
    pbt = run_deterministic_1500_pbt(artifact, num_trials=pbt_trials)
    r2 = (pbt.reconstruction_mismatches == 0)
    r3 = (pbt.distance_arbitrage_violations == 0 and pbt.weight_arbitrage_violations == 0 and pbt.mkt_arbitrage_violations == 0 and pbt.knot_50_51_violations == 0 and pbt.knot_80_81_violations == 0)
    tr_rmse, tr_max, _ = evaluate_rmse_cents(artifact.compiled_saturated_fn, build_40_train_cases())
    ood_rmse, ood_max, _ = evaluate_rmse_cents(artifact.compiled_saturated_fn, build_400_ood_cases())
    r4 = (tr_max == 0 and ood_max == 0 and tr_rmse == 0.0 and ood_rmse == 0.0)
    r5 = (pbt.egraph_equivalence_mismatches == 0 and artifact.overall_node_reduction_pct >= 50.0 and all(len(rep.zero_interaction_subsets) >= 4 for rep in artifact.cell_reports.values()))
    vendi = compute_schur_psd_vendi_scores(pool)
    r6 = (len(pool) >= 12 and vendi.min_eigenvalue >= -1e-9 and vendi.vs_1 >= 4.0 and vendi.vs_2 >= 3.2 and vendi.max_off_diagonal_similarity < 0.999)
    rt = (r1, r2, r3, r4, r5, r6)
    flags = {
        "R1_PURE_AST_ZERO_CALL": r1,
        "R2_4D_MOBIUS_RECONSTRUCTION_EXACT": r2,
        "R3_KNOT_NO_ARBITRAGE_LOCK": r3,
        "R4_OOD_ZERO_RMSE_ACCURACY": r4,
        "R5_EGRAPH_EQUIVALENCE_COMPRESSION": r5,
        "R6_SCHUR_VENDI_DIVERSITY_FLOOR": r6,
    }
    return SixRingGateResult(all(rt), flags, rt, supermodular_6ring_score_bps(rt), tr_rmse, ood_rmse, artifact.overall_node_reduction_pct, vendi.vs_1, vendi.vs_2)


# ============================================================================
# 8. Alpess Connect Zero-Dependency ASGI 3.0 Router + TRT-60864E0D Closure
# ============================================================================

@dataclass(frozen=True)
class IdempotencyRecord:
    idempotency_key: str
    request_sha256: str
    response_payload: Dict[str, Any]


def compute_canonical_payload_sha256(payload: Dict[str, Any]) -> str:
    filtered = {k: v for k, v in payload.items() if k != "idempotency_key"}
    canonical = json.dumps(filtered, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    return hashlib.sha256(canonical).hexdigest()


class AlpessColdChainMobius4DASGIApp:
    """Zero-dependency ASGI 3.0 router implementing TRT-60864E0D post-lock SHA-256 idempotency."""

    QUOTE_PATH = "/v1/alpess/coldchain-mobius4d/quote"
    CONSOLIDATE_PATH = "/v1/alpess/coldchain-mobius4d/consolidate"

    def __init__(self, artifact: Optional[Mobius4DSynthesisArtifact] = None) -> None:
        self.artifact = artifact or Op_RegimeChartedMobius4DColdChainSplice().synthesize()
        self.tariff_fn = self.artifact.compiled_saturated_fn
        self._lock = asyncio.Lock()
        self._idempotency_store: Dict[str, IdempotencyRecord] = {}

    def _resolve_mkt_dc(self, item: Dict[str, Any]) -> Tuple[int, float]:
        dh = float(item.get("delta_h_kj", DEFAULT_DELTA_H_KJ_MOL))
        if item.get("mkt_dc") is not None:
            m_dc = _validate_int_coord(item["mkt_dc"], "mkt_dc", 0)
            return m_dc, round(m_dc / 10.0, 4)
        if item.get("temps_c") is not None:
            m_c = compute_haynes_mkt_celsius(item["temps_c"], delta_h_kj=dh)
            m_dc = int(round(m_c * 10.0))
            if m_dc < 0:
                raise ValueError(f"Computed mkt_dc must be >= 0, got {m_dc}")
            return m_dc, round(m_c, 4)
        raise ValueError("Either mkt_dc or temps_c must be provided")

    def quote_sync(self, payload: Dict[str, Any]) -> Dict[str, Any]:
        d_km = _validate_int_coord(payload.get("d_km"), "d_km", 0)
        agirlik_kg = _validate_int_coord(payload.get("agirlik_kg"), "agirlik_kg", 0)
        k_cas = _validate_int_coord(payload.get("k_cas", 1), "k_cas", 1)
        mkt_dc, mkt_c = self._resolve_mkt_dc(payload)
        cents = int(self.tariff_fn(d_km, agirlik_kg, k_cas, mkt_dc))
        regime = classify_coldchain_regime(d_km, k_cas, mkt_dc)
        return {
            "ok": True,
            "decision_code": "QUOTE_APPROVED",
            "operator_id": self.artifact.operator_id,
            "d_km": d_km,
            "agirlik_kg": agirlik_kg,
            "k_cas": k_cas,
            "mkt_dc": mkt_dc,
            "mkt_celsius": mkt_c,
            "gdp_2_to_8c_compliant": bool(GDP_COLD_LOWER_MKT_DC <= mkt_dc <= GDP_COLD_UPPER_MKT_DC),
            "excursion_above_8c": bool(mkt_dc > GDP_COLD_UPPER_MKT_DC),
            "regime_cell": list(regime),
            "canonical_anchor": list(CANONICAL_REGIME_ANCHORS_8[regime]),
            "tariff_cents": cents,
            "tariff_usd": format_cents_usd(cents),
        }

    def _consolidate_post_lock(
        self, idempotency_key: str, payload_sha: str, payload: Dict[str, Any]
    ) -> Dict[str, Any]:
        existing = self._idempotency_store.get(idempotency_key)
        if existing is not None:
            if existing.request_sha256 != payload_sha:
                return {"ok": False, "decision_code": "REJECT_IDEMPOTENCY_PAYLOAD_SHA256_MISMATCH"}
            replay = copy.deepcopy(existing.response_payload)
            replay["idempotent_replay"] = True
            return replay

        d_km = _validate_int_coord(payload.get("d_km"), "d_km", 0)
        shipments = payload.get("shipments")
        if not isinstance(shipments, list) or not shipments:
            raise ValueError("shipments must be a non-empty list")

        dh = float(payload.get("delta_h_kj", DEFAULT_DELTA_H_KJ_MOL))
        total_w = solo_total = 0
        pooled_temps: List[float] = []
        mkt_list: List[int] = []
        per_ship: List[Dict[str, Any]] = []

        for idx, item in enumerate(shipments):
            if not isinstance(item, dict):
                raise TypeError(f"shipments[{idx}] must be a dict")
            sid = str(item.get("shipment_id", f"SHP-{idx + 1:03d}"))
            w_kg = _validate_int_coord(item.get("agirlik_kg"), f"shipments[{idx}].agirlik_kg", 0)
            s_mkt, _ = self._resolve_mkt_dc(item)
            if item.get("temps_c") is not None:
                pooled_temps.extend(float(t) for t in item["temps_c"])
            mkt_list.append(s_mkt)
            total_w += w_kg
            solo_c = int(self.tariff_fn(d_km, w_kg, 1, s_mkt))
            solo_total += solo_c
            per_ship.append({"shipment_id": sid, "agirlik_kg": w_kg, "mkt_dc": s_mkt, "standalone_cents": solo_c, "standalone_usd": format_cents_usd(solo_c)})

        pooled_mkt = compute_haynes_mkt_dc(pooled_temps, delta_h_kj=dh) if pooled_temps else 0
        cons_mkt = max(max(mkt_list), pooled_mkt)
        k_cas = len(shipments)
        cons_cents = int(self.tariff_fn(d_km, total_w, k_cas, cons_mkt))
        savings = solo_total - cons_cents
        response = {
            "ok": True,
            "decision_code": "CONSOLIDATION_COMMITTED",
            "idempotency_key": idempotency_key,
            "request_sha256": payload_sha,
            "idempotent_replay": False,
            "d_km": d_km,
            "k_cas": k_cas,
            "total_agirlik_kg": total_w,
            "consolidated_mkt_dc": cons_mkt,
            "regime_cell": list(classify_coldchain_regime(d_km, k_cas, cons_mkt)),
            "standalone_total_cents": solo_total,
            "standalone_total_usd": format_cents_usd(solo_total),
            "consolidated_tariff_cents": cons_cents,
            "consolidated_tariff_usd": format_cents_usd(cons_cents),
            "net_veron_savings_cents": savings,
            "net_veron_savings_usd": format_cents_usd(savings),
            "shipments": per_ship,
        }
        self._idempotency_store[idempotency_key] = IdempotencyRecord(idempotency_key, payload_sha, copy.deepcopy(response))
        return response

    async def consolidate_async(self, payload: Dict[str, Any], header_idempotency_key: Optional[str] = None) -> Dict[str, Any]:
        raw_key = payload.get("idempotency_key") or header_idempotency_key
        if not isinstance(raw_key, str) or not IDEMPOTENCY_KEY_PATTERN.match(raw_key):
            return {"ok": False, "decision_code": "REJECT_INVALID_IDEMPOTENCY_KEY"}
        payload_sha = compute_canonical_payload_sha256(payload)
        async with self._lock:
            return self._consolidate_post_lock(raw_key, payload_sha, payload)

    @staticmethod
    async def _read_body(receive: Callable[[], Any]) -> bytes:
        chunks: List[bytes] = []
        while True:
            msg = await receive()
            if msg.get("type") == "http.request":
                chunks.append(msg.get("body", b""))
                if not msg.get("more_body", False):
                    break
            elif msg.get("type") == "http.disconnect":
                break
        return b"".join(chunks)

    @staticmethod
    async def _send_json(send: Callable[[Dict[str, Any]], Any], status: int, data: Dict[str, Any]) -> None:
        body = json.dumps(data, ensure_ascii=True).encode("utf-8")
        await send({"type": "http.response.start", "status": status, "headers": [(b"content-type", b"application/json; charset=utf-8"), (b"content-length", str(len(body)).encode("ascii"))]})
        await send({"type": "http.response.body", "body": body, "more_body": False})

    async def __call__(self, scope: Dict[str, Any], receive: Callable[[], Any], send: Callable[[Dict[str, Any]], Any]) -> None:
        stype = scope.get("type")
        if stype == "lifespan":
            while True:
                msg = await receive()
                if msg["type"] == "lifespan.startup":
                    await send({"type": "lifespan.startup.complete"})
                elif msg["type"] == "lifespan.shutdown":
                    await send({"type": "lifespan.shutdown.complete"})
                    return
        if stype != "http":
            raise RuntimeError(f"Unsupported ASGI scope type: {stype}")

        method, path = scope.get("method", "GET").upper(), scope.get("path", "/")
        headers = {bytes(k).decode("latin1").lower(): bytes(v).decode("latin1") for k, v in scope.get("headers", [])}
        if path == "/healthz" and method == "GET":
            await self._send_json(send, 200, {"ok": True, "service": "alpess-coldchain-mobius4d", "operator_id": self.artifact.operator_id})
            return
        if path not in (self.QUOTE_PATH, self.CONSOLIDATE_PATH):
            await self._send_json(send, 404, {"ok": False, "decision_code": "NOT_FOUND"})
            return
        if method != "POST":
            await self._send_json(send, 405, {"ok": False, "decision_code": "METHOD_NOT_ALLOWED"})
            return

        raw_body = await self._read_body(receive)
        try:
            payload = json.loads(raw_body.decode("utf-8"))
            if not isinstance(payload, dict):
                raise ValueError("JSON root must be an object")
        except Exception as exc:
            await self._send_json(send, 400, {"ok": False, "decision_code": "INVALID_JSON_PAYLOAD", "detail": str(exc)})
            return

        try:
            if path == self.QUOTE_PATH:
                await self._send_json(send, 200, self.quote_sync(payload))
                return
            idem_hdr = headers.get("idempotency-key") or headers.get("x-idempotency-key")
            res = await self.consolidate_async(payload, header_idempotency_key=idem_hdr)
            status = 200 if res.get("ok") else (409 if res.get("decision_code") == "REJECT_IDEMPOTENCY_PAYLOAD_SHA256_MISMATCH" else 422)
            await self._send_json(send, status, res)
        except (TypeError, ValueError) as exc:
            await self._send_json(send, 422, {"ok": False, "decision_code": "VALIDATION_ERROR", "detail": str(exc)})


def invoke_asgi_json(
    app: AlpessColdChainMobius4DASGIApp,
    method: str,
    path: str,
    payload: Optional[Dict[str, Any]] = None,
    headers: Optional[Dict[str, str]] = None,
) -> Tuple[int, Dict[str, Any]]:
    async def _run() -> Tuple[int, Dict[str, Any]]:
        body_bytes = json.dumps(payload).encode("utf-8") if payload is not None else b""
        raw_hdrs = [(b"content-type", b"application/json")] + ([(k.encode("latin1"), v.encode("latin1")) for k, v in headers.items()] if headers else [])
        scope = {"type": "http", "asgi": {"version": "3.0"}, "http_version": "1.1", "method": method, "path": path, "headers": raw_hdrs}
        sent = False
        events: List[Dict[str, Any]] = []

        async def receive() -> Dict[str, Any]:
            nonlocal sent
            if not sent:
                sent = True
                return {"type": "http.request", "body": body_bytes, "more_body": False}
            return {"type": "http.disconnect"}

        async def send(ev: Dict[str, Any]) -> None:
            events.append(ev)

        await app(scope, receive, send)
        start_ev = next(e for e in events if e["type"] == "http.response.start")
        body_ev = b"".join(e.get("body", b"") for e in events if e["type"] == "http.response.body")
        return int(start_ev["status"]), json.loads(body_ev.decode("utf-8"))

    return asyncio.run(_run())


def run_full_diagnostic_suite() -> Dict[str, Any]:
    champion = Op_RegimeChartedMobius4DColdChainSplice().synthesize()
    _, single_fn, single_code = Op_SingleAnchorMobius4DSplice().synthesize()
    train_cases, ood_cases = build_40_train_cases(), build_400_ood_cases()
    s_tr_rmse, s_tr_max, s_tr_ex = evaluate_rmse_cents(single_fn, train_cases)
    s_ood_rmse, s_ood_max, s_ood_ex = evaluate_rmse_cents(single_fn, ood_cases)
    c_tr_rmse, _, c_tr_ex = evaluate_rmse_cents(champion.compiled_saturated_fn, train_cases)
    c_ood_rmse, _, c_ood_ex = evaluate_rmse_cents(champion.compiled_saturated_fn, ood_cases)

    pbt = run_deterministic_1500_pbt(champion, num_trials=1500)
    pool = build_14_ast_operator_variant_pool(champion)
    vendi = compute_schur_psd_vendi_scores(pool)
    gate = coldchain_mobius4d_6ring_gate(champion, pool=pool, pbt_trials=1500)

    sample_temps = [2.0, 4.5, 6.0, 7.8, 11.2, 6.5]
    asgi_app = AlpessColdChainMobius4DASGIApp(champion)
    st_q, body_q = invoke_asgi_json(asgi_app, "POST", asgi_app.QUOTE_PATH, {"d_km": 120, "agirlik_kg": 450, "k_cas": 4, "temps_c": [3.0, 5.0, 7.0, 6.5]})
    cons_req = {
        "idempotency_key": "IDEM-K4-COLDCHAIN-0001",
        "d_km": 120,
        "shipments": [
            {"shipment_id": "SHP-A", "agirlik_kg": 150, "temps_c": [3.0, 5.0, 6.0]},
            {"shipment_id": "SHP-B", "agirlik_kg": 180, "temps_c": [4.0, 6.5, 7.5]},
            {"shipment_id": "SHP-C", "agirlik_kg": 120, "temps_c": [2.5, 4.5, 5.5]},
        ],
    }
    st_ok, body_ok = invoke_asgi_json(asgi_app, "POST", asgi_app.CONSOLIDATE_PATH, cons_req)
    tampered = copy.deepcopy(cons_req)
    tampered["d_km"] = 185
    st_err, body_err = invoke_asgi_json(asgi_app, "POST", asgi_app.CONSOLIDATE_PATH, tampered)

    return {
        "haynes_sample": {
            "temps_c": sample_temps,
            "arithmetic_mean_c": round(sum(sample_temps) / len(sample_temps), 6),
            "mkt_celsius": round(compute_haynes_mkt_celsius(sample_temps), 6),
            "mkt_dc": compute_haynes_mkt_dc(sample_temps),
        },
        "deadend_single_anchor_v12": {
            "anchor": list(SINGLE_GLOBAL_ANCHOR_V12),
            "co_names": list(single_code.co_names),
            "train_40_rmse_cents": round(s_tr_rmse, 4),
            "train_40_rmse_usd": format_cents_usd(int(round(s_tr_rmse))),
            "train_40_max_abs_err_cents": s_tr_max,
            "train_40_exact_matches": f"{s_tr_ex}/40",
            "ood_400_rmse_cents": round(s_ood_rmse, 4),
            "ood_400_rmse_usd": format_cents_usd(int(round(s_ood_rmse))),
            "ood_400_max_abs_err_cents": s_ood_max,
            "ood_400_exact_matches": f"{s_ood_ex}/400",
        },
        "champion_regime_charted_mobius4d": {
            "operator_id": champion.operator_id,
            "co_names": list(champion.saturated_code_co_names),
            "train_40_rmse_cents": c_tr_rmse,
            "train_40_rmse_usd": format_cents_usd(int(round(c_tr_rmse))),
            "train_40_exact_matches": f"{c_tr_ex}/40",
            "ood_400_rmse_cents": c_ood_rmse,
            "ood_400_rmse_usd": format_cents_usd(int(round(c_ood_rmse))),
            "ood_400_exact_matches": f"{c_ood_ex}/400",
            "raw_mobius_nodes": champion.total_raw_mobius_nodes,
            "saturated_egraph_nodes": champion.total_saturated_nodes,
            "egraph_node_reduction_pct": round(champion.overall_node_reduction_pct, 4),
            "zero_subsets_per_cell": {str(rk): len(rep.zero_interaction_subsets) for rk, rep in champion.cell_reports.items()},
        },
        "pbt_1500": dataclasses.asdict(pbt) | {"total_failures": pbt.total_failures},
        "schur_psd_vendi": {
            "pool_size": vendi.pool_size,
            "vs_1": round(vendi.vs_1, 6),
            "vs_2": round(vendi.vs_2, 6),
            "min_eigenvalue": vendi.min_eigenvalue,
            "trace_normalized": round(vendi.trace_normalized, 12),
            "max_off_diagonal_similarity": round(vendi.max_off_diagonal_similarity, 6),
        },
        "six_ring_gate": {"passed": gate.passed, "gate_score_bps": gate.gate_score_bps, "ring_flags": gate.ring_flags},
        "asgi_trt_60864e0d": {
            "quote_status": st_q,
            "quote_tariff_usd": body_q["tariff_usd"],
            "consolidate_ok_status": st_ok,
            "consolidate_standalone_usd": body_ok["standalone_total_usd"],
            "consolidate_tariff_usd": body_ok["consolidated_tariff_usd"],
            "consolidate_savings_usd": body_ok["net_veron_savings_usd"],
            "consolidate_mismatch_status": st_err,
            "consolidate_mismatch_body": body_err,
        },
    }


if __name__ == "__main__":
    print(json.dumps(run_full_diagnostic_suite(), indent=2))
