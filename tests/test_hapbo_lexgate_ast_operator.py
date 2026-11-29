#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""Pytest & Unittest Verification Suite for HapBO-LexGate-AST v1.1.0 (KONU-4-ONCU-ARGE-VITRIN).

Covers original 8 invariants + live H1..H5 defect regression closures.
"""

from __future__ import annotations

import ast
from pathlib import Path
import pytest

from alplab_vendi_ast_synth import hapbo_lexgate_ast_operator as mod

ROOT = Path(__file__).resolve().parents[1]
MOD_PATH = ROOT / "src" / "alplab_vendi_ast_synth" / "hapbo_lexgate_ast_operator.py"


def test_kural3_zero_dollar_symbol() -> None:
    lean_path = ROOT / "formal" / "HapboLexGateAstSoundness.lean"
    assert chr(36) not in MOD_PATH.read_text(encoding="utf-8")
    assert chr(36) not in Path(__file__).read_text(encoding="utf-8")
    if lean_path.exists():
        assert chr(36) not in lean_path.read_text(encoding="utf-8")


def test_gate_ast_purity() -> None:
    src = MOD_PATH.read_text(encoding="utf-8")
    tree = ast.parse(src)
    gate_fn = next(
        n for n in tree.body
        if isinstance(n, ast.FunctionDef) and n.name == "konu4_hapbo_lexgate_vendi_ast_gate_bps"
    )
    for sub in ast.walk(gate_fn):
        assert not isinstance(
            sub,
            (ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Try, ast.For, ast.While, ast.ListComp, ast.GeneratorExp),
        )


def test_h1_sql3vl_null_bool_nan_float_str_fail_closed() -> None:
    valid = [1, 1, 3184, 9361, 3283]
    for mask in range(1, 32):
        args = [None if (mask & (1 << i)) else valid[i] for i in range(5)]
        assert mod.konu4_hapbo_lexgate_vendi_ast_gate_bps(*args) == -30000
    hostile_inputs = (
        True, False, 1.0, 3184.0, float("nan"), float("inf"), float("-inf"),
        "1", "3184", [1], (1,), {"k": 1}, {1},
    )
    for slot in range(5):
        for bval in hostile_inputs:
            args = list(valid)
            args[slot] = bval
            res = mod.konu4_hapbo_lexgate_vendi_ast_gate_bps(*args)
            assert type(res) is int and res == -30000


def test_lean_theorem12_parity_and_hessian() -> None:
    assert mod.konu4_hapbo_lexgate_vendi_ast_gate_bps(1, 1, 3184, 9361, 3283) == 4414
    assert mod.konu4_hapbo_lexgate_vendi_ast_gate_bps(0, 1, 3184, 9361, 3283) == -26000
    d2 = (
        mod.konu4_hapbo_lexgate_vendi_ast_gate_bps(1, 1, 3534, 8650, 2500)
        + mod.konu4_hapbo_lexgate_vendi_ast_gate_bps(1, 1, 3184, 8575, 2500)
        - mod.konu4_hapbo_lexgate_vendi_ast_gate_bps(1, 1, 3534, 8575, 2500)
        - mod.konu4_hapbo_lexgate_vendi_ast_gate_bps(1, 1, 3184, 8650, 2500)
    )
    assert d2 == 2


def test_h2_bounded_rational_lexgate_unconditional_specialist_order() -> None:
    inc_high = "def score_fn(x):\n    return 3000.0 if x == 0 else 200.0\n"
    spec_strict = "def score_fn(x):\n    return 0.20 if x == 0 else 0.90\n"
    spliced = mod.synthesize_iai_ast(
        inc_high, spec_strict, "True", "score_fn", mode="lexicographic_gate", tie_eps=0.01
    )
    ns: dict[str, object] = {}
    exec(spliced, ns)
    fn = ns["score_fn"]
    assert callable(fn)
    v0 = float(fn(0))
    v1 = float(fn(1))
    assert v0 < v1, f"Specialist strict order inverted: v0={v0} >= v1={v1}"

    # Tie-breaking when specialist scores are equal
    spec_tie = "def score_fn(x):\n    return 0.50\n"
    spliced_tie = mod.synthesize_iai_ast(
        inc_high, spec_tie, "True", "score_fn", mode="lexicographic_gate", tie_eps=0.01
    )
    ns_tie: dict[str, object] = {}
    exec(spliced_tie, ns_tie)
    fn_tie = ns_tie["score_fn"]
    assert callable(fn_tie)
    assert float(fn_tie(0)) > float(fn_tie(1))


def test_h3_ast_splice_blocks_injection_and_aligns_specialist_params() -> None:
    inc = "def price_quote(d, l, u, v, rf, cc):\n    return rf + 0.15 * (cc - rf) * l\n"
    spec_renamed = "def price_quote(dist_km, load, urg, vol, floor_u, cap_u):\n    return floor_u + 0.5 * (cap_u - floor_u) * urg\n"
    spliced = mod.synthesize_iai_ast(
        inc, spec_renamed, "0.4 * u", "price_quote", mode="convex_clamp", clamp_bounds=("rf", "cc")
    )
    ns: dict[str, object] = {}
    exec(spliced, ns)
    val = float(ns["price_quote"](500.0, 0.8, 0.7, 0.5, 200.0, 400.0))  # type: ignore[operator]
    assert 200.0 <= val <= 400.0

    # Injection attempt must fail closed
    with pytest.raises(ValueError):
        mod.synthesize_iai_ast(
            inc,
            spec_renamed,
            "0.5)))\n    _pwn = 1\n    if True: _w = max(0.0, min(1.0, float(0.5",
            "price_quote",
        )
    # Arity mismatch must fail closed
    with pytest.raises(ValueError, match="Arity mismatch"):
        mod.synthesize_iai_ast(inc, "def price_quote(a, b):\n    return a + b\n", "0.5", "price_quote")


def test_h4_schur_cqvs_eliminates_zero_quality_junk_inflation() -> None:
    eye4 = [[1.0 if i == j else 0.0 for j in range(4)] for i in range(4)]
    cqvs_junk = mod.compute_qvs_pure(eye4, [1.0, 0.0, 0.0, 0.0], q=0.5)
    cqvs_single = mod.compute_qvs_pure([[1.0]], [1.0], q=0.5)
    assert abs(cqvs_junk - 0.25) < 1e-9
    assert cqvs_junk < cqvs_single

    # Equal positive qualities preserve exact Hill-Vendi scaling
    assert abs(mod.compute_qvs_pure(eye4, [0.8, 0.8, 0.8, 0.8], q=0.5) - 3.2) < 1e-6


def test_h5_canonical_ast_normalizer_per_function_scope_isolation() -> None:
    m_ab = "def _incumbent_1(x):\n    a = x + 1\n    b = a * 2\n    return b\ndef f(x):\n    z = x - 1\n    return z\n"
    m_ba = "def _incumbent_1(x):\n    return x\ndef f(x):\n    z = x - 1\n    return z\n"
    t1 = ast.unparse(mod.CanonicalASTNormalizer().visit(ast.parse(m_ab)).body[1])
    t2 = ast.unparse(mod.CanonicalASTNormalizer().visit(ast.parse(m_ba)).body[1])
    assert t1 == t2 == "def FUNC(arg0):\n    v0 = arg0 - 'ONE'\n    return v0"


def test_wl_ast_alpha_renaming_invariance_and_debiasing() -> None:
    c1 = "def f(a, b, c, d, lo, hi):\n    span = hi - lo\n    return lo + 0.22 * span * a\n"
    c2 = 'def f(x1, x2, x3, x4, rf, cc):\n    """doc"""\n    band = cc - rf\n    return rf + 0.31 * band * x1\n'
    c_branch = "def f(a, b, c, d, lo, hi):\n    if c > 0.7:\n        return hi\n    return lo + math.sqrt(d) * (hi - lo)\n"
    v1 = mod.wl_ast_feature_vector(c1)
    v2 = mod.wl_ast_feature_vector(c2)
    assert abs(mod.dot_vec(v1, v2) - 1.0) < 1e-9
    naive_sim = mod.dot_vec(
        mod.wl_ast_feature_vector(c1, debiased_body_only=False),
        mod.wl_ast_feature_vector(c_branch, debiased_body_only=False),
    )
    deb_sim = mod.dot_vec(v1, mod.wl_ast_feature_vector(c_branch, debiased_body_only=True))
    assert naive_sim - deb_sim > 0.20


def test_vendi_score_axioms_pure_jacobi() -> None:
    eye4 = [[1.0 if i == j else 0.0 for j in range(4)] for i in range(4)]
    ones4 = [[1.0 for _ in range(4)] for _ in range(4)]
    for q in (0.5, 1.0, 2.0, float("inf")):
        assert abs(mod.compute_vendi_score_pure(eye4, q=q) - 4.0) < 1e-6
        assert abs(mod.compute_vendi_score_pure(ones4, q=q) - 1.0) < 1e-6


def test_convex_clamp_interval_inheritance() -> None:
    inc = "def price_quote(d, l, u, v, rf, cc):\n    return rf + 0.15 * (cc - rf) * l\n"
    spec = "def price_quote(d, l, u, v, rf, cc):\n    return rf + 12.0 * (cc - rf) * u\n"
    spliced = mod.synthesize_iai_ast(inc, spec, "3.0 * u - 0.5", "price_quote", mode="convex_clamp", clamp_bounds=("rf", "cc"))
    ns: dict[str, object] = {}
    exec(spliced, ns)
    for u in (0.0, 0.5, 0.99):
        val = float(ns["price_quote"](500.0, 0.8, u, 0.5, 200.0, 400.0))  # type: ignore[operator]
        assert 200.0 <= val <= 400.0


def test_lexicographic_gate_beats_convex_deadend_on_ullman_trap() -> None:
    res = mod.run_full_verification(pbt_trials=1000, seed=20261126)
    bp = res["bin_packing_weibull_plus_ullman"]
    assert bp["proposed_lexicographic_gate"]["combined"] > bp["deadend_convex_blend"]["combined"] + 0.07
    assert bp["proposed_lexicographic_gate"]["combined"] > bp["incumbent_bestfit"]["combined"] + 0.07
    assert res["pricing_108_shipments_8seeds"]["vendi_q05_mean"] >= 3.0
    assert res["pricing_108_shipments_8seeds"]["schur_cqvs_q05_mean"] >= 2.5
