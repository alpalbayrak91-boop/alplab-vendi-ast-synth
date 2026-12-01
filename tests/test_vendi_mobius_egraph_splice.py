# SPDX-License-Identifier: MIT
"""
test_vendi_mobius_egraph_splice.py -- Comprehensive pytest suite (18 tests) for
Op_MobiusMarginalDeltaSplice, soundness-guarded egg-style E-Graph equality
saturation (M1-M7 closures), and Vendi Score diversity extraction.
"""
from __future__ import annotations

import itertools
import pathlib
import sys

try:
    import pytest  # type: ignore
except ImportError:
    import contextlib as _ctxlib
    import math as _math
    import re as _re

    class _ApproxVal:
        def __init__(self, expected, rel=None, abs=None):
            self.expected = expected
            self.rel = 1e-6 if rel is None else rel
            self.abs = 1e-12 if abs is None else abs
        def __eq__(self, actual):
            try:
                tol = max(self.abs, self.rel * abs(float(self.expected)))
                return abs(float(actual) - float(self.expected)) <= tol
            except Exception:
                return actual == self.expected

    class _MarkNS:
        @staticmethod
        def parametrize(argnames, argvalues):
            def _deco(fn):
                fn._parametrize_cases = (argnames, list(argvalues))
                return fn
            return _deco
        def __getattr__(self, _name):
            return lambda *a, **kw: (a[0] if (len(a) == 1 and callable(a[0]) and not kw) else (lambda fn: fn))

    class _ExcInfo:
        def __init__(self):
            self.value = None

    class _PytestFallback:
        mark = _MarkNS()
        @staticmethod
        def approx(expected, rel=None, abs=None):
            return _ApproxVal(expected, rel=rel, abs=abs)
        @staticmethod
        @_ctxlib.contextmanager
        def raises(exc_type, match=None):
            info = _ExcInfo()
            try:
                yield info
            except exc_type as exc:
                info.value = exc
                if match is not None and not _re.search(match, str(exc)):
                    raise AssertionError(f"{exc!r} did not match {match!r}")
                return
            raise AssertionError(f"Did not raise {exc_type}")
        @staticmethod
        def skip(msg=""):
            import unittest as _ut
            raise _ut.SkipTest(msg)

    pytest = _PytestFallback()  # type: ignore
ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from vendi_mobius_egraph_splice import (
    ALL_NONEMPTY_SUBSETS,
    CANONICAL_MOBIUS_SYMBOLS,
    EClassAnalysis,
    EGraph,
    alpess_base_tariff_cents,
    alpess_mixed_sign_donor_cents,
    alpess_supermodular_donor_cents,
    mobius_decompose_3d,
    op_mobius_marginal_delta_splice,
    run_benchmark,
    vendi_score_from_trees,
)


def test_mobius_completeness_identity_exhaustive() -> None:
    anchor = (50, 500, 3)
    donors = [
        alpess_supermodular_donor_cents,
        alpess_mixed_sign_donor_cents,
        lambda p: (p[0] ** 2) * p[2] - 7 * p[1] + p[0] * p[1] * p[2] - 42,
    ]
    grid = list(itertools.product([30, 50, 85], [300, 500, 900], [1, 3, 6]))
    for donor in donors:
        for pt in grid:
            deltas = mobius_decompose_3d(donor, pt, anchor)
            assert donor(anchor) + sum(deltas.values()) == donor(pt)


def test_anchor_exactness_and_non_degradation() -> None:
    anchor = (50, 500, 3)
    for donor in (alpess_supermodular_donor_cents, alpess_mixed_sign_donor_cents):
        sp_anchor, det_anchor = op_mobius_marginal_delta_splice(
            alpess_base_tariff_cents, donor, anchor, anchor
        )
        assert sp_anchor == alpess_base_tariff_cents(anchor)
        for s in ALL_NONEMPTY_SUBSETS:
            key = "delta_" + "".join(str(i) for i in sorted(s))
            assert det_anchor[key] == 0

        for pt in itertools.product([20, 50, 100], [200, 500, 1000], [1, 3, 7]):
            sp, _ = op_mobius_marginal_delta_splice(
                alpess_base_tariff_cents, donor, pt, anchor
            )
            assert sp >= alpess_base_tariff_cents(pt)


def test_1d_slice_reduces_to_v11_operator() -> None:
    anchor = (50, 500, 3)
    for w in (250, 500, 750, 1200):
        pt = (50, w, 3)
        sp, det = op_mobius_marginal_delta_splice(
            alpess_base_tariff_cents, alpess_mixed_sign_donor_cents, pt, anchor
        )
        v11_expected = alpess_base_tariff_cents(pt) + max(
            0, alpess_mixed_sign_donor_cents(pt) - alpess_mixed_sign_donor_cents(anchor)
        )
        assert sp == v11_expected
        for s in ALL_NONEMPTY_SUBSETS:
            if s != frozenset({1}):
                key = "delta_" + "".join(str(i) for i in sorted(s))
                assert det[key] == 0


def test_supermodular_exact_collapse() -> None:
    anchor = (50, 500, 3)
    pt = (90, 800, 5)
    sp, _ = op_mobius_marginal_delta_splice(
        alpess_base_tariff_cents, alpess_supermodular_donor_cents, pt, anchor
    )
    expected = (
        alpess_base_tariff_cents(pt)
        + alpess_supermodular_donor_cents(pt)
        - alpess_supermodular_donor_cents(anchor)
    )
    assert sp == expected


def test_egraph_supermodular_telescoping_and_vendi_gate() -> None:
    res = run_benchmark()
    eg = res["egraph_supermodular"]
    assert eg["extracted_best_cost"] == 5
    assert eg["saturation_stats"]["r8_guarded_fires"] >= 1
    assert eg["vendi_score_vs1"] >= 3.0
    assert eg["vendi_gate_ge_3_0"] is True


def test_egraph_1d_slice_collapses_to_3_nodes() -> None:
    res = run_benchmark()
    eg1d = res["egraph_1d_reduction"]
    assert eg1d["extracted_best_cost"] == 3
    assert eg1d["extracted_best_ast"] in (("add", ("B_x",), ("d1",)), ("add", ("d1",), ("B_x",)))


def test_vendi_score_bounds_and_monotonicity() -> None:
    t_same = [("add", ("B_x",), ("d1",))] * 4
    assert abs(vendi_score_from_trees(t_same) - 1.0) < 1e-6
    t_diff = [
        ("add", ("B_x",), ("d1",)),
        ("sub", ("D_x",), ("D_a",)),
        ("max0", ("d012",)),
        ("const:0",),
    ]
    vs = vendi_score_from_trees(t_diff)
    assert 3.5 <= vs <= 4.0001


def test_egraph_r8_blocked_on_mixed_sign_donor() -> None:
    """M1 regression: Rule R8 MUST NOT fire when any Mobius marginal lacks non-negativity."""
    eg_mixed = EGraph(nonneg_symbols={"d0", "d1", "d2", "d02", "d12", "d012"})
    expr = (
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
    root = eg_mixed.add_expr(expr)
    stats = eg_mixed.saturate_mobius_rules(max_iters=4)
    cost, best = eg_mixed.extract_best(root)
    assert stats["r8_guarded_fires"] == 0
    assert stats["r8_blocked"] >= 1
    assert "sub" not in repr(best)
    assert cost > 5

    anchor = (50, 500, 3)
    pt = (80, 750, 5)
    sp, det = op_mobius_marginal_delta_splice(
        alpess_base_tariff_cents, alpess_mixed_sign_donor_cents, pt, anchor
    )
    tele = (
        alpess_base_tariff_cents(pt)
        + alpess_mixed_sign_donor_cents(pt)
        - alpess_mixed_sign_donor_cents(anchor)
    )
    assert det["delta_01"] == -150
    assert sp == 9240 and tele == 9090 and sp > tele


def test_egraph_analysis_join_rejects_contradictions() -> None:
    """M2 regression: conflicting constants or negative-const + non_negative must fail closed."""
    with pytest.raises(ValueError, match="conflicting constants"):
        EClassAnalysis(const_val=-5, non_negative=False).join(
            EClassAnalysis(const_val=5, non_negative=True, intrinsic_non_negative=True)
        )
    with pytest.raises(ValueError, match="negative constant"):
        EClassAnalysis(const_val=-3, non_negative=False).join(
            EClassAnalysis(const_val=None, non_negative=True)
        )
    with pytest.raises(ValueError, match="intrinsic_non_negative"):
        EClassAnalysis(const_val=None, non_negative=False, intrinsic_non_negative=True)


def test_fail_closed_weights_bps_and_point_validation() -> None:
    """M3 regression: reject negative weights, unknown subset keys, and bool/float coords."""
    anchor = (50, 500, 3)
    pt = (80, 750, 5)
    with pytest.raises(ValueError, match="non-negative"):
        op_mobius_marginal_delta_splice(
            alpess_base_tariff_cents,
            alpess_supermodular_donor_cents,
            pt,
            anchor,
            weights_bps={frozenset({0}): -5000},
        )
    with pytest.raises(ValueError, match="Invalid subset key"):
        op_mobius_marginal_delta_splice(
            alpess_base_tariff_cents,
            alpess_supermodular_donor_cents,
            pt,
            anchor,
            weights_bps={frozenset({99}): 10000},
        )
    with pytest.raises(TypeError, match="exact int"):
        op_mobius_marginal_delta_splice(
            alpess_base_tariff_cents,
            alpess_supermodular_donor_cents,
            (True, 500, 3),  # type: ignore[arg-type]
            anchor,
        )
    with pytest.raises(TypeError, match="exact int"):
        op_mobius_marginal_delta_splice(
            alpess_base_tariff_cents,
            alpess_supermodular_donor_cents,
            (float("nan"), 500, 3),  # type: ignore[arg-type]
            anchor,
        )


def test_vendi_score_rejects_empty_tree_tuple() -> None:
    """M4 regression: reject malformed empty AST tree tuples."""
    with pytest.raises(ValueError, match="non-empty tuple"):
        vendi_score_from_trees([()])


def test_weighted_bps_bounded_between_base_and_unit_splice() -> None:
    """Numeric counterpart of Lean Theorems 12, 16, and 20."""
    anchor = (50, 500, 3)
    weights = {s: 6500 for s in ALL_NONEMPTY_SUBSETS}
    for pt in [(80, 750, 5), (40, 400, 2), (100, 900, 6)]:
        b = alpess_base_tariff_cents(pt)
        sp_unit, _ = op_mobius_marginal_delta_splice(
            alpess_base_tariff_cents, alpess_mixed_sign_donor_cents, pt, anchor
        )
        sp_w, _ = op_mobius_marginal_delta_splice(
            alpess_base_tariff_cents, alpess_mixed_sign_donor_cents, pt, anchor, weights_bps=weights
        )
        assert b <= sp_w <= sp_unit


def test_m5_add_zero_laundering_cannot_trigger_r8_on_mixed_sign() -> None:
    """M5 regression: add(max0(d01), 0) must NOT launder d01=-150 into intrinsic_non_negative."""
    eg_m5 = EGraph(nonneg_symbols={"d0", "d1", "d2", "d02", "d12", "d012"})
    expr_m5 = (
        "add",
        "B_x",
        (
            "mobius_sum7",
            ("max0", "d0"),
            ("max0", "d1"),
            ("max0", "d2"),
            ("add", ("max0", "d01"), 0),
            ("max0", "d02"),
            ("max0", "d12"),
            ("max0", "d012"),
        ),
    )
    root = eg_m5.add_expr(expr_m5)
    stats = eg_m5.saturate_mobius_rules(max_iters=5)
    cost, best = eg_m5.extract_best(root)
    assert stats["r8_guarded_fires"] == 0
    assert stats["r8_blocked"] >= 1
    assert "sub" not in repr(best)
    assert cost > 5


def test_m6_noncanonical_mobius_sum7_constants_do_not_collide() -> None:
    """M6 regression: arbitrary constant mobius_sum7 tuples fold to distinct sums (0 != 7), never D_x - D_a."""
    eg = EGraph()
    r_zeros = eg.add_expr(("mobius_sum7", 0, 0, 0, 0, 0, 0, 0))
    r_ones = eg.add_expr(("mobius_sum7", 1, 1, 1, 1, 1, 1, 1))
    stats = eg.saturate_mobius_rules(max_iters=4)
    assert stats["r8_guarded_fires"] == 0
    assert eg.find(r_zeros) != eg.find(r_ones)
    c0, ast0 = eg.extract_best(r_zeros)
    c7, ast7 = eg.extract_best(r_ones)
    assert c0 == 1 and ast0 == ("const:0",)
    assert c7 == 1 and ast7 == ("const:7",)


def test_m6_permuted_canonical_marginals_blocked() -> None:
    """M6 regression: permuting canonical marginal order must block R8."""
    eg = EGraph(nonneg_symbols=set(CANONICAL_MOBIUS_SYMBOLS))
    permuted = ("mobius_sum7", "d1", "d0", "d2", "d01", "d02", "d12", "d012")
    root = eg.add_expr(permuted)
    stats = eg.saturate_mobius_rules(max_iters=3)
    assert stats["r8_guarded_fires"] == 0
    assert stats["r8_blocked"] >= 1


def test_m7_callback_return_type_validation() -> None:
    """M7 regression: float or bool return values from base/donor callbacks fail closed."""
    anchor = (50, 500, 3)
    pt = (80, 750, 5)
    with pytest.raises(TypeError, match="base callback must return exact int"):
        op_mobius_marginal_delta_splice(
            lambda _: 92.4,  # type: ignore[return-value]
            alpess_supermodular_donor_cents,
            pt,
            anchor,
        )
    with pytest.raises(TypeError, match="donor callback must return exact int"):
        op_mobius_marginal_delta_splice(
            alpess_base_tariff_cents,
            lambda _: True,  # type: ignore[return-value]
            pt,
            anchor,
        )


def test_custom_mobius_symbols_validation() -> None:
    with pytest.raises(ValueError, match="7 distinct"):
        EGraph(mobius_symbols=("a", "b"))


def test_zero_chr36_hygiene_across_all_three_files() -> None:
    targets = [
        ROOT / "vendi_mobius_egraph_splice.py",
        ROOT / "tests" / "test_vendi_mobius_egraph_splice.py",
        ROOT / "formal" / "MobiusMarginalDeltaSpliceSoundness.lean",
    ]
    for p in targets:
        data = p.read_bytes()
        assert data.count(36) == 0, f"chr(36) found in {p}"
