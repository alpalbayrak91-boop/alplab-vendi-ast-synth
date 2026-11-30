"""
test_vendi_mobius_egraph_splice.py -- Comprehensive pytest suite for Op_MobiusMarginalDeltaSplice,
egg-style E-Graph equality saturation, and Vendi Score diversity extraction.
"""
from __future__ import annotations

import itertools
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from vendi_mobius_egraph_splice import (
    ALL_NONEMPTY_SUBSETS,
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
