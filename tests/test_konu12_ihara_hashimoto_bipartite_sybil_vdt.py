#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
Strict pytest (-W error) suite for KONU-12 Ihara-Hashimoto Non-Backtracking
Cycle-Energy & Bipartite Sybil Detector (IHNB-VDT v1.0).
"""

from __future__ import annotations

import json
import math
from pathlib import Path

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
from tools.konu12_ihara_hashimoto_bipartite_sybil_vdt import (
    build_benchmark_regimes,
    build_hashimoto_operator,
    evaluate_ihnb_six_ring_gate,
    ihara_hashimoto_vdt_audit,
    run_head_to_head_ablation,
    verify_psd_cholesky,
)


def test_dyadic_sybil_m2_parity() -> None:
    K, truth = build_benchmark_regimes(120)["dyadic_sybil_m2"]
    res = ihara_hashimoto_vdt_audit(K)
    assert res.vas2[0] == pytest.approx(0.188387, abs=1e-6)
    assert res.dissent[0] == pytest.approx(0.893277, abs=1e-6)
    assert res.ihnb_flags == truth
    assert res.g74_baseline_flags == truth


def test_subdyadic_triadic_sybil_k3_evades_g74_caught_by_ihnb() -> None:
    K, truth = build_benchmark_regimes(120)["triadic_sybil_k3_m3"]
    res = ihara_hashimoto_vdt_audit(K)
    assert res.vas2[0] > 0.18
    assert res.max_peer[0] == pytest.approx(0.80, abs=1e-9)
    assert sum(res.g74_baseline_flags) == 0
    assert res.nb3[0] == pytest.approx(1.024, abs=1e-9)
    assert res.ihnb_flags == truth


def test_bipartite_c4_circulant_evades_triadic_caught_by_ihnb() -> None:
    K, truth = build_benchmark_regimes(120)["bipartite_c4_sybil_m4"]
    res = ihara_hashimoto_vdt_audit(K)
    assert res.vas2[0] > 0.18
    assert res.max_peer[0] == pytest.approx(0.70, abs=1e-9)
    for i in range(4):
        assert res.triadic_diag[i] == 0.0
        assert res.nb3[i] == 0.0
        assert res.nb4[i] == pytest.approx(2.0 * (0.70 ** 4), abs=1e-9)
    assert sum(res.g74_baseline_flags) == 0
    assert sum(res.g74_plus_triad_flags) == 0
    assert res.ihnb_flags == truth


def test_honest_hub_star_k1_6_breaks_naive_a4_zero_fp_in_ihnb() -> None:
    K, _ = build_benchmark_regimes(120)["honest_hub_star_k1_6"]
    res = ihara_hashimoto_vdt_audit(K)
    assert res.naive_a4_diag[0] == pytest.approx(36.0 * (0.70 ** 4), abs=1e-9)
    assert sum(res.naive_a4_flags) == 7
    for i in range(120):
        assert res.nb3[i] == 0.0
        assert res.nb4[i] == 0.0
        assert res.h34[i] == 0.0
    assert sum(res.ihnb_flags) == 0


def test_hashimoto_nilpotent_on_arbitrary_tree() -> None:
    n = 8
    tree_edges = [(0, 1), (1, 2), (2, 3), (3, 4), (1, 5), (2, 6), (6, 7)]
    K_tree = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for u, v in tree_edges:
        K_tree[u][v] = K_tree[v][u] = 0.32
    assert verify_psd_cholesky(K_tree) is True
    edges, B = build_hashimoto_operator(K_tree, tau_cycle=0.30)
    assert len(edges) == 14
    m = len(B)
    cur = [row[:] for row in B]
    for _ in range(7):
        nxt = [[0.0] * m for _ in range(m)]
        for i in range(m):
            for k in range(m):
                if cur[i][k] != 0.0:
                    for j in range(m):
                        nxt[i][j] += cur[i][k] * B[k][j]
        cur = nxt
    assert max(abs(v) for row in cur for v in row) == 0.0


def test_honest_heterogeneous_ast_pool_zero_fp() -> None:
    K, _ = build_benchmark_regimes(120)["honest_heterogeneous_ast_pool"]
    res = ihara_hashimoto_vdt_audit(K)
    assert res.vs2 > 15.0
    assert all(v > 0.0 for v in res.vas2)
    assert sum(res.ihnb_flags) == 0


def test_head_to_head_ablation_600_nodes_exact_f1() -> None:
    rep = run_head_to_head_ablation()
    totals = rep["totals_600_nodes"]
    assert totals["g74_baseline"] == {
        "tp": 2, "fp": 0, "tn": 591, "fn": 7,
        "recall": round(2 / 9, 6), "fpr": 0.0, "f1": round(4 / 11, 6),
    }
    assert totals["g74_plus_triad"] == {
        "tp": 5, "fp": 0, "tn": 591, "fn": 4,
        "recall": round(5 / 9, 6), "fpr": 0.0, "f1": round(10 / 14, 6),
    }
    assert totals["naive_a4"]["fp"] == 7
    assert totals["ihnb_vdt"] == {
        "tp": 9, "fp": 0, "tn": 591, "fn": 0,
        "recall": 1.0, "fpr": 0.0, "f1": 1.0,
    }


def test_psd_cholesky_fail_closed_adversarial_inputs() -> None:
    assert verify_psd_cholesky([]) is False
    assert verify_psd_cholesky("not_a_matrix") is False  # type: ignore[arg-type]
    assert verify_psd_cholesky([[True, False], [False, True]]) is False
    assert verify_psd_cholesky([["1.0", "0.0"], ["0.0", "1.0"]]) is False  # type: ignore[list-item]
    assert verify_psd_cholesky([[1.0, math.nan], [math.nan, 1.0]]) is False
    assert verify_psd_cholesky([[1.0, math.inf], [math.inf, 1.0]]) is False
    assert verify_psd_cholesky([[1.0, 0.9, 0.9], [0.9, 1.0, -0.9], [0.9, -0.9, 1.0]]) is False
    assert verify_psd_cholesky([[0.99, 0.1], [0.1, 1.0]]) is False
    assert verify_psd_cholesky([[1.0, 0.2], [0.3, 1.0]]) is False
    with pytest.raises(ValueError):
        ihara_hashimoto_vdt_audit([[1.0, 0.9, 0.9], [0.9, 1.0, -0.9], [0.9, -0.9, 1.0]])


def test_pure_ast_six_ring_gate_co_names_and_adversarial_types() -> None:
    assert evaluate_ihnb_six_ring_gate.__code__.co_names == ()
    for bad in (True, False):
        assert evaluate_ihnb_six_ring_gate(bad, 80, 80, 80, 80, 80) == -35000
    for bad_other in (80.0, 80.5, -1, 101, None, "80", [80], {"r": 80}, 80 + 0j, float("nan")):
        assert evaluate_ihnb_six_ring_gate(bad_other, 80, 80, 80, 80, 80) == -31000  # type: ignore[arg-type]
    assert evaluate_ihnb_six_ring_gate(59, 100, 100, 100, 100, 100) == -28500
    assert evaluate_ihnb_six_ring_gate(60, 60, 60, 60, 60, 60) == 6600
    assert evaluate_ihnb_six_ring_gate(80, 80, 80, 80, 80, 80) == 35400
    assert evaluate_ihnb_six_ring_gate(100, 100, 100, 100, 100, 100) == 73800


def test_pure_ast_six_ring_supermodular_mixed_hessian() -> None:
    for r0 in (60, 73, 99):
        for r1 in (60, 81, 99):
            f00 = evaluate_ihnb_six_ring_gate(r0, r1, 75, 75, 75, 75)
            f10 = evaluate_ihnb_six_ring_gate(r0 + 1, r1, 75, 75, 75, 75)
            f01 = evaluate_ihnb_six_ring_gate(r0, r1 + 1, 75, 75, 75, 75)
            f11 = evaluate_ihnb_six_ring_gate(r0 + 1, r1 + 1, 75, 75, 75, 75)
            assert (f11 - f10 - f01 + f00) == 2


def test_sarif_v210_rules_and_kural3_zero_chr36() -> None:
    K_c4, _ = build_benchmark_regimes(120)["bipartite_c4_sybil_m4"]
    sarif = ihara_hashimoto_vdt_audit(K_c4).to_sarif("c4_witness.json")
    assert sarif["version"] == "2.1.0"
    runs = sarif["runs"]
    assert isinstance(runs, list) and len(runs) == 1
    results = runs[0]["results"]
    assert len(results) == 4
    assert all(r["ruleId"] == "IHNB-03" for r in results)
    serialized = json.dumps(sarif)
    assert serialized.encode("utf-8").count(36) == 0


def test_source_and_test_files_strictly_zero_chr36() -> None:
    here = Path(__file__).resolve()
    mod_path = here.parent.parent / "tools" / "konu12_ihara_hashimoto_bipartite_sybil_vdt.py"
    assert here.read_bytes().count(36) == 0
    assert mod_path.read_bytes().count(36) == 0
