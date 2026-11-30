# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Pytest suite for KONU-4 CreativeDC + IaI + Vendi AST Isolation Synthesizer v3.3."""
from __future__ import annotations

import ast
import inspect
import pathlib
import random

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
from alplab_vendi_ast_synth.trystar_iai_vendi_synth_v33 import (
    INCUMBENT_LEAKY_BENCHMARK_SOURCE,
    MODULE_VERSION_TRYSTAR_IAI_V33,
    TryStarContextVarAuditorV2,
    audit_python_trystar_v2,
    build_creativdc_iai_6operator_pool,
    build_naive_hivemind_clone_pool,
    build_psd_hybrid_gram_matrix,
    build_v1_bypass_leaky_pool,
    compute_vendi_metrics,
    evaluate_candidate_cpython_runtime,
    konu4_trystar_iai_vendi_gate_bps,
    legacy_v1_audit_trystar,
    run_full_v33_benchmark_and_selftest,
    select_greedy_quality_vendi_subset,
)


def test_v1_defects_d1_to_d4_reproduced_and_closed_in_v2() -> None:
    leaky_pool = build_v1_bypass_leaky_pool()
    by_id = {c["op_id"]: c["source"] for c in leaky_pool}

    for bypass_id in (
        "Leaky_D1a_BareCopyContext",
        "Leaky_D1b_LateCopyContextRun",
        "Leaky_D2a_LocalAliasSet",
        "Leaky_D2b_DictSubscriptReceiver",
    ):
        v1 = legacy_v1_audit_trystar(by_id[bypass_id])
        v2 = audit_python_trystar_v2(by_id[bypass_id])
        rt = evaluate_candidate_cpython_runtime(by_id[bypass_id])
        assert v1["verdict"] == "ACCEPT", f"Expected v1 false-negative ACCEPT on {bypass_id}"
        assert v2["verdict"] == "REJECT", f"Expected v2 REJECT on {bypass_id}"
        assert rt["leak_subsets"] > 0 and rt["quality"] == 0.0

    uncalled_def_src = (
        "try:\n"
        "    step()\n"
        "except* ValueError:\n"
        "    def _deferred_only():\n"
        "        ctx_tenant.set('admin')\n"
        "except* KeyError:\n"
        "    x = ctx_tenant.get()\n"
    )
    assert legacy_v1_audit_trystar(uncalled_def_src)["verdict"] == "REJECT"
    assert audit_python_trystar_v2(uncalled_def_src)["verdict"] == "ACCEPT"


def test_creativdc_iai_6operators_runtime_equivalence_and_vendi_ge_3() -> None:
    incumbent_rt = evaluate_candidate_cpython_runtime(INCUMBENT_LEAKY_BENCHMARK_SOURCE)
    assert incumbent_rt["leak_subsets"] > 0 and incumbent_rt["ast_v2_verdict"] == "REJECT"

    iai_pool = build_creativdc_iai_6operator_pool()
    assert len(iai_pool) == 6
    for cand in iai_pool:
        rt = evaluate_candidate_cpython_runtime(cand["source"])
        assert rt["leak_subsets"] == 0, f"{cand['op_id']} leaked on {rt['leak_subsets']} subsets"
        assert rt["semantic_mismatches"] == 0
        assert rt["ast_v2_verdict"] == "ACCEPT"
        assert rt["quality"] == 1.0

    assert legacy_v1_audit_trystar(iai_pool[1]["source"])["verdict"] == "REJECT"
    assert audit_python_trystar_v2(iai_pool[1]["source"])["verdict"] == "ACCEPT"

    gram = build_psd_hybrid_gram_matrix([c["source"] for c in iai_pool])
    metrics = compute_vendi_metrics(gram, [1.0] * 6)
    assert metrics["lambda_min"] > 0.0
    assert metrics["vs1"] >= 4.00
    assert metrics["vs2"] >= 3.50
    assert metrics["qvs1"] == metrics["vs1"]


def test_hivemind_clone_collapse_and_greedy_18_to_6_recovery() -> None:
    report = run_full_v33_benchmark_and_selftest()
    assert report["version"] == MODULE_VERSION_TRYSTAR_IAI_V33
    assert report["naive_clone_pool_metrics"]["vs1"] == 1.0
    assert report["v1_leaky_pool_metrics"]["qvs1"] == 0.0
    assert report["creativdc_iai_6op_metrics"]["qvs1"] >= 4.0
    assert report["greedy_18_to_6_selection"]["metrics"]["qvs1"] >= 4.0


def test_pure_ast_6ring_gate_hygiene_and_10000_pbt() -> None:
    src = inspect.getsource(konu4_trystar_iai_vendi_gate_bps)
    tree = ast.parse(src)
    for nd in ast.walk(tree):
        assert not isinstance(nd, (ast.Call, ast.Attribute, ast.Subscript, ast.For, ast.While, ast.FloorDiv))

    assert konu4_trystar_iai_vendi_gate_bps(True, 80, 80, 80, 80, 80) == -31200
    assert konu4_trystar_iai_vendi_gate_bps(-1, 80, 80, 80, 80, 80) == -29200
    assert konu4_trystar_iai_vendi_gate_bps(101, 80, 80, 80, 80, 80) == -29200
    assert konu4_trystar_iai_vendi_gate_bps(59, 80, 80, 80, 80, 80) == -26200
    assert konu4_trystar_iai_vendi_gate_bps(60, 60, 60, 60, 60, 60) == 5400
    assert konu4_trystar_iai_vendi_gate_bps(80, 80, 80, 80, 80, 80) == 30600
    assert konu4_trystar_iai_vendi_gate_bps(100, 100, 100, 100, 100, 100) == 65400

    rng = random.Random(20261128)
    for _ in range(10_000):
        vec = [rng.randint(60, 99) for _ in range(6)]
        base = konu4_trystar_iai_vendi_gate_bps(*vec)
        assert base >= 5400
        assert base - (-26200) >= 31600
        i = rng.randrange(6)
        j = (i + 1) % 6
        vi = list(vec); vi[i] += 1
        vj = list(vec); vj[j] += 1
        vij = list(vec); vij[i] += 1; vij[j] += 1
        si = konu4_trystar_iai_vendi_gate_bps(*vi)
        sj = konu4_trystar_iai_vendi_gate_bps(*vj)
        sij = konu4_trystar_iai_vendi_gate_bps(*vij)
        assert si - base >= 170
        assert (sij - si - sj + base) == 2


def test_kural3_zero_chr36_and_lean_hygiene() -> None:
    root = pathlib.Path(__file__).resolve().parents[1]
    for rel in (
        "src/alplab_vendi_ast_synth/trystar_iai_vendi_synth_v33.py",
        "formal/TryStarIaIVendiSynthV33Soundness.lean",
        "tests/test_trystar_iai_vendi_synth_v33.py",
    ):
        raw = (root / rel).read_bytes()
        assert raw.count(36) == 0, f"chr(36) found in {rel}"
    lean_txt = (root / "formal/TryStarIaIVendiSynthV33Soundness.lean").read_text(encoding="utf-8")
    assert "sorry" not in lean_txt.lower()
