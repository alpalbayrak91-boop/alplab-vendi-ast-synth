# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Unit & property-based test suite for ShiftScreen-RNHT-OHSF-Vendi v3.0.0."""
from __future__ import annotations

from fractions import Fraction
import json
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
_ROOT = pathlib.Path(__file__).resolve().parents[1]
for _cand in (_ROOT / "src" / "alplab_vendi_ast_synth", _ROOT / "tools"):
    if _cand.is_dir() and str(_cand) not in sys.path:
        sys.path.insert(0, str(_cand))

import shiftscreen_rnht_censored_epbh_vendi_v30 as v30  # type: ignore


def test_kural3_zero_chr36_across_source_and_test() -> None:
    mod_bytes = pathlib.Path(v30.__file__).read_bytes()
    test_bytes = pathlib.Path(__file__).read_bytes()
    assert 36 not in mod_bytes
    assert 36 not in test_bytes
    lean_path = _ROOT / "formal" / "ShiftScreenRnhtCensoredEpBhV30Soundness.lean"
    if lean_path.is_file():
        assert 36 not in lean_path.read_bytes()


def test_pure_ast_6ring_gate_co_names_and_hostile_210() -> None:
    rep = v30.verify_pure_ast_6ring_gate_v30(pbt_trials=400, seed=20261129)
    assert rep["co_names_count"] == 0
    assert rep["is_op_guards"] == 288
    assert rep["hostile_probes_210"] == 210
    assert rep["dunders_invoked"] == 0
    assert rep["hessian_mismatches"] == 0
    assert rep["min_unit_step_bps"] >= 165
    assert rep["min_pass_60_bps"] == 6200
    assert rep["lock_80_bps"] == 31400
    assert rep["max_pass_100_bps"] == 66200
    assert rep["live_witness_bps"] == 62284
    assert rep["separation_cliff_bps"] == 34700


def test_d1_censored_unweighted_and_asymmetric_ht_breaches_closed() -> None:
    d1 = v30.ExactRationalRnhtAuditorV30.audit_d1_censored_horvitz_thompson_counterexample()
    assert d1["v20_unweighted_censored_e_h0_str"] == "331/242"
    assert d1["v20_asymmetric_ht_e_h0_str"] == "3551/2662"
    assert d1["v30_symmetric_rnht_e_h0_str"] == "71/121"
    assert d1["unweighted_breach"] is True
    assert d1["asymmetric_ht_breach"] is True
    assert d1["symmetric_rnht_valid"] is True


def test_27point_exact_rnht_grid_validity() -> None:
    grid = v30.ExactRationalRnhtAuditorV30.audit_27point_exact_rnht_grid()
    assert grid["grid_points"] == 27
    assert grid["all_27_valid_e_le_1_and_fdr_le_q"] is True
    assert grid["max_exact_e_h0_rnht"] <= 1.0
    assert grid["max_exact_fdr_ebh"] <= 0.20


def test_epsilon_audit_floor_and_lim_thm6_effective_bn() -> None:
    assert v30.epsilon_audit_propensity_floor(-0.5, pi_min=0.15) == pytest.approx(0.15)
    assert v30.epsilon_audit_propensity_floor(1.5, pi_min=0.15) == pytest.approx(1.0)
    # Large-n interior monotonicity: tighter censoring (lower pi_min) shrinks deflated q'
    q_hi_pi = v30.lim_theorem6_effective_rnht_deflated_q(8000, 4, 4.0, 0.50, 0.10)
    q_lo_pi = v30.lim_theorem6_effective_rnht_deflated_q(8000, 4, 4.0, 0.20, 0.10)
    assert q_hi_pi is not None and q_lo_pi is not None
    assert 1e-4 < q_lo_pi < q_hi_pi < 0.10
    # Moderate-n collapse when 2.7726 * (B_eff * m / n_obs) >= q_nom
    q_collapsed = v30.lim_theorem6_effective_rnht_deflated_q(400, 12, 4.0, 0.15, 0.10)
    assert q_collapsed is not None and q_collapsed < 1e-12
    assert v30.lim_theorem6_effective_rnht_deflated_q(20, 12, 6.0, 0.10, 0.10) is None


def test_d2_within_group_discrete_tie_closure() -> None:
    tied_pool = [(0.0, 1.0)] * 9
    ev = v30.rnht_tie_safe_within_group_evalue(0.0, 1.0, tied_pool, qw=0.10)
    assert ev == pytest.approx(1.0)
    clean_pool = [(10.0 + float(i), 1.0) for i in range(99)]
    ev_ext = v30.rnht_tie_safe_within_group_evalue(-50.0, 2.0, clean_pool, qw=0.01)
    assert ev_ext == pytest.approx(101.0 / 2.0)


def test_d3_between_group_exact_beta_integral_tie_closure() -> None:
    other_tied = [[(0.0, 1.0), (0.0, 3.0)] for _ in range(4)]
    ev_b = v30.rnht_exact_beta_between_group_evalue(0.0, other_tied, num_groups_k=5, qb=0.20)
    assert ev_b == pytest.approx(1.0, abs=1e-12)
    other_strict = [[(5.0, 2.0), (8.0, 1.0)] for _ in range(4)]
    ev_strong = v30.rnht_exact_beta_between_group_evalue(-3.0, other_strict, num_groups_k=5, qb=0.20)
    assert ev_strong == pytest.approx(5.0, abs=1e-12)


def test_d4_ignatiadis_epbh_budget_cap_and_closed_ebh_dominance() -> None:
    res = v30.ignatiadis_budget_safe_ep_bh(
        [0.002, 0.50, 0.80], [1.0, 1e-6, 1e-6], alpha=0.10, self_normalize_sum_cap=True
    )
    assert res["weight_sum"] <= 3.0 + 1e-9
    ce = v30.closed_ebh_exact_fraction(
        [Fraction(19, 1), Fraction(9, 2), Fraction(9, 2), Fraction(9, 2)], Fraction(1, 5)
    )
    assert ce["baseline_k"] == 0
    assert ce["closed_k"] == 4


def test_quarantine_zero_lookahead_and_inversion_rejection() -> None:
    q = v30.CausalCensoredQuarantineQueueV30()
    with pytest.raises(v30.CausalLeakageErrorV30):
        q.enqueue(v30.CensoredDelayedTicketV30(5, 4, 0, -1.0, 1.0, 0.5, True, False, True))
    q.enqueue(v30.CensoredDelayedTicketV30(1, 3, 0, -2.0, 2.0, 0.5, True, False, True))
    q.enqueue(v30.CensoredDelayedTicketV30(1, 3, 0, -3.0, 2.0, 0.5, False, False, True))
    assert q.drain_matured(current_step=3) == []
    rel = q.drain_matured(current_step=4)
    assert len(rel) == 1
    assert q.matured_observed_nulls == 1
    assert q.matured_censored_dropped == 1


def test_embedded_96row_verbatim_uci_prsa_ci_fallback() -> None:
    rep = v30.audit_uci_prsa_12station_real_dataset(csv_dir="/nonexistent_prsa_ci_dir", alpha_fdr=0.10, pi_min=0.15)
    assert rep["mode"] == "EMBEDDED_96ROW_VERBATIM_CI_SLICE"
    assert rep["stations_count"] == 12
    assert rep["total_rows_scanned"] == 96
    assert rep["integer_pm25_pct"] == 100.0
    for rg in rep["delay_regimes"]:
        assert rg["temporal_leakage_violations"] == 0
        assert rg["empirical_fdr"] <= 0.12


def test_alpess_108_censored_corridor_fdr_control() -> None:
    rep = v30.run_alpess_censored_corridor_benchmark(n_streams=30, horizon_t=48, alpha_fdr=0.10, pi_min=0.15)
    assert rep["alpess_pg17_anchor"]["n_shipments"] == 108
    assert rep["alpess_pg17_anchor"]["total_revenue_usd"] == "5464.80 USD"
    assert rep["temporal_leakage_violations"] == 0
    assert rep["fdr_controlled_below_alpha"] is True
    assert rep["sup_fdr_pooled_unweighted_breach"] > 0.25
    assert rep["recall_rnht_v30"] > 0.10


def test_10op_creativdc_iai_vendi_and_loo_vas2() -> None:
    v = v30.audit_shiftscreen_rnht_10op_vendi_v30()
    assert v["n_operators"] == 10
    assert v["pruned_wl2_vs1"] >= 9.0
    assert v["qvs2"] >= 9.0
    assert all(val > 0.0 for val in v["leave_one_out_vas2"].values())


def test_router_v2_ohsf_ebh_and_sarif_v210() -> None:
    code_h, body_h = v30.dispatch_ohsf_rnht_v2_http("GET", "/v2/audit/ohsf-ebh/health")
    assert code_h == 200 and body_h["status"] == "ok"
    code_p, body_p = v30.dispatch_ohsf_rnht_v2_http("POST", "/v2/audit/ohsf-ebh", {})
    assert code_p == 200 and body_p["closed_ebh"]["closed_k"] == 4
    code_bad, _ = v30.dispatch_ohsf_rnht_v2_http("POST", "/v2/audit/ohsf-ebh", {"alpha": 1.5})
    assert code_bad == 400
    code_404, _ = v30.dispatch_ohsf_rnht_v2_http("GET", "/v2/unknown")
    assert code_404 == 404


def test_cli_end_to_end_receipt_and_sarif_export(tmp_path: pathlib.Path) -> None:
    j_out = tmp_path / "receipt.json"
    s_out = tmp_path / "audit.sarif"
    rc = v30.main_shiftscreen_rnht_v30_cli(
        ["--self-test", "--prsa-dir", "/nonexistent_prsa_ci_dir", "--json-out", str(j_out), "--sarif-out", str(s_out)]
    )
    assert rc == 0
    j_data = json.loads(j_out.read_text(encoding="utf-8"))
    s_data = json.loads(s_out.read_text(encoding="utf-8"))
    assert j_data["live_gate_score_bps"] == 62284
    assert s_data["version"] == "2.1.0"
    assert 36 not in j_out.read_bytes()
    assert 36 not in s_out.read_bytes()
