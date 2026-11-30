#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""Unit and Property-Based Test Suite for alplab-vendi-ast-synth v6.9.0
(Hardened Split-Pool ShiftScreen-OHSF, Strict-Selection Exact Rational B/n Sweep,
Mutation/Iterator-Safe ODeSSy Loop-Guard Cloner, and 46-Op CreativeDC/IaI Vendi Portfolio)."""
from __future__ import annotations

import ast
import pathlib
import sys

_HERE = pathlib.Path(__file__).resolve().parent
for _cand in (_HERE, _HERE.parent / "src" / "alplab_vendi_ast_synth", _HERE.parent / "src"):
    if _cand.exists() and str(_cand) not in sys.path:
        sys.path.insert(0, str(_cand))

try:
    from alplab_vendi_ast_synth import v690_shiftscreen_splitpool_strictsel_odessy_hardened as v69
except ImportError:
    import v690_shiftscreen_splitpool_strictsel_odessy_hardened as v69  # type: ignore[no-redef]


def test_01_kural3_zero_chr36_hygiene() -> None:
    src = pathlib.Path(v69.__file__).read_text(encoding="utf-8")
    assert chr(36) not in src
    v69.assert_kural3_zero_chr36_v69("5464.80 USD")


def test_02_pure_ast_6ring_supermodular_gate() -> None:
    rep = v69.verify_pure_ast_6ring_gate_v69(pbt_trials=2000)
    assert rep["co_names_empty"] is True
    assert rep["zero_subscript_ast"] is True
    assert rep["hostile_probes_checked"] == 96
    assert rep["min_pass_60_bps"] == 6200
    assert rep["lock_80_bps"] == 21080
    assert rep["max_pass_100_bps"] == 45560
    assert rep["live_witness_bps"] == 42206
    assert rep["separation_cliff_bps"] == 34200
    assert rep["cyclic_hessian_bps"] == 2


def test_03_v68_d1_d2_d4_countermodels_and_closures() -> None:
    rep = v69.verify_v68_countermodels_and_v69_closures(seed=20261129)
    assert rep["v68_d1_double_tilt_null_mean"] > 5.0
    assert rep["v69_d1_split_pool_null_mean"] <= 1.12
    assert rep["v68_d2_pooled_prefix_null_mean"] > 1.80
    assert rep["v69_d2_ren_barber_null_mean"] <= 1.05
    panel = [(0.0, 10.0), (1.0, 1.0), (1.0, 100.0)]
    w_tot = sum(w for _, w in panel)
    cond_exp = sum(
        (panel[i][1] / w_tot)
        * v69.tie_closed_weighted_rank_evalue(
            panel[i][0], panel[i][1], [panel[j] for j in range(3) if j != i], 0.6
        )
        for i in range(3)
    )
    assert cond_exp <= 1.0 + 1e-12


def test_04_lim_strict_selection_exact_rational_bn_sweep() -> None:
    rep = v69.exact_rational_strict_selection_bn_sweep()
    assert rep["lim_thm5_instance_i_exact_str"] == "393728107849/492032000000"
    assert abs(rep["lim_remark88_n20_fdr_over_q"] - 1.06948675) < 1e-7
    assert rep["strict_selection_b_le_n_wbh_violations"] == 4
    assert rep["strict_selection_b_gt_n_wbh_violations"] == 2
    assert rep["ebh_violations_total"] == 0
    for row in rep["sweep_rows"]:
        assert row["exact_E_H0_evalue"] <= 1.0
        assert row["ebh_controls_fdr_exact"] is True
        if row["regime"] == "B<=n":
            assert row["lim_thm6_deflated_q"] == 0.0
        else:
            assert row["lim_thm6_deflated_q"] is None


def test_05_splitpool_delayed_and_coupled_audit_streaming() -> None:
    rep = v69.run_splitpool_delayed_ohsf_benchmark_v69(trials=60, epochs=14, m_batch=48)
    modes = rep["modes"]
    for m_val in modes.values():
        assert m_val["sup_epoch_fdr"] <= 0.10
    p_inf = modes["ohs_v1_static_lag_inf"]["late_coldstart_power"]
    p_lag5 = modes["ohsf_v69_delayed_lag5"]["late_coldstart_power"]
    p_lag3 = modes["ohsf_v69_delayed_lag3"]["late_coldstart_power"]
    p_lag1 = modes["ohsf_v69_delayed_lag1"]["late_coldstart_power"]
    p_aud = modes["ohsf_v69_coupled_audit60_lag1"]["late_coldstart_power"]
    assert p_inf < p_lag5 < p_lag3 < p_lag1
    assert p_aud >= p_inf + 0.10
    assert 0.068 < (v69.lim_theorem6_full_deflated_q(10000, 10, 2.0, 0.10) or 0.0) < 0.072


def test_06_hardened_odessy_mutation_and_iterator_safety() -> None:
    rep = v69.verify_hardened_odessy_cloner_v69(pbt_trials=1000)
    assert rep["safe_loops_cloned"] == 2
    assert rep["unsafe_mutations_blocked"] == 3
    assert rep["semantic_mismatches"] == 0
    src_bool = "def f(xs, d):\n    for x in xs:\n        if d > False:\n            pass\n"
    cloner = v69.HardenedOdessyLoopGuardClonerV69()
    cloner.visit(ast.parse(src_bool))
    assert cloner.cloned_loops == 0


def test_07_46op_creativedc_vendi_qvs_vas2_spectrum() -> None:
    rep = v69.compute_46op_vendi_qvs_vas2_spectrum_v69()
    assert rep["n_operators"] == 46
    assert rep["vendi_vs1"] >= 20.0
    assert rep["vendi_vs2"] >= 12.0
    assert rep["qvs2"] >= 10.0
    assert rep["new_6op_standalone_vs2"] >= 4.5
    assert all(v > 0.20 for v in rep["new_v69_leave_one_out_vas2"].values())


def test_08_cli_strict_bn_receipt_determinism(tmp_path: pathlib.Path) -> None:
    out_file = tmp_path / "v69_strict_bn_receipt.json"
    rc = v69.main_cli_v69(["--strict-bn-only", "--json-out", str(out_file)])
    assert rc == 0
    assert out_file.exists()
    txt = out_file.read_text(encoding="utf-8")
    assert chr(36) not in txt
    assert "393728107849/492032000000" in txt
