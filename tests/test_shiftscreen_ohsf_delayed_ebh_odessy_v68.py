# SPDX-License-Identifier: MIT
"""Pytest suite for alplab-vendi-ast-synth v6.8.0 ShiftScreen-OHSF-eBH v2.0 & ODeSSy 40-Op Vendi Gate.
Zero ASCII-36 (USD only, KURAL-3). Includes TRT-EF93A815 CLI subcommand/entrypoint registry guard
and BLG-DC5842AF / BLG-81F11F44 Lean 4.36.0 20-theorem parity check.
"""
from __future__ import annotations

from fractions import Fraction
import json
import pathlib
import re
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
SRC_ROOT = REPO_ROOT / "src"
if str(SRC_ROOT) not in sys.path:
    sys.path.insert(0, str(SRC_ROOT))

from alplab_vendi_ast_synth.shiftscreen_ohsf_delayed_ebh_odessy_v68 import (  # noqa: E402
    EXPECTED_LEAN_THEOREM_COUNT_V68,
    FORMAL_LEAN_PATH_V68,
    MODULE_VERSION_V68,
    DelayedOhsfOnlineEbhControllerV68,
    OdessyConjunctiveLoopGuardClonerV68,
    assert_kural3_zero_chr36_v68,
    compute_40op_vendi_qvs_vas2_spectrum_v68,
    exact_rational_3cell_wbh_vs_ebh,
    konu4_ohsf_delayed_ebh_odessy_v68_gate_bps,
    lim_theorem6_provable_deflated_q,
    main_cli_v68,
    run_delayed_ohsf_streaming_benchmark,
    run_exact_rational_b_boundary_audit,
    run_full_v68_verification,
    verify_odessy_ast_loop_cloner_v68,
    verify_pure_ast_6ring_gate_v68,
)


def test_01_pure_ast_6ring_gate_zero_call_and_supermodular() -> None:
    rep = verify_pure_ast_6ring_gate_v68(pbt_trials=2000)
    assert rep["co_names_empty"] is True
    assert rep["zero_subscript_ast"] is True
    assert rep["separation_cliff_bps"] == 33500
    assert rep["cyclic_hessian_bps"] == 2
    assert konu4_ohsf_delayed_ebh_odessy_v68_gate_bps(True, 80, 80, 80, 80, 80) == -33000
    assert konu4_ohsf_delayed_ebh_odessy_v68_gate_bps(80.0, 80, 80, 80, 80, 80) == -33000
    assert konu4_ohsf_delayed_ebh_odessy_v68_gate_bps(98, 96, 95, 97, 100, 100) == 41126


def test_02_lim_sec_f2_exact_rational_certificate_reproduction() -> None:
    res = exact_rational_3cell_wbh_vs_ebh(
        n=5,
        cell_probs=(Fraction(3, 4), Fraction(3, 20), Fraction(1, 10)),
        cell_weights=(Fraction(1, 1), Fraction(3, 1), Fraction(50, 1)),
        q_level=Fraction(4, 5),
    )
    assert res["fdr_wbh_str"] == "393728107849/492032000000"
    assert res["wbh_excess_str"] == "102507849/492032000000"
    assert res["wbh_exceeds_q"] is True
    assert res["evalue_valid"] is True
    assert res["ebh_controls_fdr"] is True


def test_03_b_le_n_vs_b_gt_n_phase_transition_and_lim_deflation() -> None:
    rep = run_exact_rational_b_boundary_audit()
    assert rep["b_le_n_certified_wbh_failures"] == 4
    assert rep["b_gt_n_certified_wbh_failures"] == 4
    assert rep["ebh_fdr_violations_across_all_11"] == 0
    assert lim_theorem6_provable_deflated_q(10, 2, 10.0, 0.5) is not None
    assert lim_theorem6_provable_deflated_q(10, 2, 10.1, 0.5) is None


def test_04_causal_delayed_feedback_maturity_strict_past() -> None:
    ctrl = DelayedOhsfOnlineEbhControllerV68(
        {0: [(1.0, 1.0), (2.0, 1.0), (3.0, 1.0), (4.0, 1.0)]},
        alpha_fdr=0.10,
        horizon_t=20,
        feedback_mode="causal_delayed_full",
    )
    # Item arriving at step 1 with delay_steps=3 has reveal_step=4 -> NOT mature at steps 2, 3, 4; matures at step 5!
    r1 = ctrl.step(0, 0.5, 1.0, true_is_null=True, delay_steps=3)
    assert r1["matured_now"] == 0 and len(ctrl.group_pools[0]) == 4
    for expected_step in (2, 3, 4):
        rk = ctrl.step(0, 1.5, 1.0, true_is_null=True, delay_steps=10)
        assert rk["step"] == expected_step
        assert rk["matured_now"] == 0
        assert len(ctrl.group_pools[0]) == 4
    r5 = ctrl.step(0, 1.5, 1.0, true_is_null=True, delay_steps=10)
    assert r5["step"] == 5 and r5["matured_now"] == 1
    assert len(ctrl.group_pools[0]) == 5


def test_05_delayed_ohsf_streaming_supfdr_power_and_thinning() -> None:
    rep = run_delayed_ohsf_streaming_benchmark(n_streams=60, horizon_t=60, alpha_fdr=0.10)
    ctrls = rep["controllers"]
    assert ctrls["pooled_naive_elond_lag6"]["sup_fdr"] > 0.20
    assert ctrls["ohsf_online_ebh_lag6"]["sup_fdr"] <= 0.10
    assert ctrls["ohsf_online_ebh_lag16"]["sup_fdr"] <= 0.10
    assert ctrls["ohsf_propensity_thin_eta025_lag6"]["sup_fdr"] <= 0.10
    assert ctrls["ohsf_online_ebh_lag6"]["power"] > ctrls["within_only_coldstart_ebh_lag6"]["power"] + 0.50
    assert rep["pathwise_online_ebh_dominates_elond_streams"] == 60


def test_06_odessy_conjunctive_loop_guard_cloner() -> None:
    rep = verify_odessy_ast_loop_cloner_v68(trials=250)
    assert rep["cloned_loops"] == 1
    assert "if denom > 0:" in rep["optimized_unparsed_source"]
    cloner = OdessyConjunctiveLoopGuardClonerV68()
    # Mutated guard variable inside loop MUST NOT be hoisted!
    mutated_src = (
        "def f(xs, denom):\n"
        "    s = 0\n"
        "    for x in xs:\n"
        "        if denom > 0:\n"
        "            denom = denom - 1\n"
        "            s += x\n"
        "    return s\n"
    )
    import ast
    cloner.visit(ast.parse(mutated_src))
    assert cloner.cloned_loops == 0


def test_07_40op_vendi_qvs_and_rank1_loo_vas2() -> None:
    rep = compute_40op_vendi_qvs_vas2_spectrum_v68()
    assert rep["n_operators"] == 40
    assert rep["vendi_vs1"] >= 30.0
    assert rep["vendi_vs2"] >= 30.0
    assert rep["qvs2"] >= 30.0
    assert rep["max_rank1_loo_frobenius_error"] < 1e-11
    assert rep["sybil_alpha_clone_exact_shingle_match"] is True


def test_08_lean436_20_theorem_and_print_axioms_parity() -> None:
    lean_file = REPO_ROOT / FORMAL_LEAN_PATH_V68
    assert lean_file.exists(), f"Missing Lean 4 file: {lean_file}"
    lean_txt = lean_file.read_text(encoding="utf-8")
    assert_kural3_zero_chr36_v68(lean_txt)
    assert "sorry" not in re.findall(r"\b(?:sorry|sorryAx|admit)\b", lean_txt.split("-/")[-1])
    thm_names = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", lean_txt, flags=re.MULTILINE)
    axiom_prints = re.findall(r"^#print\s+axioms\s+([A-Za-z0-9_']+)", lean_txt, flags=re.MULTILINE)
    assert len(thm_names) == EXPECTED_LEAN_THEOREM_COUNT_V68
    assert axiom_prints == thm_names


def test_09_cli_entrypoint_registry_and_kural3_hygiene(tmp_path: pathlib.Path) -> None:
    pyproj = (REPO_ROOT / "pyproject.toml").read_text(encoding="utf-8")
    assert_kural3_zero_chr36_v68(pyproj)
    assert "proofgate-v68-ohsf-delayed-ebh-odessy" in pyproj
    assert MODULE_VERSION_V68 == "6.8.0"

    out_json = tmp_path / "v68_receipt.json"
    rc = main_cli_v68(["--self-test", "--json-out", str(out_json)])
    assert rc == 0 and out_json.exists()
    raw_txt = out_json.read_text(encoding="utf-8")
    assert_kural3_zero_chr36_v68(raw_txt)
    parsed = json.loads(raw_txt)
    assert parsed["verdict"] == "ACCEPT"
    assert parsed["gate_score_bps"] == 41126
    assert len(parsed["receipt_sha256"]) == 64


def test_10_full_v68_deterministic_receipt_reproducibility() -> None:
    r_a = run_full_v68_verification()
    r_b = run_full_v68_verification()
    assert r_a["receipt_sha256"] == r_b["receipt_sha256"]
