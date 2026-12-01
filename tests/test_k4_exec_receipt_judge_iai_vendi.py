# SPDX-License-Identifier: MIT
"""Hermetic pytest suite for vitrin/k4_exec_receipt_judge_iai_vendi.py (passes both -m pytest and bare pytest)."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys

ROOT_DIR = Path(__file__).resolve().parents[1]
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from vitrin.k4_exec_receipt_judge_iai_vendi import (  # noqa: E402
    CALIBRATION_30_RECORDS,
    CANDIDATE_SKELETONS_8,
    Op1_ZeroIndexedSortScopeDepthIaISplicer,
    Op2_ContrapuntalDualSugarAstCrossChecker,
    Op3_EntailmentBracketSufficiencyNecessityAuditor,
    Op4_RidgeLeverageGramDiversifier,
    Op5_AcMultisetCommutativeAstCanonicalizer,
    build_full_vitrin_report,
    evaluate_calibration_policies,
    exact_cohen_kappa,
    konu4_exec_receipt_iai_6ring_gate_bps,
    run_iai_ablation_benchmark,
)


def test_01_pure_ast_6ring_gate_zero_co_names_and_parity() -> None:
    assert konu4_exec_receipt_iai_6ring_gate_bps.__code__.co_names == ()
    assert konu4_exec_receipt_iai_6ring_gate_bps(True, 80, 80, 80, 80, 80) == -35000
    assert konu4_exec_receipt_iai_6ring_gate_bps(False, 80, 80, 80, 80, 80) == -35000
    assert konu4_exec_receipt_iai_6ring_gate_bps(80.5, 80, 80, 80, 80, 80) == -31000
    assert konu4_exec_receipt_iai_6ring_gate_bps(101, 80, 80, 80, 80, 80) == -31000
    assert konu4_exec_receipt_iai_6ring_gate_bps(59, 100, 100, 100, 100, 100) == -28500
    assert konu4_exec_receipt_iai_6ring_gate_bps(60, 60, 60, 60, 60, 60) == 5200
    assert konu4_exec_receipt_iai_6ring_gate_bps(80, 80, 80, 80, 80, 80) == 34000
    assert konu4_exec_receipt_iai_6ring_gate_bps(100, 100, 100, 100, 100, 100) == 72400
    assert konu4_exec_receipt_iai_6ring_gate_bps(60, 60, 60, 60, 60, 60) - (-28500) == 33700


def test_02_pure_ast_6ring_cyclic_supermodular_hessian() -> None:
    base = [75, 82, 68, 91, 77, 85]
    for i in range(6):
        j = (i + 1) % 6
        f00 = konu4_exec_receipt_iai_6ring_gate_bps(*base)
        p10 = list(base)
        p10[i] += 1
        p01 = list(base)
        p01[j] += 1
        p11 = list(base)
        p11[i] += 1
        p11[j] += 1
        hess = (
            konu4_exec_receipt_iai_6ring_gate_bps(*p11)
            - konu4_exec_receipt_iai_6ring_gate_bps(*p10)
            - konu4_exec_receipt_iai_6ring_gate_bps(*p01)
            + f00
        )
        assert hess == 2


def test_03_calibration_30_records_balance_and_zero_coi() -> None:
    assert len(CALIBRATION_30_RECORDS) == 30
    ids = [r.bulgu_id for r in CALIBRATION_30_RECORDS]
    assert len(set(ids)) == 30
    assert sum(1 for r in CALIBRATION_30_RECORDS if r.r1_label == "ADAY") == 15
    assert sum(1 for r in CALIBRATION_30_RECORDS if r.r1_label == "ZAYIF") == 15
    assert all("fsporkulub" not in r.author_account.lower() for r in CALIBRATION_30_RECORDS)


def test_04_exact_cohen_kappa_identities() -> None:
    perfect = exact_cohen_kappa([0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], "unweighted")
    assert perfect["po"] == Fraction(1, 1)
    assert perfect["kappa"] == Fraction(1, 1)
    chance = exact_cohen_kappa([0, 0, 1, 1], [0, 1, 0, 1], [0, 1], "unweighted")
    assert chance["po"] == chance["pe"] == Fraction(1, 2)
    assert chance["kappa"] == Fraction(0, 1)


def test_05_exec_receipt_gate_eliminates_all_false_positives() -> None:
    res = evaluate_calibration_policies()
    assert res["n_records"] == 30
    assert res["coi_fsporkulubu9_count"] == 0
    assert res["r1_aday_count"] == 15
    assert res["r2_aday_count"] == 12
    p1 = res["policies"]["P1_Additive_T5"]
    p3 = res["policies"]["P3_TRT651DBE0C_DiskRuleF"]
    p4 = res["policies"]["P4_ExecReceiptGate_K4"]
    assert p4["FP"] == 0
    assert p4["precision_frac"] == "1/1"
    assert p4["fpr_frac"] == "0/1"
    assert p4["FP"] < p1["FP"]
    assert p4["FP"] < p3["FP"]
    assert p4["kappa_float"] > p1["kappa_float"]
    assert p4["kappa_float"] > p3["kappa_float"]


def test_06_blg_87336e75_three_bugs_reproduced_and_repaired() -> None:
    bench = run_iai_ablation_benchmark()
    repro = bench["blg_87336e75_reproduction"]
    assert repro["seed42_first_draw"] > 0.6
    assert repro["seed42_skips_first_eligible_unwrapped"] is True
    rep = bench["repaired_depth_sort_guarded_iai_pool"]
    assert rep["n_candidates"] == 8
    assert rep["root_skeleton_preserved"] == 8
    assert rep["runtime_exec_ok"] == 8
    assert rep["VS_1"] >= 5.0
    assert rep["VS_2"] >= 4.5
    assert bench["root_overwrite_pool"]["VS_1"] == 1.0


def test_07_zero_indexed_first_site_never_skipped() -> None:
    splicer = Op1_ZeroIndexedSortScopeDepthIaISplicer(min_depth=1)
    res0 = splicer.splice("def f(a, b, c, d):\n    return a + (b - (c // d))", "(x * 2) + 1", seed=0)
    assert res0["spliced"] is True
    assert res0["selected_index"] == 0
    assert res0["selected_depth"] == 1
    assert "x" not in str(res0["code"])


def test_08_ac_multiset_canonicalizer_collapses_sybil_clones() -> None:
    import ast as _ast
    s1 = Op5_AcMultisetCommutativeAstCanonicalizer.canonical_signature(
        _ast.parse("def f(a, b, c):\n    return (a + b) + c")
    )
    s2 = Op5_AcMultisetCommutativeAstCanonicalizer.canonical_signature(
        _ast.parse("def f(x, y, z):\n    return z + (x + y)")
    )
    assert s1 == s2
    bench = run_iai_ablation_benchmark()
    assert bench["ac_sybil_clone_pool"]["VS_1"] == 1.0
    assert bench["ac_sybil_clone_pool"]["VS_2"] == 1.0


def test_09_contrapuntal_cross_checker_and_entailment_frontiers() -> None:
    ok = Op2_ContrapuntalDualSugarAstCrossChecker.check_interval_guard_equivalence(
        "lambda x: 60 <= x <= 100",
        "lambda x: not ((x < 60) or (x > 100))",
    )
    assert ok["accepted"] is True
    bad = Op2_ContrapuntalDualSugarAstCrossChecker.check_interval_guard_equivalence(
        "lambda x: 60 <= x <= 100",
        "lambda x: not ((x <= 60) or (x > 100))",
    )
    assert bad["accepted"] is False
    assert 60 in bad["mismatch_witnesses"]

    ent = Op3_EntailmentBracketSufficiencyNecessityAuditor.audit_frontiers(
        suff_pred=lambda x: 65 <= x <= 95,
        intent_pred=lambda x: 60 <= x <= 100,
        nec_pred=lambda x: 55 <= x <= 105,
        universe=range(0, 110),
    )
    assert ent["sufficiency_sound"] is True
    assert ent["necessity_complete"] is True
    assert ent["ambiguity_residue_size"] == 20


def test_10_ridge_leverage_trace_identity_and_vas_outlier() -> None:
    lev = Op4_RidgeLeverageGramDiversifier(CANDIDATE_SKELETONS_8, ridge=0.25, k_select=5)
    assert abs(float(lev["trace_sum"]) - float(lev["spectral_effective_dim"])) < 1e-5
    assert float(lev["selected_VS_1"]) >= 4.0
    rep = build_full_vitrin_report()
    assert rep["vas_outlier_demo"]["top_anomaly_index"] == 4
    assert len(str(rep["receipt_sha256"])) == 64


def test_11_zero_ascii36_hygiene_across_bundle() -> None:
    targets = [
        ROOT_DIR / "vitrin" / "k4_exec_receipt_judge_iai_vendi.py",
        Path(__file__).resolve(),
    ]
    lean_file = ROOT_DIR / "formal" / "Konu4ExecReceiptJudgeIaIVendiSoundness.lean"
    if lean_file.is_file():
        targets.append(lean_file)
    for fp in targets:
        raw = fp.read_bytes()
        assert 36 not in raw, f"ASCII-36 forbidden byte found in {fp}"
