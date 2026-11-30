#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit and property tests for KONU-4 & IS-GUNDEM-03 Vendi-Dissent-Kappa Calibrator."""

from __future__ import annotations

from pathlib import Path
import random
import sys

_REPO_ROOT = str(Path(__file__).resolve().parents[1])
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

from tools.k4_vendi_dissent_kappa_calibrator import (  # noqa: E402
    PORTFOLIO_OPERATORS,
    PRIOR_102_USED_IDS,
    THIRTY_DISJOINT_BULGULAR,
    compute_exact_agreement_metrics,
    compute_vendi_scores_from_kernel,
    k4_hakem_dissent_vendi_gate_bps,
    op1_additive_legacy_sum,
    op2_conjunctive_receipt_veto,
    run_full_calibration_and_vendi_audit,
)


class _HostileIntSubclass(int):
    def __repr__(self) -> str:
        raise RuntimeError("hostile __repr__ bomb (BLG-9FECAC77 regression)")


def test_01_thirty_records_disjoint_and_coi_free() -> None:
    assert len(THIRTY_DISJOINT_BULGULAR) == 30
    ids = [r.bulgu_id for r in THIRTY_DISJOINT_BULGULAR]
    assert len(set(ids)) == 30
    assert set(ids).isdisjoint(PRIOR_102_USED_IDS)
    assert sum(1 for r in THIRTY_DISJOINT_BULGULAR if r.r1_durum == "ADAY") == 15
    assert sum(1 for r in THIRTY_DISJOINT_BULGULAR if r.r1_durum == "ZAYIF") == 15
    for r in THIRTY_DISJOINT_BULGULAR:
        assert "fsporkulubu9" not in r.atanan_hesap.lower()
        assert 0 <= r.r1_k <= 3 and 0 <= r.r1_y <= 3 and 0 <= r.r1_u <= 3
        assert 0 <= r.r2_k <= 3 and 0 <= r.r2_y <= 3 and 0 <= r.r2_u <= 3


def test_02_feinstein_cicchetti_skewed_marginal_paradox_witness() -> None:
    r1_bal = [0] * 7 + [1] * 7 + [2] * 6 + [3] * 6 + [0, 1, 2, 3]
    r2_bal = [0] * 7 + [1] * 7 + [2] * 6 + [3] * 6 + [1, 2, 3, 0]
    m_bal = compute_exact_agreement_metrics(r1_bal, r2_bal, [0, 1, 2, 3])

    r1_skew = [2] * 26 + [2, 2, 1, 1]
    r2_skew = [2] * 26 + [1, 1, 2, 2]
    m_skew = compute_exact_agreement_metrics(r1_skew, r2_skew, [0, 1, 2, 3])

    assert m_bal["po_exact"] == "13/15" and m_skew["po_exact"] == "13/15"
    assert m_bal["pabak_2po_m1"] == m_skew["pabak_2po_m1"]
    assert m_bal["kappa_unw"] > 0.80
    assert m_skew["kappa_unw"] < 0.0
    assert m_skew["gwet_ac1"] > 0.80


def test_03_conjunctive_gate_blocks_topic_drift_and_low_evidence() -> None:
    assert op1_additive_legacy_sum(2, 2, 2, 1, 0, 0) > 0
    assert op2_conjunctive_receipt_veto(2, 2, 2, 1, 0, 0) < 0
    assert op1_additive_legacy_sum(1, 3, 2, 0, 0, 0) > 0
    assert op2_conjunctive_receipt_veto(1, 3, 2, 0, 0, 0) < 0
    assert op2_conjunctive_receipt_veto(2, 2, 2, 0, 0, 1) > 0


def test_04_pure_ast_6ring_gate_invariants_and_hostile_types() -> None:
    assert k4_hakem_dissent_vendi_gate_bps.__code__.co_names == ()
    for _, fn in PORTFOLIO_OPERATORS:
        assert fn.__code__.co_names == ()

    assert k4_hakem_dissent_vendi_gate_bps((True, 80, 80, 80, 80, 80)) == -35000  # type: ignore[arg-type]
    assert k4_hakem_dissent_vendi_gate_bps((False, 80, 80, 80, 80, 80)) == -35000  # type: ignore[arg-type]
    assert k4_hakem_dissent_vendi_gate_bps((80.0, 80, 80, 80, 80, 80)) == -31000  # type: ignore[arg-type]
    assert k4_hakem_dissent_vendi_gate_bps((complex(80, 0), 80, 80, 80, 80, 80)) == -31000  # type: ignore[arg-type]
    assert k4_hakem_dissent_vendi_gate_bps((_HostileIntSubclass(80), 80, 80, 80, 80, 80)) == -31000
    assert k4_hakem_dissent_vendi_gate_bps("abcdef") == -31000  # type: ignore[arg-type]
    assert k4_hakem_dissent_vendi_gate_bps((101, 80, 80, 80, 80, 80)) == -31000
    assert k4_hakem_dissent_vendi_gate_bps((59, 100, 100, 100, 100, 100)) == -28500

    floor_60 = k4_hakem_dissent_vendi_gate_bps((60, 60, 60, 60, 60, 60))
    ceil_100 = k4_hakem_dissent_vendi_gate_bps((100, 100, 100, 100, 100, 100))
    assert floor_60 == 6600
    assert floor_60 - (-28500) == 35100
    assert ceil_100 == 69000

    rng = random.Random(20261129)
    for _ in range(300):
        base = [rng.randint(60, 99) for _ in range(6)]
        i = rng.randrange(6)
        j = (i + 1) % 6
        p00 = tuple(base)
        b10 = list(base)
        b10[i] += 1
        b01 = list(base)
        b01[j] += 1
        b11 = list(base)
        b11[i] += 1
        b11[j] += 1
        f00 = k4_hakem_dissent_vendi_gate_bps(p00)  # type: ignore[arg-type]
        f10 = k4_hakem_dissent_vendi_gate_bps(tuple(b10))  # type: ignore[arg-type]
        f01 = k4_hakem_dissent_vendi_gate_bps(tuple(b01))  # type: ignore[arg-type]
        f11 = k4_hakem_dissent_vendi_gate_bps(tuple(b11))  # type: ignore[arg-type]
        assert f10 > f00 and f01 > f00
        assert (f11 - f10 - f01 + f00) == 2


def test_05_vendi_portfolio_and_receipt_coupled_threshold_superiority() -> None:
    rep = run_full_calibration_and_vendi_audit()
    assert rep["chr36_count"] == 0
    pf = rep["ast_operator_portfolio"]
    assert pf["schur_min_eig"] > 0.0
    assert pf["raw_walk_ablation_vs2"] < 2.0
    assert pf["vendi_vs1"] >= 7.0
    assert pf["vendi_vs2"] >= 7.0

    vs1_c, vs2_c, _ = compute_vendi_scores_from_kernel([[1.0] * 4 for _ in range(4)])
    assert abs(vs1_c - 1.0) < 1e-9 and abs(vs2_c - 1.0) < 1e-9

    sw = rep["threshold_sweep_vs_forensic_gold"]
    assert sw["rule_C_text_only_conjunctive_k2_sum6"]["f1"] < sw["rule_A_legacy_sum_ge_5"]["f1"]
    assert sw["rule_F_receipt_coupled_k2_sum_plus_disk_ge_6"]["fdr"] < sw["rule_A_legacy_sum_ge_5"]["fdr"]
    assert sw["rule_F_receipt_coupled_k2_sum_plus_disk_ge_6"]["f1"] > sw["rule_A_legacy_sum_ge_5"]["f1"]
    assert sw["rule_F_receipt_coupled_k2_sum_plus_disk_ge_6"]["kappa_vs_gold"] > (
        sw["rule_A_legacy_sum_ge_5"]["kappa_vs_gold"] + 0.15
    )
    assert sw["rule_D_strict_k2_sum6_clean_disk"]["fdr"] == 0.0


def test_06_source_files_contain_zero_chr36() -> None:
    root = Path(__file__).resolve().parents[1]
    for rel in ("tools/k4_vendi_dissent_kappa_calibrator.py", "tests/test_k4_vendi_dissent_kappa_calibrator.py"):
        txt = (root / rel).read_text(encoding="utf-8")
        assert chr(36) not in txt
