# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Pytest suite for Extraction-Gym v6.8.0 Zero-Alloc CSR + Base-Residual 1-Opt & PR #48 D1..D7."""
from __future__ import annotations

import pathlib
import random
import sys

_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(_ROOT) not in sys.path:
    sys.path.insert(0, str(_ROOT))

from vitrin.extraction_gym_v680_csr_qvs_verifier import (
    LEAN_V680_PATH,
    PR48_PATCH_PATH,
    V680_RECEIPT_PATH,
    compute_v680_8op_vendi_portfolio,
    exgym_csr_qvs_v680_gate_bps,
    run_v680_full_verification,
    verify_pr48_d6_d7_counterexamples,
)


def test_pure_ast_6ring_gate_zero_call_and_spoof_safety() -> None:
    assert exgym_csr_qvs_v680_gate_bps.__code__.co_names == ()
    for bad in (True, False, 80.0, "80", None, [80], (80,)):
        assert exgym_csr_qvs_v680_gate_bps(bad, 80, 80, 80, 80, 80) == -34400  # type: ignore[arg-type]
        assert exgym_csr_qvs_v680_gate_bps(80, 80, 80, 80, 80, bad) == -34400  # type: ignore[arg-type]
    assert exgym_csr_qvs_v680_gate_bps(-1, 80, 80, 80, 80, 80) == -32400
    assert exgym_csr_qvs_v680_gate_bps(101, 80, 80, 80, 80, 80) == -32400
    assert exgym_csr_qvs_v680_gate_bps(59, 100, 100, 100, 100, 100) == -28400
    assert exgym_csr_qvs_v680_gate_bps(60, 60, 60, 60, 60, 60) == 6000
    assert exgym_csr_qvs_v680_gate_bps(80, 80, 80, 80, 80, 80) == 34800
    assert exgym_csr_qvs_v680_gate_bps(100, 100, 100, 100, 100, 100) == 73200


def test_pure_ast_6ring_gate_supermodularity_and_monotonicity() -> None:
    rng = random.Random(20261129)
    for _ in range(500):
        pts = [rng.randint(60, 99) for _ in range(6)]
        base = exgym_csr_qvs_v680_gate_bps(*pts)
        for idx in range(6):
            nxt_idx = (idx + 1) % 6
            p_i = list(pts)
            p_i[idx] += 1
            p_j = list(pts)
            p_j[nxt_idx] += 1
            p_ij = list(pts)
            p_ij[idx] += 1
            p_ij[nxt_idx] += 1
            assert exgym_csr_qvs_v680_gate_bps(*p_i) - base >= 200
            hess = (
                exgym_csr_qvs_v680_gate_bps(*p_ij)
                - exgym_csr_qvs_v680_gate_bps(*p_i)
                - exgym_csr_qvs_v680_gate_bps(*p_j)
                + base
            )
            assert hess == 2


def test_pr48_d6_and_d7_counterexamples_and_lex_pbt() -> None:
    res = verify_pr48_d6_d7_counterexamples(trials=2000)
    assert res["d7a_eps_3cycle_reproduced"] is True
    assert res["d6_empty_class_bsearch_collision_reproduced"] is True
    assert res["v680_lex_transitivity_violations"] == 0


def test_v680_8op_vendi_portfolio_diversity() -> None:
    v = compute_v680_8op_vendi_portfolio()
    assert v["operator_count"] == 8
    assert v["vs1"] >= 6.0
    assert v["vs2"] >= 5.0
    assert v["max_offdiag_cosine"] < 0.85
    assert v["meets_konu4_vendi_3_0"] is True


def test_v680_end_to_end_parity_receipt_and_kural3() -> None:
    rep = run_v680_full_verification()
    assert rep["real13_v2_vs_v3_total_delta_micro"] == 0
    assert rep["real13_fast_o1_pruned_or_exact"] >= 70
    assert rep["real13_fast_o1_pruned_or_exact"] >= 2 * rep["real13_incremental_dfs_calls"]
    assert rep["rustc_16dataset_zero_regressions"] is True
    assert rep["speedups_vs_v670"]["diospyros/rkt_root_26.json"]["speedup_x"] >= 25.0
    assert rep["speedups_vs_v670"]["set_covering/chess.json"]["speedup_x"] >= 8.0
    assert rep["speedups_vs_v670"]["tensat/resnet50.json"]["speedup_x"] >= 5.5
    for p in (V680_RECEIPT_PATH, PR48_PATCH_PATH, LEAN_V680_PATH):
        assert p.read_bytes().count(36) == 0
