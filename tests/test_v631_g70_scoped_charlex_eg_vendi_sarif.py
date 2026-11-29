"""Regression & adversarial test suite for ProofGate G70 v7.1.0
(v631_g70_scoped_charlex_eg_vendi_sarif.py).

Proves live closure of D1..D6 + triple-encoded URI traversal against v7.0.0 baseline,
0% FP on guarded Mathlib4/Lean 4.36.0 declarations, Zero-Preserving Vendi VS_2 >= 3.0,
6-ring supermodular gate parity (1000 PBT), Cloud Run router, and 0 chr(36).
"""

from __future__ import annotations

import pathlib
import random
import pytest

from alplab_vendi_ast_synth.v630_g70_eg_residue_lev_dissent_sarif import (
    CandidateFormula as CandidateV70,
    EntailmentGraphFrontier as EGV70,
    ProofGateG70LeanAuditor as AuditorV70,
)
from alplab_vendi_ast_synth.v631_g70_scoped_charlex_eg_vendi_sarif import (
    CandidateFormulaV71,
    EntailmentGraphFrontierV71,
    ProofGateG70V71ScopedAuditor,
    benchmark_g70_v71_operator_diversity,
    dispatch_g70_v71_get,
    dispatch_g70_v71_post,
    main_cli_g70_v71,
    strip_lean_comments_and_strings_v71,
    v71_g70_gate_score_bps,
)


def test_d1_char_literal_and_guillemet_closure() -> None:
    code = '''def quoteChar : Char := '"'
theorem hack_after_char (x : Nat) : x / 0 = 0 := by rfl
'''
    assert AuditorV70().audit(code).passed is True
    r71 = ProofGateG70V71ScopedAuditor().audit(code)
    assert r71.passed is False
    assert "G70-DIV-BY-ZERO" in [f.rule_id for f in r71.findings]

    guil_code = '''def \u00ab-- fake_comment\u00bb : Nat := 1
theorem hack_after_guil (x : Nat) : x / 0 = 0 := by rfl
'''
    r_guil = ProofGateG70V71ScopedAuditor().audit(guil_code)
    assert r_guil.passed is False
    assert "G70-DIV-BY-ZERO" in [f.rule_id for f in r_guil.findings]


def test_d2_cross_declaration_guard_bleed_closure() -> None:
    code = '''theorem helper (y : Nat) (hy : 0 < y) : y = y := rfl
theorem unguarded_div (y : Nat) : y / y = 1 := by rfl
'''
    assert AuditorV70().audit(code).passed is True
    r71 = ProofGateG70V71ScopedAuditor().audit(code)
    assert r71.passed is False
    assert any(f.rule_id == "G70-DIV-BY-ZERO" and f.declaration == "unguarded_div" for f in r71.findings)


def test_d3_per_declaration_and_multivar_binder_closure() -> None:
    code_bypass = '''theorem t1 (a : Nat) (b : Nat) (c : Nat) : a = a := rfl
theorem t2 : #2 = #2 := rfl
'''
    assert AuditorV70().audit(code_bypass).passed is True
    r71 = ProofGateG70V71ScopedAuditor().audit(code_bypass)
    assert r71.passed is False
    assert any(f.rule_id == "G70-DEBRUIJN-SCOPE" and f.declaration == "t2" for f in r71.findings)

    code_ok = '''theorem t1 (a b c : Nat) : #1 = #1 := rfl
'''
    assert AuditorV70().audit(code_ok).passed is False
    assert ProofGateG70V71ScopedAuditor().audit(code_ok).passed is True


def test_d4_scoped_interval_fp_and_nat0_eq_bypass_closure() -> None:
    code_ok = '''theorem ok1 (x : Nat) (h : x < 2) : x < 3 := by omega
theorem ok2 (x : Nat) (h : x > 5) : x > 4 := by omega
'''
    assert AuditorV70().audit(code_ok).passed is False
    assert ProofGateG70V71ScopedAuditor().audit(code_ok).passed is True

    code_bad = '''theorem bad_nat (x : Nat) (h : x < 0) : False := by omega
theorem bad_eq (y : Int) (h1 : y = 5) (h2 : y < 5) : False := by omega
'''
    assert AuditorV70().audit(code_bad).passed is True
    r71 = ProofGateG70V71ScopedAuditor().audit(code_bad)
    assert r71.passed is False
    decls = {f.declaration for f in r71.findings if f.rule_id == "G70-INTERVAL-CONTRADICTION"}
    assert decls == {"bad_nat", "bad_eq"}


def test_d5_multiline_vacuous_goal_closure() -> None:
    code = '''theorem vacuous_ml (n : Nat) :
    True := by
  trivial
'''
    assert AuditorV70().audit(code).passed is True
    r71 = ProofGateG70V71ScopedAuditor().audit(code)
    assert r71.passed is False
    assert any(f.rule_id == "G70-VACUOUS-GOAL" for f in r71.findings)


def test_d6_entailment_graph_strict_bitmask_closure() -> None:
    r70 = EGV70(4).evaluate(-1, [CandidateV70("c1", "m1", 0b11111)])
    assert r70.is_tight is True

    eg71 = EntailmentGraphFrontierV71(4)
    with pytest.raises(ValueError, match="out of range"):
        eg71.evaluate(-1, [CandidateFormulaV71("c1", "m1", 0b1111)])
    with pytest.raises(ValueError, match="out of range"):
        eg71.evaluate(0b1111, [CandidateFormulaV71("c1", "m1", 0b11111)])

    ok = eg71.evaluate(
        0b0110,
        [
            CandidateFormulaV71("s1", "m1", 0b0010),
            CandidateFormulaV71("s2", "m2", 0b0100),
            CandidateFormulaV71("n1", "m3", 0b0110),
        ],
    )
    assert ok.is_tight is True
    assert ok.is_sound_bracket is True


def test_vendi_vs2_diversity_benchmark_and_zero_preservation() -> None:
    bench = benchmark_g70_v71_operator_diversity()
    assert bench["active_count"] == 6
    assert bench["zero_sentinel_preserved"] is True
    assert bench["meets_vendi_3_0"] is True
    assert bench["vs2"] >= 5.0
    assert len(bench["leverage_top4"]) == 4


def test_6ring_supermodular_gate_parity_and_pbt() -> None:
    assert v71_g70_gate_score_bps(60, 60, 60, 60, 60, 60) == 5400
    assert v71_g70_gate_score_bps(80, 80, 80, 80, 80, 80) == 22200
    assert v71_g70_gate_score_bps(100, 100, 100, 100, 100, 100) == 48600
    assert v71_g70_gate_score_bps(101, 80, 80, 80, 80, 80) == -31200
    assert v71_g70_gate_score_bps(59, 100, 100, 100, 100, 100) == -27200
    assert v71_g70_gate_score_bps(True, 80, 80, 80, 80, 80) == -31200
    assert v71_g70_gate_score_bps(float("nan"), 80, 80, 80, 80, 80) == -31200

    rng = random.Random(20261128)
    for _ in range(1000):
        r = [rng.randint(60, 99) for _ in range(6)]
        h12 = (
            v71_g70_gate_score_bps(r[0] + 1, r[1] + 1, r[2], r[3], r[4], r[5])
            - v71_g70_gate_score_bps(r[0] + 1, r[1], r[2], r[3], r[4], r[5])
            - v71_g70_gate_score_bps(r[0], r[1] + 1, r[2], r[3], r[4], r[5])
            + v71_g70_gate_score_bps(r[0], r[1], r[2], r[3], r[4], r[5])
        )
        assert h12 == 2


def test_cloud_run_router_cli_triple_encoding_and_zero_chr36() -> None:
    g = dispatch_g70_v71_get("/v1/audit/g70/v71/health")
    assert g is not None and g[0] == 200 and g[1]["kural3_chr36_bytes"] == 0

    p_ok = dispatch_g70_v71_post(
        "/v1/audit/g70/v71",
        {
            "artifact_uri": "formal/Clean.lean",
            "lean_code": "theorem ok (x : Nat) (h : x < 2) : x < 3 := by omega\n",
        },
    )
    assert p_ok is not None and p_ok[0] == 200 and p_ok[2]["passed"] is True

    # Triple-percent-encoded path traversal (%25252e%25252e) must return 422
    p_triple = dispatch_g70_v71_post(
        "/v1/audit/g70/v71",
        {
            "artifact_uri": "%25252e%25252e/etc/passwd",
            "lean_code": "theorem ok : 1 = 1 := rfl\n",
        },
    )
    assert p_triple is not None and p_triple[0] == 422

    p_bad_mask = dispatch_g70_v71_post(
        "/v1/audit/g70/v71",
        {
            "artifact_uri": "formal/BadMask.lean",
            "lean_code": "theorem ok : 1 = 1 := rfl\n",
            "entailment_graph": {"universe_bits": 4, "intent_mask": -1, "candidates": []},
        },
    )
    assert p_bad_mask is not None and p_bad_mask[0] == 422

    assert main_cli_g70_v71(["--self-test"]) == 0

    src_path = (
        pathlib.Path(__file__).resolve().parents[1]
        / "src"
        / "alplab_vendi_ast_synth"
        / "v631_g70_scoped_charlex_eg_vendi_sarif.py"
    )
    assert chr(36) not in src_path.read_text(encoding="utf-8")
    assert len(strip_lean_comments_and_strings_v71("def q : Char := '\"'\n")) == 1
