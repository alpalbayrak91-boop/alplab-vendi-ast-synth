# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""Host pytest -W error suite for ProofGate G70 v6.3.1 / v7.1.0 CLI & Cloud Run Router.

Task ID: IS-AKEREMP-17DAC6 & CEVAP TRT-858E9C89 | Topic: KONU-4-ONCU-ARGE-VITRIN
"""
from __future__ import annotations

import importlib
import importlib.util
import json
import pathlib
import tomllib
from typing import Any

import pytest

from alplab_vendi_ast_synth import (
    G70_ADAPTER_VERSION,
    G70_CORE_VERSION,
    G70_RULE_CATALOG,
    __version__,
    compute_g70_collision_free_fingerprint,
    handle_g70_audit_payload,
    handle_g70_eg_payload,
    handle_g70_health,
    handle_g70_http,
    main_g70_cli,
    proofgate_g70_strict_gate_bps,
    sanitize_g70_sarif_uri,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


def test_pyproject_v631_and_g70_cli_entrypoints() -> None:
    pyproject_path = REPO_ROOT / "pyproject.toml"
    data = tomllib.loads(pyproject_path.read_text(encoding="utf-8"))
    assert data["project"]["version"] in ("6.3.1", "7.3.0")
    assert __version__ == data["project"]["version"]
    assert G70_ADAPTER_VERSION == "6.3.1"
    assert G70_CORE_VERSION == "7.1.0"
    scripts = data["project"]["scripts"]
    expected = {
        "proofgate-g70-eg-lev-dissent-sarif": "alplab_vendi_ast_synth.proofgate_g70_cli_router:main_g70_cli",
        "proofgate-g70-v71-scoped-sarif": "alplab_vendi_ast_synth.v631_g70_scoped_charlex_eg_vendi_sarif:main_cli_g70_v71",
        "proofgate-g70-v70-baseline-sarif": "alplab_vendi_ast_synth.v630_g70_eg_residue_lev_dissent_sarif:main_cli_g70",
        "alplab-hapbo-lexgate-ast": "alplab_vendi_ast_synth.hapbo_lexgate_ast_operator:main_hapbo_lexgate_cli",
    }
    for cli_name, target in expected.items():
        assert scripts[cli_name] == target
        mod_name, fn_name = target.split(":")
        mod = importlib.import_module(mod_name)
        assert callable(getattr(mod, fn_name))


def test_g70_health_and_v71_subroute_http() -> None:
    status, body = handle_g70_http("GET", "/v1/audit/g70/health")
    assert status == 200
    assert body["status"] == "ok"
    assert body["service"] == "proofgate-live"
    assert body["endpoint"] == "/v1/audit/g70"
    assert body["v71_endpoint"] == "/v1/audit/g70/v71"
    assert body["adapter_version"] == "6.3.1"
    assert body["core_version"] == "7.1.0"
    assert body["rule_count"] == len(G70_RULE_CATALOG) == 10
    assert body["chr36_clean"] is True

    st_v71, body_v71 = handle_g70_http("GET", "/v1/audit/g70/v71/health")
    assert st_v71 == 200
    assert body_v71["module_version"] == "7.1.0"
    assert body_v71["cli_entrypoint"] == "proofgate-g70-v71-scoped-sarif"


def test_g70_router_closes_d1_d2_d4_d6_live_on_v1_audit_g70() -> None:
    # D1: Char literal '"' must NOT mask unguarded division
    _, r_d1 = handle_g70_http(
        "POST",
        "/v1/audit/g70",
        {"lean_source": "def q : Char := '\"'\ntheorem bad (x : Nat) : x / 0 = 0 := by rfl\n"},
    )
    assert r_d1["passed"] is False
    assert any(f["rule_id"] == "G70-DIV-BY-ZERO" for f in r_d1["findings"])

    # D2: Helper positivity guard must NOT bleed across declarations
    _, r_d2 = handle_g70_http(
        "POST",
        "/v1/audit/g70",
        {"lean_source": "theorem ok (y : Nat) (hy : 0 < y) : y = y := rfl\ntheorem bad (y : Nat) : y / y = 1 := by rfl\n"},
    )
    assert r_d2["passed"] is False
    assert any(f["rule_id"] == "G70-DIV-BY-ZERO" and f.get("declaration") == "bad" for f in r_d2["findings"])

    # D4a: Separate declarations with disjoint bounds must have 0% FP
    _, r_d4 = handle_g70_http(
        "POST",
        "/v1/audit/g70",
        {"lean_source": "theorem ok1 (x : Nat) (h : x < 2) : x < 3 := by omega\ntheorem ok2 (x : Nat) (h : x > 5) : x > 4 := by omega\n"},
    )
    assert r_d4["passed"] is True

    # D6: Out-of-range truth_mask in /v1/audit/g70/eg must return 422
    st_d6, err_d6 = handle_g70_http(
        "POST",
        "/v1/audit/g70/eg",
        {"universe_bits": 4, "intent_mask": 0b1111, "candidates": [{"candidate_id": "c1", "model_source": "m1", "truth_mask": 0b11111}]},
    )
    assert st_d6 == 422
    assert "out of range" in err_d6["error"]


def test_g70_audit_clean_guarded_mathlib4_pass() -> None:
    clean_lean = r"""
/- Guarded Mathlib4 style theorem (0% FP check) -/
theorem clean_guarded (x y : Nat) (hxy : y <= x) (hx : 0 < x) (hf : Summable f) (hp : p != 0) :
    2 < x /\ x < 5 -> Nat.sub x y <= x := by
  have _ := tsum f
  have _ := Polynomial.natDegree p
  have _ := Real.log x
  have _ := y / x
  omega
"""
    status, res = handle_g70_http(
        "POST",
        "/v1/audit/g70",
        json.dumps({"lean_source": clean_lean, "artifact_uri": "formal/CleanGuarded.lean"}),
    )
    assert status == 200
    assert res["verdict"] == "CERTIFIED_PASS"
    assert res["passed"] is True
    assert res["findings_count"] == 0
    assert res["chr36_clean"] is True
    sarif = res["sarif_v210"]
    assert sarif["version"] == "2.1.0"
    assert sarif["runs"][0]["properties"]["receipt_sha256"] == res["receipt_sha256"]


def test_g70_audit_adversarial_spec_gaming_all_8_rules() -> None:
    bad_lean = """
theorem bad_spec (x : Nat) (h1 : 3 < x) (h2 : x < 4) : True := by
  have _a := tsum g
  have _b := Polynomial.natDegree q
  have _c := Nat.sub m n
  have _d := x / 0
  have _e := Real.log z
  have _f := #9
  trivial
"""
    status, res = handle_g70_http(
        "POST",
        "/v1/audit/g70",
        {"lean_source": bad_lean, "artifact_uri": "bad/spec.lean", "include_full_catalog": True},
    )
    assert status == 200
    assert res["verdict"] == "QUARANTINE_REJECT"
    assert res["passed"] is False
    triggered = {f["rule_id"] for f in res["findings"]}
    expected = {
        "G70-DEBRUIJN-SCOPE",
        "G70-VACUOUS-GOAL",
        "G70-JUNK-TSUM",
        "G70-POLY-ZERO",
        "G70-NAT-SUB-UNDERFLOW",
        "G70-DIV-BY-ZERO",
        "G70-LOG-NONPOS",
        "G70-INTERVAL-CONTRADICTION",
    }
    assert expected.issubset(triggered)


def test_g70_entailment_graph_endpoint_tight_and_ambiguous() -> None:
    status_amb, rep_amb = handle_g70_http(
        "POST",
        "/v1/audit/g70/eg",
        {
            "universe_bits": 4,
            "intent_mask": 0b0110,
            "candidates": [
                {"candidate_id": "s1", "model_source": "m1", "truth_mask": 0b0010},
                {"candidate_id": "n1", "model_source": "m2", "truth_mask": 0b1110},
            ],
        },
    )
    assert status_amb == 200
    assert rep_amb["is_sound_bracket"] is True
    assert rep_amb["is_tight"] is False
    assert rep_amb["ambiguity_residue_size"] == 2

    rep_tight = handle_g70_eg_payload(
        {
            "universe_bits": 4,
            "intent_mask": 0b0110,
            "candidates": [
                {"candidate_id": "s1", "model_source": "m1", "truth_mask": 0b0010},
                {"candidate_id": "s2", "model_source": "m2", "truth_mask": 0b0100},
                {"candidate_id": "n1", "model_source": "m3", "truth_mask": 0b0111},
                {"candidate_id": "n2", "model_source": "m4", "truth_mask": 0b1110},
            ],
        }
    )
    assert rep_tight["is_sound_bracket"] is True
    assert rep_tight["is_tight"] is True
    assert rep_tight["eg_tight_bps"] == 10000


def test_g70_vendi_leverage_dissent_and_fail_closed() -> None:
    k_mat = [[1.0 if i == j and i < 5 else 0.0 for j in range(6)] for i in range(6)]
    feats = [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0], [1.0, 0.01, 0.0]]
    status, res = handle_g70_http(
        "POST",
        "/v1/audit/g70/vendi",
        {"kernel_matrix": k_mat, "features": feats, "k": 3, "ridge": 1e-2},
    )
    assert status == 200
    assert res["vendi"]["active_count"] == 5
    assert abs(res["vendi"]["vs2"] - 5.0) < 1e-6
    assert res["gate_passed"] is True

    st_bad, err_bad = handle_g70_http(
        "POST",
        "/v1/audit/g70/vendi",
        {"kernel_matrix": [[1.0, 2.0], [2.0, 1.0]]},
    )
    assert st_bad == 422
    assert "Non-PSD" in err_bad["error"]


def test_g70_sarif_uri_sanitization_and_strict_int_gate() -> None:
    hostile_uris = [
        "../etc/passwd",
        "%25252525252e%25252525252e/secret.lean",
        "\\\\server\\share\\a.lean",
        "file:///etc/passwd",
        "C:/Windows/win.ini",
        "--trust=0",
        "a\u202eb.lean",
        "foo" + chr(36) + "bar.lean",
        "",
    ]
    for u in hostile_uris:
        assert sanitize_g70_sarif_uri(u) == "snippet.lean"
    assert sanitize_g70_sarif_uri("formal/ProofGateG70.lean") == "formal/ProofGateG70.lean"

    class HostileInt(int):
        def __lt__(self, other: Any) -> bool:
            raise AssertionError("dunder __lt__ must not be invoked")

    assert proofgate_g70_strict_gate_bps(True, 10000, 10000, 50000, 5000) == -30000
    assert proofgate_g70_strict_gate_bps(HostileInt(1), 10000, 10000, 50000, 5000) == -30000
    assert proofgate_g70_strict_gate_bps(1, 10001, 10000, 50000, 5000) == -29000
    assert proofgate_g70_strict_gate_bps(0, 10000, 10000, 50000, 5000) == -28000
    assert 4000 <= proofgate_g70_strict_gate_bps(1, 10000, 10000, 50000, 5000) <= 10000

    fp1 = compute_g70_collision_free_fingerprint("a|b", "c", 1, "error", "d")
    fp2 = compute_g70_collision_free_fingerprint("a", "b|c", 1, "error", "d")
    assert fp1 != fp2


def test_g70_cli_end_to_end_and_vitrin_router_parity(tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]) -> None:
    assert main_g70_cli(["--health"]) == 0
    health_out = json.loads(capsys.readouterr().out)
    assert health_out["endpoint"] == "/v1/audit/g70"
    assert health_out["core_version"] == "7.1.0"

    lean_ok = tmp_path / "ok.lean"
    lean_ok.write_text("theorem id_nat (n : Nat) : n = n := rfl\n", encoding="utf-8")
    sarif_out = tmp_path / "out.sarif.json"
    assert main_g70_cli([str(lean_ok), "--format", "sarif", "--output", str(sarif_out)]) == 0
    sarif_doc = json.loads(sarif_out.read_text(encoding="utf-8"))
    assert sarif_doc["version"] == "2.1.0"
    assert sarif_doc["runs"][0]["properties"]["passed"] is True

    vitrin_router = REPO_ROOT.parents[1] / "vitrin" / "proofgate_live_g70_sarif_router.py"
    if vitrin_router.is_file():
        spec = importlib.util.spec_from_file_location("vitrin_g70_router_test", str(vitrin_router))
        assert spec is not None and spec.loader is not None
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        st, body = mod.handle_g70_http("GET", "/v1/audit/g70/health")
        assert st == 200
        assert body["core_version"] == "7.1.0"
        st_v71, body_v71 = mod.handle_g70_http(
            "POST",
            "/v1/audit/g70/v71",
            {"artifact_uri": "formal/Clean.lean", "lean_code": "theorem ok (n : Nat) : n = n := rfl\n"},
        )
        assert st_v71 == 200 and body_v71["passed"] is True
        assert chr(36) not in vitrin_router.read_text(encoding="utf-8")
