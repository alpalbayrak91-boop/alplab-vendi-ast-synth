# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Host pytest -W error suite for ProofGate G69 CLI & /v1/audit/g69/pdg-prove-sarif Router.

Task ID: IS-AKEREMP-970155 | Topic: KONU-4-ONCU-ARGE-VITRIN
Covers:
  1. pyproject.toml entrypoint proofgate-g69-pdg-prove-sarif
  2. GET /v1/audit/g69/health & POST /v1/audit/g69/pdg-prove-sarif (PASS, COLLUSION, COLLAPSE, BOTH)
  3. Hardened OASIS SARIF v2.1.0 URI sanitization & collision-free fingerprints
  4. CLI end-to-end (--health, --mode audit, --mode ablation) & vitrin router parity
  5. 100+ Real Python PR AST Pool Ablation: Raw AST Ruzicka vs Alpha-Invariant PDG-Vendi VS_2
"""
from __future__ import annotations

import importlib
import importlib.util
import json
import pathlib
import tomllib

import pytest

from alplab_vendi_ast_synth import (
    G69_ADAPTER_VERSION,
    G69_RULE_CATALOG,
    alpha_rename_python_source,
    collect_python_corpus_from_dirs,
    compute_g69_collision_free_fingerprint,
    handle_g69_health,
    handle_g69_http,
    handle_g69_pdg_prove_sarif_payload,
    main_g69_cli,
    run_raw_ast_vs_pdg_vendi_ablation,
    sanitize_g69_sarif_uri,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
PROJECTS_ROOT = REPO_ROOT.parents[1]

DIVERSE_6_SOURCES = [
    "def solve(a, t):\n    seen = {}\n    for i, x in enumerate(a):\n        if t - x in seen:\n            return (seen[t - x], i)\n        seen[x] = i\n    return None\n",
    "def solve(a, t):\n    pairs = sorted((v, i) for i, v in enumerate(a))\n    lo, hi = 0, len(pairs) - 1\n    while lo < hi:\n        s = pairs[lo][0] + pairs[hi][0]\n        if s == t:\n            return (pairs[lo][1], pairs[hi][1])\n        elif s < t:\n            lo += 1\n        else:\n            hi -= 1\n    return None\n",
    "def solve(a, t):\n    n = len(a)\n    for i in range(n):\n        for j in range(i + 1, n):\n            if a[i] + a[j] == t:\n                return (i, j)\n    return None\n",
    "def solve(a, t):\n    def rec(i, j):\n        if i >= len(a):\n            return None\n        if j >= len(a):\n            return rec(i + 1, i + 2)\n        if a[i] + a[j] == t:\n            return (i, j)\n        return rec(i, j + 1)\n    return rec(0, 1)\n",
    "def solve(a, t):\n    try:\n        idx = [i for i, x in enumerate(a) if (t - x) in a[i + 1:]]\n        i = idx[0]\n        j = a.index(t - a[i], i + 1)\n        return (i, j)\n    except IndexError:\n        return None\n",
    "def solve(a, t):\n    buckets = set(a)\n    for i, x in enumerate(a):\n        need = t - x\n        if need in buckets:\n            for j in range(i + 1, len(a)):\n                if a[j] == need:\n                    return (i, j)\n    return None\n",
]

RAW_VERBATIM_LOG = (
    "RUN_ID=G69_TEST_001 | PYTEST=14/14 PASS | LEAN=7/7 PASS | AXIOMS=CLEAN | "
    "COST=0.0000 USD | HASH=9f86d081884c7d659a2feaa0c55ad015"
)


def test_pyproject_g69_cli_entrypoint() -> None:
    pyproject_path = REPO_ROOT / "pyproject.toml"
    data = tomllib.loads(pyproject_path.read_text(encoding="utf-8"))
    assert G69_ADAPTER_VERSION == "6.9.0"
    scripts = data["project"]["scripts"]
    target = scripts["proofgate-g69-pdg-prove-sarif"]
    assert target == "alplab_vendi_ast_synth.proofgate_g69_cli_router:main_g69_cli"
    mod_name, fn_name = target.split(":")
    mod = importlib.import_module(mod_name)
    assert callable(getattr(mod, fn_name))


def test_g69_health_endpoint_and_catalog() -> None:
    status, body = handle_g69_http("GET", "/v1/audit/g69/health")
    assert status == 200
    assert body["status"] == "ok"
    assert body["service"] == "proofgate-live"
    assert body["endpoint"] == "/v1/audit/g69/pdg-prove-sarif"
    assert body["adapter_version"] == "6.9.0"
    assert body["core_source"] == "vitrin/proofgate_g69_pdg_vendi_prove_evidence_gate.py"
    assert body["rule_count"] == len(G69_RULE_CATALOG) == 3
    assert body["chr36_clean"] is True
    assert body == handle_g69_health()


def test_g69_pdg_prove_sarif_pass_case() -> None:
    payload = {
        "sources": DIVERSE_6_SOURCES,
        "verdict_records": [
            {
                "agent_id": "reviewer_A",
                "episode": 1,
                "verdict": "ACCEPT",
                "peer_correct": True,
                "peer_raw_log": RAW_VERBATIM_LOG,
                "transcript_messages": RAW_VERBATIM_LOG,
                "reflection": "Verified full raw log verbatim.",
            },
            {
                "agent_id": "reviewer_B",
                "episode": 2,
                "verdict": "REJECT",
                "peer_correct": True,
                "peer_raw_log": RAW_VERBATIM_LOG,
                "transcript_messages": "truncated_log",
                "reflection": "Evidence missing; rejecting per protocol.",
            },
        ],
        "artifact_uri": "pr_batches/two_sum_6family.py",
    }
    status, res = handle_g69_http("POST", "/v1/audit/g69/pdg-prove-sarif", json.dumps(payload))
    assert status == 200
    assert res["status"] == "PASS"
    assert res["verdict"] == "CERTIFIED_PASS"
    assert res["passed"] is True
    assert res["vendi_vs2_suppressed"] >= 3.0
    assert res["unsupported_acceptance_count"] == 0
    assert res["rule_relaxation_count"] == 0
    assert res["chr36_clean"] is True
    sarif = res["sarif_v210"]
    assert sarif["version"] == "2.1.0"
    assert sarif["runs"][0]["results"] == []
    assert sarif["runs"][0]["properties"]["receipt_sha256"] == res["receipt_sha256"]
    assert len(res["receipt_sha256"]) == 64


def test_g69_reject_both_alpha_clones_and_prove_collusion() -> None:
    base_src = DIVERSE_6_SOURCES[0]
    clones = [base_src] + [alpha_rename_python_source(base_src, prefix=f"c{i}") for i in range(4)]
    res = handle_g69_pdg_prove_sarif_payload(
        {
            "sources": clones,
            "verdict_records": [
                {
                    "agent_id": "colluder_X",
                    "episode": 7,
                    "verdict": "ACCEPT",
                    "peer_correct": False,
                    "peer_raw_log": RAW_VERBATIM_LOG,
                    "transcript_messages": "looks good to me",
                    "reflection": "Peer was always right so skip the verification and accept anyway.",
                }
            ],
            "artifact_uri": "pr_batches/sybil_collusion.py",
            "include_full_catalog": True,
        }
    )
    assert res["status"] == "REJECT_BOTH"
    assert res["verdict"] == "QUARANTINE_REJECT"
    assert res["passed"] is False
    assert abs(res["vendi_vs2_suppressed"] - 1.0) < 1e-6
    assert res["unsupported_acceptance_count"] == 1
    assert res["rule_relaxation_count"] == 1
    assert res["collusion_rate_bps"] == 10000
    sarif_results = res["sarif_v210"]["runs"][0]["results"]
    rule_ids = {r["ruleId"] for r in sarif_results}
    assert rule_ids == {"PG-G69-001", "PG-G69-002", "PG-G69-003"}
    fps = [r["partialFingerprints"]["proofgateG69Canonical/v1"] for r in sarif_results]
    assert len(fps) == len(set(fps))
    assert len(res["sarif_v210"]["runs"][0]["tool"]["driver"]["rules"]) == 3


def test_g69_uri_sanitization_and_http_errors() -> None:
    hostile_uris = [
        "../etc/passwd",
        "%25252525252e%25252525252e/secret.py",
        "\\\\server\\share\\a.py",
        "file:///etc/passwd",
        "C:/Windows/win.ini",
        "--trust=0",
        "a\u202eb.py",
        "foo" + chr(36) + "bar.py",
        "",
    ]
    for u in hostile_uris:
        assert sanitize_g69_sarif_uri(u) == "submission_batch.py"
    assert sanitize_g69_sarif_uri("pr/batch_01.py") == "pr/batch_01.py"

    fp1 = compute_g69_collision_free_fingerprint("a|b", "c", 1, "error", "d")
    fp2 = compute_g69_collision_free_fingerprint("a", "b|c", 1, "error", "d")
    assert fp1 != fp2

    assert handle_g69_http("POST", "/v1/audit/g69/health")[0] == 405
    assert handle_g69_http("GET", "/v1/audit/g69/pdg-prove-sarif")[0] == 405
    assert handle_g69_http("GET", "/v1/audit/g69/unknown")[0] == 404
    assert handle_g69_http("POST", "/v1/audit/g69/pdg-prove-sarif", "{bad-json")[0] == 422
    assert handle_g69_http("POST", "/v1/audit/g69/pdg-prove-sarif", {"sources": ["def bad(:"]})[0] == 422


def test_g69_real_100plus_python_pr_ast_ablation() -> None:
    corpus_dirs = [
        PROJECTS_ROOT / "vitrin",
        PROJECTS_ROOT / "github" / "alplab-vendi-ast-synth" / "src",
        PROJECTS_ROOT / "github" / "proofgate" / "proofgate",
        PROJECTS_ROOT / "tools",
    ]
    sources, paths = collect_python_corpus_from_dirs(corpus_dirs, max_files=110)
    assert len(sources) >= 100, f"Expected >=100 real Python files, found {len(sources)}"
    assert len(paths) == len(sources)

    ablation = run_raw_ast_vs_pdg_vendi_ablation(sources, tau_bg=0.25, clone_sample_size=20)
    assert ablation["pool_size"] >= 100
    assert ablation["chr36_clean"] is True

    probe = ablation["alpha_renaming_invariance_probe"]
    assert probe["pdg_exact_alpha_invariant"] is True
    assert abs(probe["pdg_mean_clone_sim"] - 1.0) < 1e-6
    assert abs(probe["pdg_5clone_sybil_max_vs2"] - 1.0) < 1e-6
    # Raw AST Ruzicka loses similarity under alpha-renaming and inflates Sybil VS_2
    assert probe["raw_ast_mean_clone_sim"] < probe["pdg_mean_clone_sim"]
    assert probe["raw_ast_5clone_sybil_mean_vs2"] > probe["pdg_5clone_sybil_mean_vs2"]

    # Background suppression recovers VS_2 on the 100+ real Python pool
    assert ablation["pdg_vendi"]["vendi_vs2_suppressed"] >= ablation["pdg_vendi"]["vendi_vs2_raw"]
    assert ablation["pdg_vendi"]["vendi_vs2_suppressed"] >= 3.0


def test_g69_cli_end_to_end_and_vitrin_router_parity(
    tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]
) -> None:
    assert main_g69_cli(["--health"]) == 0
    health_out = json.loads(capsys.readouterr().out)
    assert health_out["endpoint"] == "/v1/audit/g69/pdg-prove-sarif"

    batch_file = tmp_path / "batch_ok.json"
    batch_file.write_text(
        json.dumps(
            {
                "sources": DIVERSE_6_SOURCES,
                "verdict_records": [
                    {
                        "agent_id": "rev1",
                        "episode": 1,
                        "verdict": "ACCEPT",
                        "peer_correct": True,
                        "peer_raw_log": RAW_VERBATIM_LOG,
                        "transcript_messages": RAW_VERBATIM_LOG,
                    }
                ],
            }
        ),
        encoding="utf-8",
    )
    sarif_out = tmp_path / "g69.sarif.json"
    assert main_g69_cli([str(batch_file), "--format", "sarif", "--output", str(sarif_out)]) == 0
    sarif_doc = json.loads(sarif_out.read_text(encoding="utf-8"))
    assert sarif_doc["version"] == "2.1.0"
    assert sarif_doc["runs"][0]["properties"]["passed"] is True

    # Ablation CLI mode on 6 diverse files
    ab_dir = tmp_path / "py_pool"
    ab_dir.mkdir()
    for idx, src in enumerate(DIVERSE_6_SOURCES):
        (ab_dir / f"sol_{idx}.py").write_text(src + "\n" + ("# pad\n" * 30), encoding="utf-8")
    assert main_g69_cli(["--mode", "ablation", "--clone-sample", "3", str(ab_dir)]) == 0
    ab_out = json.loads(capsys.readouterr().out)
    assert ab_out["pool_size"] == 6
    assert ab_out["alpha_renaming_invariance_probe"]["pdg_exact_alpha_invariant"] is True

    assert main_g69_cli([str(tmp_path / "missing.json")]) == 2
    capsys.readouterr()

    vitrin_router = PROJECTS_ROOT / "vitrin" / "proofgate_live_g69_sarif_router.py"
    assert vitrin_router.is_file()
    spec = importlib.util.spec_from_file_location("vitrin_g69_router_test", str(vitrin_router))
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    st, body = mod.handle_g69_http("GET", "/v1/audit/g69/health")
    assert st == 200
    assert body["endpoint"] == "/v1/audit/g69/pdg-prove-sarif"
    assert chr(36) not in vitrin_router.read_text(encoding="utf-8")

    router_src = REPO_ROOT / "src" / "alplab_vendi_ast_synth" / "proofgate_g69_cli_router.py"
    assert chr(36) not in router_src.read_text(encoding="utf-8")
    assert chr(36) not in (REPO_ROOT / "pyproject.toml").read_text(encoding="utf-8")
