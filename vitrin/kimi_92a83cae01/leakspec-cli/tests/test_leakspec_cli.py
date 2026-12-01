"""Comprehensive pytest suite for leakspec-cli (IS-KONU4-LEAKSPEC-CLI-AST-TEMPORAL-20261201)."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from leakspec_cli import (
    EXIT_CLEAN,
    EXIT_INPUT_ERROR,
    EXIT_LEAK,
    IS_ID,
    InputValidationError,
    audit_all,
    guard_row_index,
    safe_row_at,
)

PROJECT_ROOT = Path(__file__).resolve().parents[1]
RUNNER_SCRIPT = PROJECT_ROOT / "src" / "leakspec_runner.py"
EXAMPLES_DIR = PROJECT_ROOT / "examples"


def _run_cli(args: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(RUNNER_SCRIPT), *args],
        cwd=str(PROJECT_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )


def test_clean_cli_invocation_returns_zero(tmp_path: Path) -> None:
    """1. Clean dataset + clean pipeline yields exit_code=0 and status=CLEAN."""
    out_json = tmp_path / "clean_report.json"
    proc = _run_cli(
        [
            "audit",
            "--dataset",
            "examples/clean_dataset.json",
            "--pipeline",
            "examples/clean_pipeline.py",
            "--embargo-sec",
            "3600",
            "--output",
            str(out_json),
        ]
    )
    assert proc.returncode == EXIT_CLEAN
    assert proc.stderr == ""
    payload = json.loads(out_json.read_text(encoding="utf-8"))
    assert payload["is_id"] == IS_ID
    assert payload["status"] == "CLEAN"
    assert payload["exit_code"] == 0
    assert payload["finding_count"] == 0
    assert payload["violated_rules"] == []


def test_leaky_cli_catches_all_four_rules(tmp_path: Path) -> None:
    """2. Leaky dataset + leaky pipeline catches LS-SPLIT-001, LS-TIME-001, LS-TARGET-001, and LS-AST-001."""
    out_json = tmp_path / "leaky_report.json"
    proc = _run_cli(
        [
            "audit",
            "--dataset",
            "examples/leaky_dataset.json",
            "--pipeline",
            "examples/leaky_pipeline.py",
            "--embargo-sec",
            "3600",
            "--output",
            str(out_json),
        ]
    )
    assert proc.returncode == EXIT_LEAK
    payload = json.loads(out_json.read_text(encoding="utf-8"))
    assert payload["status"] == "LEAK_DETECTED"
    assert payload["exit_code"] == 2
    expected_rules = ["LS-AST-001", "LS-SPLIT-001", "LS-TARGET-001", "LS-TIME-001"]
    assert payload["violated_rules"] == expected_rules
    for rule_code in expected_rules:
        assert rule_code in proc.stderr


def test_rule_ls_split_001_simhash_near_duplicate_isolated(tmp_path: Path) -> None:
    """3. LS-SPLIT-001 catches 64-bit SimHash near-duplicates even when record IDs are disjoint."""
    dataset = {
        "train": [
            {
                "id": "tr-1",
                "timestamp": 1000,
                "f1": 100.0001,
                "f2": 42,
                "f3": "segment_alpha",
                "f4": 0.75,
                "f5": "channel_web",
                "target": 0,
            },
            {
                "id": "tr-2",
                "timestamp": 1100,
                "f1": 920.5,
                "f2": 3,
                "f3": "segment_omega",
                "f4": 0.12,
                "f5": "channel_pos",
                "target": 1,
            },
        ],
        "test": [
            {
                "id": "te-99",
                "timestamp": 5000,
                "f1": 100.0003,
                "f2": 42,
                "f3": "segment_alpha",
                "f4": 0.75,
                "f5": "channel_web",
                "target": 1,
            },
            {
                "id": "te-100",
                "timestamp": 5200,
                "f1": 450.0,
                "f2": 19,
                "f3": "segment_delta",
                "f4": 0.55,
                "f5": "channel_api",
                "target": 0,
            },
        ],
    }
    ds_file = tmp_path / "simhash_only.json"
    ds_file.write_text(json.dumps(dataset), encoding="utf-8")
    report = audit_all(ds_file, embargo_sec=3600)
    assert report.exit_code == EXIT_LEAK
    assert report.violated_rules == ["LS-SPLIT-001"]
    assert any(f.details.get("kind") == "simhash_near_duplicate" for f in report.findings)


def test_rule_ls_time_001_embargo_and_negative_bool_index_guard(tmp_path: Path) -> None:
    """4. LS-TIME-001 enforces embargo gap and explicitly blocks negative and bool indices."""
    with pytest.raises(ValueError, match="Boolean"):
        guard_row_index(True, 3)
    with pytest.raises(ValueError, match="Boolean"):
        guard_row_index(False, 3)
    with pytest.raises(IndexError):
        safe_row_at([{"id": "a"}], -1)
    with pytest.raises(InputValidationError):
        audit_all(EXAMPLES_DIR / "clean_dataset.json", embargo_sec=True)  # type: ignore[arg-type]

    proc = _run_cli(
        [
            "audit",
            "--dataset",
            "examples/clean_dataset.json",
            "--embargo-sec",
            "999999",
        ]
    )
    assert proc.returncode == EXIT_LEAK
    payload = json.loads(proc.stdout)
    assert payload["violated_rules"] == ["LS-TIME-001"]
    assert payload["findings"][0]["details"]["kind"] == "embargo_violation"


def test_rule_ls_target_001_linear_and_label_leakage(tmp_path: Path) -> None:
    """5. LS-TARGET-001 catches linear scaled target copies and categorical target bijections."""
    dataset = {
        "train": [
            {"id": "a1", "timestamp": 100, "scaled_leak": 15.0, "label_leak": "BAD", "noise": 3.1, "target": 1},
            {"id": "a2", "timestamp": 200, "scaled_leak": 5.0, "label_leak": "OK", "noise": 8.4, "target": 0},
            {"id": "a3", "timestamp": 300, "scaled_leak": 15.0, "label_leak": "BAD", "noise": 1.2, "target": 1},
        ],
        "test": [
            {"id": "b1", "timestamp": 900, "scaled_leak": 5.0, "label_leak": "OK", "noise": 4.9, "target": 0},
            {"id": "b2", "timestamp": 950, "scaled_leak": 15.0, "label_leak": "BAD", "noise": 9.7, "target": 1},
        ],
    }
    ds_file = tmp_path / "target_leak.json"
    ds_file.write_text(json.dumps(dataset), encoding="utf-8")
    report = audit_all(ds_file, embargo_sec=100)
    assert report.exit_code == EXIT_LEAK
    assert report.violated_rules == ["LS-TARGET-001"]
    leaked_cols = {f.details["feature"] for f in report.findings}
    assert leaked_cols == {"scaled_leak", "label_leak"}


def test_rule_ls_ast_001_pre_split_and_test_fit_variants(tmp_path: Path) -> None:
    """6. LS-AST-001 detects module-level pre-split fit, post-split full-data fit, and test-split fit."""
    bad_pipeline = tmp_path / "bad_pipeline.py"
    bad_pipeline.write_text(
        "\n".join(
            [
                "X_norm = imputer.fit_transform(X)",
                "X_train, X_test, y_train, y_test = train_test_split(X, y)",
                "encoder.fit(X)",
                "scaler.fit_transform(X_test)",
            ]
        )
        + "\n",
        encoding="utf-8",
    )
    report = audit_all(EXAMPLES_DIR / "clean_dataset.json", pipeline_path=bad_pipeline, embargo_sec=60)
    assert report.exit_code == EXIT_LEAK
    assert report.violated_rules == ["LS-AST-001"]
    kinds = {f.details["kind"] for f in report.findings}
    assert kinds == {"fit_before_train_test_split", "fit_on_unsplit_dataset", "fit_on_test_split"}


def test_missing_file_corrupt_json_and_bad_schema_return_exit_3(tmp_path: Path) -> None:
    """7. Missing file, malformed JSON, and invalid schema return exit_code=3 without raw traceback."""
    missing_proc = _run_cli(["audit", "--dataset", str(tmp_path / "missing.json")])
    assert missing_proc.returncode == EXIT_INPUT_ERROR
    assert "INPUT_ERROR" in missing_proc.stderr
    assert "Traceback" not in missing_proc.stderr

    corrupt_file = tmp_path / "corrupt.json"
    corrupt_file.write_text("{invalid json", encoding="utf-8")
    corrupt_proc = _run_cli(["audit", "--dataset", str(corrupt_file)])
    assert corrupt_proc.returncode == EXIT_INPUT_ERROR
    assert "Malformed JSON" in corrupt_proc.stderr
    assert "Traceback" not in corrupt_proc.stderr

    bad_schema_file = tmp_path / "bad_schema.json"
    bad_schema_file.write_text(json.dumps({"train": []}), encoding="utf-8")
    schema_proc = _run_cli(["audit", "--dataset", str(bad_schema_file)])
    assert schema_proc.returncode == EXIT_INPUT_ERROR
    assert "INPUT_ERROR" in schema_proc.stderr
    assert "Traceback" not in schema_proc.stderr


def test_sarif_v2_1_0_output_validation(tmp_path: Path) -> None:
    """8. --sarif-out writes a valid SARIF v2.1.0 log containing all rule definitions and results."""
    sarif_file = tmp_path / "audit.sarif.json"
    proc = _run_cli(
        [
            "audit",
            "--dataset",
            "examples/leaky_dataset.json",
            "--pipeline",
            "examples/leaky_pipeline.py",
            "--embargo-sec",
            "3600",
            "--sarif-out",
            str(sarif_file),
        ]
    )
    assert proc.returncode == EXIT_LEAK
    sarif_text = sarif_file.read_text(encoding="utf-8")
    assert sarif_text.count(chr(36)) == 0
    sarif = json.loads(sarif_text)
    assert sarif["version"] == "2.1.0"
    assert len(sarif["runs"]) == 1
    run = sarif["runs"][0]
    assert run["tool"]["driver"]["name"] == "leakspec-cli"
    rule_ids = [r["id"] for r in run["tool"]["driver"]["rules"]]
    assert rule_ids == ["LS-AST-001", "LS-SPLIT-001", "LS-TARGET-001", "LS-TIME-001"]
    result_rule_ids = {res["ruleId"] for res in run["results"]}
    assert result_rule_ids == {"LS-AST-001", "LS-SPLIT-001", "LS-TARGET-001", "LS-TIME-001"}


def test_zero_dollar_character_across_entire_repository() -> None:
    """9. Every tracked text file inside leakspec-cli/ must contain zero chr(36) characters."""
    forbidden = chr(36)
    checked_files = 0
    offenders: list[str] = []
    for path in sorted(PROJECT_ROOT.rglob("*")):
        if not path.is_file():
            continue
        if "__pycache__" in path.parts or ".pytest_cache" in path.parts:
            continue
        text = path.read_text(encoding="utf-8")
        checked_files += 1
        if forbidden in text:
            offenders.append(str(path.relative_to(PROJECT_ROOT)))
    assert checked_files >= 10
    assert offenders == [], f"Forbidden chr(36) detected in files: {offenders}"
