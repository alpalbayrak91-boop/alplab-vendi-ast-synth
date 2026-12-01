"""KONU-4 Birlesik Manifest Dogrulayici (IS-KONU4-UNIFIED-MANIFEST-VERIFIER-20261201) Pytest Paketi."""

from __future__ import annotations

import copy
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

VERIFIER_DIR = Path(__file__).resolve().parent
if str(VERIFIER_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFIER_DIR))

from build_and_verify_manifest import (  # noqa: E402
    EXIT_OK,
    EXIT_VERIFICATION_FAILED,
    EXPECTED_MODULES,
    IS_ID,
    ManifestVerificationError,
    compute_vendi_scores,
    count_forbidden_chr36_bytes,
    guard_finite_float,
    main as verifier_main,
)

SCRIPT_PATH = VERIFIER_DIR / "build_and_verify_manifest.py"


def _discover_suite_root() -> Path:
    env_override = os.environ.get("KONU4_SUITE_ROOT")
    if env_override:
        cand = Path(env_override).resolve()
        if cand.is_dir():
            return cand
    if all((VERIFIER_DIR.parent / mod).is_dir() for mod in EXPECTED_MODULES):
        return VERIFIER_DIR.parent.resolve()
    base_parent = VERIFIER_DIR.parents[1]
    matches = sorted(base_parent.rglob("kimi_92a83cae01_suite"))
    for match in matches:
        if match.is_dir() and all((match / mod).is_dir() for mod in EXPECTED_MODULES):
            return match.resolve()
    raise FileNotFoundError("kimi_92a83cae01_suite dizini bulunamadi.")


SUITE_ROOT = _discover_suite_root()


def _run_verifier_cli(args: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-B", str(SCRIPT_PATH), *args],
        cwd=str(VERIFIER_DIR),
        capture_output=True,
        text=True,
        check=False,
    )


@pytest.fixture(scope="module")
def built_manifest_file(tmp_path_factory: pytest.TempPathFactory) -> Path:
    """Suite uzerinden gecerli bir manifest uretir ve yolunu dondurur."""
    out_dir = tmp_path_factory.mktemp("valid_manifest")
    manifest_path = out_dir / "unified_manifest.json"
    proc = _run_verifier_cli(
        [
            "--suite-root",
            str(SUITE_ROOT),
            "--manifest-out",
            str(manifest_path),
        ]
    )
    assert proc.returncode == EXIT_OK, f"Build failed: {proc.stderr}"
    assert manifest_path.is_file()
    return manifest_path


def test_01_valid_manifest_structure_and_konu4_vendi(built_manifest_file: Path) -> None:
    """Uretilen manifest benzersiz is_id, mutlak yollar, sha256 ve gecerli WL-(1,2) Vendi skorlari icerir."""
    data = json.loads(built_manifest_file.read_text(encoding="utf-8"))
    assert data["is_id"] == IS_ID
    assert data["suite_root"] == str(SUITE_ROOT.resolve())
    assert data["module_names"] == list(EXPECTED_MODULES)
    assert len(set(data["unique_module_is_ids"])) == 3
    assert data["chr36_constraint"]["total_occurrences"] == 0
    assert data["chr36_constraint"]["compliant"] is True

    vendi = data["konu4_ast_wl_vendi"]
    assert vendi["pruned_scaffold_types"] == ["Load", "Module", "Store", "arg"]
    assert vendi["nan_and_bool_guard_active"] is True
    assert 1.0 < vendi["vendi_q1"] <= 3.0
    assert 1.0 < vendi["vendi_q2"] <= 3.0

    for mod in EXPECTED_MODULES:
        stats = vendi["ast_stats"][mod]
        assert stats["remaining_scaffold_count"] == 0
        assert stats["pruned_scaffold_count"] > 0
        assert stats["retained_ast_node_count"] > 50

        mod_entry = data["modules"][mod]
        assert Path(mod_entry["module_dir"]).is_absolute()
        for key, val in mod_entry["paths"].items():
            if isinstance(val, list):
                assert len(val) >= 1
                for item in val:
                    assert Path(item).is_absolute(), f"{mod}.{key} mutlak degil: {item}"
            else:
                assert Path(val).is_absolute(), f"{mod}.{key} mutlak degil: {val}"


def test_02_verify_valid_manifest_reruns_all_checks_and_returns_zero(built_manifest_file: Path) -> None:
    """Gecerli manifest --verify-manifest ile sifirdan dogrulandiginda exit_code=0 uretir."""
    proc = _run_verifier_cli(["--verify-manifest", str(built_manifest_file)])
    assert proc.returncode == EXIT_OK, f"Verify failed: {proc.stderr}"
    payload = json.loads(proc.stdout.strip())
    assert payload["status"] == "VERIFIED"
    assert payload["is_id"] == IS_ID
    assert payload["chr36_occurrences"] == 0
    assert payload["cli_results"]["muhur"] == {
        "seal_exit_code": 0,
        "verify_exit_code": 0,
        "tamper_exit_code": 2,
    }
    assert payload["cli_results"]["tastetwin"] == {
        "run_exit_code": 0,
        "invalid_input_exit_code": 2,
    }
    assert payload["cli_results"]["leakspec-cli"] == {
        "clean_exit_code": 0,
        "leaky_exit_code": 2,
        "missing_exit_code": 3,
    }
    for mod in EXPECTED_MODULES:
        assert payload["pytest_results"][mod]["exit_code"] == 0


def test_03_tampered_artifact_sha256_returns_exit_code_two(
    built_manifest_file: Path,
    tmp_path: Path,
) -> None:
    """Manifest icindeki bir eserin sha256 ozeti tahrif edildiginde dogrulayici exit_code=2 dondurur."""
    data = json.loads(built_manifest_file.read_text(encoding="utf-8"))
    tampered = copy.deepcopy(data)

    target_file = tampered["modules"]["muhur"]["paths"]["core_ast_file"]
    orig_hash = tampered["modules"]["muhur"]["artifact_sha256"][target_file]
    flipped_hash = ("0" if orig_hash[0] != "0" else "1") + orig_hash[1:]
    tampered["modules"]["muhur"]["artifact_sha256"][target_file] = flipped_hash
    tampered["all_artifacts_sha256"][target_file] = flipped_hash

    tampered_path = tmp_path / "tampered_sha256_manifest.json"
    tampered_path.write_text(json.dumps(tampered, indent=2) + "\n", encoding="utf-8")

    proc = _run_verifier_cli(["--verify-manifest", str(tampered_path)])
    assert proc.returncode == EXIT_VERIFICATION_FAILED
    err = json.loads(proc.stderr.strip())
    assert err["exit_code"] == 2
    assert "SHA-256" in err["error"]


def test_04_missing_file_on_disk_and_missing_manifest_path_return_exit_code_two(
    built_manifest_file: Path,
    tmp_path: Path,
) -> None:
    """Eksik dosya durumunda (hem silinmis gercek kopya dosyasi hem manifestte olmayan yol) exit_code=2 doner."""
    data = json.loads(built_manifest_file.read_text(encoding="utf-8"))
    broken_ref = copy.deepcopy(data)
    missing_abs = str((tmp_path / "nonexistent_readme.md").resolve())
    broken_ref["modules"]["tastetwin"]["paths"]["readme_md"] = missing_abs
    broken_ref_path = tmp_path / "broken_path_manifest.json"
    broken_ref_path.write_text(json.dumps(broken_ref, indent=2) + "\n", encoding="utf-8")

    proc_a = _run_verifier_cli(["--verify-manifest", str(broken_ref_path)])
    assert proc_a.returncode == EXIT_VERIFICATION_FAILED

    copied_suite = tmp_path / "suite_copy"
    shutil.copytree(SUITE_ROOT, copied_suite)
    copy_manifest = tmp_path / "copy_manifest.json"
    assert verifier_main(["--suite-root", str(copied_suite), "--manifest-out", str(copy_manifest)]) == EXIT_OK

    deleted_target = copied_suite / "leakspec-cli" / "examples" / "clean_output.json"
    deleted_target.unlink()

    proc_b = _run_verifier_cli(["--verify-manifest", str(copy_manifest)])
    assert proc_b.returncode == EXIT_VERIFICATION_FAILED
    err_b = json.loads(proc_b.stderr.strip())
    assert err_b["exit_code"] == 2


def test_05_nan_and_bool_guards_and_zero_chr36_in_verifier_package() -> None:
    """NaN/bool koruyuculari hata firlatir ve manifest_verifier paketinde sifir chr(36) bulunur."""
    with pytest.raises(ManifestVerificationError):
        guard_finite_float(True, "bool_flag")
    with pytest.raises(ManifestVerificationError):
        guard_finite_float(float("nan"), "nan_val")
    with pytest.raises(ManifestVerificationError):
        guard_finite_float(float("inf"), "inf_val")
    with pytest.raises(ManifestVerificationError):
        compute_vendi_scores([[1.0, True], [True, 1.0]])
    with pytest.raises(ManifestVerificationError):
        compute_vendi_scores([[1.0, float("nan")], [0.2, 1.0]])

    py_files = sorted(VERIFIER_DIR.glob("*.py"))
    assert len(py_files) >= 2
    for py_file in py_files:
        assert count_forbidden_chr36_bytes(py_file) == 0, f"chr(36) ihlali: {py_file.name}"
