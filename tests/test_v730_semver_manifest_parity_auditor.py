# SPDX-License-Identifier: MIT
"""Unit tests for v7.3.0 five-surface SemVer parity, monotone v7.1.0 gate, and asset manifest."""

from __future__ import annotations

import pathlib
import shutil
import subprocess
import tempfile
import tomllib
import unittest

import alplab_vendi_ast_synth as pkg_root_mod
from alplab_vendi_ast_synth.v600_auxspec_diffgate_vas_bridge import audit_v60_full_manifest_and_metadata_sync
from alplab_vendi_ast_synth.v710_release_and_upstream_pr_auditor import audit_v710_repository_release
from alplab_vendi_ast_synth.v730_semver_manifest_parity_auditor import (
    CANONICAL_V730_RELEASE_ASSETS,
    audit_v730_semver_and_release_manifest,
    parse_strict_semver,
    semver_le,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
# The package version lives in pyproject.toml; the tests follow it, so a release bump does not need edits here.
CANON = tomllib.loads((REPO_ROOT / "pyproject.toml").read_text(encoding="utf-8"))["project"]["version"]


class TestV730SemverManifestParityAuditor(unittest.TestCase):
    def test_01_five_surface_v730_parity_and_v600_closure(self) -> None:
        report = audit_v730_semver_and_release_manifest(REPO_ROOT)
        self.assertEqual(report["canonical_version"], CANON)
        self.assertEqual(report["semver_tuple"], list(parse_strict_semver(CANON)))
        self.assertTrue(report["five_surface_parity"])
        self.assertTrue(report["v600_three_surface_parity"])
        self.assertTrue(report["monotone_above_v710"])
        self.assertEqual(pkg_root_mod.__version__, CANON)
        self.assertEqual(report["release_assets"]["asset_count"], 9)
        self.assertEqual(len(CANONICAL_V730_RELEASE_ASSETS), 9)

        v600_report = audit_v60_full_manifest_and_metadata_sync(REPO_ROOT)
        self.assertTrue(v600_report["full_metadata_version_parity"])
        self.assertEqual(v600_report["chr36_violations"], 0)

    def test_02_v710_auditor_accepts_monotone_v730_and_rejects_downgrade(self) -> None:
        v710_report = audit_v710_repository_release(REPO_ROOT)
        self.assertEqual(v710_report["version"], "7.1.0")
        self.assertEqual(v710_report["package_version"], CANON)
        self.assertEqual(parse_strict_semver("v7.3.0"), (7, 3, 0))
        self.assertTrue(semver_le((7, 1, 0), (7, 3, 0)))
        self.assertFalse(semver_le((7, 3, 0), (7, 1, 0)))

    def test_03_drift_and_tamper_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = pathlib.Path(tmp)
            for rel in ("pyproject.toml", "CITATION.cff", ".zenodo.json", "README.md"):
                shutil.copy2(REPO_ROOT / rel, tmp_root / rel)
            (tmp_root / "src" / "alplab_vendi_ast_synth").mkdir(parents=True)
            shutil.copy2(
                REPO_ROOT / "src" / "alplab_vendi_ast_synth" / "__init__.py",
                tmp_root / "src" / "alplab_vendi_ast_synth" / "__init__.py",
            )
            for rel_asset, _, _ in CANONICAL_V730_RELEASE_ASSETS:
                dst = tmp_root / rel_asset
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(REPO_ROOT / rel_asset, dst)

            # Inject citation version drift -> fail closed
            cit = tmp_root / "CITATION.cff"
            orig_cit = cit.read_text(encoding="utf-8")
            cit.write_text(orig_cit.replace(f'version: "{CANON}"', 'version: "3.2.0"'), encoding="utf-8")
            with self.assertRaises(ValueError):
                audit_v730_semver_and_release_manifest(tmp_root)
            cit.write_text(orig_cit, encoding="utf-8")

            # Inject 1-byte asset tamper -> fail closed
            asset0 = tmp_root / CANONICAL_V730_RELEASE_ASSETS[0][0]
            raw0 = bytearray(asset0.read_bytes())
            raw0[0] ^= 0x01
            if raw0[0] == 36:
                raw0[0] = 37
            asset0.write_bytes(bytes(raw0))
            with self.assertRaises(ValueError):
                audit_v730_semver_and_release_manifest(tmp_root)

    def test_04_lean4_trust0_zero_axiom_proof_check(self) -> None:
        elan_v436 = pathlib.Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
        elan_bin = pathlib.Path.home() / ".elan" / "bin" / "lean"
        lean_bin = shutil.which("lean") or (str(elan_v436) if elan_v436.is_file() else str(elan_bin))
        lean_file = REPO_ROOT / "formal" / "Konu4V730SemverManifestParitySoundness.lean"
        self.assertTrue(lean_file.is_file())
        if not pathlib.Path(lean_bin).exists():
            return
        proc = subprocess.run(
            [lean_bin, "--trust=0", "-DwarningAsError=true", "-Dlinter.all=true", str(lean_file)],
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stdout + proc.stderr)
        axiom_lines = [ln for ln in proc.stdout.splitlines() if "does not depend on any axioms" in ln]
        self.assertEqual(len(axiom_lines), 12)


if __name__ == "__main__":
    unittest.main()
