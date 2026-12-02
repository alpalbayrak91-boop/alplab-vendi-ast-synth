# SPDX-License-Identifier: MIT
"""v7.3.0 Five-Surface SemVer Monotonicity & Release-Asset Manifest Parity Auditor.

Closes the three-way version drift observed after PR #13 (v7.3.0, commit 28d3214d64e0):
1. Unifies all five repository version surfaces (`pyproject.toml`, `__init__.py`,
   `CITATION.cff`, `.zenodo.json`, and `README.md` top header) to `7.3.0`.
2. Verifies semantic-version monotonicity (`semver >= (7, 1, 0)`) so downstream minor
   releases never break legacy release-hygiene gates that previously hardcoded `== 7.1.0`.
3. Verifies byte-exact SHA-256 parity between the nine tracked release artifacts inside the
   repository tree and the canonical digests published on GitHub Release `v7.3.0`.
4. Enforces zero ASCII-36 bytes and zero grant/application identifiers across release metadata.
"""

from __future__ import annotations

import ast
import hashlib
import json
import pathlib
import tomllib
from typing import Any, Dict, List, Tuple

SemVerTuple = Tuple[int, int, int]

MINIMUM_V710_SEMVER: SemVerTuple = (7, 1, 0)
TARGET_V730_SEMVER: SemVerTuple = (7, 3, 0)

CANONICAL_V730_RELEASE_ASSETS: Tuple[Tuple[str, str, int], ...] = (
    (
        "upstream_pr_mathlib_fc/0001-feat-GroupTheory-TorsionInvolution.patch",
        "e3e6ac4d60b6390235b4a27f642ca17cde1109395b62c8b91fe5a5579397fc57",
        10570,
    ),
    (
        "upstream_pr_extraction_gym/0001-feat-tw4-dp-coupled-dag-v7-0-0.patch",
        "77662567732b8fdc15c3c2245a39feb97073db3b14261ac0f759ecc387000d87",
        113218,
    ),
    (
        "upstream_pr_mathlib_fc/0002-feat-GroupTheory-TwoPrimaryTorsionExponentAndKlein4.patch",
        "5abe7ba97f2d879aa93620bd1560fb05e27f08e0981d40e29014dbe370271247",
        12548,
    ),
    (
        "upstream_pr_mathlib_fc/OEIS_A396769_CONSISTENCY_BRIDGE_COMMENT.txt",
        "ef81dd94ad263b5439396488a4f46cd4e083c7adc8a8375e5495a19d023bf0d6",
        678,
    ),
    (
        "upstream_pr_mathlib_fc/OEIS_KRFC9162_SUBMISSION_DRAFT.txt",
        "40f2c1104952d3b138f8e6ac16c163a5ce22e7ccceea137746540e97d95a43a1",
        3524,
    ),
    (
        "upstream_pr_mathlib_fc/b_krfc9162_1_to_10000.txt",
        "dd603259e784eb6465a5e7072847d475545cf204c614aacf6ca23bf3dde29d20",
        110083,
    ),
    (
        "upstream_pr_extraction_gym/box_filter_4_zero_gap_1635_certificate.json",
        "435fab1a5f906684dbdd1d2f07dd3191097f0a2a318f8833aa6edcf2098428a3",
        8904,
    ),
    (
        "upstream_pr_extraction_gym/rover_tw4_dp_v710_10of10_optimal_receipt.json",
        "b136962ce1d518adf1658a0f54217d97e2075654a1dc84fb1f41e9008a0e9610",
        4901,
    ),
    (
        "vitrin/webcrypto_ed25519_merkle_1000iter_v71_receipt.json",
        "0754652fceed9e2d1db538fd3fde6eb0c72f18514c863a355d25902e6fa63407",
        5656,
    ),
)


def parse_strict_semver(raw: str) -> SemVerTuple:
    """Parse a canonical `MAJOR.MINOR.PATCH` string with non-negative integer components."""
    cleaned = raw.strip()
    if cleaned.startswith("v"):
        cleaned = cleaned[1:]
    parts = cleaned.split(".")
    if len(parts) != 3 or not all(p.isdigit() for p in parts):
        raise ValueError(f"Invalid strict SemVer string: {raw!r}")
    for part in parts:
        if len(part) > 1 and part.startswith("0"):
            raise ValueError(f"Leading zero forbidden in SemVer component: {raw!r}")
    return (int(parts[0]), int(parts[1]), int(parts[2]))


def semver_le(lhs: SemVerTuple, rhs: SemVerTuple) -> bool:
    """Lexicographic total order `lhs <= rhs` on `(major, minor, patch)` triples."""
    return lhs <= rhs


def _extract_init_dunder_version(init_path: pathlib.Path) -> str:
    """Extract `__version__` string literal from `__init__.py` purely via `ast.parse`."""
    tree = ast.parse(init_path.read_text(encoding="utf-8"), filename=str(init_path))
    for node in tree.body:
        if isinstance(node, ast.Assign):
            for target in node.targets:
                if isinstance(target, ast.Name) and target.id == "__version__":
                    if isinstance(node.value, ast.Constant) and isinstance(node.value.value, str):
                        return node.value.value
    raise ValueError(f"__version__ string constant missing in {init_path}")


def _extract_citation_cff_version(citation_path: pathlib.Path) -> str:
    """Extract top-level `version:` field from `CITATION.cff` without external YAML deps."""
    for line in citation_path.read_text(encoding="utf-8").splitlines():
        stripped = line.strip()
        if stripped.startswith("version:"):
            val = stripped.split(":", 1)[1].strip().strip('"').strip("'")
            if val:
                return val
    raise ValueError(f"version field missing in {citation_path}")


def _extract_readme_header_version(readme_path: pathlib.Path) -> str:
    """Extract `X.Y.Z` from `# alplab-vendi-ast-synth (vX.Y.Z)` on the first header line."""
    prefix = "# alplab-vendi-ast-synth (v"
    for line in readme_path.read_text(encoding="utf-8").splitlines():
        if line.startswith(prefix) and line.endswith(")"):
            return line[len(prefix) : -1]
    raise ValueError(f"Canonical release header missing in {readme_path}")


def extract_five_version_surfaces(repo_root: pathlib.Path) -> Dict[str, str]:
    """Read all five version-bearing surfaces from `repo_root`."""
    pyproj_data = tomllib.loads((repo_root / "pyproject.toml").read_text(encoding="utf-8"))
    pyproj_ver = str(pyproj_data.get("project", {}).get("version", ""))
    init_ver = _extract_init_dunder_version(
        repo_root / "src" / "alplab_vendi_ast_synth" / "__init__.py"
    )
    citation_ver = _extract_citation_cff_version(repo_root / "CITATION.cff")
    zenodo_data = json.loads((repo_root / ".zenodo.json").read_text(encoding="utf-8"))
    zenodo_ver = str(zenodo_data.get("version", ""))
    readme_ver = _extract_readme_header_version(repo_root / "README.md")
    return {
        "pyproject_toml": pyproj_ver,
        "package_init": init_ver,
        "citation_cff": citation_ver,
        "zenodo_json": zenodo_ver,
        "readme_header": readme_ver,
    }


def verify_v730_release_assets(repo_root: pathlib.Path) -> Dict[str, Any]:
    """Verify SHA-256 and byte length of all nine tracked v7.3.0 release assets."""
    verified: List[Dict[str, Any]] = []
    manifest_lines: List[str] = []
    for rel_path, expected_sha256, expected_size in CANONICAL_V730_RELEASE_ASSETS:
        full_path = repo_root / rel_path
        if not full_path.is_file():
            raise FileNotFoundError(f"Missing release asset in repository tree: {rel_path}")
        raw = full_path.read_bytes()
        if raw.count(36) > 0:
            raise ValueError(f"ASCII-36 violation inside release asset: {rel_path}")
        actual_size = len(raw)
        actual_sha256 = hashlib.sha256(raw).hexdigest()
        if actual_size != expected_size:
            raise ValueError(
                f"Byte size mismatch on {rel_path}: expected {expected_size}, got {actual_size}"
            )
        if actual_sha256 != expected_sha256:
            raise ValueError(
                f"SHA-256 mismatch on {rel_path}: expected {expected_sha256}, got {actual_sha256}"
            )
        basename = full_path.name
        manifest_lines.append(f"{actual_sha256}  {basename}")
        verified.append(
            {
                "rel_path": rel_path,
                "asset_name": basename,
                "size_bytes": actual_size,
                "sha256": actual_sha256,
            }
        )
    manifest_lines_sorted = sorted(manifest_lines, key=lambda ln: ln.split("  ", 1)[1])
    manifest_blob = ("\n".join(manifest_lines_sorted) + "\n").encode("utf-8")
    return {
        "asset_count": len(verified),
        "total_bytes": sum(item["size_bytes"] for item in verified),
        "manifest_sha256": hashlib.sha256(manifest_blob).hexdigest(),
        "assets": verified,
    }


def audit_v730_semver_and_release_manifest(repo_root: pathlib.Path) -> Dict[str, Any]:
    """Run full five-surface SemVer parity, monotonicity, hygiene, and asset-manifest audit."""
    surfaces = extract_five_version_surfaces(repo_root)
    parsed: Dict[str, SemVerTuple] = {
        key: parse_strict_semver(val) for key, val in surfaces.items()
    }
    unique_tuples = set(parsed.values())
    if len(unique_tuples) != 1:
        raise ValueError(f"Five-surface SemVer drift detected: {surfaces}")
    unified_tuple = next(iter(unique_tuples))
    if not semver_le(TARGET_V730_SEMVER, unified_tuple):
        raise ValueError(f"Unified SemVer {unified_tuple} is below target {TARGET_V730_SEMVER}")
    if not semver_le(MINIMUM_V710_SEMVER, unified_tuple):
        raise ValueError(f"Unified SemVer {unified_tuple} violates v7.1.0 monotone floor")

    for rel in ("pyproject.toml", "CITATION.cff", ".zenodo.json", "README.md"):
        raw_bytes = (repo_root / rel).read_bytes()
        if raw_bytes.count(36) > 0:
            raise ValueError(f"ASCII-36 violation in {rel}")
        text = raw_bytes.decode("utf-8")
        if "AWS-OSS-NOV30-2026" in text:
            raise ValueError(f"Grant identifier leak in {rel}")

    asset_summary = verify_v730_release_assets(repo_root)
    canonical_version = f"{unified_tuple[0]}.{unified_tuple[1]}.{unified_tuple[2]}"
    return {
        "canonical_version": canonical_version,
        "semver_tuple": list(unified_tuple),
        "five_surface_parity": True,
        "v600_three_surface_parity": (
            surfaces["pyproject_toml"] == surfaces["citation_cff"] == surfaces["zenodo_json"]
        ),
        "monotone_above_v710": semver_le(MINIMUM_V710_SEMVER, unified_tuple),
        "surfaces": surfaces,
        "release_assets": asset_summary,
    }


if __name__ == "__main__":
    root = pathlib.Path(__file__).resolve().parents[2]
    print(json.dumps(audit_v730_semver_and_release_manifest(root), indent=2, sort_keys=True))
