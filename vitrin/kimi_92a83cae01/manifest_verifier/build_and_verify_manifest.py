#!/usr/bin/env python3
"""KONU-4 Birlesik Manifest Uretici ve Sifirdan Dogrulayici.

Is Kimligi (is_id): IS-KONU4-UNIFIED-MANIFEST-VERIFIER-20261201

Bu betik, verilen --suite-root mutlak dizini altindaki uc tamamlanmis modulu
(muhur, tastetwin, leakspec-cli) salt-okunur inceler; benzersiz is_id degerlerini,
mutlak dizin ve dosya yollarini, sha256 ozetlerini ve cekirdek Python AST'leri
(core.py, engine.py, auditor.py) uzerinde iskele dugumleri (Load, Store, arg, Module)
budanmis WL-(1,2) Schur-Hadamard Vendi cesitlilik skorlarini (vendi_q1, vendi_q2)
hesaplar (build kipi) ve --verify-manifest kipinde tum kanitlari, pytest -v
kosularini ve gercek CLI cikis kodlarini sifirdan yeniden calistirarak dogrular.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import hmac
import json
import math
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Mapping, Sequence

IS_ID = "IS-KONU4-UNIFIED-MANIFEST-VERIFIER-20261201"
SCHEMA_VERSION = "konu4.unified_manifest.v1"
FORBIDDEN_CHAR = chr(36)
HEX64_RE = re.compile(r"\A[0-9a-f]{64}\Z")

EXIT_OK = 0
EXIT_VERIFICATION_FAILED = 2

EXPECTED_MODULES: tuple[str, ...] = ("muhur", "tastetwin", "leakspec-cli")
SCAFFOLD_AST_NODES: frozenset[str] = frozenset({"Load", "Store", "arg", "Module"})

CORE_AST_RELPATHS: dict[str, str] = {
    "muhur": "src/muhur/core.py",
    "tastetwin": "src/tastetwin/engine.py",
    "leakspec-cli": "src/leakspec_cli/auditor.py",
}

ENTRYPOINT_RELPATHS: dict[str, str] = {
    "muhur": "src/muhur_cli.py",
    "tastetwin": "src/tastetwin_cli.py",
    "leakspec-cli": "src/leakspec_runner.py",
}

CLI_MODULE_RELPATHS: dict[str, str] = {
    "muhur": "src/muhur/cli.py",
    "tastetwin": "src/tastetwin/cli.py",
    "leakspec-cli": "src/leakspec_cli/cli.py",
}

EXAMPLE_INPUT_RELPATHS: dict[str, tuple[str, ...]] = {
    "muhur": ("examples/sample_input.json",),
    "tastetwin": ("examples/sample_input.json",),
    "leakspec-cli": (
        "examples/clean_dataset.json",
        "examples/clean_pipeline.py",
        "examples/leaky_dataset.json",
        "examples/leaky_pipeline.py",
    ),
}

EXAMPLE_OUTPUT_RELPATHS: dict[str, tuple[str, ...]] = {
    "muhur": ("examples/sample_output.json",),
    "tastetwin": ("examples/sample_output.json",),
    "leakspec-cli": (
        "examples/clean_output.json",
        "examples/leaky_output.json",
    ),
}


class ManifestVerificationError(ValueError):
    """Manifest uretimi veya dogrulamasi sirasinda olusan kural ihlali."""


def guard_finite_float(value: Any, label: str = "numeric") -> float:
    """Bool, NaN ve Infinity degerlerini reddeden siki sayisal koruyucu."""
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise ManifestVerificationError(
            f"{label} bool olmayan sonlu bir sayi olmalidir; alinan tip: {type(value).__name__}"
        )
    as_float = float(value)
    if not math.isfinite(as_float):
        raise ManifestVerificationError(f"{label} NaN veya Infinity olamaz: {value!r}")
    return as_float


def compute_file_sha256(path: Path) -> str:
    """Dosyanin SHA-256 ozetini hesaplar."""
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        while True:
            chunk = handle.read(65536)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def count_forbidden_chr36_bytes(path: Path) -> int:
    """Dosyada yasakli chr(36) bayt (0x24) sayisini dondurur."""
    raw = path.read_bytes()
    return raw.count(0x24)


def _is_ignored_path(rel_parts: tuple[str, ...]) -> bool:
    for part in rel_parts:
        if part in ("__pycache__", ".pytest_cache", ".mypy_cache", ".ruff_cache", ".git"):
            return True
        if part.endswith(".egg-info") or part.endswith(".pyc") or part.endswith(".pyo"):
            return True
    return False


def collect_module_artifacts(module_dir: Path) -> list[Path]:
    """Modul dizini altindaki tum gercek eser dosyalarini deterministik sirayla listeler."""
    if not module_dir.is_dir():
        raise ManifestVerificationError(f"Modul dizini bulunamadi: {module_dir}")
    files: list[Path] = []
    for candidate in sorted(module_dir.rglob("*")):
        rel = candidate.relative_to(module_dir)
        if _is_ignored_path(rel.parts):
            continue
        if candidate.is_file():
            files.append(candidate.resolve())
    return files


def load_strict_json(path: Path) -> Any:
    """chr(36), NaN ve Infinity yasakli siki JSON yukleyici."""
    try:
        raw_text = path.read_text(encoding="utf-8")
    except OSError as exc:
        raise ManifestVerificationError(f"JSON dosyasi okunamadi ({path}): {exc}") from exc

    if FORBIDDEN_CHAR in raw_text:
        raise ManifestVerificationError(f"JSON dosyasinda yasakli chr(36) bulundu: {path}")

    def _reject_const(token: str) -> Any:
        raise ManifestVerificationError(f"JSON icinde gecersiz sabit ({token}): {path}")

    try:
        return json.loads(raw_text, parse_constant=_reject_const)
    except json.JSONDecodeError as exc:
        raise ManifestVerificationError(f"Gecersiz JSON sozdizimi ({path}): {exc.msg}") from exc


def extract_module_is_id(core_py_path: Path, report_json_path: Path) -> str:
    """Cekirdek Python AST uzerinden IS_ID sabitini okur ve test raporu ile karsilastirir."""
    source = core_py_path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(core_py_path))
    ast_is_id: str | None = None
    for node in tree.body:
        if isinstance(node, ast.Assign):
            for target in node.targets:
                if isinstance(target, ast.Name) and target.id == "IS_ID":
                    if isinstance(node.value, ast.Constant) and isinstance(node.value.value, str):
                        ast_is_id = node.value.value
        elif isinstance(node, ast.AnnAssign):
            if isinstance(node.target, ast.Name) and node.target.id == "IS_ID":
                if isinstance(node.value, ast.Constant) and isinstance(node.value.value, str):
                    ast_is_id = node.value.value

    if not ast_is_id or not ast_is_id.strip():
        raise ManifestVerificationError(f"{core_py_path} icinde gecerli IS_ID sabiti bulunamadi.")

    report_data = load_strict_json(report_json_path)
    report_is_id = report_data.get("is_id")
    if report_is_id != ast_is_id:
        raise ManifestVerificationError(
            f"IS_ID uyusmazligi ({core_py_path}): AST={ast_is_id!r} vs report={report_is_id!r}"
        )
    return ast_is_id


class PrunedASTNode:
    """Iskele dugumleri (Load, Store, arg, Module) budanmis saf AST dugumu."""

    __slots__ = ("label", "children")

    def __init__(self, label: str, children: tuple["PrunedASTNode", ...]) -> None:
        self.label = label
        self.children = children


def prune_scaffold_ast(node: ast.AST) -> list[PrunedASTNode]:
    """Verilen AST agacindan Load, Store, arg ve Module iskele dugumlerini budar.

    Iskele dugumu budandiginda altindaki gecerli alt-agaclar ust duzeye yukseltilir,
    boylece hicbir iskele dugumu kalmazken programin yapisal govdesi korunur.
    """
    node_type = type(node).__name__
    collected_children: list[PrunedASTNode] = []
    for child in ast.iter_child_nodes(node):
        collected_children.extend(prune_scaffold_ast(child))

    if node_type in SCAFFOLD_AST_NODES:
        return collected_children

    return [PrunedASTNode(label=node_type, children=tuple(collected_children))]


def count_pruned_nodes_and_check_scaffolds(roots: Sequence[PrunedASTNode]) -> tuple[int, int]:
    """Budanmis ormandaki toplam dugum sayisini ve kalan iskele dugum sayisini dondurur."""
    total = 0
    scaffold_left = 0
    stack = list(roots)
    while stack:
        current = stack.pop()
        total += 1
        if current.label in SCAFFOLD_AST_NODES:
            scaffold_left += 1
        stack.extend(current.children)
    return total, scaffold_left


def compute_wl_1_2_histograms(roots: Sequence[PrunedASTNode]) -> tuple[dict[str, float], dict[str, float]]:
    """Budanmis AST ormani uzerinde Weisfeiler-Lehman h=1 ve h=2 alt-agac renk histogramlarini cikarir."""
    if not roots:
        raise ManifestVerificationError("Budanmis AST ormani bos olamaz.")

    postorder: list[PrunedASTNode] = []
    stack: list[tuple[PrunedASTNode, bool]] = [(r, False) for r in reversed(roots)]
    while stack:
        curr, visited = stack.pop()
        if visited:
            postorder.append(curr)
        else:
            stack.append((curr, True))
            for ch in reversed(curr.children):
                stack.append((ch, False))

    label_h0: dict[int, str] = {}
    label_h1: dict[int, str] = {}
    label_h2: dict[int, str] = {}

    for nd in postorder:
        label_h0[id(nd)] = nd.label

    for nd in postorder:
        nid = id(nd)
        child_tags_0 = sorted(label_h0[id(ch)] for ch in nd.children)
        sig_1 = f"{label_h0[nid]}({','.join(child_tags_0)})"
        label_h1[nid] = hashlib.sha256(sig_1.encode("utf-8")).hexdigest()[:24]

    for nd in postorder:
        nid = id(nd)
        child_tags_1 = sorted(label_h1[id(ch)] for ch in nd.children)
        sig_2 = f"{label_h1[nid]}({','.join(child_tags_1)})"
        label_h2[nid] = hashlib.sha256(sig_2.encode("utf-8")).hexdigest()[:24]

    hist_wl1: dict[str, float] = {}
    hist_wl2: dict[str, float] = {}

    # Yaprak olmayan ic yapisal AST dugumleri uzerinden saf h=1 ve h=2 WL alt-agac histogramlari
    for nd in postorder:
        if not nd.children:
            continue
        nid = id(nd)
        k1 = label_h1[nid]
        k2 = label_h2[nid]
        hist_wl1[k1] = hist_wl1.get(k1, 0.0) + 1.0
        hist_wl2[k2] = hist_wl2.get(k2, 0.0) + 1.0

    if not hist_wl1 or not hist_wl2:
        for nd in postorder:
            nid = id(nd)
            hist_wl1[label_h1[nid]] = hist_wl1.get(label_h1[nid], 0.0) + 1.0
            hist_wl2[label_h2[nid]] = hist_wl2.get(label_h2[nid], 0.0) + 1.0

    return hist_wl1, hist_wl2


def sparse_cosine_similarity(vec_a: Mapping[str, Any], vec_b: Mapping[str, Any]) -> float:
    """Bool ve NaN korumali L2-normalize seyrek kosinus benzerligi."""
    if not vec_a or not vec_b:
        raise ManifestVerificationError("WL histogram vektorleri bos olamaz.")

    clean_a: dict[str, float] = {k: guard_finite_float(v, f"vec_a[{k}]") for k, v in vec_a.items()}
    clean_b: dict[str, float] = {k: guard_finite_float(v, f"vec_b[{k}]") for k, v in vec_b.items()}

    norm_a_sq = sum(v * v for v in clean_a.values())
    norm_b_sq = sum(v * v for v in clean_b.values())
    if norm_a_sq <= 1e-18 or norm_b_sq <= 1e-18:
        raise ManifestVerificationError("WL histogram normu sifir olamaz.")

    common_keys = clean_a.keys() & clean_b.keys()
    dot = sum(clean_a[k] * clean_b[k] for k in common_keys)
    cosine = dot / (math.sqrt(norm_a_sq) * math.sqrt(norm_b_sq))
    return max(-1.0, min(1.0, cosine))


def validate_psd_kernel_matrix(kernel: Sequence[Sequence[Any]]) -> list[list[float]]:
    """Simetrik, birim kosegenli, NaN/bool icermeyen cekirdek matrisi dogrulayicisi."""
    if isinstance(kernel, (str, bytes)) or not isinstance(kernel, Sequence) or len(kernel) == 0:
        raise ManifestVerificationError("Cekirdek matrisi bos olmayan kare bir matris olmalidir.")

    m = len(kernel)
    mat: list[list[float]] = []
    for i, row in enumerate(kernel):
        if isinstance(row, (str, bytes)) or not isinstance(row, Sequence) or len(row) != m:
            raise ManifestVerificationError("Cekirdek matrisi kare boyutlu olmalidir.")
        clean_row = [guard_finite_float(val, f"K[{i}][{j}]") for j, val in enumerate(row)]
        mat.append(clean_row)

    for i in range(m):
        if abs(mat[i][i] - 1.0) > 1e-6:
            raise ManifestVerificationError(f"Cekirdek kosegeni 1.0 olmalidir: K[{i}][{i}]={mat[i][i]}")
        for j in range(i + 1, m):
            if abs(mat[i][j] - mat[j][i]) > 1e-6:
                raise ManifestVerificationError(
                    f"Cekirdek matrisi simetrik olmalidir: K[{i}][{j}] != K[{j}][{i}]"
                )
    return mat


def jacobi_symmetric_eigenvalues(matrix: Sequence[Sequence[float]], max_sweeps: int = 120) -> list[float]:
    """Gercek simetrik matris ozdegerlerini deterministik Jacobi donusleriyle hesaplar."""
    n = len(matrix)
    if n == 0:
        return []
    if n == 1:
        return [guard_finite_float(matrix[0][0], "matrix[0][0]")]

    a = [[guard_finite_float(val, f"M[{i}][{j}]") for j, val in enumerate(row)] for i, row in enumerate(matrix)]
    for _ in range(max_sweeps * n * n):
        max_off = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                cand = abs(a[i][j])
                if cand > max_off:
                    max_off = cand
                    p, q = i, j
        if max_off < 1e-14:
            break

        app = a[p][p]
        aqq = a[q][q]
        apq = a[p][q]
        if abs(app - aqq) < 1e-15:
            theta = math.pi / 4.0
        else:
            tau = (aqq - app) / (2.0 * apq)
            t = math.copysign(1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau)), tau)
            theta = math.atan(t)

        c = math.cos(theta)
        s = math.sin(theta)
        for k in range(n):
            if k != p and k != q:
                akp = a[k][p]
                akq = a[k][q]
                a[k][p] = c * akp - s * akq
                a[p][k] = a[k][p]
                a[k][q] = s * akp + c * akq
                a[q][k] = a[k][q]

        a[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        a[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        a[p][q] = 0.0
        a[q][p] = 0.0

    return [guard_finite_float(a[i][i], f"eig[{i}]") for i in range(n)]


def compute_vendi_scores(kernel: Sequence[Sequence[Any]]) -> tuple[float, float]:
    """Birim kosegenli PSD cekirdek matrisi uzerinden (vendi_q1, vendi_q2) hesaplar."""
    mat = validate_psd_kernel_matrix(kernel)
    m = len(mat)
    if m == 1:
        return 1.0, 1.0

    scaled = [[val / m for val in row] for row in mat]
    eigs = jacobi_symmetric_eigenvalues(scaled)
    for eig in eigs:
        if eig < -1e-6:
            raise ManifestVerificationError(f"Cekirdek matrisi PSD degil (min_eig={eig:.6g}).")

    clipped = [max(0.0, eig) for eig in eigs]
    trace_sum = sum(clipped)
    if trace_sum <= 0.0 or not math.isfinite(trace_sum):
        raise ManifestVerificationError("Normalize cekirdek izi pozitif ve sonlu olmalidir.")

    probs = [eig / trace_sum for eig in clipped if eig > 1e-15]
    entropy_q1 = -sum(p * math.log(p) for p in probs)
    vendi_q1 = guard_finite_float(math.exp(entropy_q1), "vendi_q1")

    frob_sq = sum(val * val for row in mat for val in row)
    if frob_sq <= 0.0 or not math.isfinite(frob_sq):
        raise ManifestVerificationError("Cekirdek Frobenius normu pozitif olmalidir.")
    vendi_q2 = guard_finite_float((m * m) / frob_sq, "vendi_q2")

    vendi_q1 = max(1.0, min(float(m), vendi_q1))
    vendi_q2 = max(1.0, min(float(m), vendi_q2))
    return vendi_q1, vendi_q2


def compute_konu4_ast_wl_vendi(core_ast_paths: Mapping[str, Path]) -> dict[str, Any]:
    """Uc cekirdek Python AST uzerinde iskele-budanmis WL-(1,2) Schur-Hadamard Vendi analizi."""
    ordered_mods = list(EXPECTED_MODULES)
    hists_1: list[dict[str, float]] = []
    hists_2: list[dict[str, float]] = []
    ast_node_stats: dict[str, dict[str, Any]] = {}

    for mod in ordered_mods:
        if mod not in core_ast_paths:
            raise ManifestVerificationError(f"Eksik cekirdek AST yolu: {mod}")
        ast_path = core_ast_paths[mod].resolve()
        source = ast_path.read_text(encoding="utf-8")
        if FORBIDDEN_CHAR in source:
            raise ManifestVerificationError(f"Cekirdek AST dosyasinda yasakli chr(36): {ast_path}")
        raw_tree = ast.parse(source, filename=str(ast_path))
        raw_total = sum(1 for _ in ast.walk(raw_tree))
        raw_scaffold = sum(1 for nd in ast.walk(raw_tree) if type(nd).__name__ in SCAFFOLD_AST_NODES)

        pruned_roots = prune_scaffold_ast(raw_tree)
        pruned_total, remaining_scaffold = count_pruned_nodes_and_check_scaffolds(pruned_roots)
        if remaining_scaffold != 0:
            raise ManifestVerificationError(f"Budama sonrasi iskele dugumu kaldi ({mod}): {remaining_scaffold}")
        if raw_total - raw_scaffold != pruned_total:
            raise ManifestVerificationError(f"Budama dugum sayisi tutarsizligi ({mod}).")

        h1, h2 = compute_wl_1_2_histograms(pruned_roots)
        hists_1.append(h1)
        hists_2.append(h2)
        ast_node_stats[mod] = {
            "core_ast_path": str(ast_path),
            "raw_ast_node_count": raw_total,
            "pruned_scaffold_count": raw_scaffold,
            "retained_ast_node_count": pruned_total,
            "remaining_scaffold_count": remaining_scaffold,
            "wl1_unique_features": len(h1),
            "wl2_unique_features": len(h2),
        }

    m = len(ordered_mods)
    k_wl1: list[list[float]] = [[0.0] * m for _ in range(m)]
    k_wl2: list[list[float]] = [[0.0] * m for _ in range(m)]
    k_hadamard: list[list[float]] = [[0.0] * m for _ in range(m)]

    for i in range(m):
        k_wl1[i][i] = 1.0
        k_wl2[i][i] = 1.0
        k_hadamard[i][i] = 1.0
        for j in range(i + 1, m):
            s1 = sparse_cosine_similarity(hists_1[i], hists_1[j])
            s2 = sparse_cosine_similarity(hists_2[i], hists_2[j])
            prod = guard_finite_float(max(-1.0, min(1.0, s1 * s2)), f"K_hadamard[{i}][{j}]")
            k_wl1[i][j] = k_wl1[j][i] = s1
            k_wl2[i][j] = k_wl2[j][i] = s2
            k_hadamard[i][j] = k_hadamard[j][i] = prod

    vq1, vq2 = compute_vendi_scores(k_hadamard)
    return {
        "module_order": ordered_mods,
        "pruned_scaffold_types": sorted(SCAFFOLD_AST_NODES),
        "nan_and_bool_guard_active": True,
        "ast_stats": ast_node_stats,
        "wl1_gram_matrix": [[round(v, 8) for v in row] for row in k_wl1],
        "wl2_gram_matrix": [[round(v, 8) for v in row] for row in k_wl2],
        "schur_hadamard_kernel": [[round(v, 8) for v in row] for row in k_hadamard],
        "vendi_q1": round(vq1, 6),
        "vendi_q2": round(vq2, 6),
    }


def build_manifest(suite_root: Path) -> dict[str, Any]:
    """Suite dizinini salt-okunur tarar ve tam birlesik manifest sozlugunu olusturur."""
    if not suite_root.is_absolute():
        raise ManifestVerificationError(f"--suite-root mutlak bir dizin yolu olmalidir: {suite_root}")
    if not suite_root.is_dir():
        raise ManifestVerificationError(f"--suite-root dizini mevcut degil: {suite_root}")

    resolved_root = suite_root.resolve()
    modules_payload: dict[str, Any] = {}
    all_artifacts_sha256: dict[str, str] = {}
    seen_is_ids: dict[str, str] = {}
    core_ast_paths: dict[str, Path] = {}
    total_chr36_occurrences = 0

    for mod in EXPECTED_MODULES:
        mod_dir = (resolved_root / mod).resolve()
        if not mod_dir.is_dir():
            raise ManifestVerificationError(f"Beklenen modul dizini eksik: {mod_dir}")

        pyproject_path = (mod_dir / "pyproject.toml").resolve()
        requirements_path = (mod_dir / "requirements.txt").resolve()
        readme_path = (mod_dir / "README.md").resolve()
        entrypoint_path = (mod_dir / ENTRYPOINT_RELPATHS[mod]).resolve()
        cli_module_path = (mod_dir / CLI_MODULE_RELPATHS[mod]).resolve()
        core_ast_path = (mod_dir / CORE_AST_RELPATHS[mod]).resolve()
        report_path = (mod_dir / "reports" / "test_report.json").resolve()

        mandatory_single = (
            pyproject_path,
            requirements_path,
            readme_path,
            entrypoint_path,
            cli_module_path,
            core_ast_path,
            report_path,
        )
        for req_file in mandatory_single:
            if not req_file.is_file():
                raise ManifestVerificationError(f"Zorunlu modul dosyasi eksik ({mod}): {req_file}")

        example_inputs = [(mod_dir / rel).resolve() for rel in EXAMPLE_INPUT_RELPATHS[mod]]
        example_outputs = [(mod_dir / rel).resolve() for rel in EXAMPLE_OUTPUT_RELPATHS[mod]]
        for ex_file in (*example_inputs, *example_outputs):
            if not ex_file.is_file():
                raise ManifestVerificationError(f"Ornek girdi/cikti dosyasi eksik ({mod}): {ex_file}")

        tests_dir = (mod_dir / "tests").resolve()
        test_files = sorted(
            p.resolve()
            for p in tests_dir.glob("test_*.py")
            if p.is_file()
        )
        if not test_files:
            raise ManifestVerificationError(f"Test dosyasi bulunamadi ({mod}): {tests_dir}")

        artifacts = collect_module_artifacts(mod_dir)
        executables_set = {entrypoint_path, cli_module_path}
        for art in artifacts:
            if os.access(art, os.X_OK):
                executables_set.add(art)
        executables = sorted(executables_set)

        mod_is_id = extract_module_is_id(core_ast_path, report_path)
        if mod_is_id in seen_is_ids:
            raise ManifestVerificationError(
                f"Benzersiz olmayan is_id tespit edildi: {mod_is_id} ({seen_is_ids[mod_is_id]} ve {mod})"
            )
        seen_is_ids[mod_is_id] = mod
        core_ast_paths[mod] = core_ast_path

        artifact_hashes: dict[str, str] = {}
        mod_chr36 = 0
        for art in artifacts:
            c36 = count_forbidden_chr36_bytes(art)
            if c36 != 0:
                raise ManifestVerificationError(
                    f"Yasakli chr(36) karakteri bulundu ({art}): count={c36}"
                )
            mod_chr36 += c36
            digest = compute_file_sha256(art)
            artifact_hashes[str(art)] = digest
            all_artifacts_sha256[str(art)] = digest

        executable_hashes = {str(ex): artifact_hashes[str(ex)] for ex in executables}
        total_chr36_occurrences += mod_chr36

        modules_payload[mod] = {
            "module_name": mod,
            "is_id": mod_is_id,
            "module_dir": str(mod_dir),
            "paths": {
                "pyproject_toml": str(pyproject_path),
                "requirements_txt": str(requirements_path),
                "readme_md": str(readme_path),
                "entrypoint_executable": str(entrypoint_path),
                "core_ast_file": str(core_ast_path),
                "executables": [str(p) for p in executables],
                "example_inputs": [str(p) for p in example_inputs],
                "example_outputs": [str(p) for p in example_outputs],
                "test_files": [str(p) for p in test_files],
                "test_reports": [str(report_path)],
                "all_artifacts": [str(p) for p in artifacts],
            },
            "executable_sha256": executable_hashes,
            "artifact_sha256": artifact_hashes,
            "artifact_count": len(artifacts),
            "chr36_count": mod_chr36,
        }

    konu4_vendi = compute_konu4_ast_wl_vendi(core_ast_paths)

    manifest: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "is_id": IS_ID,
        "suite_root": str(resolved_root),
        "module_names": list(EXPECTED_MODULES),
        "unique_module_is_ids": [modules_payload[m]["is_id"] for m in EXPECTED_MODULES],
        "chr36_constraint": {
            "forbidden_codepoint": 36,
            "total_occurrences": total_chr36_occurrences,
            "compliant": total_chr36_occurrences == 0,
        },
        "konu4_ast_wl_vendi": konu4_vendi,
        "modules": modules_payload,
        "all_artifacts_sha256": dict(sorted(all_artifacts_sha256.items())),
        "total_artifact_count": len(all_artifacts_sha256),
    }
    return manifest


def write_manifest_json(manifest: Mapping[str, Any], manifest_out: Path) -> Path:
    """Manifest sozlugunu chr(36) kontrolunden gecirerek diske yazar."""
    out_path = manifest_out.resolve()
    rendered = json.dumps(manifest, ensure_ascii=False, indent=2, sort_keys=False) + "\n"
    if FORBIDDEN_CHAR in rendered:
        raise ManifestVerificationError("Uretilen manifest iceriginde yasakli chr(36) tespit edildi.")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(rendered, encoding="utf-8")
    return out_path


def _run_readonly_subprocess(
    cmd: list[str],
    cwd: Path,
    extra_env: Mapping[str, str] | None = None,
) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    if extra_env:
        env.update(extra_env)
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )


def _require_abs_existing_file(raw_path: Any, context: str) -> Path:
    if not isinstance(raw_path, str) or not raw_path.strip():
        raise ManifestVerificationError(f"{context} gecerli bir dosya yolu dizesi olmalidir.")
    p = Path(raw_path)
    if not p.is_absolute():
        raise ManifestVerificationError(f"{context} mutlak yol degil: {raw_path}")
    if not p.is_file():
        raise ManifestVerificationError(f"{context} dosyasi mevcut degil: {raw_path}")
    return p


def _require_hex64(digest: Any, context: str) -> str:
    if not isinstance(digest, str) or not HEX64_RE.match(digest):
        raise ManifestVerificationError(f"{context} gecerli 64-haneli kucuk-harf hex sha256 degil: {digest!r}")
    return digest


def verify_manifest_file(manifest_path: Path) -> dict[str, Any]:
    """Manifest dosyasini diskten okuyup tum dosya, sha256, AST-Vendi, pytest ve CLI kanitlarini sifirdan dogrular."""
    if not manifest_path.is_file():
        raise ManifestVerificationError(f"Dogrulanacak manifest dosyasi bulunamadi: {manifest_path}")

    if count_forbidden_chr36_bytes(manifest_path) != 0:
        raise ManifestVerificationError(f"Manifest dosyasinda yasakli chr(36) bulundu: {manifest_path}")

    manifest = load_strict_json(manifest_path)
    if not isinstance(manifest, dict):
        raise ManifestVerificationError("Manifest ust duzey yapisi JSON nesnesi olmalidir.")

    if manifest.get("schema_version") != SCHEMA_VERSION:
        raise ManifestVerificationError(f"Gecersiz schema_version: {manifest.get('schema_version')!r}")
    if manifest.get("is_id") != IS_ID:
        raise ManifestVerificationError(f"Gecersiz verifier is_id: {manifest.get('is_id')!r}")

    suite_root_raw = manifest.get("suite_root")
    if not isinstance(suite_root_raw, str) or not Path(suite_root_raw).is_absolute():
        raise ManifestVerificationError(f"suite_root mutlak yol olmalidir: {suite_root_raw!r}")
    suite_root = Path(suite_root_raw)
    if not suite_root.is_dir():
        raise ManifestVerificationError(f"suite_root dizini mevcut degil: {suite_root}")

    if manifest.get("module_names") != list(EXPECTED_MODULES):
        raise ManifestVerificationError(f"Beklenen modul listesi uyusmuyor: {manifest.get('module_names')!r}")

    modules_obj = manifest.get("modules")
    if not isinstance(modules_obj, dict) or set(modules_obj.keys()) != set(EXPECTED_MODULES):
        raise ManifestVerificationError("Manifest modules bolumu uc zorunlu modulu icermelidir.")

    all_artifacts_map = manifest.get("all_artifacts_sha256")
    if not isinstance(all_artifacts_map, dict) or not all_artifacts_map:
        raise ManifestVerificationError("all_artifacts_sha256 bos olmayan bir sozluk olmalidir.")

    seen_mod_is_ids: set[str] = set()
    core_ast_paths: dict[str, Path] = {}
    recomputed_all_artifacts: dict[str, str] = {}

    for mod in EXPECTED_MODULES:
        mdata = modules_obj[mod]
        if not isinstance(mdata, dict):
            raise ManifestVerificationError(f"Modul kaydi sozluk degil: {mod}")

        mod_dir_raw = mdata.get("module_dir")
        if not isinstance(mod_dir_raw, str) or not Path(mod_dir_raw).is_absolute():
            raise ManifestVerificationError(f"{mod} module_dir mutlak yol degil: {mod_dir_raw!r}")
        mod_dir = Path(mod_dir_raw)
        if not mod_dir.is_dir():
            raise ManifestVerificationError(f"{mod} dizini mevcut degil: {mod_dir}")

        paths_block = mdata.get("paths")
        if not isinstance(paths_block, dict):
            raise ManifestVerificationError(f"{mod} paths blogu eksik.")

        for single_key in (
            "pyproject_toml",
            "requirements_txt",
            "readme_md",
            "entrypoint_executable",
            "core_ast_file",
        ):
            _require_abs_existing_file(paths_block.get(single_key), f"{mod}.paths.{single_key}")

        for list_key in (
            "executables",
            "example_inputs",
            "example_outputs",
            "test_files",
            "test_reports",
            "all_artifacts",
        ):
            items = paths_block.get(list_key)
            if not isinstance(items, list) or not items:
                raise ManifestVerificationError(f"{mod}.paths.{list_key} bos olmayan bir liste olmalidir.")
            for idx, item_path in enumerate(items):
                _require_abs_existing_file(item_path, f"{mod}.paths.{list_key}[{idx}]")

        core_ast_file = Path(paths_block["core_ast_file"])
        report_file = Path(paths_block["test_reports"][0])
        actual_is_id = extract_module_is_id(core_ast_file, report_file)
        if mdata.get("is_id") != actual_is_id:
            raise ManifestVerificationError(
                f"{mod} is_id uyusmazligi: manifest={mdata.get('is_id')!r} vs disk={actual_is_id!r}"
            )
        if actual_is_id in seen_mod_is_ids:
            raise ManifestVerificationError(f"Tekrarlayan modul is_id: {actual_is_id}")
        seen_mod_is_ids.add(actual_is_id)
        core_ast_paths[mod] = core_ast_file

        recorded_art_sha = mdata.get("artifact_sha256")
        recorded_exe_sha = mdata.get("executable_sha256")
        if not isinstance(recorded_art_sha, dict) or not isinstance(recorded_exe_sha, dict):
            raise ManifestVerificationError(f"{mod} sha256 sozlukleri gecersiz.")

        live_artifacts = [str(p) for p in collect_module_artifacts(mod_dir)]
        if sorted(recorded_art_sha.keys()) != live_artifacts:
            raise ManifestVerificationError(
                f"{mod} diskteki eser listesi manifest ile uyusmuyor (eksik veya fazladan dosya)."
            )
        if paths_block["all_artifacts"] != live_artifacts:
            raise ManifestVerificationError(f"{mod} all_artifacts listesi canli dosyalarla uyusmuyor.")

        for file_str, claimed_hex in recorded_art_sha.items():
            fpath = _require_abs_existing_file(file_str, f"{mod}.artifact_sha256")
            claimed = _require_hex64(claimed_hex, f"{mod}.artifact_sha256[{file_str}]")
            c36 = count_forbidden_chr36_bytes(fpath)
            if c36 != 0:
                raise ManifestVerificationError(f"chr(36) ihlali tespit edildi ({fpath}): {c36}")
            actual_hex = compute_file_sha256(fpath)
            if not hmac.compare_digest(actual_hex, claimed):
                raise ManifestVerificationError(
                    f"SHA-256 uyusmazligi ({fpath.name}): beklenen={claimed}, hesaplanan={actual_hex}"
                )
            recomputed_all_artifacts[file_str] = actual_hex

        for exe_str, claimed_exe_hex in recorded_exe_sha.items():
            exe_path = _require_abs_existing_file(exe_str, f"{mod}.executable_sha256")
            claimed_exe = _require_hex64(claimed_exe_hex, f"{mod}.executable_sha256[{exe_str}]")
            actual_exe = compute_file_sha256(exe_path)
            if not hmac.compare_digest(actual_exe, claimed_exe):
                raise ManifestVerificationError(
                    f"Executable SHA-256 uyusmazligi ({exe_path.name}): beklenen={claimed_exe}, hesaplanan={actual_exe}"
                )

    if sorted(all_artifacts_map.keys()) != sorted(recomputed_all_artifacts.keys()):
        raise ManifestVerificationError("all_artifacts_sha256 anahtar kumesi modul eserleriyle uyusmuyor.")
    for file_str, claimed_top_hex in all_artifacts_map.items():
        claimed_top = _require_hex64(claimed_top_hex, f"all_artifacts_sha256[{file_str}]")
        if not hmac.compare_digest(recomputed_all_artifacts[file_str], claimed_top):
            raise ManifestVerificationError(f"all_artifacts_sha256 ozet uyusmazligi: {Path(file_str).name}")

    if manifest.get("unique_module_is_ids") != [modules_obj[m]["is_id"] for m in EXPECTED_MODULES]:
        raise ManifestVerificationError("unique_module_is_ids sirasi veya degerleri uyusmuyor.")

    vendi_block = manifest.get("konu4_ast_wl_vendi")
    if not isinstance(vendi_block, dict):
        raise ManifestVerificationError("konu4_ast_wl_vendi blogu eksik.")
    recomputed_vendi = compute_konu4_ast_wl_vendi(core_ast_paths)
    rec_vq1 = guard_finite_float(vendi_block.get("vendi_q1"), "manifest.vendi_q1")
    rec_vq2 = guard_finite_float(vendi_block.get("vendi_q2"), "manifest.vendi_q2")
    if abs(rec_vq1 - recomputed_vendi["vendi_q1"]) > 1e-6:
        raise ManifestVerificationError(
            f"vendi_q1 uyusmazligi: manifest={rec_vq1} vs hesaplanan={recomputed_vendi['vendi_q1']}"
        )
    if abs(rec_vq2 - recomputed_vendi["vendi_q2"]) > 1e-6:
        raise ManifestVerificationError(
            f"vendi_q2 uyusmazligi: manifest={rec_vq2} vs hesaplanan={recomputed_vendi['vendi_q2']}"
        )
    if vendi_block.get("schur_hadamard_kernel") != recomputed_vendi["schur_hadamard_kernel"]:
        raise ManifestVerificationError("schur_hadamard_kernel matrisi yeniden hesaplama ile uyusmuyor.")

    pytest_results: dict[str, Any] = {}
    cli_results: dict[str, Any] = {}

    with tempfile.TemporaryDirectory(prefix="konu4_manifest_verify_") as tmp_str:
        tmp_dir = Path(tmp_str)

        for mod in EXPECTED_MODULES:
            mod_dir = Path(modules_obj[mod]["module_dir"])
            cache_dir = tmp_dir / f"pytest_cache_{mod}"
            proc = _run_readonly_subprocess(
                [
                    sys.executable,
                    "-B",
                    "-m",
                    "pytest",
                    "-v",
                    "-o",
                    f"cache_dir={cache_dir}",
                ],
                cwd=mod_dir,
                extra_env={"PYTHONPATH": str(mod_dir / "src")},
            )
            if proc.returncode != 0:
                raise ManifestVerificationError(
                    f"{mod} pytest -v basarisiz oldu (exit_code={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
                )
            pytest_results[mod] = {
                "exit_code": proc.returncode,
                "status": "PASS",
            }

        # 1) muhur CLI: seal (0) + verify (0) + tamper (2)
        muhur_dir = Path(modules_obj["muhur"]["module_dir"])
        muhur_cli = Path(modules_obj["muhur"]["paths"]["entrypoint_executable"])
        muhur_in = muhur_dir / "examples" / "sample_input.json"
        muhur_sealed = tmp_dir / "muhur_sealed.json"
        muhur_tampered = tmp_dir / "muhur_tampered.json"

        p_seal = _run_readonly_subprocess(
            [sys.executable, "-B", str(muhur_cli), "seal", "--input", str(muhur_in), "--output", str(muhur_sealed)],
            cwd=muhur_dir,
        )
        if p_seal.returncode != 0:
            raise ManifestVerificationError(f"muhur seal beklenen 0 yerine {p_seal.returncode} dondurdu.")

        p_ver = _run_readonly_subprocess(
            [sys.executable, "-B", str(muhur_cli), "verify", "--receipt", str(muhur_sealed)],
            cwd=muhur_dir,
        )
        if p_ver.returncode != 0:
            raise ManifestVerificationError(f"muhur verify beklenen 0 yerine {p_ver.returncode} dondurdu.")

        sealed_obj = load_strict_json(muhur_sealed)
        sealed_obj["entries"][0]["record"]["amount"] = 999999
        muhur_tampered.write_text(json.dumps(sealed_obj, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        p_tamp = _run_readonly_subprocess(
            [sys.executable, "-B", str(muhur_cli), "verify", "--receipt", str(muhur_tampered)],
            cwd=muhur_dir,
        )
        if p_tamp.returncode != 2:
            raise ManifestVerificationError(f"muhur tamper verify beklenen 2 yerine {p_tamp.returncode} dondurdu.")

        cli_results["muhur"] = {
            "seal_exit_code": p_seal.returncode,
            "verify_exit_code": p_ver.returncode,
            "tamper_exit_code": p_tamp.returncode,
        }

        # 2) tastetwin CLI: run (0) + hatali girdi (2)
        tt_dir = Path(modules_obj["tastetwin"]["module_dir"])
        tt_cli = Path(modules_obj["tastetwin"]["paths"]["entrypoint_executable"])
        tt_in = tt_dir / "examples" / "sample_input.json"
        tt_out = tmp_dir / "tastetwin_out.json"
        tt_bad_in = tmp_dir / "tastetwin_bad_in.json"
        tt_bad_out = tmp_dir / "tastetwin_bad_out.json"

        p_tt_ok = _run_readonly_subprocess(
            [sys.executable, "-B", str(tt_cli), "run", "--input", str(tt_in), "--output", str(tt_out)],
            cwd=tt_dir,
        )
        if p_tt_ok.returncode != 0:
            raise ManifestVerificationError(f"tastetwin run beklenen 0 yerine {p_tt_ok.returncode} dondurdu.")

        tt_bad_in.write_text('{"user_id": "broken_payload_missing_fields"}\n', encoding="utf-8")
        p_tt_bad = _run_readonly_subprocess(
            [sys.executable, "-B", str(tt_cli), "run", "--input", str(tt_bad_in), "--output", str(tt_bad_out)],
            cwd=tt_dir,
        )
        if p_tt_bad.returncode != 2:
            raise ManifestVerificationError(f"tastetwin hatali girdi beklenen 2 yerine {p_tt_bad.returncode} dondurdu.")

        cli_results["tastetwin"] = {
            "run_exit_code": p_tt_ok.returncode,
            "invalid_input_exit_code": p_tt_bad.returncode,
        }

        # 3) leakspec-cli CLI: clean (0) + leaky (2) + missing (3)
        ls_dir = Path(modules_obj["leakspec-cli"]["module_dir"])
        ls_cli = Path(modules_obj["leakspec-cli"]["paths"]["entrypoint_executable"])
        ls_clean_out = tmp_dir / "leakspec_clean_out.json"
        ls_leaky_out = tmp_dir / "leakspec_leaky_out.json"
        ls_missing_in = tmp_dir / "does_not_exist_dataset.json"

        p_ls_clean = _run_readonly_subprocess(
            [
                sys.executable,
                "-B",
                str(ls_cli),
                "audit",
                "--dataset",
                str(ls_dir / "examples" / "clean_dataset.json"),
                "--pipeline",
                str(ls_dir / "examples" / "clean_pipeline.py"),
                "--embargo-sec",
                "3600",
                "--output",
                str(ls_clean_out),
            ],
            cwd=ls_dir,
        )
        if p_ls_clean.returncode != 0:
            raise ManifestVerificationError(f"leakspec-cli clean beklenen 0 yerine {p_ls_clean.returncode} dondurdu.")

        p_ls_leaky = _run_readonly_subprocess(
            [
                sys.executable,
                "-B",
                str(ls_cli),
                "audit",
                "--dataset",
                str(ls_dir / "examples" / "leaky_dataset.json"),
                "--pipeline",
                str(ls_dir / "examples" / "leaky_pipeline.py"),
                "--embargo-sec",
                "3600",
                "--output",
                str(ls_leaky_out),
            ],
            cwd=ls_dir,
        )
        if p_ls_leaky.returncode != 2:
            raise ManifestVerificationError(f"leakspec-cli leaky beklenen 2 yerine {p_ls_leaky.returncode} dondurdu.")

        p_ls_missing = _run_readonly_subprocess(
            [
                sys.executable,
                "-B",
                str(ls_cli),
                "audit",
                "--dataset",
                str(ls_missing_in),
            ],
            cwd=ls_dir,
        )
        if p_ls_missing.returncode != 3:
            raise ManifestVerificationError(
                f"leakspec-cli missing beklenen 3 yerine {p_ls_missing.returncode} dondurdu."
            )

        cli_results["leakspec-cli"] = {
            "clean_exit_code": p_ls_clean.returncode,
            "leaky_exit_code": p_ls_leaky.returncode,
            "missing_exit_code": p_ls_missing.returncode,
        }

    return {
        "mode": "verify",
        "status": "VERIFIED",
        "is_id": IS_ID,
        "manifest_file": manifest_path.name,
        "verified_artifacts": len(recomputed_all_artifacts),
        "chr36_occurrences": 0,
        "vendi_q1": recomputed_vendi["vendi_q1"],
        "vendi_q2": recomputed_vendi["vendi_q2"],
        "pytest_results": pytest_results,
        "cli_results": cli_results,
    }


class _ManifestArgumentParser(argparse.ArgumentParser):
    def error(self, message: str) -> None:
        raise ManifestVerificationError(f"CLI arguman hatasi: {message}")


def build_arg_parser() -> argparse.ArgumentParser:
    parser = _ManifestArgumentParser(
        prog="build_and_verify_manifest.py",
        description="KONU-4 Birlesik Suite Manifest Uretici ve Dogrulayici",
    )
    parser.add_argument(
        "mode",
        nargs="?",
        choices=("build", "verify"),
        default=None,
        help="Istege bagli kip adi (build veya verify)",
    )
    parser.add_argument(
        "--suite-root",
        default=None,
        help="Taranacak suite kok dizininin mutlak yolu (build kipi)",
    )
    parser.add_argument(
        "--manifest-out",
        default=None,
        help="Uretilen manifest JSON dosyasinin yazilacagi yol (build kipi)",
    )
    parser.add_argument(
        "--verify-manifest",
        default=None,
        help="Diskten okunarak sifirdan dogrulanacak manifest JSON yolu (verify kipi)",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_arg_parser()
    try:
        args = parser.parse_args(list(argv) if argv is not None else None)

        ran_any_mode = False

        if args.suite_root is not None or args.manifest_out is not None or args.mode == "build":
            if not args.suite_root or not args.manifest_out:
                raise ManifestVerificationError(
                    "Build kipi icin hem --suite-root hem de --manifest-out zorunludur."
                )
            manifest = build_manifest(Path(args.suite_root))
            written = write_manifest_json(manifest, Path(args.manifest_out))
            summary_build = {
                "mode": "build",
                "status": "OK",
                "is_id": IS_ID,
                "manifest_file": written.name,
                "total_artifact_count": manifest["total_artifact_count"],
                "unique_module_is_ids": manifest["unique_module_is_ids"],
                "vendi_q1": manifest["konu4_ast_wl_vendi"]["vendi_q1"],
                "vendi_q2": manifest["konu4_ast_wl_vendi"]["vendi_q2"],
            }
            sys.stdout.write(json.dumps(summary_build, ensure_ascii=False) + "\n")
            ran_any_mode = True

        if args.verify_manifest is not None or args.mode == "verify":
            if not args.verify_manifest:
                raise ManifestVerificationError("Verify kipi icin --verify-manifest <yol> zorunludur.")
            ver_summary = verify_manifest_file(Path(args.verify_manifest))
            sys.stdout.write(json.dumps(ver_summary, ensure_ascii=False) + "\n")
            ran_any_mode = True

        if not ran_any_mode:
            raise ManifestVerificationError(
                "En az bir kip secilmelidir: (--suite-root ve --manifest-out) veya (--verify-manifest)."
            )
        return EXIT_OK

    except ManifestVerificationError as exc:
        err_payload = {
            "status": "VERIFICATION_FAILED",
            "is_id": IS_ID,
            "exit_code": EXIT_VERIFICATION_FAILED,
            "error": str(exc),
        }
        sys.stderr.write(json.dumps(err_payload, ensure_ascii=False) + "\n")
        return EXIT_VERIFICATION_FAILED


if __name__ == "__main__":
    raise SystemExit(main())
