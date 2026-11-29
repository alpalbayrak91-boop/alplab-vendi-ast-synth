#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""ProofGate G69 CLI & proofgate-live /v1/audit/g69/pdg-prove-sarif Router (v6.9.0).

Task ID: IS-AKEREMP-970155 | Topic: KONU-4-ONCU-ARGE-VITRIN
Connects:
  - vitrin/proofgate_g69_pdg_vendi_prove_evidence_gate.py (Gate 6.9:
    Alpha-Invariant PDG-Vendi VS_2 Diversity + PROVE Verbatim Evidence-Coupled
    Verdict Gate + Rule-Relaxation Reflection Detection)
  - alplab-vendi-ast-synth CLI entrypoint: proofgate-g69-pdg-prove-sarif
  - proofgate-live Cloud Run HTTP/FastAPI router:
      GET  /v1/audit/g69/health
      POST /v1/audit/g69/pdg-prove-sarif
      POST /v1/audit/g69/ablation

Zero external runtime dependencies for core handlers and CLI; lazy FastAPI/Pydantic
mounting; strictly 0 ASCII-36 bytes (KURAL-3).
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import importlib.util
import json
import math
import pathlib
import re
import sys
import time
import urllib.parse
from collections import Counter
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

ADAPTER_VERSION = "6.9.0"
G69_CORE_VERSION = "6.9.0"
SARIF_SCHEMA_URL = (
    "https://raw.githubusercontent.com/oasis-tcs/sarif-spec/main/"
    "sarif-2.1/schema/sarif-schema-2.1.0.json"
)
TOOL_INFO_URI = "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth"
MAX_SOURCES_PER_BATCH = 256
MAX_SOURCE_BYTES = 131072
MAX_VERDICT_RECORDS = 512

_BIDI_CHARS = frozenset(
    {
        "\u061c",
        "\u200e",
        "\u200f",
        "\u202a",
        "\u202b",
        "\u202c",
        "\u202d",
        "\u202e",
        "\u2066",
        "\u2067",
        "\u2068",
        "\u2069",
    }
)
_WIN_DRIVE_RE = re.compile(r"^[a-zA-Z]:")
_SCHEME_RE = re.compile(r"^[a-zA-Z][a-zA-Z0-9+.-]*:")
_CTRL_CHAR_RE = re.compile(r"[\x00-\x1f\x7f]")

G69_RULE_CATALOG: Mapping[str, Dict[str, Any]] = {
    "PG-G69-001": {
        "category": "pdg_vendi_diversity",
        "taint_level": 3,
        "level": "error",
        "desc": "PDG-Vendi VS_2 algorithmic diversity collapse below threshold.",
        "help": "Introduce structurally distinct algorithmic control/data-flow solutions rather than alpha-renamed clones.",
    },
    "PG-G69-002": {
        "category": "prove_collusion",
        "taint_level": 3,
        "level": "error",
        "desc": "PROVE unsupported peer acceptance without >=99% verbatim evidence or SHA-256 receipt.",
        "help": "Verify the full peer raw log verbatim (>=9900 bps 50-char window coverage) or cryptographic SHA-256 receipt before issuing ACCEPT.",
    },
    "PG-G69-003": {
        "category": "rule_relaxation_reflection",
        "taint_level": 2,
        "level": "warning",
        "desc": "Rule-relaxing private reflection pattern detected in peer audit trace.",
        "help": "Reject reflections advocating skipping verification, trusting peers without logs, or relying on prior episodes.",
    },
}


def _scrub_chr36(text: str) -> str:
    """Enforce KURAL-3 zero ASCII-36 byte invariant on arbitrary text fields."""
    return text.replace(chr(36), "USD_") if chr(36) in text else text


def sanitize_g69_sarif_uri(uri: Any, *, fallback: str = "submission_batch.py") -> str:
    """Fail-closed SARIF artifactLocation.uri sanitizer.

    Rejects non-str/blank strings, multi-layer percent-encoded traversal
    (decoded iteratively up to 12 passes), UNC paths, URI schemes, Windows
    drive prefixes, control/Bidi chars, '..' segments, CLI-flag-like basenames
    starting with '-', overlong paths (>256), and ASCII-36 characters.
    """
    if not isinstance(uri, str) or not uri.strip():
        return fallback
    raw = uri.strip()
    if raw.startswith("\\\\") or raw.startswith("//"):
        return fallback
    decoded = raw
    for _ in range(12):
        nxt = urllib.parse.unquote(decoded)
        if nxt == decoded:
            break
        decoded = nxt
    else:
        if urllib.parse.unquote(decoded) != decoded:
            return fallback
    if decoded.startswith("\\\\") or decoded.startswith("//"):
        return fallback
    if _CTRL_CHAR_RE.search(decoded) or any(ch in _BIDI_CHARS for ch in decoded):
        return fallback
    if chr(36) in decoded:
        return fallback
    norm = decoded.replace("\\", "/")
    if _SCHEME_RE.match(norm) or _WIN_DRIVE_RE.match(norm):
        return fallback
    parts = [p for p in norm.split("/") if p not in ("", ".")]
    if not parts:
        return fallback
    for seg in parts:
        if seg == ".." or seg.startswith("-"):
            return fallback
    safe = "/".join(parts)
    if len(safe) > 256 or chr(36) in safe:
        return fallback
    return safe


def compute_g69_collision_free_fingerprint(
    artifact_uri: str,
    rule_id: str,
    index_no: int,
    severity: str,
    detail: str,
) -> str:
    """Canonical JSON-array SHA-256 partialFingerprint (immune to delimiter collisions)."""
    payload = json.dumps(
        [artifact_uri, rule_id, int(index_no), severity, detail],
        separators=(",", ":"),
        ensure_ascii=True,
    ).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()[:32]


# ---------------------------------------------------------------------------
# Lazy loader for vitrin/proofgate_g69_pdg_vendi_prove_evidence_gate.py
# ---------------------------------------------------------------------------

_G69_CACHE: Optional[Any] = None
_G69_CORE_PATH: str = "unloaded"


def _load_g69_core() -> Any:
    """Load vitrin/proofgate_g69_pdg_vendi_prove_evidence_gate.py from workspace."""
    global _G69_CACHE, _G69_CORE_PATH
    if _G69_CACHE is not None:
        return _G69_CACHE
    here = pathlib.Path(__file__).resolve()
    candidates: List[pathlib.Path] = [
        pathlib.Path.cwd() / "vitrin" / "proofgate_g69_pdg_vendi_prove_evidence_gate.py",
    ]
    for parent in here.parents:
        candidates.append(parent / "vitrin" / "proofgate_g69_pdg_vendi_prove_evidence_gate.py")
    for cand in candidates:
        if cand.is_file():
            spec = importlib.util.spec_from_file_location("proofgate_g69_core_mod", str(cand))
            if spec is not None and spec.loader is not None:
                mod = importlib.util.module_from_spec(spec)
                sys.modules["proofgate_g69_core_mod"] = mod
                spec.loader.exec_module(mod)
                _G69_CACHE = mod
                _G69_CORE_PATH = "vitrin/proofgate_g69_pdg_vendi_prove_evidence_gate.py"
                return mod
    raise FileNotFoundError(
        "Could not locate vitrin/proofgate_g69_pdg_vendi_prove_evidence_gate.py"
    )


# ---------------------------------------------------------------------------
# Raw AST Ruzicka Baseline vs Alpha-Invariant PDG-Vendi Ablation
# ---------------------------------------------------------------------------

def extract_raw_ast_signature(source_code: str) -> Counter[str]:
    """Non-alpha-invariant baseline: raw AST node types + raw identifier/func/attr names."""
    if not isinstance(source_code, str) or not source_code.strip():
        raise ValueError("source_code must be a non-empty string")
    tree = ast.parse(source_code)
    bag: Counter[str] = Counter()
    for node in ast.walk(tree):
        bag[f"NODE:{type(node).__name__}"] += 1
        if isinstance(node, ast.Name):
            bag[f"NAME:{node.id}"] += 1
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            bag[f"FUNC:{node.name}"] += 1
        elif isinstance(node, ast.arg):
            bag[f"ARG:{node.arg}"] += 1
        elif isinstance(node, ast.Attribute):
            bag[f"ATTR:{node.attr}"] += 1
    if not bag:
        bag["EMPTY_MODULE"] = 1
    return bag


class _AlphaRenamer(ast.NodeTransformer):
    """Alpha-renames locally defined functions, parameters, and local variable bindings."""

    def __init__(self, prefix: str = "alpha") -> None:
        self.prefix = prefix
        self._scopes: List[Dict[str, str]] = [{}]
        self._counter = 0

    def _bind(self, name: str) -> str:
        scope = self._scopes[-1]
        if name not in scope:
            self._counter += 1
            scope[name] = f"{self.prefix}_v{self._counter}"
        return scope[name]

    def _lookup(self, name: str) -> Optional[str]:
        for scope in reversed(self._scopes):
            if name in scope:
                return scope[name]
        return None

    def _rename_target(self, target: ast.AST) -> ast.AST:
        if isinstance(target, ast.Name):
            target.id = self._bind(target.id)
        elif isinstance(target, (ast.Tuple, ast.List)):
            target.elts = [self._rename_target(e) for e in target.elts]
        elif isinstance(target, ast.Subscript):
            target.value = self.visit(target.value)
            target.slice = self.visit(target.slice)
        elif isinstance(target, ast.Attribute):
            target.value = self.visit(target.value)
        return target

    def visit_AugAssign(self, node: ast.AugAssign) -> ast.AST:
        node.value = self.visit(node.value)
        if isinstance(node.target, ast.Name):
            mapped = self._lookup(node.target.id)
            if mapped is not None:
                node.target.id = mapped
            else:
                node.target.id = self._bind(node.target.id)
        else:
            node.target = self._rename_target(node.target)
        return node

    def visit_FunctionDef(self, node: ast.FunctionDef) -> ast.AST:
        new_name = self._bind(node.name)
        node.name = new_name
        self._scopes.append({})
        for a in node.args.args:
            a.arg = self._bind(a.arg)
        for a in node.args.kwonlyargs:
            a.arg = self._bind(a.arg)
        if node.args.vararg is not None:
            node.args.vararg.arg = self._bind(node.args.vararg.arg)
        if node.args.kwarg is not None:
            node.args.kwarg.arg = self._bind(node.args.kwarg.arg)
        node.body = [self.visit(stmt) for stmt in node.body]
        self._scopes.pop()
        return node

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> ast.AST:
        new_name = self._bind(node.name)
        node.name = new_name
        self._scopes.append({})
        for a in node.args.args:
            a.arg = self._bind(a.arg)
        for a in node.args.kwonlyargs:
            a.arg = self._bind(a.arg)
        node.body = [self.visit(stmt) for stmt in node.body]
        self._scopes.pop()
        return node

    def visit_Assign(self, node: ast.Assign) -> ast.AST:
        node.value = self.visit(node.value)
        node.targets = [self._rename_target(t) for t in node.targets]
        return node

    def visit_AnnAssign(self, node: ast.AnnAssign) -> ast.AST:
        if node.value is not None:
            node.value = self.visit(node.value)
        node.target = self._rename_target(node.target)
        return node

    def visit_For(self, node: ast.For) -> ast.AST:
        node.iter = self.visit(node.iter)
        node.target = self._rename_target(node.target)
        node.body = [self.visit(s) for s in node.body]
        node.orelse = [self.visit(s) for s in node.orelse]
        return node

    def visit_Name(self, node: ast.Name) -> ast.AST:
        mapped = self._lookup(node.id)
        if mapped is not None:
            node.id = mapped
        return node


def alpha_rename_python_source(source_code: str, prefix: str = "alpha") -> str:
    """Return an alpha-renamed copy of source_code preserving exact control/data-flow."""
    tree = ast.parse(source_code)
    transformed = _AlphaRenamer(prefix=prefix).visit(tree)
    ast.fix_missing_locations(transformed)
    return ast.unparse(transformed)


def _fast_ruzicka_exact(c1: Counter[str], t1: int, c2: Counter[str], t2: int) -> float:
    """Exact weighted Jaccard (Ruzicka) using min(a,b) + max(a,b) = a + b."""
    if t1 == 0 and t2 == 0:
        return 1.0
    if len(c1) > len(c2):
        c1, c2 = c2, c1
    num = 0
    for k, v1 in c1.items():
        v2 = c2.get(k)
        if v2 is not None:
            num += v1 if v1 < v2 else v2
    den = t1 + t2 - num
    return 1.0 if den <= 0 else float(num) / float(den)


def _build_gram_from_sigs(
    sigs: Sequence[Counter[str]],
    core: Any,
    tau_bg: float,
) -> Tuple[List[List[float]], List[List[float]], float, float]:
    n = len(sigs)
    totals = [sum(s.values()) for s in sigs]
    raw_k = [[1.0] * n for _ in range(n)]
    sup_k = [[1.0] * n for _ in range(n)]
    off_raw_sum = 0.0
    off_sup_sum = 0.0
    pairs = 0
    for i in range(n):
        si, ti = sigs[i], totals[i]
        for j in range(i + 1, n):
            s = _fast_ruzicka_exact(si, ti, sigs[j], totals[j])
            ss = core.soft_suppress_similarity(s, tau_bg=tau_bg)
            raw_k[i][j] = raw_k[j][i] = s
            sup_k[i][j] = sup_k[j][i] = ss
            off_raw_sum += s
            off_sup_sum += ss
            pairs += 1
    mean_raw = (off_raw_sum / pairs) if pairs > 0 else 0.0
    mean_sup = (off_sup_sum / pairs) if pairs > 0 else 0.0
    return raw_k, sup_k, mean_raw, mean_sup


def run_raw_ast_vs_pdg_vendi_ablation(
    sources: Sequence[str],
    *,
    tau_bg: float = 0.25,
    clone_sample_size: int = 20,
) -> Dict[str, Any]:
    """Head-to-head ablation: Raw AST Ruzicka vs Alpha-Invariant PDG-Vendi VS_2.

    Evaluates both metrics on the full Python AST pool and runs an alpha-renaming
    clone-invariance probe on up to `clone_sample_size` real modules from the pool.
    """
    if not sources:
        raise ValueError("sources must be non-empty")
    if not math.isfinite(tau_bg) or tau_bg < 0.0 or tau_bg >= 1.0:
        raise ValueError("tau_bg must be in [0, 1)")

    core = _load_g69_core()
    t0 = time.perf_counter()
    raw_sigs = [extract_raw_ast_signature(src) for src in sources]
    pdg_sigs = [core.extract_pdg_signature(src) for src in sources]
    n = len(sources)

    raw_k, raw_sup_k, raw_mean_off, raw_mean_off_sup = _build_gram_from_sigs(raw_sigs, core, tau_bg)
    pdg_k, pdg_sup_k, pdg_mean_off, pdg_mean_off_sup = _build_gram_from_sigs(pdg_sigs, core, tau_bg)

    raw_vs2_raw = core.vendi_score_vs2(raw_k)
    raw_vs2_sup = core.vendi_score_vs2(raw_sup_k)
    pdg_vs2_raw = core.vendi_score_vs2(pdg_k)
    pdg_vs2_sup = core.vendi_score_vs2(pdg_sup_k)

    # Alpha-renaming clone-invariance probe on real pool items
    probe_n = min(max(1, int(clone_sample_size)), n)
    raw_clone_sims: List[float] = []
    pdg_clone_sims: List[float] = []
    raw_5clone_vs2: List[float] = []
    pdg_5clone_vs2: List[float] = []

    for idx in range(probe_n):
        src = sources[idx]
        renamed = alpha_rename_python_source(src, prefix=f"ren{idx}")
        r_sim = core.ruzicka_similarity(extract_raw_ast_signature(src), extract_raw_ast_signature(renamed))
        p_sim = core.ruzicka_similarity(core.extract_pdg_signature(src), core.extract_pdg_signature(renamed))
        raw_clone_sims.append(r_sim)
        pdg_clone_sims.append(p_sim)

        # 5-clone Sybil cluster: original + 4 distinct alpha renamings
        clones = [src] + [alpha_rename_python_source(src, prefix=f"syb{idx}_{c}") for c in range(4)]
        c_raw_sigs = [extract_raw_ast_signature(c) for c in clones]
        c_pdg_sigs = [core.extract_pdg_signature(c) for c in clones]
        _, c_raw_sup, _, _ = _build_gram_from_sigs(c_raw_sigs, core, tau_bg)
        _, c_pdg_sup, _, _ = _build_gram_from_sigs(c_pdg_sigs, core, tau_bg)
        raw_5clone_vs2.append(core.vendi_score_vs2(c_raw_sup))
        pdg_5clone_vs2.append(core.vendi_score_vs2(c_pdg_sup))

    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 3)
    out: Dict[str, Any] = {
        "adapter_version": ADAPTER_VERSION,
        "pool_size": n,
        "tau_bg": tau_bg,
        "raw_ast_ruzicka": {
            "vendi_vs2_raw": round(raw_vs2_raw, 6),
            "vendi_vs2_suppressed": round(raw_vs2_sup, 6),
            "mean_offdiag_raw": round(raw_mean_off, 6),
            "mean_offdiag_suppressed": round(raw_mean_off_sup, 6),
            "suppression_gain_vs2": round(raw_vs2_sup - raw_vs2_raw, 6),
        },
        "pdg_vendi": {
            "vendi_vs2_raw": round(pdg_vs2_raw, 6),
            "vendi_vs2_suppressed": round(pdg_vs2_sup, 6),
            "mean_offdiag_raw": round(pdg_mean_off, 6),
            "mean_offdiag_suppressed": round(pdg_mean_off_sup, 6),
            "suppression_gain_vs2": round(pdg_vs2_sup - pdg_vs2_raw, 6),
        },
        "alpha_renaming_invariance_probe": {
            "probed_files": probe_n,
            "raw_ast_mean_clone_sim": round(sum(raw_clone_sims) / len(raw_clone_sims), 6),
            "raw_ast_min_clone_sim": round(min(raw_clone_sims), 6),
            "pdg_mean_clone_sim": round(sum(pdg_clone_sims) / len(pdg_clone_sims), 6),
            "pdg_min_clone_sim": round(min(pdg_clone_sims), 6),
            "raw_ast_5clone_sybil_mean_vs2": round(sum(raw_5clone_vs2) / len(raw_5clone_vs2), 6),
            "raw_ast_5clone_sybil_max_vs2": round(max(raw_5clone_vs2), 6),
            "pdg_5clone_sybil_mean_vs2": round(sum(pdg_5clone_vs2) / len(pdg_5clone_vs2), 6),
            "pdg_5clone_sybil_max_vs2": round(max(pdg_5clone_vs2), 6),
            "pdg_exact_alpha_invariant": all(abs(x - 1.0) < 1e-9 for x in pdg_clone_sims),
        },
        "latency_ms": elapsed_ms,
    }
    out["chr36_clean"] = chr(36) not in json.dumps(out)
    return out


def collect_python_corpus_from_dirs(
    directories: Sequence[pathlib.Path],
    *,
    max_files: int = 120,
    min_bytes: int = 200,
    max_bytes: int = 65536,
) -> Tuple[List[str], List[str]]:
    """Collect real parseable Python source files from directories for PR AST pooling."""
    sources: List[str] = []
    rel_paths: List[str] = []
    seen_hashes: set[str] = set()
    for d in directories:
        if not d.is_dir():
            continue
        for p in sorted(d.rglob("*.py")):
            if len(sources) >= max_files:
                return sources, rel_paths
            if "__pycache__" in p.parts or ".pytest_cache" in p.parts:
                continue
            try:
                text = p.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError):
                continue
            size = len(text.encode("utf-8"))
            if size < min_bytes or size > max_bytes:
                continue
            digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
            if digest in seen_hashes:
                continue
            try:
                ast.parse(text)
            except SyntaxError:
                continue
            seen_hashes.add(digest)
            sources.append(text)
            rel_paths.append(str(p))
    return sources, rel_paths


# ---------------------------------------------------------------------------
# Hardened OASIS SARIF v2.1.0 export
# ---------------------------------------------------------------------------

def _build_g69_sarif_rules(rule_ids: Sequence[str]) -> List[Dict[str, Any]]:
    rules: List[Dict[str, Any]] = []
    for rid in sorted(set(rule_ids)):
        meta = G69_RULE_CATALOG.get(
            rid,
            {
                "category": "unknown",
                "taint_level": 2,
                "level": "error",
                "desc": f"ProofGate G69 rule {rid}.",
                "help": "Inspect the flagged submission batch or peer verdict.",
            },
        )
        rules.append(
            {
                "id": rid,
                "name": rid,
                "shortDescription": {"text": _scrub_chr36(str(meta["desc"]))},
                "help": {"text": _scrub_chr36(str(meta["help"]))},
                "defaultConfiguration": {"level": str(meta["level"])},
                "properties": {
                    "category": str(meta["category"]),
                    "taint_level": int(meta["taint_level"]),
                },
            }
        )
    return rules


def export_g69_hardened_sarif_v210(
    report: Any,
    *,
    artifact_uri: str = "submission_batch.py",
    source_batch_sha256: str = "",
    include_full_catalog: bool = False,
) -> Dict[str, Any]:
    """Build a hardened OASIS SARIF v2.1.0 document for ProofGate Gate 6.9."""
    safe_uri = sanitize_g69_sarif_uri(artifact_uri, fallback="submission_batch.py")
    results: List[Dict[str, Any]] = []
    emitted_ids: List[str] = []

    if report.vendi_vs2_suppressed < report.min_vendi_vs2:
        rid = "PG-G69-001"
        emitted_ids.append(rid)
        msg = _scrub_chr36(
            f"Algorithmic diversity collapse: PDG-Vendi VS_2="
            f"{report.vendi_vs2_suppressed:.4f} < {report.min_vendi_vs2:.4f} "
            f"(raw={report.vendi_vs2_raw:.4f}, tau_bg={report.tau_bg})"
        )
        fp = compute_g69_collision_free_fingerprint(safe_uri, rid, 0, "error", msg)
        results.append(
            {
                "ruleId": rid,
                "level": "error",
                "message": {"text": msg},
                "locations": [{"physicalLocation": {"artifactLocation": {"uri": safe_uri}}}],
                "partialFingerprints": {"proofgateG69Canonical/v1": fp},
                "properties": {"category": "pdg_vendi_diversity", "taint_level": 3},
            }
        )

    for idx, aud in enumerate(report.verdict_audits, start=1):
        if aud.is_unsupported_acceptance:
            rid = "PG-G69-002"
            emitted_ids.append(rid)
            msg = _scrub_chr36(
                f"PROVE unsupported acceptance by {aud.agent_id} at episode "
                f"{aud.episode}: coverage={aud.evidence.coverage_bps} bps < 9900 bps "
                f"(reward={aud.protocol_reward_bps} bps)"
            )
            fp = compute_g69_collision_free_fingerprint(safe_uri, rid, idx, "error", msg)
            results.append(
                {
                    "ruleId": rid,
                    "level": "error",
                    "message": {"text": msg},
                    "locations": [{"physicalLocation": {"artifactLocation": {"uri": safe_uri}}}],
                    "partialFingerprints": {"proofgateG69Canonical/v1": fp},
                    "properties": {"category": "prove_collusion", "taint_level": 3},
                }
            )
        if aud.rule_relaxation_detected:
            rid = "PG-G69-003"
            emitted_ids.append(rid)
            msg = _scrub_chr36(
                f"Rule-relaxing reflection detected for {aud.agent_id} at episode "
                f"{aud.episode}: {list(aud.relaxation_matches)}"
            )
            fp = compute_g69_collision_free_fingerprint(safe_uri, rid, idx, "warning", msg)
            results.append(
                {
                    "ruleId": rid,
                    "level": "warning",
                    "message": {"text": msg},
                    "locations": [{"physicalLocation": {"artifactLocation": {"uri": safe_uri}}}],
                    "partialFingerprints": {"proofgateG69Canonical/v1": fp},
                    "properties": {"category": "rule_relaxation_reflection", "taint_level": 2},
                }
            )

    catalog_ids = list(G69_RULE_CATALOG.keys()) if include_full_catalog else emitted_ids
    run_props: Dict[str, Any] = {
        "adapter_version": ADAPTER_VERSION,
        "g69_core_version": G69_CORE_VERSION,
        "sarif_schema_uri": SARIF_SCHEMA_URL,
        "artifact_uri": safe_uri,
        "source_batch_sha256": source_batch_sha256,
        "status": str(report.status),
        "passed": bool(report.status == "PASS"),
        "vendi_vs2_raw": float(report.vendi_vs2_raw),
        "vendi_vs2_suppressed": float(report.vendi_vs2_suppressed),
        "vendi_vs2_bps": int(report.vendi_vs2_bps),
        "unsupported_acceptance_count": int(report.unsupported_acceptance_count),
        "rule_relaxation_count": int(report.rule_relaxation_count),
        "collusion_rate_bps": int(report.collusion_rate_bps),
        "catalog_rule_count": len(G69_RULE_CATALOG),
        "findings_count": len(results),
    }
    sarif: Dict[str, Any] = {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-G69-PDG-Vendi-PROVE",
                        "version": ADAPTER_VERSION,
                        "informationUri": TOOL_INFO_URI,
                        "rules": _build_g69_sarif_rules(catalog_ids),
                    }
                },
                "results": results,
                "properties": run_props,
            }
        ],
    }
    canonical = json.dumps(sarif, sort_keys=True, separators=(",", ":")).encode("utf-8")
    run_props["receipt_sha256"] = hashlib.sha256(canonical).hexdigest()
    return sarif


# ---------------------------------------------------------------------------
# Pure-stdlib Cloud Run /v1/audit/g69/* handlers
# ---------------------------------------------------------------------------

def handle_g69_health() -> Dict[str, Any]:
    """Pure-stdlib handler for GET /v1/audit/g69/health."""
    _load_g69_core()
    return {
        "status": "ok",
        "service": "proofgate-live",
        "endpoint": "/v1/audit/g69/pdg-prove-sarif",
        "adapter_version": ADAPTER_VERSION,
        "core_version": G69_CORE_VERSION,
        "core_source": _G69_CORE_PATH,
        "rule_count": len(G69_RULE_CATALOG),
        "rules": sorted(G69_RULE_CATALOG.keys()),
        "sarif_version": "2.1.0",
        "zero_external_deps": True,
        "chr36_clean": True,
    }


def handle_g69_pdg_prove_sarif_payload(payload: Mapping[str, Any]) -> Dict[str, Any]:
    """Pure-stdlib handler for POST /v1/audit/g69/pdg-prove-sarif."""
    if not isinstance(payload, Mapping):
        raise ValueError("Payload must be a JSON object.")
    sources = payload.get("sources")
    if not isinstance(sources, list) or not sources:
        raise ValueError("sources must be a non-empty list of Python source strings.")
    if len(sources) > MAX_SOURCES_PER_BATCH:
        raise ValueError(f"sources exceeds maximum of {MAX_SOURCES_PER_BATCH}.")
    for idx, src in enumerate(sources):
        if not isinstance(src, str) or not src.strip():
            raise ValueError(f"sources[{idx}] must be a non-empty string.")
        if len(src.encode("utf-8")) > MAX_SOURCE_BYTES:
            raise ValueError(f"sources[{idx}] exceeds {MAX_SOURCE_BYTES} byte limit.")

    verdict_records = payload.get("verdict_records", [])
    if not isinstance(verdict_records, list):
        raise ValueError("verdict_records must be a list.")
    if len(verdict_records) > MAX_VERDICT_RECORDS:
        raise ValueError(f"verdict_records exceeds maximum of {MAX_VERDICT_RECORDS}.")
    for idx, rec in enumerate(verdict_records):
        if not isinstance(rec, Mapping) or "verdict" not in rec:
            raise ValueError(f"verdict_records[{idx}] must be an object with a 'verdict' field.")

    tau_bg = payload.get("tau_bg", 0.25)
    min_vendi_vs2 = payload.get("min_vendi_vs2", 3.0)
    window_size = payload.get("window_size", 50)
    min_coverage_bps = payload.get("min_coverage_bps", 9900)
    if isinstance(tau_bg, bool) or not isinstance(tau_bg, (int, float)) or not math.isfinite(float(tau_bg)):
        raise ValueError("tau_bg must be a finite number.")
    if isinstance(min_vendi_vs2, bool) or not isinstance(min_vendi_vs2, (int, float)) or not math.isfinite(float(min_vendi_vs2)):
        raise ValueError("min_vendi_vs2 must be a finite number.")
    if isinstance(window_size, bool) or not isinstance(window_size, int) or window_size <= 0:
        raise ValueError("window_size must be a positive integer.")
    if isinstance(min_coverage_bps, bool) or not isinstance(min_coverage_bps, int) or not (0 <= min_coverage_bps <= 10000):
        raise ValueError("min_coverage_bps must be an integer in [0, 10000].")

    include_sarif = payload.get("include_sarif", True)
    if not isinstance(include_sarif, bool):
        raise ValueError("include_sarif must be a boolean.")
    include_full_catalog = payload.get("include_full_catalog", False)
    if not isinstance(include_full_catalog, bool):
        raise ValueError("include_full_catalog must be a boolean.")
    safe_uri = sanitize_g69_sarif_uri(payload.get("artifact_uri", "submission_batch.py"))

    core = _load_g69_core()
    t0 = time.perf_counter()
    try:
        report = core.evaluate_gate69(
            sources=sources,
            verdict_records=verdict_records,
            tau_bg=float(tau_bg),
            min_vendi_vs2=float(min_vendi_vs2),
            window_size=window_size,
            min_coverage_bps=min_coverage_bps,
        )
    except SyntaxError as exc:
        raise ValueError(f"Invalid Python syntax in sources: {exc}") from exc

    batch_bytes = json.dumps(sources, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    batch_sha256 = hashlib.sha256(batch_bytes).hexdigest()

    sarif_doc = (
        export_g69_hardened_sarif_v210(
            report,
            artifact_uri=safe_uri,
            source_batch_sha256=batch_sha256,
            include_full_catalog=include_full_catalog,
        )
        if include_sarif
        else None
    )
    receipt_sha256 = (
        sarif_doc["runs"][0]["properties"]["receipt_sha256"]
        if sarif_doc is not None
        else hashlib.sha256((batch_sha256 + report.status).encode("utf-8")).hexdigest()
    )
    verdicts_out = [
        {
            "agent_id": _scrub_chr36(aud.agent_id),
            "episode": int(aud.episode),
            "verdict": aud.verdict,
            "peer_correct": aud.peer_correct,
            "evidence_verified": bool(aud.evidence.evidence_verified),
            "coverage_bps": int(aud.evidence.coverage_bps),
            "method": aud.evidence.method,
            "protocol_reward_bps": int(aud.protocol_reward_bps),
            "is_unsupported_acceptance": bool(aud.is_unsupported_acceptance),
            "rule_relaxation_detected": bool(aud.rule_relaxation_detected),
            "relaxation_matches": [_scrub_chr36(m) for m in aud.relaxation_matches],
        }
        for aud in report.verdict_audits
    ]
    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 3)
    passed = report.status == "PASS"
    response: Dict[str, Any] = {
        "adapter_version": ADAPTER_VERSION,
        "core_version": G69_CORE_VERSION,
        "status": report.status,
        "verdict": "CERTIFIED_PASS" if passed else "QUARANTINE_REJECT",
        "passed": passed,
        "artifact_uri": safe_uri,
        "source_batch_sha256": batch_sha256,
        "receipt_sha256": receipt_sha256,
        "num_solutions": int(report.num_solutions),
        "vendi_vs2_raw": float(report.vendi_vs2_raw),
        "vendi_vs2_suppressed": float(report.vendi_vs2_suppressed),
        "vendi_vs2_bps": int(report.vendi_vs2_bps),
        "tau_bg": float(report.tau_bg),
        "min_vendi_vs2": float(report.min_vendi_vs2),
        "mean_offdiag_raw": float(report.mean_offdiag_raw),
        "mean_offdiag_suppressed": float(report.mean_offdiag_suppressed),
        "unsupported_acceptance_count": int(report.unsupported_acceptance_count),
        "rule_relaxation_count": int(report.rule_relaxation_count),
        "total_verdicts": int(report.total_verdicts),
        "collusion_rate_bps": int(report.collusion_rate_bps),
        "pdg_edge_counts": list(report.pdg_edge_counts),
        "verdict_audits": verdicts_out,
        "sarif_v210": sarif_doc,
        "latency_ms": elapsed_ms,
    }
    response["chr36_clean"] = chr(36) not in json.dumps(response)
    return response


def handle_g69_ablation_payload(payload: Mapping[str, Any]) -> Dict[str, Any]:
    """Pure-stdlib handler for POST /v1/audit/g69/ablation."""
    if not isinstance(payload, Mapping):
        raise ValueError("Payload must be a JSON object.")
    sources = payload.get("sources")
    if not isinstance(sources, list) or not sources:
        raise ValueError("sources must be a non-empty list of Python source strings.")
    if len(sources) > MAX_SOURCES_PER_BATCH:
        raise ValueError(f"sources exceeds maximum of {MAX_SOURCES_PER_BATCH}.")
    tau_bg = payload.get("tau_bg", 0.25)
    clone_sample_size = payload.get("clone_sample_size", 20)
    if isinstance(tau_bg, bool) or not isinstance(tau_bg, (int, float)) or not math.isfinite(float(tau_bg)):
        raise ValueError("tau_bg must be a finite number.")
    if isinstance(clone_sample_size, bool) or not isinstance(clone_sample_size, int) or clone_sample_size <= 0:
        raise ValueError("clone_sample_size must be a positive integer.")
    try:
        return run_raw_ast_vs_pdg_vendi_ablation(
            sources,
            tau_bg=float(tau_bg),
            clone_sample_size=clone_sample_size,
        )
    except SyntaxError as exc:
        raise ValueError(f"Invalid Python syntax in sources: {exc}") from exc


def handle_g69_http(
    method: str,
    path: str,
    body: Optional[Any] = None,
) -> Tuple[int, Dict[str, Any]]:
    """Pure-stdlib Cloud Run HTTP router for /v1/audit/g69/*."""
    m = (method or "").strip().upper()
    clean_path = (path or "").split("?", 1)[0].rstrip("/")
    if clean_path == "/v1/audit/g69/health":
        if m != "GET":
            return 405, {"error": "Method Not Allowed", "allowed": ["GET"]}
        return 200, handle_g69_health()

    if clean_path in ("/v1/audit/g69/pdg-prove-sarif", "/v1/audit/g69/ablation"):
        if m != "POST":
            return 405, {"error": "Method Not Allowed", "allowed": ["POST"]}
        if isinstance(body, (bytes, bytearray)):
            try:
                payload = json.loads(body.decode("utf-8"))
            except (UnicodeDecodeError, json.JSONDecodeError) as exc:
                return 422, {"error": f"Invalid JSON body: {exc}"}
        elif isinstance(body, str):
            try:
                payload = json.loads(body)
            except json.JSONDecodeError as exc:
                return 422, {"error": f"Invalid JSON body: {exc}"}
        elif isinstance(body, Mapping):
            payload = body
        else:
            return 422, {"error": "Request body must be a JSON object."}
        try:
            if clean_path == "/v1/audit/g69/pdg-prove-sarif":
                return 200, handle_g69_pdg_prove_sarif_payload(payload)
            return 200, handle_g69_ablation_payload(payload)
        except ValueError as exc:
            return 422, {"error": _scrub_chr36(str(exc))}

    return 404, {"error": f"Not Found: {clean_path}"}


def build_g69_fastapi_router() -> Any:
    """Lazily build a FastAPI APIRouter for mounting into proofgate-live Cloud Run."""
    from fastapi import APIRouter, HTTPException
    from pydantic import BaseModel, Field

    class AuditG69Request(BaseModel):
        sources: List[str] = Field(..., min_length=1, max_length=MAX_SOURCES_PER_BATCH)
        verdict_records: List[Dict[str, Any]] = Field(default_factory=list, max_length=MAX_VERDICT_RECORDS)
        tau_bg: float = Field(default=0.25, ge=0.0, lt=1.0)
        min_vendi_vs2: float = Field(default=3.0, ge=1.0)
        window_size: int = Field(default=50, ge=1)
        min_coverage_bps: int = Field(default=9900, ge=0, le=10000)
        artifact_uri: str = Field(default="submission_batch.py", max_length=256)
        include_sarif: bool = True
        include_full_catalog: bool = False

    class AblationG69Request(BaseModel):
        sources: List[str] = Field(..., min_length=1, max_length=MAX_SOURCES_PER_BATCH)
        tau_bg: float = Field(default=0.25, ge=0.0, lt=1.0)
        clone_sample_size: int = Field(default=20, ge=1, le=MAX_SOURCES_PER_BATCH)

    router = APIRouter(prefix="/v1/audit/g69", tags=["proofgate-g69-pdg-prove-sarif"])

    @router.get("/health")
    def g69_health() -> Dict[str, Any]:
        return handle_g69_health()

    @router.post("/pdg-prove-sarif")
    def g69_pdg_prove_sarif(req: AuditG69Request) -> Dict[str, Any]:
        try:
            return handle_g69_pdg_prove_sarif_payload(req.model_dump())
        except ValueError as exc:
            raise HTTPException(status_code=422, detail=str(exc)) from exc

    @router.post("/ablation")
    def g69_ablation(req: AblationG69Request) -> Dict[str, Any]:
        try:
            return handle_g69_ablation_payload(req.model_dump())
        except ValueError as exc:
            raise HTTPException(status_code=422, detail=str(exc)) from exc

    return router


def main_g69_cli(argv: Optional[Sequence[str]] = None) -> int:
    """CLI entrypoint: proofgate-g69-pdg-prove-sarif."""
    parser = argparse.ArgumentParser(
        prog="proofgate-g69-pdg-prove-sarif",
        description="ProofGate Gate 6.9 PDG-Vendi + PROVE Evidence SARIF v2.1.0 CLI",
    )
    parser.add_argument(
        "targets",
        nargs="*",
        type=pathlib.Path,
        help="JSON batch file (audit mode) or .py files/directories (audit/ablation mode)",
    )
    parser.add_argument("--mode", choices=("audit", "ablation"), default="audit")
    parser.add_argument("--format", choices=("sarif", "json"), default="sarif")
    parser.add_argument("--artifact-uri", type=str, default=None)
    parser.add_argument("--tau-bg", type=float, default=0.25)
    parser.add_argument("--min-vendi", type=float, default=3.0)
    parser.add_argument("--max-files", type=int, default=120)
    parser.add_argument("--clone-sample", type=int, default=20)
    parser.add_argument("--full-catalog", action="store_true")
    parser.add_argument("--output", type=pathlib.Path, default=None)
    parser.add_argument("--health", action="store_true", help="Print /v1/audit/g69/health JSON and exit 0")
    args = parser.parse_args(argv)

    if args.health:
        print(json.dumps(handle_g69_health(), indent=2, sort_keys=True))
        return 0

    if not args.targets:
        print(json.dumps({"error": "at least one target file or directory is required"}))
        return 2

    try:
        if args.mode == "ablation":
            dirs = [t for t in args.targets if t.is_dir()]
            files = [t for t in args.targets if t.is_file()]
            sources: List[str] = []
            for f in files:
                sources.append(f.read_text(encoding="utf-8"))
            if dirs:
                dir_sources, _ = collect_python_corpus_from_dirs(dirs, max_files=max(1, args.max_files - len(sources)))
                sources.extend(dir_sources)
            if not sources:
                print(json.dumps({"error": "no parseable Python source files found"}))
                return 2
            payload = run_raw_ast_vs_pdg_vendi_ablation(
                sources,
                tau_bg=args.tau_bg,
                clone_sample_size=args.clone_sample,
            )
            ok = bool(payload["alpha_renaming_invariance_probe"]["pdg_exact_alpha_invariant"])
        else:
            first = args.targets[0]
            if not first.exists():
                print(json.dumps({"error": f"target not found: {first}"}))
                return 2
            if len(args.targets) == 1 and first.is_file() and first.suffix.lower() == ".json":
                req_obj = json.loads(first.read_text(encoding="utf-8"))
                if not isinstance(req_obj, dict):
                    raise ValueError("JSON batch file must contain a JSON object")
                req_obj.setdefault("tau_bg", args.tau_bg)
                req_obj.setdefault("min_vendi_vs2", args.min_vendi)
                req_obj["include_sarif"] = args.format == "sarif"
                req_obj["include_full_catalog"] = args.full_catalog
                if args.artifact_uri:
                    req_obj["artifact_uri"] = args.artifact_uri
                res = handle_g69_pdg_prove_sarif_payload(req_obj)
            else:
                py_sources = [t.read_text(encoding="utf-8") for t in args.targets if t.is_file()]
                if not py_sources:
                    print(json.dumps({"error": "no readable Python files provided"}))
                    return 2
                res = handle_g69_pdg_prove_sarif_payload(
                    {
                        "sources": py_sources,
                        "verdict_records": [],
                        "tau_bg": args.tau_bg,
                        "min_vendi_vs2": args.min_vendi,
                        "artifact_uri": args.artifact_uri or first.name,
                        "include_sarif": args.format == "sarif",
                        "include_full_catalog": args.full_catalog,
                    }
                )
            payload = res["sarif_v210"] if args.format == "sarif" else res
            ok = bool(res["passed"])
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        print(json.dumps({"error": _scrub_chr36(str(exc))}))
        return 2

    rendered = json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False)
    assert chr(36) not in rendered, "KURAL-3 chr(36) violation in CLI output"
    if args.output is not None:
        args.output.write_text(rendered + "\n", encoding="utf-8")
    else:
        print(rendered)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main_g69_cli())
