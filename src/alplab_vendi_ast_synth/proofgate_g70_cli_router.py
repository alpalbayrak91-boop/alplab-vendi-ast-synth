#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""ProofGate G70 CLI & proofgate-live /v1/audit/g70 + /v1/audit/g70/v71 Cloud Run Router (v6.3.1).

Task ID: IS-AKEREMP-17DAC6 & CEVAP TRT-858E9C89 | Topic: KONU-4-ONCU-ARGE-VITRIN
Upgrades ProofGate G70 router from vulnerable v7.0.0 core to scoped/charlex-safe
v7.1.0 core (`v631_g70_scoped_charlex_eg_vendi_sarif`), closing D1..D6 live on:
  - GET  /v1/audit/g70/health
  - POST /v1/audit/g70
  - POST /v1/audit/g70/eg
  - POST /v1/audit/g70/vendi
  - GET  /v1/audit/g70/v71/health
  - POST /v1/audit/g70/v71
  - POST /v1/audit/g70/v71/sarif

Zero external runtime dependencies for core handlers and CLI; lazy FastAPI/Pydantic
mounting; strictly 0 ASCII-36 bytes (KURAL-3).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import pathlib
import re
import time
import urllib.parse
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

from .v631_g70_scoped_charlex_eg_vendi_sarif import (
    CandidateFormulaV71,
    EntailmentGraphFrontierV71,
    ProofGateG70V71ScopedAuditor,
    dispatch_g70_v71_get,
    dispatch_g70_v71_post,
    handle_g70_v71_audit_payload,
    handle_g70_v71_health,
    sherman_morrison_leverage_select,
    v71_g70_gate_score_bps,
    zero_preserving_vendi_vs2_and_dissent,
)

ADAPTER_VERSION = "6.3.1"
G70_CORE_VERSION = "7.1.0"
SARIF_SCHEMA_URL = (
    "https://raw.githubusercontent.com/oasis-tcs/sarif-spec/main/"
    "sarif-2.1/schema/sarif-schema-2.1.0.json"
)
TOOL_INFO_URI = "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth"
MAX_LEAN_SOURCE_BYTES = 131072
MAX_EG_CANDIDATES = 128
MAX_VENDI_DIM = 64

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

G70_RULE_CATALOG: Mapping[str, Dict[str, Any]] = {
    "G70-DEBRUIJN-SCOPE": {
        "category": "scope_stack",
        "taint_level": 3,
        "level": "error",
        "desc": "De Bruijn index exceeds active per-declaration Lean 4 binder depth.",
        "help": "Bind all referenced De Bruijn indices inside an enclosing lambda/forall/theorem binder.",
    },
    "G70-VACUOUS-GOAL": {
        "category": "vacuous_hypothesis",
        "taint_level": 3,
        "level": "error",
        "desc": "Detects single- or multi-line vacuous Lean 4 theorem targets (True or False -> ...).",
        "help": "State a non-vacuous theorem conclusion without a contradictory False antecedent.",
    },
    "G70-JUNK-TSUM": {
        "category": "junk_value",
        "taint_level": 2,
        "level": "error",
        "desc": "Detects unguarded tsum / Unicode tsum without Summable or HasSum witness in declaration scope.",
        "help": "Provide an explicit Summable or HasSum hypothesis for the summand.",
    },
    "G70-POLY-ZERO": {
        "category": "junk_value",
        "taint_level": 2,
        "level": "error",
        "desc": "Detects Polynomial.natDegree/leadingCoeff/degree without p != 0 or Monic guard in declaration scope.",
        "help": "Add a non-zero (p != 0) or Monic premise for the polynomial variable.",
    },
    "G70-NAT-SUB-UNDERFLOW": {
        "category": "junk_value",
        "taint_level": 2,
        "level": "error",
        "desc": "Detects unguarded Nat.sub lhs rhs without rhs <= lhs ordering guard in declaration scope.",
        "help": "Prove rhs <= lhs before applying truncated Nat.sub.",
    },
    "G70-DIV-BY-ZERO": {
        "category": "junk_value",
        "taint_level": 2,
        "level": "error",
        "desc": "Detects literal / 0 or division by an unguarded denominator variable in declaration scope.",
        "help": "Add a non-zero or strict positivity guard (0 < d or d != 0) for the denominator.",
    },
    "G70-LOG-NONPOS": {
        "category": "junk_value",
        "taint_level": 2,
        "level": "error",
        "desc": "Detects Real.log applied to an argument lacking a positivity guard in declaration scope.",
        "help": "Add an explicit 0 < x positivity premise before calling Real.log x.",
    },
    "G70-INTERVAL-CONTRADICTION": {
        "category": "vacuous_hypothesis",
        "taint_level": 3,
        "level": "error",
        "desc": "Detects per-declaration contradictory bidirectional, Nat>=0, or equality interval bounds.",
        "help": "Ensure numeric hypotheses admit at least one witness in the declared domain.",
    },
    "G70-EG-AMBIGUITY-RESIDUE": {
        "category": "entailment_graph",
        "taint_level": 2,
        "level": "warning",
        "desc": "Strict-bitmask Entailment Graph ambiguity residue (AND N*) \\ (OR S*) is non-empty.",
        "help": "Refine sufficient/necessary candidate specifications to close unresolved worlds.",
    },
    "G70-ENSEMBLE-HOMOGENIZATION": {
        "category": "vendi_diversity",
        "taint_level": 2,
        "level": "warning",
        "desc": "Ensemble homogenization detected via Zero-Preserving Vendi VS_2 threshold.",
        "help": "Select diverse candidates using Sherman-Morrison leverage scores and high-dissent models.",
    },
}


def _scrub_chr36(text: str) -> str:
    return text.replace(chr(36), "USD_") if chr(36) in text else text


def sanitize_g70_sarif_uri(uri: Any, *, fallback: str = "snippet.lean") -> str:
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


def compute_g70_collision_free_fingerprint(
    artifact_uri: str,
    rule_id: str,
    line_no: int,
    severity: str,
    detail: str,
) -> str:
    payload = json.dumps(
        [artifact_uri, rule_id, int(line_no), severity, detail],
        separators=(",", ":"),
        ensure_ascii=True,
    ).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()[:32]


class _V71CoreNamespace:
    ProofGateG70LeanAuditor = ProofGateG70V71ScopedAuditor
    EntailmentGraphFrontier = EntailmentGraphFrontierV71
    CandidateFormula = CandidateFormulaV71
    zero_preserving_vendi_vs2_and_dissent = staticmethod(zero_preserving_vendi_vs2_and_dissent)
    sherman_morrison_leverage_select = staticmethod(sherman_morrison_leverage_select)


def _load_g70_core() -> Any:
    return _V71CoreNamespace


def proofgate_g70_strict_gate_bps(
    hard_ok: Any,
    ast_clean_bps: Any,
    eg_tight_bps: Any,
    vs2_bps: Any,
    dissent_bps: Any,
) -> int:
    """Zero-dunder strict-int supermodular gate for ProofGate G70."""
    if (
        type(hard_ok) is not int
        or type(ast_clean_bps) is not int
        or type(eg_tight_bps) is not int
        or type(vs2_bps) is not int
        or type(dissent_bps) is not int
    ):
        return -30000
    if (
        hard_ok < 0
        or hard_ok > 1
        or ast_clean_bps < 0
        or ast_clean_bps > 10000
        or eg_tight_bps < 0
        or eg_tight_bps > 10000
        or vs2_bps < 0
        or vs2_bps > 100000
        or dissent_bps < 0
        or dissent_bps > 10000
    ):
        return -29000
    if (
        hard_ok == 0
        or ast_clean_bps < 8000
        or eg_tight_bps < 7000
        or vs2_bps < 30000
        or dissent_bps < 2000
    ):
        return -28000
    da = ast_clean_bps - 8000
    de = eg_tight_bps - 7000
    dv = vs2_bps - 30000
    dd = dissent_bps - 2000
    num = (
        1500 * da
        + 1000 * de
        + 40 * dv
        + 300 * dd
        + 2 * (da * de)
        + (da * dd)
        + (de * dd)
    )
    score = 4000 + num // 100000
    return 10000 if score > 10000 else score


def _build_g70_sarif_rules(rule_ids: Sequence[str]) -> List[Dict[str, Any]]:
    rules: List[Dict[str, Any]] = []
    for rid in sorted(set(rule_ids)):
        meta = G70_RULE_CATALOG.get(
            rid,
            {
                "category": "unknown",
                "taint_level": 2,
                "level": "error",
                "desc": f"ProofGate G70 rule {rid}.",
                "help": "Inspect the flagged Lean 4 declaration and restore required soundness guards.",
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


def export_g70_hardened_sarif_v210(
    artifact_uri: str,
    audit_report: Any,
    *,
    source_sha256: str = "",
    eg_report: Optional[Any] = None,
    vendi_report: Optional[Mapping[str, Any]] = None,
    include_full_catalog: bool = False,
) -> Dict[str, Any]:
    safe_uri = sanitize_g70_sarif_uri(artifact_uri, fallback="snippet.lean")
    results: List[Dict[str, Any]] = []
    emitted_ids: List[str] = []

    for f in audit_report.findings:
        emitted_ids.append(f.rule_id)
        detail_clean = _scrub_chr36(str(f.detail))
        fp = compute_g70_collision_free_fingerprint(
            safe_uri, f.rule_id, int(f.line_no), str(f.severity), detail_clean
        )
        meta = G70_RULE_CATALOG.get(f.rule_id, {})
        props: Dict[str, Any] = {
            "category": str(meta.get("category", "junk_value")),
            "taint_level": int(meta.get("taint_level", 2)),
        }
        decl_name = getattr(f, "declaration", None)
        if decl_name:
            props["declaration"] = _scrub_chr36(str(decl_name))
        results.append(
            {
                "ruleId": f.rule_id,
                "level": str(f.severity),
                "message": {"text": detail_clean},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": safe_uri},
                            "region": {"startLine": max(1, int(f.line_no))},
                        }
                    }
                ],
                "partialFingerprints": {"proofgateG70Canonical/v1": fp},
                "properties": props,
            }
        )

    if eg_report is not None and not eg_report.is_tight:
        rid = "G70-EG-AMBIGUITY-RESIDUE"
        emitted_ids.append(rid)
        msg = _scrub_chr36(
            f"Entailment Graph ambiguity residue non-empty: "
            f"{eg_report.ambiguity_residue_size}/{eg_report.universe_bits} worlds unresolved "
            f"(S*={eg_report.sufficient_frontier}, N*={eg_report.necessary_frontier})"
        )
        fp = compute_g70_collision_free_fingerprint(safe_uri, rid, 1, "warning", msg)
        results.append(
            {
                "ruleId": rid,
                "level": "warning",
                "message": {"text": msg},
                "locations": [{"physicalLocation": {"artifactLocation": {"uri": safe_uri}}}],
                "partialFingerprints": {"proofgateG70Canonical/v1": fp},
                "properties": {"category": "entailment_graph", "taint_level": 2},
            }
        )

    if vendi_report is not None and vendi_report.get("homogenization_alert"):
        rid = "G70-ENSEMBLE-HOMOGENIZATION"
        emitted_ids.append(rid)
        msg = _scrub_chr36(
            f"Ensemble homogenization detected: VS_2={vendi_report.get('vs2')} "
            f"across active_count={vendi_report.get('active_count')}; "
            f"most_divergent_index={vendi_report.get('most_divergent_index')}"
        )
        fp = compute_g70_collision_free_fingerprint(safe_uri, rid, 1, "warning", msg)
        results.append(
            {
                "ruleId": rid,
                "level": "warning",
                "message": {"text": msg},
                "locations": [{"physicalLocation": {"artifactLocation": {"uri": safe_uri}}}],
                "partialFingerprints": {"proofgateG70Canonical/v1": fp},
                "properties": {"category": "vendi_diversity", "taint_level": 2},
            }
        )

    catalog_ids = list(G70_RULE_CATALOG.keys()) if include_full_catalog else emitted_ids
    run_props: Dict[str, Any] = {
        "adapter_version": ADAPTER_VERSION,
        "g70_core_version": G70_CORE_VERSION,
        "sarif_schema_uri": SARIF_SCHEMA_URL,
        "artifact_uri": safe_uri,
        "source_sha256": source_sha256,
        "passed": bool(audit_report.passed),
        "catalog_rule_count": len(G70_RULE_CATALOG),
        "findings_count": len(results),
    }
    sarif: Dict[str, Any] = {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-G70-V71-Scoped-CharLex-EG-Vendi",
                        "version": ADAPTER_VERSION,
                        "informationUri": TOOL_INFO_URI,
                        "rules": _build_g70_sarif_rules(catalog_ids),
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


def handle_g70_health() -> Dict[str, Any]:
    return {
        "status": "ok",
        "service": "proofgate-live",
        "endpoint": "/v1/audit/g70",
        "v71_endpoint": "/v1/audit/g70/v71",
        "adapter_version": ADAPTER_VERSION,
        "core_version": G70_CORE_VERSION,
        "core_source": "alplab_vendi_ast_synth.v631_g70_scoped_charlex_eg_vendi_sarif",
        "rule_count": len(G70_RULE_CATALOG),
        "rules": sorted(G70_RULE_CATALOG.keys()),
        "sarif_version": "2.1.0",
        "zero_external_deps": True,
        "chr36_clean": True,
    }


def handle_g70_eg_payload(payload: Mapping[str, Any]) -> Dict[str, Any]:
    if not isinstance(payload, Mapping):
        raise ValueError("Payload must be a JSON object.")
    universe_bits = payload.get("universe_bits")
    if isinstance(universe_bits, bool) or not isinstance(universe_bits, int) or not (1 <= universe_bits <= 64):
        raise ValueError("universe_bits must be an integer in [1, 64].")
    intent_mask = payload.get("intent_mask")
    if isinstance(intent_mask, bool) or not isinstance(intent_mask, int):
        raise ValueError("intent_mask must be an integer bitmask.")
    raw_cands = payload.get("candidates")
    if not isinstance(raw_cands, list) or not raw_cands:
        raise ValueError("candidates must be a non-empty list.")
    if len(raw_cands) > MAX_EG_CANDIDATES:
        raise ValueError(f"candidates exceeds maximum of {MAX_EG_CANDIDATES}.")

    core = _load_g70_core()
    cands = []
    for idx, item in enumerate(raw_cands):
        if not isinstance(item, Mapping):
            raise ValueError(f"candidates[{idx}] must be an object.")
        cid = item.get("candidate_id")
        msrc = item.get("model_source", "unknown")
        tmask = item.get("truth_mask")
        if not isinstance(cid, str) or not cid.strip():
            raise ValueError(f"candidates[{idx}].candidate_id must be a non-empty string.")
        if not isinstance(msrc, str):
            raise ValueError(f"candidates[{idx}].model_source must be a string.")
        if isinstance(tmask, bool) or not isinstance(tmask, int):
            raise ValueError(f"candidates[{idx}].truth_mask must be an integer.")
        cands.append(
            core.CandidateFormula(
                candidate_id=_scrub_chr36(cid),
                model_source=_scrub_chr36(msrc),
                truth_mask=tmask,
                lean_snippet=_scrub_chr36(str(item.get("lean_snippet", ""))),
            )
        )

    t0 = time.perf_counter()
    eg = core.EntailmentGraphFrontier(universe_bits)
    rep = eg.evaluate(intent_mask, cands)
    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 3)
    tight_bps = int(round(10000.0 * (1.0 - rep.ambiguity_residue_size / float(universe_bits))))
    out: Dict[str, Any] = {
        "adapter_version": ADAPTER_VERSION,
        "core_version": G70_CORE_VERSION,
        "universe_bits": rep.universe_bits,
        "sufficient_frontier": rep.sufficient_frontier,
        "necessary_frontier": rep.necessary_frontier,
        "ambiguity_residue_mask": rep.ambiguity_residue_mask,
        "ambiguity_residue_size": rep.ambiguity_residue_size,
        "is_tight": rep.is_tight,
        "is_sound_bracket": rep.is_sound_bracket,
        "eg_tight_bps": tight_bps,
        "latency_ms": elapsed_ms,
    }
    out["chr36_clean"] = chr(36) not in json.dumps(out)
    return out


def handle_g70_vendi_payload(payload: Mapping[str, Any]) -> Dict[str, Any]:
    if not isinstance(payload, Mapping):
        raise ValueError("Payload must be a JSON object.")
    kernel_matrix = payload.get("kernel_matrix")
    if not isinstance(kernel_matrix, list) or not kernel_matrix:
        raise ValueError("kernel_matrix must be a non-empty square matrix.")
    if len(kernel_matrix) > MAX_VENDI_DIM:
        raise ValueError(f"kernel_matrix dimension exceeds maximum {MAX_VENDI_DIM}.")
    norms_sq = payload.get("norms_sq")
    homog_thr = payload.get("homogenization_threshold", 2.0)
    if isinstance(homog_thr, bool) or not isinstance(homog_thr, (int, float)) or not math.isfinite(float(homog_thr)):
        raise ValueError("homogenization_threshold must be a finite number.")

    core = _load_g70_core()
    t0 = time.perf_counter()
    vendi = core.zero_preserving_vendi_vs2_and_dissent(
        kernel_matrix,
        norms_sq=norms_sq,
        homogenization_threshold=float(homog_thr),
    )

    lev_selected: Optional[List[int]] = None
    lev_gains: Optional[List[float]] = None
    if "features" in payload and payload["features"] is not None:
        feats = payload["features"]
        k_sel = payload.get("k", min(3, len(feats) if isinstance(feats, list) else 1))
        ridge = payload.get("ridge", 1e-2)
        lev_selected, lev_gains = core.sherman_morrison_leverage_select(feats, k=k_sel, ridge=ridge)

    vs2_val = float(vendi["vs2"])
    vs2_bps = min(100000, max(0, int(round(vs2_val * 10000.0))))
    dissent_scores = vendi.get("dissent_scores", [])
    max_dissent = max((float(x) for x in dissent_scores), default=0.0)
    dissent_bps = min(10000, max(0, int(round(max_dissent * 10000.0))))
    gate_bps = proofgate_g70_strict_gate_bps(
        payload.get("hard_ok", 1),
        payload.get("ast_clean_bps", 10000),
        payload.get("eg_tight_bps", 10000),
        vs2_bps,
        dissent_bps,
    )
    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 3)
    out: Dict[str, Any] = {
        "adapter_version": ADAPTER_VERSION,
        "core_version": G70_CORE_VERSION,
        "vendi": vendi,
        "leverage_selected": lev_selected,
        "leverage_gains": lev_gains,
        "vs2_bps": vs2_bps,
        "dissent_bps": dissent_bps,
        "gate_bps": gate_bps,
        "gate_passed": gate_bps >= 4000,
        "latency_ms": elapsed_ms,
    }
    out["chr36_clean"] = chr(36) not in json.dumps(out)
    return out


def handle_g70_audit_payload(payload: Mapping[str, Any]) -> Dict[str, Any]:
    if not isinstance(payload, Mapping):
        raise ValueError("Payload must be a JSON object.")
    lean_source = payload.get("lean_source")
    if not isinstance(lean_source, str) or not lean_source.strip():
        raise ValueError("lean_source must be a non-empty string.")
    if len(lean_source.encode("utf-8")) > MAX_LEAN_SOURCE_BYTES:
        raise ValueError(f"lean_source exceeds {MAX_LEAN_SOURCE_BYTES} byte limit.")
    include_sarif = payload.get("include_sarif", True)
    if not isinstance(include_sarif, bool):
        raise ValueError("include_sarif must be a boolean.")
    include_full_catalog = payload.get("include_full_catalog", False)
    if not isinstance(include_full_catalog, bool):
        raise ValueError("include_full_catalog must be a boolean.")
    safe_uri = sanitize_g70_sarif_uri(payload.get("artifact_uri", "snippet.lean"), fallback="snippet.lean")

    core = _load_g70_core()
    t0 = time.perf_counter()
    auditor = core.ProofGateG70LeanAuditor()
    audit_report = auditor.audit(lean_source)

    eg_report_obj: Optional[Any] = None
    eg_dict: Optional[Dict[str, Any]] = None
    if payload.get("entailment_graph") is not None:
        eg_dict = handle_g70_eg_payload(payload["entailment_graph"])
        eg_cfg = payload["entailment_graph"]
        cands = [
            core.CandidateFormula(
                candidate_id=_scrub_chr36(c["candidate_id"]),
                model_source=_scrub_chr36(str(c.get("model_source", "unknown"))),
                truth_mask=int(c["truth_mask"]),
            )
            for c in eg_cfg["candidates"]
        ]
        eg_report_obj = core.EntailmentGraphFrontier(int(eg_cfg["universe_bits"])).evaluate(
            int(eg_cfg["intent_mask"]), cands
        )

    vendi_dict: Optional[Dict[str, Any]] = None
    vendi_inner: Optional[Mapping[str, Any]] = None
    if payload.get("vendi_eval") is not None:
        vendi_dict = handle_g70_vendi_payload(payload["vendi_eval"])
        vendi_inner = vendi_dict["vendi"]

    source_sha256 = hashlib.sha256(lean_source.encode("utf-8")).hexdigest()
    sarif_doc = (
        export_g70_hardened_sarif_v210(
            safe_uri,
            audit_report,
            source_sha256=source_sha256,
            eg_report=eg_report_obj,
            vendi_report=vendi_inner,
            include_full_catalog=include_full_catalog,
        )
        if include_sarif
        else None
    )
    receipt_sha256 = (
        sarif_doc["runs"][0]["properties"]["receipt_sha256"]
        if sarif_doc is not None
        else hashlib.sha256((source_sha256 + str(audit_report.passed)).encode("utf-8")).hexdigest()
    )
    findings_out = []
    for f in audit_report.findings:
        item: Dict[str, Any] = {
            "rule_id": f.rule_id,
            "severity": f.severity,
            "line_no": int(f.line_no),
            "detail": _scrub_chr36(str(f.detail)),
            "category": str(G70_RULE_CATALOG.get(f.rule_id, {}).get("category", "junk_value")),
        }
        decl_name = getattr(f, "declaration", None)
        if decl_name:
            item["declaration"] = _scrub_chr36(str(decl_name))
        findings_out.append(item)

    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 3)
    response: Dict[str, Any] = {
        "adapter_version": ADAPTER_VERSION,
        "core_version": G70_CORE_VERSION,
        "verdict": "CERTIFIED_PASS" if audit_report.passed else "QUARANTINE_REJECT",
        "passed": bool(audit_report.passed),
        "artifact_uri": safe_uri,
        "source_sha256": source_sha256,
        "receipt_sha256": receipt_sha256,
        "stats": dict(audit_report.stats),
        "findings_count": len(findings_out),
        "findings": findings_out,
        "entailment_graph": eg_dict,
        "vendi_eval": vendi_dict,
        "sarif_v210": sarif_doc,
        "latency_ms": elapsed_ms,
    }
    response["chr36_clean"] = chr(36) not in json.dumps(response)
    return response


def handle_g70_http(
    method: str,
    path: str,
    body: Optional[Any] = None,
) -> Tuple[int, Dict[str, Any]]:
    """Pure-stdlib Cloud Run HTTP router for /v1/audit/g70/* and /v1/audit/g70/v71/*."""
    m = (method or "").strip().upper()
    clean_path = (path or "").split("?", 1)[0].rstrip("/")
    if clean_path == "/v1/audit/g70/health":
        if m != "GET":
            return 405, {"error": "Method Not Allowed", "allowed": ["GET"]}
        return 200, handle_g70_health()

    if clean_path == "/v1/audit/g70/v71/health":
        if m != "GET":
            return 405, {"error": "Method Not Allowed", "allowed": ["GET"]}
        v71_h = dispatch_g70_v71_get(clean_path)
        assert v71_h is not None
        return v71_h

    if clean_path in (
        "/v1/audit/g70",
        "/v1/audit/g70/eg",
        "/v1/audit/g70/vendi",
        "/v1/audit/g70/v71",
        "/v1/audit/g70/v71/sarif",
    ):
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

        if clean_path in ("/v1/audit/g70/v71", "/v1/audit/g70/v71/sarif"):
            v71_res = dispatch_g70_v71_post(clean_path, payload)
            assert v71_res is not None
            return v71_res[0], v71_res[2]

        try:
            if clean_path == "/v1/audit/g70":
                return 200, handle_g70_audit_payload(payload)
            if clean_path == "/v1/audit/g70/eg":
                return 200, handle_g70_eg_payload(payload)
            return 200, handle_g70_vendi_payload(payload)
        except ValueError as exc:
            return 422, {"error": _scrub_chr36(str(exc))}

    return 404, {"error": f"Not Found: {clean_path}"}


def build_g70_fastapi_router() -> Any:
    """Lazily build a FastAPI APIRouter for mounting into proofgate-live Cloud Run (/v1/audit/g70/*)."""
    from fastapi import APIRouter, HTTPException
    from pydantic import BaseModel, Field

    class AuditG70Request(BaseModel):
        lean_source: str = Field(..., min_length=1, max_length=MAX_LEAN_SOURCE_BYTES)
        artifact_uri: str = Field(default="snippet.lean", max_length=256)
        include_sarif: bool = True
        include_full_catalog: bool = False
        entailment_graph: Optional[Dict[str, Any]] = None
        vendi_eval: Optional[Dict[str, Any]] = None

    class AuditG70V71Request(BaseModel):
        lean_code: str = Field(default="", max_length=MAX_LEAN_SOURCE_BYTES)
        artifact_uri: str = Field(default="input.lean", max_length=256)
        entailment_graph: Optional[Dict[str, Any]] = None
        kernel_matrix: Optional[List[List[float]]] = None
        norms_sq: Optional[List[float]] = None
        homogenization_threshold: float = 2.0

    class EgG70Request(BaseModel):
        universe_bits: int = Field(..., ge=1, le=64)
        intent_mask: int = Field(..., ge=0)
        candidates: List[Dict[str, Any]] = Field(..., min_length=1, max_length=MAX_EG_CANDIDATES)

    class VendiG70Request(BaseModel):
        kernel_matrix: List[List[float]] = Field(..., min_length=1, max_length=MAX_VENDI_DIM)
        norms_sq: Optional[List[float]] = None
        homogenization_threshold: float = 2.0
        features: Optional[List[List[float]]] = None
        k: Optional[int] = None
        ridge: float = 1e-2
        hard_ok: int = 1
        ast_clean_bps: int = 10000
        eg_tight_bps: int = 10000

    router = APIRouter(prefix="/v1/audit/g70", tags=["proofgate-g70-sarif"])

    @router.get("/health")
    def g70_health() -> Dict[str, Any]:
        return handle_g70_health()

    @router.post("")
    def g70_audit(req: AuditG70Request) -> Dict[str, Any]:
        try:
            return handle_g70_audit_payload(req.model_dump())
        except ValueError as exc:
            raise HTTPException(status_code=422, detail=str(exc)) from exc

    @router.post("/eg")
    def g70_eg(req: EgG70Request) -> Dict[str, Any]:
        try:
            return handle_g70_eg_payload(req.model_dump())
        except ValueError as exc:
            raise HTTPException(status_code=422, detail=str(exc)) from exc

    @router.post("/vendi")
    def g70_vendi(req: VendiG70Request) -> Dict[str, Any]:
        try:
            return handle_g70_vendi_payload(req.model_dump())
        except ValueError as exc:
            raise HTTPException(status_code=422, detail=str(exc)) from exc

    @router.get("/v71/health")
    def g70_v71_health() -> Dict[str, Any]:
        return handle_g70_v71_health()

    @router.post("/v71")
    def g70_v71_audit(req: AuditG70V71Request) -> Dict[str, Any]:
        st, body = handle_g70_v71_audit_payload(req.model_dump())
        if st != 200:
            raise HTTPException(status_code=st, detail=body.get("error", "Invalid G70 v7.1 request"))
        return body

    @router.post("/v71/sarif")
    def g70_v71_sarif(req: AuditG70V71Request) -> Dict[str, Any]:
        st, body = handle_g70_v71_audit_payload(req.model_dump())
        if st != 200:
            raise HTTPException(status_code=st, detail=body.get("error", "Invalid G70 v7.1 request"))
        return body["sarif_v210"]

    return router


def main_g70_cli(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="proofgate-g70-eg-lev-dissent-sarif",
        description="ProofGate G70 v7.1 Scoped Entailment-Graph / Leverage / Dissent / Vendi SARIF v2.1.0 CLI",
    )
    parser.add_argument("target", nargs="?", type=pathlib.Path, help="Path to .lean or .json input file")
    parser.add_argument("--mode", choices=("audit", "eg", "vendi"), default="audit")
    parser.add_argument("--format", choices=("sarif", "json"), default="sarif")
    parser.add_argument("--artifact-uri", type=str, default=None)
    parser.add_argument("--full-catalog", action="store_true")
    parser.add_argument("--output", type=pathlib.Path, default=None)
    parser.add_argument("--health", action="store_true", help="Print /v1/audit/g70/health JSON and exit 0")
    args = parser.parse_args(argv)

    if args.health:
        print(json.dumps(handle_g70_health(), indent=2, sort_keys=True))
        return 0
    if args.target is None or not args.target.is_file():
        print(json.dumps({"error": "target file is required and must exist"}))
        return 2

    raw_text = args.target.read_text(encoding="utf-8")
    uri_arg = args.artifact_uri or args.target.name
    try:
        if args.mode == "audit":
            res = handle_g70_audit_payload(
                {
                    "lean_source": raw_text,
                    "artifact_uri": uri_arg,
                    "include_sarif": args.format == "sarif",
                    "include_full_catalog": args.full_catalog,
                }
            )
            payload = res["sarif_v210"] if args.format == "sarif" else res
            ok = bool(res["passed"])
        elif args.mode == "eg":
            parsed = json.loads(raw_text)
            res = handle_g70_eg_payload(parsed)
            payload = res
            ok = bool(res["is_tight"] and res["is_sound_bracket"])
        else:
            parsed = json.loads(raw_text)
            res = handle_g70_vendi_payload(parsed)
            payload = res
            ok = bool(res["gate_passed"])
    except (ValueError, json.JSONDecodeError) as exc:
        print(json.dumps({"error": _scrub_chr36(str(exc))}))
        return 2

    rendered = json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False)
    assert chr(36) not in rendered, "KURAL-3 chr(36) violation in CLI output"
    if args.output is not None:
        args.output.write_text(rendered + "\n", encoding="utf-8")
    else:
        print(rendered)
    return 0 if ok else 1


__all__ = [
    "ADAPTER_VERSION",
    "G70_CORE_VERSION",
    "G70_RULE_CATALOG",
    "build_g70_fastapi_router",
    "compute_g70_collision_free_fingerprint",
    "dispatch_g70_v71_get",
    "dispatch_g70_v71_post",
    "export_g70_hardened_sarif_v210",
    "handle_g70_audit_payload",
    "handle_g70_eg_payload",
    "handle_g70_health",
    "handle_g70_http",
    "handle_g70_v71_audit_payload",
    "handle_g70_v71_health",
    "handle_g70_vendi_payload",
    "main_g70_cli",
    "proofgate_g70_strict_gate_bps",
    "sanitize_g70_sarif_uri",
    "v71_g70_gate_score_bps",
]


if __name__ == "__main__":
    raise SystemExit(main_g70_cli())
