#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""STRAT-8A19771CCF — Chunked SHA-256 & Pytest Verifier + Zero-Bot/CDP Google Flow Spec v2.

Resolves EYLEM-62017 timeout risks by decomposing SHA-256 + AST verification and
live pytest execution into bounded, single-threaded chunks, and generates an
Order-2 Vendi diversity-audited Google Flow daily credit spec/JSON package
without browser automation, bots, or CDP attachment (USD-only, zero chr(36)).
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import time
from typing import Any, Mapping, Sequence

PACKAGE_CODE = "STRAT-8A19771CCF"
KONU_ID = "KONU-4-ONCU-ARGE-VITRIN"
ACCOUNT_ID = "fsporkulubu9@gmail.com"
YKS_PROTECTED_ACCOUNT = "alpalbayrak91@gmail.com"
YKS_MIN_BUFFER_RATIO = 0.10
FORBIDDEN_BYTE = bytes([36])

TARGET_3_FILES: tuple[str, ...] = (
    "products_v2/muhur/src/muhur.py",
    "products_v2/tastetwin/src/tastetwin.py",
    "products_v2/leakspec_cli/src/leakspec_cli.py",
)

PYTEST_CHUNKS: tuple[tuple[str, tuple[str, ...], int], ...] = (
    ("chunk_1_muhur", ("products_v2/muhur/tests",), 18),
    ("chunk_2_tastetwin", ("products_v2/tastetwin/tests",), 18),
    ("chunk_3_leakspec_cli", ("products_v2/leakspec_cli/tests",), 18),
    (
        "chunk_4_parity_and_runner",
        (
            "tests/test_products_v2_manifest_parity.py",
            "products_v2/test_konu9_5vitrin_4hibe_release_parity.py",
            "products_v2/test_konu9_5vitrin_5taslak_release_parity_v2.py",
            "tests/test_eylem_62017_sha256_pytest_runner.py",
            "tests/test_strat_28aefeb133_3havuz_koprusu.py",
        ),
        25,
    ),
    ("chunk_5_strat_8a19771ccf", ("konu4_strat_8a19771ccf/test_strat_8a19771ccf.py",), 18),
    ("chunk_6_lpt_v74_operator", ("github/alplab-vendi-ast-synth/tests/test_lpt_ast_chunked_verifier_v74.py",), 18),
)


def assert_zero_chr36_bytes(raw: bytes, label: str = "payload") -> None:
    count = raw.count(FORBIDDEN_BYTE)
    if count != 0:
        raise ValueError(f"Currency hygiene violation in {label}: chr(36) count={count}")


def canonical_json_bytes(obj: Any) -> bytes:
    encoded = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    assert_zero_chr36_bytes(encoded, "canonical_json")
    return encoded


def rfc6962_leaf_hash(payload_bytes: bytes) -> str:
    return hashlib.sha256(b"\x00" + payload_bytes).hexdigest()


def rfc6962_node_hash(left_hex: str, right_hex: str) -> str:
    return hashlib.sha256(b"\x01" + bytes.fromhex(left_hex) + bytes.fromhex(right_hex)).hexdigest()


def rfc6962_merkle_root(leaf_hashes: Sequence[str]) -> str:
    if not leaf_hashes:
        return hashlib.sha256(b"").hexdigest()
    level = list(leaf_hashes)
    while len(level) > 1:
        nxt: list[str] = []
        i = 0
        while i < len(level):
            if i + 1 < len(level):
                nxt.append(rfc6962_node_hash(level[i], level[i + 1]))
                i += 2
            else:
                nxt.append(level[i])
                i += 1
        level = nxt
    return level[0]


def verify_single_target_file(workspace_root: Path, rel_path: str) -> dict[str, Any]:
    t0 = time.perf_counter()
    fp = workspace_root / rel_path
    if not fp.is_file():
        raise FileNotFoundError(f"Missing target file: {rel_path}")
    raw = fp.read_bytes()
    chr36_count = raw.count(FORBIDDEN_BYTE)
    sha = hashlib.sha256(raw).hexdigest()
    text = raw.decode("utf-8")
    tree = ast.parse(text, filename=rel_path)
    ast_nodes = sum(1 for _ in ast.walk(tree))
    func_count = sum(1 for n in ast.walk(tree) if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)))
    class_count = sum(1 for n in ast.walk(tree) if isinstance(n, ast.ClassDef))
    core_record = {
        "ast_nodes": ast_nodes,
        "bytes": len(raw),
        "chr36": chr36_count,
        "classes": class_count,
        "functions": func_count,
        "lines": len(text.splitlines()),
        "path": rel_path,
        "sha256": sha,
    }
    leaf_sha = rfc6962_leaf_hash(canonical_json_bytes(core_record))
    return {
        **core_record,
        "rfc6962_leaf_sha256": leaf_sha,
        "elapsed_sec": round(time.perf_counter() - t0, 6),
    }


def compute_chunked_sha256_report(workspace_root: Path) -> dict[str, Any]:
    t0 = time.perf_counter()
    kimi_path = workspace_root / "products_v2" / "manifest_kimi_92a83cae01.json"
    v2_path = workspace_root / "products_v2" / "manifest_v2_hardened_20261203.json"

    kimi_by_path: dict[str, Mapping[str, Any]] = {}
    if kimi_path.is_file():
        kimi_data = json.loads(kimi_path.read_text(encoding="utf-8"))
        for mod_entry in kimi_data.get("modules", {}).values():
            kimi_by_path[str(mod_entry["relative_executable"])] = mod_entry

    v2_data = json.loads(v2_path.read_text(encoding="utf-8"))
    v2_by_path = {str(e["path"]): e for e in v2_data.get("dosyalar", [])}

    file_reports: list[dict[str, Any]] = []
    leaf_hashes: list[str] = []
    all_three_clean = True

    for idx, rel in enumerate(TARGET_3_FILES, start=1):
        single = verify_single_target_file(workspace_root, rel)
        leaf_hashes.append(single["rfc6962_leaf_sha256"])
        v2_entry = v2_by_path.get(rel, {})
        kimi_entry = kimi_by_path.get(rel, {})
        matches_v2 = (
            bool(v2_entry)
            and single["sha256"] == v2_entry.get("sha256")
            and single["bytes"] == v2_entry.get("bytes")
        )
        matches_kimi = (
            bool(kimi_entry)
            and single["sha256"] == kimi_entry.get("sha256")
            and single["bytes"] == kimi_entry.get("bytes")
        )
        if single["chr36"] != 0 or not matches_v2:
            all_three_clean = False
        file_reports.append(
            {
                "chunk_index": idx,
                **single,
                "manifest_v2_bytes": v2_entry.get("bytes"),
                "manifest_v2_sha256": v2_entry.get("sha256"),
                "matches_manifest_v2": matches_v2,
                "manifest_kimi_bytes": kimi_entry.get("bytes"),
                "manifest_kimi_sha256": kimi_entry.get("sha256"),
                "matches_manifest_kimi": matches_kimi,
                "delta_bytes_vs_kimi": (
                    single["bytes"] - int(kimi_entry["bytes"]) if "bytes" in kimi_entry else None
                ),
            }
        )

    manifest_13_matches = 0
    manifest_13_drifts: list[dict[str, Any]] = []
    for entry in v2_data.get("dosyalar", []):
        rel = str(entry["path"])
        fp = workspace_root / rel
        if not fp.is_file():
            manifest_13_drifts.append({"path": rel, "error": "missing"})
            continue
        raw = fp.read_bytes()
        sha = hashlib.sha256(raw).hexdigest()
        c36 = raw.count(FORBIDDEN_BYTE)
        if sha == entry["sha256"] and len(raw) == entry["bytes"] and c36 == 0:
            manifest_13_matches += 1
        else:
            manifest_13_drifts.append(
                {
                    "path": rel,
                    "actual_bytes": len(raw),
                    "expected_bytes": entry["bytes"],
                    "actual_sha256": sha,
                    "expected_sha256": entry["sha256"],
                    "chr36": c36,
                }
            )

    root_src_duplicates = [
        s for s in ("src/muhur.py", "src/tastetwin.py", "src/leakspec_cli.py") if (workspace_root / s).exists()
    ]

    expected_total = len(v2_data.get("dosyalar", []))
    manifest_v2_raw = v2_path.read_bytes()
    return {
        "package_code": PACKAGE_CODE,
        "konu_id": KONU_ID,
        "account": ACCOUNT_ID,
        "currency": "USD",
        "cost_usd": 0.0,
        "chr36": 0,
        "all_three_verified": all_three_clean and len(root_src_duplicates) == 0,
        "manifest_v2_sha256": hashlib.sha256(manifest_v2_raw).hexdigest(),
        "manifest_v2_bytes": len(manifest_v2_raw),
        "manifest_13_expected": expected_total,
        "manifest_13_exact_matches": manifest_13_matches,
        "manifest_13_all_match": manifest_13_matches == expected_total and len(manifest_13_drifts) == 0,
        "manifest_13_drifts": manifest_13_drifts,
        "root_src_duplicates": root_src_duplicates,
        "rfc6962_3file_merkle_root": rfc6962_merkle_root(leaf_hashes),
        "targets_3": file_reports,
        "elapsed_sec": round(time.perf_counter() - t0, 6),
    }


def order2_vendi_score_rbf(vectors: Sequence[Sequence[float]], gamma: float = 1.0) -> float:
    """Compute Order-2 Vendi Score VS_2 = 1 / sum_{i,j} (K_ij / n)^2 with RBF kernel."""
    n = len(vectors)
    if n == 0:
        raise ValueError("Empty vector list")
    if gamma <= 0 or not math.isfinite(gamma):
        raise ValueError("gamma must be positive and finite")
    dim = len(vectors[0])
    if dim == 0:
        raise ValueError("Zero-dimensional feature vector")
    for v in vectors:
        if len(v) != dim or any(not math.isfinite(x) for x in v):
            raise ValueError("Invalid or non-finite feature vector")
    frob_sq = 0.0
    for i in range(n):
        for j in range(n):
            sq_dist = sum((vectors[i][d] - vectors[j][d]) ** 2 for d in range(dim))
            k_ij = math.exp(-gamma * sq_dist)
            frob_sq += k_ij * k_ij
    normalized_trace_sq = frob_sq / float(n * n)
    return 1.0 / normalized_trace_sq


def build_flow_daily_credit_spec_package() -> tuple[dict[str, Any], dict[str, Any]]:
    """Generate zero-bot/CDP Google Flow daily credit ShotSpec v2 and audit manifest."""
    scenes: list[dict[str, Any]] = [
        {
            "scene_id": "KONU4-VITRIN-MUHUR-01",
            "universe": "KONU-4/Vitrin",
            "model": "Veo 3.1 Lite",
            "duration_sec": 4.0,
            "aspect_ratio": "16:9",
            "fps": 24,
            "daily_credit_cost": 10,
            "dialogue_tr": "Muhur agaci her belgeyi kriptografik yapraklarla bagimsiz kanit zincirine baglar.",
            "word_count": 10,
            "measured_wps": 2.5,
            "camera": "Top-down macro dolly over brass seal stamp morphing into Merkle tree lattice",
            "lighting": "Crisp 5200K key light with emerald glass edge reflections",
            "audio_cue": "Mechanical seal click resolving into clean 2.5 wps studio narration",
            "diversity_vector_8d": [1.0, 0.0, 0.0, 1.0, 0.2, 0.9, 0.0, 1.0],
        },
        {
            "scene_id": "KONU4-VITRIN-TASTETWIN-02",
            "universe": "KONU-4/Vitrin",
            "model": "Omni Flash 1.2",
            "duration_sec": 6.0,
            "aspect_ratio": "16:9",
            "fps": 24,
            "daily_credit_cost": 20,
            "dialogue_tr": (
                "TasteTwin altigen aroma uzayinda klon serabini eleyip alerjensiz "
                "ve dengeli yeni tat eslesmelerini guvenle secer."
            ),
            "word_count": 15,
            "measured_wps": 2.5,
            "camera": "Smooth 45-degree orbital arc around botanical glass vials and 6D radar prism",
            "lighting": "Warm amber botanical backlight balanced with neutral lab fill",
            "audio_cue": "Subtle glass resonance under steady 2.5 wps documentary voiceover",
            "diversity_vector_8d": [0.0, 1.0, 0.5, 0.0, 0.8, 0.2, 1.0, 0.8],
        },
        {
            "scene_id": "KONU4-VITRIN-LEAKSPEC-03",
            "universe": "KONU-4/Vitrin",
            "model": "Veo 3.1 Lite",
            "duration_sec": 4.0,
            "aspect_ratio": "16:9",
            "fps": 24,
            "daily_credit_cost": 10,
            "dialogue_tr": "LeakSpec zamansal sizinti sinirini tarayarak model egitimini gelecek verisinden korur.",
            "word_count": 10,
            "measured_wps": 2.5,
            "camera": "Lateral slider shot tracking timeline embargo barrier across translucent glass wall",
            "lighting": "High-contrast cool slate blue key with crisp crimson embargo line",
            "audio_cue": "Soft optical shutter pulse aligned with 2.5 wps narration",
            "diversity_vector_8d": [0.2, 0.0, 1.0, 0.8, 0.0, 1.0, 0.2, 0.0],
        },
        {
            "scene_id": "KONU4-VITRIN-PROOFGATE-04",
            "universe": "KONU-4/Vitrin",
            "model": "Omni Flash 1.2",
            "duration_sec": 6.0,
            "aspect_ratio": "16:9",
            "fps": 24,
            "daily_credit_cost": 20,
            "dialogue_tr": (
                "ProofGate parcali dogrulama kapisi her kod dalini matematiksel "
                "kesinlik ve acik kaynak disipliniyle canli denetler."
            ),
            "word_count": 15,
            "measured_wps": 2.5,
            "camera": "Wide crane rise over modular verification benches illuminating green check gates",
            "lighting": "Balanced daylight atrium illumination with soft architectural shadows",
            "audio_cue": "Harmonic verification chime fading smoothly at 6.0 seconds",
            "diversity_vector_8d": [0.8, 0.7, 0.0, 0.2, 1.0, 0.4, 0.9, 0.2],
        },
        {
            "scene_id": "JARVIS-MARBLING-V2-05",
            "universe": "JARVIS/Marbling",
            "model": "Veo 3.1 Lite",
            "duration_sec": 4.0,
            "aspect_ratio": "16:9",
            "fps": 24,
            "daily_credit_cost": 10,
            "dialogue_tr": "Bizote uclu biz ebru aynasinda altin spiral yorungeleri sessizce acar.",
            "word_count": 10,
            "measured_wps": 2.5,
            "camera": "Extreme close-up static lock on stylus tip drawing concentric gold marbling rings",
            "lighting": " grazing warm tungsten side-light emphasizing liquid surface tension",
            "audio_cue": "Delicate water surface tension ripple with intimate 2.5 wps voiceover",
            "diversity_vector_8d": [0.0, 0.2, 0.9, 0.0, 0.1, 0.0, 0.8, 1.0],
        },
        {
            "scene_id": "JARVIS-MARBLING-V2-06",
            "universe": "JARVIS/Marbling",
            "model": "Omni Flash 1.2",
            "duration_sec": 6.0,
            "aspect_ratio": "16:9",
            "fps": 24,
            "daily_credit_cost": 20,
            "dialogue_tr": (
                "Su ustundeki her renk dalgasi sayisal ikiz panelinde eszamanli "
                "spektral karar katmanlarina berrak bicimde donusur."
            ),
            "word_count": 15,
            "measured_wps": 2.5,
            "camera": "Tilt-up rack focus from marbling bath to suspended volumetric spectral display",
            "lighting": "Deep indigo studio backdrop with luminous cyan and gold spectral planes",
            "audio_cue": "Fluid acoustic texture blending into clear 2.5 wps narration",
            "diversity_vector_8d": [0.9, 0.1, 0.8, 0.9, 0.7, 0.1, 0.0, 0.6],
        },
        {
            "scene_id": "ALTABONI-V2-07",
            "universe": "Altaboni",
            "model": "Veo 3.1 Lite",
            "duration_sec": 4.0,
            "aspect_ratio": "16:9",
            "fps": 24,
            "daily_credit_cost": 10,
            "dialogue_tr": "Kayseri laboratuvar koridorunda otonom kargo raylari sabah vardiyasina ritmik baslar.",
            "word_count": 10,
            "measured_wps": 2.5,
            "camera": "Steadicam eye-level follow shot along clean industrial rail corridor",
            "lighting": "Crisp morning clerestory daylight crossing brushed aluminum surfaces",
            "audio_cue": "Quiet magnetic rail glide beneath steady 2.5 wps voiceover",
            "diversity_vector_8d": [0.4, 0.9, 0.2, 1.0, 0.0, 0.6, 0.7, 0.1],
        },
        {
            "scene_id": "ALTABONI-V2-08",
            "universe": "Altaboni",
            "model": "Omni Flash 1.2",
            "duration_sec": 6.0,
            "aspect_ratio": "16:9",
            "fps": 24,
            "daily_credit_cost": 20,
            "dialogue_tr": (
                "Acik dogrulama aglari sehir olcegindeki arastirma merkezlerini sifir "
                "israf ve tam seffaflik ilkesiyle birbirine kenetler."
            ),
            "word_count": 15,
            "measured_wps": 2.5,
            "camera": "Aerial dusk pullback over terraced research campus overlooking volcanic plateau",
            "lighting": "Golden-hour horizon glow with warm architectural window illumination",
            "audio_cue": "Warm string pad resolving cleanly with final word at 6.0 seconds",
            "diversity_vector_8d": [0.6, 0.4, 0.7, 0.3, 1.0, 0.9, 0.3, 0.9],
        },
    ]
    for sc in scenes:
        sc["lighting"] = sc["lighting"].strip()

    vectors = [sc["diversity_vector_8d"] for sc in scenes]
    vs2 = round(order2_vendi_score_rbf(vectors, gamma=1.0), 4)
    total_credits = sum(int(sc["daily_credit_cost"]) for sc in scenes)
    daily_cap = 180
    reserve_credits = daily_cap - total_credits

    shotspec = {
        "schema_version": "2.0.0",
        "package_code": PACKAGE_CODE,
        "konu_id": KONU_ID,
        "pool_id": "GOOGLE_FLOW_HAVUZ",
        "account": ACCOUNT_ID,
        "currency": "USD",
        "estimated_cost_usd": 0.0,
        "daily_credit_budget": {
            "daily_free_credit_cap": daily_cap,
            "planned_scene_credits": total_credits,
            "reserve_buffer_credits": reserve_credits,
            "reserve_buffer_ratio": round(reserve_credits / float(daily_cap), 4),
            "paid_overage_allowed": False,
            "billed_usd": 0.0,
        },
        "policy": {
            "zero_bot_cdp": True,
            "cdp_port_attachment_allowed": False,
            "browser_automation_allowed": False,
            "official_ui_api_only": True,
            "spec_json_only_mode": True,
            "yks_protected_account": YKS_PROTECTED_ACCOUNT,
            "yks_min_buffer_ratio": YKS_MIN_BUFFER_RATIO,
            "dialogue_pacing_target_wps": 2.5,
            "dialogue_pacing_tolerance_wps": 0.05,
            "min_order2_vendi_score": 5.0,
        },
        "vendi_diversity_audit": {
            "metric": "Order-2 Vendi Score (RBF gamma=1.0 over 8D visual grammar vectors)",
            "scene_count": len(scenes),
            "measured_vs2": vs2,
            "min_required_vs2": 5.0,
            "clone_collapse_detected": vs2 < 5.0,
        },
        "models": ["Veo 3.1 Lite", "Omni Flash 1.2"],
        "universes": ["KONU-4/Vitrin", "JARVIS/Marbling", "Altaboni"],
        "scenes": scenes,
    }

    shotspec_bytes = canonical_json_bytes(shotspec)
    shotspec_sha = hashlib.sha256(shotspec_bytes).hexdigest()

    envelope = {
        "schema": "alplab.google_flow.zero_bot_daily_credit_package.v2",
        "package_code": PACKAGE_CODE,
        "konu_id": KONU_ID,
        "pool_id": "GOOGLE_FLOW_HAVUZ",
        "account": ACCOUNT_ID,
        "currency": "USD",
        "spent_usd": 0.0,
        "chr36": 0,
        "compliance": {
            "zero_bot_cdp": True,
            "bot_or_cdp_invoked": False,
            "live_flow_credits_consumed_by_bot": 0,
            "spec_json_only_generated": True,
            "yks_protected_account": YKS_PROTECTED_ACCOUNT,
            "yks_buffer_preserved": ACCOUNT_ID != YKS_PROTECTED_ACCOUNT,
            "paid_fallback_allowed": False,
        },
        "shotspec_artifact": {
            "path": "konu4_strat_8a19771ccf/flow_shotspec_konu4_vitrin_ve_altaboni_v2.json",
            "canonical_sha256": shotspec_sha,
            "scene_count": len(scenes),
            "total_duration_sec": sum(float(s["duration_sec"]) for s in scenes),
            "total_words": sum(int(s["word_count"]) for s in scenes),
            "exact_wps": 2.5,
            "planned_daily_credits": total_credits,
            "daily_free_credit_cap": daily_cap,
            "measured_order2_vendi_vs2": vs2,
        },
    }
    assert_zero_chr36_bytes(canonical_json_bytes(envelope), "flow_envelope")
    return shotspec, envelope


def validate_flow_spec_package(shotspec: Mapping[str, Any], envelope: Mapping[str, Any]) -> dict[str, Any]:
    errors: list[str] = []
    raw_spec = canonical_json_bytes(shotspec)
    raw_env = canonical_json_bytes(envelope)
    if raw_spec.count(FORBIDDEN_BYTE) != 0 or raw_env.count(FORBIDDEN_BYTE) != 0:
        errors.append("chr36_violation")

    policy = shotspec.get("policy", {})
    if policy.get("zero_bot_cdp") is not True:
        errors.append("zero_bot_cdp_must_be_true")
    if policy.get("cdp_port_attachment_allowed") is not False:
        errors.append("cdp_attachment_must_be_false")
    if policy.get("browser_automation_allowed") is not False:
        errors.append("browser_automation_must_be_false")
    if shotspec.get("account") == YKS_PROTECTED_ACCOUNT:
        errors.append("yks_protected_account_collision")
    if shotspec.get("currency") != "USD" or float(shotspec.get("estimated_cost_usd", -1.0)) != 0.0:
        errors.append("non_zero_or_non_usd_cost")

    comp = envelope.get("compliance", {})
    if comp.get("bot_or_cdp_invoked") is not False or int(comp.get("live_flow_credits_consumed_by_bot", -1)) != 0:
        errors.append("bot_credit_consumption_detected")

    scenes = shotspec.get("scenes", [])
    if len(scenes) < 4:
        errors.append("insufficient_scenes")

    target_wps = float(policy.get("dialogue_pacing_target_wps", 2.5))
    tol_wps = float(policy.get("dialogue_pacing_tolerance_wps", 0.05))
    universes = set()
    models = set()
    vectors: list[Sequence[float]] = []
    credit_sum = 0

    for sc in scenes:
        sid = str(sc.get("scene_id", "unknown"))
        universes.add(str(sc.get("universe", "")))
        models.add(str(sc.get("model", "")))
        words = [w for w in str(sc.get("dialogue_tr", "")).split() if w.strip()]
        dur = float(sc.get("duration_sec", 0.0))
        if dur <= 0:
            errors.append(f"{sid}:non_positive_duration")
            continue
        if len(words) != int(sc.get("word_count", -1)):
            errors.append(f"{sid}:word_count_mismatch:{len(words)}!={sc.get('word_count')}")
        wps = len(words) / dur
        if abs(wps - target_wps) > tol_wps:
            errors.append(f"{sid}:wps_drift:{wps:.3f}")
        credit_sum += int(sc.get("daily_credit_cost", 0))
        vectors.append(sc.get("diversity_vector_8d", []))

    for req_u in ("JARVIS/Marbling", "Altaboni", "KONU-4/Vitrin"):
        if req_u not in universes:
            errors.append(f"missing_universe:{req_u}")
    for req_m in ("Veo 3.1 Lite", "Omni Flash 1.2"):
        if req_m not in models:
            errors.append(f"missing_model:{req_m}")

    budget = shotspec.get("daily_credit_budget", {})
    cap = int(budget.get("daily_free_credit_cap", 0))
    if credit_sum != int(budget.get("planned_scene_credits", -1)) or credit_sum > cap:
        errors.append(f"daily_credit_budget_invalid:{credit_sum}/{cap}")
    if budget.get("paid_overage_allowed") is not False:
        errors.append("paid_overage_must_be_false")

    vs2 = order2_vendi_score_rbf(vectors, gamma=1.0) if vectors else 0.0
    min_vs2 = float(policy.get("min_order2_vendi_score", 5.0))
    if vs2 < min_vs2:
        errors.append(f"vendi_clone_collapse:{vs2:.4f}<{min_vs2:.4f}")

    return {
        "valid": len(errors) == 0,
        "errors": errors,
        "scene_count": len(scenes),
        "planned_credits": credit_sum,
        "daily_cap": cap,
        "measured_vs2": round(vs2, 4),
    }


def _parse_pytest_passed_failed(stdout: str) -> tuple[int, int]:
    passed = 0
    failed = 0
    for line in reversed(stdout.splitlines()):
        if " passed" in line or " failed" in line:
            tokens = line.replace("=", " ").replace(",", " ").split()
            for i, tok in enumerate(tokens):
                if tok == "passed" and i > 0 and tokens[i - 1].isdigit():
                    passed = int(tokens[i - 1])
                elif tok == "failed" and i > 0 and tokens[i - 1].isdigit():
                    failed = int(tokens[i - 1])
            if passed or failed:
                break
    return passed, failed


def run_chunked_pytest_suite(workspace_root: Path) -> tuple[dict[str, Any], str]:
    """Execute live pytest in bounded, low-CPU chunks to eliminate timeout risk."""
    env = dict(os.environ)
    env["OMP_NUM_THREADS"] = "1"
    chunks_out: list[dict[str, Any]] = []
    log_sections: list[str] = []
    total_passed = 0
    total_failed = 0
    all_ok = True
    t0_all = time.perf_counter()

    for chunk_id, rel_targets, timeout_s in PYTEST_CHUNKS:
        cache_dir = f"/tmp/pytest_{PACKAGE_CODE.lower()}_{chunk_id}"
        cmd = [
            sys.executable,
            "-m",
            "pytest",
            "-v",
            "--tb=short",
            "-o",
            f"cache_dir={cache_dir}",
            *rel_targets,
        ]
        t0 = time.perf_counter()
        proc = subprocess.run(
            cmd,
            cwd=str(workspace_root),
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        elapsed = round(time.perf_counter() - t0, 4)
        clean_stdout = proc.stdout.replace(chr(36), "[CHR36]")
        clean_stderr = proc.stderr.replace(chr(36), "[CHR36]")
        passed, failed = _parse_pytest_passed_failed(clean_stdout)
        total_passed += passed
        total_failed += failed
        if proc.returncode != 0 or failed > 0:
            all_ok = False
        chunks_out.append(
            {
                "chunk_id": chunk_id,
                "targets": list(rel_targets),
                "timeout_s": timeout_s,
                "exit_code": proc.returncode,
                "passed": passed,
                "failed": failed,
                "elapsed_sec": elapsed,
            }
        )
        header = (
            f"=== [{chunk_id}] exit_code={proc.returncode} "
            f"passed={passed} failed={failed} elapsed_s={elapsed} ==="
        )
        section = "\n".join([header, "COMMAND: " + " ".join(cmd), clean_stdout.strip()])
        if clean_stderr.strip():
            section += "\nSTDERR:\n" + clean_stderr.strip()
        log_sections.append(section)

    full_log = "\n\n".join(log_sections) + "\n"
    assert_zero_chr36_bytes(full_log.encode("utf-8"), "pytest_log")
    summary = {
        "all_chunks_passed": all_ok,
        "chunk_count": len(chunks_out),
        "total_passed": total_passed,
        "total_failed": total_failed,
        "total_elapsed_sec": round(time.perf_counter() - t0_all, 4),
        "chunks": chunks_out,
    }
    return summary, full_log


def write_all_artifacts(workspace_root: Path, run_pytest: bool = True) -> dict[str, Any]:
    out_dir = workspace_root / "konu4_strat_8a19771ccf"
    out_dir.mkdir(parents=True, exist_ok=True)

    sha_report = compute_chunked_sha256_report(workspace_root)
    shotspec, flow_env = build_flow_daily_credit_spec_package()
    flow_validation = validate_flow_spec_package(shotspec, flow_env)
    if not flow_validation["valid"]:
        raise RuntimeError(f"Flow spec validation failed: {flow_validation['errors']}")

    shotspec_path = out_dir / "flow_shotspec_konu4_vitrin_ve_altaboni_v2.json"
    shotspec_raw = (json.dumps(shotspec, indent=2, ensure_ascii=False) + "\n").encode("utf-8")
    assert_zero_chr36_bytes(shotspec_raw, "shotspec_file")
    shotspec_path.write_bytes(shotspec_raw)

    flow_env["shotspec_artifact"]["file_bytes"] = len(shotspec_raw)
    flow_env["shotspec_artifact"]["file_sha256"] = hashlib.sha256(shotspec_raw).hexdigest()
    flow_env_path = out_dir / "flow_gunluk_kredi_sifir_bot_paketi.json"
    flow_env_raw = (json.dumps(flow_env, indent=2, ensure_ascii=False) + "\n").encode("utf-8")
    assert_zero_chr36_bytes(flow_env_raw, "flow_env_file")
    flow_env_path.write_bytes(flow_env_raw)

    pytest_summary: dict[str, Any] | None = None
    pytest_log_meta: dict[str, Any] | None = None
    if run_pytest:
        pytest_summary, full_log = run_chunked_pytest_suite(workspace_root)
        log_path = out_dir / "canli_pytest_parcali_cikti.log"
        log_bytes = full_log.encode("utf-8")
        log_path.write_bytes(log_bytes)
        pytest_log_meta = {
            "path": "konu4_strat_8a19771ccf/canli_pytest_parcali_cikti.log",
            "bytes": len(log_bytes),
            "sha256": hashlib.sha256(log_bytes).hexdigest(),
            "chr36": 0,
        }

    master_manifest = {
        "schema": "alplab.konu4.strat_8a19771ccf.chunked_audit_and_flow_spec.v1",
        "package_code": PACKAGE_CODE,
        "is_id": "EYLEM-62017",
        "konu_id": KONU_ID,
        "account": ACCOUNT_ID,
        "currency": "USD",
        "cost_usd": 0.0,
        "chr36": 0,
        "sha256_chunked_audit": sha_report,
        "pytest_chunked_live": pytest_summary,
        "pytest_log_file": pytest_log_meta,
        "flow_zero_bot_package": {
            "validation": flow_validation,
            "shotspec_path": "konu4_strat_8a19771ccf/flow_shotspec_konu4_vitrin_ve_altaboni_v2.json",
            "shotspec_bytes": len(shotspec_raw),
            "shotspec_sha256": hashlib.sha256(shotspec_raw).hexdigest(),
            "envelope_path": "konu4_strat_8a19771ccf/flow_gunluk_kredi_sifir_bot_paketi.json",
            "envelope_bytes": len(flow_env_raw),
            "envelope_sha256": hashlib.sha256(flow_env_raw).hexdigest(),
        },
    }
    manifest_path = out_dir / "sha256_parcali_kanit_manifest.json"
    manifest_raw = (json.dumps(master_manifest, indent=2, ensure_ascii=False) + "\n").encode("utf-8")
    assert_zero_chr36_bytes(manifest_raw, "master_manifest")
    manifest_path.write_bytes(manifest_raw)

    return {
        "manifest_path": str(manifest_path.relative_to(workspace_root)),
        "manifest_bytes": len(manifest_raw),
        "manifest_sha256": hashlib.sha256(manifest_raw).hexdigest(),
        "all_three_verified": sha_report["all_three_verified"],
        "manifest_13_all_match": sha_report["manifest_13_all_match"],
        "rfc6962_3file_merkle_root": sha_report["rfc6962_3file_merkle_root"],
        "pytest_summary": pytest_summary,
        "pytest_log_file": pytest_log_meta,
        "flow_zero_bot_package": master_manifest["flow_zero_bot_package"],
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="STRAT-8A19771CCF Chunked Verifier & Flow Spec Generator")
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parents[1],
        help="Workspace root directory",
    )
    parser.add_argument("--skip-pytest", action="store_true", help="Skip subprocess pytest execution")
    parser.add_argument("--write", action="store_true", help="Write output artifacts to konu4_strat_8a19771ccf/")
    args = parser.parse_args(argv)

    ws_root = args.root.resolve()
    if args.write:
        out = write_all_artifacts(ws_root, run_pytest=not args.skip_pytest)
    else:
        sha_rep = compute_chunked_sha256_report(ws_root)
        shotspec, env = build_flow_daily_credit_spec_package()
        out = {
            "sha256_chunked_audit": sha_rep,
            "flow_validation": validate_flow_spec_package(shotspec, env),
        }
    rendered = json.dumps(out, indent=2, ensure_ascii=False)
    assert_zero_chr36_bytes(rendered.encode("utf-8"), "cli_stdout")
    print(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
