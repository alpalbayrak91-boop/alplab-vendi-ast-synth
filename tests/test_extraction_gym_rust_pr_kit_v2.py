#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Standalone pytest verifying the compiled Rust 1.87.0 extraction-gym PR kit
and canonical real-13 receipt bundled in docs/extraction_gym_pr_kit/."""
from __future__ import annotations

import hashlib
import json
import pathlib

KIT_DIR = pathlib.Path(__file__).resolve().parents[1] / "docs" / "extraction_gym_pr_kit"
LEAN_FILE = pathlib.Path(__file__).resolve().parents[1] / "formal" / "ExtractionGymSharedHubQuotientQvsSoundness.lean"


def test_rust_pr_kit_files_exist_and_zero_chr36() -> None:
    expected = [
        KIT_DIR / "faster_greedy_dag_coupled_postpass.rs",
        KIT_DIR / "beam_qvs_orphan_gc_pr48_fix.rs",
        KIT_DIR / "PR_DESCRIPTION.md",
        KIT_DIR / "PR48_BEAM_QVS_REVIEW_AND_PATCH.md",
        KIT_DIR / "rust_cargo_real13_benchmark_receipt.json",
        KIT_DIR / "pr53_canonical_lean_egg" / "Activations_1.json",
        KIT_DIR / "pr53_canonical_lean_egg" / "Explosion_1.json",
        LEAN_FILE,
    ]
    for p in expected:
        assert p.is_file(), f"Missing {p}"
        raw = p.read_bytes()
        assert raw.count(36) == 0, f"KURAL-3 violation in {p}"


def test_receipt_records_16_passed_cargo_tests_and_real13_improvements() -> None:
    doc = json.loads((KIT_DIR / "rust_cargo_real13_benchmark_receipt.json").read_text(encoding="utf-8"))
    assert doc["cargo_test_release_passed"] == 16
    assert doc["cargo_test_random_cyclic_egraphs"] == 80_500
    rows = {r["instance_id"]: r["extractors"] for r in doc["canonical_real13_rust_results"]}
    assert len(rows) == 13
    rn50 = rows["tensat_resnet50.json"]
    assert rn50["faster-greedy-dag"]["dag_micro"] == 4_425_745
    assert rn50["faster-greedy-dag-postpass"]["dag_micro"] == 4_415_993
    assert rn50["qvs-beam-4"]["dag_micro"] == 4_415_993
    dc = rows["dummy_choice.json"]
    assert dc["faster-greedy-dag"]["dag_micro"] == 52_000_000
    assert dc["faster-greedy-dag-postpass"]["dag_micro"] == 37_000_000
    for k in ("lean_act3.json->PR53:Activations_1.json", "lean_explosion2.json->PR53:Explosion_1.json"):
        assert rows[k]["faster-greedy-dag-postpass"]["dag_micro"] == 2_000_000
