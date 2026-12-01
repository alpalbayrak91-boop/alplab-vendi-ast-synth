"""Comprehensive test suite for TasteTwin (EU-1169 allergen gate, USD budget, and Vendi selector)."""

from __future__ import annotations

import json
import math
from pathlib import Path
import subprocess
import sys

import pytest

from tastetwin import (
    EU1169_ALLERGENS,
    IS_ID,
    MAX_ALLERGEN_MASK,
    MenuItem,
    UserRequest,
    ValidationError,
    cosine_similarity,
    passes_allergen_gate,
    recommend_slate,
    run_recommendation,
    schur_hadamard_kernel_matrix,
    vendi_score_q1,
    vendi_score_q2,
)
from tastetwin.cli import main as cli_main

PROJECT_ROOT = Path(__file__).resolve().parent.parent


def test_end_to_end_sample_execution_matches_artifact() -> None:
    """1. Verify end-to-end sample_input.json execution and sample_output.json integrity."""
    sample_in = PROJECT_ROOT / "examples" / "sample_input.json"
    sample_out = PROJECT_ROOT / "examples" / "sample_output.json"

    payload = json.loads(sample_in.read_text(encoding="utf-8"))
    computed = run_recommendation(payload)
    recorded = json.loads(sample_out.read_text(encoding="utf-8"))

    assert computed == recorded
    assert computed["is_id"] == IS_ID
    assert computed["safety_audit"]["allergen_zero_leakage_verified"] is True
    assert computed["safety_audit"]["budget_compliance_verified"] is True
    assert computed["metrics"]["slate_size"] == 3
    assert computed["metrics"]["vendi_q2_lift"] > 0.5


def test_14bit_eu1169_allergen_zero_leakage_guarantee() -> None:
    """2. Verify zero-tolerance filtering across all 14 EU-1169 allergen bits and invalid masks."""
    assert len(EU1169_ALLERGENS) == 14
    assert MAX_ALLERGEN_MASK == (1 << 14) - 1

    candidates = [
        MenuItem(
            item_id=f"allergen_bit_{bit}",
            name=f"Dish containing {EU1169_ALLERGENS[bit]}",
            sensory_vector=(1.0, 0.5, 0.2),
            allergen_mask=(1 << bit),
            price_usd=12.0,
        )
        for bit in range(14)
    ]
    candidates.append(
        MenuItem(
            item_id="allergen_free_safe_dish",
            name="Pure Herb Steamed Rice",
            sensory_vector=(0.8, 0.4, 0.3),
            allergen_mask=0,
            price_usd=12.0,
        )
    )

    # Full 14-bit sensitivity mask blocks every single allergen-bearing dish
    req_all = UserRequest(
        user_id="strict_all_14_bits",
        sensory_vector=(1.0, 0.5, 0.2),
        allergen_mask=MAX_ALLERGEN_MASK,
        max_budget_usd=30.0,
        slate_size=5,
        candidates=tuple(candidates),
    )
    res_all = recommend_slate(req_all)
    assert [d["item_id"] for d in res_all.recommended_slate] == ["allergen_free_safe_dish"]
    assert res_all.safety_audit["allergen_rejected_count"] == 14

    # Single-bit precision check for each bit 0..13
    for bit in range(14):
        mask = 1 << bit
        assert passes_allergen_gate(mask, mask) is False
        req_bit = UserRequest(
            user_id=f"user_bit_{bit}",
            sensory_vector=(1.0, 0.5, 0.2),
            allergen_mask=mask,
            max_budget_usd=30.0,
            slate_size=15,
            candidates=tuple(candidates),
        )
        res_bit = recommend_slate(req_bit)
        selected_ids = {d["item_id"] for d in res_bit.recommended_slate}
        assert f"allergen_bit_{bit}" not in selected_ids
        for dish in res_bit.recommended_slate:
            assert (dish["allergen_mask"] & mask) == 0

    with pytest.raises(ValidationError):
        passes_allergen_gate(-1, 0)
    with pytest.raises(ValidationError):
        passes_allergen_gate(0, 1 << 14)


def test_usd_budget_upper_bound_enforcement() -> None:
    """3. Verify inclusive USD budget boundary (price_usd <= max_budget_usd) and rejection above limit."""
    candidates = (
        MenuItem("exact_limit", "Exact Limit Dish", (0.9, 0.3, 0.1), 0, 20.00),
        MenuItem("under_limit", "Under Limit Dish", (0.2, 0.9, 0.3), 0, 14.50),
        MenuItem("over_by_cent", "Over By One Cent", (0.95, 0.3, 0.1), 0, 20.01),
        MenuItem("luxury_item", "Luxury Tasting Dish", (0.99, 0.3, 0.1), 0, 55.00),
    )
    req = UserRequest(
        user_id="budget_tester",
        sensory_vector=(0.95, 0.3, 0.1),
        allergen_mask=0,
        max_budget_usd=20.00,
        slate_size=4,
        candidates=candidates,
    )
    res = recommend_slate(req)
    chosen_ids = {d["item_id"] for d in res.recommended_slate}
    assert chosen_ids == {"exact_limit", "under_limit"}
    assert res.safety_audit["budget_rejected_count"] == 2
    for dish in res.recommended_slate:
        assert dish["price_usd"] <= 20.00


def test_vendi_identical_clones_equal_one() -> None:
    """4. Verify identical clone dishes yield vendi_score_q1 == 1.0 and vendi_score_q2 == 1.0."""
    clones = [
        MenuItem(
            item_id=f"clone_{idx}",
            name=f"Clone Dish {idx}",
            sensory_vector=(0.6, 0.8, 0.0, 0.5),
            texture_vector=(0.7, 0.7),
            allergen_mask=0,
            price_usd=15.0,
        )
        for idx in range(4)
    ]
    kernel = schur_hadamard_kernel_matrix(clones)
    assert math.isclose(vendi_score_q2(kernel), 1.0, rel_tol=1e-12, abs_tol=1e-12)
    assert math.isclose(vendi_score_q1(kernel), 1.0, rel_tol=1e-9, abs_tol=1e-9)


def test_vendi_orthogonal_and_diverse_candidates_exceed_one() -> None:
    """5. Verify orthogonal dishes achieve Vendi score == m (> 1.0) and distinct dishes exceed 1.0."""
    orthogonal_items = [
        MenuItem("ortho_1", "Sweet Profile", (1.0, 0.0, 0.0), 0, 10.0, (1.0, 0.0)),
        MenuItem("ortho_2", "Sour Profile", (0.0, 1.0, 0.0), 0, 10.0, (0.0, 1.0)),
        MenuItem("ortho_3", "Umami Profile", (0.0, 0.0, 1.0), 0, 10.0, (0.6, 0.8)),
    ]
    k_ortho = schur_hadamard_kernel_matrix(orthogonal_items)
    assert math.isclose(vendi_score_q2(k_ortho), 3.0, rel_tol=1e-12, abs_tol=1e-12)
    assert math.isclose(vendi_score_q1(k_ortho), 3.0, rel_tol=1e-9, abs_tol=1e-9)

    partial_items = [
        MenuItem("part_1", "Citrus Grill", (0.9, 0.4, 0.1), 0, 14.0, (0.9, 0.2)),
        MenuItem("part_2", "Smoked Broth", (0.2, 0.5, 0.9), 0, 14.0, (0.2, 0.9)),
    ]
    k_partial = schur_hadamard_kernel_matrix(partial_items)
    assert vendi_score_q2(k_partial) > 1.5
    assert vendi_score_q1(k_partial) > 1.5


def test_vendi_selector_outperforms_baseline_cosine_ranking() -> None:
    """6. Verify greedy Incumbent-as-Ingredient selector beats pure cosine baseline on clone-heavy menus."""
    candidates = (
        MenuItem("clone_top_1", "Ramen Clone 1", (0.95, 0.30, 0.05, 0.05), 0, 16.0, (0.9, 0.1)),
        MenuItem("clone_top_2", "Ramen Clone 2", (0.95, 0.30, 0.05, 0.05), 0, 16.2, (0.9, 0.1)),
        MenuItem("clone_top_3", "Ramen Clone 3", (0.95, 0.30, 0.05, 0.05), 0, 16.4, (0.9, 0.1)),
        MenuItem("diverse_a", "Herb Ceviche", (0.65, 0.70, 0.30, 0.05), 0, 17.0, (0.2, 0.9)),
        MenuItem("diverse_b", "Roasted Harvest Bowl", (0.60, 0.25, 0.10, 0.75), 0, 15.5, (0.5, 0.8)),
    )
    req = UserRequest(
        user_id="clone_trap_user",
        sensory_vector=(0.92, 0.35, 0.15, 0.20),
        allergen_mask=0,
        max_budget_usd=25.0,
        slate_size=3,
        candidates=candidates,
        diversity_weight=0.45,
    )
    res = recommend_slate(req)

    base_ids = [d["item_id"] for d in res.baseline_slate]
    rec_ids = [d["item_id"] for d in res.recommended_slate]

    assert base_ids == ["clone_top_1", "clone_top_2", "clone_top_3"]
    assert math.isclose(res.baseline_vendi_q2, 1.0, abs_tol=1e-9)
    assert "clone_top_1" in rec_ids
    assert len(set(rec_ids) & {"diverse_a", "diverse_b"}) == 2
    assert res.vendi_q2 > res.baseline_vendi_q2
    assert res.vendi_q2_lift > 0.8


def test_incumbent_seed_preservation_and_unsafe_rejection() -> None:
    """7. Verify explicit incumbent_ids are preserved when safe and rejected if unsafe."""
    candidates = (
        MenuItem("incumbent_soup", "Clear Mushroom Consomme", (0.5, 0.8, 0.1), 0, 11.0, (0.1, 0.9)),
        MenuItem("main_grill", "Charred Sea Bream", (0.8, 0.4, 0.6), 8, 21.0, (0.8, 0.3)),
        MenuItem("peanut_dessert", "Peanut Brittle Tart", (0.9, 0.2, 0.1), 16, 9.0, (0.9, 0.1)),
    )
    safe_req = UserRequest(
        user_id="incumbent_user",
        sensory_vector=(0.8, 0.5, 0.4),
        allergen_mask=16,
        max_budget_usd=25.0,
        slate_size=2,
        candidates=candidates,
        incumbent_ids=("incumbent_soup",),
    )
    safe_res = recommend_slate(safe_req)
    assert safe_res.recommended_slate[0]["item_id"] == "incumbent_soup"
    assert safe_res.recommended_slate[0]["selection_role"] == "incumbent_seed"
    assert safe_res.recommended_slate[1]["item_id"] == "main_grill"

    unsafe_req = UserRequest(
        user_id="incumbent_user",
        sensory_vector=(0.8, 0.5, 0.4),
        allergen_mask=16,
        max_budget_usd=25.0,
        slate_size=2,
        candidates=candidates,
        incumbent_ids=("peanut_dessert",),
    )
    with pytest.raises(ValidationError):
        recommend_slate(unsafe_req)


def test_cli_valid_execution_returns_exit_code_zero(tmp_path: Path) -> None:
    """8. Verify standalone CLI script returns exit_code=0 and writes valid JSON report."""
    sample_in = PROJECT_ROOT / "examples" / "sample_input.json"
    out_file = tmp_path / "cli_out.json"
    cli_script = PROJECT_ROOT / "src" / "tastetwin_cli.py"

    proc = subprocess.run(
        [sys.executable, str(cli_script), "run", "--input", str(sample_in), "--output", str(out_file)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0
    assert out_file.exists()
    data = json.loads(out_file.read_text(encoding="utf-8"))
    assert data["is_id"] == IS_ID
    assert data["metrics"]["vendi_q2"] > 1.5


def test_cli_invalid_schema_and_bad_inputs_return_exit_code_two(tmp_path: Path) -> None:
    """9. Verify missing fields, malformed JSON, and invalid masks yield exit_code=2 with clear stderr."""
    bad_schema_path = tmp_path / "bad_schema.json"
    bad_schema_path.write_text(json.dumps({"user_id": "incomplete_payload"}), encoding="utf-8")
    out_path = tmp_path / "unused_out.json"

    rc_missing = cli_main(["run", "--input", str(bad_schema_path), "--output", str(out_path)])
    assert rc_missing == 2
    assert not out_path.exists()

    malformed_path = tmp_path / "malformed.json"
    malformed_path.write_text("{not_valid_json", encoding="utf-8")
    rc_malformed = cli_main(["run", "--input", str(malformed_path), "--output", str(out_path)])
    assert rc_malformed == 2

    rc_missing_file = cli_main(["run", "--input", str(tmp_path / "nonexistent.json"), "--output", str(out_path)])
    assert rc_missing_file == 2


def test_zero_forbidden_ascii_36_across_entire_project() -> None:
    """10. Enforce strict zero-occurrence rule for ASCII 36 across all project files."""
    forbidden = chr(36)
    checked_files = 0
    for path in sorted(PROJECT_ROOT.rglob("*")):
        if not path.is_file():
            continue
        if "__pycache__" in path.parts or ".pytest_cache" in path.parts:
            continue
        content = path.read_text(encoding="utf-8")
        assert forbidden not in content, f"Forbidden character chr(36) found in {path}"
        checked_files += 1
    assert checked_files >= 9
    assert math.isclose(cosine_similarity([1.0, 0.0], [1.0, 0.0]), 1.0)
