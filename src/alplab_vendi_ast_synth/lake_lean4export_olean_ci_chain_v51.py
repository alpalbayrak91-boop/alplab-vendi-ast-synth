# SPDX-License-Identifier: MIT
"""Chained CI verifier for LakeComparator v5.1, Lean4Export, and OleanMmap.

Enforces two hard release invariants across the unified chain:
1. Zero sorryAx / sorry / admit / compiler-trust escapes in formal Lean modules.
2. Zero USD (0.00 USD) GitHub Actions runner cost budget and zero ASCII-36 bytes.

Zero external Python dependencies (standard library only).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
from typing import Any

from alplab_vendi_ast_synth.lean4export_dag_hftorch_ls070_v50 import (
    run_lean4export_ndjson_benchmark_suite_v50,
)
from alplab_vendi_ast_synth.olean_susz_ddp_ls071_v51 import (
    run_olean_and_susz_kernel_benchmark_suite_v51,
)
from alplab_vendi_ast_synth.polars_lazy_comparator_field_ls080_v51 import (
    run_comparator_20attack_and_live_formal_field_audit_v51,
    strip_lean4_comments_and_literals_v51,
)

COST_BUDGET_USD: float = 0.0
MAX_ALLOWED_TIMEOUT_MINUTES: int = 15
FREE_GITHUB_RUNNERS: frozenset[str] = frozenset(
    {"ubuntu-latest", "ubuntu-24.04", "ubuntu-22.04"}
)
FORBIDDEN_PAID_SECRET_MARKERS: tuple[str, ...] = (
    "OPENAI_API_KEY",
    "ANTHROPIC_API_KEY",
    "GEMINI_API_KEY",
    "GOOGLE_API_KEY",
    "STRIPE_",
    "BILLING_",
)
DEFAULT_WORKFLOW_RELPATH: str = (
    ".github/workflows/ci_lake_lean4export_olean_v51_chain.yml"
)
FALLBACK_WORKFLOW_RELPATH: str = (
    "workflows/ci_lake_lean4export_olean_v51_chain.yml"
)

_SORRY_RE = re.compile(r"\b(sorryAx|sorry|admit)\b")
_TRUST_RE = re.compile(
    r"\b(native_decide|Lean\.ofReduceBool|ofReduceBool|Lean\.trustCompiler|trustCompiler)\b"
)
_CUSTOM_AXIOM_RE = re.compile(
    r"(?m)^[ \t]*(?:private[ \t]+|protected[ \t]+)?axiom\b"
)


def audit_formal_lean_zero_sorry_v51(formal_dir: pathlib.Path) -> dict[str, Any]:
    """Scan all Lean 4 files under formal_dir for sorryAx, trust escapes, and axioms."""
    if not formal_dir.exists() or not formal_dir.is_dir():
        return {
            "passed": False,
            "formal_dir": formal_dir.as_posix(),
            "files_scanned": 0,
            "sorry_ax_count": 0,
            "trust_escape_count": 0,
            "custom_axiom_count": 0,
            "chr36_violation_count": 0,
            "violations": [
                {"code": "FORMAL_DIR_MISSING", "path": formal_dir.as_posix()}
            ],
        }

    lean_files = sorted(formal_dir.rglob("*.lean"))
    if not lean_files:
        return {
            "passed": False,
            "formal_dir": formal_dir.as_posix(),
            "files_scanned": 0,
            "sorry_ax_count": 0,
            "trust_escape_count": 0,
            "custom_axiom_count": 0,
            "chr36_violation_count": 0,
            "violations": [
                {"code": "FORMAL_DIR_EMPTY", "path": formal_dir.as_posix()}
            ],
        }

    sorry_ax_count = 0
    trust_escape_count = 0
    custom_axiom_count = 0
    chr36_violation_count = 0
    violations: list[dict[str, Any]] = []

    for lean_path in lean_files:
        rel_path = lean_path.relative_to(formal_dir).as_posix()
        raw_bytes = lean_path.read_bytes()
        chr36_hits = raw_bytes.count(36)
        if chr36_hits > 0:
            chr36_violation_count += chr36_hits
            violations.append(
                {
                    "code": "CHR36_FORBIDDEN_BYTE",
                    "path": rel_path,
                    "count": chr36_hits,
                }
            )

        text = raw_bytes.decode("utf-8", errors="replace")
        stripped = strip_lean4_comments_and_literals_v51(text)

        sorry_matches = _SORRY_RE.findall(stripped)
        if sorry_matches:
            sorry_ax_count += len(sorry_matches)
            violations.append(
                {
                    "code": "SORRY_AX_DETECTED",
                    "path": rel_path,
                    "tokens": sorted(set(sorry_matches)),
                    "count": len(sorry_matches),
                }
            )

        trust_matches = _TRUST_RE.findall(stripped)
        if trust_matches:
            trust_escape_count += len(trust_matches)
            violations.append(
                {
                    "code": "COMPILER_TRUST_ESCAPE",
                    "path": rel_path,
                    "tokens": sorted(set(trust_matches)),
                    "count": len(trust_matches),
                }
            )

        axiom_matches = _CUSTOM_AXIOM_RE.findall(stripped)
        if axiom_matches:
            custom_axiom_count += len(axiom_matches)
            violations.append(
                {
                    "code": "CUSTOM_AXIOM_DETECTED",
                    "path": rel_path,
                    "count": len(axiom_matches),
                }
            )

    passed = (
        sorry_ax_count == 0
        and trust_escape_count == 0
        and custom_axiom_count == 0
        and chr36_violation_count == 0
    )
    return {
        "passed": passed,
        "formal_dir": formal_dir.as_posix(),
        "files_scanned": len(lean_files),
        "sorry_ax_count": sorry_ax_count,
        "trust_escape_count": trust_escape_count,
        "custom_axiom_count": custom_axiom_count,
        "chr36_violation_count": chr36_violation_count,
        "violations": violations,
    }


def _strip_yaml_comment_and_quotes(raw_value: str) -> str:
    value = raw_value.split("#", 1)[0].strip()
    if len(value) >= 2 and value[0] == value[-1] and value[0] in ("'", '"'):
        return value[1:-1].strip()
    return value


def audit_workflow_zero_cost_policy_v51(
    workflow_path: pathlib.Path,
) -> dict[str, Any]:
    """Enforce 0.00 USD GitHub Actions runner policy, timeouts, permissions, and 0 chr(36)."""
    if not workflow_path.exists() or not workflow_path.is_file():
        return {
            "passed": False,
            "workflow_path": workflow_path.as_posix(),
            "estimated_cost_usd": None,
            "cost_budget_usd": COST_BUDGET_USD,
            "runners": [],
            "timeout_minutes": [],
            "chr36_bytes": 0,
            "violations": [
                {"code": "WORKFLOW_FILE_MISSING", "path": workflow_path.as_posix()}
            ],
        }

    raw_bytes = workflow_path.read_bytes()
    chr36_bytes = raw_bytes.count(36)
    text = raw_bytes.decode("utf-8", errors="replace")
    violations: list[dict[str, Any]] = []

    if chr36_bytes > 0:
        violations.append(
            {"code": "WORKFLOW_CHR36_FORBIDDEN_BYTE", "count": chr36_bytes}
        )

    runners: list[str] = []
    timeouts: list[int] = []
    has_contents_read = False
    has_write_permission = False

    for line_no, raw_line in enumerate(text.splitlines(), start=1):
        stripped = raw_line.strip()
        if not stripped or stripped.startswith("#"):
            continue

        if stripped.startswith("runs-on:"):
            runner_val = _strip_yaml_comment_and_quotes(
                stripped.split(":", 1)[1]
            )
            runners.append(runner_val)
            if runner_val not in FREE_GITHUB_RUNNERS:
                violations.append(
                    {
                        "code": "NON_FREE_OR_UNAPPROVED_RUNNER",
                        "line": line_no,
                        "runner": runner_val,
                    }
                )

        if stripped.startswith("timeout-minutes:"):
            timeout_str = _strip_yaml_comment_and_quotes(
                stripped.split(":", 1)[1]
            )
            try:
                timeout_val = int(timeout_str)
            except ValueError:
                violations.append(
                    {
                        "code": "INVALID_TIMEOUT_MINUTES",
                        "line": line_no,
                        "value": timeout_str,
                    }
                )
            else:
                timeouts.append(timeout_val)
                if timeout_val < 1 or timeout_val > MAX_ALLOWED_TIMEOUT_MINUTES:
                    violations.append(
                        {
                            "code": "TIMEOUT_EXCEEDS_FREE_TIER_CAP",
                            "line": line_no,
                            "timeout_minutes": timeout_val,
                            "max_allowed": MAX_ALLOWED_TIMEOUT_MINUTES,
                        }
                    )

        if stripped == "contents: read":
            has_contents_read = True
        if stripped in (
            "permissions: write-all",
            "contents: write",
            "packages: write",
            "id-token: write",
        ):
            has_write_permission = True
            violations.append(
                {
                    "code": "EXCESSIVE_WORKFLOW_PERMISSION",
                    "line": line_no,
                    "directive": stripped,
                }
            )

        for marker in FORBIDDEN_PAID_SECRET_MARKERS:
            if marker in stripped:
                violations.append(
                    {
                        "code": "PAID_EXTERNAL_SERVICE_MARKER",
                        "line": line_no,
                        "marker": marker,
                    }
                )

    if not runners:
        violations.append({"code": "NO_RUNNER_DECLARED"})
    if not timeouts:
        violations.append({"code": "MISSING_TIMEOUT_MINUTES"})
    if not has_contents_read or has_write_permission:
        if not has_contents_read:
            violations.append({"code": "MISSING_CONTENTS_READ_PERMISSION"})

    all_runners_free = bool(runners) and all(
        r in FREE_GITHUB_RUNNERS for r in runners
    )
    estimated_cost_usd: float | None = 0.0 if all_runners_free else None
    passed = len(violations) == 0 and estimated_cost_usd == COST_BUDGET_USD

    return {
        "passed": passed,
        "workflow_path": workflow_path.as_posix(),
        "estimated_cost_usd": estimated_cost_usd,
        "cost_budget_usd": COST_BUDGET_USD,
        "runners": runners,
        "timeout_minutes": timeouts,
        "chr36_bytes": chr36_bytes,
        "violations": violations,
    }


def resolve_workflow_path_v51(
    repo_root: pathlib.Path,
    workflow_relpath: str = DEFAULT_WORKFLOW_RELPATH,
) -> tuple[pathlib.Path, str]:
    """Resolve live .github/workflows YAML first, falling back to tracked workflows/ template."""
    primary = repo_root / workflow_relpath
    if primary.exists() and primary.is_file():
        return primary, "github_workflows_live"
    if workflow_relpath == DEFAULT_WORKFLOW_RELPATH:
        fallback = repo_root / FALLBACK_WORKFLOW_RELPATH
        if fallback.exists() and fallback.is_file():
            return fallback, "repo_workflows_template"
    return primary, "missing"


def run_lake_lean4export_olean_ci_chain_v51(
    repo_root: pathlib.Path | None = None,
    workflow_relpath: str = DEFAULT_WORKFLOW_RELPATH,
    formal_relpath: str = "formal",
    check_workflow: bool = True,
) -> dict[str, Any]:
    """Execute the chained LakeComparator v5.1 -> Lean4Export -> OleanMmap CI pipeline."""
    resolved_root = (
        repo_root.resolve()
        if repo_root is not None
        else pathlib.Path(__file__).resolve().parents[2]
    )

    failures: list[str] = []

    # Stage 1: LakeComparator v5.1 + repo-wide formal/*.lean 0 sorryAx audit
    lake_bench = run_comparator_20attack_and_live_formal_field_audit_v51()
    formal_audit = audit_formal_lean_zero_sorry_v51(resolved_root / formal_relpath)
    live_field = lake_bench.get("live_formal_repo_field_audit", {})
    stage1_passed = (
        lake_bench.get("clean_comparator_bundle_accepted") is True
        and lake_bench.get("v51_caught") == lake_bench.get("total_attacks")
        and lake_bench.get("v51_recall_bps") == 10000
        and live_field.get("clean_production_modules_accepted", 0) >= 6
        and live_field.get("adversarial_nlnet_fixtures_rejected", 0) >= 3
        and formal_audit["passed"] is True
    )
    if not stage1_passed:
        failures.append("stage1_lake_comparator_v51")

    # Stage 2 & Stage 3: Lean4Export NDJSON DAG + Susz Kernel + OleanMmap v4
    ndjson_bench = run_lean4export_ndjson_benchmark_suite_v50()
    olean_susz_bench = run_olean_and_susz_kernel_benchmark_suite_v51()

    stage2_passed = (
        ndjson_bench.get("clean_streams_accepted")
        == ndjson_bench.get("clean_streams_total")
        and ndjson_bench.get("adversarial_streams_caught")
        == ndjson_bench.get("adversarial_streams_total")
        and ndjson_bench.get("sparse_out_of_order_arena_pass") is True
        and ndjson_bench.get("lean4_16672_shared_binder_detected") is True
        and ndjson_bench.get("riemann_151_dead_fields_detected") is True
        and olean_susz_bench.get("susz_official_6_vectors_match") is True
        and olean_susz_bench.get("susz_kernel_digest_cross_exporter_invariant")
        is True
        and olean_susz_bench.get("v50_d01_curried_void_caught") is True
        and olean_susz_bench.get("v50_d02_diamond24_pass") is True
        and olean_susz_bench.get("v50_d03_32_flags_and_rule_p_caught") is True
    )
    if not stage2_passed:
        failures.append("stage2_lean4export_ndjson_and_susz")

    stage3_passed = (
        olean_susz_bench.get("olean_clean_accepted")
        == olean_susz_bench.get("olean_clean_total")
        and olean_susz_bench.get("olean_adversarial_caught")
        == olean_susz_bench.get("olean_adversarial_total")
        and olean_susz_bench.get("olean_clean_total", 0) >= 3
        and olean_susz_bench.get("olean_adversarial_total", 0) >= 6
    )
    if not stage3_passed:
        failures.append("stage3_olean_mmap_v51")

    # Stage 4: 0.00 USD workflow policy + 0 chr(36) self-hygiene check
    self_chr36_bytes = pathlib.Path(__file__).read_bytes().count(36)
    if check_workflow:
        wf_path, wf_source = resolve_workflow_path_v51(
            resolved_root, workflow_relpath
        )
        workflow_audit = audit_workflow_zero_cost_policy_v51(wf_path)
        workflow_audit["workflow_source"] = wf_source
    else:
        workflow_audit = {
            "passed": True,
            "skipped": True,
            "workflow_source": "skipped",
            "estimated_cost_usd": 0.0,
            "cost_budget_usd": COST_BUDGET_USD,
            "chr36_bytes": 0,
            "violations": [],
        }

    stage4_passed = workflow_audit["passed"] is True and self_chr36_bytes == 0
    if not stage4_passed:
        failures.append("stage4_zero_cost_and_hygiene_guard")

    all_passed = len(failures) == 0
    estimated_cost_usd = workflow_audit.get("estimated_cost_usd")

    summary_payload = {
        "schema": "alplab.lake_lean4export_olean_ci_chain.v51",
        "all_passed": all_passed,
        "sorry_ax_count": formal_audit["sorry_ax_count"],
        "estimated_cost_usd": estimated_cost_usd,
        "cost_budget_usd": COST_BUDGET_USD,
        "stage_statuses": {
            "stage1_lake_comparator_v51": stage1_passed,
            "stage2_lean4export_ndjson_and_susz": stage2_passed,
            "stage3_olean_mmap_v51": stage3_passed,
            "stage4_zero_cost_and_hygiene_guard": stage4_passed,
        },
        "metrics": {
            "lake_v51_caught": lake_bench.get("v51_caught"),
            "lake_total_attacks": lake_bench.get("total_attacks"),
            "lake_v51_recall_bps": lake_bench.get("v51_recall_bps"),
            "formal_lean_files_scanned": formal_audit["files_scanned"],
            "lean4export_clean_accepted": ndjson_bench.get(
                "clean_streams_accepted"
            ),
            "lean4export_adversarial_caught": ndjson_bench.get(
                "adversarial_streams_caught"
            ),
            "olean_clean_accepted": olean_susz_bench.get("olean_clean_accepted"),
            "olean_adversarial_caught": olean_susz_bench.get(
                "olean_adversarial_caught"
            ),
            "susz_diamond24_linear_visits": olean_susz_bench.get(
                "v50_d02_diamond24_linear_visits"
            ),
        },
    }
    receipt_sha256 = hashlib.sha256(
        json.dumps(summary_payload, sort_keys=True, separators=(",", ":")).encode(
            "utf-8"
        )
    ).hexdigest()

    return {
        "schema": summary_payload["schema"],
        "all_passed": all_passed,
        "sorry_ax_count": formal_audit["sorry_ax_count"],
        "estimated_cost_usd": estimated_cost_usd,
        "cost_budget_usd": COST_BUDGET_USD,
        "receipt_sha256": receipt_sha256,
        "failures": failures,
        "stages": {
            "stage1_lake_comparator_v51": {
                "passed": stage1_passed,
                "v51_caught": lake_bench.get("v51_caught"),
                "total_attacks": lake_bench.get("total_attacks"),
                "v51_recall_bps": lake_bench.get("v51_recall_bps"),
                "live_formal_repo_field_audit": live_field,
                "formal_zero_sorry_audit": formal_audit,
            },
            "stage2_lean4export_ndjson_and_susz": {
                "passed": stage2_passed,
                "ndjson_clean": f"{ndjson_bench.get('clean_streams_accepted')}/{ndjson_bench.get('clean_streams_total')}",
                "ndjson_adversarial": f"{ndjson_bench.get('adversarial_streams_caught')}/{ndjson_bench.get('adversarial_streams_total')}",
                "susz_official_6_vectors_match": olean_susz_bench.get(
                    "susz_official_6_vectors_match"
                ),
                "susz_kernel_digest_cross_exporter_invariant": olean_susz_bench.get(
                    "susz_kernel_digest_cross_exporter_invariant"
                ),
                "v50_d02_diamond24_linear_visits": olean_susz_bench.get(
                    "v50_d02_diamond24_linear_visits"
                ),
            },
            "stage3_olean_mmap_v51": {
                "passed": stage3_passed,
                "olean_clean": f"{olean_susz_bench.get('olean_clean_accepted')}/{olean_susz_bench.get('olean_clean_total')}",
                "olean_adversarial": f"{olean_susz_bench.get('olean_adversarial_caught')}/{olean_susz_bench.get('olean_adversarial_total')}",
            },
            "stage4_zero_cost_and_hygiene_guard": {
                "passed": stage4_passed,
                "self_chr36_bytes": self_chr36_bytes,
                "workflow_audit": workflow_audit,
            },
        },
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Run chained LakeComparator v5.1, Lean4Export, and OleanMmap CI gate "
            "(enforces 0 sorryAx and 0.00 USD runner cost)."
        )
    )
    parser.add_argument(
        "--repo-root",
        type=pathlib.Path,
        default=None,
        help="Repository root path (defaults to package parent root).",
    )
    parser.add_argument(
        "--workflow",
        type=str,
        default=DEFAULT_WORKFLOW_RELPATH,
        help="Relative path to the GitHub Actions workflow YAML to audit.",
    )
    parser.add_argument(
        "--formal-dir",
        type=str,
        default="formal",
        help="Relative path to the Lean 4 formal directory.",
    )
    parser.add_argument(
        "--skip-workflow-check",
        action="store_true",
        help="Skip auditing the workflow YAML file.",
    )
    parser.add_argument(
        "--json-out",
        type=pathlib.Path,
        default=None,
        help="Optional output path for the deterministic JSON receipt.",
    )
    args = parser.parse_args(argv)

    result = run_lake_lean4export_olean_ci_chain_v51(
        repo_root=args.repo_root,
        workflow_relpath=args.workflow,
        formal_relpath=args.formal_dir,
        check_workflow=not args.skip_workflow_check,
    )
    serialized = json.dumps(result, indent=2, sort_keys=True)
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(serialized + "\n", encoding="utf-8")
    print(serialized)
    return 0 if result["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
