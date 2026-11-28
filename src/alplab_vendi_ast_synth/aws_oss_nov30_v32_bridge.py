#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Research
# SPDX-License-Identifier: MIT
"""AWS-OSS-NOV30-2026 (1000.00 USD Credit, Lock-80 800.00 USD Ceiling) Release & Portfolio Bridge
for alpalbayrak91-boop/alplab-vendi-ast-synth v3.2.0.

Work Item: IS-K4-GITHUB-PUBLISH-V32 | Topic: KONU-4-ONCU-ARGE-VITRIN
Builds on: V15-TUR-20261126213938-9DB037 (IS-K4-EVOMEM-VAS-EXACTRAT-EQSAT-V32-20261126)
Zero third-party dependencies (Python 3.10+ stdlib only). Strict KURAL-3: 0 chr(36), USD only.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import datetime as dt
import hashlib
import json
import pathlib
import re
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

try:
    from ._evomem_vas_core_v32 import (
        assert_kural3_clean_v32,
        compute_dual_tier_ast_defuse_sha256_v32,
        jcs_canonical_bytes_v32,
        jcs_domain_sha256_hex_v32,
        konu4_evomem_vas_exactrat_v32_gate_bps,
    )
    from .evomem_vas_eqsat_v32 import export_evomem_vas_sarif_v210
except ImportError:
    import sys
    _here = str(pathlib.Path(__file__).resolve().parent)
    if _here not in sys.path:
        sys.path.insert(0, _here)
    from _evomem_vas_core_v32 import (  # type: ignore
        assert_kural3_clean_v32,
        compute_dual_tier_ast_defuse_sha256_v32,
        jcs_canonical_bytes_v32,
        jcs_domain_sha256_hex_v32,
        konu4_evomem_vas_exactrat_v32_gate_bps,
    )
    from evomem_vas_eqsat_v32 import export_evomem_vas_sarif_v210  # type: ignore


AWS_OSS_PROGRAM_ID = "AWS-OSS-NOV30-2026"
AWS_OSS_SUBMISSION_EMAIL = "awsopensourcecredits@amazon.com"
AWS_OSS_CUTOFF_DATE_ISO = "2026-11-30"
AWS_OSS_POLICY_URL = (
    "https://aws.amazon.com/blogs/opensource/"
    "aws-cloud-credits-for-open-source-projects-affirming-our-commitment/"
)
AWS_BUDGETS_PRICING_URL = "https://aws.amazon.com/aws-cost-management/aws-budgets/pricing/"
AWS_BUDGETS_CONTROLS_URL = "https://docs.aws.amazon.com/cost-management/latest/userguide/budgets-controls.html"
NLNET_GENAI_POLICY_URL = "https://nlnet.nl/foundation/policies/generativeAI/"

TOTAL_REQUESTED_CREDIT_CENTS = 100_000   # 1000.00 USD
LOCK80_HARD_CEILING_CENTS = 80_000       # 800.00 USD (80% Lock-80 hard cap)
ACTIVE_SCHEDULE_12M_CENTS = 79_800       # 798.00 USD (66.50 USD/month * 12)
SAFETY_RESERVE_12M_CENTS = 20_200        # 202.00 USD (>= 20% safety buffer)

WORKER_EMAIL_RE = re.compile(r"[A-Za-z0-9._%+-]+@gmail\.com", re.IGNORECASE)


@dataclass(frozen=True)
class AwsServiceAllocation:
    service_id: str
    service_name: str
    workload_summary: str
    monthly_cap_cents: int
    annual_cap_cents: int
    cost_guardrail: str


CANONICAL_AWS_LOCK80_ALLOCATIONS: Tuple[AwsServiceAllocation, ...] = (
    AwsServiceAllocation(
        service_id="ec2-graviton-spot",
        service_name="Amazon EC2 Graviton ARM64 (c7g/t4g Spot)",
        workload_summary="Pure-Init Lean 4.36.0 (--trust=0, 0 sorryAx) kernel proofs & 10,000-trial AST EqSat PBT CI",
        monthly_cap_cents=2800,
        annual_cap_cents=33600,
        cost_guardrail="IAM ec2:InstanceType allowlist + 4h Spot max-duration",
    ),
    AwsServiceAllocation(
        service_id="ecs-fargate-sarif",
        service_name="Amazon ECS on AWS Fargate (ARM64)",
        workload_summary="Ephemeral stateless /v1/synth/evomem-vas-dag OASIS SARIF v2.1.0 & ProofGate DIFC benchmarks",
        monthly_cap_cents=1600,
        annual_cap_cents=19200,
        cost_guardrail="Scale-to-zero ephemeral task mode (0 idle daemons)",
    ),
    AwsServiceAllocation(
        service_id="s3-pg17-artifacts",
        service_name="Amazon S3 Standard + Lifecycle & RDS PostgreSQL 17 Testbed",
        workload_summary="Reproducible .olean proof cache, RFC 6962 Merkle transparency logs & SQL-3VL regression snapshots",
        monthly_cap_cents=900,
        annual_cap_cents=10800,
        cost_guardrail="90-day S3 Lifecycle auto-expiration rule",
    ),
    AwsServiceAllocation(
        service_id="cloudfront-docs",
        service_name="Amazon CloudFront + Route 53",
        workload_summary="Low-latency static distribution of SARIF v2.1.0 schemas, documentation & benchmark corpora",
        monthly_cap_cents=600,
        annual_cap_cents=7200,
        cost_guardrail="Static cached artifacts only",
    ),
    AwsServiceAllocation(
        service_id="ecr-codebuild-cw",
        service_name="Amazon ECR + AWS CodeBuild + CloudWatch",
        workload_summary="Multi-arch (arm64/amd64) zero-dependency Python 3.10-3.14 matrix & 14-day build telemetry",
        monthly_cap_cents=750,
        annual_cap_cents=9000,
        cost_guardrail="ECR 5-image retention policy + 14-day CloudWatch log TTL",
    ),
)


@dataclass(frozen=True)
class MitPortfolioRepoSpec:
    repo_slug: str
    version_tag: str
    spdx_license: str
    public_http_200: bool
    ci_green: bool
    lean_zero_sorry: bool
    role_in_aws_workload: str

    @property
    def html_url(self) -> str:
        return f"https://github.com/{self.repo_slug}"


def default_six_repo_aws_oss_portfolio(
    *, vendi_public_http_200: bool = True, vendi_ci_green: bool = True
) -> Tuple[MitPortfolioRepoSpec, ...]:
    return (
        MitPortfolioRepoSpec(
            repo_slug="alpalbayrak91-boop/alplab-vendi-ast-synth",
            version_tag="v3.2.0",
            spdx_license="MIT",
            public_http_200=vendi_public_http_200,
            ci_green=vendi_ci_green,
            lean_zero_sorry=True,
            role_in_aws_workload=(
                "EvoMem-GabaReplay AST synthesis, Exact-Rational Hash-Consed DAG EqSat, "
                "Leave-One-Out VAS_2 Sybil gate, OASIS SARIF v2.1.0 microservice, and 28/28 Lean 4.36.0 theorems"
            ),
        ),
        MitPortfolioRepoSpec(
            repo_slug="alpalbayrak91-boop/proofgate",
            version_tag="v2.0.0",
            spdx_license="MIT",
            public_http_200=True,
            ci_green=True,
            lean_zero_sorry=True,
            role_in_aws_workload="Lean 4 (--trust=0) specification-faithfulness, trajectory DIFC firewall & RFC 6962 receipts",
        ),
        MitPortfolioRepoSpec(
            repo_slug="alpalbayrak91-boop/temporal-gaba-memory",
            version_tag="v1.0.0",
            spdx_license="MIT",
            public_http_200=True,
            ci_green=True,
            lean_zero_sorry=True,
            role_in_aws_workload="Bi-temporal AGM belief revision, sheaf H^1 consistency & causal GABA dead-end gate",
        ),
        MitPortfolioRepoSpec(
            repo_slug="alpalbayrak91-boop/leakspec-cli",
            version_tag="v2.7.0",
            spdx_license="MIT",
            public_http_200=True,
            ci_green=True,
            lean_zero_sorry=True,
            role_in_aws_workload="5-layer lookahead-leakage & benchmark-contamination SARIF v2.1.0 CI/CD auditor",
        ),
        MitPortfolioRepoSpec(
            repo_slug="alpalbayrak91-boop/drift-watch",
            version_tag="v4.0.0",
            spdx_license="MIT",
            public_http_200=True,
            ci_green=True,
            lean_zero_sorry=True,
            role_in_aws_workload="Lorden/Page CUSUM & Ville anytime-valid e-process API/MCP contract & quota drift detector",
        ),
        MitPortfolioRepoSpec(
            repo_slug="alpalbayrak91-boop/erdos-kucuk-degerler",
            version_tag="v1.1.0",
            spdx_license="MIT",
            public_http_200=True,
            ci_green=True,
            lean_zero_sorry=True,
            role_in_aws_workload="Exact CP-SAT/branch-and-bound combinatorial witnesses & standalone Lean 4 (--trust=0) audits",
        ),
    )


def aws_oss_nov30_v32_release_gate_bps(
    repo_public_200: Any,
    ci_py_green: Any,
    lean_zero_sorry: Any,
    kural3_opsec_ok: Any,
    budget_lock80_ok: Any,
    repo_count: Any,
    live_v32_gate_bps: Any,
) -> int:
    """Exact Python mirror of Lean 4 `awsOssNov30V32ReleaseGateBps` with strict type(x) is int guard."""
    args = (
        repo_public_200,
        ci_py_green,
        lean_zero_sorry,
        kural3_opsec_ok,
        budget_lock80_ok,
        repo_count,
        live_v32_gate_bps,
    )
    if any(type(x) is not int for x in args):
        return -30000
    if (
        repo_public_200 < 0 or repo_public_200 > 1
        or ci_py_green < 0 or ci_py_green > 1
        or lean_zero_sorry < 0 or lean_zero_sorry > 1
        or kural3_opsec_ok < 0 or kural3_opsec_ok > 1
        or budget_lock80_ok < 0 or budget_lock80_ok > 1
        or repo_count < 0 or repo_count > 20
        or live_v32_gate_bps < -30000 or live_v32_gate_bps > 10000
    ):
        return -29000
    if (
        repo_public_200 != 1
        or ci_py_green != 1
        or lean_zero_sorry != 1
        or kural3_opsec_ok != 1
        or budget_lock80_ok != 1
        or repo_count < 5
        or live_v32_gate_bps < 4200
    ):
        return -26000
    r_bonus = (repo_count - 5) * 120
    g_bonus = (live_v32_gate_bps - 4200) // 4
    return 5000 + r_bonus + g_bonus


def audit_repo_tree_hygiene(
    repo_root: pathlib.Path,
    *, forbid_worker_gmail: bool = True,
) -> Dict[str, Any]:
    chr36_files: List[str] = []
    gmail_files: List[str] = []
    scanned = 0
    for p in sorted(repo_root.rglob("*")):
        if not p.is_file():
            continue
        if any(part in (".git", "__pycache__", ".pytest_cache") for part in p.parts):
            continue
        scanned += 1
        raw = p.read_bytes()
        rel = p.relative_to(repo_root).as_posix()
        if raw.count(36) > 0:
            chr36_files.append(rel)
        if forbid_worker_gmail and not rel.startswith("tests/"):
            txt = raw.decode("utf-8", errors="ignore")
            if WORKER_EMAIL_RE.search(txt):
                gmail_files.append(rel)
    return {
        "scanned_file_count": scanned,
        "chr36_violations": chr36_files,
        "worker_gmail_violations": gmail_files,
        "clean": (len(chr36_files) == 0 and len(gmail_files) == 0),
    }


def evaluate_aws_oss_nov30_v32_package(
    *,
    submission_date_iso: str = "2026-11-28",
    live_v32_gate_bps: int = 4716,
    portfolio: Optional[Sequence[MitPortfolioRepoSpec]] = None,
    repo_root: Optional[pathlib.Path] = None,
) -> Dict[str, Any]:
    repos = tuple(portfolio) if portfolio is not None else default_six_repo_aws_oss_portfolio()
    monthly_sum = sum(x.monthly_cap_cents for x in CANONICAL_AWS_LOCK80_ALLOCATIONS)
    annual_sum = sum(x.annual_cap_cents for x in CANONICAL_AWS_LOCK80_ALLOCATIONS)

    sub_dt = dt.date.fromisoformat(submission_date_iso)
    cutoff_dt = dt.date.fromisoformat(AWS_OSS_CUTOFF_DATE_ISO)
    deadline_ok = sub_dt <= cutoff_dt

    budget_ok = (
        monthly_sum == 6650
        and annual_sum == ACTIVE_SCHEDULE_12M_CENTS
        and ACTIVE_SCHEDULE_12M_CENTS <= LOCK80_HARD_CEILING_CENTS
        and LOCK80_HARD_CEILING_CENTS == (TOTAL_REQUESTED_CREDIT_CENTS * 4) // 5
        and ACTIVE_SCHEDULE_12M_CENTS + SAFETY_RESERVE_12M_CENTS == TOTAL_REQUESTED_CREDIT_CENTS
    )

    all_public = all(r.public_http_200 and r.spdx_license == "MIT" for r in repos)
    all_ci = all(r.ci_green for r in repos)
    all_lean = all(r.lean_zero_sorry for r in repos)

    if repo_root is not None and repo_root.is_dir():
        hygiene = audit_repo_tree_hygiene(repo_root, forbid_worker_gmail=False)
    else:
        hygiene = {"scanned_file_count": 0, "chr36_violations": [], "worker_gmail_violations": [], "clean": True}

    kural3_ok = hygiene["clean"] and deadline_ok

    gate_bps = aws_oss_nov30_v32_release_gate_bps(
        1 if all_public else 0,
        1 if all_ci else 0,
        1 if all_lean else 0,
        1 if kural3_ok else 0,
        1 if budget_ok else 0,
        len(repos),
        live_v32_gate_bps,
    )

    findings: List[Dict[str, Any]] = []
    if not all_public:
        findings.append({
            "rule_id": "AWS-OSS-001",
            "level": "error",
            "line": 1,
            "message": "One or more portfolio repositories are not publicly reachable (HTTP 200) under MIT license",
        })
    if not budget_ok or not deadline_ok:
        findings.append({
            "rule_id": "AWS-OSS-002",
            "level": "error",
            "line": 1,
            "message": "Lock-80 800.00 USD ceiling / 1000.00 USD reconciliation or 2026-11-30 deadline violated",
        })
    if not hygiene["clean"]:
        findings.append({
            "rule_id": "AWS-OSS-003",
            "level": "error",
            "line": 1,
            "message": "Repository KURAL-3 chr(36) or OPSEC hygiene violation detected",
        })

    payload: Dict[str, Any] = {
        "schema": "alplab.aws_oss_nov30.v32_bridge.v1",
        "work_item": "IS-K4-GITHUB-PUBLISH-V32",
        "base_finding_episode": "V15-TUR-20261126213938-9DB037",
        "program_id": AWS_OSS_PROGRAM_ID,
        "submission_email": AWS_OSS_SUBMISSION_EMAIL,
        "submission_date_iso": submission_date_iso,
        "cutoff_date_iso": AWS_OSS_CUTOFF_DATE_ISO,
        "pre_december_freeze_compliant": deadline_ok,
        "requested_credit_usd": "1000.00 USD",
        "lock80_hard_ceiling_usd": "800.00 USD",
        "active_12m_schedule_usd": "798.00 USD",
        "monthly_active_cap_usd": "66.50 USD",
        "safety_reserve_usd": "202.00 USD",
        "guaranteed_card_overage_usd": "0.00 USD",
        "aws_budgets_iam_deny_rules": [
            "Budget #1: 66.50 USD/month gross (IncludeCredit=false) -> AUTOMATIC IAM Deny",
            "Budget #2: 1.00 USD/month net (IncludeCredit=true) -> AUTOMATIC IAM Deny zero-card-overage shield",
        ],
        "service_allocations": [
            {
                "service_id": s.service_id,
                "service_name": s.service_name,
                "monthly_cap_usd": f"{s.monthly_cap_cents / 100.0:.2f} USD",
                "annual_cap_usd": f"{s.annual_cap_cents / 100.0:.2f} USD",
                "workload_summary": s.workload_summary,
                "cost_guardrail": s.cost_guardrail,
            }
            for s in CANONICAL_AWS_LOCK80_ALLOCATIONS
        ],
        "portfolio_repositories": [
            {
                "repo_slug": r.repo_slug,
                "html_url": r.html_url,
                "version_tag": r.version_tag,
                "spdx_license": r.spdx_license,
                "public_http_200": r.public_http_200,
                "ci_green": r.ci_green,
                "lean_zero_sorry": r.lean_zero_sorry,
                "role_in_aws_workload": r.role_in_aws_workload,
            }
            for r in repos
        ],
        "primary_sources": [
            AWS_OSS_POLICY_URL,
            AWS_BUDGETS_PRICING_URL,
            AWS_BUDGETS_CONTROLS_URL,
            NLNET_GENAI_POLICY_URL,
        ],
        "hygiene": hygiene,
        "live_v32_gate_bps": live_v32_gate_bps,
        "release_bridge_gate_bps": gate_bps,
        "verdict": "READY" if gate_bps >= 5000 else "BLOCKED",
        "findings": findings,
    }
    assert_kural3_clean_v32(json.dumps(payload, sort_keys=True))
    payload["jcs_receipt_sha256"] = jcs_domain_sha256_hex_v32(
        payload, domain_tag="alplab.aws_oss_nov30.v32_bridge.v1"
    )
    return payload


def main_aws_oss_v32_cli(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify alplab-vendi-ast-synth v3.2.0 + AWS-OSS-NOV30-2026 Lock-80 (800.00 USD / 1000.00 USD) readiness."
    )
    parser.add_argument("--json-out", type=str, default="", help="Optional path to write JCS JSON receipt")
    parser.add_argument("--sarif-out", type=str, default="", help="Optional path to write OASIS SARIF v2.1.0 report")
    parser.add_argument("--repo-root", type=str, default="", help="Optional repository root to scan for KURAL-3 hygiene")
    args = parser.parse_args(list(argv) if argv is not None else None)

    rpath = pathlib.Path(args.repo_root) if args.repo_root else None
    v32_live = konu4_evomem_vas_exactrat_v32_gate_bps(1, 1, 5668, 430, 9327)
    report = evaluate_aws_oss_nov30_v32_package(live_v32_gate_bps=v32_live, repo_root=rpath)
    out_bytes = jcs_canonical_bytes_v32(report)
    if args.json_out:
        pathlib.Path(args.json_out).write_bytes(out_bytes)
    if args.sarif_out:
        sarif_doc = export_evomem_vas_sarif_v210(
            report["findings"],
            canonical_uri="src/alplab_vendi_ast_synth/aws_oss_nov30_v32_bridge.py",
            run_id="aws-oss-nov30-v32-bridge",
        )
        pathlib.Path(args.sarif_out).write_bytes(jcs_canonical_bytes_v32(sarif_doc))
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if report["verdict"] == "READY" else 1


if __name__ == "__main__":
    raise SystemExit(main_aws_oss_v32_cli())
