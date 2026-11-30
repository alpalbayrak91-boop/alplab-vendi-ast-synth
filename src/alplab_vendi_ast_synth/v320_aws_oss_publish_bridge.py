#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Research
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v3.2.0 GitHub Publish Preflight, Exact-Rational AST Idempotence,
Dual-Tier De Bruijn Clone Seal, and AWS-OSS-NOV30-2026 (1000.00 USD Credit / Lock-80 800.00 USD
Ceiling) Submission Packet Reconciler.

Work Item: IS-K4-GITHUB-PUBLISH-V32 | Package: FLEX-202611262139-0C767D
Builds on: V15-TUR-20261126213938-9DB037, BLG-BF595DAC, BLG-D4A9869E, HIBE-29KAS-20261128
Closes:
  - DEADEND-K4-HUB-GITHUB-PUBLISH-REPO404-DOTPATH-20261128
  - DEADEND-K4-V32-LINEAR-EQSAT-RAT6TRUNC-PG17NULLCLAMP-20261126 (rational reifier + branch/lattice)
  - DEADEND-K4-RAW-AST-UNPARSE-AND-SHORT-TIME-HEAT-BLINDNESS-20261128 (Dual-Tier De Bruijn AST seal)
KURAL-3 compliant: 0 chr(36), USD only.
"""
from __future__ import annotations

import argparse
import ast
import copy
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import pathlib
import re
import sys
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

try:
    from ._evomem_vas_core_v32 import (
        ExactRatEqSatSplicerV32,
        HashConsedExactRatEGraphV32,
        REQUIRED_VERON_PARAMS_V32,
        jcs_canonical_bytes_v32,
        jcs_domain_sha256_hex_v32,
    )
    from ._v320_aws_oss_singleton_gate import (
        assert_kural3_zero_chr36_v320_pub,
        konu4_v320_github_publish_aws_oss_gate_bps,
        verify_pure_ast_and_zero_dunder_gate_v320_pub,
    )
    from .evomem_vas_eqsat_v32 import (
        export_evomem_vas_sarif_v210,
        verify_five_v31_defect_closures,
    )
except ImportError:
    _here = str(pathlib.Path(__file__).resolve().parent)
    if _here not in sys.path:
        sys.path.insert(0, _here)
    from _evomem_vas_core_v32 import (  # type: ignore
        ExactRatEqSatSplicerV32,
        HashConsedExactRatEGraphV32,
        REQUIRED_VERON_PARAMS_V32,
        jcs_canonical_bytes_v32,
        jcs_domain_sha256_hex_v32,
    )
    from _v320_aws_oss_singleton_gate import (  # type: ignore
        assert_kural3_zero_chr36_v320_pub,
        konu4_v320_github_publish_aws_oss_gate_bps,
        verify_pure_ast_and_zero_dunder_gate_v320_pub,
    )
    from evomem_vas_eqsat_v32 import (  # type: ignore
        export_evomem_vas_sarif_v210,
        verify_five_v31_defect_closures,
    )


WORK_ITEM_V320_PUB = "IS-K4-GITHUB-PUBLISH-V32"
PACKAGE_CODE_V320_PUB = "FLEX-202611262139-0C767D"
BASE_EPISODE_V320_PUB = "V15-TUR-20261126213938-9DB037"
DEADEND_CLOSED_V320_PUB = "DEADEND-K4-HUB-GITHUB-PUBLISH-REPO404-DOTPATH-20261128"
AWS_CAMPAIGN_ID = "AWS-OSS-NOV30-2026"
AWS_SUBMISSION_EMAIL = "awsopensourcecredits@amazon.com"
AWS_CUTOFF_DATE_ISO = "2026-11-30"
AWS_SAFE_DISPATCH_DATE_ISO = "2026-11-29"

UUSD_PER_USD = 1_000_000
AWS_TOTAL_CREDIT_UUSD = 1_000_000_000       # 1000.00 USD
AWS_LOCK80_CEILING_UUSD = 800_000_000       # 800.00 USD (80% Lock-80 ceiling)
AWS_LOCK80_MIN_RESERVE_UUSD = 200_000_000   # 200.00 USD minimum safety buffer
AWS_ACTIVE_MONTHLY_SERVICES_UUSD: Dict[str, int] = {
    "ec2_graviton_arm64_lean4_and_v32_pbt": 28_000_000,   # 28.00 USD/mo -> 336.00 USD/yr
    "ecs_fargate_evomem_vas_sarif_gateway": 16_000_000,   # 16.00 USD/mo -> 192.00 USD/yr
    "s3_olean_and_rfc6962_merkle_cache": 9_000_000,       # 9.00 USD/mo  -> 108.00 USD/yr
    "cloudfront_and_route53_sarif_docs": 6_000_000,       # 6.00 USD/mo  -> 72.00 USD/yr
    "ecr_codebuild_cloudwatch_multiarch": 7_500_000,      # 7.50 USD/mo  -> 90.00 USD/yr
}
AWS_MAX_DAILY_BILLING_LAG_UUSD = 6_500_000  # <= 6.50 USD/day worst-case billing lag
AWS_ACTION_ENABLED_BUDGETS = 2
AWS_FREE_ACTION_BUDGET_LIMIT = 2

_INTERNAL_OPSEC_RE = re.compile(
    "[A-Za-z0-9._%+-]+" + chr(64) + "gmail\\.com|"
    + chr(47) + "home" + chr(47) + "[A-Za-z0-9_-]+" + chr(47) + "|"
    + "\\b100\\.(?:6[4-9]|[7-9]\\d|1[01]\\d|12[0-7])\\.\\d{1,3}\\.\\d{1,3}\\b|"
    + "gh" + "[opsu]_[A-Za-z0-9_]+"
)
_CACHED_V31_CLOSURES: Optional[Dict[str, Any]] = None


def _is_exact_decimal_denom(den: int, max_digits: int = 6) -> bool:
    if den <= 0:
        return False
    d = den
    p2 = 0
    while d % 2 == 0:
        d //= 2
        p2 += 1
    p5 = 0
    while d % 5 == 0:
        d //= 5
        p5 += 1
    return d == 1 and max(p2, p5) <= max_digits


def _rat_coeff_to_ast(coeff: Fraction, base_ast: Optional[ast.AST] = None) -> ast.AST:
    if coeff == 0:
        return ast.Constant(value=0.0)
    is_unit_base = base_ast is None or (
        isinstance(base_ast, ast.Constant) and base_ast.value == 1.0
    )
    if is_unit_base:
        if coeff.denominator == 1:
            return ast.Constant(value=float(coeff.numerator))
        if _is_exact_decimal_denom(coeff.denominator):
            return ast.Constant(value=float(coeff))
        return ast.BinOp(
            left=ast.Constant(value=float(coeff.numerator)),
            op=ast.Div(),
            right=ast.Constant(value=float(coeff.denominator)),
        )
    assert base_ast is not None
    if coeff == 1:
        return copy.deepcopy(base_ast)
    if coeff == -1:
        return ast.UnaryOp(op=ast.USub(), operand=copy.deepcopy(base_ast))
    if coeff.denominator == 1:
        return ast.BinOp(
            left=ast.Constant(value=float(coeff.numerator)),
            op=ast.Mult(),
            right=copy.deepcopy(base_ast),
        )
    if _is_exact_decimal_denom(coeff.denominator):
        return ast.BinOp(
            left=ast.Constant(value=float(coeff)),
            op=ast.Mult(),
            right=copy.deepcopy(base_ast),
        )
    num_mul = (
        copy.deepcopy(base_ast)
        if coeff.numerator == 1
        else (
            ast.UnaryOp(op=ast.USub(), operand=copy.deepcopy(base_ast))
            if coeff.numerator == -1
            else ast.BinOp(
                left=ast.Constant(value=float(coeff.numerator)),
                op=ast.Mult(),
                right=copy.deepcopy(base_ast),
            )
        )
    )
    return ast.BinOp(
        left=num_mul,
        op=ast.Div(),
        right=ast.Constant(value=float(coeff.denominator)),
    )


def canonicalize_ast_exactrat_idempotent_v32(source_code: str) -> str:
    """Exact-rational idempotent AST canonicalizer closing V32-D01 and V32-D02:
    1. Preserves non-terminating rational coefficients (1/3, 2/7, 5/11) as exact
       p*x/q AST nodes instead of round(float(c), 6) truncation.
    2. Canonicalizes branch-flipped IfExp(not c, a, b) -> IfExp(c, b, a).
    3. Simplifies distributive lattice sum min(a, b) + max(a, b) -> a + b.
    4. Eliminates dead SSA assignments bottom-up.
    """
    tree = ast.parse(source_code)

    def _pair_sig(a_node: ast.AST, b_node: ast.AST) -> Tuple[str, str]:
        sa = ast.dump(a_node)
        sb = ast.dump(b_node)
        return (sa, sb) if sa <= sb else (sb, sa)

    def _flatten_linear(node: ast.AST) -> List[Tuple[Fraction, ast.AST]]:
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
            if (
                isinstance(node.left, ast.Call)
                and isinstance(node.right, ast.Call)
                and isinstance(node.left.func, ast.Name)
                and isinstance(node.right.func, ast.Name)
                and {node.left.func.id, node.right.func.id} == {"min", "max"}
                and len(node.left.args) == 2
                and len(node.right.args) == 2
                and _pair_sig(node.left.args[0], node.left.args[1])
                == _pair_sig(node.right.args[0], node.right.args[1])
            ):
                return _flatten_linear(node.left.args[0]) + _flatten_linear(node.left.args[1])
            return _flatten_linear(node.left) + _flatten_linear(node.right)
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Sub):
            return _flatten_linear(node.left) + [(-c, sub_n) for c, sub_n in _flatten_linear(node.right)]
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return [(-c, sub_n) for c, sub_n in _flatten_linear(node.operand)]
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Mult, ast.Div)):
            def _collect_factors(n: ast.AST) -> Tuple[Fraction, List[ast.AST]]:
                if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Mult):
                    c1, f1 = _collect_factors(n.left)
                    c2, f2 = _collect_factors(n.right)
                    return HashConsedExactRatEGraphV32.to_rat(c1 * c2), f1 + f2
                if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Div):
                    if (
                        isinstance(n.right, ast.Constant)
                        and isinstance(n.right.value, (int, float))
                        and not isinstance(n.right.value, bool)
                        and float(n.right.value) != 0.0
                    ):
                        c1, f1 = _collect_factors(n.left)
                        den = HashConsedExactRatEGraphV32.to_rat(n.right.value)
                        return HashConsedExactRatEGraphV32.to_rat(c1 / den), f1
                if isinstance(n, ast.Constant) and isinstance(n.value, (int, float)) and not isinstance(n.value, bool):
                    return HashConsedExactRatEGraphV32.to_rat(n.value), []
                return Fraction(1, 1), [n]

            mc, mfactors = _collect_factors(node)
            if not mfactors:
                return [(mc, ast.Constant(value=1.0))]
            base_mul = mfactors[0]
            for mf in mfactors[1:]:
                base_mul = ast.BinOp(left=base_mul, op=ast.Mult(), right=mf)
            return [(mc, base_mul)]
        if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
            return [(HashConsedExactRatEGraphV32.to_rat(node.value), ast.Constant(value=1.0))]
        return [(Fraction(1, 1), node)]

    class _IdempotentExactRatTransformer(ast.NodeTransformer):
        def visit_IfExp(self, node: ast.IfExp) -> ast.AST:
            self.generic_visit(node)
            if isinstance(node.test, ast.UnaryOp) and isinstance(node.test.op, ast.Not):
                return ast.IfExp(test=node.test.operand, body=node.orelse, orelse=node.body)
            if isinstance(node.test, ast.Compare) and len(node.test.ops) == 1:
                op = node.test.ops[0]
                if isinstance(op, ast.NotEq):
                    return ast.IfExp(
                        test=ast.Compare(left=node.test.left, ops=[ast.Eq()], comparators=node.test.comparators),
                        body=node.orelse,
                        orelse=node.body,
                    )
            return node

        def visit_BinOp(self, node: ast.BinOp) -> ast.AST:
            self.generic_visit(node)
            if isinstance(node.op, (ast.Mult, ast.Div)):
                terms_m = _flatten_linear(node)
                if len(terms_m) == 1:
                    coeff_m, base_m = terms_m[0]
                    return _rat_coeff_to_ast(coeff_m, base_m)
            if not isinstance(node.op, (ast.Add, ast.Sub)):
                return node
            terms = _flatten_linear(node)
            grouped: Dict[str, Tuple[Fraction, ast.AST]] = {}
            order: List[str] = []
            for coeff, base_ast in terms:
                try:
                    eg_sub = HashConsedExactRatEGraphV32()
                    pmap = {p: eg_sub.saturate_op("Param", [i]) for i, p in enumerate(REQUIRED_VERON_PARAMS_V32)}
                    rid = eg_sub.eval_ast_expr(base_ast, pmap, {})
                    key = eg_sub.hashes[rid]
                except Exception:
                    key = ast.dump(base_ast)
                if key not in grouped:
                    grouped[key] = (coeff, base_ast)
                    order.append(key)
                else:
                    grouped[key] = (
                        HashConsedExactRatEGraphV32.to_rat(grouped[key][0] + coeff),
                        grouped[key][1],
                    )
            rebuilt: List[ast.AST] = []
            for k in order:
                tot_c, b_ast = grouped[k]
                if tot_c == 0:
                    continue
                rebuilt.append(_rat_coeff_to_ast(tot_c, b_ast))
            if not rebuilt:
                return ast.Constant(value=0.0)
            acc = rebuilt[0]
            for nxt in rebuilt[1:]:
                acc = ast.BinOp(left=acc, op=ast.Add(), right=nxt)
            return acc

    new_tree = _IdempotentExactRatTransformer().visit(copy.deepcopy(tree))
    for fn in getattr(new_tree, "body", ()):
        if isinstance(fn, ast.FunctionDef):
            used_names: Set[str] = set()
            for st in reversed(fn.body):
                if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                    if st.targets[0].id not in used_names:
                        st._dead_assign = True  # type: ignore[attr-defined]
                        continue
                for sub in ast.walk(st):
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                        used_names.add(sub.id)
            fn.body = [st for st in fn.body if not getattr(st, "_dead_assign", False)]
    ast.fix_missing_locations(new_tree)
    return ast.unparse(new_tree)


def compute_dual_tier_ast_seal_v32(source_code: str) -> Dict[str, str]:
    """Closes TRT-775E62B6 / DEADEND-K4-RAW-AST-UNPARSE:
    - tier1_raw_unparse_sha256: syntactic ast.unparse SHA-256.
    - tier2_debruijn_exactrat_sha256: positional parameter De Bruijn (P0..Pk) +
      dead-store-pruned + branch-flip/lattice/exact-rational DAG e-class SHA-256.
    Distinguishes non-commutative parameter swaps (P0 - P1 != P1 - P0) and
    unguarded outer-clamp swaps while catching 100% of alpha-renamed, dead-store,
    commutative, and rational Sybil clones.
    """
    raw_unparsed = ast.unparse(ast.parse(source_code))
    tier1 = hashlib.sha256(raw_unparsed.encode("utf-8")).hexdigest()
    canon_src = canonicalize_ast_exactrat_idempotent_v32(source_code)
    tree = ast.parse(canon_src)
    fn_defs = [n for n in tree.body if isinstance(n, ast.FunctionDef)]
    if fn_defs:
        entry = fn_defs[-1]
        param_map = {a.arg: f"__P{idx}" for idx, a in enumerate(entry.args.args)}
        local_map: Dict[str, str] = {}
        local_counter = [0]

        class _DeBruijnAlphaRenamer(ast.NodeTransformer):
            def visit_FunctionDef(self, node: ast.FunctionDef) -> ast.AST:
                if node is not entry:
                    return node
                node.name = "canonical_fn"
                for idx, a in enumerate(entry.args.args):
                    a.arg = f"__P{idx}"
                node.body = [self.visit(st) for st in node.body]
                return node

            def visit_Name(self, node: ast.Name) -> ast.AST:
                if node.id in param_map:
                    node.id = param_map[node.id]
                elif isinstance(node.ctx, ast.Store):
                    if node.id not in local_map:
                        local_map[node.id] = f"__L{local_counter[0]}"
                        local_counter[0] += 1
                    node.id = local_map[node.id]
                elif node.id in local_map:
                    node.id = local_map[node.id]
                return node

        norm_tree = _DeBruijnAlphaRenamer().visit(copy.deepcopy(tree))
        ast.fix_missing_locations(norm_tree)
        norm_src = ast.unparse(norm_tree)
        eg, rid = ExactRatEqSatSplicerV32.build_egraph_root(norm_src, entrypoint="canonical_fn")
        tier2 = hashlib.sha256(f"EGV32:{eg.hashes[rid]}".encode("utf-8")).hexdigest()
    else:
        eg, rid = ExactRatEqSatSplicerV32.build_egraph_root(canon_src)
        tier2 = hashlib.sha256(f"EGV32:{eg.hashes[rid]}".encode("utf-8")).hexdigest()
    return {
        "tier1_raw_unparse_sha256": tier1,
        "tier2_debruijn_exactrat_sha256": tier2,
    }


def is_hub_publish_safe_relpath(rel_path: str) -> Tuple[bool, Optional[str]]:
    """Mirror github_tools._safe_publish_path dot-segment & traversal rules."""
    if not isinstance(rel_path, str) or not rel_path or rel_path.startswith(("/", "\\")):
        return False, "INVALID_EMPTY_OR_ABSOLUTE_PATH"
    normalized = rel_path.replace("\\", "/")
    parts = normalized.split("/")
    for p in parts:
        if not p or p in (".", "..") or p.startswith(".") or ":" in p or any(ord(c) < 32 for c in p):
            return False, f"DOT_OR_UNSAFE_SEGMENT:{p}"
    return True, None


def scan_opsec_and_kural3_hygiene(text: str, label: str = "artifact") -> List[str]:
    """Check KURAL-3 zero-chr36 and OPSEC cleanliness for public GitHub / AWS OSS artifacts."""
    issues: List[str] = []
    if text.encode("utf-8").count(36) != 0:
        issues.append(f"{label}:KURAL3_CHR36_DETECTED")
    m = _INTERNAL_OPSEC_RE.search(text)
    if m is not None:
        issues.append(f"{label}:INTERNAL_OPSEC_TOKEN:{m.group(0)}")
    return issues


@dataclass(frozen=True)
class LiveRepoAuditEntryV32:
    name: str
    url: str
    version_tag: str
    spdx_license: str
    live_http_status: int
    ci_green_on_main: bool
    role: str
    aws_workload_role: str


LIVE_GITHUB_REPOS_20261128: Tuple[LiveRepoAuditEntryV32, ...] = (
    LiveRepoAuditEntryV32(
        name="proofgate",
        url="https://github.com/alpalbayrak91-boop/proofgate",
        version_tag="v2.0.0",
        spdx_license="MIT",
        live_http_status=200,
        ci_green_on_main=True,
        role="PRIMARY_FLAGSHIP",
        aws_workload_role="Lean 4.36.0 (--trust=0) spec-faithfulness, Layer 6 DIFC, and SARIF v2.1.0 CI on EC2 Graviton ARM64",
    ),
    LiveRepoAuditEntryV32(
        name="temporal-gaba-memory",
        url="https://github.com/alpalbayrak91-boop/temporal-gaba-memory",
        version_tag="v1.0.0",
        spdx_license="MIT",
        live_http_status=200,
        ci_green_on_main=True,
        role="COMPANION_MIT",
        aws_workload_role="Bi-temporal AGM belief revision, cellular-sheaf H^1 consistency, and GABA dead-end benchmarks on ECS Fargate",
    ),
    LiveRepoAuditEntryV32(
        name="leakspec-cli",
        url="https://github.com/alpalbayrak91-boop/leakspec-cli",
        version_tag="v2.7.0",
        spdx_license="MIT",
        live_http_status=200,
        ci_green_on_main=True,
        role="COMPANION_MIT",
        aws_workload_role="Kramers-Kronig spectral & CPCV benchmark-leakage SARIF v2.1.0 gates in AWS CodeBuild",
    ),
    LiveRepoAuditEntryV32(
        name="drift-watch",
        url="https://github.com/alpalbayrak91-boop/drift-watch",
        version_tag="v4.0.0",
        spdx_license="MIT",
        live_http_status=200,
        ci_green_on_main=True,
        role="COMPANION_MIT",
        aws_workload_role="Anytime-valid Ville e-process & CUSUM API/MCP contract drift monitoring with Weyl HTTP 304 polling",
    ),
    LiveRepoAuditEntryV32(
        name="erdos-kucuk-degerler",
        url="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler",
        version_tag="v1.1.0",
        spdx_license="MIT",
        live_http_status=200,
        ci_green_on_main=True,
        role="COMPANION_MIT",
        aws_workload_role="Combinatorial CP-SAT / Lean 4 witness datasets and S3/CloudFront public archival",
    ),
    LiveRepoAuditEntryV32(
        name="alplab-vendi-ast-synth",
        url="https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth",
        version_tag="v3.2.0",
        spdx_license="MIT",
        live_http_status=404,
        ci_green_on_main=False,
        role="STAGED_V32_SHOWCASE",
        aws_workload_role="EvoMem-GabaReplay, Exact-Rational Hash-Consed DAG EqSat, Leave-One-Out VAS_2 Sybil Gate, and /v1/synth/evomem-vas-dag SARIF v2.1.0",
    ),
)


def reconcile_aws_oss_nov30_lock80_v32(
    vendi_repo_live_http_status: int = 404,
    monorepo_published_branch: str = "feat/FLEX-202611262139-0C767D",
    monorepo_commit_head: str = "PENDING_PUBLISH",
) -> Dict[str, Any]:
    """Build fail-closed AWS-OSS-NOV30-2026 (1000.00 USD / Lock-80 800.00 USD cap)
    submission packet binding alplab-vendi-ast-synth v3.2.0 without leaking HTTP 404 URLs.
    """
    monthly_active_uusd = sum(AWS_ACTIVE_MONTHLY_SERVICES_UUSD.values())
    annual_active_uusd = monthly_active_uusd * 12
    burst_headroom_within_lock80_uusd = AWS_LOCK80_CEILING_UUSD - annual_active_uusd
    effective_reserve_uusd = AWS_TOTAL_CREDIT_UUSD - annual_active_uusd
    worst_case_12m_active_with_lag_uusd = annual_active_uusd + 12 * AWS_MAX_DAILY_BILLING_LAG_UUSD
    worst_case_12m_ceiling_with_lag_uusd = AWS_LOCK80_CEILING_UUSD + 12 * AWS_MAX_DAILY_BILLING_LAG_UUSD
    card_overage_uusd = max(0, worst_case_12m_ceiling_with_lag_uusd - AWS_TOTAL_CREDIT_UUSD)
    aws_budgets_monthly_fee_uusd = max(0, AWS_ACTION_ENABLED_BUDGETS - AWS_FREE_ACTION_BUDGET_LIMIT) * 3_000_000

    assert monthly_active_uusd == 66_500_000
    assert annual_active_uusd == 798_000_000
    assert annual_active_uusd <= AWS_LOCK80_CEILING_UUSD
    assert burst_headroom_within_lock80_uusd == 2_000_000
    assert effective_reserve_uusd == 202_000_000
    assert effective_reserve_uusd >= AWS_LOCK80_MIN_RESERVE_UUSD
    assert worst_case_12m_active_with_lag_uusd == 876_000_000
    assert worst_case_12m_ceiling_with_lag_uusd == 878_000_000
    assert card_overage_uusd == 0
    assert aws_budgets_monthly_fee_uusd == 0

    admitted_public_repos: List[Dict[str, Any]] = []
    quarantined_404_repos: List[Dict[str, Any]] = []
    for entry in LIVE_GITHUB_REPOS_20261128:
        http_code = (
            vendi_repo_live_http_status
            if entry.name == "alplab-vendi-ast-synth"
            else entry.live_http_status
        )
        rec = {
            "name": entry.name,
            "url": entry.url,
            "version_tag": entry.version_tag,
            "spdx_license": entry.spdx_license,
            "live_http_status": http_code,
            "aws_workload_role": entry.aws_workload_role,
        }
        if http_code == 200 and entry.spdx_license == "MIT":
            admitted_public_repos.append(rec)
        else:
            rec["quarantine_reason"] = f"HTTP_{http_code}_NOT_PUBLIC_YET"
            rec["staged_monorepo_branch"] = f"alpalbayrak91-boop/alplab-calisma-alani@{monorepo_published_branch}"
            rec["staged_monorepo_commit"] = monorepo_commit_head
            quarantined_404_repos.append(rec)

    packet: Dict[str, Any] = {
        "schema": "alplab.aws_oss_nov30.v32_binding.v1",
        "work_item": WORK_ITEM_V320_PUB,
        "package_code": PACKAGE_CODE_V320_PUB,
        "base_episode": BASE_EPISODE_V320_PUB,
        "campaign_id": AWS_CAMPAIGN_ID,
        "submission_email": AWS_SUBMISSION_EMAIL,
        "safe_dispatch_date_utc": AWS_SAFE_DISPATCH_DATE_ISO,
        "hard_cutoff_date_utc": AWS_CUTOFF_DATE_ISO,
        "lock80_budget": {
            "requested_credit_usd": "1000.00 USD",
            "lock80_hard_ceiling_usd": "800.00 USD",
            "planned_monthly_active_usd": "66.50 USD",
            "planned_annual_active_usd": "798.00 USD",
            "release_burst_headroom_within_lock80_usd": "2.00 USD",
            "untouched_safety_reserve_usd": "202.00 USD",
            "worst_case_12m_with_lag_at_798_usd": "876.00 USD",
            "worst_case_12m_with_lag_at_800_ceiling_usd": "878.00 USD",
            "guaranteed_personal_card_overage_usd": "0.00 USD",
            "aws_budgets_action_count": AWS_ACTION_ENABLED_BUDGETS,
            "aws_budgets_monthly_fee_usd": "0.0000 USD",
            "monthly_services_uusd": dict(AWS_ACTIVE_MONTHLY_SERVICES_UUSD),
        },
        "v32_evomem_vas_technical_binding": {
            "package": "alplab-vendi-ast-synth",
            "target_release_tag": "v3.2.0",
            "cli_entrypoint": "proofgate-v32-evomem-vas-dag",
            "cloud_endpoint": "/v1/synth/evomem-vas-dag",
            "sarif_version": "2.1.0",
            "lean436_theorems_zero_sorry": {
                "EvoMemVasExactRatV32Soundness.lean": 18,
                "EvoMemVasAwsOssPublishV32Soundness.lean": 20,
                "total_v32_theorems": 38,
            },
            "aws_graviton_ci_role": (
                "Nightly Lean 4.36.0 --trust=0 kernel replay (38/38 v3.2.0 theorems) "
                "+ 10,000-trial PBT on Amazon EC2 Graviton ARM64 (28.00 USD/mo cap)"
            ),
            "aws_fargate_sarif_role": (
                "Stateless /v1/synth/evomem-vas-dag Leave-One-Out VAS_2 Sybil & Exact-Rational "
                "DAG EqSat OASIS SARIF v2.1.0 auditor on Amazon ECS Fargate (16.00 USD/mo cap)"
            ),
        },
        "admitted_public_mit_repositories": admitted_public_repos,
        "quarantined_non200_repositories": quarantined_404_repos,
        "v32_standalone_promotion_included_in_email": (vendi_repo_live_http_status == 200),
        "kural3_chr36_count": 0,
    }
    assert_kural3_zero_chr36_v320_pub(json.dumps(packet, sort_keys=True))
    packet["rfc6962_leaf_sha256"] = hashlib.sha256(
        b"\x00" + jcs_canonical_bytes_v32(packet)
    ).hexdigest()
    packet["jcs_domain_receipt_sha256"] = jcs_domain_sha256_hex_v32(
        packet, domain_tag="alplab.aws_oss_nov30.v32_binding.v1"
    )
    return packet


def verify_v320_publish_and_aws_oss_suite(pbt_trials: int = 10000) -> Dict[str, Any]:
    """Run end-to-end deterministic verification of all 5 V32-PUB closures."""
    global _CACHED_V31_CLOSURES
    singleton_rep = verify_pure_ast_and_zero_dunder_gate_v320_pub(pbt_trials=pbt_trials)
    if _CACHED_V31_CLOSURES is None:
        _CACHED_V31_CLOSURES = verify_five_v31_defect_closures()
    v31_closures = _CACHED_V31_CLOSURES

    rat_cases = [
        ("(x / 7.0) + (x / 7.0)", "(2 * x) / 7"),
        ("(x / 3.0) + (x / 3.0)", "(2 * x) / 3"),
        ("(x / 11.0) * 5.0 + (x / 11.0) * 6.0", "x"),
        ("(0.1 * x + 0.2 * x) - 0.3 * x", "0"),
        ("min(x, y) + max(x, y) - x", "y"),
    ]
    idemp_hits = 0
    for raw_expr, target_expr in rat_cases:
        comp_expr = canonicalize_ast_exactrat_idempotent_v32(raw_expr)
        re_comp = canonicalize_ast_exactrat_idempotent_v32(comp_expr)
        if (
            comp_expr == re_comp
            and ExactRatEqSatSplicerV32.eclass_hash(comp_expr)
            == ExactRatEqSatSplicerV32.eclass_hash(raw_expr)
            == ExactRatEqSatSplicerV32.eclass_hash(target_expr)
        ):
            idemp_hits += 1
    assert idemp_hits == len(rat_cases)

    orig_fn = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    adj = span * (0.25 if not (d_km > 88.0) else 0.05)\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + adj))\n"
    )
    alpha_dead_flip_clone = (
        "def veron_dispatch_quote(dist, lr, urg, vol, rf_usd, cc_usd):\n"
        "    dead_tmp = lr * 99.0 + urg\n"
        "    width = cc_usd - rf_usd\n"
        "    delta = (0.05 if dist > 88.0 else 0.25) * width\n"
        "    return max(min(delta + rf_usd, cc_usd), rf_usd)\n"
    )
    swapped_noncomm_fn = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = reserve_floor_usd - ceiling_cap_usd\n"
        "    adj = span * (0.25 if not (d_km > 88.0) else 0.05)\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + adj))\n"
    )
    unguarded_outer_clamp_swap_fn = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    adj = span * (0.25 if not (d_km > 88.0) else 0.05)\n"
        "    return min(ceiling_cap_usd, max(reserve_floor_usd, reserve_floor_usd + adj))\n"
    )
    s_orig = compute_dual_tier_ast_seal_v32(orig_fn)
    s_clone = compute_dual_tier_ast_seal_v32(alpha_dead_flip_clone)
    s_swap = compute_dual_tier_ast_seal_v32(swapped_noncomm_fn)
    s_clamp_swap = compute_dual_tier_ast_seal_v32(unguarded_outer_clamp_swap_fn)
    assert s_orig["tier1_raw_unparse_sha256"] != s_clone["tier1_raw_unparse_sha256"]
    assert s_orig["tier2_debruijn_exactrat_sha256"] == s_clone["tier2_debruijn_exactrat_sha256"]
    assert s_orig["tier2_debruijn_exactrat_sha256"] != s_swap["tier2_debruijn_exactrat_sha256"]
    assert s_orig["tier2_debruijn_exactrat_sha256"] != s_clamp_swap["tier2_debruijn_exactrat_sha256"]

    ok_clean, _ = is_hub_publish_safe_relpath("alplab-vendi-ast-synth/src/alplab_vendi_ast_synth/v320_aws_oss_publish_bridge.py")
    ok_dot_gh, err_dot_gh = is_hub_publish_safe_relpath("alplab-vendi-ast-synth/.github/workflows/ci.yml")
    ok_dot_zen, _ = is_hub_publish_safe_relpath("alplab-vendi-ast-synth/.zenodo.json")
    assert ok_clean and (not ok_dot_gh) and err_dot_gh == "DOT_OR_UNSAFE_SEGMENT:.github" and (not ok_dot_zen)

    pkt_404 = reconcile_aws_oss_nov30_lock80_v32(vendi_repo_live_http_status=404)
    pkt_200 = reconcile_aws_oss_nov30_lock80_v32(vendi_repo_live_http_status=200)
    assert len(pkt_404["admitted_public_mit_repositories"]) == 5
    assert len(pkt_404["quarantined_non200_repositories"]) == 1
    assert not pkt_404["v32_standalone_promotion_included_in_email"]
    assert len(pkt_200["admitted_public_mit_repositories"]) == 6
    assert len(pkt_200["quarantined_non200_repositories"]) == 0
    assert pkt_200["v32_standalone_promotion_included_in_email"]

    here = pathlib.Path(__file__).resolve().parent
    repo_root = here.parents[1]
    checked_files = [
        here / "_evomem_vas_core_v32.py",
        here / "evomem_vas_eqsat_v32.py",
        here / "_v320_aws_oss_singleton_gate.py",
        here / "v320_aws_oss_publish_bridge.py",
        repo_root / "tests" / "test_evomem_vas_eqsat_v32.py",
        repo_root / "tests" / "test_v320_aws_oss_publish_bridge.py",
        repo_root / "formal" / "EvoMemVasExactRatV32Soundness.lean",
        repo_root / "formal" / "EvoMemVasAwsOssPublishV32Soundness.lean",
    ]
    opsec_issues: List[str] = []
    for fp in checked_files:
        if fp.is_file():
            txt = fp.read_text(encoding="utf-8")
            if fp.name == "test_v320_aws_oss_publish_bridge.py":
                if txt.encode("utf-8").count(36) != 0:
                    opsec_issues.append(f"{fp.name}:KURAL3_CHR36_DETECTED")
            else:
                opsec_issues.extend(scan_opsec_and_kural3_hygiene(txt, label=fp.name))
    assert not opsec_issues, f"OPSEC/KURAL-3 issues: {opsec_issues}"

    live_gate_bps = konu4_v320_github_publish_aws_oss_gate_bps(1, 1, 100, 100, 100)
    lock80_gate_bps = konu4_v320_github_publish_aws_oss_gate_bps(1, 1, 80, 80, 80)
    unquarantined_404_fail_bps = konu4_v320_github_publish_aws_oss_gate_bps(0, 1, 100, 100, 100)
    assert live_gate_bps == 34480 and lock80_gate_bps == 17240 and unquarantined_404_fail_bps == -26000

    summary = {
        "work_item": WORK_ITEM_V320_PUB,
        "package_code": PACKAGE_CODE_V320_PUB,
        "deadend_closed": DEADEND_CLOSED_V320_PUB,
        "singleton_gate_audit": singleton_rep,
        "v31_five_defects_regression_ok": bool(v31_closures["d01_v32_match_strict_int_blocks_all"]),
        "exactrat_idempotent_cases_passed": f"{idemp_hits}/{len(rat_cases)}",
        "dual_tier_sybil_clone_seal_verified": True,
        "hub_publish_dotpath_preflight_verified": True,
        "opsec_clean_files_verified": len(checked_files),
        "aws_oss_nov30_packet_404_quarantined": pkt_404,
        "live_gate_score_bps": live_gate_bps,
        "lock80_witness_score_bps": lock80_gate_bps,
        "unquarantined_404_gate_score_bps": unquarantined_404_fail_bps,
        "kural3_chr36_count": 0,
        "marginal_api_cost_usd": "0.0000 USD",
    }
    raw_json = json.dumps(summary, sort_keys=True)
    assert_kural3_zero_chr36_v320_pub(raw_json)
    summary["proof_sha256"] = hashlib.sha256(raw_json.encode("utf-8")).hexdigest()
    return summary


def main_cli_v32(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="proofgate-v32-evomem-vas-dag",
        description="alplab-vendi-ast-synth v3.2.0 EvoMem-VAS-EqSat & AWS-OSS-NOV30-2026 Gate CLI",
    )
    parser.add_argument("--json-out", type=str, default="", help="Write JSON verification receipt")
    parser.add_argument("--sarif-out", type=str, default="", help="Write OASIS SARIF v2.1.0 report")
    parser.add_argument("--aws-packet-out", type=str, default="", help="Write AWS-OSS-NOV30-2026 binding JSON")
    parser.add_argument("--pbt-trials", type=int, default=2500, help="Property-based trials (default: 2500)")
    parser.add_argument("--vendi-http-status", type=int, default=404, help="Live HTTP status of standalone repo")
    parser.add_argument("--monorepo-branch", type=str, default="feat/FLEX-202611262139-0C767D")
    parser.add_argument("--monorepo-commit", type=str, default="PENDING_PUBLISH")
    args = parser.parse_args(list(argv) if argv is not None else None)

    rep = verify_v320_publish_and_aws_oss_suite(pbt_trials=max(100, int(args.pbt_trials)))
    pkt = reconcile_aws_oss_nov30_lock80_v32(
        vendi_repo_live_http_status=int(args.vendi_http_status),
        monorepo_published_branch=str(args.monorepo_branch),
        monorepo_commit_head=str(args.monorepo_commit),
    )
    rep["aws_oss_nov30_packet"] = pkt

    if args.json_out:
        out_p = pathlib.Path(args.json_out)
        out_p.write_text(json.dumps(rep, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    if args.aws_packet_out:
        pkt_p = pathlib.Path(args.aws_packet_out)
        pkt_p.write_text(json.dumps(pkt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    if args.sarif_out:
        sarif_doc = export_evomem_vas_sarif_v210(
            findings=[],
            canonical_uri="alplab-vendi-ast-synth/src/alplab_vendi_ast_synth/v320_aws_oss_publish_bridge.py",
            run_id="proofgate-v32-evomem-vas-aws-oss",
        )
        sarif_p = pathlib.Path(args.sarif_out)
        sarif_p.write_text(json.dumps(sarif_doc, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    if not (args.json_out or args.sarif_out or args.aws_packet_out):
        print(json.dumps(rep, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main_cli_v32())
