# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Contextual Knuth-Bendix Critical-Pair Confluence & Eager-Import Cliff Auditor v1.0.

Born from the KONU-12 / IS-KAPANIS-AFSPORK-5D0B3B forensic audit:
  1. Detects unclosed contextual critical pairs between destructive branch
     specialization (e.g. max2(0, d - incl) -> d - incl under d > incl) and
     syntactic unconditional guard-elision rules (e.g. ite(d <= incl, 0, hinge) -> hinge).
  2. Compares three rewrite architectures: destructive-uncompleted (non-confluent),
     critical-pair-completed (confluent), and non-destructive e-class retention (confluent).
  3. Audits Python package __init__.py files via stdlib AST for eager ImportFrom
     cliffs vs PEP 562 lazy __getattr__ module dispatch.
  4. Enforces KURAL-3 hygiene (zero ASCII-36 bytes, USD currency notation only).
"""
from __future__ import annotations

import ast
from dataclasses import dataclass
import hashlib
import json
import pathlib
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Tuple

AUDITOR_VERSION = "1.0.0"
CURRENCY_CODE = "USD"


def assert_zero_chr36(text: str) -> None:
    if text.encode("utf-8").count(36) != 0:
        raise ValueError("KURAL-3 violation: ASCII-36 byte detected")


@dataclass(frozen=True)
class GuardedExpr:
    op: str
    args: Tuple[Any, ...] = ()

    def render(self) -> str:
        if not self.args:
            return self.op
        rendered = ", ".join(a.render() if isinstance(a, GuardedExpr) else str(a) for a in self.args)
        return f"{self.op}({rendered})"

    def ast_cost(self) -> int:
        if self.op == "iteGuard":
            return 4 + sum(a.ast_cost() for a in self.args if isinstance(a, GuardedExpr))
        if not self.args:
            return 1
        return 2 + sum(a.ast_cost() for a in self.args if isinstance(a, GuardedExpr))

    def contains_guard(self) -> bool:
        if self.op == "iteGuard":
            return True
        return any(isinstance(a, GuardedExpr) and a.contains_guard() for a in self.args)


@dataclass(frozen=True)
class SampleTariffEnv:
    d_km: int
    incl_km: int
    ebaf_raw: int
    ebaf_lo: int
    ebaf_hi: int


def eval_guarded_expr(env: SampleTariffEnv, expr: GuardedExpr) -> int:
    op = expr.op
    if op == "lit":
        return int(expr.args[0])
    if op == "varD":
        return env.d_km
    if op == "varInclD":
        return env.incl_km
    if op == "varEbafRaw":
        return env.ebaf_raw
    if op == "varEbafLo":
        return env.ebaf_lo
    if op == "varEbafHi":
        return env.ebaf_hi
    if op == "sub":
        return eval_guarded_expr(env, expr.args[0]) - eval_guarded_expr(env, expr.args[1])
    if op == "add":
        return eval_guarded_expr(env, expr.args[0]) + eval_guarded_expr(env, expr.args[1])
    if op == "max2":
        a = eval_guarded_expr(env, expr.args[0])
        b = eval_guarded_expr(env, expr.args[1])
        return b if a <= b else a
    if op == "min2":
        a = eval_guarded_expr(env, expr.args[0])
        b = eval_guarded_expr(env, expr.args[1])
        return a if a <= b else b
    if op == "clamp":
        lo = eval_guarded_expr(env, expr.args[0])
        hi = eval_guarded_expr(env, expr.args[1])
        x = eval_guarded_expr(env, expr.args[2])
        mid = hi if hi <= x else x
        return mid if lo <= mid else lo
    if op == "iteGuard":
        g = str(expr.args[0])
        if g == "distLeInc":
            cond = env.d_km <= env.incl_km
        elif g == "ebafInBand":
            cond = (env.ebaf_lo <= env.ebaf_raw) and (env.ebaf_raw <= env.ebaf_hi)
        else:
            raise ValueError(f"Unknown guard: {g}")
        branch = expr.args[1] if cond else expr.args[2]
        return eval_guarded_expr(env, branch)
    raise ValueError(f"Unknown operator: {op}")


def specialize_under_polarity(guard: str, polarity: bool, expr: GuardedExpr) -> GuardedExpr:
    new_args = tuple(
        specialize_under_polarity(guard, polarity, a) if isinstance(a, GuardedExpr) else a
        for a in expr.args
    )
    cur = GuardedExpr(expr.op, new_args)
    z0 = GuardedExpr("lit", (0,))
    diff_d = GuardedExpr("sub", (GuardedExpr("varD"), GuardedExpr("varInclD")))
    hinge_d = GuardedExpr("max2", (z0, diff_d))
    ebaf_clamp = GuardedExpr("clamp", (GuardedExpr("varEbafLo"), GuardedExpr("varEbafHi"), GuardedExpr("varEbafRaw")))
    double_clamp = GuardedExpr("clamp", (GuardedExpr("varEbafLo"), GuardedExpr("varEbafHi"), ebaf_clamp))
    if cur == double_clamp:
        cur = ebaf_clamp
    if guard == "distLeInc":
        if polarity and cur == hinge_d:
            return z0
        if (not polarity) and cur == hinge_d:
            return diff_d
    if guard == "ebafInBand":
        if polarity and cur == ebaf_clamp:
            return GuardedExpr("varEbafRaw")
    return cur


def destructive_branch_specialize(expr: GuardedExpr) -> GuardedExpr:
    if expr.op == "iteGuard":
        g = str(expr.args[0])
        t_spec = specialize_under_polarity(g, True, destructive_branch_specialize(expr.args[1]))
        e_spec = specialize_under_polarity(g, False, destructive_branch_specialize(expr.args[2]))
        return GuardedExpr("iteGuard", (g, t_spec, e_spec))
    return GuardedExpr(
        expr.op,
        tuple(destructive_branch_specialize(a) if isinstance(a, GuardedExpr) else a for a in expr.args),
    )


def make_unconditional_reducer(completed: bool) -> Callable[[GuardedExpr], GuardedExpr]:
    z0 = GuardedExpr("lit", (0,))
    diff_d = GuardedExpr("sub", (GuardedExpr("varD"), GuardedExpr("varInclD")))
    hinge_d = GuardedExpr("max2", (z0, diff_d))
    raw_e = GuardedExpr("varEbafRaw")
    ebaf_clamp = GuardedExpr("clamp", (GuardedExpr("varEbafLo"), GuardedExpr("varEbafHi"), raw_e))

    def _reduce(expr: GuardedExpr) -> GuardedExpr:
        new_args = tuple(_reduce(a) if isinstance(a, GuardedExpr) else a for a in expr.args)
        cur = GuardedExpr(expr.op, new_args)
        if cur.op == "clamp" and cur.args[2] == ebaf_clamp and cur.args[0] == ebaf_clamp.args[0] and cur.args[1] == ebaf_clamp.args[1]:
            return ebaf_clamp
        if cur.op == "iteGuard":
            g, t_br, e_br = str(cur.args[0]), cur.args[1], cur.args[2]
            if t_br == e_br:
                return t_br
            if g == "distLeInc" and t_br == z0:
                if e_br == hinge_d:
                    return hinge_d
                if completed and e_br == diff_d:
                    return hinge_d
            if g == "ebafInBand" and t_br == raw_e and e_br == ebaf_clamp:
                return ebaf_clamp
        return cur

    return _reduce


def nondestructive_eclass_reduce(
    expr: GuardedExpr,
    uncond_reducer: Callable[[GuardedExpr], GuardedExpr],
) -> GuardedExpr:
    """Retains both raw and branch-specialized candidates in each e-class and picks minimal AST cost."""
    if expr.op == "iteGuard":
        g = str(expr.args[0])
        t_raw = nondestructive_eclass_reduce(expr.args[1], uncond_reducer)
        e_raw = nondestructive_eclass_reduce(expr.args[2], uncond_reducer)
        t_cands = [t_raw, specialize_under_polarity(g, True, t_raw)]
        e_cands = [e_raw, specialize_under_polarity(g, False, e_raw)]
        candidates: List[GuardedExpr] = []
        for tc in t_cands:
            for ec in e_cands:
                candidates.append(uncond_reducer(GuardedExpr("iteGuard", (g, tc, ec))))
        return min(candidates, key=lambda c: (c.ast_cost(), c.render()))
    reduced_children = tuple(
        nondestructive_eclass_reduce(a, uncond_reducer) if isinstance(a, GuardedExpr) else a
        for a in expr.args
    )
    return uncond_reducer(GuardedExpr(expr.op, reduced_children))


def canonical_audit_corpus() -> List[Tuple[str, GuardedExpr]]:
    z0 = GuardedExpr("lit", (0,))
    diff_d = GuardedExpr("sub", (GuardedExpr("varD"), GuardedExpr("varInclD")))
    hinge_d = GuardedExpr("max2", (z0, diff_d))
    raw_e = GuardedExpr("varEbafRaw")
    ebaf_clamp = GuardedExpr("clamp", (GuardedExpr("varEbafLo"), GuardedExpr("varEbafHi"), raw_e))
    double_clamp = GuardedExpr("clamp", (GuardedExpr("varEbafLo"), GuardedExpr("varEbafHi"), ebaf_clamp))
    return [
        ("hinge_same_branch_critical_pair", GuardedExpr("iteGuard", ("distLeInc", hinge_d, hinge_d))),
        ("hinge_pre_specialized_then_zero", GuardedExpr("iteGuard", ("distLeInc", z0, hinge_d))),
        ("clamp_cross_branch_idempotent", GuardedExpr("iteGuard", ("ebafInBand", ebaf_clamp, double_clamp))),
        (
            "composite_hinge_and_clamp",
            GuardedExpr(
                "add",
                (
                    GuardedExpr("iteGuard", ("distLeInc", hinge_d, hinge_d)),
                    GuardedExpr("iteGuard", ("ebafInBand", ebaf_clamp, double_clamp)),
                ),
            ),
        ),
    ]


def canonical_sample_envs() -> List[SampleTariffEnv]:
    envs: List[SampleTariffEnv] = []
    for d_v, incl_v in ((35, 50), (50, 50), (68, 50)):
        for lo_v, hi_v in ((40, 180), (220, 90), (100, 100)):
            for eb_v in (20, 100, 110, 260):
                envs.append(SampleTariffEnv(d_v, incl_v, eb_v, lo_v, hi_v))
    return envs


def audit_contextual_critical_pairs(completed: bool) -> Dict[str, Any]:
    reducer = make_unconditional_reducer(completed=completed)
    envs = canonical_sample_envs()
    defects: List[Dict[str, str]] = []
    soundness_checks = 0

    for name, expr in canonical_audit_corpus():
        nf_uncond_first = reducer(expr)
        spec_expr = destructive_branch_specialize(expr)
        nf_spec_first = reducer(spec_expr)
        for env in envs:
            v_orig = eval_guarded_expr(env, expr)
            if eval_guarded_expr(env, nf_uncond_first) != v_orig or eval_guarded_expr(env, nf_spec_first) != v_orig:
                raise AssertionError(f"Semantic unsoundness on {name} at {env}")
            soundness_checks += 1
        if nf_spec_first != nf_uncond_first or (nf_spec_first.contains_guard() and not nf_uncond_first.contains_guard()):
            defects.append(
                {
                    "case": name,
                    "input": expr.render(),
                    "post_spec_intermediate": spec_expr.render(),
                    "uncond_first_nf": nf_uncond_first.render(),
                    "spec_first_nf": nf_spec_first.render(),
                }
            )

    return {
        "auditor_version": AUDITOR_VERSION,
        "completed_rules": completed,
        "confluent": len(defects) == 0,
        "critical_pair_escape_count": len(defects),
        "defects": defects,
        "semantic_env_checks": soundness_checks,
        "marginal_cost_usd": "0.0000 USD",
    }


def audit_specialization_strategy_comparison() -> Dict[str, Any]:
    uncompleted = make_unconditional_reducer(completed=False)
    completed = make_unconditional_reducer(completed=True)
    envs = canonical_sample_envs()
    destructive_uncompleted_escapes = 0
    completed_escapes = 0
    nondestructive_eclass_escapes = 0

    for _, expr in canonical_audit_corpus():
        target = completed(destructive_branch_specialize(expr))
        d_unc = uncompleted(destructive_branch_specialize(expr))
        d_cmp = completed(destructive_branch_specialize(expr))
        nd_ec = nondestructive_eclass_reduce(expr, uncompleted)
        if d_unc != target:
            destructive_uncompleted_escapes += 1
        if d_cmp != target:
            completed_escapes += 1
        if nd_ec != target:
            nondestructive_eclass_escapes += 1
        for env in envs:
            assert eval_guarded_expr(env, nd_ec) == eval_guarded_expr(env, expr)

    return {
        "destructive_uncompleted_escapes": destructive_uncompleted_escapes,
        "critical_pair_completed_escapes": completed_escapes,
        "nondestructive_eclass_escapes": nondestructive_eclass_escapes,
        "confluent_strategies": ["critical_pair_completed", "nondestructive_eclass_retention"],
    }


def audit_package_init_eager_import_cliff(init_path: pathlib.Path) -> Dict[str, Any]:
    src = init_path.read_text(encoding="utf-8")
    assert_zero_chr36(src)
    tree = ast.parse(src, filename=str(init_path))
    top_import_from_modules: List[str] = []
    eager_imported_names = 0
    has_pep562_getattr = False

    for node in tree.body:
        if isinstance(node, ast.ImportFrom) and node.module:
            top_import_from_modules.append(node.module)
            eager_imported_names += len(node.names)
        elif isinstance(node, ast.FunctionDef) and node.name == "__getattr__":
            has_pep562_getattr = True

    distinct_submodules = len(set(top_import_from_modules))
    return {
        "init_path": init_path.name,
        "byte_length": len(src.encode("utf-8")),
        "line_count": len(src.splitlines()),
        "top_level_import_from_statements": len(top_import_from_modules),
        "distinct_eager_submodules": distinct_submodules,
        "eager_imported_symbols": eager_imported_names,
        "has_pep562_lazy_getattr": has_pep562_getattr,
        "eager_cliff_detected": (distinct_submodules > 20) and (not has_pep562_getattr),
    }


def build_audit_receipt(init_path: Optional[pathlib.Path] = None) -> Dict[str, Any]:
    legacy_rep = audit_contextual_critical_pairs(completed=False)
    fixed_rep = audit_contextual_critical_pairs(completed=True)
    strat_rep = audit_specialization_strategy_comparison()
    payload: Dict[str, Any] = {
        "currency": CURRENCY_CODE,
        "marginal_cost_usd": "0.0000 USD",
        "legacy_uncompleted_audit": legacy_rep,
        "completed_v590_audit": fixed_rep,
        "strategy_comparison": strat_rep,
    }
    if init_path is not None and init_path.is_file():
        payload["init_eager_cliff_audit"] = audit_package_init_eager_import_cliff(init_path)
    raw_json = json.dumps(payload, sort_keys=True)
    assert_zero_chr36(raw_json)
    payload["sha256_receipt"] = hashlib.sha256(raw_json.encode("utf-8")).hexdigest()
    return payload
