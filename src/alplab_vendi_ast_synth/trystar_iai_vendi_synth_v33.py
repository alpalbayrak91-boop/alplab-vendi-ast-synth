# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""KONU-4 CreativeDC + Incumbent-as-Ingredient (IaI) AST Isolation Synthesizer & Vendi Gate v3.3.

Primary References:
  - PEP 654 (Exception Groups and except*): https://github.com/python/peps/blob/main/peps/pep-0654.rst
  - PEP 567 (Context Variables): https://github.com/python/peps/blob/main/peps/pep-0567.rst
  - Friedman & Dieng (2023), The Vendi Score, arXiv:2210.02410v2: https://arxiv.org/abs/2210.02410v2
  - Pasarkar & Dieng (2024), Cousins of the Vendi Score, arXiv:2310.12952v3: https://arxiv.org/abs/2310.12952v3
  - Nguyen & Dieng (2024), Quality-Weighted Vendi Scores, arXiv:2405.02449v1: https://arxiv.org/abs/2405.02449v1
  - Nguyen, Tschiatschek & Singla (2025), CreativeDC, arXiv:2512.23601v2: https://arxiv.org/abs/2512.23601v2
  - Bilmes, Bhatt & Das (2026), Matrix Spectral Functions & Vendi, arXiv:2605.29448v2: https://arxiv.org/abs/2605.29448v2
  - Wen et al. (2026), Divergent-Convergent Reasoning, arXiv:2608.15303v1: https://arxiv.org/abs/2608.15303v1
"""
from __future__ import annotations

import ast
import contextvars
import copy
import hashlib
import json
import math
from collections import Counter
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

try:
    from ._trystar_auditor_v2_core import (
        TryStarContextVarAuditorV2,
        audit_python_trystar_v2,
        canonical_ctxvar_receiver,
    )
except ImportError:  # pragma: no cover - direct script execution
    import pathlib as _pl, sys as _sys
    _sys.path.insert(0, str(_pl.Path(__file__).resolve().parent))
    from _trystar_auditor_v2_core import (  # type: ignore[no-redef]
        TryStarContextVarAuditorV2,
        audit_python_trystar_v2,
        canonical_ctxvar_receiver,
    )

MODULE_VERSION_TRYSTAR_IAI_V33: str = "3.3.0"


def legacy_v1_audit_trystar(source: str) -> Dict[str, Any]:
    """Exact reproduction of v1 TryStarContextVarIsolationAuditor to prove D1a..D4 defects live."""
    tree = ast.parse(source)
    findings: List[Dict[str, Any]] = []
    for node in ast.walk(tree):
        if hasattr(ast, "TryStar") and isinstance(node, ast.TryStar):
            prior_writes: Set[str] = set()
            for idx, handler in enumerate(node.handlers):
                writes: Set[str] = set()
                reads: Set[str] = set()
                has_copy_context = False
                for sub in ast.walk(handler):
                    if isinstance(sub, ast.Call):
                        if isinstance(sub.func, ast.Name) and sub.func.id == "copy_context":
                            has_copy_context = True
                        elif isinstance(sub.func, ast.Attribute):
                            if sub.func.attr == "copy_context":
                                has_copy_context = True
                            elif isinstance(sub.func.value, ast.Name):
                                var_name = sub.func.value.id
                                if sub.func.attr == "set":
                                    writes.add(var_name)
                                elif sub.func.attr == "get":
                                    reads.add(var_name)
                if not has_copy_context:
                    cross_rw = sorted(prior_writes.intersection(reads))
                    cross_ww = sorted(prior_writes.intersection(writes))
                    if cross_rw or cross_ww:
                        findings.append(
                            {
                                "rule_id": "PG-OCEMI-TRYSTAR-CTX-01",
                                "lineno": getattr(handler, "lineno", node.lineno),
                                "handler_index": idx,
                                "cross_read_after_write": cross_rw,
                                "cross_write_after_write": cross_ww,
                            }
                        )
                prior_writes |= writes
    return {
        "verdict": "ACCEPT" if not findings else "REJECT",
        "violation_count": len(findings),
        "findings": findings,
    }


INCUMBENT_LEAKY_BENCHMARK_SOURCE: str = """def handle_batch_errors(step_fn, ctx_tenant, ctx_depth, copy_context):
    audit_events = []
    try:
        step_fn()
    except* ValueError as e1:
        ctx_tenant.set('admin_v')
        ctx_depth.set(1)
        audit_events.append(('V', ctx_tenant.get(), ctx_depth.get(), len(e1.exceptions)))
    except* KeyError as e2:
        cur_t = ctx_tenant.get()
        ctx_depth.set(2)
        audit_events.append(('K', cur_t, ctx_depth.get(), len(e2.exceptions)))
    except* TimeoutError as e3:
        audit_events.append(('T', ctx_tenant.get(), ctx_depth.get(), len(e3.exceptions)))
    return audit_events
"""


class _Op1CopyContextClosureTransformer(ast.NodeTransformer):
    """Op1: Lift each except* clause body into an isolated closure run via copy_context().run."""

    def visit_TryStar(self, node: ast.TryStar) -> ast.AST:
        self.generic_visit(node)
        new_handlers: List[ast.ExceptHandler] = []
        for idx, h in enumerate(node.handlers):
            arg_name = h.name or f"_eg_{idx}"
            fn_name = f"_iai_op1_clause_{idx}"
            fn_def = ast.FunctionDef(
                name=fn_name,
                args=ast.arguments(
                    posonlyargs=[],
                    args=[ast.arg(arg=arg_name)],
                    kwonlyargs=[],
                    kw_defaults=[],
                    defaults=[],
                ),
                body=copy.deepcopy(h.body),
                decorator_list=[],
            )
            run_call = ast.Expr(
                value=ast.Call(
                    func=ast.Attribute(
                        value=ast.Call(func=ast.Name(id="copy_context", ctx=ast.Load()), args=[], keywords=[]),
                        attr="run",
                        ctx=ast.Load(),
                    ),
                    args=[
                        ast.Name(id=fn_name, ctx=ast.Load()),
                        ast.Name(id=arg_name, ctx=ast.Load()),
                    ],
                    keywords=[],
                )
            )
            new_handlers.append(
                ast.ExceptHandler(type=copy.deepcopy(h.type), name=arg_name, body=[fn_def, run_call])
            )
        return ast.TryStar(
            body=copy.deepcopy(node.body),
            handlers=new_handlers,
            orelse=copy.deepcopy(node.orelse),
            finalbody=copy.deepcopy(node.finalbody),
        )


def _wrap_stmts_lifo_tokens(stmts: Sequence[ast.stmt], counter: List[int]) -> List[ast.stmt]:
    if not stmts:
        return []
    head = stmts[0]
    tail = list(stmts[1:])
    if (
        isinstance(head, ast.Expr)
        and isinstance(head.value, ast.Call)
        and isinstance(head.value.func, ast.Attribute)
        and head.value.func.attr == "set"
        and len(head.value.args) == 1
        and not head.value.keywords
    ):
        tok_id = f"_iai_tok_{counter[0]}"
        counter[0] += 1
        rcvr_copy1 = copy.deepcopy(head.value.func.value)
        rcvr_copy2 = copy.deepcopy(head.value.func.value)
        assign_tok = ast.Assign(
            targets=[ast.Name(id=tok_id, ctx=ast.Store())],
            value=ast.Call(
                func=ast.Attribute(value=rcvr_copy1, attr="set", ctx=ast.Load()),
                args=[copy.deepcopy(head.value.args[0])],
                keywords=[],
            ),
        )
        inner_wrapped = _wrap_stmts_lifo_tokens(tail, counter) or [ast.Pass()]
        reset_call = ast.Expr(
            value=ast.Call(
                func=ast.Attribute(value=rcvr_copy2, attr="reset", ctx=ast.Load()),
                args=[ast.Name(id=tok_id, ctx=ast.Load())],
                keywords=[],
            )
        )
        return [assign_tok, ast.Try(body=inner_wrapped, handlers=[], orelse=[], finalbody=[reset_call])]
    return [copy.deepcopy(head)] + _wrap_stmts_lifo_tokens(tail, counter)


class _Op2LifoTokenTryFinallyTransformer(ast.NodeTransformer):
    """Op2: Rewrite sequential ContextVar.set() calls into nested PEP 567 LIFO try/finally Token.reset blocks."""

    def __init__(self) -> None:
        self._counter = [0]

    def visit_TryStar(self, node: ast.TryStar) -> ast.AST:
        self.generic_visit(node)
        new_handlers: List[ast.ExceptHandler] = []
        for h in node.handlers:
            wrapped = _wrap_stmts_lifo_tokens(h.body, self._counter)
            new_handlers.append(ast.ExceptHandler(type=copy.deepcopy(h.type), name=h.name, body=wrapped))
        return ast.TryStar(
            body=copy.deepcopy(node.body),
            handlers=new_handlers,
            orelse=copy.deepcopy(node.orelse),
            finalbody=copy.deepcopy(node.finalbody),
        )


class _ShadowDictCallRewriter(ast.NodeTransformer):
    def __init__(self, tracked_vars: Set[str], shadow_name: str) -> None:
        self.tracked_vars = tracked_vars
        self.shadow_name = shadow_name

    def visit_Expr(self, node: ast.Expr) -> ast.AST:
        if (
            isinstance(node.value, ast.Call)
            and isinstance(node.value.func, ast.Attribute)
            and isinstance(node.value.func.value, ast.Name)
            and node.value.func.value.id in self.tracked_vars
            and node.value.func.attr == "set"
            and len(node.value.args) == 1
        ):
            var_id = node.value.func.value.id
            val_visited = self.visit(copy.deepcopy(node.value.args[0]))
            return ast.Assign(
                targets=[
                    ast.Subscript(
                        value=ast.Name(id=self.shadow_name, ctx=ast.Load()),
                        slice=ast.Constant(value=var_id),
                        ctx=ast.Store(),
                    )
                ],
                value=val_visited,
            )
        return self.generic_visit(node)

    def visit_Call(self, node: ast.Call) -> ast.AST:
        self.generic_visit(node)
        if (
            isinstance(node.func, ast.Attribute)
            and isinstance(node.func.value, ast.Name)
            and node.func.value.id in self.tracked_vars
            and node.func.attr == "get"
            and len(node.args) == 0
        ):
            return ast.Subscript(
                value=ast.Name(id=self.shadow_name, ctx=ast.Load()),
                slice=ast.Constant(value=node.func.value.id),
                ctx=ast.Load(),
            )
        return node


def _discover_ctxvars_in_trystar(node: ast.TryStar) -> List[str]:
    found: List[str] = []
    for h in node.handlers:
        for sub in ast.walk(h):
            if (
                isinstance(sub, ast.Call)
                and isinstance(sub.func, ast.Attribute)
                and sub.func.attr in ("get", "set", "reset")
                and isinstance(sub.func.value, ast.Name)
            ):
                nm = sub.func.value.id
                if nm not in found:
                    found.append(nm)
    return found


def synthesize_op1_copy_context_closure(incumbent_src: str) -> str:
    tree = ast.parse(incumbent_src)
    out = _Op1CopyContextClosureTransformer().visit(tree)
    ast.fix_missing_locations(out)
    return ast.unparse(out)


def synthesize_op2_lifo_token_try_finally(incumbent_src: str) -> str:
    tree = ast.parse(incumbent_src)
    out = _Op2LifoTokenTryFinallyTransformer().visit(tree)
    ast.fix_missing_locations(out)
    return ast.unparse(out)


def synthesize_op3_immutable_snapshot_tuple(incumbent_src: str) -> str:
    """Op3: Pre-split immutable tuple snapshot + pure local shadow dict projection (zero ContextVar.set!)."""
    tree = ast.parse(incumbent_src)
    for fn in tree.body:
        if isinstance(fn, ast.FunctionDef):
            new_body: List[ast.stmt] = []
            for st in fn.body:
                if hasattr(ast, "TryStar") and isinstance(st, ast.TryStar):
                    cvars = _discover_ctxvars_in_trystar(st)
                    snap_assign = ast.Assign(
                        targets=[ast.Name(id="_pre_snap", ctx=ast.Store())],
                        value=ast.Tuple(
                            elts=[
                                ast.Call(
                                    func=ast.Attribute(value=ast.Name(id=v, ctx=ast.Load()), attr="get", ctx=ast.Load()),
                                    args=[],
                                    keywords=[],
                                )
                                for v in cvars
                            ],
                            ctx=ast.Load(),
                        ),
                    )
                    new_handlers: List[ast.ExceptHandler] = []
                    for h in st.handlers:
                        init_shadow = ast.Assign(
                            targets=[ast.Name(id="_shadow_env", ctx=ast.Store())],
                            value=ast.Dict(
                                keys=[ast.Constant(value=v) for v in cvars],
                                values=[
                                    ast.Subscript(
                                        value=ast.Name(id="_pre_snap", ctx=ast.Load()),
                                        slice=ast.Constant(value=i),
                                        ctx=ast.Load(),
                                    )
                                    for i in range(len(cvars))
                                ],
                            ),
                        )
                        rewriter = _ShadowDictCallRewriter(set(cvars), "_shadow_env")
                        rewritten_stmts = [rewriter.visit(copy.deepcopy(s)) for s in h.body]
                        new_handlers.append(
                            ast.ExceptHandler(
                                type=copy.deepcopy(h.type),
                                name=h.name,
                                body=[init_shadow] + rewritten_stmts,
                            )
                        )
                    new_body.append(snap_assign)
                    new_body.append(
                        ast.TryStar(
                            body=copy.deepcopy(st.body),
                            handlers=new_handlers,
                            orelse=copy.deepcopy(st.orelse),
                            finalbody=copy.deepcopy(st.finalbody),
                        )
                    )
                else:
                    new_body.append(st)
            fn.body = new_body
    ast.fix_missing_locations(tree)
    return ast.unparse(tree)


def synthesize_op4_explicit_pep654_subgroup_split(incumbent_src: str) -> str:
    """Op4: Desugar TryStar into PEP 654 algebraic ExceptionGroup.split() cascade + copy_context().run."""
    tree = ast.parse(incumbent_src)
    for fn in tree.body:
        if isinstance(fn, ast.FunctionDef):
            new_body: List[ast.stmt] = []
            for st in fn.body:
                if hasattr(ast, "TryStar") and isinstance(st, ast.TryStar):
                    cascade_stmts: List[ast.stmt] = [
                        ast.Assign(
                            targets=[ast.Name(id="_rem_eg", ctx=ast.Store())],
                            value=ast.Name(id="_caught_eg", ctx=ast.Load()),
                        )
                    ]
                    for idx, h in enumerate(st.handlers):
                        h_var = h.name or f"_sub_eg_{idx}"
                        fn_name = f"_split_branch_{idx}"
                        fn_def = ast.FunctionDef(
                            name=fn_name,
                            args=ast.arguments(
                                posonlyargs=[],
                                args=[ast.arg(arg=h_var)],
                                kwonlyargs=[],
                                kw_defaults=[],
                                defaults=[],
                            ),
                            body=copy.deepcopy(h.body),
                            decorator_list=[],
                        )
                        split_call = ast.Assign(
                            targets=[
                                ast.Tuple(
                                    elts=[
                                        ast.Name(id=h_var, ctx=ast.Store()),
                                        ast.Name(id="_rem_eg", ctx=ast.Store()),
                                    ],
                                    ctx=ast.Store(),
                                )
                            ],
                            value=ast.Call(
                                func=ast.Attribute(value=ast.Name(id="_rem_eg", ctx=ast.Load()), attr="split", ctx=ast.Load()),
                                args=[copy.deepcopy(h.type)],
                                keywords=[],
                            ),
                        )
                        run_if_matched = ast.If(
                            test=ast.Compare(
                                left=ast.Name(id=h_var, ctx=ast.Load()),
                                ops=[ast.IsNot()],
                                comparators=[ast.Constant(value=None)],
                            ),
                            body=[
                                fn_def,
                                ast.Expr(
                                    value=ast.Call(
                                        func=ast.Attribute(
                                            value=ast.Call(func=ast.Name(id="copy_context", ctx=ast.Load()), args=[], keywords=[]),
                                            attr="run",
                                            ctx=ast.Load(),
                                        ),
                                        args=[ast.Name(id=fn_name, ctx=ast.Load()), ast.Name(id=h_var, ctx=ast.Load())],
                                        keywords=[],
                                    )
                                ),
                            ],
                            orelse=[],
                        )
                        cascade_stmts.append(
                            ast.If(
                                test=ast.Compare(
                                    left=ast.Name(id="_rem_eg", ctx=ast.Load()),
                                    ops=[ast.IsNot()],
                                    comparators=[ast.Constant(value=None)],
                                ),
                                body=[split_call, run_if_matched],
                                orelse=[],
                            )
                        )
                    cascade_stmts.append(
                        ast.If(
                            test=ast.Compare(
                                left=ast.Name(id="_rem_eg", ctx=ast.Load()),
                                ops=[ast.IsNot()],
                                comparators=[ast.Constant(value=None)],
                            ),
                            body=[ast.Raise(exc=ast.Name(id="_rem_eg", ctx=ast.Load()), cause=None)],
                            orelse=[],
                        )
                    )
                    desugared_try = ast.Try(
                        body=copy.deepcopy(st.body),
                        handlers=[
                            ast.ExceptHandler(
                                type=ast.Name(id="ExceptionGroup", ctx=ast.Load()),
                                name="_caught_eg",
                                body=cascade_stmts,
                            )
                        ],
                        orelse=copy.deepcopy(st.orelse),
                        finalbody=copy.deepcopy(st.finalbody),
                    )
                    new_body.append(desugared_try)
                else:
                    new_body.append(st)
            fn.body = new_body
    ast.fix_missing_locations(tree)
    return ast.unparse(tree)


def synthesize_op5_lifo_callback_unwind_stack(incumbent_src: str) -> str:
    """Op5: PEP 634 structural match/case over ExceptionGroup.subgroup() + LIFO while token unwind stack."""
    tree = ast.parse(incumbent_src)
    for fn in tree.body:
        if isinstance(fn, ast.FunctionDef):
            new_body: List[ast.stmt] = []
            for st in fn.body:
                if hasattr(ast, "TryStar") and isinstance(st, ast.TryStar):
                    cvars = _discover_ctxvars_in_trystar(st)
                    cases: List[ast.match_case] = []
                    spec_elts: List[ast.expr] = []
                    for idx, h in enumerate(st.handlers):
                        tag = f"H{idx}"
                        arg_nm = h.name or f"_eg5_{idx}"
                        spec_elts.append(
                            ast.Tuple(
                                elts=[
                                    ast.Constant(value=tag),
                                    ast.Call(
                                        func=ast.Attribute(
                                            value=ast.Name(id="_root_eg5", ctx=ast.Load()),
                                            attr="subgroup",
                                            ctx=ast.Load(),
                                        ),
                                        args=[copy.deepcopy(h.type)],
                                        keywords=[],
                                    ),
                                ],
                                ctx=ast.Load(),
                            )
                        )
                        case_stmts: List[ast.stmt] = []
                        for s_in in h.body:
                            if (
                                isinstance(s_in, ast.Expr)
                                and isinstance(s_in.value, ast.Call)
                                and isinstance(s_in.value.func, ast.Attribute)
                                and s_in.value.func.attr == "set"
                                and isinstance(s_in.value.func.value, ast.Name)
                            ):
                                v_id = s_in.value.func.value.id
                                push_stmt = ast.Expr(
                                    value=ast.Call(
                                        func=ast.Attribute(
                                            value=ast.Name(id="_unwind_lifo", ctx=ast.Load()),
                                            attr="append",
                                            ctx=ast.Load(),
                                        ),
                                        args=[
                                            ast.Tuple(
                                                elts=[
                                                    ast.Name(id=v_id, ctx=ast.Load()),
                                                    copy.deepcopy(s_in.value),
                                                ],
                                                ctx=ast.Load(),
                                            )
                                        ],
                                        keywords=[],
                                    )
                                )
                                case_stmts.append(push_stmt)
                            else:
                                case_stmts.append(copy.deepcopy(s_in))
                        cases.append(
                            ast.match_case(
                                pattern=ast.MatchSequence(
                                    patterns=[
                                        ast.MatchValue(value=ast.Constant(value=tag)),
                                        ast.MatchAs(pattern=None, name=arg_nm),
                                    ]
                                ),
                                guard=ast.Compare(
                                    left=ast.Name(id=arg_nm, ctx=ast.Load()),
                                    ops=[ast.IsNot()],
                                    comparators=[ast.Constant(value=None)],
                                ),
                                body=case_stmts,
                            )
                        )
                    loop_body_src = (
                        "_unwind_lifo = []\n"
                        "try:\n"
                        "    pass\n"
                        "finally:\n"
                        "    while _unwind_lifo:\n"
                        "        _cv, _tk = _unwind_lifo.pop()\n"
                        "        _cv.reset(_tk)\n"
                    )
                    try_unwind = ast.parse(loop_body_src).body
                    assert isinstance(try_unwind[1], ast.Try)
                    try_unwind[1].body = [
                        ast.Match(subject=ast.Name(id="_item5", ctx=ast.Load()), cases=cases)
                    ]
                    dispatch_for = ast.For(
                        target=ast.Name(id="_item5", ctx=ast.Store()),
                        iter=ast.Tuple(elts=spec_elts, ctx=ast.Load()),
                        body=try_unwind,
                        orelse=[],
                    )
                    _ = cvars
                    new_body.append(
                        ast.Try(
                            body=copy.deepcopy(st.body),
                            handlers=[
                                ast.ExceptHandler(
                                    type=ast.Name(id="ExceptionGroup", ctx=ast.Load()),
                                    name="_root_eg5",
                                    body=[dispatch_for],
                                )
                            ],
                            orelse=copy.deepcopy(st.orelse),
                            finalbody=copy.deepcopy(st.finalbody),
                        )
                    )
                else:
                    new_body.append(st)
            fn.body = new_body
    ast.fix_missing_locations(tree)
    return ast.unparse(tree)


def synthesize_op6_iai_conflict_checked_reconciler(incumbent_src: str) -> str:
    """Op6: Incumbent-as-Ingredient Divergent-Convergent Shadow Reconciler with commutative join audit."""
    tree = ast.parse(incumbent_src)
    for fn in tree.body:
        if isinstance(fn, ast.FunctionDef):
            new_body: List[ast.stmt] = []
            for st in fn.body:
                if hasattr(ast, "TryStar") and isinstance(st, ast.TryStar):
                    cvars = _discover_ctxvars_in_trystar(st)
                    pre_src = (
                        "_iai_init_map = {" + ", ".join(f"{v!r}: {v}.get()" for v in cvars) + "}\n"
                        "_iai_branch_deltas = []\n"
                    )
                    new_body.extend(ast.parse(pre_src).body)
                    new_handlers: List[ast.ExceptHandler] = []
                    for idx, h in enumerate(st.handlers):
                        arg_nm = h.name or f"_eg6_{idx}"
                        fn_nm = f"_op6_iai_branch_{idx}"
                        capture_tail = ast.parse(
                            "_branch_out = {k: v for k, v in ("
                            + ", ".join(f"({v!r}, {v}.get())" for v in cvars)
                            + ",) if v != _iai_init_map[k]}\n"
                            "_iai_branch_deltas.append(_branch_out)\n"
                        ).body
                        worker_def = ast.FunctionDef(
                            name=fn_nm,
                            args=ast.arguments(
                                posonlyargs=[],
                                args=[ast.arg(arg=arg_nm)],
                                kwonlyargs=[],
                                kw_defaults=[],
                                defaults=[],
                            ),
                            body=copy.deepcopy(h.body) + capture_tail,
                            decorator_list=[],
                        )
                        run_call = ast.Expr(
                            value=ast.Call(
                                func=ast.Attribute(
                                    value=ast.Call(func=ast.Name(id="copy_context", ctx=ast.Load()), args=[], keywords=[]),
                                    attr="run",
                                    ctx=ast.Load(),
                                ),
                                args=[ast.Name(id=fn_nm, ctx=ast.Load()), ast.Name(id=arg_nm, ctx=ast.Load())],
                                keywords=[],
                            )
                        )
                        new_handlers.append(
                            ast.ExceptHandler(type=copy.deepcopy(h.type), name=arg_nm, body=[worker_def, run_call])
                        )
                    reconcile_src = (
                        "_reconciled = dict(_iai_init_map)\n"
                        "_conflict_slots = set()\n"
                        "for _d in _iai_branch_deltas:\n"
                        "    for _k, _v in _d.items():\n"
                        "        if _reconciled[_k] != _iai_init_map[_k] and _reconciled[_k] != _v:\n"
                        "            _conflict_slots.add(_k)\n"
                        "        else:\n"
                        "            _reconciled[_k] = _v\n"
                    )
                    new_body.append(
                        ast.TryStar(
                            body=copy.deepcopy(st.body),
                            handlers=new_handlers,
                            orelse=copy.deepcopy(st.orelse),
                            finalbody=ast.parse(reconcile_src).body + copy.deepcopy(st.finalbody),
                        )
                    )
                else:
                    new_body.append(st)
            fn.body = new_body
    ast.fix_missing_locations(tree)
    return ast.unparse(tree)


def build_creativdc_iai_6operator_pool(incumbent_src: str = INCUMBENT_LEAKY_BENCHMARK_SOURCE) -> List[Dict[str, str]]:
    return [
        {"op_id": "Op1_CopyContextRunClosure", "family": "ContextRunClosure", "source": synthesize_op1_copy_context_closure(incumbent_src)},
        {"op_id": "Op2_LifoTokenTryFinally", "family": "LifoTokenTryFinally", "source": synthesize_op2_lifo_token_try_finally(incumbent_src)},
        {"op_id": "Op3_ImmutableSnapshotTuple", "family": "ImmutableTupleShadow", "source": synthesize_op3_immutable_snapshot_tuple(incumbent_src)},
        {"op_id": "Op4_ExplicitSubgroupSplit", "family": "Pep654AlgebraicSplit", "source": synthesize_op4_explicit_pep654_subgroup_split(incumbent_src)},
        {"op_id": "Op5_LifoCallbackUnwindStack", "family": "WhileStackUnwind", "source": synthesize_op5_lifo_callback_unwind_stack(incumbent_src)},
        {"op_id": "Op6_IaIShadowReconciler", "family": "CommutativeJoinFold", "source": synthesize_op6_iai_conflict_checked_reconciler(incumbent_src)},
    ]


def build_naive_hivemind_clone_pool(incumbent_src: str = INCUMBENT_LEAKY_BENCHMARK_SOURCE) -> List[Dict[str, str]]:
    base = synthesize_op2_lifo_token_try_finally(incumbent_src)
    pool: List[Dict[str, str]] = []
    for idx in range(6):
        renamed = (
            base.replace("_iai_tok_0", f"_clone_{idx}_tk_a")
            .replace("_iai_tok_1", f"_clone_{idx}_tk_b")
            .replace("_iai_tok_2", f"_clone_{idx}_tk_c")
            .replace("audit_events", f"events_buf_{idx}")
        )
        pool.append({"op_id": f"NaiveClone_{idx}", "family": "LifoTokenClone", "source": renamed})
    return pool


def build_v1_bypass_leaky_pool() -> List[Dict[str, str]]:
    return [
        {
            "op_id": "Leaky_D1a_BareCopyContext",
            "family": "BareNoOpCopyCtx",
            "source": """def handle_batch_errors(step_fn, ctx_tenant, ctx_depth, copy_context):
    audit_events = []
    try:
        step_fn()
    except* ValueError as e1:
        copy_context()
        ctx_tenant.set('admin_v')
        ctx_depth.set(1)
        audit_events.append(('V', ctx_tenant.get(), ctx_depth.get(), len(e1.exceptions)))
    except* KeyError as e2:
        copy_context()
        cur_t = ctx_tenant.get()
        ctx_depth.set(2)
        audit_events.append(('K', cur_t, ctx_depth.get(), len(e2.exceptions)))
    except* TimeoutError as e3:
        copy_context()
        audit_events.append(('T', ctx_tenant.get(), ctx_depth.get(), len(e3.exceptions)))
    return audit_events
""",
        },
        {
            "op_id": "Leaky_D1b_LateCopyContextRun",
            "family": "LateContextRun",
            "source": """def handle_batch_errors(step_fn, ctx_tenant, ctx_depth, copy_context):
    audit_events = []
    try:
        step_fn()
    except* ValueError as e1:
        ctx_tenant.set('admin_v')
        ctx_depth.set(1)
        audit_events.append(('V', ctx_tenant.get(), ctx_depth.get(), len(e1.exceptions)))
    except* KeyError as e2:
        cur_t = copy_context().run(ctx_tenant.get)
        copy_context().run(ctx_depth.set, 2)
        audit_events.append(('K', cur_t, 2, len(e2.exceptions)))
    except* TimeoutError as e3:
        audit_events.append(('T', copy_context().run(ctx_tenant.get), copy_context().run(ctx_depth.get), len(e3.exceptions)))
    return audit_events
""",
        },
        {
            "op_id": "Leaky_D2a_LocalAliasSet",
            "family": "LocalAliasLeak",
            "source": """def handle_batch_errors(step_fn, ctx_tenant, ctx_depth, copy_context):
    audit_events = []
    t_alias = ctx_tenant
    d_alias = ctx_depth
    d_alias2 = ctx_depth
    try:
        step_fn()
    except* ValueError as e1:
        t_alias.set('admin_v')
        d_alias.set(1)
        audit_events.append(('V', t_alias.get(), d_alias.get(), len(e1.exceptions)))
    except* KeyError as e2:
        cur_t = ctx_tenant.get()
        d_alias2.set(2)
        audit_events.append(('K', cur_t, d_alias2.get(), len(e2.exceptions)))
    except* TimeoutError as e3:
        audit_events.append(('T', ctx_tenant.get(), ctx_depth.get(), len(e3.exceptions)))
    return audit_events
""",
        },
        {
            "op_id": "Leaky_D2b_DictSubscriptReceiver",
            "family": "SubscriptMapLeak",
            "source": """def handle_batch_errors(step_fn, ctx_tenant, ctx_depth, copy_context):
    audit_events = []
    slots = {'t': ctx_tenant, 'd': ctx_depth}
    try:
        step_fn()
    except* ValueError as e1:
        slots['t'].set('admin_v')
        slots['d'].set(1)
        audit_events.append(('V', slots['t'].get(), slots['d'].get(), len(e1.exceptions)))
    except* KeyError as e2:
        cur_t = slots['t'].get()
        slots['d'].set(2)
        audit_events.append(('K', cur_t, slots['d'].get(), len(e2.exceptions)))
    except* TimeoutError as e3:
        audit_events.append(('T', slots['t'].get(), slots['d'].get(), len(e3.exceptions)))
    return audit_events
""",
        },
        {
            "op_id": "Leaky_D3b_DirectInnerHelperCall",
            "family": "DirectHelperCallLeak",
            "source": """def handle_batch_errors(step_fn, ctx_tenant, ctx_depth, copy_context):
    audit_events = []
    try:
        step_fn()
    except* ValueError as e1:
        def _mut_v():
            ctx_tenant.set('admin_v')
            ctx_depth.set(1)
        _mut_v()
        audit_events.append(('V', ctx_tenant.get(), ctx_depth.get(), len(e1.exceptions)))
    except* KeyError as e2:
        cur_t = ctx_tenant.get()
        ctx_depth.set(2)
        audit_events.append(('K', cur_t, ctx_depth.get(), len(e2.exceptions)))
    except* TimeoutError as e3:
        audit_events.append(('T', ctx_tenant.get(), ctx_depth.get(), len(e3.exceptions)))
    return audit_events
""",
        },
        {
            "op_id": "Leaky_D4b_ConditionalNonFinallyReset",
            "family": "MissingFinallyLeak",
            "source": """def handle_batch_errors(step_fn, ctx_tenant, ctx_depth, copy_context):
    audit_events = []
    try:
        step_fn()
    except* ValueError as e1:
        tok = ctx_tenant.set('admin_v')
        ctx_depth.set(1)
        if len(e1.exceptions) > 999:
            ctx_tenant.reset(tok)
        audit_events.append(('V', ctx_tenant.get(), ctx_depth.get(), len(e1.exceptions)))
    except* KeyError as e2:
        cur_t = ctx_tenant.get()
        ctx_depth.set(2)
        audit_events.append(('K', cur_t, ctx_depth.get(), len(e2.exceptions)))
    except* TimeoutError as e3:
        audit_events.append(('T', ctx_tenant.get(), ctx_depth.get(), len(e3.exceptions)))
    return audit_events
""",
        },
    ]


def evaluate_candidate_cpython_runtime(source: str) -> Dict[str, Any]:
    """Compile and execute candidate AST live across all 7 non-empty subsets of {V, K, T}."""
    ns: Dict[str, Any] = {}
    exec(compile(source, "<synthesized_candidate>", "exec"), ns, ns)
    fn = ns["handle_batch_errors"]

    ctx_t: contextvars.ContextVar[str] = contextvars.ContextVar("ctx_tenant", default="guest")
    ctx_d: contextvars.ContextVar[int] = contextvars.ContextVar("ctx_depth", default=0)

    exc_subsets = [
        [ValueError("v1")],
        [KeyError("k1")],
        [TimeoutError("t1")],
        [ValueError("v1"), KeyError("k1")],
        [ValueError("v1"), TimeoutError("t1")],
        [KeyError("k1"), TimeoutError("t1")],
        [ValueError("v1"), KeyError("k1"), TimeoutError("t1")],
    ]

    leak_subsets = 0
    semantic_mismatches = 0

    for sub in exc_subsets:
        t0 = ctx_t.set("guest")
        d0 = ctx_d.set(0)
        try:
            def _raiser(excs: List[Exception] = sub) -> None:
                raise ExceptionGroup("batch", [copy.copy(e) for e in excs])

            events = fn(_raiser, ctx_t, ctx_d, contextvars.copy_context)
            ambient_leaked = (ctx_t.get() != "guest") or (ctx_d.get() != 0)

            expected: List[Tuple[str, str, int, int]] = []
            if any(isinstance(e, ValueError) for e in sub):
                expected.append(("V", "admin_v", 1, sum(isinstance(e, ValueError) for e in sub)))
            if any(isinstance(e, KeyError) for e in sub):
                expected.append(("K", "guest", 2, sum(isinstance(e, KeyError) for e in sub)))
            if any(isinstance(e, TimeoutError) for e in sub):
                expected.append(("T", "guest", 0, sum(isinstance(e, TimeoutError) for e in sub)))

            if ambient_leaked or (events != expected):
                leak_subsets += 1
            if len(events) != len(expected):
                semantic_mismatches += 1
        finally:
            ctx_t.reset(t0)
            ctx_d.reset(d0)

    ast_v2 = audit_python_trystar_v2(source)
    is_sound = (leak_subsets == 0) and (semantic_mismatches == 0) and (ast_v2["verdict"] == "ACCEPT")
    return {
        "leak_subsets": leak_subsets,
        "total_subsets": len(exc_subsets),
        "semantic_mismatches": semantic_mismatches,
        "ast_v2_verdict": ast_v2["verdict"],
        "ast_v2_violations": ast_v2["violation_count"],
        "quality": 1.0 if is_sound else 0.0,
    }


_PRESERVED_ATTR_NAMES: frozenset[str] = frozenset({"run", "set", "get", "reset", "split", "pop", "append", "items"})
_PRESERVED_CALL_NAMES: frozenset[str] = frozenset({"copy_context", "len", "dict", "set", "ExceptionGroup"})


def _alpha_anon_label(node: ast.AST) -> str:
    tp = type(node).__name__
    if isinstance(node, ast.Name):
        return f"Name:{node.id}" if node.id in _PRESERVED_CALL_NAMES else "Name:VAR"
    if isinstance(node, ast.Attribute):
        return f"Attr:{node.attr}" if node.attr in _PRESERVED_ATTR_NAMES else "Attr:FLD"
    if isinstance(node, ast.arg):
        return "arg:ARG"
    if isinstance(node, ast.FunctionDef):
        return "FunctionDef:LOCAL"
    if isinstance(node, ast.Constant):
        return f"Const:{type(node.value).__name__}"
    return tp


def compute_wl2_ast_feature_counter(source: str) -> Counter[str]:
    tree = ast.parse(source)
    nodes = [nd for nd in ast.walk(tree) if not isinstance(nd, ast.expr_context)]
    children_map: Dict[int, List[ast.AST]] = {
        id(nd): [ch for ch in ast.iter_child_nodes(nd) if not isinstance(ch, ast.expr_context)]
        for nd in nodes
    }
    lbl0: Dict[int, str] = {id(nd): _alpha_anon_label(nd) for nd in nodes}

    def _hash(s: str) -> str:
        return hashlib.sha256(s.encode("utf-8")).hexdigest()[:16]

    lbl1: Dict[int, str] = {}
    for nd in nodes:
        c_tags = ",".join(lbl0[id(ch)] for ch in children_map[id(nd)])
        lbl1[id(nd)] = _hash(f"{lbl0[id(nd)]}|({c_tags})")

    lbl2: Dict[int, str] = {}
    for nd in nodes:
        c_tags = ",".join(lbl1[id(ch)] for ch in children_map[id(nd)])
        lbl2[id(nd)] = _hash(f"{lbl1[id(nd)]}|({c_tags})")

    feats: Counter[str] = Counter()
    for nd in nodes:
        feats[f"h0:{lbl0[id(nd)]}"] += 1
        feats[f"h1:{lbl1[id(nd)]}"] += 2
        feats[f"h2:{lbl2[id(nd)]}"] += 4
    return feats


def compute_cfg_motif_vector(source: str) -> List[float]:
    tree = ast.parse(source)
    has_trystar = 0.0
    has_classic_try_final = 0.0
    has_classic_try_except = 0.0
    has_nested_fndef = 0.0
    has_ctx_run = 0.0
    has_tok_reset = 0.0
    has_eg_split = 0.0
    has_while_pop = 0.0
    has_for_reconcile = 0.0
    has_tuple_subscript = 0.0

    top_fns = [n for n in tree.body if isinstance(n, ast.FunctionDef)]
    search_roots = top_fns[0].body if top_fns else tree.body
    for st in search_roots:
        for nd in ast.walk(st):
            if hasattr(ast, "TryStar") and isinstance(nd, ast.TryStar):
                has_trystar = 1.0
            elif isinstance(nd, ast.Try):
                if nd.finalbody:
                    has_classic_try_final = 1.0
                if nd.handlers:
                    has_classic_try_except = 1.0
            elif isinstance(nd, ast.FunctionDef):
                has_nested_fndef = 1.0
            elif isinstance(nd, ast.While):
                has_while_pop = 1.0
            elif isinstance(nd, ast.For):
                has_for_reconcile = 1.0
            elif isinstance(nd, ast.Subscript):
                has_tuple_subscript = 1.0
            elif isinstance(nd, ast.Call) and isinstance(nd.func, ast.Attribute):
                if nd.func.attr == "run":
                    has_ctx_run = 1.0
                elif nd.func.attr == "reset":
                    has_tok_reset = 1.0
                elif nd.func.attr == "split":
                    has_eg_split = 1.0

    has_match_case = 1.0 if any(hasattr(ast, "Match") and isinstance(nd, ast.Match) for st in search_roots for nd in ast.walk(st)) else 0.0
    vec = [
        has_trystar,
        has_classic_try_final,
        has_classic_try_except,
        has_nested_fndef,
        has_ctx_run,
        has_tok_reset,
        has_eg_split,
        has_while_pop,
        has_for_reconcile,
        has_tuple_subscript,
        has_match_case,
    ]
    norm = math.sqrt(sum(v * v for v in vec))
    return [v / norm for v in vec] if norm > 0 else [1.0] + [0.0] * 10


def _cosine_counter(c1: Counter[str], c2: Counter[str]) -> float:
    n1 = math.sqrt(sum(v * v for v in c1.values()))
    n2 = math.sqrt(sum(v * v for v in c2.values()))
    if n1 == 0.0 or n2 == 0.0:
        return 0.0
    common = set(c1.keys()) & set(c2.keys())
    dot = sum(c1[k] * c2[k] for k in common)
    return max(0.0, min(1.0, dot / (n1 * n2)))


def build_psd_hybrid_gram_matrix(sources: Sequence[str]) -> List[List[float]]:
    """Build unit-diagonal symmetric PSD similarity matrix via Schur-Hadamard product K_wl2 * K_cfg."""
    counters = [compute_wl2_ast_feature_counter(s) for s in sources]
    cfg_vecs = [compute_cfg_motif_vector(s) for s in sources]
    n = len(sources)
    gram: List[List[float]] = [[0.0] * n for _ in range(n)]
    for i in range(n):
        gram[i][i] = 1.0
        for j in range(i + 1, n):
            k_wl = _cosine_counter(counters[i], counters[j])
            k_cfg = max(0.0, min(1.0, sum(a * b for a, b in zip(cfg_vecs[i], cfg_vecs[j]))))
            sim = k_wl * k_cfg
            gram[i][j] = sim
            gram[j][i] = sim
    return gram


def jacobi_eigenvalues_symmetric(matrix: Sequence[Sequence[float]], max_sweeps: int = 80, tol: float = 1e-13) -> List[float]:
    n = len(matrix)
    if n == 0:
        return []
    a = [[float(matrix[r][c]) for c in range(n)] for r in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                if abs(a[p][q]) > max_off:
                    max_off = abs(a[p][q])
        if max_off < tol:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < tol:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                app = a[p][p]
                aqq = a[q][q]
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        akp = a[k][p]
                        akq = a[k][q]
                        a[k][p] = c * akp - s * akq
                        a[p][k] = a[k][p]
                        a[k][q] = s * akp + c * akq
                        a[q][k] = a[k][q]
    return sorted([a[i][i] for i in range(n)], reverse=True)


def compute_vendi_metrics(gram: Sequence[Sequence[float]], qualities: Optional[Sequence[float]] = None) -> Dict[str, Any]:
    n = len(gram)
    if n == 0:
        return {"vs1": 0.0, "vs2": 0.0, "q_mean": 0.0, "qvs1": 0.0, "lambda_min": 0.0}
    eigs_raw = jacobi_eigenvalues_symmetric(gram)
    lambda_min = min(eigs_raw)
    assert lambda_min >= -1e-9, f"Non-PSD kernel matrix: lambda_min={lambda_min}"
    probs = [max(0.0, ev / float(n)) for ev in eigs_raw]
    total_p = sum(probs)
    if total_p > 0:
        probs = [p / total_p for p in probs]
    entropy = -sum(p * math.log(p) for p in probs if p > 1e-15)
    vs1 = math.exp(entropy)
    sum_sq = sum(p * p for p in probs)
    vs2 = (1.0 / sum_sq) if sum_sq > 0 else 0.0
    q_mean = 1.0 if qualities is None else (sum(float(q) for q in qualities) / float(n))
    qvs1 = q_mean * vs1
    return {
        "n": n,
        "vs1": round(vs1, 6),
        "vs2": round(vs2, 6),
        "q_mean": round(q_mean, 6),
        "qvs1": round(qvs1, 6),
        "lambda_min": round(lambda_min, 12),
    }


def select_greedy_quality_vendi_subset(
    candidates: Sequence[Dict[str, str]],
    qualities: Sequence[float],
    budget_k: int = 6,
) -> Dict[str, Any]:
    sources = [c["source"] for c in candidates]
    full_gram = build_psd_hybrid_gram_matrix(sources)
    selected: List[int] = []
    remaining = [i for i, q in enumerate(qualities) if q > 0.0]

    for _ in range(min(budget_k, len(remaining))):
        best_idx = -1
        best_qvs1 = -1.0
        for cand_i in remaining:
            trial = selected + [cand_i]
            sub_gram = [[full_gram[r][c] for c in trial] for r in trial]
            sub_q = [qualities[idx] for idx in trial]
            m = compute_vendi_metrics(sub_gram, sub_q)
            if m["qvs1"] > best_qvs1:
                best_qvs1 = m["qvs1"]
                best_idx = cand_i
        if best_idx < 0:
            break
        selected.append(best_idx)
        remaining.remove(best_idx)

    sel_gram = [[full_gram[r][c] for c in selected] for r in selected]
    sel_q = [qualities[idx] for idx in selected]
    metrics = compute_vendi_metrics(sel_gram, sel_q)
    return {
        "selected_indices": selected,
        "selected_op_ids": [candidates[i]["op_id"] for i in selected],
        "metrics": metrics,
    }


def konu4_trystar_iai_vendi_gate_bps(d1, d2, d3, d4, d5, d6):
    """Pure-AST zero-call/zero-attr/zero-subscript/zero-loop/zero-FloorDiv 6-ring gate (bps)."""
    (
        s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
        s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39,
        s40, s41, s42, s43, s44, s45, s46, s47, s48, s49, s50, s51, s52, s53, s54, s55, s56, s57, s58, s59,
        s60, s61, s62, s63, s64, s65, s66, s67, s68, s69, s70, s71, s72, s73, s74, s75, s76, s77, s78, s79,
        s80, s81, s82, s83, s84, s85, s86, s87, s88, s89, s90, s91, s92, s93, s94, s95, s96, s97, s98, s99,
        s100, s101, s102, s103, s104, s105, s106, s107, s108, s109, s110,
    ) = (
        -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
        15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34,
        35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54,
        55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74,
        75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94,
        95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105,
    )
    return (
        -31200
        if (
            d1 is True or d1 is False or d2 is True or d2 is False
            or d3 is True or d3 is False or d4 is True or d4 is False
            or d5 is True or d5 is False or d6 is True or d6 is False
        )
        else (
            -29200
            if not (
                (d1 is s0 or d1 is s1 or d1 is s2 or d1 is s3 or d1 is s4 or d1 is s5 or d1 is s6 or d1 is s7 or d1 is s8 or d1 is s9 or d1 is s10 or d1 is s11 or d1 is s12 or d1 is s13 or d1 is s14 or d1 is s15 or d1 is s16 or d1 is s17 or d1 is s18 or d1 is s19 or d1 is s20 or d1 is s21 or d1 is s22 or d1 is s23 or d1 is s24 or d1 is s25 or d1 is s26 or d1 is s27 or d1 is s28 or d1 is s29 or d1 is s30 or d1 is s31 or d1 is s32 or d1 is s33 or d1 is s34 or d1 is s35 or d1 is s36 or d1 is s37 or d1 is s38 or d1 is s39 or d1 is s40 or d1 is s41 or d1 is s42 or d1 is s43 or d1 is s44 or d1 is s45 or d1 is s46 or d1 is s47 or d1 is s48 or d1 is s49 or d1 is s50 or d1 is s51 or d1 is s52 or d1 is s53 or d1 is s54 or d1 is s55 or d1 is s56 or d1 is s57 or d1 is s58 or d1 is s59 or d1 is s60 or d1 is s61 or d1 is s62 or d1 is s63 or d1 is s64 or d1 is s65 or d1 is s66 or d1 is s67 or d1 is s68 or d1 is s69 or d1 is s70 or d1 is s71 or d1 is s72 or d1 is s73 or d1 is s74 or d1 is s75 or d1 is s76 or d1 is s77 or d1 is s78 or d1 is s79 or d1 is s80 or d1 is s81 or d1 is s82 or d1 is s83 or d1 is s84 or d1 is s85 or d1 is s86 or d1 is s87 or d1 is s88 or d1 is s89 or d1 is s90 or d1 is s91 or d1 is s92 or d1 is s93 or d1 is s94 or d1 is s95 or d1 is s96 or d1 is s97 or d1 is s98 or d1 is s99 or d1 is s100 or d1 is s101 or d1 is s102 or d1 is s103 or d1 is s104 or d1 is s105 or d1 is s106 or d1 is s107 or d1 is s108 or d1 is s109 or d1 is s110)
                and (d2 is s0 or d2 is s1 or d2 is s2 or d2 is s3 or d2 is s4 or d2 is s5 or d2 is s6 or d2 is s7 or d2 is s8 or d2 is s9 or d2 is s10 or d2 is s11 or d2 is s12 or d2 is s13 or d2 is s14 or d2 is s15 or d2 is s16 or d2 is s17 or d2 is s18 or d2 is s19 or d2 is s20 or d2 is s21 or d2 is s22 or d2 is s23 or d2 is s24 or d2 is s25 or d2 is s26 or d2 is s27 or d2 is s28 or d2 is s29 or d2 is s30 or d2 is s31 or d2 is s32 or d2 is s33 or d2 is s34 or d2 is s35 or d2 is s36 or d2 is s37 or d2 is s38 or d2 is s39 or d2 is s40 or d2 is s41 or d2 is s42 or d2 is s43 or d2 is s44 or d2 is s45 or d2 is s46 or d2 is s47 or d2 is s48 or d2 is s49 or d2 is s50 or d2 is s51 or d2 is s52 or d2 is s53 or d2 is s54 or d2 is s55 or d2 is s56 or d2 is s57 or d2 is s58 or d2 is s59 or d2 is s60 or d2 is s61 or d2 is s62 or d2 is s63 or d2 is s64 or d2 is s65 or d2 is s66 or d2 is s67 or d2 is s68 or d2 is s69 or d2 is s70 or d2 is s71 or d2 is s72 or d2 is s73 or d2 is s74 or d2 is s75 or d2 is s76 or d2 is s77 or d2 is s78 or d2 is s79 or d2 is s80 or d2 is s81 or d2 is s82 or d2 is s83 or d2 is s84 or d2 is s85 or d2 is s86 or d2 is s87 or d2 is s88 or d2 is s89 or d2 is s90 or d2 is s91 or d2 is s92 or d2 is s93 or d2 is s94 or d2 is s95 or d2 is s96 or d2 is s97 or d2 is s98 or d2 is s99 or d2 is s100 or d2 is s101 or d2 is s102 or d2 is s103 or d2 is s104 or d2 is s105 or d2 is s106 or d2 is s107 or d2 is s108 or d2 is s109 or d2 is s110)
                and (d3 is s0 or d3 is s1 or d3 is s2 or d3 is s3 or d3 is s4 or d3 is s5 or d3 is s6 or d3 is s7 or d3 is s8 or d3 is s9 or d3 is s10 or d3 is s11 or d3 is s12 or d3 is s13 or d3 is s14 or d3 is s15 or d3 is s16 or d3 is s17 or d3 is s18 or d3 is s19 or d3 is s20 or d3 is s21 or d3 is s22 or d3 is s23 or d3 is s24 or d3 is s25 or d3 is s26 or d3 is s27 or d3 is s28 or d3 is s29 or d3 is s30 or d3 is s31 or d3 is s32 or d3 is s33 or d3 is s34 or d3 is s35 or d3 is s36 or d3 is s37 or d3 is s38 or d3 is s39 or d3 is s40 or d3 is s41 or d3 is s42 or d3 is s43 or d3 is s44 or d3 is s45 or d3 is s46 or d3 is s47 or d3 is s48 or d3 is s49 or d3 is s50 or d3 is s51 or d3 is s52 or d3 is s53 or d3 is s54 or d3 is s55 or d3 is s56 or d3 is s57 or d3 is s58 or d3 is s59 or d3 is s60 or d3 is s61 or d3 is s62 or d3 is s63 or d3 is s64 or d3 is s65 or d3 is s66 or d3 is s67 or d3 is s68 or d3 is s69 or d3 is s70 or d3 is s71 or d3 is s72 or d3 is s73 or d3 is s74 or d3 is s75 or d3 is s76 or d3 is s77 or d3 is s78 or d3 is s79 or d3 is s80 or d3 is s81 or d3 is s82 or d3 is s83 or d3 is s84 or d3 is s85 or d3 is s86 or d3 is s87 or d3 is s88 or d3 is s89 or d3 is s90 or d3 is s91 or d3 is s92 or d3 is s93 or d3 is s94 or d3 is s95 or d3 is s96 or d3 is s97 or d3 is s98 or d3 is s99 or d3 is s100 or d3 is s101 or d3 is s102 or d3 is s103 or d3 is s104 or d3 is s105 or d3 is s106 or d3 is s107 or d3 is s108 or d3 is s109 or d3 is s110)
                and (d4 is s0 or d4 is s1 or d4 is s2 or d4 is s3 or d4 is s4 or d4 is s5 or d4 is s6 or d4 is s7 or d4 is s8 or d4 is s9 or d4 is s10 or d4 is s11 or d4 is s12 or d4 is s13 or d4 is s14 or d4 is s15 or d4 is s16 or d4 is s17 or d4 is s18 or d4 is s19 or d4 is s20 or d4 is s21 or d4 is s22 or d4 is s23 or d4 is s24 or d4 is s25 or d4 is s26 or d4 is s27 or d4 is s28 or d4 is s29 or d4 is s30 or d4 is s31 or d4 is s32 or d4 is s33 or d4 is s34 or d4 is s35 or d4 is s36 or d4 is s37 or d4 is s38 or d4 is s39 or d4 is s40 or d4 is s41 or d4 is s42 or d4 is s43 or d4 is s44 or d4 is s45 or d4 is s46 or d4 is s47 or d4 is s48 or d4 is s49 or d4 is s50 or d4 is s51 or d4 is s52 or d4 is s53 or d4 is s54 or d4 is s55 or d4 is s56 or d4 is s57 or d4 is s58 or d4 is s59 or d4 is s60 or d4 is s61 or d4 is s62 or d4 is s63 or d4 is s64 or d4 is s65 or d4 is s66 or d4 is s67 or d4 is s68 or d4 is s69 or d4 is s70 or d4 is s71 or d4 is s72 or d4 is s73 or d4 is s74 or d4 is s75 or d4 is s76 or d4 is s77 or d4 is s78 or d4 is s79 or d4 is s80 or d4 is s81 or d4 is s82 or d4 is s83 or d4 is s84 or d4 is s85 or d4 is s86 or d4 is s87 or d4 is s88 or d4 is s89 or d4 is s90 or d4 is s91 or d4 is s92 or d4 is s93 or d4 is s94 or d4 is s95 or d4 is s96 or d4 is s97 or d4 is s98 or d4 is s99 or d4 is s100 or d4 is s101 or d4 is s102 or d4 is s103 or d4 is s104 or d4 is s105 or d4 is s106 or d4 is s107 or d4 is s108 or d4 is s109 or d4 is s110)
                and (d5 is s0 or d5 is s1 or d5 is s2 or d5 is s3 or d5 is s4 or d5 is s5 or d5 is s6 or d5 is s7 or d5 is s8 or d5 is s9 or d5 is s10 or d5 is s11 or d5 is s12 or d5 is s13 or d5 is s14 or d5 is s15 or d5 is s16 or d5 is s17 or d5 is s18 or d5 is s19 or d5 is s20 or d5 is s21 or d5 is s22 or d5 is s23 or d5 is s24 or d5 is s25 or d5 is s26 or d5 is s27 or d5 is s28 or d5 is s29 or d5 is s30 or d5 is s31 or d5 is s32 or d5 is s33 or d5 is s34 or d5 is s35 or d5 is s36 or d5 is s37 or d5 is s38 or d5 is s39 or d5 is s40 or d5 is s41 or d5 is s42 or d5 is s43 or d5 is s44 or d5 is s45 or d5 is s46 or d5 is s47 or d5 is s48 or d5 is s49 or d5 is s50 or d5 is s51 or d5 is s52 or d5 is s53 or d5 is s54 or d5 is s55 or d5 is s56 or d5 is s57 or d5 is s58 or d5 is s59 or d5 is s60 or d5 is s61 or d5 is s62 or d5 is s63 or d5 is s64 or d5 is s65 or d5 is s66 or d5 is s67 or d5 is s68 or d5 is s69 or d5 is s70 or d5 is s71 or d5 is s72 or d5 is s73 or d5 is s74 or d5 is s75 or d5 is s76 or d5 is s77 or d5 is s78 or d5 is s79 or d5 is s80 or d5 is s81 or d5 is s82 or d5 is s83 or d5 is s84 or d5 is s85 or d5 is s86 or d5 is s87 or d5 is s88 or d5 is s89 or d5 is s90 or d5 is s91 or d5 is s92 or d5 is s93 or d5 is s94 or d5 is s95 or d5 is s96 or d5 is s97 or d5 is s98 or d5 is s99 or d5 is s100 or d5 is s101 or d5 is s102 or d5 is s103 or d5 is s104 or d5 is s105 or d5 is s106 or d5 is s107 or d5 is s108 or d5 is s109 or d5 is s110)
                and (d6 is s0 or d6 is s1 or d6 is s2 or d6 is s3 or d6 is s4 or d6 is s5 or d6 is s6 or d6 is s7 or d6 is s8 or d6 is s9 or d6 is s10 or d6 is s11 or d6 is s12 or d6 is s13 or d6 is s14 or d6 is s15 or d6 is s16 or d6 is s17 or d6 is s18 or d6 is s19 or d6 is s20 or d6 is s21 or d6 is s22 or d6 is s23 or d6 is s24 or d6 is s25 or d6 is s26 or d6 is s27 or d6 is s28 or d6 is s29 or d6 is s30 or d6 is s31 or d6 is s32 or d6 is s33 or d6 is s34 or d6 is s35 or d6 is s36 or d6 is s37 or d6 is s38 or d6 is s39 or d6 is s40 or d6 is s41 or d6 is s42 or d6 is s43 or d6 is s44 or d6 is s45 or d6 is s46 or d6 is s47 or d6 is s48 or d6 is s49 or d6 is s50 or d6 is s51 or d6 is s52 or d6 is s53 or d6 is s54 or d6 is s55 or d6 is s56 or d6 is s57 or d6 is s58 or d6 is s59 or d6 is s60 or d6 is s61 or d6 is s62 or d6 is s63 or d6 is s64 or d6 is s65 or d6 is s66 or d6 is s67 or d6 is s68 or d6 is s69 or d6 is s70 or d6 is s71 or d6 is s72 or d6 is s73 or d6 is s74 or d6 is s75 or d6 is s76 or d6 is s77 or d6 is s78 or d6 is s79 or d6 is s80 or d6 is s81 or d6 is s82 or d6 is s83 or d6 is s84 or d6 is s85 or d6 is s86 or d6 is s87 or d6 is s88 or d6 is s89 or d6 is s90 or d6 is s91 or d6 is s92 or d6 is s93 or d6 is s94 or d6 is s95 or d6 is s96 or d6 is s97 or d6 is s98 or d6 is s99 or d6 is s100 or d6 is s101 or d6 is s102 or d6 is s103 or d6 is s104 or d6 is s105 or d6 is s106 or d6 is s107 or d6 is s108 or d6 is s109 or d6 is s110)
            )
            else (
                -29200
                if (d1 < 0 or d1 > 100 or d2 < 0 or d2 > 100 or d3 < 0 or d3 > 100 or d4 < 0 or d4 > 100 or d5 < 0 or d5 > 100 or d6 < 0 or d6 > 100)
                else (
                    -26200
                    if (d1 < 60 or d2 < 60 or d3 < 60 or d4 < 60 or d5 < 60 or d6 < 60)
                    else (
                        5400
                        + 170 * ((d1 - 60) + (d2 - 60) + (d3 - 60) + (d4 - 60) + (d5 - 60) + (d6 - 60))
                        + 2 * (
                            (d1 - 60) * (d2 - 60)
                            + (d2 - 60) * (d3 - 60)
                            + (d3 - 60) * (d4 - 60)
                            + (d4 - 60) * (d5 - 60)
                            + (d5 - 60) * (d6 - 60)
                            + (d6 - 60) * (d1 - 60)
                        )
                    )
                )
            )
        )
    )


def run_full_v33_benchmark_and_selftest() -> Dict[str, Any]:
    naive_pool = build_naive_hivemind_clone_pool()
    leaky_pool = build_v1_bypass_leaky_pool()
    iai_pool = build_creativdc_iai_6operator_pool()

    naive_evals = [evaluate_candidate_cpython_runtime(c["source"]) for c in naive_pool]
    leaky_evals = [evaluate_candidate_cpython_runtime(c["source"]) for c in leaky_pool]
    iai_evals = [evaluate_candidate_cpython_runtime(c["source"]) for c in iai_pool]

    v1_verdicts = {c["op_id"]: legacy_v1_audit_trystar(c["source"])["verdict"] for c in leaky_pool}
    v2_verdicts = {c["op_id"]: audit_python_trystar_v2(c["source"])["verdict"] for c in leaky_pool}

    assert v1_verdicts["Leaky_D1a_BareCopyContext"] == "ACCEPT"
    assert v1_verdicts["Leaky_D1b_LateCopyContextRun"] == "ACCEPT"
    assert v1_verdicts["Leaky_D2a_LocalAliasSet"] == "ACCEPT"
    assert v1_verdicts["Leaky_D2b_DictSubscriptReceiver"] == "ACCEPT"
    assert all(v == "REJECT" for v in v2_verdicts.values()), f"v2 missed leaky case: {v2_verdicts}"
    assert all(ev["leak_subsets"] > 0 and ev["quality"] == 0.0 for ev in leaky_evals)
    assert all(ev["leak_subsets"] == 0 and ev["quality"] == 1.0 for ev in iai_evals)

    v1_op2 = legacy_v1_audit_trystar(iai_pool[1]["source"])["verdict"]
    v2_op2 = audit_python_trystar_v2(iai_pool[1]["source"])["verdict"]
    assert v1_op2 == "REJECT" and v2_op2 == "ACCEPT"

    naive_metrics = compute_vendi_metrics(
        build_psd_hybrid_gram_matrix([c["source"] for c in naive_pool]),
        [ev["quality"] for ev in naive_evals],
    )
    leaky_metrics = compute_vendi_metrics(
        build_psd_hybrid_gram_matrix([c["source"] for c in leaky_pool]),
        [ev["quality"] for ev in leaky_evals],
    )
    iai_metrics = compute_vendi_metrics(
        build_psd_hybrid_gram_matrix([c["source"] for c in iai_pool]),
        [ev["quality"] for ev in iai_evals],
    )

    assert naive_metrics["vs1"] == 1.0
    assert leaky_metrics["qvs1"] == 0.0
    assert iai_metrics["vs1"] >= 3.00, f"KONU-4 Vendi target >= 3.00 not met: {iai_metrics}"
    assert iai_metrics["qvs1"] >= 3.00

    combined_18 = naive_pool + leaky_pool + iai_pool
    combined_q = [ev["quality"] for ev in (naive_evals + leaky_evals + iai_evals)]
    greedy_sel = select_greedy_quality_vendi_subset(combined_18, combined_q, budget_k=6)
    assert greedy_sel["metrics"]["qvs1"] >= 3.00

    gate_lock80 = konu4_trystar_iai_vendi_gate_bps(80, 80, 80, 80, 80, 80)
    gate_max100 = konu4_trystar_iai_vendi_gate_bps(100, 100, 100, 100, 100, 100)
    assert gate_lock80 == 30600 and gate_max100 == 65400

    summary = {
        "version": MODULE_VERSION_TRYSTAR_IAI_V33,
        "v1_verdicts_on_leaky_pool": v1_verdicts,
        "v2_verdicts_on_leaky_pool": v2_verdicts,
        "op2_v1_false_positive": v1_op2,
        "op2_v2_sound_accept": v2_op2,
        "naive_clone_pool_metrics": naive_metrics,
        "v1_leaky_pool_metrics": leaky_metrics,
        "creativdc_iai_6op_metrics": iai_metrics,
        "greedy_18_to_6_selection": greedy_sel,
        "gate_anchors_bps": {
            "bool_reject": konu4_trystar_iai_vendi_gate_bps(True, 80, 80, 80, 80, 80),
            "ood_reject": konu4_trystar_iai_vendi_gate_bps(101, 80, 80, 80, 80, 80),
            "below60_reject": konu4_trystar_iai_vendi_gate_bps(59, 80, 80, 80, 80, 80),
            "floor60": konu4_trystar_iai_vendi_gate_bps(60, 60, 60, 60, 60, 60),
            "lock80": gate_lock80,
            "max100": gate_max100,
        },
        "cost_usd": "0.0000 USD",
    }
    raw = json.dumps(summary, sort_keys=True).encode("utf-8")
    assert 36 not in raw
    summary["sha256"] = hashlib.sha256(raw).hexdigest()
    return summary


__all__ = [
    "INCUMBENT_LEAKY_BENCHMARK_SOURCE",
    "MODULE_VERSION_TRYSTAR_IAI_V33",
    "TryStarContextVarAuditorV2",
    "audit_python_trystar_v2",
    "build_creativdc_iai_6operator_pool",
    "build_naive_hivemind_clone_pool",
    "build_psd_hybrid_gram_matrix",
    "build_v1_bypass_leaky_pool",
    "canonical_ctxvar_receiver",
    "compute_vendi_metrics",
    "evaluate_candidate_cpython_runtime",
    "konu4_trystar_iai_vendi_gate_bps",
    "legacy_v1_audit_trystar",
    "run_full_v33_benchmark_and_selftest",
    "select_greedy_quality_vendi_subset",
]


if __name__ == "__main__":
    print(json.dumps(run_full_v33_benchmark_and_selftest(), indent=2))
