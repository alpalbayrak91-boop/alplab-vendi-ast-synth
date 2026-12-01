# SPDX-License-Identifier: MIT
"""KONU-4-ONCU-ARGE-VITRIN Wave-16: Live-Slice AST Canonicalizer, IEEE-754 Polarity Kernel,
Active-Support Quadratic Schur-Hadamard qVS, and Pure-AST 6-Ring Supermodular Gate.

Closes CE-KOL4-02, CE-KOL4-04, CE-KOL4-06 (DEADEND-K4-SPECGUARDV13-...) and incorporates
Red-Team hardening rules Kural-A..D and Kural-SV:
  - Kural-A: Kleene least-fixed-point backward loop liveness (preserves d>=3 FIR delay chains).
  - Kural-B: Partial-live tuple unpack arity preservation & dynamic unpack guard.
  - Kural-C: Non-erasing identity canonicalization (+0, -0, *1, **1 with strict non-bool check;
             never erases 0 * e side effects or exceptions).
  - Kural-D: Exact type + IEEE-754 big-endian bit-pattern constant key (-0.0 != +0.0, True != 1).
  - Kural-SV: Active-support submatrix restriction (supp = {j : q_j > tau}) + quality-expected
              quadratic Schur-Hadamard Vendi score closing dust-flooding and scale-blindness.
  - OP-K4-EXGYM-ISSUE28-K4CONE-LIVESLICE-SCHUR-V36: Pure-AST co_names == () 6-ring gate.

Zero external runtime dependencies required (optional numpy with pure-Python Jacobi fallback).
Currency notation: USD only (zero ASCII-36 bytes).
"""

from __future__ import annotations

import ast
import copy
import json
import math
import struct
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

try:
    import numpy as _np  # type: ignore
except ImportError:  # pragma: no cover
    _np = None

OPERATOR_ID_V36: str = "OP-K4-EXGYM-ISSUE28-K4CONE-LIVESLICE-SCHUR-V36"

_PURE_UNSHADOWED_BUILTINS: frozenset[str] = frozenset(
    {
        "abs",
        "all",
        "any",
        "bin",
        "bool",
        "chr",
        "divmod",
        "enumerate",
        "float",
        "frozenset",
        "hex",
        "int",
        "isinstance",
        "len",
        "max",
        "min",
        "oct",
        "ord",
        "pow",
        "range",
        "repr",
        "reversed",
        "round",
        "slice",
        "sorted",
        "str",
        "sum",
        "tuple",
        "zip",
    }
)

_BOILERPLATE_AST_TAGS: frozenset[str] = frozenset(
    {
        "Module",
        "FunctionDef",
        "AsyncFunctionDef",
        "arguments",
        "arg",
        "Name",
        "Return",
    }
)


def canonical_constant_key(val: Any) -> Tuple[Any, ...]:
    """Kural-D: Distinguish bool/int/float/complex and IEEE-754 -0.0 vs +0.0."""
    t = type(val)
    if t is bool:
        return ("bool", bool(val))
    if t is int:
        return ("int", int(val))
    if t is float:
        if math.isnan(val):
            return ("float_nan", struct.pack(">d", val))
        return ("float_bits", struct.pack(">d", val))
    if t is complex:
        return (
            "complex",
            canonical_constant_key(val.real),
            canonical_constant_key(val.imag),
        )
    if t is tuple:
        return ("tuple", tuple(canonical_constant_key(x) for x in val))
    if t is bytes:
        return ("bytes", val)
    if t is str:
        return ("str", val)
    if val is None:
        return ("none",)
    if val is Ellipsis:
        return ("ellipsis",)
    return (t.__name__, repr(val))


def _is_strict_int_const(node: ast.AST, expected: int) -> bool:
    return (
        isinstance(node, ast.Constant)
        and type(node.value) is int
        and node.value == expected
    )


def _is_bool_const(node: ast.AST) -> bool:
    return isinstance(node, ast.Constant) and type(node.value) is bool


def _is_guaranteed_numeric_non_bool(node: ast.AST, clone_canonical: bool) -> bool:
    if _is_bool_const(node):
        return False
    if isinstance(node, ast.Constant) and type(node.value) in (int, float):
        return True
    if isinstance(node, ast.BinOp) and isinstance(
        node.op, (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Div, ast.Pow)
    ):
        return True
    if clone_canonical and isinstance(node, ast.Name):
        return True
    return False


class _AlgebraicIdentityTransformer(ast.NodeTransformer):
    """Kural-C: Non-erasing right/left identity canonicalizer (never erases 0 * e)."""

    def __init__(self, clone_canonical: bool = True) -> None:
        self.clone_canonical = clone_canonical

    def visit_BinOp(self, node: ast.BinOp) -> ast.AST:
        self.generic_visit(node)
        lhs = node.left
        rhs = node.right
        if isinstance(node.op, ast.Add):
            if _is_strict_int_const(rhs, 0) and _is_guaranteed_numeric_non_bool(
                lhs, self.clone_canonical
            ):
                return ast.copy_location(lhs, node)
            if _is_strict_int_const(lhs, 0) and _is_guaranteed_numeric_non_bool(
                rhs, self.clone_canonical
            ):
                return ast.copy_location(rhs, node)
        elif isinstance(node.op, ast.Sub):
            if _is_strict_int_const(rhs, 0) and _is_guaranteed_numeric_non_bool(
                lhs, self.clone_canonical
            ):
                return ast.copy_location(lhs, node)
        elif isinstance(node.op, ast.Mult):
            if _is_strict_int_const(rhs, 1) and _is_guaranteed_numeric_non_bool(
                lhs, self.clone_canonical
            ):
                return ast.copy_location(lhs, node)
            if _is_strict_int_const(lhs, 1) and _is_guaranteed_numeric_non_bool(
                rhs, self.clone_canonical
            ):
                return ast.copy_location(rhs, node)
        elif isinstance(node.op, ast.Pow):
            if _is_strict_int_const(rhs, 1) and _is_guaranteed_numeric_non_bool(
                lhs, self.clone_canonical
            ):
                return ast.copy_location(lhs, node)
        return node


def _load_names(node: Optional[ast.AST]) -> Set[str]:
    if node is None:
        return set()
    out: Set[str] = set()
    for sub in ast.walk(node):
        if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
            out.add(sub.id)
    return out


def _target_analysis(target: ast.AST) -> Tuple[Set[str], Set[str], Set[str], bool]:
    pure_defs: Set[str] = set()
    mutated_bases: Set[str] = set()
    extra_loads: Set[str] = set()
    is_unpack = isinstance(target, (ast.Tuple, ast.List))

    def _rec(t: ast.AST) -> None:
        if isinstance(t, ast.Name):
            if isinstance(t.ctx, ast.Store):
                pure_defs.add(t.id)
            elif isinstance(t.ctx, ast.Load):
                extra_loads.add(t.id)
        elif isinstance(t, (ast.Tuple, ast.List)):
            for elt in t.elts:
                _rec(elt)
        elif isinstance(t, ast.Starred):
            _rec(t.value)
        elif isinstance(t, ast.Subscript):
            extra_loads.update(_load_names(t.value))
            extra_loads.update(_load_names(t.slice))
            cur: ast.AST = t.value
            while isinstance(cur, (ast.Subscript, ast.Attribute)):
                cur = cur.value
            if isinstance(cur, ast.Name):
                mutated_bases.add(cur.id)
        elif isinstance(t, ast.Attribute):
            extra_loads.update(_load_names(t.value))
            cur = t.value
            while isinstance(cur, (ast.Subscript, ast.Attribute)):
                cur = cur.value
            if isinstance(cur, ast.Name):
                mutated_bases.add(cur.id)

    _rec(target)
    return pure_defs, mutated_bases, extra_loads, is_unpack


def _expr_may_raise_or_mutate(node: Optional[ast.AST], shadowed_names: Set[str]) -> bool:
    """Conservative purity check for statement pruning (catches calls, yields, 1//0, etc.)."""
    if node is None:
        return False
    for sub in ast.walk(node):
        if isinstance(sub, (ast.Yield, ast.YieldFrom, ast.Await, ast.NamedExpr)):
            return True
        if isinstance(sub, ast.BinOp) and isinstance(
            sub.op, (ast.Div, ast.FloorDiv, ast.Mod)
        ):
            if isinstance(sub.right, ast.Constant) and type(sub.right.value) in (int, float):
                if sub.right.value == 0:
                    return True
            else:
                return True
        if isinstance(sub, ast.Call):
            func = sub.func
            if (
                isinstance(func, ast.Name)
                and func.id in _PURE_UNSHADOWED_BUILTINS
                and func.id not in shadowed_names
                and not any(isinstance(kw.value, ast.Lambda) for kw in sub.keywords)
            ):
                continue
            return True
    return False


def _is_statically_matched_unpack(targets: Sequence[ast.expr], rhs: ast.expr) -> bool:
    """Kural-B: Only prune dead tuple unpack if RHS is a static Tuple/List of matching arity."""
    for tgt in targets:
        if isinstance(tgt, (ast.Tuple, ast.List)):
            if any(isinstance(e, ast.Starred) for e in tgt.elts):
                return False
            if not isinstance(rhs, (ast.Tuple, ast.List)):
                return False
            if len(tgt.elts) != len(rhs.elts):
                return False
    return True


def _is_identity_augassign(
    stmt: ast.AugAssign, shadowed_names: Set[str], clone_canonical: bool
) -> bool:
    if not clone_canonical or not isinstance(stmt.target, ast.Name):
        return False
    if _expr_may_raise_or_mutate(stmt.value, shadowed_names):
        return False
    if isinstance(stmt.op, (ast.Add, ast.Sub)) and _is_strict_int_const(stmt.value, 0):
        return True
    if isinstance(stmt.op, (ast.Mult, ast.Pow)) and _is_strict_int_const(stmt.value, 1):
        return True
    return False


def _collect_scope_metadata(
    stmts: Sequence[ast.stmt], param_names: Set[str]
) -> Tuple[Set[str], Set[str]]:
    escaped: Set[str] = set()
    shadowed: Set[str] = set(param_names)
    for s in stmts:
        for sub in ast.walk(s):
            if isinstance(sub, (ast.Global, ast.Nonlocal)):
                escaped.update(sub.names)
                shadowed.update(sub.names)
            elif isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store):
                shadowed.add(sub.id)
            elif isinstance(sub, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                shadowed.add(sub.name)
    return escaped, shadowed


def _block_has_real_effect(stmts: Sequence[ast.stmt]) -> bool:
    for s in stmts:
        if isinstance(s, (ast.Pass, ast.Break, ast.Continue)):
            continue
        if isinstance(s, ast.If):
            if _block_has_real_effect(s.body) or _block_has_real_effect(s.orelse):
                return True
            continue
        return True
    return False


def _slice_block(
    stmts: Sequence[ast.stmt],
    live_out: Set[str],
    param_names: Set[str],
    escaped_names: Set[str],
    shadowed_names: Set[str],
    clone_canonical: bool,
    in_live_loop: bool = False,
    loop_break_live: Optional[Set[str]] = None,
    loop_continue_live: Optional[Set[str]] = None,
) -> Tuple[List[ast.stmt], Set[str]]:
    live: Set[str] = set(live_out) | escaped_names
    kept_rev: List[ast.stmt] = []

    for stmt in reversed(stmts):
        if isinstance(stmt, ast.Pass):
            continue
        if isinstance(stmt, ast.Return):
            kept_rev = [copy.deepcopy(stmt)]
            live = _load_names(stmt.value) | escaped_names
            continue
        if isinstance(stmt, ast.Raise):
            kept_rev = [copy.deepcopy(stmt)]
            live = _load_names(stmt.exc) | _load_names(stmt.cause) | escaped_names
            continue
        if isinstance(stmt, ast.Break):
            if in_live_loop:
                kept_rev = [copy.deepcopy(stmt)]
                live = (
                    set(loop_break_live) if loop_break_live is not None else set()
                ) | escaped_names
            continue
        if isinstance(stmt, ast.Continue):
            if in_live_loop:
                kept_rev = [copy.deepcopy(stmt)]
                live = (
                    set(loop_continue_live) if loop_continue_live is not None else set()
                ) | escaped_names
            continue
        if isinstance(stmt, ast.Assert):
            kept_rev.append(copy.deepcopy(stmt))
            live = live | _load_names(stmt.test) | _load_names(stmt.msg)
            continue
        if isinstance(stmt, (ast.Global, ast.Nonlocal)):
            kept_rev.append(copy.deepcopy(stmt))
            continue
        if isinstance(stmt, ast.Expr):
            if _expr_may_raise_or_mutate(stmt.value, shadowed_names):
                kept_rev.append(copy.deepcopy(stmt))
                live = live | _load_names(stmt.value)
            continue

        if isinstance(stmt, ast.Assign):
            if (
                len(stmt.targets) == 1
                and isinstance(stmt.targets[0], ast.Name)
                and isinstance(stmt.value, ast.Name)
                and stmt.targets[0].id == stmt.value.id
            ):
                continue

            pure_defs: Set[str] = set()
            mutated_bases: Set[str] = set()
            target_loads: Set[str] = set()
            any_unpack = False
            for tgt in stmt.targets:
                p_d, m_b, t_l, is_unp = _target_analysis(tgt)
                pure_defs.update(p_d)
                mutated_bases.update(m_b)
                target_loads.update(t_l)
                any_unpack = any_unpack or is_unp

            rhs_effect = _expr_may_raise_or_mutate(stmt.value, shadowed_names)
            unpack_unsafe = any_unpack and not _is_statically_matched_unpack(
                stmt.targets, stmt.value
            )
            container_live = bool(mutated_bases & (live | param_names | escaped_names))
            defs_live = bool(pure_defs & (live | escaped_names))

            if defs_live or container_live or unpack_unsafe:
                kept_rev.append(copy.deepcopy(stmt))
                live = ((live - pure_defs) | target_loads | _load_names(stmt.value)) | escaped_names
            elif rhs_effect:
                expr_stmt = ast.copy_location(ast.Expr(value=copy.deepcopy(stmt.value)), stmt)
                kept_rev.append(expr_stmt)
                live = (live | target_loads | _load_names(stmt.value)) | escaped_names
            continue

        if isinstance(stmt, ast.AnnAssign):
            p_d, m_b, t_l, _ = _target_analysis(stmt.target)
            if stmt.value is None:
                continue
            rhs_effect = _expr_may_raise_or_mutate(stmt.value, shadowed_names)
            container_live = bool(m_b & (live | param_names | escaped_names))
            defs_live = bool(p_d & (live | escaped_names))
            if defs_live or container_live:
                assign_node = ast.copy_location(
                    ast.Assign(
                        targets=[copy.deepcopy(stmt.target)],
                        value=copy.deepcopy(stmt.value),
                    ),
                    stmt,
                )
                kept_rev.append(assign_node)
                live = ((live - p_d) | t_l | _load_names(stmt.value)) | escaped_names
            elif rhs_effect:
                expr_stmt = ast.copy_location(ast.Expr(value=copy.deepcopy(stmt.value)), stmt)
                kept_rev.append(expr_stmt)
                live = (live | t_l | _load_names(stmt.value)) | escaped_names
            continue

        if isinstance(stmt, ast.AugAssign):
            if _is_identity_augassign(stmt, shadowed_names, clone_canonical):
                continue
            p_d, m_b, t_l, _ = _target_analysis(stmt.target)
            rhs_effect = _expr_may_raise_or_mutate(stmt.value, shadowed_names)
            container_live = bool(m_b & (live | param_names | escaped_names))
            defs_live = bool(p_d & (live | escaped_names))
            if defs_live or container_live:
                kept_rev.append(copy.deepcopy(stmt))
                live = (live | p_d | m_b | t_l | _load_names(stmt.value)) | escaped_names
            elif rhs_effect:
                expr_stmt = ast.copy_location(ast.Expr(value=copy.deepcopy(stmt.value)), stmt)
                kept_rev.append(expr_stmt)
                live = (live | t_l | _load_names(stmt.value)) | escaped_names
            continue

        if isinstance(stmt, ast.If):
            pruned_body, live_body = _slice_block(
                stmt.body,
                live,
                param_names,
                escaped_names,
                shadowed_names,
                clone_canonical,
                in_live_loop=in_live_loop,
                loop_break_live=loop_break_live,
                loop_continue_live=loop_continue_live,
            )
            pruned_orelse, live_orelse = _slice_block(
                stmt.orelse,
                live,
                param_names,
                escaped_names,
                shadowed_names,
                clone_canonical,
                in_live_loop=in_live_loop,
                loop_break_live=loop_break_live,
                loop_continue_live=loop_continue_live,
            )
            test_effect = _expr_may_raise_or_mutate(stmt.test, shadowed_names)
            if not pruned_body and not pruned_orelse:
                if test_effect:
                    kept_rev.append(
                        ast.copy_location(ast.Expr(value=copy.deepcopy(stmt.test)), stmt)
                    )
                    live = (live | _load_names(stmt.test)) | escaped_names
                continue
            new_if = copy.deepcopy(stmt)
            new_if.body = pruned_body if pruned_body else [ast.Pass()]
            new_if.orelse = pruned_orelse
            kept_rev.append(new_if)
            branch_live = (live_body if stmt.body else live) | (
                live_orelse if stmt.orelse else live
            )
            live = (branch_live | _load_names(stmt.test)) | escaped_names
            continue

        if isinstance(stmt, ast.For):
            pruned_orelse, exit_live = _slice_block(
                stmt.orelse,
                live,
                param_names,
                escaped_names,
                shadowed_names,
                clone_canonical,
                in_live_loop=in_live_loop,
                loop_break_live=loop_break_live,
                loop_continue_live=loop_continue_live,
            )
            t_defs, t_mut, t_loads, _ = _target_analysis(stmt.target)
            iter_effect = _expr_may_raise_or_mutate(stmt.iter, shadowed_names)
            target_mut_live = bool(t_mut & (exit_live | param_names | escaped_names))

            loop_end_live: Set[str] = set(exit_live)
            pruned_body: List[ast.stmt] = []
            body_in: Set[str] = set()
            while True:
                pruned_body, body_in = _slice_block(
                    stmt.body,
                    loop_end_live,
                    param_names,
                    escaped_names,
                    shadowed_names,
                    clone_canonical,
                    in_live_loop=True,
                    loop_break_live=live,
                    loop_continue_live=loop_end_live,
                )
                iter_step_live = ((body_in - t_defs) | t_loads | t_mut) | escaped_names
                next_end_live = exit_live | iter_step_live
                if next_end_live == loop_end_live:
                    break
                loop_end_live = next_end_live

            probe_body, _ = _slice_block(
                stmt.body,
                exit_live,
                param_names,
                escaped_names,
                shadowed_names,
                clone_canonical,
                in_live_loop=False,
            )
            has_effect = (
                _block_has_real_effect(probe_body)
                or bool(pruned_orelse)
                or iter_effect
                or target_mut_live
            )
            if not has_effect:
                continue

            new_for = copy.deepcopy(stmt)
            new_for.body = pruned_body if pruned_body else [ast.Pass()]
            new_for.orelse = pruned_orelse
            kept_rev.append(new_for)
            live = (
                exit_live
                | ((body_in - t_defs) | t_loads | t_mut)
                | _load_names(stmt.iter)
                | escaped_names
            )
            continue

        if isinstance(stmt, ast.While):
            pruned_orelse, exit_live = _slice_block(
                stmt.orelse,
                live,
                param_names,
                escaped_names,
                shadowed_names,
                clone_canonical,
                in_live_loop=in_live_loop,
                loop_break_live=loop_break_live,
                loop_continue_live=loop_continue_live,
            )
            test_effect = _expr_may_raise_or_mutate(stmt.test, shadowed_names)
            probe_body, _ = _slice_block(
                stmt.body,
                exit_live,
                param_names,
                escaped_names,
                shadowed_names,
                clone_canonical,
                in_live_loop=False,
            )
            if not (_block_has_real_effect(probe_body) or bool(pruned_orelse) or test_effect):
                continue
            test_loads = _load_names(stmt.test)
            loop_end_live = set(exit_live) | test_loads
            pruned_body = []
            body_in = set()
            while True:
                pruned_body, body_in = _slice_block(
                    stmt.body,
                    loop_end_live,
                    param_names,
                    escaped_names,
                    shadowed_names,
                    clone_canonical,
                    in_live_loop=True,
                    loop_break_live=live,
                    loop_continue_live=loop_end_live,
                )
                next_end_live = (exit_live | body_in | test_loads) | escaped_names
                if next_end_live == loop_end_live:
                    break
                loop_end_live = next_end_live
            new_while = copy.deepcopy(stmt)
            new_while.body = pruned_body if pruned_body else [ast.Pass()]
            new_while.orelse = pruned_orelse
            kept_rev.append(new_while)
            live = (exit_live | body_in | test_loads) | escaped_names
            continue

        kept_rev.append(copy.deepcopy(stmt))
        live = (live | _load_names(stmt)) | escaped_names

    kept_rev.reverse()
    return kept_rev, live


class _LocalAlphaRenamer(ast.NodeTransformer):
    """Deterministic local alpha-renamer (params -> p0, p1...; locals -> v0, v1...)."""

    def visit_FunctionDef(self, node: ast.FunctionDef) -> ast.AST:
        mapping: Dict[str, str] = {}
        all_args = (
            list(node.args.posonlyargs)
            + list(node.args.args)
            + ([node.args.vararg] if node.args.vararg else [])
            + list(node.args.kwonlyargs)
            + ([node.args.kwarg] if node.args.kwarg else [])
        )
        for idx, arg in enumerate(all_args):
            mapping[arg.arg] = f"p{idx}"
            arg.arg = mapping[arg.arg]
            arg.annotation = None
        node.returns = None
        node.name = "fn_canon"

        escaped: Set[str] = set()
        local_order: List[str] = []
        for sub in ast.walk(node):
            if isinstance(sub, (ast.Global, ast.Nonlocal)):
                escaped.update(sub.names)
        for sub in ast.walk(node):
            if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store):
                if sub.id not in mapping and sub.id not in escaped:
                    mapping[sub.id] = f"v{len(local_order)}"
                    local_order.append(sub.id)

        class _SubName(ast.NodeTransformer):
            def visit_Name(self, n: ast.Name) -> ast.AST:
                if n.id in mapping:
                    n.id = mapping[n.id]
                return n

        for i, stmt in enumerate(node.body):
            node.body[i] = _SubName().visit(stmt)
        return node


def backward_def_use_live_slice(
    source: str,
    *,
    alpha_rename: bool = True,
    clone_canonical: bool = True,
) -> str:
    """Canonicalize Python function/module source via backward fixed-point live slicing."""
    tree = ast.parse(source)
    if (
        tree.body
        and isinstance(tree.body[0], ast.Expr)
        and isinstance(tree.body[0].value, ast.Constant)
        and isinstance(tree.body[0].value.value, str)
    ):
        tree.body = tree.body[1:]

    for idx, node in enumerate(tree.body):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if (
                node.body
                and isinstance(node.body[0], ast.Expr)
                and isinstance(node.body[0].value, ast.Constant)
                and isinstance(node.body[0].value.value, str)
            ):
                node.body = node.body[1:]
            param_names = {
                a.arg
                for a in (
                    list(node.args.posonlyargs)
                    + list(node.args.args)
                    + ([node.args.vararg] if node.args.vararg else [])
                    + list(node.args.kwonlyargs)
                    + ([node.args.kwarg] if node.args.kwarg else [])
                )
            }
            node = _AlgebraicIdentityTransformer(clone_canonical=clone_canonical).visit(node)
            escaped, shadowed = _collect_scope_metadata(node.body, param_names)
            pruned, _ = _slice_block(
                node.body,
                set(),
                param_names,
                escaped,
                shadowed,
                clone_canonical,
            )
            node.body = pruned if pruned else [ast.Pass()]
            node = _AlgebraicIdentityTransformer(clone_canonical=clone_canonical).visit(node)
            if alpha_rename and isinstance(node, ast.FunctionDef):
                node = _LocalAlphaRenamer().visit(node)
            tree.body[idx] = node
        else:
            tree.body[idx] = _AlgebraicIdentityTransformer(
                clone_canonical=clone_canonical
            ).visit(node)

    ast.fix_missing_locations(tree)
    return ast.unparse(tree)


# ---------------------------------------------------------------------------
# 2. CE-KOL4-04: Polarity-Aware & IEEE-754 Constant-Safe AST Feature Kernel
# ---------------------------------------------------------------------------


def _qualified_ast_tag(node: ast.AST) -> str:
    base = type(node).__name__
    if isinstance(node, ast.BinOp):
        return f"BinOp:{type(node.op).__name__}"
    if isinstance(node, ast.AugAssign):
        return f"AugAssign:{type(node.op).__name__}"
    if isinstance(node, ast.UnaryOp):
        return f"UnaryOp:{type(node.op).__name__}"
    if isinstance(node, ast.BoolOp):
        return f"BoolOp:{type(node.op).__name__}"
    if isinstance(node, ast.Compare):
        ops_sig = ",".join(type(op).__name__ for op in node.ops)
        return f"Compare:{ops_sig}"
    if isinstance(node, ast.Call):
        if isinstance(node.func, ast.Name):
            return f"Call:fn:{node.func.id}"
        if isinstance(node.func, ast.Attribute):
            return f"Call:attr:{node.func.attr}"
        return "Call:dyn"
    if isinstance(node, ast.Subscript):
        return f"Subscript:{type(node.slice).__name__}"
    return base


def extract_polarity_ast_features(
    source: str,
    *,
    apply_live_slice: bool = True,
) -> Dict[str, float]:
    """Extract L2-normalized sublinear-TF rooted operator-path + polarity/constant features."""
    canon_src = (
        backward_def_use_live_slice(source, alpha_rename=True, clone_canonical=True)
        if apply_live_slice
        else source
    )
    tree = ast.parse(canon_src)
    raw_counts: Dict[str, int] = {}
    feat_weights: Dict[str, float] = {}

    def _bump(key: str, weight: float) -> None:
        raw_counts[key] = raw_counts.get(key, 0) + 1
        feat_weights[key] = weight

    def _walk(node: ast.AST, gp_tag: str, parent_tag: str) -> None:
        if isinstance(
            node,
            (
                ast.Load,
                ast.Store,
                ast.Del,
                ast.operator,
                ast.unaryop,
                ast.boolop,
                ast.cmpop,
            ),
        ):
            return
        raw_tag = type(node).__name__
        qtag = _qualified_ast_tag(node)
        is_boiler = raw_tag in _BOILERPLATE_AST_TAGS
        node_w = 0.05 if is_boiler else 2.2
        _bump(f"qnode:{qtag}", node_w)
        if not is_boiler:
            _bump(f"edge:{parent_tag}->{qtag}", 1.8)
            _bump(f"path2:{gp_tag}->{parent_tag}->{qtag}", 1.6)

        if isinstance(node, ast.Constant):
            ckey = canonical_constant_key(node.value)
            _bump(f"const:{ckey!r}", 3.0)
        elif isinstance(node, ast.Compare):
            ops_sig = ",".join(type(op).__name__ for op in node.ops)
            _bump(f"cmp_polarity:{ops_sig}", 3.2)
        elif isinstance(node, ast.UnaryOp):
            _bump(f"unary_polarity:{type(node.op).__name__}", 2.8)
        elif isinstance(node, ast.BoolOp):
            _bump(f"bool_polarity:{type(node.op).__name__}", 2.8)

        # Statement sequence transitions capture algorithmic loop/branch skeletons
        for field_name in ("body", "orelse"):
            seq = getattr(node, field_name, None)
            if isinstance(seq, list) and len(seq) >= 2:
                for idx in range(len(seq) - 1):
                    s_a = _qualified_ast_tag(seq[idx])
                    s_b = _qualified_ast_tag(seq[idx + 1])
                    _bump(f"stmt_seq:{qtag}:{field_name}:{s_a}->{s_b}", 1.7)

        for child in ast.iter_child_nodes(node):
            _walk(child, parent_tag, qtag)

    _walk(tree, "TOP", "ROOT")
    weighted: Dict[str, float] = {
        k: feat_weights[k] * (1.0 + math.log(float(cnt)))
        for k, cnt in raw_counts.items()
        if cnt > 0
    }
    norm = math.sqrt(sum(v * v for v in weighted.values()))
    if norm > 0.0:
        return {k: v / norm for k, v in weighted.items()}
    return weighted


def compute_ast_cosine_kernel(
    sources: Sequence[str],
    *,
    apply_live_slice: bool = True,
) -> List[List[float]]:
    """Compute PSD cosine similarity Gram matrix K in [0, 1]^{n x n} with K_ii = 1."""
    feats = [extract_polarity_ast_features(s, apply_live_slice=apply_live_slice) for s in sources]
    n = len(feats)
    mat = [[0.0] * n for _ in range(n)]
    for i in range(n):
        mat[i][i] = 1.0
        fi = feats[i]
        for j in range(i + 1, n):
            fj = feats[j]
            if len(fi) <= len(fj):
                dot = sum(v * fj.get(k, 0.0) for k, v in fi.items())
            else:
                dot = sum(v * fi.get(k, 0.0) for k, v in fj.items())
            val = max(0.0, min(1.0, dot))
            mat[i][j] = val
            mat[j][i] = val
    return mat


# ---------------------------------------------------------------------------
# 3. CE-KOL4-06 & Kural-SV: Symmetric Eigenvalues & Schur-Hadamard qVS
# ---------------------------------------------------------------------------


def _jacobi_symmetric_eigenvalues(
    mat: Sequence[Sequence[float]], max_sweeps: int = 80
) -> List[float]:
    """Pure-Python cyclic Jacobi symmetric eigenvalue solver fallback."""
    n = len(mat)
    if n == 0:
        return []
    if n == 1:
        return [float(mat[0][0])]
    a = [[float(mat[r][c]) for c in range(n)] for r in range(n)]
    for _ in range(max_sweeps):
        off_norm = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                off_norm += a[p][q] * a[p][q]
        if off_norm < 1e-28:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < 1e-16:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (
                    (1.0 / (tau + math.hypot(1.0, tau)))
                    if tau >= 0.0
                    else (-1.0 / (-tau + math.hypot(1.0, tau)))
                )
                c = 1.0 / math.hypot(1.0, t)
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
    return sorted((a[i][i] for i in range(n)), reverse=True)


def _symmetric_eigenvalues(
    mat: Sequence[Sequence[float]], force_pure_python: bool = False
) -> List[float]:
    n = len(mat)
    if n == 0:
        return []
    if _np is not None and not force_pure_python:
        arr = _np.asarray(mat, dtype=float)
        arr = 0.5 * (arr + arr.T)
        vals = _np.linalg.eigvalsh(arr)
        return [float(x) for x in vals[::-1]]
    return _jacobi_symmetric_eigenvalues(mat)


def vendi_score(
    kernel: Sequence[Sequence[float]],
    alpha: float = 1.0,
    *,
    force_pure_python: bool = False,
) -> float:
    """Standard Vendi score VS_alpha(K / n) on normalized trace-1 similarity matrix."""
    n = len(kernel)
    if n == 0:
        return 0.0
    tr = sum(float(kernel[i][i]) for i in range(n))
    if tr <= 0.0:
        return 0.0
    norm_k = [[float(kernel[i][j]) / tr for j in range(n)] for i in range(n)]
    if abs(alpha - 2.0) < 1e-12:
        frob_sq = sum(norm_k[i][j] * norm_k[i][j] for i in range(n) for j in range(n))
        return 1.0 / frob_sq if frob_sq > 0.0 else 0.0
    eigs = [
        max(0.0, lam)
        for lam in _symmetric_eigenvalues(norm_k, force_pure_python=force_pure_python)
    ]
    s_eigs = sum(eigs)
    if s_eigs <= 0.0:
        return 0.0
    probs = [lam / s_eigs for lam in eigs if lam > 1e-15]
    if abs(alpha - 1.0) < 1e-12:
        ent = -sum(p * math.log(p) for p in probs)
        return math.exp(ent)
    if math.isinf(alpha):
        return 1.0 / max(probs)
    power_sum = sum(p ** alpha for p in probs)
    return power_sum ** (1.0 / (1.0 - alpha))


def schur_quality_bonded_vendi(
    kernel: Sequence[Sequence[float]],
    qualities: Sequence[float],
    *,
    alpha: float = 1.0,
    power: int = 1,
    expectation_weighted: bool = False,
    hard_floor_tau: float = 0.0,
    force_pure_python: bool = False,
) -> float:
    """Kural-SV: Active-support PSD Schur-Hadamard quality-bonded Vendi score."""
    n = len(kernel)
    if n == 0 or len(qualities) != n:
        raise ValueError("kernel and qualities must be non-empty and match in length")
    if power not in (1, 2):
        raise ValueError("power must be 1 or 2")

    supp: List[int] = []
    q_eff: List[float] = []
    for i, q_raw in enumerate(qualities):
        q_val = float(q_raw)
        if q_val < 0.0 or math.isnan(q_val) or math.isinf(q_val):
            raise ValueError("qualities must be finite and non-negative")
        if q_val > hard_floor_tau:
            supp.append(i)
            q_eff.append(q_val)

    m = len(supp)
    if m == 0:
        return 0.0

    weights = [math.sqrt(q) if power == 1 else q for q in q_eff]
    diag_sum = sum(
        weights[a] * float(kernel[supp[a]][supp[a]]) * weights[a] for a in range(m)
    )
    if diag_sum <= 0.0:
        return 0.0

    w_mat = [
        [
            (weights[a] * float(kernel[supp[a]][supp[b]]) * weights[b]) / diag_sum
            for b in range(m)
        ]
        for a in range(m)
    ]

    if abs(alpha - 2.0) < 1e-12:
        frob_sq = sum(w_mat[a][b] * w_mat[a][b] for a in range(m) for b in range(m))
        vs_val = 1.0 / frob_sq if frob_sq > 0.0 else 0.0
    else:
        eigs = [
            max(0.0, lam)
            for lam in _symmetric_eigenvalues(w_mat, force_pure_python=force_pure_python)
        ]
        s_eigs = sum(eigs)
        if s_eigs <= 0.0:
            return 0.0
        probs = [lam / s_eigs for lam in eigs if lam > 1e-15]
        if abs(alpha - 1.0) < 1e-12:
            vs_val = math.exp(-sum(p * math.log(p) for p in probs))
        elif math.isinf(alpha):
            vs_val = 1.0 / max(probs)
        else:
            vs_val = sum(p ** alpha for p in probs) ** (1.0 / (1.0 - alpha))

    if expectation_weighted:
        ew_q = sum(w_mat[a][a] * q_eff[a] for a in range(m))
        return ew_q * vs_val
    return vs_val


# ---------------------------------------------------------------------------
# 4. Pure-AST co_names == () 6-Ring Supermodular Readiness Gate
# ---------------------------------------------------------------------------


def evaluate_exgym_k4_liveslice_schur_6ring_gate_bps(
    r0: int,
    r1: int,
    r2: int,
    r3: int,
    r4: int,
    r5: int,
) -> int:
    """Pure-AST zero-global (co_names == ()), zero-call, zero-loop 6-ring gate."""
    try:
        b0 = (r0 << 0) == r0 and r0 is not True and r0 is not False
        b1 = (r1 << 0) == r1 and r1 is not True and r1 is not False
        b2 = (r2 << 0) == r2 and r2 is not True and r2 is not False
        b3 = (r3 << 0) == r3 and r3 is not True and r3 is not False
        b4 = (r4 << 0) == r4 and r4 is not True and r4 is not False
        b5 = (r5 << 0) == r5 and r5 is not True and r5 is not False
    except:
        return -31000

    if not (b0 and b1 and b2 and b3 and b4 and b5):
        return -31000

    if r0 < 0 or r0 > 100 or r1 < 0 or r1 > 100 or r2 < 0 or r2 > 100:
        return -29000
    if r3 < 0 or r3 > 100 or r4 < 0 or r4 > 100 or r5 < 0 or r5 > 100:
        return -29000

    if r0 < 60 or r1 < 60 or r2 < 60 or r3 < 60 or r4 < 60 or r5 < 60:
        return -26000

    d0 = r0 - 60
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60

    linear_bps = 250 * (d0 + d1 + d2 + d3 + d4 + d5)
    cyclic_pair_bps = 2 * (
        d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0
    )
    return 40800 + linear_bps + cyclic_pair_bps


def run_v36_self_audit() -> Dict[str, Any]:
    """Deterministic self-audit summary for CLI and CI verification."""
    clones = [
        "def f1(x):\n    return x + 1\n",
        "def f2(a):\n    _d = 0\n    _d += 1\n    1 - 2\n    return (a + 0) + 1\n",
        "def f3(z):\n    dead_ann: int = 99\n    for _i in range(7):\n        dead_ann += 2\n    return 1 * (z + 1)\n",
        "def f4(val):\n    if val > 0:\n        _tmp = val * 3\n    else:\n        _tmp = 4\n    1 < 2\n    return (val - 0) + (1 ** 1)\n",
        "def f5(n):\n    n += 0\n    n *= 1\n    return ((n * 1) + 1) + 0\n",
        "def f6(q):\n    '''doc noise'''\n    pass\n    _w = [1, 2, 3]\n    return 0 + (q + 1)\n",
    ]
    algos = [
        "def bsearch(arr, target):\n    lo, hi = 0, len(arr) - 1\n    while lo <= hi:\n        mid = (lo + hi) // 2\n        if arr[mid] == target:\n            return mid\n        elif arr[mid] < target:\n            lo = mid + 1\n        else:\n            hi = mid - 1\n    return -1\n",
        "def gcd_iter(a, b):\n    while b != 0:\n        a, b = b, a % b\n    return a\n",
        "def max_window(xs, k):\n    cur = sum(xs[:k])\n    best = cur\n    for i in range(k, len(xs)):\n        cur += xs[i] - xs[i - k]\n        if cur > best:\n            best = cur\n    return best\n",
        "def rob_dp(nums):\n    prev2, prev1 = 0, 0\n    for v in nums:\n        nxt = prev1 if prev1 > prev2 + v else prev2 + v\n        prev2, prev1 = prev1, nxt\n    return prev1\n",
        "def bfs_reach(adj, start):\n    seen = {start}\n    q = [start]\n    idx = 0\n    while idx < len(q):\n        u = q[idx]\n        idx += 1\n        for w in adj.get(u, ()):\n            if w not in seen:\n                seen.add(w)\n                q.append(w)\n    return len(seen)\n",
        "def horner(coeffs, x):\n    acc = 0\n    for c in coeffs:\n        acc = acc * x + c\n    return acc\n",
    ]
    raw_clone_vs1 = vendi_score(compute_ast_cosine_kernel(clones, apply_live_slice=False), 1.0)
    sliced_clone_vs1 = vendi_score(compute_ast_cosine_kernel(clones, apply_live_slice=True), 1.0)
    diverse_k = compute_ast_cosine_kernel(algos, apply_live_slice=True)
    diverse_vs1 = vendi_score(diverse_k, 1.0, force_pure_python=False)
    diverse_vs1_jacobi = vendi_score(diverse_k, 1.0, force_pure_python=True)
    diverse_qvs2_schur = schur_quality_bonded_vendi(
        diverse_k, [1.0] * 6, alpha=2.0, power=2, expectation_weighted=True
    )
    gate_fn = evaluate_exgym_k4_liveslice_schur_6ring_gate_bps
    return {
        "operator_id": OPERATOR_ID_V36,
        "co_names_empty": gate_fn.__code__.co_names == (),
        "raw_clone_vs1": round(raw_clone_vs1, 6),
        "sliced_clone_vs1": round(sliced_clone_vs1, 12),
        "diverse_6algo_vs1": round(diverse_vs1, 6),
        "diverse_6algo_vs1_jacobi_diff": abs(diverse_vs1 - diverse_vs1_jacobi),
        "diverse_6algo_qvs2_schur": round(diverse_qvs2_schur, 6),
        "gate_floor_60_bps": gate_fn(60, 60, 60, 60, 60, 60),
        "gate_ceil_100_bps": gate_fn(100, 100, 100, 100, 100, 100),
    }


if __name__ == "__main__":
    print(json.dumps(run_v36_self_audit(), indent=2, sort_keys=True))
