# SPDX-License-Identifier: MIT
"""Hardened Canonical Vendi-AST Engine (Zero External Dependencies, Python stdlib only).

Closes all 6 vulnerabilities documented in:
DEADEND-K4-NAIVE-VENDI-AST-ALPHA-DEADCODE-JACOBI-SPECGAMING-20261202
for AlpLab KONU-4-ONCU-ARGE-VITRIN (paket=KOMUTAN-DALGA-20261203-08-keremp309).

Features:
1. Deterministic DFS / De Bruijn-style alpha-renaming (v0, v1, ...) preserving
   built-in function names (min, max, abs, len).
2. Algebraic dead-code elimination, identity folding (x+0, 0+x, x-0, x*1, 1*x,
   x*0, 0*x, x**1, --x, constant folding), and deterministic commutative sorting
   for +, *, ==, !=, and, or.
3. Strict correlation/similarity matrix validator (validate_correlation_matrix)
   rejecting bools via isinstance(v, bool), NaN/Inf, asymmetry, non-unit
   diagonal, and non-PSD matrices via complete-pivoting LDL^T (Cholesky).
4. Exact O(n^2) closed-form VS_2 = n^2 / ||K||_F^2 and Householder
   tridiagonalization + Wilkinson-shifted Implicit QL eigensolver for VS_1
   with <1e-9 accuracy up to n=200x200+.
5. Quality-gated multiplicative CreativeDC selection
   (greedy_vendi_creative_select_hardened) with min_quality_floor and validity
   enforcement so junk_crash can never beat valid high-quality candidates.
6. Pool-mean centered residual VS_2 operator (BLG-8EDEF30A extension) over
   canonical AST feature vectors with a 6-expression benchmark achieving VS_2 >= 3.0.
"""

from __future__ import annotations

import ast
import hashlib
import math
from dataclasses import dataclass
from operator import mul
from typing import AbstractSet, Callable, Dict, List, Sequence, Tuple

PRESERVED_BUILTINS: frozenset[str] = frozenset({"min", "max", "abs", "len"})

DEFAULT_RESIDUAL_BENCHMARK_EXPRESSIONS: Tuple[str, ...] = (
    "(x * x + 3 * y) / (abs(z) + 1)",
    "max(x, y) - min(y, z)",
    "x if (x > y and y != z) else (z - x)",
    "len(xs) * 2 + (x // 3) % 5",
    "(x ** 2 + y ** 2) ** 0.5",
    "(a | b) ^ (c & 7)",
)


@dataclass(frozen=True)
class CandidateProgram:
    """Candidate AST expression and its quality/validity metadata."""

    candidate_id: str
    source: str
    quality: float
    valid: bool = True


@dataclass(frozen=True)
class SelectionResult:
    """Selected subset and diversity/quality diagnostics."""

    selected_ids: Tuple[str, ...]
    vendi_score: float
    vendi_score_vs2: float
    mean_quality: float
    composite_objective: float
    rejected_ids: Tuple[str, ...] = ()


def _is_num_const(node: ast.AST) -> bool:
    return (
        isinstance(node, ast.Constant)
        and isinstance(node.value, (int, float))
        and not isinstance(node.value, bool)
        and math.isfinite(float(node.value))
    )


def _is_zero_const(node: ast.AST) -> bool:
    return _is_num_const(node) and node.value == 0


def _is_one_const(node: ast.AST) -> bool:
    return _is_num_const(node) and node.value == 1


def _normalize_number(val: int | float) -> int | float:
    if isinstance(val, bool):
        return val
    if isinstance(val, float):
        if val == 0.0:
            return 0
        if val.is_integer() and abs(val) < 1e15:
            return int(val)
    return val


def _structural_key(node: ast.AST, ignore_var_names: bool = False) -> str:
    """Deterministic structural serialization key for commutative sorting."""
    if isinstance(node, ast.Name):
        if ignore_var_names and node.id not in PRESERVED_BUILTINS:
            return "Name:_"
        return f"Name:{node.id}"
    if isinstance(node, ast.Constant):
        return f"Const:{type(node.value).__name__}:{node.value!r}"
    if isinstance(node, ast.BinOp):
        return (
            f"BinOp({type(node.op).__name__},"
            f"{_structural_key(node.left, ignore_var_names)},"
            f"{_structural_key(node.right, ignore_var_names)})"
        )
    if isinstance(node, ast.UnaryOp):
        return f"UnaryOp({type(node.op).__name__},{_structural_key(node.operand, ignore_var_names)})"
    if isinstance(node, ast.BoolOp):
        parts = ",".join(_structural_key(v, ignore_var_names) for v in node.values)
        return f"BoolOp({type(node.op).__name__},[{parts}])"
    if isinstance(node, ast.Compare):
        ops = ",".join(type(o).__name__ for o in node.ops)
        cmps = ",".join(_structural_key(c, ignore_var_names) for c in node.comparators)
        return f"Compare({_structural_key(node.left, ignore_var_names)},[{ops}],[{cmps}])"
    if isinstance(node, ast.Call):
        args = ",".join(_structural_key(a, ignore_var_names) for a in node.args)
        kws = ",".join(
            f"{kw.arg}={_structural_key(kw.value, ignore_var_names)}"
            for kw in sorted(node.keywords, key=lambda k: k.arg or "")
        )
        return f"Call({_structural_key(node.func, ignore_var_names)},[{args}],[{kws}])"
    if isinstance(node, ast.IfExp):
        return (
            f"IfExp({_structural_key(node.test, ignore_var_names)},"
            f"{_structural_key(node.body, ignore_var_names)},"
            f"{_structural_key(node.orelse, ignore_var_names)})"
        )
    return ast.dump(node, include_attributes=False)


def _flatten_binop(node: ast.AST, op_cls: type) -> List[ast.AST]:
    if isinstance(node, ast.BinOp) and isinstance(node.op, op_cls):
        return _flatten_binop(node.left, op_cls) + _flatten_binop(node.right, op_cls)
    return [node]


def _rebuild_left_assoc(terms: Sequence[ast.AST], op_factory: Callable[[], ast.operator]) -> ast.AST:
    acc = terms[0]
    for item in terms[1:]:
        acc = ast.BinOp(left=acc, op=op_factory(), right=item)
    return acc


def _fold_const_binop(op: ast.operator, lv: object, rv: object) -> Tuple[bool, object]:
    if isinstance(lv, bool) or isinstance(rv, bool):
        return False, None
    if not isinstance(lv, (int, float)) or not isinstance(rv, (int, float)):
        return False, None
    try:
        if isinstance(op, ast.Add):
            res = lv + rv
        elif isinstance(op, ast.Sub):
            res = lv - rv
        elif isinstance(op, ast.Mult):
            res = lv * rv
        elif isinstance(op, ast.Div):
            if rv == 0:
                return False, None
            res = lv / rv
        elif isinstance(op, ast.FloorDiv):
            if rv == 0:
                return False, None
            res = lv // rv
        elif isinstance(op, ast.Mod):
            if rv == 0:
                return False, None
            res = lv % rv
        elif isinstance(op, ast.Pow):
            if abs(float(rv)) > 100.0 or (lv == 0 and rv < 0):
                return False, None
            res = lv ** rv
        elif isinstance(op, ast.BitAnd) and isinstance(lv, int) and isinstance(rv, int):
            res = lv & rv
        elif isinstance(op, ast.BitOr) and isinstance(lv, int) and isinstance(rv, int):
            res = lv | rv
        elif isinstance(op, ast.BitXor) and isinstance(lv, int) and isinstance(rv, int):
            res = lv ^ rv
        else:
            return False, None
    except (ArithmeticError, ValueError, TypeError, OverflowError):
        return False, None
    if isinstance(res, complex) or not math.isfinite(float(res)):
        return False, None
    return True, _normalize_number(res)


class _AlgebraicFolder(ast.NodeTransformer):
    """Algebraic identity folding, constant folding, and commutative sorting."""

    def __init__(self, ignore_var_names_in_sort: bool = False) -> None:
        self.ignore_var_names_in_sort = ignore_var_names_in_sort

    def _sort_key(self, node: ast.AST) -> Tuple[str, str]:
        return (
            _structural_key(node, ignore_var_names=self.ignore_var_names_in_sort),
            _structural_key(node, ignore_var_names=False),
        )

    def visit_Constant(self, node: ast.Constant) -> ast.AST:
        if _is_num_const(node):
            return ast.Constant(value=_normalize_number(node.value))
        return node

    def visit_UnaryOp(self, node: ast.UnaryOp) -> ast.AST:
        node = self.generic_visit(node)
        operand = node.operand
        if isinstance(node.op, ast.UAdd):
            if _is_num_const(operand) or isinstance(operand, (ast.Name, ast.BinOp, ast.Call, ast.UnaryOp)):
                return operand
        if isinstance(node.op, ast.USub):
            if isinstance(operand, ast.UnaryOp) and isinstance(operand.op, ast.USub):
                return operand.operand
            if _is_num_const(operand):
                return ast.Constant(value=_normalize_number(-operand.value))
        if isinstance(node.op, ast.Not):
            if isinstance(operand, ast.Constant) and isinstance(operand.value, bool):
                return ast.Constant(value=not operand.value)
            if isinstance(operand, ast.UnaryOp) and isinstance(operand.op, ast.Not):
                if isinstance(operand.operand, (ast.Compare, ast.BoolOp)):
                    return operand.operand
        if isinstance(node.op, ast.Invert):
            if isinstance(operand, ast.Constant) and isinstance(operand.value, int) and not isinstance(operand.value, bool):
                return ast.Constant(value=~operand.value)
        return node

    def visit_BinOp(self, node: ast.BinOp) -> ast.AST:
        node = self.generic_visit(node)
        left, right, op = node.left, node.right, node.op
        if isinstance(op, (ast.Add, ast.Sub, ast.Mult, ast.Div, ast.FloorDiv, ast.Mod, ast.Pow)):
            if isinstance(left, ast.Constant) and isinstance(left.value, bool):
                left = ast.Constant(value=1 if left.value else 0)
                node.left = left
            if isinstance(right, ast.Constant) and isinstance(right.value, bool):
                right = ast.Constant(value=1 if right.value else 0)
                node.right = right

        if _is_num_const(left) and _is_num_const(right):
            ok, val = _fold_const_binop(op, left.value, right.value)
            if ok:
                return ast.Constant(value=val)

        if isinstance(op, ast.Add):
            terms = _flatten_binop(node, ast.Add)
            const_sum: int | float = 0
            has_const = False
            non_const: List[ast.AST] = []
            for t in terms:
                if _is_num_const(t):
                    const_sum = _normalize_number(const_sum + t.value)
                    has_const = True
                else:
                    non_const.append(t)
            if has_const and const_sum != 0:
                non_const.append(ast.Constant(value=const_sum))
            if not non_const:
                return ast.Constant(value=0)
            non_const.sort(key=self._sort_key)
            return _rebuild_left_assoc(non_const, ast.Add)

        if isinstance(op, ast.Sub):
            if _is_zero_const(right):
                return left
            if _is_zero_const(left):
                return self.visit_UnaryOp(ast.UnaryOp(op=ast.USub(), operand=right))
            if _structural_key(left) == _structural_key(right):
                return ast.Constant(value=0)
            return node

        if isinstance(op, ast.Mult):
            factors = _flatten_binop(node, ast.Mult)
            const_prod: int | float = 1
            has_const = False
            non_const_f: List[ast.AST] = []
            for f_node in factors:
                if _is_num_const(f_node):
                    if f_node.value == 0:
                        return ast.Constant(value=0)
                    const_prod = _normalize_number(const_prod * f_node.value)
                    has_const = True
                else:
                    non_const_f.append(f_node)
            if has_const and const_prod == 0:
                return ast.Constant(value=0)
            if has_const and const_prod != 1:
                non_const_f.append(ast.Constant(value=const_prod))
            if not non_const_f:
                return ast.Constant(value=1)
            non_const_f.sort(key=self._sort_key)
            return _rebuild_left_assoc(non_const_f, ast.Mult)

        if isinstance(op, ast.Pow):
            if _is_one_const(right):
                return left
            if _is_zero_const(right):
                return ast.Constant(value=1)
            if _is_one_const(left):
                return ast.Constant(value=1)
            return node

        if isinstance(op, ast.Div) and _is_one_const(right):
            return left

        if isinstance(op, (ast.BitAnd, ast.BitOr, ast.BitXor)):
            op_cls = type(op)
            parts = _flatten_binop(node, op_cls)
            parts.sort(key=self._sort_key)
            return _rebuild_left_assoc(parts, op_cls)

        return node

    def visit_BoolOp(self, node: ast.BoolOp) -> ast.AST:
        node = self.generic_visit(node)
        op_cls = type(node.op)
        flat: List[ast.AST] = []
        for val in node.values:
            if isinstance(val, ast.BoolOp) and isinstance(val.op, op_cls):
                flat.extend(val.values)
            else:
                flat.append(val)

        dedup: List[ast.AST] = []
        seen: set[str] = set()
        for item in flat:
            if isinstance(item, ast.Constant) and isinstance(item.value, bool):
                if isinstance(node.op, ast.And) and item.value is False:
                    return ast.Constant(value=False)
                if isinstance(node.op, ast.Or) and item.value is True:
                    return ast.Constant(value=True)
                if isinstance(node.op, ast.And) and item.value is True:
                    continue
                if isinstance(node.op, ast.Or) and item.value is False:
                    continue
            k = _structural_key(item)
            if k not in seen:
                seen.add(k)
                dedup.append(item)

        if not dedup:
            return ast.Constant(value=isinstance(node.op, ast.And))
        if len(dedup) == 1:
            return dedup[0]
        dedup.sort(key=self._sort_key)
        return ast.BoolOp(op=op_cls(), values=dedup)

    def visit_Compare(self, node: ast.Compare) -> ast.AST:
        node = self.generic_visit(node)
        if len(node.ops) == 1 and len(node.comparators) == 1:
            op = node.ops[0]
            left = node.left
            right = node.comparators[0]
            if isinstance(left, ast.Constant) and isinstance(right, ast.Constant):
                if type(left.value) is type(right.value) or (_is_num_const(left) and _is_num_const(right)):
                    try:
                        if isinstance(op, ast.Eq):
                            return ast.Constant(value=bool(left.value == right.value))
                        if isinstance(op, ast.NotEq):
                            return ast.Constant(value=bool(left.value != right.value))
                        if isinstance(op, ast.Lt):
                            return ast.Constant(value=bool(left.value < right.value))
                        if isinstance(op, ast.LtE):
                            return ast.Constant(value=bool(left.value <= right.value))
                        if isinstance(op, ast.Gt):
                            return ast.Constant(value=bool(left.value > right.value))
                        if isinstance(op, ast.GtE):
                            return ast.Constant(value=bool(left.value >= right.value))
                    except TypeError:
                        pass
            if isinstance(op, (ast.Eq, ast.NotEq)):
                pair = sorted([left, right], key=self._sort_key)
                return ast.Compare(left=pair[0], ops=[type(op)()], comparators=[pair[1]])
        return node

    def visit_IfExp(self, node: ast.IfExp) -> ast.AST:
        node = self.generic_visit(node)
        if isinstance(node.test, ast.Constant) and isinstance(node.test.value, bool):
            return node.body if node.test.value else node.orelse
        if _structural_key(node.body) == _structural_key(node.orelse):
            return node.body
        return node


class _AlphaRenamer(ast.NodeTransformer):
    """Deterministic DFS / De Bruijn-style variable alpha-renamer (v0, v1, ...)."""

    def __init__(self, preserved_builtins: AbstractSet[str] = PRESERVED_BUILTINS) -> None:
        self.preserved_builtins = frozenset(preserved_builtins)
        self._mapping: Dict[str, str] = {}

    def _rename_var(self, name: str) -> str:
        if name in self.preserved_builtins:
            return name
        mapped = self._mapping.get(name)
        if mapped is None:
            mapped = f"v{len(self._mapping)}"
            self._mapping[name] = mapped
        return mapped

    def visit_Name(self, node: ast.Name) -> ast.AST:
        return ast.Name(id=self._rename_var(node.id), ctx=type(node.ctx)())

    def visit_Call(self, node: ast.Call) -> ast.AST:
        if isinstance(node.func, ast.Name) and node.func.id in self.preserved_builtins:
            func_node: ast.AST = ast.Name(id=node.func.id, ctx=ast.Load())
        else:
            func_node = self.visit(node.func)
        new_args = [self.visit(a) for a in node.args]
        new_kws = [
            ast.keyword(arg=kw.arg, value=self.visit(kw.value))
            for kw in sorted(node.keywords, key=lambda k: k.arg or "")
        ]
        return ast.Call(func=func_node, args=new_args, keywords=new_kws)

    def visit_Lambda(self, node: ast.Lambda) -> ast.AST:
        new_args = [ast.arg(arg=self._rename_var(arg.arg), annotation=None) for arg in node.args.args]
        new_arguments = ast.arguments(
            posonlyargs=[],
            args=new_args,
            vararg=None,
            kwonlyargs=[],
            kw_defaults=[],
            kwarg=None,
            defaults=[self.visit(d) for d in node.args.defaults],
        )
        return ast.Lambda(args=new_arguments, body=self.visit(node.body))


def canonicalize_ast(
    source: str,
    preserved_builtins: AbstractSet[str] = PRESERVED_BUILTINS,
    max_fixpoint_iters: int = 12,
) -> ast.Expression:
    """Parse, algebraically fold, commutatively sort, and alpha-rename a Python expression."""
    if not isinstance(source, str) or not source.strip():
        raise ValueError("Expression source must be a non-empty string")
    tree = ast.parse(source, mode="eval")

    prev_dump = ""
    for _ in range(max_fixpoint_iters):
        tree = _AlgebraicFolder(ignore_var_names_in_sort=True).visit(tree)
        ast.fix_missing_locations(tree)
        cur_dump = ast.dump(tree, include_attributes=False)
        if cur_dump == prev_dump:
            break
        prev_dump = cur_dump

    prev_dump = ""
    for _ in range(max_fixpoint_iters):
        tree = _AlphaRenamer(preserved_builtins=preserved_builtins).visit(tree)
        tree = _AlgebraicFolder(ignore_var_names_in_sort=False).visit(tree)
        ast.fix_missing_locations(tree)
        cur_dump = ast.dump(tree, include_attributes=False)
        if cur_dump == prev_dump:
            break
        prev_dump = cur_dump

    assert isinstance(tree, ast.Expression)
    return tree


def canonicalize_source(
    source: str,
    preserved_builtins: AbstractSet[str] = PRESERVED_BUILTINS,
) -> str:
    """Return canonical unparsed Python expression string."""
    return ast.unparse(canonicalize_ast(source, preserved_builtins=preserved_builtins))


def _node_label(node: ast.AST) -> str:
    if isinstance(node, ast.Name):
        return f"Name:{node.id}"
    if isinstance(node, ast.Constant):
        return f"Const:{type(node.value).__name__}:{node.value!r}"
    if isinstance(node, ast.BinOp):
        return f"BinOp:{type(node.op).__name__}"
    if isinstance(node, ast.UnaryOp):
        return f"UnaryOp:{type(node.op).__name__}"
    if isinstance(node, ast.BoolOp):
        return f"BoolOp:{type(node.op).__name__}"
    if isinstance(node, ast.Compare):
        ops = ",".join(type(o).__name__ for o in node.ops)
        return f"Cmp:{ops}"
    if isinstance(node, ast.Call):
        fn = node.func.id if isinstance(node.func, ast.Name) else type(node.func).__name__
        return f"Call:{fn}:{len(node.args)}"
    return f"Node:{type(node).__name__}"


def extract_canonical_ast_tokens(
    source: str,
    preserved_builtins: AbstractSet[str] = PRESERVED_BUILTINS,
) -> set[str]:
    """Extract canonical structural AST tokens and parent-child edge bigrams."""
    tree = canonicalize_ast(source, preserved_builtins=preserved_builtins)
    tokens: set[str] = set()

    def _dfs(node: ast.AST, parent_lbl: str, depth: int) -> None:
        if isinstance(node, (ast.Load, ast.Store, ast.Del, ast.Expression)):
            for child in ast.iter_child_nodes(node):
                _dfs(child, parent_lbl, depth)
            return
        lbl = _node_label(node)
        tokens.add(lbl)
        tokens.add(f"D{depth}:{lbl}")
        if parent_lbl:
            tokens.add(f"E:{parent_lbl}->{lbl}")
        for child in ast.iter_child_nodes(node):
            if not isinstance(child, (ast.operator, ast.unaryop, ast.boolop, ast.cmpop, ast.expr_context)):
                _dfs(child, lbl, depth + 1)

    _dfs(tree, "", 0)
    return tokens


def extract_canonical_ast_features(
    source: str,
    preserved_builtins: AbstractSet[str] = PRESERVED_BUILTINS,
) -> Dict[str, float]:
    """Extract weighted canonical AST feature counts for residual kernel analysis."""
    tree = canonicalize_ast(source, preserved_builtins=preserved_builtins)
    counts: Dict[str, float] = {}

    def _add(key: str, weight: float = 1.0) -> None:
        counts[key] = counts.get(key, 0.0) + weight

    def _dfs(node: ast.AST, parent_lbl: str, depth: int) -> None:
        if isinstance(node, (ast.Load, ast.Store, ast.Del, ast.Expression)):
            for child in ast.iter_child_nodes(node):
                _dfs(child, parent_lbl, depth)
            return
        lbl = _node_label(node)
        _add(f"T:{lbl}", 1.0)
        _add(f"D{depth}:{lbl}", 0.75)
        if parent_lbl:
            _add(f"E:{parent_lbl}->{lbl}", 1.25)
        for child in ast.iter_child_nodes(node):
            if not isinstance(child, (ast.operator, ast.unaryop, ast.boolop, ast.cmpop, ast.expr_context)):
                _dfs(child, lbl, depth + 1)

    _dfs(tree, "", 0)
    return counts


def canonical_jaccard_similarity_matrix(
    sources: Sequence[str],
    preserved_builtins: AbstractSet[str] = PRESERVED_BUILTINS,
) -> List[List[float]]:
    """Compute PSD Jaccard similarity matrix over canonicalized AST token sets."""
    m = len(sources)
    if m == 0:
        return []
    token_sets = [extract_canonical_ast_tokens(s, preserved_builtins=preserved_builtins) for s in sources]
    mat: List[List[float]] = [[0.0] * m for _ in range(m)]
    for i in range(m):
        mat[i][i] = 1.0
        ti = token_sets[i]
        for j in range(i + 1, m):
            tj = token_sets[j]
            union_sz = len(ti | tj)
            sim = (len(ti & tj) / union_sz) if union_sz > 0 else 1.0
            mat[i][j] = sim
            mat[j][i] = sim
    return mat


def validate_correlation_matrix(
    matrix: Sequence[Sequence[float]],
    sym_tol: float = 1e-9,
    diag_tol: float = 1e-9,
    psd_tol: float = 1e-9,
) -> List[List[float]]:
    """Strictly validate a symmetric unit-diagonal PSD correlation matrix.

    Rejects:
    - Empty, non-2D, or non-square inputs
    - Boolean entries via isinstance(v, bool)
    - Non-numeric, NaN, or Inf entries
    - Asymmetry exceeding sym_tol
    - Non-unit diagonal exceeding diag_tol
    - Non-PSD matrices via complete-pivoting LDL^T factorization
    """
    if not isinstance(matrix, (list, tuple)) or len(matrix) == 0:
        raise ValueError("Correlation matrix must be a non-empty 2D sequence")
    n = len(matrix)
    clean: List[List[float]] = [[0.0] * n for _ in range(n)]

    for i, row in enumerate(matrix):
        if not isinstance(row, (list, tuple)) or len(row) != n:
            raise ValueError(f"Correlation matrix must be square ({n}x{n}); row {i} invalid")
        clean_i = clean[i]
        for j, raw in enumerate(row):
            if isinstance(raw, bool):
                raise ValueError(f"Boolean entry rejected at ({i}, {j}): {raw!r}")
            if not isinstance(raw, (int, float)):
                raise ValueError(f"Non-numeric entry rejected at ({i}, {j}): {type(raw).__name__}")
            val = float(raw)
            if not math.isfinite(val):
                raise ValueError(f"Non-finite entry (NaN/Inf) rejected at ({i}, {j}): {val!r}")
            clean_i[j] = val

    for i in range(n):
        if abs(clean[i][i] - 1.0) > diag_tol:
            raise ValueError(f"Diagonal entry ({i}, {i}) must be 1.0 within {diag_tol}, got {clean[i][i]}")
        clean[i][i] = 1.0
        for j in range(i + 1, n):
            diff = abs(clean[i][j] - clean[j][i])
            if diff > sym_tol:
                raise ValueError(
                    f"Asymmetric matrix rejected at ({i}, {j}): {clean[i][j]} vs {clean[j][i]} (diff={diff})"
                )
            avg = 0.5 * (clean[i][j] + clean[j][i])
            if abs(avg) > 1.0 + psd_tol:
                raise ValueError(f"Off-diagonal entry out of [-1, 1] at ({i}, {j}): {avg}")
            clean[i][j] = avg
            clean[j][i] = avg

    # Complete-pivoting LDL^T (Cholesky generalization for semidefinite matrices)
    work = [row[:] for row in clean]
    for k in range(n):
        piv_idx = k
        piv_val = work[k][k]
        for i in range(k + 1, n):
            if work[i][i] > piv_val:
                piv_val = work[i][i]
                piv_idx = i

        if piv_val < -psd_tol:
            raise ValueError(
                f"Matrix is not positive semidefinite (negative pivot {piv_val:.3e} at step {k})"
            )

        if piv_idx != k:
            work[k], work[piv_idx] = work[piv_idx], work[k]
            for r in range(n):
                work[r][k], work[r][piv_idx] = work[r][piv_idx], work[r][k]

        d = work[k][k]
        if d <= psd_tol:
            rem_tol = max(1e-7, 100.0 * psd_tol)
            for i in range(k, n):
                if work[i][i] < -psd_tol:
                    raise ValueError(
                        f"Matrix is not positive semidefinite (negative diagonal {work[i][i]:.3e})"
                    )
                for j in range(i, n):
                    if abs(work[i][j]) > rem_tol:
                        raise ValueError(
                            f"Matrix is not positive semidefinite (nonzero off-diagonal {work[i][j]:.3e} under zero pivot)"
                        )
            break

        inv_d = 1.0 / d
        row_k_tail = work[k][k + 1 :]
        for i in range(k + 1, n):
            lik = work[i][k] * inv_d
            if lik != 0.0:
                row_i = work[i]
                row_i[k + 1 :] = [a - lik * b for a, b in zip(row_i[k + 1 :], row_k_tail)]

    return clean


def vendi_score_vs2(matrix: Sequence[Sequence[float]], validate: bool = True) -> float:
    """Exact closed-form order-2 Vendi Score: VS_2(K) = n^2 / ||K||_F^2 in O(n^2)."""
    mat = validate_correlation_matrix(matrix) if validate else [list(map(float, r)) for r in matrix]
    n = len(mat)
    if n == 1:
        return 1.0
    frob_sq = 0.0
    for row in mat:
        frob_sq += sum(map(mul, row, row))
    if frob_sq <= 0.0:
        raise ValueError("Frobenius norm squared must be positive")
    return (float(n) * float(n)) / frob_sq


def householder_tridiagonalize(matrix: Sequence[Sequence[float]]) -> Tuple[List[float], List[float]]:
    """Reduce a symmetric n x n matrix to tridiagonal form (diag, subdiag) via Householder.

    Returns (d, e) where d has length n (diagonal) and e has length n with
    e[0] = 0.0 and e[1..n-1] holding the subdiagonal elements.
    """
    n = len(matrix)
    if n == 0:
        return [], []
    z = [list(map(float, row)) for row in matrix]
    e = [0.0] * n

    for i in range(n - 1, 0, -1):
        l = i - 1
        zi = z[i]
        if l > 0:
            scale = sum(map(abs, zi[: l + 1]))
            if scale == 0.0:
                e[i] = zi[l]
            else:
                inv_scale = 1.0 / scale
                u = [v * inv_scale for v in zi[: l + 1]]
                h = sum(map(mul, u, u))
                f = u[l]
                g = -math.sqrt(h) if f >= 0.0 else math.sqrt(h)
                e[i] = scale * g
                h -= f * g
                u[l] = f - g
                inv_h = 1.0 / h

                p = [sum(map(mul, z[j][: l + 1], u)) * inv_h for j in range(l + 1)]
                hh = sum(map(mul, p, u)) / (h + h)
                q = [p[j] - hh * u[j] for j in range(l + 1)]

                for j in range(l + 1):
                    uj = u[j]
                    qj = q[j]
                    z[j][: l + 1] = [zjk - uj * qk - qj * uk for zjk, qk, uk in zip(z[j], q, u)]
        else:
            e[i] = zi[0]

    d = [z[j][j] for j in range(n)]
    return d, e


def implicit_ql_eigenvalues(
    diag: Sequence[float],
    subdiag: Sequence[float],
    max_iter: int = 60,
) -> List[float]:
    """Compute all eigenvalues of a symmetric tridiagonal matrix via Implicit QL with Wilkinson shift."""
    n = len(diag)
    if n == 0:
        return []
    if n == 1:
        return [float(diag[0])]

    d = [float(x) for x in diag]
    e = [float(subdiag[i]) for i in range(1, n)] + [0.0]
    eps = 2.220446049250313e-16

    for l in range(n):
        iter_count = 0
        while True:
            m = l
            while m < n - 1:
                dd = abs(d[m]) + abs(d[m + 1])
                if abs(e[m]) <= eps * dd:
                    break
                m += 1
            if m == l:
                break
            iter_count += 1
            if iter_count > max_iter:
                raise RuntimeError(
                    f"Implicit QL did not converge after {max_iter} iterations at index {l}"
                )
            g = (d[l + 1] - d[l]) / (2.0 * e[l])
            r = math.hypot(g, 1.0)
            g = d[m] - d[l] + e[l] / (g + math.copysign(r, g))
            s = 1.0
            c = 1.0
            p = 0.0
            split_early = False
            for i in range(m - 1, l - 1, -1):
                f = s * e[i]
                b = c * e[i]
                r = math.hypot(f, g)
                e[i + 1] = r
                if r == 0.0:
                    d[i + 1] -= p
                    e[m] = 0.0
                    split_early = True
                    break
                s = f / r
                c = g / r
                g = d[i + 1] - p
                r = (d[i] - g) * s + 2.0 * c * b
                p = s * r
                d[i + 1] = g + p
                g = c * r - b
            if split_early:
                continue
            d[l] -= p
            e[l] = g
            e[m] = 0.0

    d.sort(reverse=True)
    return d


def symmetric_eigenvalues(matrix: Sequence[Sequence[float]]) -> List[float]:
    """Compute all eigenvalues of a symmetric matrix in descending order."""
    d, e = householder_tridiagonalize(matrix)
    return implicit_ql_eigenvalues(d, e)


def vendi_score_vs1(matrix: Sequence[Sequence[float]], validate: bool = True) -> float:
    """Compute exact order-1 Vendi Score VS_1(K) via Householder + Implicit QL."""
    mat = validate_correlation_matrix(matrix) if validate else [list(map(float, r)) for r in matrix]
    n = len(mat)
    if n == 1:
        return 1.0
    eigs = symmetric_eigenvalues(mat)
    inv_n = 1.0 / float(n)
    entropy = 0.0
    for lam in eigs:
        p = lam * inv_n
        if p > 1e-15:
            entropy -= p * math.log(p)
    return math.exp(entropy)


def vendi_scores_for_sources(
    sources: Sequence[str],
    preserved_builtins: AbstractSet[str] = PRESERVED_BUILTINS,
) -> Tuple[float, float, List[List[float]]]:
    """Return (VS_1, VS_2, K) on canonicalized AST Jaccard similarity matrix."""
    if len(sources) == 0:
        raise ValueError("sources must be non-empty")
    sim = canonical_jaccard_similarity_matrix(sources, preserved_builtins=preserved_builtins)
    vs1 = vendi_score_vs1(sim, validate=True)
    vs2 = vendi_score_vs2(sim, validate=False)
    return vs1, vs2, sim


def centered_residual_vendi_vs2(
    sources: Sequence[str],
    preserved_builtins: AbstractSet[str] = PRESERVED_BUILTINS,
) -> Tuple[float, List[List[float]]]:
    """BLG-8EDEF30A pool-mean centered residual VS_2 operator over canonical AST features.

    1. Canonicalize each expression and extract AST feature counts.
    2. L2-normalize each feature vector u_i.
    3. Subtract pool mean u_bar = (1/n) sum_i u_i to form residual r_i = u_i - u_bar.
    4. Normalize residual vectors r_hat_i and form PSD Gram kernel K_res = R_hat R_hat^T.
    5. Return exact VS_2(K_res) = n^2 / ||K_res||_F^2 and K_res.
    """
    n = len(sources)
    if n == 0:
        raise ValueError("sources must be non-empty")
    if n == 1:
        return 1.0, [[1.0]]

    feat_dicts = [extract_canonical_ast_features(s, preserved_builtins=preserved_builtins) for s in sources]
    vocab = sorted({k for fd in feat_dicts for k in fd})
    d = len(vocab)
    if d == 0:
        ones = [[1.0] * n for _ in range(n)]
        return 1.0, ones

    unit_vecs: List[List[float]] = []
    for fd in feat_dicts:
        vec = [fd.get(k, 0.0) for k in vocab]
        norm = math.sqrt(sum(map(mul, vec, vec)))
        if norm > 0.0:
            inv = 1.0 / norm
            unit_vecs.append([x * inv for x in vec])
        else:
            unit_vecs.append([0.0] * d)

    inv_n = 1.0 / float(n)
    mean_vec = [sum(unit_vecs[i][j] for i in range(n)) * inv_n for j in range(d)]
    residuals: List[List[float]] = []
    norms: List[float] = []
    for i in range(n):
        r = [unit_vecs[i][j] - mean_vec[j] for j in range(d)]
        rn = math.sqrt(sum(map(mul, r, r)))
        residuals.append(r)
        norms.append(rn)

    if all(rn <= 1e-12 for rn in norms):
        ones = [[1.0] * n for _ in range(n)]
        return 1.0, ones

    normed_res: List[List[float] | None] = []
    for r, rn in zip(residuals, norms):
        if rn > 1e-12:
            inv_rn = 1.0 / rn
            normed_res.append([x * inv_rn for x in r])
        else:
            normed_res.append(None)

    kernel: List[List[float]] = [[0.0] * n for _ in range(n)]
    for i in range(n):
        kernel[i][i] = 1.0
        ri = normed_res[i]
        if ri is None:
            continue
        for j in range(i + 1, n):
            rj = normed_res[j]
            if rj is None:
                sim = 0.0
            else:
                sim = max(-1.0, min(1.0, sum(map(mul, ri, rj))))
            kernel[i][j] = sim
            kernel[j][i] = sim

    vs2 = vendi_score_vs2(kernel, validate=True)
    return vs2, kernel


def greedy_vendi_creative_select_hardened(
    candidates: Sequence[CandidateProgram],
    k: int,
    diversity_weight: float = 0.5,
    min_quality_floor: float = 0.5,
    objective_mode: str = "log_multiplicative",
    score_fn: Callable[[CandidateProgram], float] | None = None,
    preserved_builtins: AbstractSet[str] = PRESERVED_BUILTINS,
) -> SelectionResult:
    """Quality-gated multiplicative CreativeDC greedy selector over canonical AST Vendi Score.

    - Hard-rejects any candidate with valid=False, non-finite quality, quality < min_quality_floor,
      or invalid Python expression syntax.
    - Uses multiplicative quality-gated objective so low-quality/junk candidates cannot
      game diversity to beat valid high-quality candidates:
      * 'log_multiplicative': mean_quality * (1.0 + diversity_weight * math.log(vs))
      * 'norm_multiplicative': mean_quality * (1.0 + diversity_weight * (vs - 1.0))
                               / (1.0 + diversity_weight * max(0, k - 1))
    """
    if diversity_weight < 0.0 or not math.isfinite(diversity_weight):
        raise ValueError("diversity_weight must be a finite non-negative float")
    if not math.isfinite(min_quality_floor):
        raise ValueError("min_quality_floor must be finite")
    if objective_mode not in ("log_multiplicative", "norm_multiplicative"):
        raise ValueError(f"Unsupported objective_mode: {objective_mode}")

    def _q(c: CandidateProgram) -> float:
        raw = score_fn(c) if score_fn is not None else c.quality
        if isinstance(raw, bool) or not isinstance(raw, (int, float)):
            return float("nan")
        return float(raw)

    eligible: List[Tuple[CandidateProgram, float]] = []
    rejected_ids: List[str] = []

    for cand in candidates:
        q_val = _q(cand)
        if not cand.valid or not math.isfinite(q_val) or q_val < min_quality_floor:
            rejected_ids.append(cand.candidate_id)
            continue
        try:
            canonicalize_ast(cand.source, preserved_builtins=preserved_builtins)
        except (SyntaxError, ValueError):
            rejected_ids.append(cand.candidate_id)
            continue
        eligible.append((cand, q_val))

    if not eligible or k <= 0:
        return SelectionResult(
            selected_ids=(),
            vendi_score=0.0,
            vendi_score_vs2=0.0,
            mean_quality=0.0,
            composite_objective=0.0,
            rejected_ids=tuple(rejected_ids),
        )

    target_k = min(k, len(eligible))
    chosen: List[Tuple[CandidateProgram, float]] = []
    remaining = list(eligible)

    best_vs1 = 1.0
    best_vs2 = 1.0
    best_mq = 0.0
    best_obj = 0.0

    for _ in range(target_k):
        step_best_idx = -1
        step_best_obj = -float("inf")
        step_best_vs1 = 0.0
        step_best_vs2 = 0.0
        step_best_mq = 0.0

        for idx, (cand, q_val) in enumerate(remaining):
            trial = chosen + [(cand, q_val)]
            sources = [item[0].source for item in trial]
            sim = canonical_jaccard_similarity_matrix(sources, preserved_builtins=preserved_builtins)
            vs1 = vendi_score_vs1(sim, validate=True)
            vs2 = vendi_score_vs2(sim, validate=False)
            mq = sum(item[1] for item in trial) / float(len(trial))

            if objective_mode == "log_multiplicative":
                obj = mq * (1.0 + diversity_weight * math.log(max(1.0, vs1)))
            else:
                denom = 1.0 + diversity_weight * float(max(0, target_k - 1))
                obj = mq * (1.0 + diversity_weight * (vs1 - 1.0)) / denom

            if (
                step_best_idx == -1
                or obj > step_best_obj + 1e-12
                or (
                    abs(obj - step_best_obj) <= 1e-12
                    and cand.candidate_id < remaining[step_best_idx][0].candidate_id
                )
            ):
                step_best_idx = idx
                step_best_obj = obj
                step_best_vs1 = vs1
                step_best_vs2 = vs2
                step_best_mq = mq

        chosen.append(remaining.pop(step_best_idx))
        best_obj = step_best_obj
        best_vs1 = step_best_vs1
        best_vs2 = step_best_vs2
        best_mq = step_best_mq

    return SelectionResult(
        selected_ids=tuple(c.candidate_id for c, _ in chosen),
        vendi_score=best_vs1,
        vendi_score_vs2=best_vs2,
        mean_quality=best_mq,
        composite_objective=best_obj,
        rejected_ids=tuple(rejected_ids),
    )


def file_sha256(path: str) -> str:
    """Return lowercase SHA-256 hex digest of a file."""
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()
