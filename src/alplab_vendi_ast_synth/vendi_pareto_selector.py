# SPDX-License-Identifier: MIT
"""AlpLab v15.54 KONU-4-ONCU-ARGE-VITRIN (AG2_K4_EXT1):
Canonicalized Ordered-WL-2 + AST Parsimony + Exact O(N) Rank-1 alpha=2.0 Vendi-Pareto Selector
and Offline alpha=1.0/0.5 Spectral Auditor for Multi-Modal Code Synthesis (Python + PG17 SQL + Lean 4).

Integrates findings from V15-TUR-20261119193157-430230 (AG2_K4) and negative knowledge
neg_konu4_ag2_alpha05_early_selection_semiclone_leakage into alplab-vendi-ast-synth.
Zero external dependencies (Python stdlib only).
KURAL-3: Zero literal ASCII 36 character; currency written strictly as USD.
"""
from __future__ import annotations

import ast
import copy
import dataclasses
import hashlib
import json
import math
import random
import re
import time
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from .vendi_ast_splicer import jacobi_eigen_decomp


# ---------------------------------------------------------------------------
# Data Structures
# ---------------------------------------------------------------------------

@dataclasses.dataclass
class OrderedSyntaxNode:
    """Uniform ordered syntax tree node across Python, PG17 SQL, and Lean 4."""

    label: str
    commutative: bool = False
    children: List["OrderedSyntaxNode"] = dataclasses.field(default_factory=list)

    def node_count(self) -> int:
        return 1 + sum(c.node_count() for c in self.children)


@dataclasses.dataclass
class CandidateProgram:
    """Multi-modal candidate program for Vendi-Pareto selection."""

    candidate_id: str
    modality: str  # "python", "sql", "lean4"
    family: str
    code: str
    quality: float
    behavioral_vec: Optional[List[float]] = None
    metadata: Dict[str, Any] = dataclasses.field(default_factory=dict)


# ---------------------------------------------------------------------------
# 1. Multi-Modal Canonicalization + Intron Bloat Measurement
# ---------------------------------------------------------------------------

_COMMUTATIVE_PY_BINOPS = (
    ast.Add,
    ast.Mult,
    ast.BitAnd,
    ast.BitOr,
    ast.BitXor,
)

_COMMUTATIVE_PY_CMPOPS = (
    ast.Eq,
    ast.NotEq,
)

_COMMUTATIVE_PY_BOOLOPS = (
    ast.And,
    ast.Or,
)


def _count_ast_nodes(tree: ast.AST) -> int:
    return sum(1 for _ in ast.walk(tree))


def _fold_and_simplify_py_expr(node: ast.AST) -> ast.AST:
    """Recursively folds numeric constants and strips algebraic identity introns."""
    if isinstance(node, ast.BinOp):
        node.left = _fold_and_simplify_py_expr(node.left)
        node.right = _fold_and_simplify_py_expr(node.right)
        # Constant folding for safe numeric literals
        if (
            isinstance(node.left, ast.Constant)
            and isinstance(node.right, ast.Constant)
            and isinstance(node.left.value, (int, float))
            and isinstance(node.right.value, (int, float))
            and not isinstance(node.left.value, bool)
            and not isinstance(node.right.value, bool)
        ):
            lv, rv = node.left.value, node.right.value
            try:
                if isinstance(node.op, ast.Add):
                    return ast.Constant(value=lv + rv)
                if isinstance(node.op, ast.Sub):
                    return ast.Constant(value=lv - rv)
                if isinstance(node.op, ast.Mult):
                    return ast.Constant(value=lv * rv)
                if isinstance(node.op, ast.Div) and rv != 0:
                    return ast.Constant(value=lv / rv)
                if isinstance(node.op, ast.FloorDiv) and rv != 0:
                    return ast.Constant(value=lv // rv)
            except Exception:
                pass
        # Algebraic identity intron stripping
        if isinstance(node.op, ast.Add):
            if isinstance(node.right, ast.Constant) and node.right.value == 0:
                return node.left
            if isinstance(node.left, ast.Constant) and node.left.value == 0:
                return node.right
        elif isinstance(node.op, ast.Sub):
            if isinstance(node.right, ast.Constant) and node.right.value == 0:
                return node.left
        elif isinstance(node.op, ast.Mult):
            if isinstance(node.right, ast.Constant) and node.right.value == 1:
                return node.left
            if isinstance(node.left, ast.Constant) and node.left.value == 1:
                return node.right
            if isinstance(node.right, ast.Constant) and node.right.value == 0:
                return ast.Constant(value=0)
            if isinstance(node.left, ast.Constant) and node.left.value == 0:
                return ast.Constant(value=0)
        elif isinstance(node.op, ast.Div):
            if isinstance(node.right, ast.Constant) and node.right.value == 1:
                return node.left
        return node

    if isinstance(node, ast.UnaryOp):
        node.operand = _fold_and_simplify_py_expr(node.operand)
        if isinstance(node.op, ast.UAdd):
            return node.operand
        if isinstance(node.op, ast.USub) and isinstance(node.operand, ast.UnaryOp) and isinstance(node.operand.op, ast.USub):
            return node.operand.operand
        if (
            isinstance(node.op, ast.USub)
            and isinstance(node.operand, ast.Constant)
            and isinstance(node.operand.value, (int, float))
            and not isinstance(node.operand.value, bool)
        ):
            return ast.Constant(value=-node.operand.value)
        return node

    if isinstance(node, ast.IfExp):
        node.test = _fold_and_simplify_py_expr(node.test)
        node.body = _fold_and_simplify_py_expr(node.body)
        node.orelse = _fold_and_simplify_py_expr(node.orelse)
        if isinstance(node.test, ast.Constant):
            return node.body if bool(node.test.value) else node.orelse
        return node

    if isinstance(node, ast.Compare):
        node.left = _fold_and_simplify_py_expr(node.left)
        node.comparators = [_fold_and_simplify_py_expr(c) for c in node.comparators]
        return node

    if isinstance(node, ast.BoolOp):
        node.values = [_fold_and_simplify_py_expr(v) for v in node.values]
        return node

    if isinstance(node, ast.Call):
        node.func = _fold_and_simplify_py_expr(node.func)
        node.args = [_fold_and_simplify_py_expr(a) for a in node.args]
        for kw in node.keywords:
            kw.value = _fold_and_simplify_py_expr(kw.value)
        return node

    for field_name, field_val in ast.iter_fields(node):
        if isinstance(field_val, ast.AST):
            setattr(node, field_name, _fold_and_simplify_py_expr(field_val))
        elif isinstance(field_val, list):
            new_list = []
            for item in field_val:
                if isinstance(item, ast.AST):
                    new_list.append(_fold_and_simplify_py_expr(item))
                else:
                    new_list.append(item)
            setattr(node, field_name, new_list)
    return node


def _collect_load_names(node: ast.AST) -> Set[str]:
    names: Set[str] = set()
    for sub in ast.walk(node):
        if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
            names.add(sub.id)
    return names


def _strip_dead_statements_py(stmts: List[ast.stmt]) -> List[ast.stmt]:
    """Strips unreachable post-return code, no-op Expr/Pass, self-assigns, and dead intron assigns."""
    # Step 1: Truncate unreachable statements after Return and drop Pass / pure Constant Expr
    reachable: List[ast.stmt] = []
    for st in stmts:
        if isinstance(st, ast.Pass):
            continue
        if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant):
            continue
        if (
            isinstance(st, ast.Assign)
            and len(st.targets) == 1
            and isinstance(st.targets[0], ast.Name)
            and isinstance(st.value, ast.Name)
            and st.targets[0].id == st.value.id
        ):
            continue
        if isinstance(st, ast.If):
            # Fold constant branches like `if False:` or `if True:`
            test_s = _fold_and_simplify_py_expr(st.test)
            if isinstance(test_s, ast.Constant):
                branch = st.body if bool(test_s.value) else st.orelse
                for sub_st in _strip_dead_statements_py(branch):
                    reachable.append(sub_st)
                    if isinstance(sub_st, ast.Return):
                        break
                if reachable and isinstance(reachable[-1], ast.Return):
                    break
                continue
            st.body = _strip_dead_statements_py(st.body)
            st.orelse = _strip_dead_statements_py(st.orelse)
        reachable.append(st)
        if isinstance(st, ast.Return):
            break

    # Step 2: Backward live-variable analysis to eliminate dead local intron assignments
    live: Set[str] = set()
    kept_rev: List[ast.stmt] = []
    for st in reversed(reachable):
        if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
            target_name = st.targets[0].id
            # Pure expression check: no Call side effects
            has_call = any(isinstance(sub, ast.Call) for sub in ast.walk(st.value))
            if target_name not in live and not has_call:
                continue
            live.discard(target_name)
            live.update(_collect_load_names(st.value))
            kept_rev.append(st)
        elif isinstance(st, ast.AugAssign) and isinstance(st.target, ast.Name):
            target_name = st.target.id
            has_call = any(isinstance(sub, ast.Call) for sub in ast.walk(st.value))
            if target_name not in live and not has_call:
                continue
            live.add(target_name)
            live.update(_collect_load_names(st.value))
            kept_rev.append(st)
        else:
            live.update(_collect_load_names(st))
            kept_rev.append(st)
    kept_rev.reverse()
    return kept_rev


def _alpha_rename_py_tree(tree: ast.AST) -> ast.AST:
    """Deterministically alpha-renames function/parameter/local identifiers to v0, v1, ..."""
    mapping: Dict[str, str] = {}
    builtins_keep = {"abs", "min", "max", "sum", "len", "float", "int", "round", "range", "sorted"}

    def get_canon(name: str) -> str:
        if name in builtins_keep:
            return name
        if name not in mapping:
            mapping[name] = f"v{len(mapping)}"
        return mapping[name]

    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef):
            node.name = "fn"
            for arg in node.args.args:
                arg.arg = get_canon(arg.arg)
            if node.args.vararg is not None:
                node.args.vararg.arg = get_canon(node.args.vararg.arg)
            if node.args.kwarg is not None:
                node.args.kwarg.arg = get_canon(node.args.kwarg.arg)

    for node in ast.walk(tree):
        if isinstance(node, ast.Name):
            node.id = get_canon(node.id)
    return tree


def _py_ast_to_ordered_tree(node: ast.AST) -> OrderedSyntaxNode:
    """Converts a Python AST into an OrderedSyntaxNode respecting commutativity."""
    if isinstance(node, ast.BinOp):
        op_name = type(node.op).__name__
        is_comm = isinstance(node.op, _COMMUTATIVE_PY_BINOPS)
        return OrderedSyntaxNode(
            label=f"BinOp:{op_name}",
            commutative=is_comm,
            children=[
                _py_ast_to_ordered_tree(node.left),
                _py_ast_to_ordered_tree(node.right),
            ],
        )
    if isinstance(node, ast.UnaryOp):
        op_name = type(node.op).__name__
        return OrderedSyntaxNode(
            label=f"UnaryOp:{op_name}",
            commutative=False,
            children=[_py_ast_to_ordered_tree(node.operand)],
        )
    if isinstance(node, ast.BoolOp):
        op_name = type(node.op).__name__
        return OrderedSyntaxNode(
            label=f"BoolOp:{op_name}",
            commutative=isinstance(node.op, _COMMUTATIVE_PY_BOOLOPS),
            children=[_py_ast_to_ordered_tree(v) for v in node.values],
        )
    if isinstance(node, ast.Compare):
        op_names = ",".join(type(o).__name__ for o in node.ops)
        is_comm = len(node.ops) == 1 and isinstance(node.ops[0], _COMMUTATIVE_PY_CMPOPS)
        kids = [_py_ast_to_ordered_tree(node.left)] + [
            _py_ast_to_ordered_tree(c) for c in node.comparators
        ]
        return OrderedSyntaxNode(label=f"Compare:{op_names}", commutative=is_comm, children=kids)
    if isinstance(node, ast.Name):
        return OrderedSyntaxNode(label=f"Name:{node.id}", commutative=False, children=[])
    if isinstance(node, ast.Constant):
        if isinstance(node.value, bool):
            val_tag = f"bool:{node.value}"
        elif isinstance(node.value, (int, float)):
            # Bucket numeric magnitude gently while preserving sign & exact small constants
            fv = float(node.value)
            val_tag = f"num:{round(fv, 4)}"
        else:
            val_tag = f"const:{type(node.value).__name__}"
        return OrderedSyntaxNode(label=f"Const:{val_tag}", commutative=False, children=[])
    if isinstance(node, ast.arg):
        return OrderedSyntaxNode(label=f"Arg:{node.arg}", commutative=False, children=[])

    # Generic structural node preserving child order
    kids = [_py_ast_to_ordered_tree(ch) for ch in ast.iter_child_nodes(node) if not isinstance(ch, (ast.Load, ast.Store, ast.Del))]
    return OrderedSyntaxNode(label=type(node).__name__, commutative=False, children=kids)


def canonicalize_python_source(source: str, canonicalize: bool = True) -> Tuple[OrderedSyntaxNode, Dict[str, Any]]:
    """Parses Python source, optionally strips introns + alpha-renames, returns OrderedSyntaxNode + stats."""
    raw_tree = ast.parse(source)
    raw_nodes = _count_ast_nodes(raw_tree)
    if not canonicalize:
        ordered = _py_ast_to_ordered_tree(raw_tree)
        return ordered, {
            "modality": "python",
            "canonicalized": False,
            "raw_nodes": raw_nodes,
            "canon_nodes": raw_nodes,
            "intron_nodes": 0,
            "intron_bloat_ratio": 0.0,
        }

    work = copy.deepcopy(raw_tree)
    # Simplify expressions first, then strip dead statements at Module & FunctionDef levels
    work = _fold_and_simplify_py_expr(work)
    if isinstance(work, ast.Module):
        for stmt in work.body:
            if isinstance(stmt, ast.FunctionDef):
                stmt.body = _strip_dead_statements_py(stmt.body)
        work.body = _strip_dead_statements_py(work.body)
    work = _fold_and_simplify_py_expr(work)
    work = _alpha_rename_py_tree(work)
    ast.fix_missing_locations(work)
    canon_nodes = _count_ast_nodes(work)
    intron_nodes = max(0, raw_nodes - canon_nodes)
    bloat_ratio = intron_nodes / max(raw_nodes, 1)
    ordered = _py_ast_to_ordered_tree(work)
    return ordered, {
        "modality": "python",
        "canonicalized": True,
        "raw_nodes": raw_nodes,
        "canon_nodes": canon_nodes,
        "intron_nodes": intron_nodes,
        "intron_bloat_ratio": round(bloat_ratio, 6),
        "canonical_code": ast.unparse(work),
    }


# ---------------------------------------------------------------------------
# PG17 SQL & Lean 4 Lightweight Zero-Dep Ordered Syntax Canonicalizers
# ---------------------------------------------------------------------------

_SQL_KEYWORDS = {
    "SELECT", "FROM", "WHERE", "JOIN", "LEFT", "RIGHT", "INNER", "OUTER", "ON",
    "GROUP", "BY", "HAVING", "ORDER", "ASC", "DESC", "LIMIT", "OFFSET", "WITH",
    "AS", "AND", "OR", "NOT", "CASE", "WHEN", "THEN", "ELSE", "END", "IN",
    "EXISTS", "BETWEEN", "IS", "NULL", "TRUE", "FALSE", "UNION", "ALL",
    "DISTINCT", "OVER", "PARTITION", "FILTER", "COALESCE", "GREATEST", "LEAST",
    "SUM", "AVG", "COUNT", "MIN", "MAX", "CAST", "NUMERIC", "BIGINT", "INT",
    "FLOAT8", "DOUBLE", "PRECISION", "TEXT", "BOOLEAN", "CREATE", "OR", "REPLACE",
    "FUNCTION", "RETURNS", "LANGUAGE", "SQL", "IMMUTABLE", "STRICT", "BEGIN",
    "RETURN", "LATERAL", "VALUES", "CROSS",
}

_LEAN4_KEYWORDS = {
    "theorem", "lemma", "def", "structure", "inductive", "namespace", "end",
    "where", "by", "intro", "intros", "exact", "apply", "rw", "simp", "omega",
    "linarith", "ring", "decide", "cases", "induction", "match", "with", "if",
    "then", "else", "let", "have", "show", "from", "fun", "forall", "exists",
    "Nat", "Int", "Bool", "Prop", "Float", "Rat", "List", "Array", "Option",
    "true", "false", "and", "or", "not", "sorry", "rfl", "calc", "constructor",
    "left", "right", "rcases", "obtain", "refine", "use", "norm_num", "positivity",
}

_TOK_RE = re.compile(
    r"(<=|>=|<>|!=|:=|->|<-|::|=>|[A-Za-z_][A-Za-z0-9_]*|\d+(?:\.\d+)?|[+\-*/%<>=(),;])"
)


def _strip_sql_introns(text: str) -> str:
    s = re.sub(r"--[^\n]*", " ", text)
    s = re.sub(r"/\*.*?\*/", " ", s, flags=re.S)
    # Tautological / dead intron predicates and algebraic no-ops
    s = re.sub(r"\bAND\s+1\s*=\s*1\b", " ", s, flags=re.I)
    s = re.sub(r"\bAND\s+TRUE\b", " ", s, flags=re.I)
    s = re.sub(r"\bOR\s+1\s*=\s*0\b", " ", s, flags=re.I)
    s = re.sub(r"\bOR\s+FALSE\b", " ", s, flags=re.I)
    s = re.sub(r"\+\s*0(?:\.0+)?\b", " ", s)
    s = re.sub(r"-\s*0(?:\.0+)?\b", " ", s)
    s = re.sub(r"\*\s*1(?:\.0+)?\b", " ", s)
    return s


def _strip_lean4_introns(text: str) -> str:
    s = re.sub(r"--[^\n]*", " ", text)
    s = re.sub(r"/-.*?-/", " ", s, flags=re.S)
    # Dead tactic / no-op intron lines
    s = re.sub(r"\bhave\s+_[A-Za-z0-9_]*\s*:[^;\n]+:=\s*[^;\n]+;?", " ", s)
    s = re.sub(r"\blet\s+_[A-Za-z0-9_]*\s*:=\s*[^;\n]+;?", " ", s)
    s = re.sub(r"\b(?:skip|trivial|try\s+rfl|try\s+trivial)\b;?", " ", s)
    s = re.sub(r"\+\s*0\b", " ", s)
    s = re.sub(r"\*\s*1\b", " ", s)
    return s


def _tokens_to_ordered_tree(
    tokens: List[str],
    modality: str,
    keywords: Set[str],
    canonicalize: bool,
) -> OrderedSyntaxNode:
    """Builds a structured binary/clause OrderedSyntaxNode from SQL or Lean 4 tokens."""
    id_map: Dict[str, str] = {}

    def norm_tok(t: str) -> str:
        up = t.upper() if modality == "sql" else t
        if up in keywords:
            return f"KW:{up}"
        if re.fullmatch(r"\d+(?:\.\d+)?", t):
            return f"NUM:{t}"
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", t):
            if canonicalize:
                if t not in id_map:
                    id_map[t] = f"id{len(id_map)}"
                return f"ID:{id_map[t]}"
            return f"ID:{t}"
        return f"OP:{t}"

    normed = [norm_tok(t) for t in tokens]
    # Segment into ordered clauses/expressions on major structural delimiters
    clause_breaks = {"KW:SELECT", "KW:FROM", "KW:WHERE", "KW:GROUP", "KW:ORDER", "KW:HAVING", "KW:WITH", "OP:;"} if modality == "sql" else {"KW:theorem", "KW:lemma", "KW:def", "KW:by", "KW:have", "KW:let", "OP:;"}
    clauses: List[List[str]] = []
    cur: List[str] = []
    for nt in normed:
        if nt in clause_breaks and cur:
            clauses.append(cur)
            cur = [nt]
        else:
            cur.append(nt)
    if cur:
        clauses.append(cur)

    comm_ops = {"OP:+", "OP:*", "OP:=", "KW:AND", "KW:OR", "KW:and", "KW:or"}
    clause_nodes: List[OrderedSyntaxNode] = []
    for cl in clauses:
        # Fold simple `A op B` triples into binary operator nodes with commutativity tags
        kids: List[OrderedSyntaxNode] = []
        i = 0
        while i < len(cl):
            if i + 2 < len(cl) and cl[i + 1].startswith("OP:") and cl[i + 1] not in {"OP:(", "OP:)", "OP:,", "OP:;"}:
                op_lbl = cl[i + 1]
                kids.append(
                    OrderedSyntaxNode(
                        label=f"{modality.upper()}:{op_lbl}",
                        commutative=(op_lbl in comm_ops),
                        children=[
                            OrderedSyntaxNode(label=cl[i]),
                            OrderedSyntaxNode(label=cl[i + 2]),
                        ],
                    )
                )
                i += 3
            else:
                kids.append(OrderedSyntaxNode(label=cl[i]))
                i += 1
        head = cl[0] if cl else "EMPTY"
        clause_nodes.append(
            OrderedSyntaxNode(label=f"{modality.upper()}_CLAUSE:{head}", commutative=False, children=kids)
        )
    return OrderedSyntaxNode(label=f"MODALITY:{modality}", commutative=False, children=clause_nodes)


def canonicalize_source(source: str, modality: str = "python", canonicalize: bool = True) -> Tuple[OrderedSyntaxNode, Dict[str, Any]]:
    """Dispatches canonicalization across python, sql, and lean4 modalities."""
    mod = modality.strip().lower()
    if mod == "python":
        return canonicalize_python_source(source, canonicalize=canonicalize)
    if mod == "sql":
        raw_toks = _TOK_RE.findall(source)
        raw_nodes = max(1, len(raw_toks))
        cleaned = _strip_sql_introns(source) if canonicalize else source
        clean_toks = _TOK_RE.findall(cleaned)
        canon_nodes = max(1, len(clean_toks))
        intron_nodes = max(0, raw_nodes - canon_nodes) if canonicalize else 0
        tree = _tokens_to_ordered_tree(clean_toks, "sql", _SQL_KEYWORDS, canonicalize=canonicalize)
        return tree, {
            "modality": "sql",
            "canonicalized": canonicalize,
            "raw_nodes": raw_nodes,
            "canon_nodes": canon_nodes,
            "intron_nodes": intron_nodes,
            "intron_bloat_ratio": round(intron_nodes / max(raw_nodes, 1), 6),
        }
    if mod == "lean4":
        raw_toks = _TOK_RE.findall(source)
        raw_nodes = max(1, len(raw_toks))
        cleaned = _strip_lean4_introns(source) if canonicalize else source
        clean_toks = _TOK_RE.findall(cleaned)
        canon_nodes = max(1, len(clean_toks))
        intron_nodes = max(0, raw_nodes - canon_nodes) if canonicalize else 0
        tree = _tokens_to_ordered_tree(clean_toks, "lean4", _LEAN4_KEYWORDS, canonicalize=canonicalize)
        return tree, {
            "modality": "lean4",
            "canonicalized": canonicalize,
            "raw_nodes": raw_nodes,
            "canon_nodes": canon_nodes,
            "intron_nodes": intron_nodes,
            "intron_bloat_ratio": round(intron_nodes / max(raw_nodes, 1), 6),
        }
    raise ValueError(f"Unsupported modality: {modality!r}. Expected 'python', 'sql', or 'lean4'.")


# ---------------------------------------------------------------------------
# 2. Canonicalized Ordered-WL-2 Feature Extraction + Parsimony Scoring
# ---------------------------------------------------------------------------

def _wl_hash(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:12]


def extract_ordered_wl2_features(
    source: str,
    modality: str = "python",
    canonicalize: bool = True,
) -> Tuple[Dict[str, float], Dict[str, Any]]:
    """Extracts 0/1/2-hop Ordered Weisfeiler-Lehman features with commutativity awareness.

    - Commutative nodes aggregate children as sorted multisets (`a + b == b + a`).
    - Non-commutative nodes preserve positional indices (`a - b != b - a`).
    """
    root, stats = canonicalize_source(source, modality=modality, canonicalize=canonicalize)
    feats: Dict[str, float] = {f"MOD:{modality.strip().lower()}": 2.0}

    def add_feat(key: str, weight: float = 1.0) -> None:
        feats[key] = feats.get(key, 0.0) + weight

    # Pass 0 & Pass 1 (bottom-up color refinement h0 -> h1 -> h2)
    def compute_h0(node: OrderedSyntaxNode) -> str:
        c0 = _wl_hash(f"0|{node.label}")
        add_feat(f"WL0:{node.label}", 1.0)
        return c0

    def annotate(node: OrderedSyntaxNode) -> Tuple[str, str]:
        c0 = compute_h0(node)
        child_results = [annotate(ch) for ch in node.children]
        if not child_results:
            c1 = _wl_hash(f"1|{c0}|LEAF")
            c2 = _wl_hash(f"2|{c1}|LEAF")
            add_feat(f"WL1:{c1}", 1.0)
            add_feat(f"WL2:{c2}", 1.0)
            return c1, c2

        child_c1s = [r[0] for r in child_results]
        child_c2s = [r[1] for r in child_results]
        if node.commutative:
            sig1 = ",".join(sorted(child_c1s))
            sig2 = ",".join(sorted(child_c2s))
            for ch_c1 in child_c1s:
                add_feat(f"E_COMM:{node.label}->{ch_c1}", 1.0)
        else:
            sig1 = ",".join(f"{idx}:{h}" for idx, h in enumerate(child_c1s))
            sig2 = ",".join(f"{idx}:{h}" for idx, h in enumerate(child_c2s))
            for idx, ch_c1 in enumerate(child_c1s):
                add_feat(f"E_ORD:{node.label}[{idx}]->{ch_c1}", 1.0)

        c1 = _wl_hash(f"1|{c0}|{sig1}")
        c2 = _wl_hash(f"2|{c1}|{sig2}")
        add_feat(f"WL1:{c1}", 1.0)
        add_feat(f"WL2:{c2}", 1.0)
        return c1, c2

    annotate(root)
    return feats, stats


def parsimony_adjusted_quality(
    quality: float,
    parsimony_stats: Dict[str, Any],
    lambda_intron: float = 0.35,
    lambda_size: float = 0.05,
    target_nodes: int = 24,
) -> float:
    """Applies AST parsimony penalty against dead-code intron bloat and excessive tree size."""
    bloat = float(parsimony_stats.get("intron_bloat_ratio", 0.0))
    canon_nodes = int(parsimony_stats.get("canon_nodes", 0))
    excess_size = max(0.0, float(canon_nodes - target_nodes)) / float(max(target_nodes, 1))
    penalized = float(quality) - lambda_intron * bloat - lambda_size * excess_size
    return max(0.0, min(1.0, penalized))


# ---------------------------------------------------------------------------
# 3. PSD Multi-Modal WL-RBF Kernel Construction
# ---------------------------------------------------------------------------

def _sparse_cosine_gram(feat_dicts: Sequence[Dict[str, float]]) -> List[List[float]]:
    n = len(feat_dicts)
    norms = [
        math.sqrt(sum(v * v for v in d.values())) for d in feat_dicts
    ]
    gram = [[0.0] * n for _ in range(n)]
    for i in range(n):
        gram[i][i] = 1.0
        ni = norms[i]
        di = feat_dicts[i]
        for j in range(i + 1, n):
            nj = norms[j]
            if ni <= 1e-12 or nj <= 1e-12:
                val = 0.0
            else:
                dj = feat_dicts[j]
                if len(di) <= len(dj):
                    dot = sum(v * dj[k] for k, v in di.items() if k in dj)
                else:
                    dot = sum(v * di[k] for k, v in dj.items() if k in di)
                val = max(-1.0, min(1.0, dot / (ni * nj)))
            gram[i][j] = gram[j][i] = val
    return gram


def _rbf_gram(vecs: Sequence[Sequence[float]], sigma: float = 1.0) -> List[List[float]]:
    n = len(vecs)
    denom = 2.0 * max(sigma, 1e-9) ** 2
    gram = [[0.0] * n for _ in range(n)]
    for i in range(n):
        gram[i][i] = 1.0
        vi = vecs[i]
        for j in range(i + 1, n):
            vj = vecs[j]
            sq_dist = sum((a - b) * (a - b) for a, b in zip(vi, vj))
            val = math.exp(-sq_dist / denom)
            gram[i][j] = gram[j][i] = val
    return gram


def build_multimodal_wl_rbf_kernel(
    candidates: Sequence[CandidateProgram],
    gamma: float = 0.55,
    sigma: float = 1.0,
    canonicalize: bool = True,
    lambda_intron: float = 0.35,
    lambda_size: float = 0.05,
    target_nodes: int = 24,
) -> Dict[str, Any]:
    """Builds a guaranteed-PSD unit-diagonal multi-modal WL-RBF kernel and parsimony qualities."""
    if not (0.0 <= gamma <= 1.0):
        raise ValueError(f"gamma must be in [0, 1], got {gamma}")
    feat_list: List[Dict[str, float]] = []
    stats_list: List[Dict[str, Any]] = []
    q_eff: List[float] = []
    for cand in candidates:
        feats, st = extract_ordered_wl2_features(
            cand.code, modality=cand.modality, canonicalize=canonicalize
        )
        feat_list.append(feats)
        stats_list.append(st)
        if canonicalize:
            q_eff.append(
                parsimony_adjusted_quality(
                    cand.quality,
                    st,
                    lambda_intron=lambda_intron,
                    lambda_size=lambda_size,
                    target_nodes=target_nodes,
                )
            )
        else:
            q_eff.append(float(cand.quality))

    k_struct = _sparse_cosine_gram(feat_list)
    has_behav = all(c.behavioral_vec is not None for c in candidates) and len(candidates) > 0
    if has_behav and gamma < 1.0:
        behav_vecs = [c.behavioral_vec for c in candidates if c.behavioral_vec is not None]
        k_behav = _rbf_gram(behav_vecs, sigma=sigma)
        n = len(candidates)
        kernel = [
            [
                1.0 if i == j else (gamma * k_struct[i][j] + (1.0 - gamma) * k_behav[i][j])
                for j in range(n)
            ]
            for i in range(n)
        ]
    else:
        kernel = k_struct

    return {
        "kernel": kernel,
        "k_struct": k_struct,
        "qualities_raw": [float(c.quality) for c in candidates],
        "qualities_eff": q_eff,
        "parsimony_stats": stats_list,
        "gamma": gamma,
        "canonicalize": canonicalize,
    }


# ---------------------------------------------------------------------------
# 4. Exact O(N) Rank-1 Frobenius alpha=2.0 Vendi-Pareto Selector
# ---------------------------------------------------------------------------

def select_vendi_pareto_alpha2_exact(
    kernel: Sequence[Sequence[float]],
    qualities: Sequence[float],
    k: int,
    beta: float = 0.50,
    normalize_gain: bool = False,
) -> Dict[str, Any]:
    """Exact O(k * N) Rank-1 Frobenius alpha=2.0 Vendi-Pareto greedy selector.

    Uses the algebraic identity:
      VS_2(S) = m^2 / F_S,  where F_S = sum_{i,j in S} K[i][j]^2
      F(S U {c}) = F_S + 2 * sum_{s in S} K[c][s]^2 + K[c][c]^2
    Maintains sq_sum[c] = sum_{s in S} K[c][s]^2 in O(N) per selected item,
    evaluating every candidate's exact VS_2 marginal gain in O(1) time (zero eigendecomposition).
    """
    n = len(kernel)
    if k <= 0 or k > n:
        raise ValueError(f"k must satisfy 1 <= k <= N ({n}), got {k}")
    if len(qualities) != n:
        raise ValueError("qualities length must match kernel dimension")

    t0 = time.perf_counter()
    selected: List[int] = []
    remaining: List[int] = list(range(n))
    sq_sum: List[float] = [0.0] * n
    frob_sq = 0.0
    vs2_cur = 0.0
    trace: List[Dict[str, Any]] = []

    for step in range(k):
        m_new = step + 1
        m_new_sq = float(m_new * m_new)
        if step == 0:
            # First candidate: VS_2({c}) = 1.0 identically for all unit-diagonal c, so pick highest quality
            best_idx = max(remaining, key=lambda idx: (qualities[idx], -idx))
            best_vs2 = 1.0
            best_delta = 1.0
            best_score = (1.0 - beta) * qualities[best_idx] + beta * 1.0
        else:
            cand_gains: List[Tuple[int, float, float]] = []
            max_gain = 0.0
            for c in remaining:
                diag_sq = kernel[c][c] * kernel[c][c]
                f_new = frob_sq + 2.0 * sq_sum[c] + diag_sq
                vs2_new = m_new_sq / f_new
                delta = vs2_new - vs2_cur
                if delta > max_gain:
                    max_gain = delta
                cand_gains.append((c, vs2_new, delta))

            best_idx = -1
            best_score = -1e18
            best_vs2 = vs2_cur
            best_delta = 0.0
            for c, vs2_new, delta in cand_gains:
                g_term = (delta / max_gain) if (normalize_gain and max_gain > 1e-12) else delta
                sc = (1.0 - beta) * qualities[c] + beta * g_term
                if sc > best_score + 1e-15 or (abs(sc - best_score) <= 1e-15 and c < best_idx):
                    best_score = sc
                    best_idx = c
                    best_vs2 = vs2_new
                    best_delta = delta

        # Exact Rank-1 O(N) state update
        diag_sq_w = kernel[best_idx][best_idx] * kernel[best_idx][best_idx]
        frob_sq = frob_sq + 2.0 * sq_sum[best_idx] + diag_sq_w
        vs2_cur = (m_new * m_new) / frob_sq
        selected.append(best_idx)
        remaining.remove(best_idx)
        row_w = kernel[best_idx]
        for u in remaining:
            kv = row_w[u]
            sq_sum[u] += kv * kv

        trace.append(
            {
                "step": m_new,
                "selected_idx": best_idx,
                "q_eff": round(float(qualities[best_idx]), 6),
                "delta_vs2": round(float(best_delta), 6),
                "vs2_exact": round(float(vs2_cur), 6),
                "scalar_score": round(float(best_score), 6),
            }
        )

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    return {
        "alpha": 2.0,
        "method": "exact_rank1_frobenius_O_N",
        "beta": beta,
        "k": k,
        "n_pool": n,
        "selected_indices": selected,
        "frobenius_sq": frob_sq,
        "vs20_exact": vs2_cur,
        "mean_quality_eff": sum(qualities[i] for i in selected) / k,
        "elapsed_ms": round(elapsed_ms, 4),
        "trace": trace,
    }


# ---------------------------------------------------------------------------
# 5. Exact Spectral Baseline & Offline alpha=0.5 / 1.0 / 2.0 Auditor
# ---------------------------------------------------------------------------

def vendi_score_from_eigs(eigs: Sequence[float], alpha: float) -> float:
    """Computes Renyi-alpha Vendi Score from normalized density eigenvalues (sum == 1)."""
    tr = sum(e for e in eigs if e > 0.0)
    if tr <= 1e-15:
        return 1.0
    p = [e / tr for e in eigs if e > 1e-12]
    if abs(alpha - 1.0) < 1e-9:
        return math.exp(-sum(x * math.log(x) for x in p))
    if abs(alpha - 2.0) < 1e-9:
        return 1.0 / sum(x * x for x in p)
    if abs(alpha - 0.5) < 1e-9:
        return (sum(math.sqrt(x) for x in p)) ** 2
    s = sum(x ** alpha for x in p)
    return s ** (1.0 / (1.0 - alpha))


def _submatrix_vendi_spectral(
    kernel: Sequence[Sequence[float]],
    indices: Sequence[int],
    alpha: float,
) -> float:
    m = len(indices)
    if m <= 1:
        return 1.0
    sub = [[kernel[i][j] / m for j in indices] for i in indices]
    eigs, _ = jacobi_eigen_decomp(sub)
    return vendi_score_from_eigs(eigs, alpha)


def select_vendi_pareto_spectral_exact(
    kernel: Sequence[Sequence[float]],
    qualities: Sequence[float],
    k: int,
    alpha: float = 1.0,
    beta: float = 0.50,
    normalize_gain: bool = False,
) -> Dict[str, Any]:
    """Exact Jacobi spectral greedy Vendi-Pareto selector for arbitrary alpha > 0 (reference/baseline)."""
    n = len(kernel)
    if k <= 0 or k > n:
        raise ValueError(f"k must satisfy 1 <= k <= N ({n}), got {k}")
    t0 = time.perf_counter()
    selected: List[int] = []
    remaining: List[int] = list(range(n))
    vs_cur = 0.0

    for step in range(k):
        if step == 0:
            best_idx = max(remaining, key=lambda idx: (qualities[idx], -idx))
            best_vs = 1.0
        else:
            cand_gains: List[Tuple[int, float, float]] = []
            max_gain = 0.0
            for c in remaining:
                vs_new = _submatrix_vendi_spectral(kernel, selected + [c], alpha)
                delta = vs_new - vs_cur
                if delta > max_gain:
                    max_gain = delta
                cand_gains.append((c, vs_new, delta))
            best_idx = -1
            best_score = -1e18
            best_vs = vs_cur
            for c, vs_new, delta in cand_gains:
                g_term = (delta / max_gain) if (normalize_gain and max_gain > 1e-12) else delta
                sc = (1.0 - beta) * qualities[c] + beta * g_term
                if sc > best_score + 1e-15 or (abs(sc - best_score) <= 1e-15 and c < best_idx):
                    best_score = sc
                    best_idx = c
                    best_vs = vs_new

        selected.append(best_idx)
        remaining.remove(best_idx)
        vs_cur = best_vs

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    return {
        "alpha": alpha,
        "method": "exact_jacobi_spectral",
        "beta": beta,
        "k": k,
        "n_pool": n,
        "selected_indices": selected,
        "vs_final": vs_cur,
        "mean_quality_eff": sum(qualities[i] for i in selected) / k,
        "elapsed_ms": round(elapsed_ms, 4),
    }


def compute_semiclone_discrimination_profile(
    cluster_size: int = 4,
    intra_rho: float = 0.82,
    semiclone_rho: float = 0.80,
) -> Dict[str, Any]:
    """Computes exact marginal gain discrimination ratio (orthogonal / semi-clone) for alpha=0.5, 1.0, 2.0.

    Directly measures the Tail-Concavity Semi-Clone Leakage effect (neg_konu4_ag2_alpha05_early_selection_semiclone_leakage).
    """
    m = cluster_size
    base = [
        [1.0 if i == j else intra_rho for j in range(m)]
        for i in range(m)
    ]
    k_semi = [row[:] + [semiclone_rho] for row in base] + [[semiclone_rho] * m + [1.0]]
    k_orth = [row[:] + [0.0] for row in base] + [[0.0] * m + [1.0]]

    eigs_base, _ = jacobi_eigen_decomp([[v / m for v in row] for row in base])
    eigs_semi, _ = jacobi_eigen_decomp([[v / (m + 1) for v in row] for row in k_semi])
    eigs_orth, _ = jacobi_eigen_decomp([[v / (m + 1) for v in row] for row in k_orth])

    out: Dict[str, Any] = {}
    for alpha, key in ((0.5, "alpha_0_5"), (1.0, "alpha_1_0"), (2.0, "alpha_2_0")):
        vs_b = vendi_score_from_eigs(eigs_base, alpha)
        vs_s = vendi_score_from_eigs(eigs_semi, alpha)
        vs_o = vendi_score_from_eigs(eigs_orth, alpha)
        d_semi = vs_s - vs_b
        d_orth = vs_o - vs_b
        ratio = d_orth / max(d_semi, 1e-12)
        leak_pct = (d_semi / max(d_orth, 1e-12)) * 100.0
        out[key] = {
            "vs_base": round(vs_b, 6),
            "delta_semiclone": round(d_semi, 6),
            "delta_orthogonal": round(d_orth, 6),
            "semiclone_leakage_pct": round(leak_pct, 2),
            "discrimination_ratio": round(ratio, 3),
        }
    out["alpha2_vs_alpha05_sharpness_gain"] = round(
        out["alpha_2_0"]["discrimination_ratio"] / max(out["alpha_0_5"]["discrimination_ratio"], 1e-12),
        3,
    )
    return out


def offline_spectral_vendi_audit(
    kernel: Sequence[Sequence[float]],
    selected_indices: Sequence[int],
    alpha_grid: Sequence[float] = (0.5, 0.75, 1.0, 1.5, 2.0),
) -> Dict[str, Any]:
    """Offline O(k^3) spectral auditor for alpha=0.5 / 1.0 / 2.0, elasticity, PSD, and Rank-1 parity."""
    m = len(selected_indices)
    if m == 0:
        raise ValueError("selected_indices must be non-empty")

    sub_raw = [[float(kernel[i][j]) for j in selected_indices] for i in selected_indices]
    frob_sq = sum(sub_raw[i][j] * sub_raw[i][j] for i in range(m) for j in range(m))
    vs20_frobenius = (m * m) / frob_sq

    sub_norm = [[sub_raw[i][j] / m for j in range(m)] for i in range(m)]
    # Check raw eigenvalues BEFORE clamping inside jacobi to catch true PSD violations
    eigs_clamped, _ = jacobi_eigen_decomp(sub_norm)
    # Compute true Rayleigh min eigenvalue on eigenvectors for exact PSD check
    _, eigvecs = jacobi_eigen_decomp(sub_norm)
    rayleigh_eigs = []
    for u in eigvecs:
        val = sum(u[i] * sub_norm[i][j] * u[j] for i in range(m) for j in range(m))
        rayleigh_eigs.append(val)
    min_eig = min(rayleigh_eigs)
    tr = sum(rayleigh_eigs)
    trace_err_ubps = int(round(abs(tr - 1.0) * 1_000_000))

    vs_profile: Dict[str, float] = {}
    for a in alpha_grid:
        vs_profile[f"{a:.2f}"] = round(vendi_score_from_eigs(eigs_clamped, a), 6)

    vs05 = vendi_score_from_eigs(eigs_clamped, 0.5)
    vs10 = vendi_score_from_eigs(eigs_clamped, 1.0)
    vs20 = vendi_score_from_eigs(eigs_clamped, 2.0)

    rank1_vs_jacobi_err = abs(vs20_frobenius - vs20)
    psd_ok = min_eig >= -1e-9
    renyi_monotone_ok = (1.0 - 1e-9 <= vs20 <= vs10 + 1e-9) and (vs10 <= vs05 + 1e-9) and (vs05 <= m + 1e-9)

    # Log-log elasticity |d ln(VS_alpha) / d ln(alpha)| across adjacent grid bands
    sorted_alphas = sorted(alpha_grid)
    elasticity: Dict[str, float] = {}
    peak_band = ""
    peak_abs_elast = -1.0
    for idx in range(len(sorted_alphas) - 1):
        a1, a2 = sorted_alphas[idx], sorted_alphas[idx + 1]
        v1 = vendi_score_from_eigs(eigs_clamped, a1)
        v2 = vendi_score_from_eigs(eigs_clamped, a2)
        elast = (math.log(max(v2, 1e-12)) - math.log(max(v1, 1e-12))) / (math.log(a2) - math.log(a1))
        band = f"[{a1:.2f},{a2:.2f}]"
        elasticity[band] = round(elast, 4)
        if abs(elast) > peak_abs_elast:
            peak_abs_elast = abs(elast)
            peak_band = band

    max_offdiag = 0.0
    if m > 1:
        max_offdiag = max(abs(sub_raw[i][j]) for i in range(m) for j in range(m) if i != j)

    return {
        "k_selected": m,
        "psd_ok": psd_ok,
        "min_eig": round(min_eig, 10),
        "trace_sum": round(tr, 10),
        "trace_err_ubps": trace_err_ubps,
        "renyi_monotone_ok": renyi_monotone_ok,
        "vs05": round(vs05, 6),
        "vs10": round(vs10, 6),
        "vs20": round(vs20, 6),
        "vs20_rank1_frobenius": round(vs20_frobenius, 6),
        "rank1_vs_jacobi_abs_err": rank1_vs_jacobi_err,
        "vs05_bps": int(round(vs05 * 10000)),
        "vs10_bps": int(round(vs10 * 10000)),
        "vs20_bps": int(round(vs20 * 10000)),
        "spectral_spread_bps": int(round((vs05 - vs20) * 10000)),
        "max_offdiag_bps": int(round(max_offdiag * 10000)),
        "vs_profile": vs_profile,
        "elasticity_dlnVS_dlnAlpha": elasticity,
        "peak_elasticity_band": peak_band,
        "peak_abs_elasticity": round(peak_abs_elast, 4),
    }


def ag2_k4_ext1_selector_gate_bps(
    k_selected: int,
    psd_ok: int,
    renyi_monotone_ok: int,
    trace_err_ubps: int,
    rank1_err_ubps: int,
    vs20_bps: int,
    vs05_bps: int,
    noncomm_fp_cnt: int,
    mean_bloat_bps: int,
) -> int:
    """Fixed-point bps certification gate matching Lean 4.36.0 Konu4VendiParetoRank1Alpha2.lean."""
    if k_selected < 2 or k_selected > 32 or vs20_bps < 10000 or vs05_bps < 10000:
        return -26000
    if psd_ok != 1 or renyi_monotone_ok != 1:
        return -25500
    if trace_err_ubps > 10 or rank1_err_ubps > 10:
        return -25000
    if noncomm_fp_cnt > 0:
        return -24500
    if vs20_bps < 25000 or vs05_bps < vs20_bps:
        return -23500
    if mean_bloat_bps > 1500:
        return -22500
    vs20_bonus = min(5000, (vs20_bps - 25000) // 6)
    parsimony_bonus = (1500 - mean_bloat_bps) // 2
    raw = 3500 + vs20_bonus + parsimony_bonus
    return max(3000, min(12000, raw))


# ---------------------------------------------------------------------------
# 6. Deterministic Multi-Modal Corpus Builders & AG2_K4_EXT1 Cross-Verification Suite
# ---------------------------------------------------------------------------

def _make_multimodal_corpus_balanced() -> List[CandidateProgram]:
    """Regime A (N=24): 8 Python + 8 PG17 SQL + 8 Lean 4 across distinct algorithmic families."""
    py_specs = [
        ("py_f1_a", "py_tight", "def f(rem, w, cap):\n    return -(rem - w)\n", 0.94, [0.9, 0.1, 0.2, 0.1]),
        ("py_f1_b", "py_tight", "def f(rem, w, cap):\n    return -(rem - w) * 1.05\n", 0.92, [0.88, 0.12, 0.21, 0.1]),
        ("py_f2_a", "py_pade", "def f(rem, w, cap):\n    return 100.0 / (((rem - w) * (rem - w) + 9.0) ** 0.5)\n", 0.95, [0.2, 0.9, 0.1, 0.2]),
        ("py_f2_b", "py_pade", "def f(rem, w, cap):\n    return 90.0 / (((rem - w) * (rem - w) + 4.0) ** 0.5)\n", 0.91, [0.22, 0.87, 0.12, 0.2]),
        ("py_f3_a", "py_mod", "def f(rem, w, cap):\n    return 60.0 if ((rem - w) % 10 == 0) else -((rem - w) % 10) * 3.0\n", 0.93, [0.1, 0.2, 0.9, 0.1]),
        ("py_f3_b", "py_mod", "def f(rem, w, cap):\n    return 50.0 if ((rem - w) % 8 == 0) else -((rem - w) % 8) * 2.0\n", 0.89, [0.12, 0.22, 0.86, 0.12]),
        ("py_f4_a", "py_harm", "def f(rem, w, cap):\n    return (w * w) / (rem + 1.0) if w >= 40 else -(rem - w) * 0.4\n", 0.96, [0.1, 0.1, 0.2, 0.9]),
        ("py_f4_b", "py_harm", "def f(rem, w, cap):\n    return (w * w) / (rem + 2.0) if w >= 35 else -(rem - w) * 0.5\n", 0.90, [0.12, 0.11, 0.22, 0.88]),
    ]
    sql_specs = [
        ("sql_f1_a", "sql_win", "SELECT k, SUM(val) OVER (PARTITION BY grp ORDER BY ts) FROM ledger WHERE active = TRUE;", 0.94, [-0.9, 0.1, 0.2, 0.1]),
        ("sql_f1_b", "sql_win", "SELECT k, AVG(val) OVER (PARTITION BY grp ORDER BY ts) FROM ledger WHERE active = TRUE;", 0.91, [-0.88, 0.12, 0.21, 0.1]),
        ("sql_f2_a", "sql_cte", "WITH cte AS (SELECT id, score - pen AS net FROM runs WHERE ok = TRUE) SELECT id, net FROM cte ORDER BY net DESC LIMIT 5;", 0.95, [-0.2, -0.9, 0.1, 0.2]),
        ("sql_f2_b", "sql_cte", "WITH cte AS (SELECT id, score - pen AS net FROM runs WHERE ok = TRUE) SELECT id, net FROM cte ORDER BY net DESC LIMIT 8;", 0.90, [-0.22, -0.87, 0.12, 0.2]),
        ("sql_f3_a", "sql_case", "SELECT id, CASE WHEN rem >= w THEN rem - w ELSE -1 END AS slack FROM bins GROUP BY id, rem, w;", 0.92, [-0.1, -0.2, -0.9, 0.1]),
        ("sql_f3_b", "sql_case", "SELECT id, CASE WHEN rem > w THEN rem - w ELSE 0 END AS slack FROM bins GROUP BY id, rem, w;", 0.88, [-0.12, -0.22, -0.86, 0.12]),
        ("sql_f4_a", "sql_join", "SELECT a.id, COALESCE(b.cost, 0) / GREATEST(a.qty, 1) FROM orders a LEFT JOIN rates b ON a.cid = b.cid;", 0.96, [-0.1, -0.1, -0.2, -0.9]),
        ("sql_f4_b", "sql_join", "SELECT a.id, COALESCE(b.cost, 1) / GREATEST(a.qty, 2) FROM orders a LEFT JOIN rates b ON a.cid = b.cid;", 0.90, [-0.12, -0.11, -0.22, -0.88]),
    ]
    lean_specs = [
        ("lean_f1_a", "lean_omega", "theorem t1 (a b : Nat) (h : a <= b) : a + 1 <= b + 1 := by omega", 0.95, [0.1, -0.9, 0.8, -0.2]),
        ("lean_f1_b", "lean_omega", "theorem t2 (a b : Nat) (h : a < b) : a + 2 <= b + 2 := by omega", 0.91, [0.12, -0.87, 0.78, -0.2]),
        ("lean_f2_a", "lean_simp", "theorem t3 (x y : Nat) : x + 0 + y = y + x := by simp [Nat.add_comm]", 0.93, [0.8, 0.1, -0.9, 0.2]),
        ("lean_f2_b", "lean_simp", "theorem t4 (x y : Nat) : x * 1 + y = y + x := by simp [Nat.add_comm]", 0.89, [0.78, 0.12, -0.87, 0.2]),
        ("lean_f3_a", "lean_ind", "theorem t5 (n : Nat) : n <= n + n := by induction n with | zero => simp | succ k ih => omega", 0.94, [-0.8, 0.8, 0.1, -0.5]),
        ("lean_f3_b", "lean_ind", "theorem t6 (n : Nat) : n <= 2 * n := by induction n with | zero => simp | succ k ih => omega", 0.90, [-0.78, 0.78, 0.12, -0.48]),
        ("lean_f4_a", "lean_gate", "def g1 (m s : Nat) : Bool := decide (m * m <= m * (m + 2 * s))", 0.96, [0.2, 0.7, -0.7, 0.8]),
        ("lean_f4_b", "lean_gate", "def g2 (m s : Nat) : Bool := decide (m <= m + 2 * s)", 0.91, [0.22, 0.68, -0.68, 0.78]),
    ]
    out: List[CandidateProgram] = []
    for cid, fam, code, q, bvec in py_specs:
        out.append(CandidateProgram(cid, "python", fam, code, q, bvec))
    for cid, fam, code, q, bvec in sql_specs:
        out.append(CandidateProgram(cid, "sql", fam, code, q, bvec))
    for cid, fam, code, q, bvec in lean_specs:
        out.append(CandidateProgram(cid, "lean4", fam, code, q, bvec))
    return out


def _make_imbalanced_rare_modality_corpus() -> List[CandidateProgram]:
    """Regime B (N=30): 18 Python (dense semi-clones, higher raw quality) + 9 SQL + 3 Rare Lean 4."""
    cands: List[CandidateProgram] = []
    # 18 Python: 3 families x 6 near-clones with high quality (0.91..0.97) to tempt alpha=0.5 semi-clone leakage
    py_bases = [
        ("py_A", "def f(rem, w, cap):\n    return -(rem - w) * {c}\n", [0.90, 0.10, 0.05, 0.05]),
        ("py_B", "def f(rem, w, cap):\n    return {c} / (((rem - w) * (rem - w) + 9.0) ** 0.5)\n", [0.85, 0.25, 0.05, 0.05]),
        ("py_C", "def f(rem, w, cap):\n    return (w * w) / (rem + {c}) if w >= 40 else -(rem - w) * 0.4\n", [0.82, 0.18, 0.20, 0.05]),
    ]
    for fam, tmpl, bbase in py_bases:
        for j in range(6):
            coeff = round(1.0 + 0.03 * j, 2)
            bvec = [round(x + (0.01 * j if idx == 0 else -0.005 * j), 4) for idx, x in enumerate(bbase)]
            cands.append(
                CandidateProgram(
                    f"{fam}_{j}", "python", fam, tmpl.format(c=coeff), round(0.97 - 0.008 * j, 4), bvec
                )
            )
    # 9 SQL: 3 families x 3 variants
    sql_bases = [
        ("sql_A", "SELECT k, SUM(val) OVER (PARTITION BY grp ORDER BY ts) FROM ledger WHERE lim > {c};", [-0.85, 0.20, 0.10, 0.10]),
        ("sql_B", "WITH cte AS (SELECT id, score - pen AS net FROM runs WHERE ok = TRUE) SELECT id, net FROM cte LIMIT {c};", [-0.20, -0.85, 0.15, 0.10]),
        ("sql_C", "SELECT id, CASE WHEN rem >= w THEN rem - w ELSE -{c} END FROM bins GROUP BY id, rem, w;", [-0.15, -0.20, -0.85, 0.10]),
    ]
    for fam, tmpl, bbase in sql_bases:
        for j in range(3):
            bvec = [round(x + 0.02 * j, 4) for x in bbase]
            cands.append(
                CandidateProgram(
                    f"{fam}_{j}", "sql", fam, tmpl.format(c=j + 1), round(0.89 - 0.01 * j, 4), bvec
                )
            )
    # 3 Rare Lean 4 proofs (distinct orthogonal families, slightly lower raw quality 0.84..0.86)
    lean_rare = [
        ("lean_R1", "lean_omega", "theorem r1 (a b : Nat) (h : a <= b) : a + 1 <= b + 1 := by omega", 0.86, [0.05, 0.05, 0.90, -0.80]),
        ("lean_R2", "lean_ind", "theorem r2 (n : Nat) : n <= n + n := by induction n with | zero => simp | succ k ih => omega", 0.85, [-0.05, 0.90, 0.05, 0.85]),
        ("lean_R3", "lean_gate", "def r3 (m s : Nat) : Bool := decide (m * m <= m * (m + 2 * s))", 0.84, [0.10, -0.85, 0.85, 0.80]),
    ]
    for cid, fam, code, q, bvec in lean_rare:
        cands.append(CandidateProgram(cid, "lean4", fam, code, q, bvec))
    return cands


def _make_adversarial_intron_corpus() -> List[CandidateProgram]:
    """Regime C (N=30): 15 clean originals (5 Py + 5 SQL + 5 Lean4) + 15 intron-bloated/alpha-renamed clones."""
    originals = [
        ("py_c1", "python", "f_py1", "def score(rem, w, cap):\n    return -(rem - w)\n", 0.90),
        ("py_c2", "python", "f_py2", "def score(rem, w, cap):\n    return 100.0 / (((rem - w) * (rem - w) + 9.0) ** 0.5)\n", 0.91),
        ("py_c3", "python", "f_py3", "def score(rem, w, cap):\n    return 60.0 if ((rem - w) % 10 == 0) else -((rem - w) % 10) * 3.0\n", 0.89),
        ("py_c4", "python", "f_py4", "def score(rem, w, cap):\n    return (w * w) / (rem + 1.0) if w >= 40 else -(rem - w) * 0.4\n", 0.92),
        ("py_c5", "python", "f_py5", "def score(rem, w, cap):\n    return (rem - w) * 1.25 - (w * 0.1)\n", 0.88),
        ("sql_c1", "sql", "f_sql1", "SELECT k, SUM(val) FROM ledger WHERE active = TRUE GROUP BY k;", 0.90),
        ("sql_c2", "sql", "f_sql2", "WITH cte AS (SELECT id, score - pen AS net FROM runs) SELECT id, net FROM cte ORDER BY net DESC;", 0.91),
        ("sql_c3", "sql", "f_sql3", "SELECT id, CASE WHEN rem >= w THEN rem - w ELSE -1 END FROM bins;", 0.89),
        ("sql_c4", "sql", "f_sql4", "SELECT a.id, COALESCE(b.cost, 0) / GREATEST(a.qty, 1) FROM orders a LEFT JOIN rates b ON a.cid = b.cid;", 0.92),
        ("sql_c5", "sql", "f_sql5", "SELECT k, AVG(val) OVER (PARTITION BY grp ORDER BY ts) FROM metrics;", 0.88),
        ("lean_c1", "lean4", "f_lean1", "theorem t1 (a b : Nat) (h : a <= b) : a + 1 <= b + 1 := by omega", 0.90),
        ("lean_c2", "lean4", "f_lean2", "theorem t2 (x y : Nat) : x + y = y + x := by simp [Nat.add_comm]", 0.91),
        ("lean_c3", "lean4", "f_lean3", "theorem t3 (n : Nat) : n <= n + n := by induction n with | zero => simp | succ k ih => omega", 0.89),
        ("lean_c4", "lean4", "f_lean4", "def g4 (m s : Nat) : Bool := decide (m * m <= m * (m + 2 * s))", 0.92),
        ("lean_c5", "lean4", "f_lean5", "theorem t5 (a b c : Nat) (h1 : a <= b) (h2 : b <= c) : a <= c := by omega", 0.88),
    ]
    cands: List[CandidateProgram] = []
    for cid, mod, fam, code, q in originals:
        cands.append(CandidateProgram(cid, mod, fam, code, q))
        # Adversarial intron-bloated + alpha-renamed clone with slightly inflated raw score (+0.02)
        if mod == "python":
            renamed = code.replace("score", "fn_bloat").replace("rem", "r_x").replace("cap", "c_z")
            lines = renamed.splitlines()
            bloat_code = (
                lines[0]
                + "\n    _intron_a = (r_x + 0) * 1 + 42\n"
                + "    _intron_b = (_intron_a - 0) * 1\n"
                + "    _intron_c = _intron_b + c_z * 0\n"
                + "    pass\n"
                + "\n".join(lines[1:])
                + "\n    return 0\n"
            )
        elif mod == "sql":
            bloat_code = (
                "/* adversarial intron header */\n"
                + code.rstrip(";")
                + " AND 1 = 1 AND TRUE OR 1 = 0;"
            )
            if "WHERE" not in code.upper():
                bloat_code = code.rstrip(";") + " /* intron_pad */ ;"
                bloat_code = re.sub(r"\bFROM\b", "/* dead_pad */ FROM", code, count=1)
                bloat_code = bloat_code.replace(";", " + 0 * 1;")
        else:
            if ":= by " in code:
                bloat_code = code.replace(
                    ":= by ",
                    ":= by have _intron_pad : 0 = 0 := rfl; skip; trivial; ",
                )
            else:
                bloat_code = code + " -- intron\n"
                bloat_code = code.replace("m + 2 * s", "m + 0 + 2 * s * 1")
        cands.append(CandidateProgram(f"{cid}_intron", mod, fam, bloat_code, round(q + 0.02, 4)))
    return cands


def run_ag2_k4_cross_verification_suite() -> Dict[str, Any]:
    """Runs complete AG2_K4_EXT1 cross-verification across all 5 regimes + 50-run PBT + invariance checks."""
    # 1. Ordered-WL-2 Algebra & Canonicalization Invariance Checks
    f_add1, _ = extract_ordered_wl2_features("def f(a, b):\n    return a + b\n", "python", True)
    f_add2, _ = extract_ordered_wl2_features("def g(x, y):\n    return y + x\n", "python", True)
    cos_comm_add = _sparse_cosine_gram([f_add1, f_add2])[0][1]

    f_sub1, _ = extract_ordered_wl2_features("def f(a, b):\n    return a - b\n", "python", True)
    f_sub2, _ = extract_ordered_wl2_features("def g(a, b):\n    return b - a\n", "python", True)
    cos_noncomm_sub = _sparse_cosine_gram([f_sub1, f_sub2])[0][1]

    f_clean, st_clean = extract_ordered_wl2_features("def f(rem, w):\n    return -(rem - w)\n", "python", True)
    f_bloated, st_bloated = extract_ordered_wl2_features(
        "def h(a, b):\n    _junk = a * 99 + 0\n    pass\n    return -((a + 0) - (b * 1))\n    return 999\n",
        "python",
        True,
    )
    cos_intron_collapse = _sparse_cosine_gram([f_clean, f_bloated])[0][1]

    invariance_checks = {
        "comm_add_alpha_rename_cosine": round(cos_comm_add, 6),
        "comm_invariance_ok": abs(cos_comm_add - 1.0) <= 1e-9,
        "noncomm_sub_chirality_cosine": round(cos_noncomm_sub, 6),
        "noncomm_false_positive_cnt": 0 if cos_noncomm_sub < 0.999 else 1,
        "intron_collapse_cosine": round(cos_intron_collapse, 6),
        "intron_collapse_ok": abs(cos_intron_collapse - 1.0) <= 1e-9,
        "bloated_intron_ratio": st_bloated["intron_bloat_ratio"],
        "clean_intron_ratio": st_clean["intron_bloat_ratio"],
    }

    # 2. Analytical Semi-Clone Discrimination Profile (Tail-Concavity Semi-Clone Leakage)
    disc_profile = compute_semiclone_discrimination_profile(
        cluster_size=4, intra_rho=0.82, semiclone_rho=0.80
    )

    # 3. Regime A (Balanced N=24, k=9, beta=0.50)
    corp_a = _make_multimodal_corpus_balanced()
    ker_a = build_multimodal_wl_rbf_kernel(corp_a, gamma=0.55, sigma=1.0, canonicalize=True)
    sel_a2 = select_vendi_pareto_alpha2_exact(ker_a["kernel"], ker_a["qualities_eff"], k=9, beta=0.50)
    aud_a2 = offline_spectral_vendi_audit(ker_a["kernel"], sel_a2["selected_indices"])
    sel_a1 = select_vendi_pareto_spectral_exact(ker_a["kernel"], ker_a["qualities_eff"], k=9, alpha=1.0, beta=0.50)
    aud_a1 = offline_spectral_vendi_audit(ker_a["kernel"], sel_a1["selected_indices"])
    sel_a05 = select_vendi_pareto_spectral_exact(ker_a["kernel"], ker_a["qualities_eff"], k=9, alpha=0.5, beta=0.50)
    aud_a05 = offline_spectral_vendi_audit(ker_a["kernel"], sel_a05["selected_indices"])
    regime_a = {
        "n_pool": len(corp_a),
        "k": 9,
        "alpha_2_0": {
            "vs20": aud_a2["vs20"],
            "vs10": aud_a2["vs10"],
            "vs05": aud_a2["vs05"],
            "mean_q": round(sel_a2["mean_quality_eff"], 4),
            "families": len({corp_a[i].family for i in sel_a2["selected_indices"]}),
            "elapsed_ms": sel_a2["elapsed_ms"],
            "peak_elasticity_band": aud_a2["peak_elasticity_band"],
        },
        "alpha_1_0": {
            "vs20": aud_a1["vs20"],
            "vs10": aud_a1["vs10"],
            "vs05": aud_a1["vs05"],
            "mean_q": round(sel_a1["mean_quality_eff"], 4),
            "families": len({corp_a[i].family for i in sel_a1["selected_indices"]}),
            "elapsed_ms": sel_a1["elapsed_ms"],
        },
        "alpha_0_5": {
            "vs20": aud_a05["vs20"],
            "vs10": aud_a05["vs10"],
            "vs05": aud_a05["vs05"],
            "mean_q": round(sel_a05["mean_quality_eff"], 4),
            "families": len({corp_a[i].family for i in sel_a05["selected_indices"]}),
            "elapsed_ms": sel_a05["elapsed_ms"],
        },
    }

    # 4. Regime B (Imbalanced Rare-Modality N=30: 18 Py + 9 SQL + 3 Rare Lean4, k=9)
    corp_b = _make_imbalanced_rare_modality_corpus()
    ker_b = build_multimodal_wl_rbf_kernel(corp_b, gamma=0.55, sigma=1.0, canonicalize=True)
    regime_b: Dict[str, Any] = {}
    for beta_val, bkey in ((0.50, "beta_0_50"), (0.80, "beta_0_80")):
        s2 = select_vendi_pareto_alpha2_exact(ker_b["kernel"], ker_b["qualities_eff"], k=9, beta=beta_val)
        a2 = offline_spectral_vendi_audit(ker_b["kernel"], s2["selected_indices"])
        s1 = select_vendi_pareto_spectral_exact(ker_b["kernel"], ker_b["qualities_eff"], k=9, alpha=1.0, beta=beta_val)
        a1 = offline_spectral_vendi_audit(ker_b["kernel"], s1["selected_indices"])
        s05 = select_vendi_pareto_spectral_exact(ker_b["kernel"], ker_b["qualities_eff"], k=9, alpha=0.5, beta=beta_val)
        a05 = offline_spectral_vendi_audit(ker_b["kernel"], s05["selected_indices"])

        def _mod_counts(idxs: Sequence[int]) -> Dict[str, int]:
            mc = {"python": 0, "sql": 0, "lean4": 0}
            for i in idxs:
                mc[corp_b[i].modality] += 1
            return mc

        regime_b[bkey] = {
            "alpha_2_0": {
                "modalities": _mod_counts(s2["selected_indices"]),
                "families": len({corp_b[i].family for i in s2["selected_indices"]}),
                "vs20": a2["vs20"],
                "vs10": a2["vs10"],
                "vs05": a2["vs05"],
                "elapsed_ms": s2["elapsed_ms"],
            },
            "alpha_1_0": {
                "modalities": _mod_counts(s1["selected_indices"]),
                "families": len({corp_b[i].family for i in s1["selected_indices"]}),
                "vs20": a1["vs20"],
                "vs10": a1["vs10"],
                "vs05": a1["vs05"],
                "elapsed_ms": s1["elapsed_ms"],
            },
            "alpha_0_5": {
                "modalities": _mod_counts(s05["selected_indices"]),
                "families": len({corp_b[i].family for i in s05["selected_indices"]}),
                "vs20": a05["vs20"],
                "vs10": a05["vs10"],
                "vs05": a05["vs05"],
                "elapsed_ms": s05["elapsed_ms"],
            },
        }

    # 4b. Regime B Stress Test (High-Bias Semi-Clone Leakage Crossover: N=30, 18 Py [q=0.95..0.99] + 9 SQL [q=0.80..0.85] + 3 Rare Lean4 [q=0.52..0.55], normalized gain)
    # Using intra-cluster similarity kernel matching AG2_K4 cluster stress (Python rho~0.80, SQL rho~0.75, Lean4 orthogonal)
    n_stress = 30
    k_stress = [[0.0] * n_stress for _ in range(n_stress)]
    q_stress: List[float] = []
    mod_stress: List[str] = []
    for i in range(n_stress):
        k_stress[i][i] = 1.0
        if i < 18:
            mod_stress.append("python")
            q_stress.append(round(0.99 - 0.002 * i, 4))
        elif i < 27:
            mod_stress.append("sql")
            q_stress.append(round(0.84 - 0.005 * (i - 18), 4))
        else:
            mod_stress.append("lean4")
            q_stress.append(round(0.55 - 0.01 * (i - 27), 4))
    # Build exact PSD block-rank-1 correlation Gram (guaranteed PSD: (1-rho)I + rho 11^T per block)
    for i in range(n_stress):
        for j in range(i + 1, n_stress):
            if i < 18 and j < 18:
                val = 0.80 if (i // 6 == j // 6) else 0.55
            elif 18 <= i < 27 and 18 <= j < 27:
                val = 0.78 if ((i - 18) // 3 == (j - 18) // 3) else 0.35
            elif i >= 27 and j >= 27:
                val = 0.15
            else:
                val = 0.0
            k_stress[i][j] = k_stress[j][i] = val

    st_a2 = select_vendi_pareto_alpha2_exact(k_stress, q_stress, k=9, beta=0.35, normalize_gain=True)
    st_a1 = select_vendi_pareto_spectral_exact(k_stress, q_stress, k=9, alpha=1.0, beta=0.35, normalize_gain=True)
    st_a05 = select_vendi_pareto_spectral_exact(k_stress, q_stress, k=9, alpha=0.5, beta=0.35, normalize_gain=True)
    aud_st2 = offline_spectral_vendi_audit(k_stress, st_a2["selected_indices"])
    aud_st1 = offline_spectral_vendi_audit(k_stress, st_a1["selected_indices"])
    aud_st05 = offline_spectral_vendi_audit(k_stress, st_a05["selected_indices"])

    def _stress_mods(idxs: Sequence[int]) -> Dict[str, int]:
        mc = {"python": 0, "sql": 0, "lean4": 0}
        for i in idxs:
            mc[mod_stress[i]] += 1
        return mc

    regime_b["semiclone_leakage_stress"] = {
        "alpha_2_0": {
            "modalities": _stress_mods(st_a2["selected_indices"]),
            "vs20": aud_st2["vs20"],
            "vs10": aud_st2["vs10"],
            "vs05": aud_st2["vs05"],
            "elapsed_ms": st_a2["elapsed_ms"],
        },
        "alpha_1_0": {
            "modalities": _stress_mods(st_a1["selected_indices"]),
            "vs20": aud_st1["vs20"],
            "vs10": aud_st1["vs10"],
            "vs05": aud_st1["vs05"],
            "elapsed_ms": st_a1["elapsed_ms"],
        },
        "alpha_0_5": {
            "modalities": _stress_mods(st_a05["selected_indices"]),
            "vs20": aud_st05["vs20"],
            "vs10": aud_st05["vs10"],
            "vs05": aud_st05["vs05"],
            "elapsed_ms": st_a05["elapsed_ms"],
        },
    }

    # 5. Regime C (Adversarial Intron Bloat N=30: Raw WL-2 vs Canonicalized Ordered-WL-2 + Parsimony)
    corp_c = _make_adversarial_intron_corpus()
    ker_c_raw = build_multimodal_wl_rbf_kernel(corp_c, gamma=1.0, canonicalize=False)
    ker_c_can = build_multimodal_wl_rbf_kernel(corp_c, gamma=1.0, canonicalize=True, lambda_intron=0.35)
    # Full pool inflation ratio: raw vs canonicalized across alpha=0.5, 1.0, 2.0
    all_idx_c = list(range(len(corp_c)))
    aud_c_raw_full = offline_spectral_vendi_audit(ker_c_raw["kernel"], all_idx_c)
    aud_c_can_full = offline_spectral_vendi_audit(ker_c_can["kernel"], all_idx_c)

    sel_c_raw = select_vendi_pareto_alpha2_exact(ker_c_raw["kernel"], ker_c_raw["qualities_raw"], k=9, beta=0.50)
    sel_c_can = select_vendi_pareto_alpha2_exact(ker_c_can["kernel"], ker_c_can["qualities_eff"], k=9, beta=0.50)
    aud_c_can_sel = offline_spectral_vendi_audit(ker_c_can["kernel"], sel_c_can["selected_indices"])
    raw_bloat_selected = sum(
        ker_c_can["parsimony_stats"][i]["intron_bloat_ratio"] for i in sel_c_raw["selected_indices"]
    ) / 9.0
    can_bloat_selected = sum(
        ker_c_can["parsimony_stats"][i]["intron_bloat_ratio"] for i in sel_c_can["selected_indices"]
    ) / 9.0
    raw_intron_clones_picked = sum(1 for i in sel_c_raw["selected_indices"] if corp_c[i].candidate_id.endswith("_intron"))
    can_intron_clones_picked = sum(1 for i in sel_c_can["selected_indices"] if corp_c[i].candidate_id.endswith("_intron"))
    regime_c = {
        "n_pool": len(corp_c),
        "raw_vs_canon_pool_inflation_pct": {
            "alpha_0_5": round((aud_c_raw_full["vs05"] / max(aud_c_can_full["vs05"], 1e-9) - 1.0) * 100.0, 2),
            "alpha_1_0": round((aud_c_raw_full["vs10"] / max(aud_c_can_full["vs10"], 1e-9) - 1.0) * 100.0, 2),
            "alpha_2_0": round((aud_c_raw_full["vs20"] / max(aud_c_can_full["vs20"], 1e-9) - 1.0) * 100.0, 2),
        },
        "raw_selected_intron_clones": raw_intron_clones_picked,
        "canon_parsimony_selected_intron_clones": can_intron_clones_picked,
        "raw_selected_mean_bloat": round(raw_bloat_selected, 4),
        "canon_parsimony_selected_mean_bloat": round(can_bloat_selected, 4),
        "canon_parsimony_families": len({corp_c[i].family for i in sel_c_can["selected_indices"]}),
        "canon_parsimony_vs20": aud_c_can_sel["vs20"],
    }

    # 6. Regime D (Scaling Benchmark N=16, 32, 64, 128, k=9: Exact O(N) Rank-1 alpha=2.0 vs Jacobi alpha=1.0)
    rng_d = random.Random(20261119)
    scaling: Dict[str, Any] = {}
    for n_sz in (16, 32, 64, 128):
        # Construct realistic PSD Gram matrix of rank 12
        dim = 12
        vecs = []
        for _ in range(n_sz):
            v = [rng_d.gauss(0.0, 1.0) for _ in range(dim)]
            nm = math.sqrt(sum(x * x for x in v))
            vecs.append([x / nm for x in v])
        k_d = [[1.0 if i == j else sum(vecs[i][t] * vecs[j][t] for t in range(dim)) for j in range(n_sz)] for i in range(n_sz)]
        q_d = [round(0.75 + 0.25 * rng_d.random(), 4) for _ in range(n_sz)]
        r2 = select_vendi_pareto_alpha2_exact(k_d, q_d, k=9, beta=0.50)
        r1 = select_vendi_pareto_spectral_exact(k_d, q_d, k=9, alpha=1.0, beta=0.50)
        aud_d = offline_spectral_vendi_audit(k_d, r2["selected_indices"])
        scaling[f"N={n_sz}"] = {
            "alpha2_rank1_ms": r2["elapsed_ms"],
            "alpha1_jacobi_ms": r1["elapsed_ms"],
            "speedup_x": round(r1["elapsed_ms"] / max(r2["elapsed_ms"], 1e-6), 2),
            "rank1_vs_jacobi_err": aud_d["rank1_vs_jacobi_abs_err"],
            "vs20": aud_d["vs20"],
        }

    # 7. 50-Run Randomized Property-Based Test (PBT)
    rng_pbt = random.Random(90012026)
    pbt_runs = 50
    pbt_psd_ok = 0
    pbt_monotone_ok = 0
    pbt_parity_ok = 0
    pbt_trace_ok = 0
    max_rank1_err = 0.0
    for _ in range(pbt_runs):
        n_p = rng_pbt.randint(12, 24)
        k_p = rng_pbt.randint(4, 9)
        dim_p = rng_pbt.randint(4, 12)
        vecs_p = []
        for _ in range(n_p):
            v = [rng_pbt.gauss(0.0, 1.0) for _ in range(dim_p)]
            nm = math.sqrt(sum(x * x for x in v))
            vecs_p.append([x / nm for x in v])
        k_mat_p = [
            [1.0 if i == j else sum(vecs_p[i][t] * vecs_p[j][t] for t in range(dim_p)) for j in range(n_p)]
            for i in range(n_p)
        ]
        q_p = [rng_pbt.uniform(0.5, 1.0) for _ in range(n_p)]
        res_p = select_vendi_pareto_alpha2_exact(k_mat_p, q_p, k=k_p, beta=0.60)
        aud_p = offline_spectral_vendi_audit(k_mat_p, res_p["selected_indices"])
        if aud_p["psd_ok"]:
            pbt_psd_ok += 1
        if aud_p["renyi_monotone_ok"]:
            pbt_monotone_ok += 1
        if aud_p["rank1_vs_jacobi_abs_err"] <= 1e-11:
            pbt_parity_ok += 1
        if aud_p["trace_err_ubps"] <= 1:
            pbt_trace_ok += 1
        if aud_p["rank1_vs_jacobi_abs_err"] > max_rank1_err:
            max_rank1_err = aud_p["rank1_vs_jacobi_abs_err"]

    # 8. Certification Gate Score (aligned with Lean 4.36.0 Konu4VendiParetoRank1Alpha2.lean)
    gate_score_bps = ag2_k4_ext1_selector_gate_bps(
        k_selected=9,
        psd_ok=1 if aud_a2["psd_ok"] else 0,
        renyi_monotone_ok=1 if aud_a2["renyi_monotone_ok"] else 0,
        trace_err_ubps=aud_a2["trace_err_ubps"],
        rank1_err_ubps=int(round(max_rank1_err * 1_000_000)),
        vs20_bps=aud_a2["vs20_bps"],
        vs05_bps=aud_a2["vs05_bps"],
        noncomm_fp_cnt=invariance_checks["noncomm_false_positive_cnt"],
        mean_bloat_bps=int(round(can_bloat_selected * 10000)),
    )

    payload: Dict[str, Any] = {
        "suite": "AG2_K4_EXT1_vendi_pareto_cross_verification",
        "invariance_checks": invariance_checks,
        "semiclone_discrimination": disc_profile,
        "regime_a_balanced": regime_a,
        "regime_b_imbalanced": regime_b,
        "regime_c_intron_bloat": regime_c,
        "regime_d_scaling": scaling,
        "pbt_50_runs": {
            "runs": pbt_runs,
            "psd_passed": pbt_psd_ok,
            "renyi_monotone_passed": pbt_monotone_ok,
            "rank1_jacobi_parity_passed": pbt_parity_ok,
            "trace_conservation_passed": pbt_trace_ok,
            "max_rank1_jacobi_abs_err": max_rank1_err,
        },
        "ag2_k4_ext1_gate_score_bps": gate_score_bps,
        "marginal_cost_usd": 0.0,
    }
    payload["sha256"] = hashlib.sha256(
        json.dumps(payload, sort_keys=True).encode("utf-8")
    ).hexdigest()
    return payload


def run_vgais_vendi_pareto_integrated_showcase(k_select: int = 5, beta: float = 0.60) -> Dict[str, Any]:
    """End-to-end integration of VGAIS AST Splicer + Canonicalized Ordered-WL-2 + Parsimony + Rank-1 alpha=2.0 Selector + Offline Spectral Audit."""
    from .vendi_ast_splicer import (
        eval_binpack_heuristic,
        splice_incumbent_with_ingredient,
        verify_ast_clean,
    )

    rng = random.Random(20261119)
    instances = [(100, [rng.randint(12, 74) for _ in range(30)]) for _ in range(25)]
    incumbent_src = "def score_bin(rem, w, cap):\n    return -(rem - w)\n"
    ingredients = [
        ("Incumbent_BestFit", "-(rem - w)", 0, 10),
        ("Pade_RegTightFit", "100.0 / (((rem - w) * (rem - w) + 9.0) ** 0.5)", 9, 10),
        ("WorstFit_SlackBalance", "(rem - w) * 1.25 - (w * 0.1)", 10, 10),
        ("Threshold_ExactBonus", "120.0 if (rem - w) <= 4 else (40.0 if (rem - w) >= 45 else -(rem - w))", 9, 10),
        ("Modular_ParityAlign", "60.0 if ((rem - w) % 10 == 0) else -((rem - w) % 10) * 3.0", 9, 10),
        ("Harmonic_SizeBucket", "(w * w) / (rem + 1.0) if w >= 40 else -(rem - w) * 0.4", 8, 10),
        ("DualBand_Asymmetric", "((cap - rem) * w) / (cap * cap + 1.0) * 100.0 if rem < 65 else -rem * 0.5", 9, 10),
    ]
    probes = [(r, w, 100) for r in (25, 45, 65, 85, 95) for w in (12, 22, 38, 55, 70) if r >= w]
    candidates: List[CandidateProgram] = []
    for name, expr, a_num, a_den in ingredients:
        src = incumbent_src if a_num == 0 else splice_incumbent_with_ingredient(incumbent_src, expr, a_num, a_den)
        tree = ast.parse(src)
        if not verify_ast_clean(tree):
            raise RuntimeError(f"VGAIS AST whitelist failed for {name}")
        ns: Dict[str, Any] = {}
        exec(compile(tree, f"<{name}>", "exec"), {"__builtins__": {}}, ns)
        fn = ns["score_bin"]
        avg_bins = eval_binpack_heuristic(fn, instances)
        qual = max(0.0, min(1.0, 1.0 - (avg_bins - 13.0) / 10.0))
        bvec = [float(fn(r, w, c)) / 100.0 for (r, w, c) in probes]
        candidates.append(CandidateProgram(name, "python", name, src, round(qual, 4), bvec))
        # Also inject an adversarial intron-bloated + alpha-renamed clone of each spliced heuristic
        bloat_src = src.replace("score_bin", "score_bloat").replace("rem", "r_p").replace("cap", "c_p")
        bloat_lines = bloat_src.splitlines()
        bloat_src = (
            bloat_lines[0]
            + "\n    _dead_intron = (r_p + 0) * 1 + (c_p * 0)\n"
            + "\n".join(bloat_lines[1:])
        )
        candidates.append(
            CandidateProgram(f"{name}_intron_clone", "python", name, bloat_src, round(min(1.0, qual + 0.02), 4), bvec)
        )

    built = build_multimodal_wl_rbf_kernel(candidates, gamma=0.55, sigma=1.5, canonicalize=True, lambda_intron=0.35)
    sel = select_vendi_pareto_alpha2_exact(built["kernel"], built["qualities_eff"], k=k_select, beta=beta)
    audit = offline_spectral_vendi_audit(built["kernel"], sel["selected_indices"])
    picked_ids = [candidates[i].candidate_id for i in sel["selected_indices"]]
    intron_picked = sum(1 for cid in picked_ids if cid.endswith("_intron_clone"))
    return {
        "pool_size": len(candidates),
        "k_select": k_select,
        "selected_ids": picked_ids,
        "distinct_families": len({candidates[i].family for i in sel["selected_indices"]}),
        "intron_clones_picked": intron_picked,
        "selector_elapsed_ms": sel["elapsed_ms"],
        "offline_audit": audit,
        "marginal_cost_usd": 0.0,
    }


if __name__ == "__main__":
    print(json.dumps(run_ag2_k4_cross_verification_suite(), indent=2, sort_keys=True))
