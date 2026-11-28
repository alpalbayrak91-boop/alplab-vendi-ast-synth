#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (github.com/alpalbayrak91-boop)
# SPDX-License-Identifier: MIT
"""Core engine for alplab-vendi-ast-synth v3.1.0: Strict-Int Gate, Allowlist AST Guard,
Closure-Compiled Zero-Exec PureASTBoundedEvaluator, EGraphFegIaISplicerV31.
KURAL-3 compliant: 0 chr(36), USD only.
"""
from __future__ import annotations

import ast
import copy
import hashlib
import json
import math
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple


def konu4_egraph_bhdago_multievoskill_v31_gate_bps(
    egraph_dag_contract_ok: Any,
    cloudrun_sarif_aws_kural3_ok: Any,
    dual_vendi_min_milli: Any,
    coev_id_gain_bps: Any,
    multievo_ood_score_bps: Any,
) -> int:
    """5-arg strict-int (0-import/0-Call/0-Attribute/0-Try/0-loop/0-chr36) clamp-free
    fail-closed supermodular certification gate in [-30000..9120] bps."""
    if (
        egraph_dag_contract_ok is None
        or cloudrun_sarif_aws_kural3_ok is None
        or dual_vendi_min_milli is None
        or coev_id_gain_bps is None
        or multievo_ood_score_bps is None
        or egraph_dag_contract_ok is True
        or egraph_dag_contract_ok is False
        or cloudrun_sarif_aws_kural3_ok is True
        or cloudrun_sarif_aws_kural3_ok is False
        or dual_vendi_min_milli is True
        or dual_vendi_min_milli is False
        or coev_id_gain_bps is True
        or coev_id_gain_bps is False
        or multievo_ood_score_bps is True
        or multievo_ood_score_bps is False
    ):
        return -30000
    if (
        egraph_dag_contract_ok < 0
        or egraph_dag_contract_ok > 1
        or cloudrun_sarif_aws_kural3_ok < 0
        or cloudrun_sarif_aws_kural3_ok > 1
        or dual_vendi_min_milli < 0
        or dual_vendi_min_milli > 10000
        or coev_id_gain_bps < 0
        or coev_id_gain_bps > 3000
        or multievo_ood_score_bps < 0
        or multievo_ood_score_bps > 10000
    ):
        return -29000
    if (
        egraph_dag_contract_ok != 1
        or cloudrun_sarif_aws_kural3_ok != 1
        or dual_vendi_min_milli < 3000
        or coev_id_gain_bps < 120
        or multievo_ood_score_bps < 9000
    ):
        return -26000
    u1 = (dual_vendi_min_milli - 3000) // 350
    u2 = (coev_id_gain_bps - 120) // 144
    u3 = (multievo_ood_score_bps - 9000) // 50
    return 4200 + 40 * u1 + 44 * u2 + 42 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)


ALLOWED_SAFE_BUILTINS_V31: Dict[str, Callable[..., Any]] = {
    "abs": abs, "min": min, "max": max, "float": float, "int": int, "round": round,
}
ALLOWED_MATH_ATTRS_V31: Dict[str, Callable[..., float]] = {
    "tanh": math.tanh, "exp": math.exp, "log": math.log, "sqrt": math.sqrt,
    "sin": math.sin, "cos": math.cos, "hypot": math.hypot,
}
REQUIRED_VERON_PARAMS: Tuple[str, ...] = (
    "d_km", "load_ratio", "urgency", "volatility", "reserve_floor_usd", "ceiling_cap_usd",
)
STRICT_CSP3_HEADERS: Dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
}
CLOUDRUN_MAX_BODY_BYTES_V31 = 262_144
ANCHOR_TRUNK_CODE_V31 = (
    "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
    "    span = ceiling_cap_usd - reserve_floor_usd\n"
    "    quote = reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility)\n"
    "    return max(reserve_floor_usd, min(ceiling_cap_usd, quote))\n"
)
REGIME_GATE_LIBRARY_V31: Dict[str, str] = {
    "cliff51_tanh": "1.0 if d_km <= 88.0 else 0.0",
    "crunch_poly": "1.0 if load_ratio > 0.68 else 0.0",
    "coldtail_root": "1.0 if urgency > 0.62 else 0.0",
    "backhaul_inv": "0.0",
    "rational_pade": "0.20 if (load_ratio > 0.78 and urgency > 0.72) else 0.0",
    "log_barrier": "0.18 if (load_ratio > 0.80 and urgency > 0.74) else 0.0",
    "piecewise_hinge": "0.20 if (load_ratio + urgency > 1.40) else 0.0",
    "generalist_clone": "0.0",
}

ALLOWED_AST_NODE_TYPES_V31 = (
    ast.Module, ast.FunctionDef, ast.arguments, ast.arg, ast.Assign, ast.Return,
    ast.If, ast.IfExp, ast.Expr, ast.BinOp, ast.UnaryOp, ast.BoolOp, ast.Compare,
    ast.Call, ast.Attribute, ast.Name, ast.Constant, ast.Load, ast.Store,
    ast.Add, ast.Sub, ast.Mult, ast.Div, ast.FloorDiv, ast.Mod, ast.Pow, ast.BitXor,
    ast.UAdd, ast.USub, ast.And, ast.Or, ast.Not, ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE,
)


def assert_kural3_clean_v31(text: str) -> None:
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: literal ASCII 36 detected.")


def jcs_canonical_bytes_v31(obj: Any) -> bytes:
    payload = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    assert_kural3_clean_v31(payload)
    return payload.encode("utf-8")


def jcs_sha256_hex_v31(obj: Any) -> str:
    return hashlib.sha256(jcs_canonical_bytes_v31(obj)).hexdigest()


def check_candidate_ast_safety_v31(source_code: str, max_ast_nodes: int = 850, max_pow_abs_exp: float = 16.0) -> Tuple[bool, List[str]]:
    if not isinstance(source_code, str) or not source_code.strip():
        return False, ["PG-BHDAGO-001_EMPTY_SOURCE"]
    if chr(36) in source_code:
        return False, ["PG-BHDAGO-002_KURAL3_CHR36"]
    try:
        tree = ast.parse(source_code)
    except SyntaxError:
        return False, ["PG-BHDAGO-001_SYNTAX_ERROR"]
    errors: List[str] = []
    fn_defs: Dict[str, ast.FunctionDef] = {}
    for top in tree.body:
        if not isinstance(top, ast.FunctionDef):
            errors.append(f"PG-BHDAGO-001_TOPLEVEL_NON_FN:{type(top).__name__}")
        else:
            if top.name in fn_defs:
                errors.append(f"PG-BHDAGO-001_DUPLICATE_FN:{top.name}")
            fn_defs[top.name] = top
    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if node_count > max_ast_nodes:
            errors.append("PG-BHDAGO-001_MAX_NODES_EXCEEDED")
            break
        if not isinstance(node, ALLOWED_AST_NODE_TYPES_V31):
            errors.append(f"PG-BHDAGO-001_FORBIDDEN_NODE:{type(node).__name__}")
            continue
        if isinstance(node, ast.Name) and node.id.startswith("__"):
            errors.append(f"PG-BHDAGO-001_DUNDER_NAME:{node.id}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.Constant) and isinstance(node.right.value, (int, float)):
                if abs(float(node.right.value)) > max_pow_abs_exp:
                    errors.append("PG-BHDAGO-001_POW_EXPONENT_BOUND")
            elif isinstance(node.right, ast.BinOp) and isinstance(node.right.op, ast.Pow):
                errors.append("PG-BHDAGO-001_NESTED_POW_BOMB")
        if isinstance(node, ast.Call):
            if node.keywords:
                errors.append("PG-BHDAGO-001_CALL_KEYWORDS_FORBIDDEN")
            if isinstance(node.func, ast.Name):
                fname = node.func.id
                if fname not in ALLOWED_SAFE_BUILTINS_V31 and fname not in fn_defs:
                    errors.append(f"PG-BHDAGO-001_UNLISTED_CALL:{fname}")
            elif isinstance(node.func, ast.Attribute):
                if not (isinstance(node.func.value, ast.Name) and node.func.value.id == "math" and node.func.attr in ALLOWED_MATH_ATTRS_V31):
                    errors.append("PG-BHDAGO-001_UNLISTED_ATTR_CALL")
            else:
                errors.append("PG-BHDAGO-001_DYNAMIC_CALL_FORBIDDEN")
    call_graph: Dict[str, Set[str]] = {fn_name: set() for fn_name in fn_defs}
    for fn_name, fn_node in fn_defs.items():
        for sub in ast.walk(fn_node):
            if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id in fn_defs:
                call_graph[fn_name].add(sub.func.id)
    visiting: Set[str] = set()
    visited: Set[str] = set()
    def _has_cycle(u: str) -> bool:
        visiting.add(u)
        for v in call_graph.get(u, ()):
            if v in visiting or (v not in visited and _has_cycle(v)):
                return True
        visiting.remove(u)
        visited.add(u)
        return False
    for fn_name in fn_defs:
        if fn_name not in visited and _has_cycle(fn_name):
            errors.append("PG-BHDAGO-001_RECURSIVE_CALL_GRAPH")
            break
    return (len(errors) == 0), errors


class PureASTBoundedEvaluator:
    """Fast closure-compiled zero-exec/zero-eval pure AST evaluator."""
    def __init__(self, source_code: str, entrypoint: str = "veron_dispatch_quote", max_steps: int = 1024) -> None:
        ok, errs = check_candidate_ast_safety_v31(source_code)
        if not ok:
            raise ValueError(f"Unsafe candidate AST: {errs}")
        tree = ast.parse(source_code)
        fn_nodes = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
        if entrypoint not in fn_nodes:
            raise ValueError(f"Missing entrypoint {entrypoint}")
        self.compiled_fns: Dict[str, Callable[[Sequence[Any]], Any]] = {}
        for fname, fnode in fn_nodes.items():
            self.compiled_fns[fname] = self._compile_fn(fnode)
        self._entry = self.compiled_fns[entrypoint]

    def __call__(self, *args: float) -> float:
        return float(self._entry([float(x) for x in args]))

    def _compile_fn(self, fn_node: ast.FunctionDef) -> Callable[[Sequence[Any]], Any]:
        pnames = tuple(a.arg for a in fn_node.args.args)
        block_fn = self._compile_block(fn_node.body)
        def _run(cargs: Sequence[Any]) -> Any:
            env = dict(zip(pnames, cargs))
            val, done = block_fn(env)
            if not done:
                raise ValueError("Missing return")
            return val
        return _run

    def _compile_block(self, stmts: Sequence[ast.stmt]) -> Callable[[Dict[str, Any]], Tuple[Any, bool]]:
        ops: List[Callable[[Dict[str, Any]], Optional[Tuple[Any, bool]]]] = []
        for st in stmts:
            if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                continue
            if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                tname = st.targets[0].id
                ef = self._compile_expr(st.value)
                ops.append(lambda env, tn=tname, f=ef: (env.__setitem__(tn, f(env)), None)[1])
            elif isinstance(st, ast.If):
                tf = self._compile_expr(st.test)
                bf = self._compile_block(st.body)
                of = self._compile_block(st.orelse)
                def _if_op(env: Dict[str, Any], t=tf, b=bf, o=of) -> Optional[Tuple[Any, bool]]:
                    val, done = b(env) if bool(t(env)) else o(env)
                    return (val, True) if done else None
                ops.append(_if_op)
            elif isinstance(st, ast.Return):
                rf = self._compile_expr(st.value) if st.value is not None else (lambda _e: 0.0)
                ops.append(lambda env, f=rf: (f(env), True))
        def _exec(env: Dict[str, Any]) -> Tuple[Any, bool]:
            for op in ops:
                r = op(env)
                if r is not None:
                    return r
            return 0.0, False
        return _exec

    def _compile_expr(self, node: ast.AST) -> Callable[[Dict[str, Any]], Any]:
        if isinstance(node, ast.Constant):
            v = node.value
            return lambda _env, val=v: val
        if isinstance(node, ast.Name):
            nid = node.id
            return lambda env, k=nid: env[k]
        if isinstance(node, ast.UnaryOp):
            of = self._compile_expr(node.operand)
            if isinstance(node.op, ast.USub): return lambda env, f=of: -f(env)
            if isinstance(node.op, ast.UAdd): return lambda env, f=of: +f(env)
            return lambda env, f=of: not bool(f(env))
        if isinstance(node, ast.BinOp):
            lf, rf = self._compile_expr(node.left), self._compile_expr(node.right)
            if isinstance(node.op, ast.Add): return lambda env, l=lf, r=rf: l(env) + r(env)
            if isinstance(node.op, ast.Sub): return lambda env, l=lf, r=rf: l(env) - r(env)
            if isinstance(node.op, ast.Mult): return lambda env, l=lf, r=rf: l(env) * r(env)
            if isinstance(node.op, ast.Div): return lambda env, l=lf, r=rf: l(env) / r(env)
            if isinstance(node.op, ast.FloorDiv): return lambda env, l=lf, r=rf: l(env) // r(env)
            if isinstance(node.op, ast.Mod): return lambda env, l=lf, r=rf: l(env) % r(env)
            if isinstance(node.op, ast.BitXor): return lambda env, l=lf, r=rf: int(l(env)) ^ int(r(env))
            if isinstance(node.op, ast.Pow):
                def _pow(env: Dict[str, Any], l=lf, r=rf) -> Any:
                    rv = r(env)
                    if abs(float(rv)) > 16.0: raise ValueError("Pow bound")
                    return l(env) ** rv
                return _pow
        if isinstance(node, ast.IfExp):
            tf, bf, of = self._compile_expr(node.test), self._compile_expr(node.body), self._compile_expr(node.orelse)
            return lambda env, t=tf, b=bf, o=of: b(env) if bool(t(env)) else o(env)
        if isinstance(node, ast.BoolOp):
            vfs = [self._compile_expr(v) for v in node.values]
            if isinstance(node.op, ast.And):
                return lambda env, fs=vfs: all(bool(f(env)) for f in fs)
            return lambda env, fs=vfs: any(bool(f(env)) for f in fs)
        if isinstance(node, ast.Compare) and len(node.ops) == 1:
            lf, rf = self._compile_expr(node.left), self._compile_expr(node.comparators[0])
            op = node.ops[0]
            if isinstance(op, ast.Lt): return lambda env, l=lf, r=rf: l(env) < r(env)
            if isinstance(op, ast.LtE): return lambda env, l=lf, r=rf: l(env) <= r(env)
            if isinstance(op, ast.Gt): return lambda env, l=lf, r=rf: l(env) > r(env)
            if isinstance(op, ast.GtE): return lambda env, l=lf, r=rf: l(env) >= r(env)
            if isinstance(op, ast.Eq): return lambda env, l=lf, r=rf: l(env) == r(env)
            return lambda env, l=lf, r=rf: l(env) != r(env)
        if isinstance(node, ast.Call):
            afs = [self._compile_expr(a) for a in node.args]
            if isinstance(node.func, ast.Name):
                fn = node.func.id
                if fn in ALLOWED_SAFE_BUILTINS_V31:
                    bf = ALLOWED_SAFE_BUILTINS_V31[fn]
                    return lambda env, f=bf, a=afs: f(*[x(env) for x in a])
                return lambda env, k=fn, a=afs: self.compiled_fns[k]([x(env) for x in a])
            if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                mf = ALLOWED_MATH_ATTRS_V31[node.func.attr]
                return lambda env, f=mf, a=afs: f(*[x(env) for x in a])
        raise ValueError(f"Unsupported AST expr: {type(node).__name__}")


_PURE_FN_CACHE_V31: Dict[str, Optional[PureASTBoundedEvaluator]] = {}


def compile_pure_veron_fn_v31(source_code: str, entrypoint: str = "veron_dispatch_quote") -> Optional[PureASTBoundedEvaluator]:
    if entrypoint == "veron_dispatch_quote" and source_code in _PURE_FN_CACHE_V31:
        return _PURE_FN_CACHE_V31[source_code]
    try:
        ev = PureASTBoundedEvaluator(source_code, entrypoint=entrypoint)
    except Exception:
        ev = None
    if entrypoint == "veron_dispatch_quote" and len(_PURE_FN_CACHE_V31) < 4096:
        _PURE_FN_CACHE_V31[source_code] = ev
    return ev


class EGraphFegIaISplicerV31:
    QUANT_DIGITS = 9
    ZERO_EPS = 1e-9

    @classmethod
    def _qnum(cls, val: float | int) -> float | int:
        fv = float(val)
        if abs(fv) < cls.ZERO_EPS:
            return 0
        rv = round(fv, cls.QUANT_DIGITS)
        return int(round(rv)) if abs(rv - round(rv)) < cls.ZERO_EPS else rv

    @classmethod
    def inline_function_to_expr(cls, source_code: str, entrypoint: str = "veron_dispatch_quote") -> Tuple[ast.AST, Tuple[str, ...]]:
        try:
            tree = ast.parse(source_code, mode="eval")
            return tree.body, ("x", "y")
        except SyntaxError:
            pass
        mod = ast.parse(source_code)
        fn_map = {n.name: n for n in mod.body if isinstance(n, ast.FunctionDef)}
        if not fn_map:
            if len(mod.body) == 1 and isinstance(mod.body[0], ast.Expr):
                return mod.body[0].value, ("x", "y")
            raise ValueError("No FunctionDef or Expr found")
        target_fn = fn_map.get(entrypoint) or next(iter(fn_map.values()))
        params = tuple(a.arg for a in target_fn.args.args)
        def _subst(expr: ast.AST, env: Mapping[str, ast.AST]) -> ast.AST:
            if isinstance(expr, ast.Name) and expr.id in env:
                return copy.deepcopy(env[expr.id])
            if isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name) and expr.func.id in fn_map:
                callee = fn_map[expr.func.id]
                c_env = dict(zip([a.arg for a in callee.args.args], [_subst(a, env) for a in expr.args]))
                return _inline_stmts(callee.body, c_env)
            cp = copy.copy(expr)
            for field, val in ast.iter_fields(cp):
                if isinstance(val, ast.AST):
                    setattr(cp, field, _subst(val, env))
                elif isinstance(val, list):
                    setattr(cp, field, [_subst(x, env) if isinstance(x, ast.AST) else x for x in val])
            return cp
        def _inline_stmts(stmts: Sequence[ast.stmt], env: Dict[str, ast.AST]) -> ast.AST:
            cur_env = dict(env)
            for idx, st in enumerate(stmts):
                if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                    continue
                if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                    cur_env[st.targets[0].id] = _subst(st.value, cur_env)
                elif isinstance(st, ast.If):
                    rem = stmts[idx + 1 :]
                    return ast.IfExp(test=_subst(st.test, cur_env), body=_inline_stmts(list(st.body) + list(rem), dict(cur_env)), orelse=_inline_stmts(list(st.orelse) + list(rem), dict(cur_env)))
                elif isinstance(st, ast.Return) and st.value is not None:
                    return _subst(st.value, cur_env)
            raise ValueError("Function body missing terminal Return")
        return _inline_stmts(target_fn.body, {}), params

    @classmethod
    def expr_to_sexpr(cls, node: ast.AST, param_map: Mapping[str, int]) -> Tuple[Any, ...]:
        if isinstance(node, ast.Constant) and not isinstance(node.value, bool):
            return ("Const", cls._qnum(node.value))
        if isinstance(node, ast.Name):
            return ("Param", param_map[node.id]) if node.id in param_map else ("FreeVar", node.id)
        if isinstance(node, ast.UnaryOp):
            if isinstance(node.op, ast.USub): return ("Neg", cls.expr_to_sexpr(node.operand, param_map))
            if isinstance(node.op, ast.UAdd): return cls.expr_to_sexpr(node.operand, param_map)
            if isinstance(node.op, ast.Not): return ("Not", cls.expr_to_sexpr(node.operand, param_map))
        if isinstance(node, ast.BinOp):
            op_map = {ast.Add: "Add", ast.Sub: "Sub", ast.Mult: "Mul", ast.Div: "Div", ast.FloorDiv: "FDiv", ast.Mod: "Mod", ast.Pow: "Pow", ast.BitXor: "Xor"}
            return (op_map[type(node.op)], cls.expr_to_sexpr(node.left, param_map), cls.expr_to_sexpr(node.right, param_map))
        if isinstance(node, ast.IfExp):
            return ("IfExp", cls.expr_to_sexpr(node.test, param_map), cls.expr_to_sexpr(node.body, param_map), cls.expr_to_sexpr(node.orelse, param_map))
        if isinstance(node, ast.Compare) and len(node.ops) == 1:
            op_t = type(node.ops[0])
            lhs, rhs = cls.expr_to_sexpr(node.left, param_map), cls.expr_to_sexpr(node.comparators[0], param_map)
            if op_t is ast.Gt: return ("Lt", rhs, lhs)
            if op_t is ast.GtE: return ("LtE", rhs, lhs)
            cmp_map = {ast.Lt: "Lt", ast.LtE: "LtE", ast.Eq: "Eq", ast.NotEq: "NotEq"}
            if op_t in (ast.Eq, ast.NotEq) and repr(rhs) < repr(lhs): lhs, rhs = rhs, lhs
            return (cmp_map[op_t], lhs, rhs)
        if isinstance(node, ast.BoolOp):
            btag = "And" if isinstance(node.op, ast.And) else "Or"
            items = sorted({cls.expr_to_sexpr(v, param_map) for v in node.values}, key=repr)
            return items[0] if len(items) == 1 else (btag,) + tuple(items)
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                fn = node.func.id
                if fn == "float": return cls.expr_to_sexpr(node.args[0], param_map)
                if fn in ("min", "max"): return (("Min" if fn == "min" else "Max"),) + tuple(cls.expr_to_sexpr(a, param_map) for a in node.args)
                return ("Call", fn) + tuple(cls.expr_to_sexpr(a, param_map) for a in node.args)
            if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name):
                return ("Call", f"{node.func.value.id}.{node.func.attr}") + tuple(cls.expr_to_sexpr(a, param_map) for a in node.args)
        raise ValueError(f"Unsupported AST node in EGraphV31: {type(node).__name__}")

    @classmethod
    def _split_coeff(cls, term: Tuple[Any, ...]) -> Tuple[float | int, Tuple[Any, ...]]:
        if term[0] == "Neg":
            c, base = cls._split_coeff(term[1])
            return (cls._qnum(-c), base)
        if term[0] == "Mul":
            coeff: float | int = 1
            rest: List[Tuple[Any, ...]] = []
            for f in term[1:]:
                if f[0] == "Const":
                    coeff = cls._qnum(coeff * f[1])
                else:
                    rest.append(f)
            if not rest:
                return (coeff, ("Const", 1))
            if len(rest) == 1:
                return (coeff, rest[0])
            rest.sort(key=repr)
            return (coeff, ("Mul",) + tuple(rest))
        return (1, term)

    @staticmethod
    def _flatten_ac(op: str, args: Sequence[Tuple[Any, ...]]) -> List[Tuple[Any, ...]]:
        out: List[Tuple[Any, ...]] = []
        for item in args:
            if item[0] == op:
                out.extend(item[1:])
            else:
                out.append(item)
        return out

    @classmethod
    def egraph_saturate(cls, e: Tuple[Any, ...]) -> Tuple[Any, ...]:
        tag = e[0]
        if tag in ("Const", "Param", "FreeVar"):
            return ("Const", cls._qnum(e[1])) if tag == "Const" else e
        if tag == "Neg":
            a = cls.egraph_saturate(e[1])
            if a[0] == "Neg": return a[1]
            if a[0] == "Const": return ("Const", cls._qnum(-a[1]))
            return cls.egraph_saturate(("Mul", ("Const", -1), a))
        if tag == "Sub":
            return cls.egraph_saturate(("Add", e[1], ("Neg", e[2])))
        if tag == "Add":
            flat = cls._flatten_ac("Add", [cls.egraph_saturate(x) for x in e[1:]])
            c_sum: float | int = 0
            basis_coeffs: Dict[Tuple[Any, ...], float | int] = {}
            for t in flat:
                if t[0] == "Const":
                    c_sum = cls._qnum(c_sum + t[1])
                else:
                    c, base = cls._split_coeff(t)
                    if base == ("Const", 1):
                        c_sum = cls._qnum(c_sum + c)
                    else:
                        basis_coeffs[base] = cls._qnum(basis_coeffs.get(base, 0) + c)
            terms: List[Tuple[Any, ...]] = []
            for base, coeff in basis_coeffs.items():
                qc = cls._qnum(coeff)
                if qc == 0: continue
                terms.append(base if qc == 1 else cls.egraph_saturate(("Mul", ("Const", qc), base)))
            qc_sum = cls._qnum(c_sum)
            if qc_sum != 0:
                terms.append(("Const", qc_sum))
            if not terms: return ("Const", 0)
            terms.sort(key=repr)
            return terms[0] if len(terms) == 1 else ("Add",) + tuple(terms)
        if tag == "Mul":
            flat = cls._flatten_ac("Mul", [cls.egraph_saturate(x) for x in e[1:]])
            c_prod: float | int = 1
            factors: List[Tuple[Any, ...]] = []
            for t in flat:
                if t[0] == "Const":
                    if cls._qnum(t[1]) == 0: return ("Const", 0)
                    c_prod = cls._qnum(c_prod * t[1])
                else:
                    factors.append(t)
            if cls._qnum(c_prod) == 0: return ("Const", 0)
            if not factors: return ("Const", c_prod)
            add_idx = next((i for i, f in enumerate(factors) if f[0] == "Add" and len(f) - 1 <= 6), None)
            if add_idx is not None and len(factors) <= 3:
                add_term = factors[add_idx]
                other = factors[:add_idx] + factors[add_idx + 1 :]
                prefix = ([("Const", c_prod)] if c_prod != 1 else []) + other
                expanded = [("Mul",) + tuple(prefix + [branch]) for branch in add_term[1:]]
                return cls.egraph_saturate(("Add",) + tuple(expanded))
            factors.sort(key=repr)
            if c_prod != 1:
                factors = [("Const", c_prod)] + factors
            return factors[0] if len(factors) == 1 else ("Mul",) + tuple(factors)
        if tag in ("Div", "FDiv"):
            a, b = cls.egraph_saturate(e[1]), cls.egraph_saturate(e[2])
            if b == ("Const", 1): return a
            if a == ("Const", 0) and b != ("Const", 0): return ("Const", 0)
            if tag == "Div" and b[0] == "Const" and b[1] != 0:
                return cls.egraph_saturate(("Mul", ("Const", cls._qnum(1.0 / float(b[1]))), a))
            return (tag, a, b)
        if tag == "Pow":
            a, b = cls.egraph_saturate(e[1]), cls.egraph_saturate(e[2])
            if b == ("Const", 1): return a
            if b == ("Const", 0): return ("Const", 1)
            return ("Pow", a, b)
        if tag in ("Min", "Max"):
            dual = "Max" if tag == "Min" else "Min"
            flat = cls._flatten_ac(tag, [cls.egraph_saturate(x) for x in e[1:]])
            consts = [x[1] for x in flat if x[0] == "Const"]
            items = list({repr(x): x for x in flat if x[0] != "Const"}.values())
            if consts:
                items.append(("Const", min(consts) if tag == "Min" else max(consts)))
            item_reprs = {repr(x) for x in items}
            cleaned: List[Tuple[Any, ...]] = []
            for it in items:
                if it[0] == dual:
                    sub_args = list(it[1:])
                    if any(repr(sa) in item_reprs for sa in sub_args):
                        continue
                    new_dual_ch: List[Tuple[Any, ...]] = []
                    changed = False
                    for dch in sub_args:
                        if dch[0] == tag:
                            kept_in = [ich for ich in dch[1:] if repr(ich) not in item_reprs]
                            if len(kept_in) < len(dch[1:]) and kept_in:
                                changed = True
                                new_dual_ch.append(kept_in[0] if len(kept_in) == 1 else (tag,) + tuple(sorted(kept_in, key=repr)))
                            else:
                                new_dual_ch.append(dch)
                        else:
                            new_dual_ch.append(dch)
                    if changed:
                        it = cls.egraph_saturate((dual,) + tuple(new_dual_ch))
                cleaned.append(it)
            dedup = sorted({repr(x): x for x in cleaned}.values(), key=repr)
            return dedup[0] if len(dedup) == 1 else (tag,) + tuple(dedup)
        if tag == "IfExp":
            cond, tb, fb = cls.egraph_saturate(e[1]), cls.egraph_saturate(e[2]), cls.egraph_saturate(e[3])
            return tb if tb == fb else ("IfExp", cond, tb, fb)
        if tag == "Xor":
            flat = cls._flatten_ac("Xor", [cls.egraph_saturate(x) for x in e[1:]])
            counts: Dict[Tuple[Any, ...], int] = {}
            c_xor = 0
            for t in flat:
                if t[0] == "Const" and isinstance(t[1], int): c_xor ^= t[1]
                else: counts[t] = counts.get(t, 0) + 1
            rem = [k for k, v in counts.items() if v % 2 == 1]
            if c_xor != 0: rem.append(("Const", c_xor))
            if not rem: return ("Const", 0)
            rem.sort(key=repr)
            return rem[0] if len(rem) == 1 else ("Xor",) + tuple(rem)
        return (tag,) + tuple(cls.egraph_saturate(x) for x in e[1:])

    @classmethod
    def canonicalize_program(cls, source_code: str, entrypoint: str = "veron_dispatch_quote") -> Tuple[Any, ...]:
        expr, params = cls.inline_function_to_expr(source_code, entrypoint=entrypoint)
        return cls.egraph_saturate(cls.expr_to_sexpr(expr, {p: i for i, p in enumerate(params)}))

    @classmethod
    def eclass_hash(cls, source_code: str, entrypoint: str = "veron_dispatch_quote") -> str:
        return hashlib.sha256(repr(cls.canonicalize_program(source_code, entrypoint=entrypoint)).encode("utf-8")).hexdigest()[:16]

    @classmethod
    def compress_ast_via_egraph_eqsat(cls, source_code: str) -> str:
        tree = ast.parse(source_code)
        def _flatten_add(node: ast.AST) -> List[Tuple[float, ast.AST]]:
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
                return _flatten_add(node.left) + _flatten_add(node.right)
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Sub):
                return _flatten_add(node.left) + [(-c, sub_n) for c, sub_n in _flatten_add(node.right)]
            if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
                return [(-c, sub_n) for c, sub_n in _flatten_add(node.operand)]
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mult):
                def _collect_mul(n: ast.AST) -> Tuple[float, List[ast.AST]]:
                    if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Mult):
                        c1, f1 = _collect_mul(n.left)
                        c2, f2 = _collect_mul(n.right)
                        return c1 * c2, f1 + f2
                    if isinstance(n, ast.Constant) and isinstance(n.value, (int, float)) and not isinstance(n.value, bool):
                        return float(n.value), []
                    return 1.0, [n]
                mc, mfactors = _collect_mul(node)
                if not mfactors:
                    return [(mc, ast.Constant(value=1.0))]
                base_mul = mfactors[0]
                for mf in mfactors[1:]:
                    base_mul = ast.BinOp(left=base_mul, op=ast.Mult(), right=mf)
                return [(mc, base_mul)]
            if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
                return [(float(node.value), ast.Constant(value=1.0))]
            return [(1.0, node)]
        class _CollinearFolder(ast.NodeTransformer):
            def visit_BinOp(self, node: ast.BinOp) -> ast.AST:
                self.generic_visit(node)
                if not isinstance(node.op, (ast.Add, ast.Sub)): return node
                terms = _flatten_add(node)
                if len(terms) <= 1: return node
                grouped: Dict[str, Tuple[float, ast.AST]] = {}
                order: List[str] = []
                pmap = {p: i for i, p in enumerate(REQUIRED_VERON_PARAMS)}
                for coeff, base_ast in terms:
                    try:
                        key = repr(EGraphFegIaISplicerV31.egraph_saturate(EGraphFegIaISplicerV31.expr_to_sexpr(base_ast, pmap)))
                    except Exception:
                        key = ast.dump(base_ast)
                    if key not in grouped:
                        grouped[key] = (coeff, base_ast)
                        order.append(key)
                    else:
                        grouped[key] = (grouped[key][0] + coeff, grouped[key][1])
                if len(order) == len(terms) and all(abs(grouped[k][0]) >= 1e-9 for k in order):
                    return node
                rebuilt: List[ast.AST] = []
                for k in order:
                    tot_c, b_ast = grouped[k]
                    if abs(tot_c) < 1e-9: continue
                    rc = round(tot_c, 6)
                    if isinstance(b_ast, ast.Constant) and b_ast.value == 1.0:
                        rebuilt.append(ast.Constant(value=rc))
                    elif abs(rc - 1.0) < 1e-9:
                        rebuilt.append(b_ast)
                    else:
                        rebuilt.append(ast.BinOp(left=ast.Constant(value=rc), op=ast.Mult(), right=b_ast))
                if not rebuilt: return ast.Constant(value=0.0)
                acc = rebuilt[0]
                for nxt in rebuilt[1:]:
                    acc = ast.BinOp(left=acc, op=ast.Add(), right=nxt)
                return acc
        new_tree = _CollinearFolder().visit(copy.deepcopy(tree))
        for fn in new_tree.body:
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

    @classmethod
    def sexpr_wl_features(cls, sexpr: Tuple[Any, ...], k_depth: int = 2) -> Dict[str, float]:
        nodes: List[str] = []
        adj: List[List[int]] = []
        def _build(e: Tuple[Any, ...]) -> int:
            idx = len(nodes)
            if e[0] == "Const":
                v = float(e[1])
                b = "ZERO" if v == 0.0 else ("ONE" if v == 1.0 else ("NEG" if v < 0.0 else ("SMALL" if v < 0.40 else ("MID" if v < 1.20 else ("CLIFF" if 40.0 <= v <= 90.0 else "LARGE")))))
                nodes.append(f"Const:{b}")
                adj.append([])
                return idx
            if e[0] in ("Param", "FreeVar"):
                nodes.append(f"{e[0]}:{e[1]}")
                adj.append([])
                return idx
            nodes.append(str(e[0]))
            adj.append([])
            for ch in e[1:]:
                if isinstance(ch, tuple):
                    cidx = _build(ch)
                    adj[idx].append(cidx)
                    adj[cidx].append(idx)
                else:
                    lidx = len(nodes)
                    nodes.append(f"Sym:{ch}")
                    adj.append([idx])
                    adj[idx].append(lidx)
            return idx
        _build(sexpr)
        labels = nodes[:]
        feats: Dict[str, float] = {}
        for lb in labels:
            feats[f"L0:{lb}"] = feats.get(f"L0:{lb}", 0.0) + 1.0
        for hop in range(1, k_depth + 1):
            new_labels = []
            for idx in range(len(nodes)):
                nbr = sorted(labels[j] for j in adj[idx])
                sig = hashlib.blake2b((labels[idx] + "|" + ",".join(nbr)).encode("utf-8"), digest_size=6).hexdigest()
                new_labels.append(sig)
                feats[f"L{hop}:{sig}"] = feats.get(f"L{hop}:{sig}", 0.0) + 1.0
            labels = new_labels
        return feats
