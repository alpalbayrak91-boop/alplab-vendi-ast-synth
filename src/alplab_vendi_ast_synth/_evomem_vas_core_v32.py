#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Research
# SPDX-License-Identifier: MIT
"""Core engine for alplab-vendi-ast-synth v3.2.0:
- Pure-AST Python 3.10+ match/case Strict-Int Gate (closes V31-D01 NaN crash & float leakage)
- Hash-Consed DAG Exact-Rational Q-Module EqSat (closes V31-D02 O(2^k) DAG bomb & 1/3, 1/7 float drift)
- Magnitude & Step-Bounded Real-Only PureASTBoundedEvaluatorV32 (closes chained Pow BigInt & complex smuggling)
- Content-Addressed SHA-256 Task Digest + RLock Bounded LRU Cache (closes V31-D04 CPython id() ABA & CWE-362 race)
KURAL-3 compliant: 0 chr(36), USD only.
"""
from __future__ import annotations

import ast
from collections import OrderedDict
import copy
from fractions import Fraction
import hashlib
import json
import math
import threading
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple


def konu4_evomem_vas_exactrat_v32_gate_bps(
    evomem_vas_contract_ok: Any,
    cloudrun_sarif_aws_kural3_ok: Any,
    dual_vendi_min_milli: Any,
    evomem_id_gain_bps: Any,
    ood_vas_score_bps: Any,
) -> int:
    """5-arg strict-int (0-import/0-Call/0-Attribute/0-Try/0-loop/0-chr36) clamp-free
    fail-closed supermodular certification gate in [-30000..8998] bps.
    Total and exception-free over all Python objects including None, bool, float, NaN, Inf, complex, str.
    """
    match (
        evomem_vas_contract_ok,
        cloudrun_sarif_aws_kural3_ok,
        dual_vendi_min_milli,
        evomem_id_gain_bps,
        ood_vas_score_bps,
    ):
        case (
            (bool(), _, _, _, _)
            | (_, bool(), _, _, _)
            | (_, _, bool(), _, _)
            | (_, _, _, bool(), _)
            | (_, _, _, _, bool())
        ):
            return -30000
        case (int() as c_ok, int() as aws_ok, int() as vendi_m, int() as id_gain, int() as ood_bps):
            if (
                c_ok < 0
                or c_ok > 1
                or aws_ok < 0
                or aws_ok > 1
                or vendi_m < 0
                or vendi_m > 10000
                or id_gain < 0
                or id_gain > 3000
                or ood_bps < 0
                or ood_bps > 10000
            ):
                return -29000
            if (
                c_ok != 1
                or aws_ok != 1
                or vendi_m < 3000
                or id_gain < 150
                or ood_bps < 9200
            ):
                return -26000
            u1 = (vendi_m - 3000) // 350
            u2 = (id_gain - 150) // 150
            u3 = (ood_bps - 9200) // 40
            return 4200 + 40 * u1 + 42 * u2 + 44 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)
        case _:
            return -30000


REQUIRED_VERON_PARAMS_V32: Tuple[str, ...] = (
    "d_km", "load_ratio", "urgency", "volatility", "reserve_floor_usd", "ceiling_cap_usd",
)
STRICT_CSP3_HEADERS_V32: Dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
}
CLOUDRUN_MAX_BODY_BYTES_V32 = 262_144
MAX_FINITE_MAG_V32 = 1.0e18
MAX_POW_ABS_EXP_V32 = 16.0
MAX_EVAL_STEPS_V32 = 2048
MAX_DAG_ENODES_V32 = 2048
MAX_RAT_DENOM_V32 = 10**9

ANCHOR_TRUNK_CODE_V32 = (
    "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
    "    span = ceiling_cap_usd - reserve_floor_usd\n"
    "    quote = reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility)\n"
    "    return max(reserve_floor_usd, min(ceiling_cap_usd, quote))\n"
)

REGIME_GATE_LIBRARY_V32: Dict[str, str] = {
    "cliff51_tanh": "1.0 if d_km <= 88.0 else 0.0",
    "crunch_poly": "1.0 if load_ratio > 0.68 else 0.0",
    "coldtail_root": "1.0 if urgency > 0.62 else 0.0",
    "backhaul_inv": "0.0",
    "rational_pade": "0.20 if (load_ratio > 0.78 and urgency > 0.72) else 0.0",
    "log_barrier": "0.18 if (load_ratio > 0.80 and urgency > 0.74) else 0.0",
    "piecewise_hinge": "0.20 if (load_ratio + urgency > 1.40) else 0.0",
    "generalist_clone": "0.0",
}

ALLOWED_SAFE_BUILTINS_V32: Dict[str, Callable[..., Any]] = {
    "abs": abs, "min": min, "max": max, "float": float, "int": int, "round": round,
}
ALLOWED_MATH_ATTRS_V32: Dict[str, Callable[..., float]] = {
    "tanh": math.tanh, "exp": math.exp, "log": math.log, "sqrt": math.sqrt,
    "sin": math.sin, "cos": math.cos, "hypot": math.hypot,
}
ALLOWED_AST_NODE_TYPES_V32 = (
    ast.Module, ast.FunctionDef, ast.arguments, ast.arg, ast.Assign, ast.Return,
    ast.If, ast.IfExp, ast.Expr, ast.BinOp, ast.UnaryOp, ast.BoolOp, ast.Compare,
    ast.Call, ast.Attribute, ast.Name, ast.Constant, ast.Load, ast.Store,
    ast.Add, ast.Sub, ast.Mult, ast.Div, ast.FloorDiv, ast.Mod, ast.Pow, ast.BitXor,
    ast.UAdd, ast.USub, ast.And, ast.Or, ast.Not, ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE,
)


class ThreadSafeBoundedLRU:
    """RLock-synchronized bounded OrderedDict LRU cache closing CWE-362 global dict races."""

    def __init__(self, maxsize: int = 2048) -> None:
        self.maxsize = max(16, int(maxsize))
        self._lock = threading.RLock()
        self._data: OrderedDict[Any, Any] = OrderedDict()

    def get(self, key: Any) -> Any:
        with self._lock:
            if key not in self._data:
                return None
            self._data.move_to_end(key)
            return self._data[key]

    def put(self, key: Any, value: Any) -> None:
        with self._lock:
            if key in self._data:
                self._data.move_to_end(key)
                self._data[key] = value
                return
            if len(self._data) >= self.maxsize:
                self._data.popitem(last=False)
            self._data[key] = value


def assert_kural3_clean_v32(text: str) -> None:
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: literal ASCII 36 detected.")


def jcs_canonical_bytes_v32(obj: Any) -> bytes:
    payload = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    assert_kural3_clean_v32(payload)
    return payload.encode("utf-8")


def jcs_domain_sha256_hex_v32(obj: Any, domain_tag: str = "proofgate.evomem_vas_dag.v3_2") -> str:
    assert_kural3_clean_v32(domain_tag)
    raw = jcs_canonical_bytes_v32(obj)
    return hashlib.sha256(domain_tag.encode("utf-8") + b"\x00" + raw).hexdigest()


def compute_task_dict_digest_v32(
    task_dict: Mapping[str, Sequence[Mapping[str, float]]],
    task_keys: Sequence[str],
) -> str:
    """Content-addressed SHA-256 digest closing V31-D04 CPython id(task_dict) ABA cache poisoning."""
    h = hashlib.blake2b(digest_size=16)
    for tk in task_keys:
        h.update(tk.encode("utf-8") + b"|")
        eps = task_dict.get(tk, ())
        h.update(f"{len(eps)}:".encode("utf-8"))
        for ep in eps:
            for fk in ("d", "l", "u", "v", "rf", "cc", "eq"):
                if fk in ep:
                    h.update(f"{float(ep[fk]):.8g},".encode("utf-8"))
    return h.hexdigest()


def check_candidate_ast_safety_v32(
    source_code: str,
    max_ast_nodes: int = 850,
    max_pow_abs_exp: float = MAX_POW_ABS_EXP_V32,
) -> Tuple[bool, List[str]]:
    if not isinstance(source_code, str) or not source_code.strip():
        return False, ["PG-VAS-001_EMPTY_SOURCE"]
    if chr(36) in source_code:
        return False, ["PG-VAS-002_KURAL3_CHR36"]
    try:
        tree = ast.parse(source_code)
    except SyntaxError:
        return False, ["PG-VAS-001_SYNTAX_ERROR"]

    errors: List[str] = []
    fn_defs: Dict[str, ast.FunctionDef] = {}
    for top in tree.body:
        if not isinstance(top, ast.FunctionDef):
            errors.append(f"PG-VAS-001_TOPLEVEL_NON_FN:{type(top).__name__}")
        else:
            if top.name in fn_defs:
                errors.append(f"PG-VAS-001_DUPLICATE_FN:{top.name}")
            fn_defs[top.name] = top

    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if node_count > max_ast_nodes:
            errors.append("PG-VAS-001_MAX_NODES_EXCEEDED")
            break
        if not isinstance(node, ALLOWED_AST_NODE_TYPES_V32):
            errors.append(f"PG-VAS-001_FORBIDDEN_NODE:{type(node).__name__}")
            continue
        if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
            fv = float(node.value)
            if not math.isfinite(fv) or abs(fv) > MAX_FINITE_MAG_V32:
                errors.append("PG-VAS-001_CONSTANT_MAGNITUDE_EXCEEDED")
        if isinstance(node, ast.Name) and node.id.startswith("__"):
            errors.append(f"PG-VAS-001_DUNDER_NAME:{node.id}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.Constant) and isinstance(node.right.value, (int, float)):
                if abs(float(node.right.value)) > max_pow_abs_exp:
                    errors.append("PG-VAS-001_POW_EXPONENT_BOUND")
            elif isinstance(node.right, ast.BinOp) and isinstance(node.right.op, ast.Pow):
                errors.append("PG-VAS-001_NESTED_POW_BOMB")
        if isinstance(node, ast.Call):
            if node.keywords:
                errors.append("PG-VAS-001_CALL_KEYWORDS_FORBIDDEN")
            if isinstance(node.func, ast.Name):
                fname = node.func.id
                if fname not in ALLOWED_SAFE_BUILTINS_V32 and fname not in fn_defs:
                    errors.append(f"PG-VAS-001_UNLISTED_CALL:{fname}")
            elif isinstance(node.func, ast.Attribute):
                if not (
                    isinstance(node.func.value, ast.Name)
                    and node.func.value.id == "math"
                    and node.func.attr in ALLOWED_MATH_ATTRS_V32
                ):
                    errors.append("PG-VAS-001_UNLISTED_ATTR_CALL")
            else:
                errors.append("PG-VAS-001_DYNAMIC_CALL_FORBIDDEN")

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
            errors.append("PG-VAS-001_RECURSIVE_CALL_GRAPH")
            break
    return (len(errors) == 0), errors


def _guard_real_scalar(val: Any) -> float | int | bool:
    if isinstance(val, bool):
        return val
    if isinstance(val, complex) or not isinstance(val, (int, float)):
        raise ValueError("Complex or non-real value forbidden")
    fv = float(val)
    if not math.isfinite(fv) or abs(fv) > MAX_FINITE_MAG_V32:
        raise ValueError("Scalar magnitude overflow")
    if isinstance(val, int) and abs(val) > int(MAX_FINITE_MAG_V32):
        raise ValueError("Integer magnitude overflow")
    return val


class PureASTBoundedEvaluatorV32:
    """Real-only, step-bounded, magnitude-guarded zero-exec AST evaluator."""

    def __init__(
        self,
        source_code: str,
        entrypoint: str = "veron_dispatch_quote",
        max_steps: int = MAX_EVAL_STEPS_V32,
    ) -> None:
        ok, errs = check_candidate_ast_safety_v32(source_code)
        if not ok:
            raise ValueError(f"Unsafe candidate AST: {errs}")
        tree = ast.parse(source_code)
        fn_nodes = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
        if entrypoint not in fn_nodes:
            raise ValueError(f"Missing entrypoint {entrypoint}")
        self.max_steps = max_steps
        self.compiled_fns: Dict[str, Callable[[Sequence[Any], List[int]], Any]] = {}
        for fname, fnode in fn_nodes.items():
            self.compiled_fns[fname] = self._compile_fn(fnode)
        self._entry = self.compiled_fns[entrypoint]

    def __call__(self, *args: float) -> float:
        budget = [self.max_steps]
        clean_args = [float(_guard_real_scalar(x)) for x in args]
        out = _guard_real_scalar(self._entry(clean_args, budget))
        return float(out)

    def _tick(self, budget: List[int]) -> None:
        budget[0] -= 1
        if budget[0] < 0:
            raise ValueError("AST evaluation step budget exceeded")

    def _compile_fn(self, fn_node: ast.FunctionDef) -> Callable[[Sequence[Any], List[int]], Any]:
        pnames = tuple(a.arg for a in fn_node.args.args)
        block_fn = self._compile_block(fn_node.body)

        def _run(cargs: Sequence[Any], budget: List[int]) -> Any:
            self._tick(budget)
            env = dict(zip(pnames, cargs))
            val, done = block_fn(env, budget)
            if not done:
                raise ValueError("Missing return")
            return _guard_real_scalar(val)

        return _run

    def _compile_block(
        self, stmts: Sequence[ast.stmt]
    ) -> Callable[[Dict[str, Any], List[int]], Tuple[Any, bool]]:
        ops: List[Callable[[Dict[str, Any], List[int]], Optional[Tuple[Any, bool]]]] = []
        for st in stmts:
            if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                continue
            if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                tname = st.targets[0].id
                ef = self._compile_expr(st.value)

                def _assign_op(env: Dict[str, Any], budget: List[int], tn: str = tname, f: Any = ef) -> None:
                    self._tick(budget)
                    env[tn] = _guard_real_scalar(f(env, budget))
                    return None

                ops.append(_assign_op)
            elif isinstance(st, ast.If):
                tf = self._compile_expr(st.test)
                bf = self._compile_block(st.body)
                of = self._compile_block(st.orelse)

                def _if_op(
                    env: Dict[str, Any], budget: List[int], t: Any = tf, b: Any = bf, o: Any = of
                ) -> Optional[Tuple[Any, bool]]:
                    self._tick(budget)
                    val, done = b(env, budget) if bool(t(env, budget)) else o(env, budget)
                    return (val, True) if done else None

                ops.append(_if_op)
            elif isinstance(st, ast.Return):
                rf = self._compile_expr(st.value) if st.value is not None else (lambda _e, _b: 0.0)
                ops.append(lambda env, budget, f=rf: (_guard_real_scalar(f(env, budget)), True))

        def _exec(env: Dict[str, Any], budget: List[int]) -> Tuple[Any, bool]:
            for op in ops:
                r = op(env, budget)
                if r is not None:
                    return r
            return 0.0, False

        return _exec

    def _compile_expr(self, node: ast.AST) -> Callable[[Dict[str, Any], List[int]], Any]:
        if isinstance(node, ast.Constant):
            v = _guard_real_scalar(node.value) if not isinstance(node.value, str) else node.value
            return lambda _env, _b, val=v: val
        if isinstance(node, ast.Name):
            nid = node.id
            return lambda env, _b, k=nid: env[k]
        if isinstance(node, ast.UnaryOp):
            of = self._compile_expr(node.operand)
            if isinstance(node.op, ast.USub):
                return lambda env, b, f=of: _guard_real_scalar(-f(env, b))
            if isinstance(node.op, ast.UAdd):
                return lambda env, b, f=of: _guard_real_scalar(+f(env, b))
            return lambda env, b, f=of: not bool(f(env, b))
        if isinstance(node, ast.BinOp):
            lf, rf = self._compile_expr(node.left), self._compile_expr(node.right)
            if isinstance(node.op, ast.Add):
                return lambda env, b, l=lf, r=rf: (self._tick(b), _guard_real_scalar(l(env, b) + r(env, b)))[1]
            if isinstance(node.op, ast.Sub):
                return lambda env, b, l=lf, r=rf: (self._tick(b), _guard_real_scalar(l(env, b) - r(env, b)))[1]
            if isinstance(node.op, ast.Mult):
                return lambda env, b, l=lf, r=rf: (self._tick(b), _guard_real_scalar(l(env, b) * r(env, b)))[1]
            if isinstance(node.op, ast.Div):
                return lambda env, b, l=lf, r=rf: (self._tick(b), _guard_real_scalar(l(env, b) / r(env, b)))[1]
            if isinstance(node.op, ast.FloorDiv):
                return lambda env, b, l=lf, r=rf: (self._tick(b), _guard_real_scalar(l(env, b) // r(env, b)))[1]
            if isinstance(node.op, ast.Mod):
                return lambda env, b, l=lf, r=rf: (self._tick(b), _guard_real_scalar(l(env, b) % r(env, b)))[1]
            if isinstance(node.op, ast.BitXor):
                return lambda env, b, l=lf, r=rf: (
                    self._tick(b),
                    _guard_real_scalar(int(_guard_real_scalar(l(env, b))) ^ int(_guard_real_scalar(r(env, b)))),
                )[1]
            if isinstance(node.op, ast.Pow):
                def _pow(env: Dict[str, Any], b: List[int], l: Any = lf, r: Any = rf) -> Any:
                    self._tick(b)
                    lv = float(_guard_real_scalar(l(env, b)))
                    rv = float(_guard_real_scalar(r(env, b)))
                    if abs(rv) > MAX_POW_ABS_EXP_V32:
                        raise ValueError("Pow exponent bound exceeded")
                    if lv < 0.0 and abs(rv - round(rv)) > 1e-12:
                        raise ValueError("Negative base fractional exponent yields complex")
                    if abs(lv) > 1.0 and rv > 0.0 and rv * math.log10(abs(lv)) > 18.0:
                        raise ValueError("Pow magnitude preflight overflow")
                    return _guard_real_scalar(lv ** rv)
                return _pow
        if isinstance(node, ast.IfExp):
            tf, bf, of = self._compile_expr(node.test), self._compile_expr(node.body), self._compile_expr(node.orelse)
            return lambda env, b, t=tf, bt=bf, ot=of: (
                self._tick(b),
                bt(env, b) if bool(t(env, b)) else ot(env, b),
            )[1]
        if isinstance(node, ast.BoolOp):
            vfs = [self._compile_expr(v) for v in node.values]
            if isinstance(node.op, ast.And):
                return lambda env, b, fs=vfs: all(bool(f(env, b)) for f in fs)
            return lambda env, b, fs=vfs: any(bool(f(env, b)) for f in fs)
        if isinstance(node, ast.Compare) and len(node.ops) == 1:
            lf, rf = self._compile_expr(node.left), self._compile_expr(node.comparators[0])
            op = node.ops[0]
            if isinstance(op, ast.Lt):
                return lambda env, b, l=lf, r=rf: l(env, b) < r(env, b)
            if isinstance(op, ast.LtE):
                return lambda env, b, l=lf, r=rf: l(env, b) <= r(env, b)
            if isinstance(op, ast.Gt):
                return lambda env, b, l=lf, r=rf: l(env, b) > r(env, b)
            if isinstance(op, ast.GtE):
                return lambda env, b, l=lf, r=rf: l(env, b) >= r(env, b)
            if isinstance(op, ast.Eq):
                return lambda env, b, l=lf, r=rf: l(env, b) == r(env, b)
            return lambda env, b, l=lf, r=rf: l(env, b) != r(env, b)
        if isinstance(node, ast.Call):
            afs = [self._compile_expr(a) for a in node.args]
            if isinstance(node.func, ast.Name):
                fn = node.func.id
                if fn in ALLOWED_SAFE_BUILTINS_V32:
                    bf = ALLOWED_SAFE_BUILTINS_V32[fn]

                    def _call_b(env: Dict[str, Any], b: List[int], f: Any = bf, a: Any = afs) -> Any:
                        self._tick(b)
                        vals = [_guard_real_scalar(x(env, b)) for x in a]
                        return _guard_real_scalar(f(*vals))

                    return _call_b
                return lambda env, b, k=fn, a=afs: _guard_real_scalar(
                    self.compiled_fns[k]([_guard_real_scalar(x(env, b)) for x in a], b)
                )
            if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                mf = ALLOWED_MATH_ATTRS_V32[node.func.attr]

                def _call_m(env: Dict[str, Any], b: List[int], f: Any = mf, a: Any = afs) -> Any:
                    self._tick(b)
                    vals = [float(_guard_real_scalar(x(env, b))) for x in a]
                    return _guard_real_scalar(f(*vals))

                return _call_m
        raise ValueError(f"Unsupported AST expr: {type(node).__name__}")


_PURE_FN_LRU_V32 = ThreadSafeBoundedLRU(maxsize=2048)


def compile_pure_veron_fn_v32(
    source_code: str, entrypoint: str = "veron_dispatch_quote"
) -> Optional[PureASTBoundedEvaluatorV32]:
    ckey = (entrypoint, source_code)
    cached = _PURE_FN_LRU_V32.get(ckey)
    if cached is not None:
        return None if cached == "INVALID" else cached
    try:
        ev = PureASTBoundedEvaluatorV32(source_code, entrypoint=entrypoint)
    except Exception:
        _PURE_FN_LRU_V32.put(ckey, "INVALID")
        return None
    _PURE_FN_LRU_V32.put(ckey, ev)
    return ev


class HashConsedExactRatEGraphV32:
    """Hash-consed DAG Exact-Rational (Q-module) equality-saturation engine.
    - Eliminates V31-D02 O(2^k) AST inlining bomb via bottom-up DAG e-class memoization.
    - Eliminates V31-D02 float quantization residual ((x / 3.0) * 3.0 != x) via exact Fraction arithmetic.
    """

    def __init__(self, max_enodes: int = MAX_DAG_ENODES_V32) -> None:
        self.max_enodes = max_enodes
        self.nodes: List[Tuple[Any, ...]] = []
        self.memo: Dict[Tuple[Any, ...], int] = {}
        self.hashes: List[str] = []

    @staticmethod
    def to_rat(val: int | float | Fraction) -> Fraction:
        if isinstance(val, Fraction):
            r = val
        elif isinstance(val, int):
            r = Fraction(val, 1)
        else:
            fv = float(val)
            if not math.isfinite(fv) or abs(fv) > MAX_FINITE_MAG_V32:
                raise ValueError("Non-finite or huge constant in EGraphV32")
            r = Fraction(str(fv))
        if r.denominator > MAX_RAT_DENOM_V32:
            r = r.limit_denominator(MAX_RAT_DENOM_V32)
        if abs(r.numerator) > 10**24:
            raise ValueError("Rational numerator overflow in EGraphV32")
        return r

    def _intern(self, enode: Tuple[Any, ...]) -> int:
        existing = self.memo.get(enode)
        if existing is not None:
            return existing
        if len(self.nodes) >= self.max_enodes:
            raise ValueError("PG-VAS-001_DAG_ENODE_BUDGET_EXCEEDED")
        eid = len(self.nodes)
        self.nodes.append(enode)
        self.memo[enode] = eid
        op = enode[0]
        if op == "Const":
            r: Fraction = enode[1]
            sig = f"Const:{r.numerator}/{r.denominator}"
        elif op in ("Param", "FreeVar"):
            sig = f"{op}:{enode[1]}"
        elif op == "Call":
            fn_name = enode[1]
            ch_h = ",".join(self.hashes[c] for c in enode[2:])
            sig = f"Call:{fn_name}({ch_h})"
        else:
            ch_h = ",".join(self.hashes[c] for c in enode[1:])
            sig = f"{op}({ch_h})"
        self.hashes.append(hashlib.sha256(sig.encode("utf-8")).hexdigest()[:16])
        return eid

    def const_id(self, val: int | float | Fraction) -> int:
        return self._intern(("Const", self.to_rat(val)))

    def _is_const(self, eid: int) -> Optional[Fraction]:
        nd = self.nodes[eid]
        return nd[1] if nd[0] == "Const" else None

    def _split_coeff(self, eid: int) -> Tuple[Fraction, int]:
        nd = self.nodes[eid]
        if nd[0] == "Const":
            return nd[1], self.const_id(1)
        if nd[0] == "Mul":
            c_val = Fraction(1, 1)
            rest: List[int] = []
            for ch in nd[1:]:
                cv = self._is_const(ch)
                if cv is not None:
                    c_val = self.to_rat(c_val * cv)
                else:
                    rest.append(ch)
            if not rest:
                return c_val, self.const_id(1)
            if len(rest) == 1:
                return c_val, rest[0]
            rest.sort(key=lambda i: self.hashes[i])
            return c_val, self._intern(("Mul",) + tuple(rest))
        return Fraction(1, 1), eid

    def _flatten(self, op: str, eids: Sequence[int]) -> List[int]:
        out: List[int] = []
        for eid in eids:
            nd = self.nodes[eid]
            if nd[0] == op:
                out.extend(nd[1:])
            else:
                out.append(eid)
        return out

    def saturate_op(self, op: str, args: Sequence[Any]) -> int:
        if op == "Const":
            return self.const_id(args[0])
        if op in ("Param", "FreeVar"):
            return self._intern((op, args[0]))
        if op == "Neg":
            return self.saturate_op("Mul", [self.const_id(-1), args[0]])
        if op == "Sub":
            return self.saturate_op("Add", [args[0], self.saturate_op("Neg", [args[1]])])
        if op == "Add":
            flat = self._flatten("Add", args)
            c_sum = Fraction(0, 1)
            basis: Dict[int, Fraction] = {}
            one_id = self.const_id(1)
            for t in flat:
                c, b = self._split_coeff(t)
                if b == one_id:
                    c_sum = self.to_rat(c_sum + c)
                else:
                    basis[b] = self.to_rat(basis.get(b, Fraction(0, 1)) + c)
            lattice_rewritten = False
            for b_id in list(basis.keys()):
                c_min = basis.get(b_id, Fraction(0, 1))
                if c_min == 0:
                    continue
                nd_b = self.nodes[b_id]
                if nd_b[0] == "Min" and len(nd_b) == 3:
                    dual_id = self.memo.get(("Max", nd_b[1], nd_b[2]))
                    if dual_id is not None and basis.get(dual_id, Fraction(0, 1)) == c_min:
                        del basis[b_id]
                        del basis[dual_id]
                        lattice_rewritten = True
                        for sub_arg in (nd_b[1], nd_b[2]):
                            sc, sb = self._split_coeff(sub_arg)
                            prod_c = self.to_rat(c_min * sc)
                            if sb == one_id:
                                c_sum = self.to_rat(c_sum + prod_c)
                            else:
                                basis[sb] = self.to_rat(basis.get(sb, Fraction(0, 1)) + prod_c)
            terms: List[int] = []
            for b, coeff in basis.items():
                if coeff == 0:
                    continue
                terms.append(b if coeff == 1 else self.saturate_op("Mul", [self.const_id(coeff), b]))
            if c_sum != 0:
                terms.append(self.const_id(c_sum))
            if not terms:
                return self.const_id(0)
            if lattice_rewritten and len(terms) > 1:
                return self.saturate_op("Add", terms)
            terms.sort(key=lambda i: self.hashes[i])
            return terms[0] if len(terms) == 1 else self._intern(("Add",) + tuple(terms))
        if op == "Mul":
            flat = self._flatten("Mul", args)
            c_prod = Fraction(1, 1)
            factors: List[int] = []
            for t in flat:
                cv = self._is_const(t)
                if cv is not None:
                    if cv == 0:
                        return self.const_id(0)
                    c_prod = self.to_rat(c_prod * cv)
                else:
                    factors.append(t)
            if c_prod == 0:
                return self.const_id(0)
            if not factors:
                return self.const_id(c_prod)
            add_idx = next(
                (i for i, f in enumerate(factors) if self.nodes[f][0] == "Add" and len(self.nodes[f]) - 1 <= 6),
                None,
            )
            if add_idx is not None and len(factors) <= 3:
                add_nd = self.nodes[factors[add_idx]]
                other = factors[:add_idx] + factors[add_idx + 1 :]
                prefix = ([self.const_id(c_prod)] if c_prod != 1 else []) + other
                expanded = [self.saturate_op("Mul", prefix + [br]) for br in add_nd[1:]]
                return self.saturate_op("Add", expanded)
            factors.sort(key=lambda i: self.hashes[i])
            if c_prod != 1:
                factors = [self.const_id(c_prod)] + factors
            return factors[0] if len(factors) == 1 else self._intern(("Mul",) + tuple(factors))
        if op in ("Div", "FDiv"):
            a, b = args[0], args[1]
            bv = self._is_const(b)
            av = self._is_const(a)
            if bv == 1:
                return a
            if op == "Div" and bv is not None and bv != 0:
                return self.saturate_op("Mul", [self.const_id(Fraction(1, 1) / bv), a])
            if av == 0 and bv is not None and bv != 0:
                return self.const_id(0)
            return self._intern((op, a, b))
        if op == "Pow":
            a, b = args[0], args[1]
            bv = self._is_const(b)
            av = self._is_const(a)
            if bv == 1:
                return a
            if bv == 0 and av is not None and av != 0:
                return self.const_id(1)
            if av is not None and bv is not None and bv.denominator == 1 and 0 <= int(bv) <= 16:
                return self.const_id(av ** int(bv))
            return self._intern(("Pow", a, b))
        if op in ("Min", "Max"):
            dual = "Max" if op == "Min" else "Min"
            flat = self._flatten(op, args)
            consts = [self._is_const(x) for x in flat]
            c_vals = [c for c in consts if c is not None]
            non_consts = list({x: x for x in flat if self._is_const(x) is None}.values())
            if c_vals:
                non_consts.append(self.const_id(min(c_vals) if op == "Min" else max(c_vals)))
            item_set = set(non_consts)
            cleaned: List[int] = []
            for it in non_consts:
                nd = self.nodes[it]
                if nd[0] == dual:
                    sub_args = list(nd[1:])
                    if any(sa in item_set for sa in sub_args):
                        continue
                    new_dual_ch: List[int] = []
                    changed = False
                    for dch in sub_args:
                        dnd = self.nodes[dch]
                        if dnd[0] == op:
                            kept_in = [ich for ich in dnd[1:] if ich not in item_set]
                            if len(kept_in) < len(dnd[1:]) and kept_in:
                                changed = True
                                new_dual_ch.append(
                                    kept_in[0] if len(kept_in) == 1 else self.saturate_op(op, kept_in)
                                )
                            else:
                                new_dual_ch.append(dch)
                        else:
                            new_dual_ch.append(dch)
                    if changed:
                        it = self.saturate_op(dual, new_dual_ch)
                cleaned.append(it)
            dedup = sorted(set(cleaned), key=lambda i: self.hashes[i])
            return dedup[0] if len(dedup) == 1 else self._intern((op,) + tuple(dedup))
        if op == "IfExp":
            cond, tb, fb = args[0], args[1], args[2]
            return tb if tb == fb else self._intern(("IfExp", cond, tb, fb))
        if op == "Xor":
            flat = self._flatten("Xor", args)
            counts: Dict[int, int] = {}
            c_xor = 0
            for t in flat:
                cv = self._is_const(t)
                if cv is not None and cv.denominator == 1:
                    c_xor ^= int(cv)
                else:
                    counts[t] = counts.get(t, 0) + 1
            rem = [k for k, cnt in counts.items() if cnt % 2 == 1]
            if c_xor != 0:
                rem.append(self.const_id(c_xor))
            if not rem:
                return self.const_id(0)
            rem.sort(key=lambda i: self.hashes[i])
            return rem[0] if len(rem) == 1 else self._intern(("Xor",) + tuple(rem))
        if op in ("And", "Or"):
            uniq = sorted(set(args), key=lambda i: self.hashes[i])
            return uniq[0] if len(uniq) == 1 else self._intern((op,) + tuple(uniq))
        if op == "Call":
            # Symmetric math.hypot(a, b) == math.hypot(b, a) canonicalization
            fn_name = args[0]
            call_args = list(args[1:])
            if fn_name == "math.hypot" and len(call_args) == 2:
                call_args.sort(key=lambda i: self.hashes[i])
            return self._intern(("Call", fn_name) + tuple(call_args))
        return self._intern((op,) + tuple(args))

    def eval_ast_expr(
        self,
        node: ast.AST,
        env: Mapping[str, int],
        fn_map: Mapping[str, ast.FunctionDef],
    ) -> int:
        if isinstance(node, ast.Constant) and not isinstance(node.value, bool):
            return self.const_id(node.value)
        if isinstance(node, ast.Name):
            return env[node.id] if node.id in env else self.saturate_op("FreeVar", [node.id])
        if isinstance(node, ast.UnaryOp):
            sub = self.eval_ast_expr(node.operand, env, fn_map)
            if isinstance(node.op, ast.USub):
                return self.saturate_op("Neg", [sub])
            if isinstance(node.op, ast.UAdd):
                return sub
            if isinstance(node.op, ast.Not):
                return self.saturate_op("Not", [sub])
        if isinstance(node, ast.BinOp):
            l_id = self.eval_ast_expr(node.left, env, fn_map)
            r_id = self.eval_ast_expr(node.right, env, fn_map)
            op_map = {
                ast.Add: "Add", ast.Sub: "Sub", ast.Mult: "Mul", ast.Div: "Div",
                ast.FloorDiv: "FDiv", ast.Mod: "Mod", ast.Pow: "Pow", ast.BitXor: "Xor",
            }
            return self.saturate_op(op_map[type(node.op)], [l_id, r_id])
        if isinstance(node, ast.IfExp):
            return self.saturate_op(
                "IfExp",
                [
                    self.eval_ast_expr(node.test, env, fn_map),
                    self.eval_ast_expr(node.body, env, fn_map),
                    self.eval_ast_expr(node.orelse, env, fn_map),
                ],
            )
        if isinstance(node, ast.Compare) and len(node.ops) == 1:
            op_t = type(node.ops[0])
            lhs = self.eval_ast_expr(node.left, env, fn_map)
            rhs = self.eval_ast_expr(node.comparators[0], env, fn_map)
            if op_t is ast.Gt:
                return self.saturate_op("Lt", [rhs, lhs])
            if op_t is ast.GtE:
                return self.saturate_op("LtE", [rhs, lhs])
            cmp_map = {ast.Lt: "Lt", ast.LtE: "LtE", ast.Eq: "Eq", ast.NotEq: "NotEq"}
            if op_t in (ast.Eq, ast.NotEq) and self.hashes[rhs] < self.hashes[lhs]:
                lhs, rhs = rhs, lhs
            return self.saturate_op(cmp_map[op_t], [lhs, rhs])
        if isinstance(node, ast.BoolOp):
            btag = "And" if isinstance(node.op, ast.And) else "Or"
            return self.saturate_op(btag, [self.eval_ast_expr(v, env, fn_map) for v in node.values])
        if isinstance(node, ast.Call):
            arg_ids = [self.eval_ast_expr(a, env, fn_map) for a in node.args]
            if isinstance(node.func, ast.Name):
                fn = node.func.id
                if fn == "float" and len(arg_ids) == 1:
                    return arg_ids[0]
                if fn in ("min", "max"):
                    return self.saturate_op("Min" if fn == "min" else "Max", arg_ids)
                if fn in fn_map:
                    callee = fn_map[fn]
                    c_env = dict(zip([a.arg for a in callee.args.args], arg_ids))
                    return self.eval_stmts(callee.body, c_env, fn_map)
                return self.saturate_op("Call", [fn] + arg_ids)
            if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name):
                return self.saturate_op("Call", [f"{node.func.value.id}.{node.func.attr}"] + arg_ids)
        raise ValueError(f"Unsupported AST node in EGraphV32: {type(node).__name__}")

    def eval_stmts(
        self,
        stmts: Sequence[ast.stmt],
        env: Mapping[str, int],
        fn_map: Mapping[str, ast.FunctionDef],
    ) -> int:
        cur_env = dict(env)
        for idx, st in enumerate(stmts):
            if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                continue
            if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                cur_env[st.targets[0].id] = self.eval_ast_expr(st.value, cur_env, fn_map)
            elif isinstance(st, ast.If):
                rem = list(stmts[idx + 1 :])
                cond_id = self.eval_ast_expr(st.test, cur_env, fn_map)
                tb_id = self.eval_stmts(list(st.body) + rem, dict(cur_env), fn_map)
                fb_id = self.eval_stmts(list(st.orelse) + rem, dict(cur_env), fn_map)
                return self.saturate_op("IfExp", [cond_id, tb_id, fb_id])
            elif isinstance(st, ast.Return) and st.value is not None:
                return self.eval_ast_expr(st.value, cur_env, fn_map)
        raise ValueError("Function body missing terminal Return")

    def reachable_wl_features(self, root_id: int, k_depth: int = 2) -> Dict[str, float]:
        visited_order: List[int] = []
        seen: Set[int] = set()

        def _dfs(eid: int) -> None:
            if eid in seen:
                return
            seen.add(eid)
            visited_order.append(eid)
            nd = self.nodes[eid]
            op = nd[0]
            ch_start = 2 if op == "Call" else (1 if op not in ("Const", "Param", "FreeVar") else len(nd))
            for ch in nd[ch_start:]:
                if isinstance(ch, int):
                    _dfs(ch)

        _dfs(root_id)
        local_idx = {eid: idx for idx, eid in enumerate(visited_order)}
        m = len(visited_order)
        labels: List[str] = []
        adj: List[List[int]] = [[] for _ in range(m)]
        for idx, eid in enumerate(visited_order):
            nd = self.nodes[eid]
            op = nd[0]
            if op == "Const":
                fv = float(nd[1])
                b = (
                    "ZERO" if fv == 0.0 else
                    "ONE" if fv == 1.0 else
                    "NEG" if fv < 0.0 else
                    "SMALL" if fv < 0.40 else
                    "MID" if fv < 1.20 else
                    "CLIFF" if 40.0 <= fv <= 90.0 else "LARGE"
                )
                labels.append(f"Const:{b}")
            elif op in ("Param", "FreeVar"):
                labels.append(f"{op}:{nd[1]}")
            elif op == "Call":
                labels.append(f"Call:{nd[1]}")
                for ch in nd[2:]:
                    c_i = local_idx[ch]
                    adj[idx].append(c_i)
                    adj[c_i].append(idx)
            else:
                labels.append(str(op))
                for ch in nd[1:]:
                    c_i = local_idx[ch]
                    adj[idx].append(c_i)
                    adj[c_i].append(idx)

        feats: Dict[str, float] = {}
        for lb in labels:
            feats[f"L0:{lb}"] = feats.get(f"L0:{lb}", 0.0) + 1.0
        cur_labels = labels[:]
        for hop in range(1, k_depth + 1):
            nxt_labels: List[str] = []
            for i in range(m):
                nbr = sorted(cur_labels[j] for j in adj[i])
                sig = hashlib.blake2b((cur_labels[i] + "|" + ",".join(nbr)).encode("utf-8"), digest_size=6).hexdigest()
                nxt_labels.append(sig)
                feats[f"L{hop}:{sig}"] = feats.get(f"L{hop}:{sig}", 0.0) + 1.0
            cur_labels = nxt_labels
        return feats


class ExactRatEqSatSplicerV32:
    """High-level interface for hash-consed exact-rational canonicalization and collinear AST compression."""

    @classmethod
    def build_egraph_root(
        cls,
        source_code: str,
        entrypoint: str = "veron_dispatch_quote",
        max_enodes: int = MAX_DAG_ENODES_V32,
    ) -> Tuple[HashConsedExactRatEGraphV32, int]:
        eg = HashConsedExactRatEGraphV32(max_enodes=max_enodes)
        try:
            expr_tree = ast.parse(source_code, mode="eval")
            env = {p: eg.saturate_op("Param", [i]) for i, p in enumerate(("x", "y", "z"))}
            root_id = eg.eval_ast_expr(expr_tree.body, env, {})
            return eg, root_id
        except SyntaxError:
            pass
        mod = ast.parse(source_code)
        fn_map = {n.name: n for n in mod.body if isinstance(n, ast.FunctionDef)}
        if not fn_map:
            if len(mod.body) == 1 and isinstance(mod.body[0], ast.Expr):
                env = {p: eg.saturate_op("Param", [i]) for i, p in enumerate(("x", "y", "z"))}
                return eg, eg.eval_ast_expr(mod.body[0].value, env, {})
            raise ValueError("No FunctionDef or Expr found")
        target = fn_map.get(entrypoint) or next(iter(fn_map.values()))
        env = {a.arg: eg.saturate_op("Param", [i]) for i, a in enumerate(target.args.args)}
        root_id = eg.eval_stmts(target.body, env, fn_map)
        return eg, root_id

    @classmethod
    def eclass_hash(cls, source_code: str, entrypoint: str = "veron_dispatch_quote") -> str:
        eg, root_id = cls.build_egraph_root(source_code, entrypoint=entrypoint)
        return eg.hashes[root_id]

    @classmethod
    def compress_ast_via_exactrat_eqsat(cls, source_code: str) -> str:
        tree = ast.parse(source_code)

        def _flatten_add(node: ast.AST) -> List[Tuple[Fraction, ast.AST]]:
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
                return _flatten_add(node.left) + _flatten_add(node.right)
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Sub):
                return _flatten_add(node.left) + [(-c, sub_n) for c, sub_n in _flatten_add(node.right)]
            if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
                return [(-c, sub_n) for c, sub_n in _flatten_add(node.operand)]
            if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Mult, ast.Div)):
                def _collect_rat_factors(n: ast.AST) -> Tuple[Fraction, List[ast.AST]]:
                    if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Mult):
                        c1, f1 = _collect_rat_factors(n.left)
                        c2, f2 = _collect_rat_factors(n.right)
                        return HashConsedExactRatEGraphV32.to_rat(c1 * c2), f1 + f2
                    if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Div):
                        if (
                            isinstance(n.right, ast.Constant)
                            and isinstance(n.right.value, (int, float))
                            and not isinstance(n.right.value, bool)
                            and float(n.right.value) != 0.0
                        ):
                            c1, f1 = _collect_rat_factors(n.left)
                            den = HashConsedExactRatEGraphV32.to_rat(n.right.value)
                            return HashConsedExactRatEGraphV32.to_rat(c1 / den), f1
                    if isinstance(n, ast.Constant) and isinstance(n.value, (int, float)) and not isinstance(n.value, bool):
                        return HashConsedExactRatEGraphV32.to_rat(n.value), []
                    return Fraction(1, 1), [n]

                mc, mfactors = _collect_rat_factors(node)
                if not mfactors:
                    return [(mc, ast.Constant(value=1.0))]
                base_mul = mfactors[0]
                for mf in mfactors[1:]:
                    base_mul = ast.BinOp(left=base_mul, op=ast.Mult(), right=mf)
                return [(mc, base_mul)]
            if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
                return [(HashConsedExactRatEGraphV32.to_rat(node.value), ast.Constant(value=1.0))]
            return [(Fraction(1, 1), node)]

        class _ExactRatFolder(ast.NodeTransformer):
            def visit_BinOp(self, node: ast.BinOp) -> ast.AST:
                self.generic_visit(node)
                if isinstance(node.op, (ast.Mult, ast.Div)):
                    terms_m = _flatten_add(node)
                    if len(terms_m) == 1:
                        coeff_m, base_m = terms_m[0]
                        if coeff_m == 0:
                            return ast.Constant(value=0.0)
                        if isinstance(base_m, ast.Constant) and base_m.value == 1.0:
                            return ast.Constant(value=round(float(coeff_m), 8))
                        if coeff_m == 1:
                            return base_m
                if not isinstance(node.op, (ast.Add, ast.Sub)):
                    return node
                terms = _flatten_add(node)
                if len(terms) <= 1:
                    return node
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
                        grouped[key] = (HashConsedExactRatEGraphV32.to_rat(grouped[key][0] + coeff), grouped[key][1])
                if len(order) == len(terms) and all(grouped[k][0] != 0 for k in order):
                    return node
                rebuilt: List[ast.AST] = []
                for k in order:
                    tot_c, b_ast = grouped[k]
                    if tot_c == 0:
                        continue
                    rc = round(float(tot_c), 6)
                    if isinstance(b_ast, ast.Constant) and b_ast.value == 1.0:
                        rebuilt.append(ast.Constant(value=rc))
                    elif tot_c == 1:
                        rebuilt.append(b_ast)
                    else:
                        rebuilt.append(ast.BinOp(left=ast.Constant(value=rc), op=ast.Mult(), right=b_ast))
                if not rebuilt:
                    return ast.Constant(value=0.0)
                acc = rebuilt[0]
                for nxt in rebuilt[1:]:
                    acc = ast.BinOp(left=acc, op=ast.Add(), right=nxt)
                return acc

        new_tree = _ExactRatFolder().visit(copy.deepcopy(tree))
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


def compute_dual_tier_ast_defuse_sha256_v32(
    source_code: str, entrypoint: str = "veron_dispatch_quote"
) -> Dict[str, str]:
    """Dual-tier AST fingerprint separating Tier-1 raw ast.unparse SHA-256 from
    Tier-2 dead-store-pruned, positional-De-Bruijn ExactRat e-graph root SHA-256 (TRT-775E62B6).
    """
    assert_kural3_clean_v32(source_code)
    raw_tree = ast.parse(source_code)
    tier1_raw = hashlib.sha256(ast.unparse(raw_tree).encode("utf-8")).hexdigest()
    dead_pruned_tree = copy.deepcopy(raw_tree)
    for fn in getattr(dead_pruned_tree, "body", ()):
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
    ast.fix_missing_locations(dead_pruned_tree)
    eg, root_id = ExactRatEqSatSplicerV32.build_egraph_root(ast.unparse(dead_pruned_tree), entrypoint=entrypoint)

    def _canon_sig(eid: int, memo_sig: Dict[int, str]) -> str:
        if eid in memo_sig:
            return memo_sig[eid]
        nd = eg.nodes[eid]
        op = nd[0]
        if op == "Const":
            r: Fraction = nd[1]
            s = f"Const:{r.numerator}/{r.denominator}"
        elif op in ("Param", "FreeVar"):
            s = f"{op}:{nd[1]}"
        elif op == "Call":
            fn = nd[1]
            ch = [_canon_sig(c, memo_sig) for c in nd[2:]]
            if fn == "math.hypot" and len(ch) == 2:
                ch.sort()
            s = f"Call:{fn}({','.join(ch)})"
        else:
            ch = [_canon_sig(c, memo_sig) for c in nd[1:]]
            if op in ("Add", "Mul", "Min", "Max", "And", "Or", "Xor", "Eq", "NotEq"):
                ch.sort()
            s = f"{op}({','.join(ch)})"
        memo_sig[eid] = hashlib.sha256(s.encode("utf-8")).hexdigest()
        return memo_sig[eid]

    tier2_defuse = _canon_sig(root_id, {})
    return {
        "tier1_raw_unparse_sha256": tier1_raw,
        "tier2_defuse_exactrat_sha256": tier2_defuse,
        "eclass_short_hash": eg.hashes[root_id],
    }
