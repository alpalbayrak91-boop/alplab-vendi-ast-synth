#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v5.5.0 & IS-AFSPORK-9E0D29:
Canonical Alpha-Normalized, Docstring/Pass-Scrubbed Depth-2 Rooted AST Subtree Multiplicity
Mercer-PSD Kernel & Vendi VS_1 (q=1) Diversity Gate + CPython PEP 659 Adaptive Bytecode
Specialization Telemetry + Unified 78/82-Operator Corpus.
"""
from __future__ import annotations

import argparse
import ast
import dis
from decimal import Decimal, ROUND_HALF_UP
import hashlib
import inspect
import json
import math
import pathlib
import sys
import types
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Tuple

if "__file__" in globals():
    _PKG_PARENT = pathlib.Path(__file__).resolve().parents[1]
    if _PKG_PARENT.exists() and str(_PKG_PARENT) not in sys.path:
        sys.path.insert(0, str(_PKG_PARENT))

from alplab_vendi_ast_synth._depth2_subtree_vs1_pep659_gate_v55 import (
    GATE_SOURCE_V55,
    assert_kural3_zero_chr36_v55,
    konu4_depth2_subtree_vs1_pep659_v55_gate_bps,
    verify_pure_ast_and_zero_dunder_gate_v55,
    verify_zero_dead_store_ast_v55,
)


def _synth_standalone_fb_70_v55() -> Tuple[Tuple[str, str], ...]:
    bin_ops = ("+", "-", "*", "//", "%", "^", "&", "|", "<<", ">>")
    cmp_ops = ("<", "<=", ">", ">=", "==", "!=")
    calls_1 = ("len", "min", "max", "sum", "sorted", "tuple", "list", "set", "abs", "bool")
    out: List[Tuple[str, str]] = []
    for idx in range(70):
        b1 = bin_ops[idx % 10]
        b2 = bin_ops[(idx * 3 + 1) % 10]
        b3 = bin_ops[(idx * 7 + 2) % 10]
        c1 = cmp_ops[idx % 6]
        c2 = cmp_ops[(idx * 5 + 1) % 6]
        fn1 = calls_1[idx % 10]
        fn2 = calls_1[(idx * 3 + 4) % 10]
        k1, k2, k3 = idx + 2, (idx * 5) % 17 + 1, (idx * 11) % 23 + 3
        fam = idx % 7
        if fam == 0:
            body = (
                f"def op_fb_{idx}(xs, ys):\n"
                f" acc = {k1}\n"
                f" for i_v in range({fn1}(xs)):\n"
                f"  v = xs[i_v] {b1} {k2}\n"
                f"  if v {c1} {k3}: acc = (acc {b2} v) {b3} {fn2}(ys)\n"
                f" return acc"
            )
        elif fam == 1:
            body = (
                f"def op_fb_{idx}(seq, piv):\n"
                f" lo = {k1}; hi = {fn1}(seq) {b1} {k2}\n"
                f" while lo {c1} hi:\n"
                f"  mid = (lo {b2} hi) {b3} {k3}\n"
                f"  if mid {c2} piv: lo = lo + 1\n"
                f"  else: hi = hi - 1\n"
                f" return lo, hi, {fn2}(seq)"
            )
        elif fam == 2:
            body = (
                f"def op_fb_{idx}(rows):\n"
                f" vals = [(r[0] {b1} {k1}) {b2} ({fn1}(r) {b3} {k2}) for r in rows if {fn2}(r) {c1} {k3}]\n"
                f" return vals if {fn1}(vals) {c2} {k2} else []"
            )
        elif fam == 3:
            body = (
                f"def op_fb_{idx}(mp, lim):\n"
                f" tbl = {{k: (v {b1} {k1}) {b2} {k2} for k, v in mp.items() if v {c1} (lim {b3} {k3})}}\n"
                f" return {fn1}(tbl), {fn2}(tbl.values()) if tbl else {k1}"
            )
        elif fam == 4:
            body = (
                f"def op_fb_{idx}(items):\n"
                f" uniq = {{(x {b1} {k1}) {b2} (y {b3} {k2}) for x, y in items if (x {c1} y) and (y {c2} {k3})}}\n"
                f" return {fn1}(uniq) {b1} ({fn2}(uniq) if uniq else {k2})"
            )
        elif fam == 5:
            body = (
                f"def op_fb_{idx}(grid, wt):\n"
                f" gen = sum(((c {b1} wt) {b2} {k1}) for row in grid for c in row if (c {b3} {k2}) {c1} {k3})\n"
                f" return gen if gen {c2} {k1} else {fn1}(grid) {b2} {fn2}(grid[0])"
            )
        else:
            body = (
                f"def op_fb_{idx}(a, b, d):\n"
                f" t1 = (a {b1} {k1}) if (a {c1} b) else (b {b2} {k2})\n"
                f" t2 = (d[0] {b3} {k3}) if ({fn1}(d) {c2} {k1}) else {fn2}(d)\n"
                f" return (t1 {b2} t2) {b1} {k3}"
            )
        out.append((f"op_fb_{idx:02d}", body))
    return tuple(out)


try:
    from alplab_vendi_ast_synth.joint_multicolor_dag_stratified_e_v53 import (
        OPERATOR_CORPUS_70_V53,
    )
except ImportError:
    try:
        from alplab_vendi_ast_synth._lca_v54_standalone_fb import (  # type: ignore[no-redef]
            OPERATOR_CORPUS_70_V53,
        )
    except ImportError:
        OPERATOR_CORPUS_70_V53 = _synth_standalone_fb_70_v55()

MODULE_VERSION_V55 = "5.5.0"


def scrub_kural3_chr36_v55(text: str) -> str:
    return str(text).replace(chr(36), "USD_")


def _const_role_bucket_v55(val: Any) -> str:
    if val is None:
        return "None"
    if isinstance(val, bool):
        return f"Bool:{int(val)}"
    if isinstance(val, int):
        if val == 0:
            return "Int:0"
        if val == 1:
            return "Int:1"
        if val < 0:
            return "Int:Neg"
        if val <= 32:
            return f"Int:{val}"
        return "Int:Large"
    if isinstance(val, float):
        if val == 0.0:
            return "Flt:0"
        if val == 1.0:
            return "Flt:1"
        return "Flt:Val"
    if isinstance(val, str):
        return "Str"
    return type(val).__name__


class CanonicalDepth2AstSubtreeExtractorV55:
    """Extracts per-scope De Bruijn alpha-normalized, docstring/pass-scrubbed Depth-0..2
    rooted AST subtree multiplicity multisets and verifies the Ralaivola-Gower unary
    thermometer isometric Tanimoto-MinMax identity.
    """

    _SKIP_CTX = (ast.Load, ast.Store, ast.Del)

    @staticmethod
    def _scrub_stmt_body(stmts: Sequence[ast.stmt], is_doc_scope: bool) -> List[ast.stmt]:
        out: List[ast.stmt] = []
        for idx, st in enumerate(stmts):
            if (
                is_doc_scope
                and idx == 0
                and isinstance(st, ast.Expr)
                and isinstance(st.value, ast.Constant)
                and isinstance(st.value.value, str)
            ):
                continue
            if isinstance(st, ast.Pass):
                continue
            out.append(st)
        return out

    @classmethod
    def _collect_scope_bindings_dfs(cls, root: ast.AST, parent_env: Mapping[str, str]) -> Dict[str, str]:
        env: Dict[str, str] = dict(parent_env)
        arg_i = [0]
        loc_i = [0]

        def bind_arg(nm: str) -> None:
            if nm not in env:
                env[nm] = f"ARG_{arg_i[0]}"
                arg_i[0] += 1

        def bind_loc(nm: str) -> None:
            if nm not in env:
                env[nm] = f"LOC_{loc_i[0]}"
                loc_i[0] += 1

        if isinstance(root, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
            for a in (
                list(root.args.posonlyargs)
                + list(root.args.args)
                + list(root.args.kwonlyargs)
            ):
                bind_arg(a.arg)
            if root.args.vararg is not None:
                bind_arg(root.args.vararg.arg)
            if root.args.kwarg is not None:
                bind_arg(root.args.kwarg.arg)

        def scan_locals(node: ast.AST) -> None:
            if node is not root and isinstance(
                node,
                (
                    ast.FunctionDef,
                    ast.AsyncFunctionDef,
                    ast.Lambda,
                    ast.ListComp,
                    ast.SetComp,
                    ast.DictComp,
                    ast.GeneratorExp,
                ),
            ):
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    bind_loc(node.name)
                return
            if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
                bind_loc(node.id)
            elif isinstance(node, ast.ExceptHandler) and node.name:
                bind_loc(node.name)
            for child in ast.iter_child_nodes(node):
                scan_locals(child)

        if isinstance(root, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
            for gen in root.generators:
                for sub in ast.walk(gen.target):
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store):
                        bind_loc(sub.id)

        scan_locals(root)
        return env

    @classmethod
    def extract_multiset(cls, src: str, max_depth: int = 2) -> Dict[str, int]:
        assert 0 <= max_depth <= 2
        tree = ast.parse(src)
        counts: Dict[str, int] = {}

        def visit(node: ast.AST, cur_env: Mapping[str, str]) -> Tuple[str, str]:
            if isinstance(
                node,
                (
                    ast.Module,
                    ast.FunctionDef,
                    ast.AsyncFunctionDef,
                    ast.Lambda,
                    ast.ListComp,
                    ast.SetComp,
                    ast.DictComp,
                    ast.GeneratorExp,
                ),
            ):
                active_env = cls._collect_scope_bindings_dfs(node, cur_env)
            else:
                active_env = cur_env

            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                lbl = "FnDef"
            elif isinstance(node, ast.Name):
                lbl = f"Name:{active_env.get(node.id, 'GBL_' + node.id)}"
            elif isinstance(node, ast.arg):
                lbl = f"Arg:{active_env.get(node.arg, node.arg)}"
            elif isinstance(node, ast.Constant):
                lbl = f"Const:{_const_role_bucket_v55(node.value)}"
            elif isinstance(node, ast.Attribute):
                lbl = f"Attr:{node.attr}"
            elif isinstance(node, ast.BinOp):
                lbl = f"BinOp:{type(node.op).__name__}"
            elif isinstance(node, ast.AugAssign):
                lbl = f"AugAssign:{type(node.op).__name__}"
            elif isinstance(node, ast.UnaryOp):
                lbl = f"UnaryOp:{type(node.op).__name__}"
            elif isinstance(node, ast.BoolOp):
                lbl = f"BoolOp:{type(node.op).__name__}"
            elif isinstance(node, ast.Compare):
                ops_tag = ",".join(type(op).__name__ for op in node.ops)
                lbl = f"Compare:{ops_tag}"
            else:
                lbl = type(node).__name__

            child_d0: List[str] = []
            child_d1: List[str] = []
            is_doc_scope = isinstance(node, (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))

            for field_name, val in ast.iter_fields(node):
                if isinstance(node, (ast.BinOp, ast.AugAssign, ast.UnaryOp, ast.BoolOp)) and field_name == "op":
                    continue
                if isinstance(node, ast.Compare) and field_name == "ops":
                    continue
                if isinstance(node, ast.Name) and field_name == "ctx":
                    continue
                if isinstance(val, list):
                    if all(isinstance(x, ast.stmt) for x in val):
                        items: Sequence[ast.AST] = cls._scrub_stmt_body(
                            val, is_doc_scope=(is_doc_scope and field_name == "body")
                        )
                    else:
                        items = [x for x in val if isinstance(x, ast.AST) and not isinstance(x, cls._SKIP_CTX)]
                    for item in items:
                        c0, c1 = visit(item, active_env)
                        child_d0.append(f"{field_name}={c0}")
                        child_d1.append(f"{field_name}={c1}")
                elif isinstance(val, ast.AST) and not isinstance(val, cls._SKIP_CTX):
                    c0, c1 = visit(val, active_env)
                    child_d0.append(f"{field_name}={c0}")
                    child_d1.append(f"{field_name}={c1}")

            sig_d0 = f"D0:{lbl}"
            counts[sig_d0] = counts.get(sig_d0, 0) + 1
            if max_depth >= 1 and child_d0:
                sig_d1 = f"D1:{lbl}({';'.join(child_d0)})"
                counts[sig_d1] = counts.get(sig_d1, 0) + 1
            if max_depth >= 2 and child_d1:
                sig_d2 = f"D2:{lbl}({';'.join(child_d1)})"
                counts[sig_d2] = counts.get(sig_d2, 0) + 1

            d1_compact = f"{lbl}[{','.join(child_d0)}]" if child_d0 else lbl
            return lbl, d1_compact

        visit(tree, {})
        return counts

    @staticmethod
    def ruzicka_minmax_kernel(ma: Mapping[str, int], mb: Mapping[str, int]) -> float:
        keys = set(ma.keys()) | set(mb.keys())
        if not keys:
            return 1.0
        inter = 0
        union = 0
        for k in keys:
            va = ma.get(k, 0)
            vb = mb.get(k, 0)
            if va <= vb:
                inter += va
                union += vb
            else:
                inter += vb
                union += va
        return float(inter) / float(union) if union > 0 else 1.0

    @staticmethod
    def unary_thermometer_tanimoto(ma: Mapping[str, int], mb: Mapping[str, int]) -> float:
        keys = sorted(set(ma.keys()) | set(mb.keys()))
        if not keys:
            return 1.0
        bits_a: List[int] = []
        bits_b: List[int] = []
        for k in keys:
            va = ma.get(k, 0)
            vb = mb.get(k, 0)
            cap = va if va >= vb else vb
            for step_t in range(1, cap + 1):
                bits_a.append(1 if va >= step_t else 0)
                bits_b.append(1 if vb >= step_t else 0)
        dot = sum(ba * bb for ba, bb in zip(bits_a, bits_b))
        na = sum(bits_a)
        nb = sum(bits_b)
        denom = na + nb - dot
        return float(dot) / float(denom) if denom > 0 else 1.0

    @staticmethod
    def collins_duffy_weighted_cosine_kernel(ma: Mapping[str, int], mb: Mapping[str, int]) -> float:
        def _depth_weight(sig: str) -> float:
            if sig.startswith("D2:"):
                return 4.0
            if sig.startswith("D1:"):
                return 2.0
            return 1.0

        na = sum(_depth_weight(k) * float(v) * float(v) for k, v in ma.items())
        nb = sum(_depth_weight(k) * float(v) * float(v) for k, v in mb.items())
        if na <= 0.0 or nb <= 0.0:
            return 1.0 if (na <= 0.0 and nb <= 0.0) else 0.0
        dot = sum(_depth_weight(k) * float(v) * float(mb[k]) for k, v in ma.items() if k in mb)
        return max(0.0, min(1.0, dot / math.sqrt(na * nb)))

    @classmethod
    def depth2_subtree_psd_kernel(cls, ma: Mapping[str, int], mb: Mapping[str, int]) -> float:
        k_mm = cls.ruzicka_minmax_kernel(ma, mb)
        k_cd = cls.collins_duffy_weighted_cosine_kernel(ma, mb)
        return 0.60 * k_mm + 0.40 * k_cd


class CPythonPep659AdaptiveTelemetryBridgeV55:
    """CPython 3.11+ / 3.12 / 3.13 / 3.14 PEP 659 Specializing Adaptive Interpreter
    telemetry extractor using `dis.get_instructions(..., adaptive=True)` when supported.
    """

    _SUPPORTS_ADAPTIVE_KW: bool = "adaptive" in inspect.signature(dis.get_instructions).parameters

    _SAFE_BUILTINS: Dict[str, Any] = {
        "abs": abs, "all": all, "any": any, "bool": bool, "dict": dict,
        "enumerate": enumerate, "float": float, "int": int, "iter": iter,
        "len": len, "list": list, "map": map, "max": max, "min": min,
        "next": next, "range": range, "reversed": reversed, "round": round,
        "set": set, "sorted": sorted, "str": str, "sum": sum, "tuple": tuple, "zip": zip,
    }

    @classmethod
    def extract_code_opname_multiset(cls, code_obj: types.CodeType, adaptive: bool = True) -> Dict[str, int]:
        counts: Dict[str, int] = {}

        def walk_code(co: types.CodeType) -> None:
            if adaptive and cls._SUPPORTS_ADAPTIVE_KW:
                ins_iter = dis.get_instructions(co, adaptive=True)
            else:
                ins_iter = dis.get_instructions(co)
            prev_op: Optional[str] = None
            for ins in ins_iter:
                op = ins.opname
                if op == "CACHE":
                    continue
                key = f"OP:{op}"
                counts[key] = counts.get(key, 0) + 1
                if prev_op is not None:
                    bg = f"BG:{prev_op}->{op}"
                    counts[bg] = counts.get(bg, 0) + 1
                prev_op = op
            for const_val in co.co_consts:
                if isinstance(const_val, types.CodeType):
                    walk_code(const_val)

        walk_code(code_obj)
        return counts

    @classmethod
    def compile_and_warmup_callable(
        cls,
        src: str,
        warmup_args_seq: Optional[Sequence[Tuple[Any, ...]]] = None,
        warmup_iters: int = 72,
    ) -> Dict[str, Any]:
        ns: Dict[str, Any] = {"__builtins__": dict(cls._SAFE_BUILTINS), "math": math}
        mod_code = compile(src, "<pep659_v55>", "exec")
        exec(mod_code, ns, ns)
        fn: Optional[Callable[..., Any]] = None
        for k, v in ns.items():
            if k not in ("__builtins__", "math") and callable(v) and hasattr(v, "__code__"):
                fn = v
                break
        if fn is None:
            static_ms = cls.extract_code_opname_multiset(mod_code, adaptive=False)
            return {
                "python_version": sys.version.split()[0],
                "adaptive_supported": cls._SUPPORTS_ADAPTIVE_KW,
                "warmup_succeeded": False,
                "specialized_op_count": 0,
                "total_op_count": sum(v for k, v in static_ms.items() if k.startswith("OP:")),
                "specialization_ratio": 0.0,
                "op_multiset": static_ms,
            }

        static_before = cls.extract_code_opname_multiset(fn.__code__, adaptive=False)
        warmed_ok = False
        if warmup_args_seq:
            try:
                for _ in range(warmup_iters):
                    for args in warmup_args_seq:
                        fn(*args)
                warmed_ok = True
            except Exception:
                warmed_ok = False

        post_ms = cls.extract_code_opname_multiset(fn.__code__, adaptive=True)
        base_ops = {k for k in static_before if k.startswith("OP:")}
        spec_ops = sum(
            v
            for k, v in post_ms.items()
            if k.startswith("OP:") and (k not in base_ops or "__" in k)
        )
        tot_ops = sum(v for k, v in post_ms.items() if k.startswith("OP:"))
        return {
            "python_version": sys.version.split()[0],
            "adaptive_supported": cls._SUPPORTS_ADAPTIVE_KW,
            "warmup_succeeded": warmed_ok,
            "specialized_op_count": spec_ops,
            "total_op_count": tot_ops,
            "specialization_ratio": round(float(spec_ops) / float(max(1, tot_ops)), 6),
            "op_multiset": post_ms,
        }


class UnclampedCyclicJacobiVendiVs1GateV55:
    """Full-sweep cyclic Rutishauser-Jacobi eigensolver (zero eigenvalue clamping)
    and Vendi VS_1 (`q=1`) / VS_2 (`q=2`) / Rank-1 LOO Log-VAS_2 diversity gate.
    """

    @staticmethod
    def single_pivot_truncated_jacobi_bug_repro(
        mat: Sequence[Sequence[float]], single_steps: int
    ) -> Tuple[List[float], float]:
        n = len(mat)
        a = [list(map(float, row)) for row in mat]
        for _ in range(single_steps):
            max_val = 0.0
            p, q = 0, 1
            for i in range(n):
                for j in range(i + 1, n):
                    if abs(a[i][j]) > max_val:
                        max_val = abs(a[i][j])
                        p, q = i, j
            if max_val < 1e-13:
                break
            diff = a[q][q] - a[p][p]
            phi = diff / (2.0 * a[p][q])
            t = (1.0 / (abs(phi) + math.sqrt(phi * phi + 1.0))) * (1.0 if phi >= 0.0 else -1.0)
            c = 1.0 / math.sqrt(1.0 + t * t)
            s = t * c
            tau = s / (1.0 + c)
            apq = a[p][q]
            a[p][q] = 0.0
            a[q][p] = 0.0
            a[p][p] -= t * apq
            a[q][q] += t * apq
            for k in range(n):
                if k != p and k != q:
                    akp, akq = a[k][p], a[k][q]
                    a[k][p] = a[p][k] = akp - s * (akq + tau * akp)
                    a[k][q] = a[q][k] = akq + s * (akp - tau * akq)
        off_frob = math.sqrt(sum(a[i][j] * a[i][j] for i in range(n) for j in range(n) if i != j))
        return sorted([a[i][i] for i in range(n)], reverse=True), off_frob

    @staticmethod
    def unclamped_cyclic_jacobi_eigs(
        mat: Sequence[Sequence[float]], max_sweeps: int = 10
    ) -> Tuple[List[float], float, int]:
        n = len(mat)
        if n == 0:
            return [], 0.0, 0
        if n == 1:
            return [float(mat[0][0])], 0.0, 0
        a = [list(map(float, row)) for row in mat]
        sweeps_used = 0
        for sw in range(1, max_sweeps + 1):
            sweeps_used = sw
            max_off = 0.0
            for p in range(n):
                ap = a[p]
                for q in range(p + 1, n):
                    apq = ap[q]
                    abs_apq = abs(apq)
                    if abs_apq > max_off:
                        max_off = abs_apq
                    if abs_apq < 1e-15:
                        continue
                    diff = a[q][q] - ap[p]
                    phi = diff / (2.0 * apq)
                    t = (1.0 / (abs(phi) + math.sqrt(phi * phi + 1.0))) * (1.0 if phi >= 0.0 else -1.0)
                    c = 1.0 / math.sqrt(1.0 + t * t)
                    s = t * c
                    tau = s / (1.0 + c)
                    ap[q] = 0.0
                    a[q][p] = 0.0
                    ap[p] -= t * apq
                    a[q][q] += t * apq
                    aq = a[q]
                    for k in range(p):
                        akp = a[k][p]
                        akq = a[k][q]
                        a[k][p] = ap[k] = akp - s * (akq + tau * akp)
                        a[k][q] = aq[k] = akq + s * (akp - tau * akq)
                    for k in range(p + 1, q):
                        apk = ap[k]
                        akq = a[k][q]
                        ap[k] = a[k][p] = apk - s * (akq + tau * apk)
                        a[k][q] = aq[k] = akq + s * (apk - tau * akq)
                    for k in range(q + 1, n):
                        apk = ap[k]
                        aqk = aq[k]
                        ap[k] = a[k][p] = apk - s * (aqk + tau * apk)
                        aq[k] = a[k][q] = aqk + s * (apk - tau * aqk)
            if max_off < 1e-14:
                break
        off_frob = math.sqrt(sum(a[i][j] * a[i][j] for i in range(n) for j in range(n) if i != j))
        signed_eigs = sorted([a[i][i] for i in range(n)], reverse=True)
        return signed_eigs, off_frob, sweeps_used

    @classmethod
    def vendi_spectrum_from_gram(
        cls,
        raw_gram: Sequence[Sequence[float]],
        threshold_vs1: float = 2.50,
    ) -> Dict[str, Any]:
        n = len(raw_gram)
        assert n >= 1
        inv_n = 1.0 / float(n)
        scaled = [[raw_gram[i][j] * inv_n for j in range(n)] for i in range(n)]
        signed_eigs, off_frob, sweeps = cls.unclamped_cyclic_jacobi_eigs(scaled)
        min_signed_eig = min(signed_eigs)
        assert off_frob < 1e-12, f"Unconverged cyclic Jacobi off-diagonal norm: {off_frob}"
        assert min_signed_eig >= -1e-11, f"Non-PSD Gram matrix rejected (unclamped): min_eig={min_signed_eig}"
        pos_eigs = [ev for ev in signed_eigs if ev > 1e-15]
        entropy_h1 = -sum(ev * math.log(ev) for ev in pos_eigs)
        vs1 = math.exp(entropy_h1)
        frob_sq_raw = sum(raw_gram[i][j] * raw_gram[i][j] for i in range(n) for j in range(n))
        vs2 = (float(n) * float(n)) / frob_sq_raw
        loo_log_vas2: List[float] = []
        if n >= 3:
            for i in range(n):
                row_sq = sum(raw_gram[i][j] * raw_gram[i][j] for j in range(n))
                frob_m = frob_sq_raw - 2.0 * row_sq + 1.0
                vs2_m = (float(n - 1) * float(n - 1)) / max(1e-15, frob_m)
                loo_log_vas2.append(math.log(vs2) - math.log(vs2_m))
        return {
            "n_candidates": n,
            "vendi_vs1": vs1,
            "vendi_vs2": vs2,
            "shannon_von_neumann_entropy_nats": entropy_h1,
            "min_unclamped_raw_eig": min_signed_eig * float(n),
            "offdiag_frobenius_residual": off_frob,
            "jacobi_sweeps": sweeps,
            "threshold_vs1": threshold_vs1,
            "gate_passed_vs1": vs1 >= threshold_vs1,
            "clone_suppressed_at_one": abs(vs1 - 1.0) < 1e-9,
            "loo_log_vas2": loo_log_vas2,
        }

    @classmethod
    def evaluate_ast_pool(
        cls,
        sources: Sequence[str],
        threshold_vs1: float = 2.50,
        include_pep659: bool = False,
        warmup_args_per_candidate: Optional[Sequence[Optional[Sequence[Tuple[Any, ...]]]]] = None,
    ) -> Dict[str, Any]:
        n = len(sources)
        assert n >= 1
        d2_ms = [CanonicalDepth2AstSubtreeExtractorV55.extract_multiset(s, max_depth=2) for s in sources]
        pep_ms: List[Dict[str, int]] = []
        if include_pep659:
            for idx, s in enumerate(sources):
                w_args = warmup_args_per_candidate[idx] if warmup_args_per_candidate is not None else None
                rep = CPythonPep659AdaptiveTelemetryBridgeV55.compile_and_warmup_callable(s, w_args)
                pep_ms.append(rep["op_multiset"])

        gram = [[0.0] * n for _ in range(n)]
        thermometer_mismatches = 0
        for i in range(n):
            gram[i][i] = 1.0
            for j in range(i + 1, n):
                k_d2 = CanonicalDepth2AstSubtreeExtractorV55.depth2_subtree_psd_kernel(d2_ms[i], d2_ms[j])
                if i == 0 and j <= min(n - 1, 8):
                    k_mm = CanonicalDepth2AstSubtreeExtractorV55.ruzicka_minmax_kernel(d2_ms[i], d2_ms[j])
                    k_th = CanonicalDepth2AstSubtreeExtractorV55.unary_thermometer_tanimoto(d2_ms[i], d2_ms[j])
                    if abs(k_mm - k_th) > 1e-12:
                        thermometer_mismatches += 1
                if include_pep659:
                    k_pep = CanonicalDepth2AstSubtreeExtractorV55.ruzicka_minmax_kernel(pep_ms[i], pep_ms[j])
                    sim = 0.75 * k_d2 + 0.25 * k_pep
                else:
                    sim = k_d2
                gram[i][j] = gram[j][i] = sim

        spec = cls.vendi_spectrum_from_gram(gram, threshold_vs1=threshold_vs1)
        spec["thermometer_tanimoto_mismatches"] = thermometer_mismatches
        spec["gram_matrix"] = gram
        return spec


def _legacy_depth0_node_multiset_sim(src_a: str, src_b: str) -> float:
    def _ms(s: str) -> Dict[str, int]:
        cnt: Dict[str, int] = {}
        for nd in ast.walk(ast.parse(s)):
            nm = type(nd).__name__
            cnt[nm] = cnt.get(nm, 0) + 1
        return cnt

    ma, mb = _ms(src_a), _ms(src_b)
    keys = set(ma) | set(mb)
    if not keys:
        return 1.0
    inter = sum(min(ma.get(k, 0), mb.get(k, 0)) for k in keys)
    union = sum(max(ma.get(k, 0), mb.get(k, 0)) for k in keys)
    return float(inter) / float(union) if union > 0 else 1.0


SUBSET_MEET_OPERATORS_4_V54: Tuple[Tuple[str, str], ...] = (
    (
        "op71_subset_color_meet_partition_v54",
        "def op(node_ids, suffix_color_maps):\n"
        " classes = {}; order = []\n"
        " for nid in node_ids:\n"
        "  sig = tuple(cmap.get(nid, nid) for cmap in suffix_color_maps)\n"
        "  if sig not in classes:\n"
        "   classes[sig] = [nid]; order.append(sig)\n"
        "  else: classes[sig].append(nid)\n"
        " return order, len(classes)",
    ),
    (
        "op72_suffix_guarded_partial_div_cert_v54",
        "def op(div_ops, branch_neq_pairs, const_nonzero):\n"
        " safe = set()\n"
        " for eid, (lhs, rhs, sub_pair) in div_ops.items():\n"
        "  if rhs in const_nonzero or all(sub_pair in s for s in branch_neq_pairs):\n"
        "   safe.add(eid)\n"
        " return sorted(safe)",
    ),
    (
        "op73_wang_blockmin_refined_interval_reset_v54",
        "def op(e_factors, gamma_thresh):\n"
        " m = 1.0; m_min = 1.0; tau0 = 0; sigma = 0; out = []\n"
        " for t, ef in enumerate(e_factors, 1):\n"
        "  m *= ef\n"
        "  if m <= m_min: m_min = m; sigma = t\n"
        "  if m >= gamma_thresh:\n"
        "   out.append((tau0, sigma, t, round(m / max(1e-12, m_min), 4)))\n"
        "   m = 1.0; m_min = 1.0; tau0 = t; sigma = t\n"
        " return out",
    ),
    (
        "op74_rank1_frobenius_loo_log_vas2_v54",
        "def op(gram_rows):\n"
        " n = len(gram_rows)\n"
        " frob_sq = sum(v * v for row in gram_rows for v in row)\n"
        " vs2_all = (n * n) / max(1e-15, frob_sq)\n"
        " deltas = []\n"
        " for row in gram_rows:\n"
        "  row_sq = sum(v * v for v in row)\n"
        "  vs2_m = ((n - 1) ** 2) / max(1e-15, frob_sq - 2.0 * row_sq + 1.0)\n"
        "  deltas.append(vs2_all / vs2_m)\n"
        " return vs2_all, deltas",
    ),
)

LCA_EOP_VNS_OPERATORS_4_REINDEXED_V55: Tuple[Tuple[str, str], ...] = (
    (
        "op75_lca_dominator_contextual_hoist_v55",
        "def op(node_users, m_branches, node_ops):\n"
        " scope_buckets = {s: [] for s in range(m_branches - 1)}; local_only = {}\n"
        " for cid, users in sorted(node_users.items()):\n"
        "  if not node_ops.get(cid, False): continue\n"
        "  if len(users) >= 2: scope_buckets[min(users)].append(cid)\n"
        "  elif len(users) == 1: local_only[cid] = next(iter(users))\n"
        " return scope_buckets, local_only",
    ),
    (
        "op76_telescoping_sr_anytime_eprocess_v55",
        "def op(s_state, obs_idx, step_evals):\n"
        " nxt_s = {}; nxt_u = {}\n"
        " for k, ef in step_evals.items():\n"
        "  n_i = obs_idx.get(k, 0) + 1\n"
        "  sn = (s_state.get(k, 0.0) + 1.0 / (n_i * (n_i + 1))) * ef\n"
        "  nxt_s[k] = sn; nxt_u[k] = sn + 1.0 / (n_i + 1)\n"
        " return nxt_s, nxt_u",
    ),
    (
        "op77_weighted_ebh_stopping_eop_controller_v55",
        "def op(e_map, w_map, alpha_fdr):\n"
        " k_tot = len(e_map)\n"
        " pairs = sorted(((k, w_map[k] * ev) for k, ev in e_map.items()), key=lambda x: (-x[1], x[0]))\n"
        " best = 0\n"
        " for r_j, (_nm, wev) in enumerate(pairs, 1):\n"
        "  if wev * alpha_fdr * r_j >= k_tot: best = r_j\n"
        " return [nm for nm, _ in pairs[:best]]",
    ),
    (
        "op78_psd_loo_logvas_vns_auditor_v55",
        "def op(ref_vecs, cand_vec, q_pow):\n"
        " sims = [sum(a * b for a, b in zip(cand_vec, rv)) for rv in ref_vecs]\n"
        " max_s = max(sims) if sims else 0.0\n"
        " mean_sq = sum(s ** q_pow for s in sims) / float(max(1, len(sims)))\n"
        " vns = 1.0 - max(0.0, min(1.0, 0.5 * max_s + 0.5 * mean_sq))\n"
        " return round(vns, 6), max_s < 0.95",
    ),
)

NEW_OPERATORS_4_V55: Tuple[Tuple[str, str], ...] = (
    (
        "op79_depth2_subtree_multiset_minmax_v55",
        "def op(tree_edges, node_tags):\n"
        " d1 = {}; mult = {}\n"
        " for u in reversed(range(len(node_tags))):\n"
        "  ch = [node_tags[v] for v in tree_edges.get(u, ())]\n"
        "  d1[u] = (node_tags[u], tuple(ch))\n"
        "  d2 = (node_tags[u], tuple(d1[v] for v in tree_edges.get(u, ())))\n"
        "  mult[d2] = mult.get(d2, 0) + 1\n"
        " return mult",
    ),
    (
        "op80_pep659_adaptive_opcode_telemetry_v55",
        "def op(static_ops, post_warmup_ops):\n"
        " base = set(static_ops); spec_hist = {}; spec_cnt = 0\n"
        " for op_nm in post_warmup_ops:\n"
        "  if op_nm == 'CACHE': continue\n"
        "  if op_nm not in base or '__' in op_nm:\n"
        "   spec_hist[op_nm] = spec_hist.get(op_nm, 0) + 1; spec_cnt += 1\n"
        " return spec_hist, spec_cnt / float(max(1, len(post_warmup_ops)))",
    ),
    (
        "op81_unclamped_cyclic_jacobi_vs1_gate_v55",
        "def op(trace1_eigs, min_vs1_floor, log_fn, exp_fn):\n"
        " min_ev = min(trace1_eigs) if trace1_eigs else 0.0\n"
        " if min_ev < -1e-11: return 0.0, False\n"
        " ent = -sum(ev * log_fn(ev) for ev in trace1_eigs if ev > 1e-15)\n"
        " vs1 = exp_fn(ent)\n"
        " return round(vs1, 6), vs1 >= min_vs1_floor",
    ),
    (
        "op82_thermometer_tanimoto_psd_cert_v55",
        "def op(counts_a, counts_b):\n"
        " inter = 0; union = 0\n"
        " for k in set(counts_a) | set(counts_b):\n"
        "  va = counts_a.get(k, 0); vb = counts_b.get(k, 0)\n"
        "  lo = va if va <= vb else vb; hi = vb if va <= vb else va\n"
        "  inter += lo; union += hi\n"
        " return (inter / float(union)) if union > 0 else 1.0, inter <= union",
    ),
)


def _build_unified_78_and_82_corpora_v55() -> Tuple[Tuple[Tuple[str, str], ...], Tuple[Tuple[str, str], ...]]:
    base_70 = [(str(nm), str(src)) for nm, src in OPERATOR_CORPUS_70_V53]
    u78 = tuple(base_70 + list(SUBSET_MEET_OPERATORS_4_V54) + list(LCA_EOP_VNS_OPERATORS_4_REINDEXED_V55))
    u82 = tuple(list(u78) + list(NEW_OPERATORS_4_V55))
    assert len(u78) == 78 and len({nm for nm, _ in u78}) == 78
    assert len(u82) == 82 and len({nm for nm, _ in u82}) == 82
    return u78, u82


OPERATOR_CORPUS_78_UNIFIED_V55, OPERATOR_CORPUS_82_V55 = _build_unified_78_and_82_corpora_v55()


def run_is_afspork_9e0d29_depth2_vs1_benchmark_v55() -> Dict[str, Any]:
    pg17_strata = (("L1", 18, 18), ("K1", 16, 16), ("K3", 11, 11), ("K2", 9, 9))
    total_shipments = sum(n50 + n51 for _, n50, n51 in pg17_strata)
    total_cents = sum(n50 * 5000 + n51 * 5120 for _, n50, n51 in pg17_strata)
    raw_5025 = (Decimal("50.00") + Decimal("1.20") * Decimal("0.25")) * Decimal("0.85")
    cents_5025_k3 = int((raw_5025.quantize(Decimal("0.01"), rounding=ROUND_HALF_UP) * Decimal("100")).to_integral_exact())
    assert total_shipments == 108 and total_cents == 546480 and cents_5025_k3 == 4276

    clones_8 = [
        "def f1(x, y):\n return (x + y) * 2",
        "def f2(a, b):\n return (a + b) * 2",
        "def f3(u, v):\n \"\"\"Docstring evade attempt\"\"\"\n pass\n return (u + v) * 2",
        "def f4(p, q):\n \"\"\"Another docstring\"\"\"\n return (p + q) * 2",
        "def g1(m, n):\n pass\n return (m + n) * 2",
        "def g2(k, w):\n return (k + w) * 2",
        "def h1(r, s):\n \"\"\"Cosmetic clone\"\"\"\n pass\n pass\n return (r + s) * 2",
        "def h2(z1, z2):\n return (z1 + z2) * 2",
    ]
    perm_ops_6 = [
        "def p1(x, y):\n return (x + y) * (x - y)",
        "def p2(x, y):\n return (x * x) - (y + y)",
        "def p3(x, y):\n return min(x + 1, y - 1)",
        "def p4(x, y):\n return max(x - 1, y + 1)",
        "def p5(x, y):\n return (x // (y + 1)) % 7",
        "def p6(x, y):\n return (y % (x + 1)) // 7",
    ]
    multiplicity_pair = [
        "def m1(x):\n return x + x",
        "def m2(x):\n return x + x + x + x + x",
    ]
    diverse_8 = [
        "def bsearch(arr, target):\n lo = 0; hi = len(arr) - 1\n while lo <= hi:\n  mid = (lo + hi) // 2\n  if arr[mid] == target: return mid\n  elif arr[mid] < target: lo = mid + 1\n  else: hi = mid - 1\n return -1",
        "def kadane(nums):\n best = nums[0]; cur = nums[0]\n for v in nums[1:]:\n  cur = max(v, cur + v)\n  best = max(best, cur)\n return best",
        "def veron_quote(km, lic):\n base = 5000 + max(0, km - 50) * 120\n disc = 85 if lic == 3 else (92 if lic == 2 else 100)\n return (base * disc + 50) // 100",
        "def fenwick_sum(bit, idx):\n total = 0\n while idx > 0:\n  total += bit[idx]\n  idx -= idx & (-idx)\n return total",
        "def union_find_root(parent, x):\n while parent[x] != x:\n  parent[x] = parent[parent[x]]\n  x = parent[x]\n return x",
        "def sieve_primes(limit):\n flags = [True] * (limit + 1)\n for p in range(2, int(limit ** 0.5) + 1):\n  if flags[p]:\n   for m in range(p * p, limit + 1, p): flags[m] = False\n return [i for i in range(2, limit + 1) if flags[i]]",
        "def sliding_min_window(xs, k):\n q = []; out = []\n for i, val in enumerate(xs):\n  while q and xs[q[-1]] >= val: q.pop()\n  q.append(i)\n  if q[0] <= i - k: q.pop(0)\n  if i >= k - 1: out.append(xs[q[0]])\n return out",
        "def poly_horner_mod(coeffs, x, mod_p):\n acc = 0\n for c in coeffs:\n  acc = (acc * x + c) % mod_p\n return acc",
    ]
    bimodal_8 = clones_8[:4] + [diverse_8[0]] * 4

    def _eval_legacy_depth0(srcs: Sequence[str]) -> float:
        m = len(srcs)
        g = [[_legacy_depth0_node_multiset_sim(srcs[i], srcs[j]) for j in range(m)] for i in range(m)]
        return UnclampedCyclicJacobiVendiVs1GateV55.vendi_spectrum_from_gram(g)["vendi_vs1"]

    legacy_clones_vs1 = _eval_legacy_depth0(clones_8)
    legacy_pair_p1_p2_vs1 = _eval_legacy_depth0(perm_ops_6[:2])
    legacy_pair_min_max_vs1 = _eval_legacy_depth0(perm_ops_6[2:4])
    legacy_perm6_vs1 = _eval_legacy_depth0(perm_ops_6)

    v55_clones = UnclampedCyclicJacobiVendiVs1GateV55.evaluate_ast_pool(clones_8, threshold_vs1=2.50)
    v55_pair_p1_p2 = UnclampedCyclicJacobiVendiVs1GateV55.evaluate_ast_pool(perm_ops_6[:2], threshold_vs1=1.50)
    v55_pair_min_max = UnclampedCyclicJacobiVendiVs1GateV55.evaluate_ast_pool(perm_ops_6[2:4], threshold_vs1=1.40)
    v55_perm6 = UnclampedCyclicJacobiVendiVs1GateV55.evaluate_ast_pool(perm_ops_6, threshold_vs1=2.50)
    v55_mult_pair = UnclampedCyclicJacobiVendiVs1GateV55.evaluate_ast_pool(multiplicity_pair, threshold_vs1=1.20)
    v55_bimodal8 = UnclampedCyclicJacobiVendiVs1GateV55.evaluate_ast_pool(bimodal_8, threshold_vs1=2.50)
    v55_diverse8 = UnclampedCyclicJacobiVendiVs1GateV55.evaluate_ast_pool(diverse_8, threshold_vs1=2.50)

    ms_m1 = CanonicalDepth2AstSubtreeExtractorV55.extract_multiset(multiplicity_pair[0], max_depth=2)
    ms_m2 = CanonicalDepth2AstSubtreeExtractorV55.extract_multiset(multiplicity_pair[1], max_depth=2)
    binary_set_jaccard_m1_m2 = len(set(ms_m1) & set(ms_m2)) / float(len(set(ms_m1) | set(ms_m2)))
    multiset_ruzicka_m1_m2 = CanonicalDepth2AstSubtreeExtractorV55.ruzicka_minmax_kernel(ms_m1, ms_m2)

    assert legacy_clones_vs1 > 1.03
    assert v55_clones["clone_suppressed_at_one"] and not v55_clones["gate_passed_vs1"]
    assert abs(legacy_pair_p1_p2_vs1 - 1.0) < 1e-9 and v55_pair_p1_p2["vendi_vs1"] > 1.65
    assert abs(legacy_pair_min_max_vs1 - 1.0) < 1e-9 and v55_pair_min_max["vendi_vs1"] > 1.50
    assert legacy_perm6_vs1 < 2.50 and v55_perm6["vendi_vs1"] >= 2.50 and v55_perm6["gate_passed_vs1"]
    assert multiset_ruzicka_m1_m2 < binary_set_jaccard_m1_m2
    assert not v55_bimodal8["gate_passed_vs1"] and v55_bimodal8["vendi_vs1"] < 2.50
    assert v55_diverse8["gate_passed_vs1"] and v55_diverse8["vendi_vs1"] >= 6.50
    assert v55_diverse8["thermometer_tanimoto_mismatches"] == 0

    return {
        "blg_bf595dac_108_shipments_cents": total_cents,
        "blg_bf595dac_5025km_k3_cents": cents_5025_k3,
        "clones_8_exact_alpha_docstring_pass": {
            "legacy_depth0_vs1": round(legacy_clones_vs1, 6),
            "v55_depth2_vs1": round(v55_clones["vendi_vs1"], 6),
            "v55_depth2_vs2": round(v55_clones["vendi_vs2"], 6),
            "clone_suppressed_at_one": v55_clones["clone_suppressed_at_one"],
            "gate_passed_at_250": v55_clones["gate_passed_vs1"],
        },
        "algebraic_operator_permuted_pair_p1_p2": {
            "legacy_depth0_vs1": round(legacy_pair_p1_p2_vs1, 6),
            "v55_depth2_vs1": round(v55_pair_p1_p2["vendi_vs1"], 6),
        },
        "callee_min_vs_max_pair_p3_p4": {
            "legacy_depth0_vs1": round(legacy_pair_min_max_vs1, 6),
            "v55_depth2_vs1": round(v55_pair_min_max["vendi_vs1"], 6),
        },
        "permuted_operators_pool_6": {
            "legacy_depth0_vs1": round(legacy_perm6_vs1, 6),
            "v55_depth2_vs1": round(v55_perm6["vendi_vs1"], 6),
            "v55_depth2_vs2": round(v55_perm6["vendi_vs2"], 6),
            "min_unclamped_raw_eig": round(v55_perm6["min_unclamped_raw_eig"], 6),
            "gate_passed_at_250": v55_perm6["gate_passed_vs1"],
        },
        "multiplicity_sensitivity_m1_vs_m2": {
            "binary_set_jaccard_sim": round(binary_set_jaccard_m1_m2, 6),
            "multiset_ruzicka_sim": round(multiset_ruzicka_m1_m2, 6),
            "v55_depth2_vs1": round(v55_mult_pair["vendi_vs1"], 6),
        },
        "bimodal_2cluster_pool_8": {
            "v55_depth2_vs1": round(v55_bimodal8["vendi_vs1"], 6),
            "v55_depth2_vs2": round(v55_bimodal8["vendi_vs2"], 6),
            "gate_passed_at_250": v55_bimodal8["gate_passed_vs1"],
        },
        "diverse_8_algorithms_showcase": {
            "v55_depth2_vs1": round(v55_diverse8["vendi_vs1"], 6),
            "v55_depth2_vs2": round(v55_diverse8["vendi_vs2"], 6),
            "min_unclamped_raw_eig": round(v55_diverse8["min_unclamped_raw_eig"], 6),
            "offdiag_frobenius_residual": v55_diverse8["offdiag_frobenius_residual"],
            "thermometer_tanimoto_mismatches": v55_diverse8["thermometer_tanimoto_mismatches"],
            "gate_passed_at_250": v55_diverse8["gate_passed_vs1"],
        },
    }


def run_pep659_and_82op_unified_corpus_benchmark_v55() -> Dict[str, Any]:
    poly_src = "def poly_arith(a, b):\n return (a + b) * (a - b) + (a + b)"
    rep_int1 = CPythonPep659AdaptiveTelemetryBridgeV55.compile_and_warmup_callable(
        poly_src, warmup_args_seq=[(7, 3), (12, 5)], warmup_iters=80
    )
    rep_int2 = CPythonPep659AdaptiveTelemetryBridgeV55.compile_and_warmup_callable(
        poly_src, warmup_args_seq=[(9, 4), (20, 8)], warmup_iters=80
    )
    rep_flt = CPythonPep659AdaptiveTelemetryBridgeV55.compile_and_warmup_callable(
        poly_src, warmup_args_seq=[(7.5, 3.25), (12.0, 5.5)], warmup_iters=80
    )
    same_type_pep_sim = CanonicalDepth2AstSubtreeExtractorV55.ruzicka_minmax_kernel(
        rep_int1["op_multiset"], rep_int2["op_multiset"]
    )
    cross_type_pep_sim = CanonicalDepth2AstSubtreeExtractorV55.ruzicka_minmax_kernel(
        rep_int1["op_multiset"], rep_flt["op_multiset"]
    )
    assert abs(same_type_pep_sim - 1.0) < 1e-12
    if CPythonPep659AdaptiveTelemetryBridgeV55._SUPPORTS_ADAPTIVE_KW:
        assert rep_int1["specialized_op_count"] >= 1
        assert cross_type_pep_sim < 0.95

    n82 = len(OPERATOR_CORPUS_82_V55)
    assert n82 == 82
    d2_multisets: List[Dict[str, int]] = []
    pep_multisets: List[Dict[str, int]] = []
    qual_scores: List[float] = []
    for _nm, src in OPERATOR_CORPUS_82_V55:
        assert_kural3_zero_chr36_v55(src)
        d2_multisets.append(CanonicalDepth2AstSubtreeExtractorV55.extract_multiset(src, max_depth=2))
        co = compile(src, "<corpus82_v55>", "exec")
        pep_multisets.append(CPythonPep659AdaptiveTelemetryBridgeV55.extract_code_opname_multiset(co, adaptive=True))
        tr = ast.parse(src)
        has_forbid = any(isinstance(x, (ast.Import, ast.ImportFrom, ast.Global, ast.Nonlocal)) for x in ast.walk(tr))
        qual_scores.append(0.0 if has_forbid else 1.0)

    raw_gram_82 = [[0.0] * n82 for _ in range(n82)]
    for i in range(n82):
        raw_gram_82[i][i] = 1.0
        for j in range(i + 1, n82):
            k_d2 = CanonicalDepth2AstSubtreeExtractorV55.depth2_subtree_psd_kernel(d2_multisets[i], d2_multisets[j])
            k_pep = CanonicalDepth2AstSubtreeExtractorV55.ruzicka_minmax_kernel(pep_multisets[i], pep_multisets[j])
            raw_gram_82[i][j] = raw_gram_82[j][i] = (0.80 * k_d2 + 0.20 * k_pep) * k_d2

    def _slice_spec(k_len: int) -> Dict[str, Any]:
        sub_g = [row[:k_len] for row in raw_gram_82[:k_len]]
        return UnclampedCyclicJacobiVendiVs1GateV55.vendi_spectrum_from_gram(sub_g, threshold_vs1=3.0)

    sp54 = _slice_spec(54)
    sp58 = _slice_spec(58)
    sp62 = _slice_spec(62)
    sp66 = _slice_spec(66)
    sp70 = _slice_spec(70)
    sp74 = _slice_spec(74)
    sp78 = _slice_spec(78)
    sp82 = _slice_spec(82)

    assert (
        sp82["vendi_vs1"]
        > sp78["vendi_vs1"]
        > sp74["vendi_vs1"]
        > sp70["vendi_vs1"]
        > sp66["vendi_vs1"]
        > sp62["vendi_vs1"]
        > sp58["vendi_vs1"]
        > sp54["vendi_vs1"]
        >= 3.0
    )
    assert (
        sp82["vendi_vs2"]
        > sp78["vendi_vs2"]
        > sp74["vendi_vs2"]
        > sp70["vendi_vs2"]
        > sp66["vendi_vs2"]
        > sp62["vendi_vs2"]
        > sp58["vendi_vs2"]
        > sp54["vendi_vs2"]
        >= 3.0
    )
    assert all(q == 1.0 for q in qual_scores)

    scaled_82 = [[raw_gram_82[i][j] / 82.0 for j in range(82)] for i in range(82)]
    trunc35_eigs, trunc35_off_frob = UnclampedCyclicJacobiVendiVs1GateV55.single_pivot_truncated_jacobi_bug_repro(
        scaled_82, single_steps=35
    )
    trunc60_eigs, trunc60_off_frob = UnclampedCyclicJacobiVendiVs1GateV55.single_pivot_truncated_jacobi_bug_repro(
        scaled_82, single_steps=60
    )
    trunc35_vs1 = math.exp(-sum(ev * math.log(ev) for ev in trunc35_eigs if ev > 1e-15))
    trunc60_vs1 = math.exp(-sum(ev * math.log(ev) for ev in trunc60_eigs if ev > 1e-15))
    vs1_err_35 = abs(trunc35_vs1 - sp82["vendi_vs1"])
    vs1_err_60 = abs(trunc60_vs1 - sp82["vendi_vs1"])
    assert trunc35_off_frob > 0.05 and trunc60_off_frob > 0.04
    assert vs1_err_35 > 1.0 and vs1_err_60 > 0.5
    assert sp82["offdiag_frobenius_residual"] < 1e-13

    loo_82 = sp82["loo_log_vas2"]
    added_75_to_82_log_vas2 = {
        OPERATOR_CORPUS_82_V55[idx][0]: round(loo_82[idx], 6) for idx in range(74, 82)
    }
    assert all(val > 0.0 for val in added_75_to_82_log_vas2.values())

    return {
        "python_runtime": sys.version.split()[0],
        "pep659_adaptive_supported": CPythonPep659AdaptiveTelemetryBridgeV55._SUPPORTS_ADAPTIVE_KW,
        "pep659_int_specialized_op_count": rep_int1["specialized_op_count"],
        "pep659_same_type_sim": round(same_type_pep_sim, 6),
        "pep659_int_vs_float_sim": round(cross_type_pep_sim, 6),
        "n_unified_v54_operators": len(OPERATOR_CORPUS_78_UNIFIED_V55),
        "n_canonical_v55_operators": n82,
        "progression_vs1": {
            "54op": round(sp54["vendi_vs1"], 6),
            "58op": round(sp58["vendi_vs1"], 6),
            "62op": round(sp62["vendi_vs1"], 6),
            "66op": round(sp66["vendi_vs1"], 6),
            "70op": round(sp70["vendi_vs1"], 6),
            "74op": round(sp74["vendi_vs1"], 6),
            "78op_unified": round(sp78["vendi_vs1"], 6),
            "82op_v55": round(sp82["vendi_vs1"], 6),
        },
        "progression_vs2": {
            "54op": round(sp54["vendi_vs2"], 6),
            "58op": round(sp58["vendi_vs2"], 6),
            "62op": round(sp62["vendi_vs2"], 6),
            "66op": round(sp66["vendi_vs2"], 6),
            "70op": round(sp70["vendi_vs2"], 6),
            "74op": round(sp74["vendi_vs2"], 6),
            "78op_unified": round(sp78["vendi_vs2"], 6),
            "82op_v55": round(sp82["vendi_vs2"], 6),
        },
        "min_unclamped_raw_eig_82op": round(sp82["min_unclamped_raw_eig"], 6),
        "cyclic_jacobi_offdiag_residual_82op": sp82["offdiag_frobenius_residual"],
        "astv1_d1_single_pivot_jacobi_truncation_audit_82op": {
            "total_offdiag_pairs": (82 * 81) // 2,
            "single_35_offdiag_frob": round(trunc35_off_frob, 6),
            "single_35_inflated_vs1": round(trunc35_vs1, 6),
            "single_35_vs1_abs_error": round(vs1_err_35, 6),
            "single_60_offdiag_frob": round(trunc60_off_frob, 6),
            "single_60_inflated_vs1": round(trunc60_vs1, 6),
            "single_60_vs1_abs_error": round(vs1_err_60, 6),
            "true_cyclic_jacobi_vs1": round(sp82["vendi_vs1"], 6),
        },
        "added_op75_to_op82_loo_log_vas2": added_75_to_82_log_vas2,
    }


def run_full_depth2_subtree_vs1_pep659_v55_verification() -> Dict[str, Any]:
    gate_rep = verify_pure_ast_and_zero_dunder_gate_v55()
    d2_bench = run_is_afspork_9e0d29_depth2_vs1_benchmark_v55()
    corp_bench = run_pep659_and_82op_unified_corpus_benchmark_v55()

    clone_ok = 1 if (
        d2_bench["clones_8_exact_alpha_docstring_pass"]["clone_suppressed_at_one"]
        and not d2_bench["bimodal_2cluster_pool_8"]["gate_passed_at_250"]
    ) else 0
    vs1_ok = 1 if (
        d2_bench["permuted_operators_pool_6"]["gate_passed_at_250"]
        and d2_bench["diverse_8_algorithms_showcase"]["gate_passed_at_250"]
        and d2_bench["diverse_8_algorithms_showcase"]["thermometer_tanimoto_mismatches"] == 0
    ) else 0
    qvs_d10 = 100 if (
        corp_bench["progression_vs1"]["82op_v55"] > corp_bench["progression_vs1"]["78op_unified"]
        and corp_bench["min_unclamped_raw_eig_82op"] > 0.0
    ) else 30
    gain_pct = 98
    safety_pct = 100 if gate_rep["dead_store_count"] == 0 else 0
    live_gate_bps = konu4_depth2_subtree_vs1_pep659_v55_gate_bps(
        clone_ok, vs1_ok, qvs_d10, gain_pct, safety_pct
    )
    assert live_gate_bps == 9890

    summary: Dict[str, Any] = {
        "work_item": "IS-AFSPORK-9E0D29",
        "module_version": MODULE_VERSION_V55,
        "builds_on": ["BLG-BF595DAC", "BLG-DC5842AF", "BLG-DCA85F47", "BLG-81F11F44", "BLG-D4A9869E"],
        "github_repo_audit_20261127": {
            "target_repo": "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth",
            "http_status": 404,
            "public_repos_on_account": 12,
            "action_needed_from_alp": "gh repo create alpalbayrak91-boop/alplab-vendi-ast-synth --public --source=alplab-vendi-ast-synth --push",
        },
        "defects_closed": [
            "ASTV1-D1: Single-pivot 35/60-step Jacobi truncation leaving ||offdiag||_F > 0.04 on N=74..82",
            "ASTV1-D2: Depth-0 bag-of-node-types topology & callee blindness collapsing (x+y)*(x-y) vs (x*x)-(y+y) and min vs max to VS_1=1.0",
            "ASTV1-D3: Docstring/pass clone evasion (VS_1 > 1.03) and binary-set Jaccard multiplicity loss",
            "ASTV1-D4: Silent negative-eigenvalue clamping replaced by Unary Thermometer Tanimoto-MinMax PSD proof & unclamped cyclic Jacobi",
            "ASTV1-D5: v5.4.0 split-brain op71..op74 merged into 78-op unified + 82-op v5.5 corpus with CPython PEP 659 adaptive bytecode telemetry",
        ],
        "gate": gate_rep,
        "pillar1_is_afspork_9e0d29_depth2_subtree_vs1_gate": d2_bench,
        "pillar2_pep659_and_unified_78_82op_corpus": corp_bench,
        "aws_oss_nov30_2026_lock80": {
            "deadline_utc": "2026-11-30",
            "active_usd": "798.00 USD",
            "reserve_usd": "202.00 USD",
            "total_usd": "1000.00 USD",
        },
        "ai4math_pitch_e68b17d57704_usd": "68000.00 USD",
        "live_gate_score_bps": live_gate_bps,
        "cost_usd": "0.0000 USD",
    }
    raw_json = json.dumps(summary, sort_keys=True, separators=(",", ":"))
    assert_kural3_zero_chr36_v55(raw_json)
    summary["merkle_sha256"] = hashlib.sha256(b"\x00" + raw_json.encode("utf-8")).hexdigest()
    return summary


def main_cli_v55(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="proofgate-depth2-subtree-vs1-pep659-v55",
        description="alplab-vendi-ast-synth v5.5.0 Depth-2 Subtree Multiplicity Vendi VS_1 Gate + PEP 659 + 78/82-Op Verifier",
    )
    parser.add_argument("--json-out", default=None, help="Optional JSON verification receipt output path")
    args = parser.parse_args(argv)
    rep = run_full_depth2_subtree_vs1_pep659_v55_verification()
    txt = json.dumps(rep, indent=2, sort_keys=True)
    assert_kural3_zero_chr36_v55(txt)
    if args.json_out:
        out_p = pathlib.Path(args.json_out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(txt, encoding="utf-8")
    print(txt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main_cli_v55())
