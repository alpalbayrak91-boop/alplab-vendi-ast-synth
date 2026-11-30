# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Flow- and scope-sensitive PEP 654 ast.TryStar (except*) ContextVar isolation gate (PG-OCEMI-TRYSTAR-CTX-01 v2.0)."""
from __future__ import annotations

import ast
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple


def canonical_ctxvar_receiver(expr: ast.AST, aliases: Mapping[str, str]) -> str:
    """Resolve Name (with transitive local aliases), Attribute, or constant Subscript receiver."""
    if isinstance(expr, ast.Name):
        cur = expr.id
        seen: Set[str] = set()
        while cur in aliases and cur not in seen:
            seen.add(cur)
            cur = aliases[cur]
        return cur
    if isinstance(expr, ast.Attribute):
        base = canonical_ctxvar_receiver(expr.value, aliases)
        return f"{base}.{expr.attr}" if base else ""
    if isinstance(expr, ast.Subscript):
        base = canonical_ctxvar_receiver(expr.value, aliases)
        sl = expr.slice
        if base and isinstance(sl, ast.Constant) and isinstance(sl.value, (str, int)):
            return f"{base}[{sl.value!r}]"
    return ""


def _is_copy_context_call(expr: ast.AST, ctx_copy_vars: Set[str]) -> bool:
    if not isinstance(expr, ast.Call):
        return False
    if len(expr.args) != 0 or len(expr.keywords) != 0:
        return False
    fn = expr.func
    if isinstance(fn, ast.Name) and fn.id == "copy_context":
        return True
    if isinstance(fn, ast.Attribute):
        if fn.attr == "copy_context":
            return True
        if fn.attr == "copy" and isinstance(fn.value, ast.Name) and fn.value.id in ctx_copy_vars:
            return True
    return False


def _is_isolated_context_run(call: ast.Call, ctx_copy_vars: Set[str]) -> bool:
    fn = call.func
    if not (isinstance(fn, ast.Attribute) and fn.attr == "run" and len(call.args) >= 1):
        return False
    recv = fn.value
    if _is_copy_context_call(recv, ctx_copy_vars):
        return True
    if isinstance(recv, ast.Name) and recv.id in ctx_copy_vars:
        return True
    return False


def _extract_set_binding(stmt: ast.stmt, aliases: Mapping[str, str]) -> Optional[Tuple[str, str, ast.expr]]:
    tok_name: Optional[str] = None
    val_node: Optional[ast.expr] = None
    if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
        tok_name = stmt.targets[0].id
        val_node = stmt.value
    elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name) and stmt.value is not None:
        tok_name = stmt.target.id
        val_node = stmt.value
    if tok_name is None or not isinstance(val_node, ast.Call):
        return None
    if not (
        isinstance(val_node.func, ast.Attribute)
        and val_node.func.attr == "set"
        and len(val_node.args) == 1
        and not val_node.keywords
    ):
        return None
    rcvr = canonical_ctxvar_receiver(val_node.func.value, aliases)
    if not rcvr:
        return None
    return tok_name, rcvr, val_node.args[0]


def _is_matching_reset_stmt(
    stmt: ast.stmt,
    expected_rcvr: str,
    expected_tok: str,
    aliases: Mapping[str, str],
) -> bool:
    if not isinstance(stmt, ast.Expr) or not isinstance(stmt.value, ast.Call):
        return False
    call = stmt.value
    if not (
        isinstance(call.func, ast.Attribute)
        and call.func.attr == "reset"
        and len(call.args) == 1
        and not call.keywords
    ):
        return False
    if not (isinstance(call.args[0], ast.Name) and call.args[0].id == expected_tok):
        return False
    return canonical_ctxvar_receiver(call.func.value, aliases) == expected_rcvr


def _collect_store_names_shallow(stmts: Sequence[ast.stmt]) -> Set[str]:
    out: Set[str] = set()
    for st in stmts:
        for sub in ast.walk(st):
            if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store):
                out.add(sub.id)
    return out


class TryStarContextVarAuditorV2:
    """Flow- and scope-sensitive PEP 654 except* ContextVar isolation auditor."""

    def __init__(self) -> None:
        self.findings: List[Dict[str, Any]] = []

    def audit_tree(self, tree: ast.AST) -> List[Dict[str, Any]]:
        self.findings = []
        if isinstance(tree, ast.Module):
            self._scan_block(tree.body, {}, set(), inside_isolated_run=False)
        elif isinstance(tree, ast.stmt):
            self._scan_block([tree], {}, set(), inside_isolated_run=False)
        return list(self.findings)

    def _scan_expr(
        self,
        expr: Optional[ast.AST],
        aliases: Mapping[str, str],
        ctx_copy_vars: Set[str],
        local_fns: Mapping[str, ast.FunctionDef | ast.AsyncFunctionDef],
        *,
        inside_isolated_run: bool,
        ambient_reads: Set[str],
        scoped_writes: Set[str],
        unrestored_writes: Set[str],
        visiting_fns: Set[str],
    ) -> None:
        if expr is None or isinstance(expr, ast.Lambda):
            return
        if isinstance(expr, ast.Call):
            if _is_isolated_context_run(expr, ctx_copy_vars):
                target_fn = expr.args[0]
                for arg in expr.args[1:]:
                    self._scan_expr(arg, aliases, ctx_copy_vars, local_fns, inside_isolated_run=inside_isolated_run, ambient_reads=ambient_reads, scoped_writes=scoped_writes, unrestored_writes=unrestored_writes, visiting_fns=visiting_fns)
                for kw in expr.keywords:
                    self._scan_expr(kw.value, aliases, ctx_copy_vars, local_fns, inside_isolated_run=inside_isolated_run, ambient_reads=ambient_reads, scoped_writes=scoped_writes, unrestored_writes=unrestored_writes, visiting_fns=visiting_fns)
                if isinstance(target_fn, ast.Attribute):
                    rcvr = canonical_ctxvar_receiver(target_fn.value, aliases)
                    if rcvr:
                        if target_fn.attr == "get":
                            ambient_reads.add(rcvr)
                        elif target_fn.attr == "set":
                            scoped_writes.add(rcvr)
                elif isinstance(target_fn, ast.Name) and target_fn.id in local_fns and target_fn.id not in visiting_fns:
                    fn_def = local_fns[target_fn.id]
                    r_sub, sw_sub, _ = self._scan_block(
                        fn_def.body, aliases, set(),
                        inside_isolated_run=True,
                        parent_local_fns=local_fns,
                        visiting_fns=visiting_fns | {target_fn.id},
                    )
                    ambient_reads |= r_sub
                    scoped_writes |= sw_sub
                elif isinstance(target_fn, ast.Lambda):
                    self._scan_expr(target_fn.body, aliases, set(), local_fns, inside_isolated_run=True, ambient_reads=ambient_reads, scoped_writes=scoped_writes, unrestored_writes=unrestored_writes, visiting_fns=visiting_fns)
                return

            if isinstance(expr.func, ast.Attribute):
                rcvr = canonical_ctxvar_receiver(expr.func.value, aliases)
                if rcvr:
                    if expr.func.attr == "get":
                        ambient_reads.add(rcvr)
                    elif expr.func.attr == "set":
                        scoped_writes.add(rcvr)
                        if not inside_isolated_run:
                            unrestored_writes.add(rcvr)
            elif isinstance(expr.func, ast.Name) and expr.func.id in local_fns and expr.func.id not in visiting_fns:
                fn_def = local_fns[expr.func.id]
                r_sub, sw_sub, uw_sub = self._scan_block(
                    fn_def.body, aliases, ctx_copy_vars,
                    inside_isolated_run=inside_isolated_run,
                    parent_local_fns=local_fns,
                    visiting_fns=visiting_fns | {expr.func.id},
                )
                ambient_reads |= r_sub
                scoped_writes |= sw_sub
                if not inside_isolated_run:
                    unrestored_writes |= uw_sub
            elif isinstance(expr.func, ast.Lambda):
                self._scan_expr(expr.func.body, aliases, ctx_copy_vars, local_fns, inside_isolated_run=inside_isolated_run, ambient_reads=ambient_reads, scoped_writes=scoped_writes, unrestored_writes=unrestored_writes, visiting_fns=visiting_fns)

            self._scan_expr(expr.func, aliases, ctx_copy_vars, local_fns, inside_isolated_run=inside_isolated_run, ambient_reads=ambient_reads, scoped_writes=scoped_writes, unrestored_writes=unrestored_writes, visiting_fns=visiting_fns)
            for arg in expr.args:
                self._scan_expr(arg, aliases, ctx_copy_vars, local_fns, inside_isolated_run=inside_isolated_run, ambient_reads=ambient_reads, scoped_writes=scoped_writes, unrestored_writes=unrestored_writes, visiting_fns=visiting_fns)
            for kw in expr.keywords:
                self._scan_expr(kw.value, aliases, ctx_copy_vars, local_fns, inside_isolated_run=inside_isolated_run, ambient_reads=ambient_reads, scoped_writes=scoped_writes, unrestored_writes=unrestored_writes, visiting_fns=visiting_fns)
            return

        for child in ast.iter_child_nodes(expr):
            if isinstance(child, ast.expr):
                self._scan_expr(child, aliases, ctx_copy_vars, local_fns, inside_isolated_run=inside_isolated_run, ambient_reads=ambient_reads, scoped_writes=scoped_writes, unrestored_writes=unrestored_writes, visiting_fns=visiting_fns)

    def _scan_block(
        self,
        stmts: Sequence[ast.stmt],
        init_aliases: Mapping[str, str],
        init_ctx_copies: Set[str],
        *,
        inside_isolated_run: bool,
        parent_local_fns: Optional[Mapping[str, ast.FunctionDef | ast.AsyncFunctionDef]] = None,
        visiting_fns: Optional[Set[str]] = None,
    ) -> Tuple[Set[str], Set[str], Set[str]]:
        aliases: Dict[str, str] = dict(init_aliases)
        ctx_copies: Set[str] = set(init_ctx_copies)
        local_fns: Dict[str, ast.FunctionDef | ast.AsyncFunctionDef] = dict(parent_local_fns or {})
        active_visiting: Set[str] = set(visiting_fns or set())

        ambient_reads: Set[str] = set()
        scoped_writes: Set[str] = set()
        unrestored_writes: Set[str] = set()

        idx = 0
        n = len(stmts)
        while idx < n:
            st = stmts[idx]

            binding = _extract_set_binding(st, aliases)
            if binding is not None and (idx + 1) < n and isinstance(stmts[idx + 1], ast.Try):
                tok_name, rcvr, val_expr = binding
                try_node = stmts[idx + 1]
                assert isinstance(try_node, ast.Try)
                mutated_in_try = _collect_store_names_shallow(try_node.body) | _collect_store_names_shallow(try_node.orelse)
                for h in try_node.handlers:
                    mutated_in_try |= _collect_store_names_shallow(h.body)
                    if h.name:
                        mutated_in_try.add(h.name)

                reset_pos: Optional[int] = None
                if tok_name not in mutated_in_try and try_node.finalbody:
                    for f_i, f_stmt in enumerate(try_node.finalbody):
                        if _is_matching_reset_stmt(f_stmt, rcvr, tok_name, aliases):
                            reset_pos = f_i
                            break
                        if tok_name in _collect_store_names_shallow([f_stmt]):
                            break

                if reset_pos is not None:
                    self._scan_expr(val_expr, aliases, ctx_copies, local_fns, inside_isolated_run=inside_isolated_run, ambient_reads=ambient_reads, scoped_writes=scoped_writes, unrestored_writes=unrestored_writes, visiting_fns=active_visiting)
                    scoped_writes.add(rcvr)
                    aliases.pop(tok_name, None)
                    ctx_copies.discard(tok_name)

                    for sub_block in (try_node.body, try_node.orelse):
                        r_b, sw_b, uw_b = self._scan_block(sub_block, aliases, ctx_copies, inside_isolated_run=inside_isolated_run, parent_local_fns=local_fns, visiting_fns=active_visiting)
                        ambient_reads |= r_b
                        scoped_writes |= sw_b
                        unrestored_writes |= uw_b
                    for h in try_node.handlers:
                        r_h, sw_h, uw_h = self._scan_block(h.body, aliases, ctx_copies, inside_isolated_run=inside_isolated_run, parent_local_fns=local_fns, visiting_fns=active_visiting)
                        ambient_reads |= r_h
                        scoped_writes |= sw_h
                        unrestored_writes |= uw_h
                    rem_final = [fs for fi, fs in enumerate(try_node.finalbody) if fi != reset_pos]
                    r_f, sw_f, uw_f = self._scan_block(rem_final, aliases, ctx_copies, inside_isolated_run=inside_isolated_run, parent_local_fns=local_fns, visiting_fns=active_visiting)
                    ambient_reads |= r_f
                    scoped_writes |= sw_f
                    unrestored_writes |= uw_f
                    for m_nm in _collect_store_names_shallow([try_node]):
                        aliases.pop(m_nm, None)
                        ctx_copies.discard(m_nm)
                    idx += 2
                    continue

            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef)):
                local_fns[st.name] = st
                self._scan_block(st.body, {}, set(), inside_isolated_run=False)
                idx += 1
                continue

            if isinstance(st, ast.ClassDef):
                self._scan_block(st.body, {}, set(), inside_isolated_run=False)
                idx += 1
                continue

            if hasattr(ast, "TryStar") and isinstance(st, ast.TryStar):
                r_ts, sw_ts, uw_ts = self._audit_trystar_node(
                    st, aliases, ctx_copies,
                    inside_isolated_run=inside_isolated_run, local_fns=local_fns,
                )
                ambient_reads |= r_ts
                scoped_writes |= sw_ts
                unrestored_writes |= uw_ts
                for m_nm in _collect_store_names_shallow([st]):
                    aliases.pop(m_nm, None)
                    ctx_copies.discard(m_nm)
                idx += 1
                continue

            if isinstance(st, ast.Assign):
                self._scan_expr(st.value, aliases, ctx_copies, local_fns, inside_isolated_run=inside_isolated_run, ambient_reads=ambient_reads, scoped_writes=scoped_writes, unrestored_writes=unrestored_writes, visiting_fns=active_visiting)
                for tgt in st.targets:
                    self._scan_expr(tgt, aliases, ctx_copies, local_fns, inside_isolated_run=inside_isolated_run, ambient_reads=ambient_reads, scoped_writes=scoped_writes, unrestored_writes=unrestored_writes, visiting_fns=active_visiting)
                if len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                    nm = st.targets[0].id
                    if _is_copy_context_call(st.value, ctx_copies):
                        ctx_copies.add(nm)
                        aliases.pop(nm, None)
                    else:
                        ctx_copies.discard(nm)
                        rcvr_rhs = canonical_ctxvar_receiver(st.value, aliases)
                        if rcvr_rhs and rcvr_rhs != nm:
                            aliases[nm] = rcvr_rhs
                        else:
                            aliases.pop(nm, None)
                else:
                    for m_nm in _collect_store_names_shallow([st]):
                        aliases.pop(m_nm, None)
                        ctx_copies.discard(m_nm)
                idx += 1
                continue

            if isinstance(st, ast.AnnAssign):
                self._scan_expr(st.value, aliases, ctx_copies, local_fns, inside_isolated_run=inside_isolated_run, ambient_reads=ambient_reads, scoped_writes=scoped_writes, unrestored_writes=unrestored_writes, visiting_fns=active_visiting)
                if isinstance(st.target, ast.Name) and st.value is not None:
                    nm = st.target.id
                    if _is_copy_context_call(st.value, ctx_copies):
                        ctx_copies.add(nm)
                        aliases.pop(nm, None)
                    else:
                        ctx_copies.discard(nm)
                        rcvr_rhs = canonical_ctxvar_receiver(st.value, aliases)
                        if rcvr_rhs and rcvr_rhs != nm:
                            aliases[nm] = rcvr_rhs
                        else:
                            aliases.pop(nm, None)
                idx += 1
                continue

            if isinstance(st, ast.If):
                self._scan_expr(st.test, aliases, ctx_copies, local_fns, inside_isolated_run=inside_isolated_run, ambient_reads=ambient_reads, scoped_writes=scoped_writes, unrestored_writes=unrestored_writes, visiting_fns=active_visiting)
                for sub_b in (st.body, st.orelse):
                    r_b, sw_b, uw_b = self._scan_block(sub_b, aliases, ctx_copies, inside_isolated_run=inside_isolated_run, parent_local_fns=local_fns, visiting_fns=active_visiting)
                    ambient_reads |= r_b
                    scoped_writes |= sw_b
                    unrestored_writes |= uw_b
                for m_nm in _collect_store_names_shallow([st]):
                    aliases.pop(m_nm, None)
                    ctx_copies.discard(m_nm)
                idx += 1
                continue

            if isinstance(st, (ast.For, ast.AsyncFor, ast.While)):
                header_expr = st.iter if isinstance(st, (ast.For, ast.AsyncFor)) else st.test
                self._scan_expr(header_expr, aliases, ctx_copies, local_fns, inside_isolated_run=inside_isolated_run, ambient_reads=ambient_reads, scoped_writes=scoped_writes, unrestored_writes=unrestored_writes, visiting_fns=active_visiting)
                mut = _collect_store_names_shallow([st])
                loop_aliases = {k: v for k, v in aliases.items() if k not in mut}
                loop_copies = {c for c in ctx_copies if c not in mut}
                for sub_b in (st.body, st.orelse):
                    r_b, sw_b, uw_b = self._scan_block(sub_b, loop_aliases, loop_copies, inside_isolated_run=inside_isolated_run, parent_local_fns=local_fns, visiting_fns=active_visiting)
                    ambient_reads |= r_b
                    scoped_writes |= sw_b
                    unrestored_writes |= uw_b
                for m_nm in mut:
                    aliases.pop(m_nm, None)
                    ctx_copies.discard(m_nm)
                idx += 1
                continue

            if isinstance(st, ast.Try):
                for sub_b in (st.body, st.orelse, st.finalbody):
                    r_b, sw_b, uw_b = self._scan_block(sub_b, aliases, ctx_copies, inside_isolated_run=inside_isolated_run, parent_local_fns=local_fns, visiting_fns=active_visiting)
                    ambient_reads |= r_b
                    scoped_writes |= sw_b
                    unrestored_writes |= uw_b
                for h in st.handlers:
                    r_h, sw_h, uw_h = self._scan_block(h.body, aliases, ctx_copies, inside_isolated_run=inside_isolated_run, parent_local_fns=local_fns, visiting_fns=active_visiting)
                    ambient_reads |= r_h
                    scoped_writes |= sw_h
                    unrestored_writes |= uw_h
                for m_nm in _collect_store_names_shallow([st]):
                    aliases.pop(m_nm, None)
                    ctx_copies.discard(m_nm)
                idx += 1
                continue

            if isinstance(st, (ast.With, ast.AsyncWith)):
                for item in st.items:
                    self._scan_expr(item.context_expr, aliases, ctx_copies, local_fns, inside_isolated_run=inside_isolated_run, ambient_reads=ambient_reads, scoped_writes=scoped_writes, unrestored_writes=unrestored_writes, visiting_fns=active_visiting)
                r_b, sw_b, uw_b = self._scan_block(st.body, aliases, ctx_copies, inside_isolated_run=inside_isolated_run, parent_local_fns=local_fns, visiting_fns=active_visiting)
                ambient_reads |= r_b
                scoped_writes |= sw_b
                unrestored_writes |= uw_b
                for m_nm in _collect_store_names_shallow([st]):
                    aliases.pop(m_nm, None)
                    ctx_copies.discard(m_nm)
                idx += 1
                continue

            if hasattr(ast, "Match") and isinstance(st, ast.Match):
                self._scan_expr(st.subject, aliases, ctx_copies, local_fns, inside_isolated_run=inside_isolated_run, ambient_reads=ambient_reads, scoped_writes=scoped_writes, unrestored_writes=unrestored_writes, visiting_fns=active_visiting)
                for case in st.cases:
                    self._scan_expr(case.guard, aliases, ctx_copies, local_fns, inside_isolated_run=inside_isolated_run, ambient_reads=ambient_reads, scoped_writes=scoped_writes, unrestored_writes=unrestored_writes, visiting_fns=active_visiting)
                    r_c, sw_c, uw_c = self._scan_block(case.body, aliases, ctx_copies, inside_isolated_run=inside_isolated_run, parent_local_fns=local_fns, visiting_fns=active_visiting)
                    ambient_reads |= r_c
                    scoped_writes |= sw_c
                    unrestored_writes |= uw_c
                idx += 1
                continue

            for child in ast.iter_child_nodes(st):
                if isinstance(child, ast.expr):
                    self._scan_expr(child, aliases, ctx_copies, local_fns, inside_isolated_run=inside_isolated_run, ambient_reads=ambient_reads, scoped_writes=scoped_writes, unrestored_writes=unrestored_writes, visiting_fns=active_visiting)
            for m_nm in _collect_store_names_shallow([st]):
                aliases.pop(m_nm, None)
                ctx_copies.discard(m_nm)
            idx += 1

        return ambient_reads, scoped_writes, unrestored_writes

    def _audit_trystar_node(
        self,
        node: ast.TryStar,
        aliases: Mapping[str, str],
        ctx_copies: Set[str],
        *,
        inside_isolated_run: bool,
        local_fns: Mapping[str, ast.FunctionDef | ast.AsyncFunctionDef],
    ) -> Tuple[Set[str], Set[str], Set[str]]:
        total_reads: Set[str] = set()
        total_sw: Set[str] = set()
        total_uw: Set[str] = set()

        r_body, sw_body, uw_body = self._scan_block(
            node.body, aliases, ctx_copies,
            inside_isolated_run=inside_isolated_run, parent_local_fns=local_fns,
        )
        total_reads |= r_body
        total_sw |= sw_body
        total_uw |= uw_body

        prior_unrestored: Set[str] = set()
        body_mutated = _collect_store_names_shallow(node.body)
        base_aliases = {k: v for k, v in aliases.items() if k not in body_mutated}
        base_copies = {c for c in ctx_copies if c not in body_mutated}

        for idx, handler in enumerate(node.handlers):
            h_aliases = dict(base_aliases)
            h_copies = set(base_copies)
            if handler.name:
                h_aliases.pop(handler.name, None)
                h_copies.discard(handler.name)
            r_h, sw_h, uw_h = self._scan_block(
                handler.body, h_aliases, h_copies,
                inside_isolated_run=inside_isolated_run, parent_local_fns=local_fns,
            )
            cross_rw = sorted(prior_unrestored.intersection(r_h))
            cross_ww = sorted(prior_unrestored.intersection(sw_h | uw_h))
            if cross_rw or cross_ww:
                self.findings.append(
                    {
                        "rule_id": "PG-OCEMI-TRYSTAR-CTX-01",
                        "code": "REJECT_AST_TRYSTAR_CONTEXTVAR_LEAK",
                        "lineno": int(getattr(handler, "lineno", node.lineno) or 1),
                        "col_offset": int(getattr(handler, "col_offset", node.col_offset) or 0),
                        "end_lineno": int(getattr(handler, "end_lineno", getattr(handler, "lineno", 1)) or 1),
                        "end_col_offset": int(getattr(handler, "end_col_offset", getattr(handler, "col_offset", 0)) or 0),
                        "handler_index": idx,
                        "cross_read_after_write": cross_rw,
                        "cross_write_after_write": cross_ww,
                    }
                )
            prior_unrestored |= uw_h
            total_reads |= r_h
            total_sw |= sw_h
            total_uw |= uw_h

        for tail_b in (node.orelse, node.finalbody):
            r_t, sw_t, uw_t = self._scan_block(
                tail_b, base_aliases, base_copies,
                inside_isolated_run=inside_isolated_run, parent_local_fns=local_fns,
            )
            total_reads |= r_t
            total_sw |= sw_t
            total_uw |= uw_t

        return total_reads, total_sw, total_uw


def audit_python_trystar_v2(source: str) -> Dict[str, Any]:
    tree = ast.parse(source)
    auditor = TryStarContextVarAuditorV2()
    findings = auditor.audit_tree(tree)
    return {
        "verdict": "ACCEPT" if not findings else "REJECT",
        "violation_count": len(findings),
        "findings": findings,
    }
