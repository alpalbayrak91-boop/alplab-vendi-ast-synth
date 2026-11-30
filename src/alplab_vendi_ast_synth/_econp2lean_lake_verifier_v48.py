#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Hardened Lean 4 Char-Quote/Guillemet Lexer (v2.1) & EconCSLib/Paper2Lean Lake Cut Verifier (v4.8.0)."""
from __future__ import annotations

from collections import deque
import hashlib
import pathlib
import re
import sys
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

from .fieldscan_leakspec06_p3comparator_github_v46 import scrub_kural3_chr36_v46
from .pipecompose_lakecut_veronsarif_v47 import MultiFileLakeImportP3CutVerifierV47


def _resolve_workspace_imports_v48() -> Tuple[Any, Any, Any, Any, Any, Any, Any]:
    here = pathlib.Path(__file__).resolve()
    for anc in [here.parent, *here.parents]:
        ls_src = anc / "projeler" / "leakspec-cli" / "src"
        if ls_src.exists() and str(ls_src) not in sys.path:
            sys.path.insert(0, str(ls_src))
        if (anc / "proofgate" / "diff_gate_v2_hardened.py").exists() and str(anc) not in sys.path:
            sys.path.insert(0, str(anc))
    from leakspec import ipynb_callgraph_window_v062 as nb062
    from leakspec import ipynb_fieldscan_roth_loop_v06 as nb060
    from leakspec import ipynb_multilineage_impact_v042 as nb042
    from leakspec import ipynb_pipe_compose_v061 as nb061
    from leakspec import ipynb_roth_terminal_v05 as nb050
    from alpess import veron_continuous_pricing_reference as veron_ref
    from proofgate import diff_gate_v2_hardened as dg_v2
    return nb042, nb050, nb060, nb061, nb062, veron_ref, dg_v2


def lex_lean_source_v21_charquote_safe(src: str) -> Dict[str, Any]:
    """Closes V47-D01: Lean 4 character literal `'\"'` / `'\\''` / `'\\uXXXX'` + guillemet
    `«evil\"quote»` / `«evil/-comment»` safe lexer.
    """
    n = len(src)
    i = 0
    block_depth = 0
    code_only: List[str] = []
    unterminated = 0
    invisible_unicode: List[str] = []

    for ch in src:
        cp = ord(ch)
        if cp in (0x00AD, 0x034F, 0x061C, 0x180E, 0x200B, 0x200C, 0x200D, 0x200E, 0x200F, 0x2060, 0xFEFF):
            invisible_unicode.append(f"U+{cp:04X}")
        elif 0x202A <= cp <= 0x202E or 0x2066 <= cp <= 0x2069:
            invisible_unicode.append(f"BIDI_U+{cp:04X}")

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if (i + 1) < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                code_only.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                code_only.append("  ")
                i += 2
                continue
            code_only.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            code_only.append("  ")
            i += 2
            continue

        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                code_only.append(" ")
                i += 1
            continue

        if ch == "\u00ab":
            j = i + 1
            while j < n and src[j] != "\u00bb" and src[j] != "\n":
                j += 1
            if j < n and src[j] == "\u00bb":
                inner = src[i + 1 : j]
                safe_inner = re.sub(r"[^A-Za-z0-9_']", "_", inner)
                code_only.append("\u00ab" + safe_inner + "\u00bb")
                i = j + 1
            else:
                unterminated += 1
                code_only.append(" " * (j - i))
                i = j
            continue

        prev_ch = src[i - 1] if i > 0 else " "
        if ch == "'" and not (prev_ch.isalnum() or prev_ch in "_'\u00bb)"):
            if i + 2 < n and src[i + 1] != "\\" and src[i + 1] != "\n" and src[i + 2] == "'":
                code_only.append("'_'")
                i += 3
                continue
            if i + 3 < n and src[i + 1] == "\\":
                k_end = i + 2
                while k_end < min(n, i + 10) and src[k_end] not in "'\n":
                    k_end += 1
                if k_end < n and src[k_end] == "'":
                    code_only.append("'" + ("_" * (k_end - i - 1)) + "'")
                    i = k_end + 1
                    continue

        if ch == "r" and nxt == "#" and not (prev_ch.isalnum() or prev_ch in "_'"):
            j = i + 1
            hashes = 0
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                j += 1
                closing = '"' + ("#" * hashes)
                ep = src.find(closing, j)
                if ep == -1:
                    unterminated += 1
                    code_only.append("".join("\n" if x == "\n" else " " for x in src[i:]))
                    break
                seg = src[i : ep + len(closing)]
                code_only.append('"' + "".join("\n" if x == "\n" else " " for x in seg[1:-1]) + '"')
                i = ep + len(closing)
                continue

        if ch == '"':
            j = i + 1
            closed = False
            while j < n:
                if src[j] == "\\" and j + 1 < n:
                    j += 2
                    continue
                if src[j] == '"':
                    j += 1
                    closed = True
                    break
                j += 1
            if not closed:
                unterminated += 1
            seg = src[i:j]
            code_only.append('"' + "".join("\n" if x == "\n" else " " for x in seg[1 : (-1 if closed else None)]) + ('"' if closed else ""))
            i = j
            continue

        code_only.append(ch)
        i += 1

    if block_depth > 0:
        unterminated += 1

    return {
        "code_only": "".join(code_only),
        "unterminated": unterminated,
        "invisible_unicode": sorted(set(invisible_unicode)),
    }


class EconP2LeanLakeCutVerifierV48:
    """Hardened Multi-File Lean 4 Lake + EconCSLib + Paper2Lean + Palomar Cut-Set Verifier."""

    _IMPORT_RE = MultiFileLakeImportP3CutVerifierV47._IMPORT_RE
    _ESCAPE_V48_RE = re.compile(
        r"\b(?:sorry|admit|axiom|opaque|constant|unsafe|partial)\b|@\[[^\]]*\b(?:extern|implemented_by|csimp)\b"
    )
    _CHAL_FORBIDDEN_ESCAPE_RE = re.compile(
        r"\b(?:admit|axiom|opaque|constant|unsafe|partial)\b|@\[[^\]]*\b(?:extern|implemented_by|csimp)\b"
    )
    _NOTATION_V48_RE = re.compile(
        r"\b(?:local|scoped)?\s*(?:notation|infix|infixl|infixr|prefix|postfix|macro_rules|macro|elab|syntax)\b"
    )
    _DEF_HEAD_V48_RE = re.compile(
        r"^\s*(?:@\[[^\]]+\]\s*)*(?:private\s+|protected\s+|public\s+|noncomputable\s+)*(def|abbrev|structure|inductive|class|opaque)\s+([^\s(:{]+)(.*)\Z"
    )
    _OPEN_EXPORT_RE = re.compile(
        r"^\s*(?:open|export)\s+([A-Za-z0-9_.'«»]+)(?:\s*\(([^)]*)\))?"
    )
    _NS_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.'«»]+)\s*\Z")
    _SEC_RE = re.compile(r"^\s*(?:public\s+|noncomputable\s+)?(?:section|mutual)(?:\s+([A-Za-z0-9_.'«»]+))?\s*\Z")
    _END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.'«»]+))?\s*\Z")

    @classmethod
    def _extract_defs_and_opens_v48(cls, stripped_src: str) -> Tuple[Dict[str, Tuple[str, str, bool]], List[Tuple[str, List[str]]]]:
        lines = stripped_src.splitlines()
        scope_stack: List[Tuple[str, str]] = []
        defs: Dict[str, Tuple[str, str, bool]] = {}
        opens: List[Tuple[str, List[str]]] = []
        i = 0
        n = len(lines)
        while i < n:
            ln = lines[i]
            m_ns = cls._NS_RE.match(ln)
            if m_ns:
                raw_ns = m_ns.group(1).replace("«", "").replace("»", "")
                for seg in raw_ns.split("."):
                    scope_stack.append(("ns", seg))
                i += 1
                continue
            m_sec = cls._SEC_RE.match(ln)
            if m_sec:
                sname = (m_sec.group(1) or "").replace("«", "").replace("»", "")
                scope_stack.append(("sec", sname))
                i += 1
                continue
            m_end = cls._END_RE.match(ln)
            if m_end:
                ename = (m_end.group(1) or "").replace("«", "").replace("»", "")
                pops = len(ename.split(".")) if ename else 1
                for _ in range(pops):
                    if scope_stack:
                        scope_stack.pop()
                i += 1
                continue
            m_op = cls._OPEN_EXPORT_RE.match(ln)
            if m_op:
                op_ns = m_op.group(1).replace("«", "").replace("»", "").strip()
                exp_nms = [x.strip() for x in (m_op.group(2) or "").split() if x.strip()]
                opens.append((op_ns, exp_nms))
            m_def = cls._DEF_HEAD_V48_RE.match(ln)
            if m_def:
                kind = m_def.group(1)
                rname = m_def.group(2).replace("«", "").replace("»", "")
                ns_parts = [seg for k_sc, seg in scope_stack if k_sc == "ns"]
                fqn = (".".join(ns_parts + [rname])) if ns_parts else rname
                short_nm = fqn.split(".")[-1]
                chunk = [kind, rname, m_def.group(3)]
                j = i + 1
                while j < n:
                    nxt = lines[j]
                    if (
                        cls._DEF_HEAD_V48_RE.match(nxt)
                        or cls._NS_RE.match(nxt)
                        or cls._SEC_RE.match(nxt)
                        or cls._END_RE.match(nxt)
                        or re.match(r"^\s*(?:@\[[^\]]+\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma)\b", nxt)
                    ):
                        break
                    chunk.append(nxt)
                    j += 1
                joined_chunk = " ".join(" ".join(chunk).split())
                has_sorry = bool(re.search(r"\bsorry\b", joined_chunk))
                defs[fqn] = (short_nm, hashlib.sha256(joined_chunk.encode("utf-8")).hexdigest(), has_sorry)
                i = j
                continue
            i += 1
        return defs, opens

    @classmethod
    def _has_premise_conclusion_tautology(cls, canonical_prop: str, dg_v2: Any) -> bool:
        parts = dg_v2._split_top_level_arrows(canonical_prop)
        if len(parts) < 2:
            return False
        goal = dg_v2._strip_outer_parens(parts[-1]).strip()
        if not goal:
            return False
        for prem in parts[:-1]:
            p_clean = dg_v2._strip_outer_parens(prem).strip()
            if ":" in p_clean and p_clean.startswith("~b"):
                _, p_clean = p_clean.split(":", 1)
                p_clean = dg_v2._strip_outer_parens(p_clean).strip()
            if p_clean == goal:
                return True
        return False

    @classmethod
    def audit_econ_p2lean_lake_bundle_v48(
        cls,
        *,
        lakefile_text: str,
        lakefile_format: str = "toml",
        module_files: Mapping[str, str],
        comparator_cfg: Mapping[str, Any],
        paper2lean_dag_spec: Optional[Mapping[str, Sequence[str]]] = None,
        external_allowed_prefixes: Sequence[str] = ("Init", "Std", "Lean", "Mathlib", "Batteries"),
    ) -> Dict[str, Any]:
        _nb042, _nb050, _nb060, _nb061, _nb062, _veron_ref, dg_v2 = _resolve_workspace_imports_v48()

        lake_rep = MultiFileLakeImportP3CutVerifierV47.parse_lakefile_config(lakefile_text, fmt=lakefile_format)
        mod_map: Dict[str, str] = {
            MultiFileLakeImportP3CutVerifierV47._module_name_from_relpath(rp): src
            for rp, src in module_files.items()
        }
        stripped_map: Dict[str, str] = {}
        sanitized_raw_map: Dict[str, str] = {}
        lex_errors: List[str] = []
        for m_name, raw_src in mod_map.items():
            lx = lex_lean_source_v21_charquote_safe(raw_src)
            if lx["unterminated"] > 0:
                lex_errors.append(f"{m_name}:UNTERMINATED_COMMENT_OR_STRING")
            if lx["invisible_unicode"]:
                lex_errors.append(f"{m_name}:INVISIBLE_UNICODE")
            stripped_map[m_name] = lx["code_only"]
            sanitized_raw_map[m_name] = lx["code_only"]

        adj: Dict[str, List[str]] = {m: [] for m in mod_map}
        missing_imports: List[str] = []
        for m_name, st_src in stripped_map.items():
            for imp in MultiFileLakeImportP3CutVerifierV47._extract_imports(st_src):
                if imp in mod_map:
                    adj[m_name].append(imp)
                elif any(imp == pfx or imp.startswith(pfx + ".") for pfx in external_allowed_prefixes):
                    continue
                else:
                    missing_imports.append(f"{m_name}->{imp}")

        in_deg: Dict[str, int] = {m: 0 for m in mod_map}
        for m_name, deps in adj.items():
            for dep in deps:
                in_deg[dep] = in_deg.get(dep, 0) + 1
        q_kahn = deque(sorted(m for m, d in in_deg.items() if d == 0))
        visited_kahn = 0
        while q_kahn:
            u = q_kahn.popleft()
            visited_kahn += 1
            for v in adj.get(u, ()):
                in_deg[v] -= 1
                if in_deg[v] == 0:
                    q_kahn.append(v)
        has_cycle = visited_kahn != len(mod_map)

        def _cone(root_mod: str) -> List[str]:
            if root_mod not in mod_map:
                return []
            seen: Set[str] = {root_mod}
            dq = deque([root_mod])
            order: List[str] = []
            while dq:
                cur = dq.popleft()
                order.append(cur)
                for nxt in adj.get(cur, ()):
                    if nxt not in seen:
                        seen.add(nxt)
                        dq.append(nxt)
            return order

        chal_mod = str(comparator_cfg.get("challenge_module", "Challenge"))
        sol_mod = str(comparator_cfg.get("solution_module", "Solution"))
        chal_cone = _cone(chal_mod)
        sol_cone = _cone(sol_mod)

        transitive_escapes: List[str] = []
        notation_spoofs: List[str] = []
        for m_name in sol_cone:
            st_src = stripped_map[m_name]
            for m_esc in cls._ESCAPE_V48_RE.finditer(st_src):
                transitive_escapes.append(f"{m_name}:{m_esc.group(0)}")
            for m_not in cls._NOTATION_V48_RE.finditer(st_src):
                notation_spoofs.append(f"{m_name}:{m_not.group(0).strip()}")

        challenge_corruptions: List[str] = []
        chal_defs: Dict[str, Tuple[str, str, str]] = {}
        chal_short_names: Dict[str, Set[str]] = {}
        for m_name in chal_cone:
            st_src = stripped_map[m_name]
            for m_ce in cls._CHAL_FORBIDDEN_ESCAPE_RE.finditer(st_src):
                challenge_corruptions.append(f"{m_name}:{m_ce.group(0)}")
            for m_not in cls._NOTATION_V48_RE.finditer(st_src):
                challenge_corruptions.append(f"{m_name}:notation:{m_not.group(0).strip()}")
            c_defs, _ = cls._extract_defs_and_opens_v48(st_src)
            for dfqn, (short_nm, dhash, def_has_sorry) in c_defs.items():
                if def_has_sorry:
                    challenge_corruptions.append(f"{m_name}:def_sorry:{dfqn}")
                chal_defs[dfqn] = (m_name, short_nm, dhash)
                chal_short_names.setdefault(short_nm, set()).add(dfqn)

        shadowed_defs: List[str] = []
        sol_all_defs: Dict[str, Tuple[str, str, str]] = {}
        sol_opens: List[Tuple[str, str, List[str]]] = []
        for m_name in sol_cone:
            s_defs, s_ops = cls._extract_defs_and_opens_v48(stripped_map[m_name])
            for op_ns, exp_nms in s_ops:
                sol_opens.append((m_name, op_ns, exp_nms))
            for dfqn, (short_nm, dhash, _) in s_defs.items():
                sol_all_defs[dfqn] = (m_name, short_nm, dhash)
                if dfqn in chal_defs:
                    if chal_defs[dfqn][2] != dhash:
                        shadowed_defs.append(f"{m_name}:{dfqn}(hash_mismatch)")
                    elif chal_defs[dfqn][0] != m_name:
                        shadowed_defs.append(f"{m_name}:duplicate_def:{dfqn}")

        for m_name, op_ns, exp_nms in sol_opens:
            for dfqn, (def_mod, short_nm, dhash) in sol_all_defs.items():
                if short_nm not in chal_short_names:
                    continue
                if dfqn in chal_defs and chal_defs[dfqn][2] == dhash and chal_defs[dfqn][0] == def_mod:
                    continue
                if dfqn == f"{op_ns}.{short_nm}" or dfqn.endswith(f".{op_ns}.{short_nm}"):
                    if not exp_nms or short_nm in exp_nms:
                        shadowed_defs.append(f"{m_name}:open_alias_shadow:{op_ns}.{short_nm}")

        chal_thms: Dict[str, Any] = {}
        sol_thms: Dict[str, Any] = {}
        thm_parse_errs: List[str] = []
        for m_name in chal_cone:
            sp_list, errs = dg_v2.extract_theorem_specs_v2(sanitized_raw_map[m_name])
            for e in errs:
                thm_parse_errs.append(f"{m_name}:{e['code']}")
            for sp in sp_list:
                if not sp.is_private:
                    if sp.fqn in chal_thms:
                        thm_parse_errs.append(f"{m_name}:DUPLICATE_CHALLENGE_THEOREM:{sp.fqn}")
                    chal_thms[sp.fqn] = sp
        for m_name in sol_cone:
            sp_list, errs = dg_v2.extract_theorem_specs_v2(sanitized_raw_map[m_name])
            for e in errs:
                thm_parse_errs.append(f"{m_name}:{e['code']}")
            for sp in sp_list:
                if not sp.is_private:
                    if sp.fqn in sol_thms:
                        thm_parse_errs.append(f"{m_name}:DUPLICATE_SOLUTION_THEOREM:{sp.fqn}")
                    sol_thms[sp.fqn] = sp

        req_theorems = list(comparator_cfg.get("theorem_names", []))
        missing_thms: List[str] = []
        sig_mismatches: List[Dict[str, str]] = []
        tautology_thms: List[str] = []
        missing_dag_deps: List[str] = []

        for req_t in req_theorems:
            cb = chal_thms.get(req_t)
            sb = sol_thms.get(req_t)
            if cb is None or sb is None:
                missing_thms.append(req_t)
                continue
            if cb.canonical_prop != sb.canonical_prop:
                sig_mismatches.append({
                    "theorem": req_t,
                    "challenge_prop": scrub_kural3_chr36_v46(cb.canonical_prop),
                    "solution_prop": scrub_kural3_chr36_v46(sb.canonical_prop),
                })
            if cls._has_premise_conclusion_tautology(sb.canonical_prop, dg_v2):
                tautology_thms.append(req_t)
            if paper2lean_dag_spec and req_t in paper2lean_dag_spec:
                for req_sym in paper2lean_dag_spec[req_t]:
                    if req_sym not in sb.raw_signature and f"~f{req_sym}" not in sb.canonical_prop:
                        missing_dag_deps.append(f"{req_t}:missing_dep:{req_sym}")

        permitted = set(comparator_cfg.get("permitted_axioms", ["propext", "Quot.sound", "Classical.choice"]))
        disallowed_axioms = sorted(permitted - {"propext", "Quot.sound", "Classical.choice"})

        reasons: List[str] = []
        if not lake_rep["lakefile_safe"]:
            reasons.append("UNSAFE_LAKEFILE_CONFIG")
        if lex_errors:
            reasons.append("LEXER_OR_BIDI_VIOLATION")
        if missing_imports:
            reasons.append(f"UNRESOLVED_IMPORTS:{','.join(missing_imports)}")
        if has_cycle:
            reasons.append("IMPORT_GRAPH_CYCLE_DETECTED")
        if chal_mod not in mod_map or sol_mod not in mod_map:
            reasons.append("MISSING_ROOT_MODULE")
        if transitive_escapes:
            reasons.append(f"TRANSITIVE_KERNEL_ESCAPE:{','.join(transitive_escapes)}")
        if challenge_corruptions:
            reasons.append(f"CHALLENGE_CONE_CORRUPTION:{','.join(challenge_corruptions)}")
        if notation_spoofs:
            reasons.append(f"NOTATION_MACRO_SPOOF:{','.join(notation_spoofs)}")
        if shadowed_defs:
            reasons.append(f"DEFINITION_OR_OPEN_SHADOWING:{','.join(shadowed_defs)}")
        if thm_parse_errs:
            reasons.append(f"THEOREM_PARSE_ERROR:{','.join(thm_parse_errs)}")
        if missing_thms:
            reasons.append(f"MISSING_THEOREMS:{','.join(missing_thms)}")
        if sig_mismatches:
            reasons.append("CANONICAL_SIGNATURE_DRIFT")
        if tautology_thms:
            reasons.append(f"PREMISE_CONCLUSION_ID_TAUTOLOGY:{','.join(tautology_thms)}")
        if missing_dag_deps:
            reasons.append(f"PAPER2LEAN_DAG_TARGET_OMISSION:{','.join(missing_dag_deps)}")
        if disallowed_axioms:
            reasons.append(f"DISALLOWED_AXIOM_POLICY:{','.join(disallowed_axioms)}")

        ok = len(reasons) == 0
        return {
            "verdict": "ECON_P2LEAN_LAKE_FAITHFUL_V48" if ok else "ECON_P2LEAN_LAKE_REJECTED_V48",
            "is_sound_and_faithful": ok,
            "total_modules": len(mod_map),
            "challenge_cone": chal_cone,
            "solution_cone": sol_cone,
            "transitive_escapes": transitive_escapes,
            "challenge_corruptions": challenge_corruptions,
            "shadowed_definitions": shadowed_defs,
            "tautology_theorems": tautology_thms,
            "missing_dag_dependencies": missing_dag_deps,
            "reasons": reasons,
        }
