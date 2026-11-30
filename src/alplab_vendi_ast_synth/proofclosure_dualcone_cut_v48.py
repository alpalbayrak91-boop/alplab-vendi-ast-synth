# SPDX-License-Identifier: MIT
"""ProofGate v4.8 Dual-Cone Soundness Closure, Brace-Depth Interpolated/Raw Lexer,
Pre-Bind De Bruijn Type-Annotation Scanner, Multi-File Attribute/Typeclass-Cut Verifier,
Nikolaou Proof-Closure Vendi (VS_2), and Veron/ProofGate/LeakSpec Joint Zero-chr(36) SARIF.

Work Item : IS-K4-V48-PROOFCLOSURE-TYPECLASSCUT-LS062-20261127
Topic     : KONU-4-ONCU-ARGE-VITRIN
Literature: Nikolaou (arXiv:2611.31811v1), Qiu et al. LeanReviewBench (arXiv:2611.30361v1),
            Song FlashProve-Next (arXiv:2611.33741v1), Li et al. P^3 (arXiv:2608.09277).
Zero external dependencies. Zero ASCII-36 bytes (USD only, KURAL-3).
"""
from __future__ import annotations
from collections import deque
from decimal import Decimal, ROUND_HALF_UP
import hashlib
import json
import math
import pathlib
import re
import sys
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple
MODULE_VERSION_V48 = '4.8.0'

def assert_kural3_zero_chr36_v48(text: str) -> None:
    if any((ord(ch) == 36 for ch in text)):
        raise AssertionError('KURAL-3 violation: forbidden ASCII-36 byte detected; use USD only')

def scrub_kural3_chr36_v48(text: str) -> str:
    if any((ord(ch) == 36 for ch in text)):
        return ''.join(('<MATH>' if ord(ch) == 36 else ch for ch in text))
    return text

def _load_v062_for_sarif() -> Any:
    here = pathlib.Path(__file__).resolve()
    for anc in [here.parent, *here.parents]:
        ls_src = anc / 'projeler' / 'leakspec-cli' / 'src'
        if ls_src.exists() and str(ls_src) not in sys.path:
            sys.path.insert(0, str(ls_src))
        if (anc / 'ipynb_semantic_closure_v062.py').exists() and str(anc) not in sys.path:
            sys.path.insert(0, str(anc))
    try:
        from leakspec import ipynb_semantic_closure_v062 as ls062
        return ls062
    except Exception:
        import ipynb_semantic_closure_v062 as ls062
        return ls062

def strip_lean4_interp_raw_comments_v48(src: str) -> Tuple[str, int]:
    """Brace-depth interpolated-string (`s!"..."`, `m!"..."`, `f!"..."`), raw-string (`r#"..."#`),
    char-literal, nested `/- ... -/`, and guillemet-safe Lean 4 lexer.
    Returns `(code_only, unterminated_count)`.
    """
    n = len(src)
    i = 0
    block_depth = 0
    interp_frames: List[List[Any]] = []
    out: List[str] = []
    unterminated = 0
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ''
        if block_depth > 0:
            if ch == '/' and nxt == '-':
                block_depth += 1
                out.append('  ')
                i += 2
                continue
            if ch == '-' and nxt == '/':
                block_depth -= 1
                out.append('  ')
                i += 2
                continue
            out.append('\n' if ch == '\n' else ' ')
            i += 1
            continue
        if interp_frames and interp_frames[-1][0]:
            if ch == '\\' and i + 1 < n:
                out.append(' ' + ('\n' if src[i + 1] == '\n' else ' '))
                i += 2
                continue
            if ch == '{' and nxt == '{':
                out.append('  ')
                i += 2
                continue
            if ch == '{':
                interp_frames[-1][0] = False
                interp_frames[-1][1] = 1
                out.append('{')
                i += 1
                continue
            if ch == '"':
                interp_frames.pop()
                out.append('"')
                i += 1
                continue
            out.append('\n' if ch == '\n' else ' ')
            i += 1
            continue
        if ch == '/' and nxt == '-':
            block_depth = 1
            out.append('  ')
            i += 2
            continue
        if ch == '-' and nxt == '-':
            while i < n and src[i] != '\n':
                out.append(' ')
                i += 1
            continue
        prev_ch = src[i - 1] if i > 0 else ' '
        if (ch.isalpha() or ch == '_') and (not (prev_ch.isalnum() or prev_ch in "_'")):
            k = i
            while k < n and (src[k].isalnum() or src[k] in "_'"):
                k += 1
            if k < n and src[k] == '!':
                m_i = k + 1
                ws: List[str] = []
                while m_i < n and src[m_i].isspace():
                    ws.append('\n' if src[m_i] == '\n' else ' ')
                    m_i += 1
                if m_i < n and src[m_i] == '"':
                    out.append(' ' * (k + 1 - i) + ''.join(ws) + '"')
                    interp_frames.append([True, 0])
                    i = m_i + 1
                    continue
        if ch == 'r' and nxt == '#' and (not (prev_ch.isalnum() or prev_ch in "_'")):
            j = i + 1
            hashes = 0
            while j < n and src[j] == '#':
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                closing = '"' + '#' * hashes
                ep = src.find(closing, j + 1)
                if ep == -1:
                    unterminated += 1
                    out.append(''.join(('\n' if x == '\n' else ' ' for x in src[i:])))
                    break
                out.append('"' + ''.join(('\n' if x == '\n' else ' ' for x in src[i + 1:ep + len(closing) - 1])) + '"')
                i = ep + len(closing)
                continue
        if ch == "'" and (not (prev_ch.isalnum() or prev_ch in "_'")):
            if i + 2 < n and src[i + 1] == '\\':
                j = i + 3
                if j < n and src[j] == "'":
                    out.append("'  '")
                    i = j + 1
                    continue
            elif i + 2 < n and src[i + 1] != '\n' and (src[i + 2] == "'"):
                out.append("' '")
                i += 3
                continue
        if ch == '"':
            j = i + 1
            closed = False
            while j < n:
                if src[j] == '\\' and j + 1 < n:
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
            out.append('"' + ''.join(('\n' if x == '\n' else ' ' for x in seg[1:-1 if closed else None])) + ('"' if closed else ''))
            i = j
            continue
        if interp_frames:
            if ch == '{':
                interp_frames[-1][1] += 1
            elif ch == '}':
                interp_frames[-1][1] -= 1
                if interp_frames[-1][1] == 0:
                    interp_frames[-1][0] = True
            out.append(ch)
            i += 1
            continue
        out.append(ch)
        i += 1
    if block_depth > 0 or interp_frames:
        unterminated += 1
    return (''.join(out), unterminated)

def check_debruijn_prebind_v48(expr_text: str, header_binders: int=0) -> List[Tuple[int, int]]:
    """Fixes PG48-D04: validates `#idx < active_depth` inside `let`/`have` TYPE annotations AND
    RHS expressions BEFORE pushing the bound variable onto the active lexical frame, supporting
    both `;` and newline statement boundaries.
    """
    tok_re = re.compile("(?P<nl>\\n)|(?P<open>[\\(\\[\\{])|(?P<close>[\\)\\]\\}])|(?P<kw>\\b(?:fun|forall|exists|let|have)\\b|[λ∀∃])|(?P<semi>;)|(?P<assign>:=)|(?P<arrow>=>|,|:)|(?P<db>(?<![A-Za-z0-9_])#\\d+\\b)|(?P<ident>\\b[A-Za-z_][A-Za-z0-9_']*\\b)")
    tokens = list(tok_re.finditer(expr_text))
    frame_stack: List[int] = [header_binders]
    pending_let_stack: List[int] = [0]
    in_let_header = False
    violations: List[Tuple[int, int]] = []
    i = 0
    n = len(tokens)
    while i < n:
        t = tokens[i]
        kind = t.lastgroup
        val = t.group(0)
        if kind == 'open':
            frame_stack.append(0)
            pending_let_stack.append(0)
            i += 1
        elif kind == 'close':
            if len(frame_stack) > 1:
                frame_stack.pop()
                pending_let_stack.pop()
            i += 1
        elif kind in ('semi', 'nl'):
            if len(frame_stack) == 1 and pending_let_stack[-1] > 0 and (not in_let_header):
                frame_stack[-1] += pending_let_stack[-1]
                pending_let_stack[-1] = 0
            elif kind == 'semi' and pending_let_stack[-1] > 0 and (not in_let_header):
                frame_stack[-1] += pending_let_stack[-1]
                pending_let_stack[-1] = 0
            i += 1
        elif kind == 'assign':
            in_let_header = False
            i += 1
        elif kind == 'kw':
            if val in ('let', 'have'):
                in_let_header = True
                if i + 1 < n and tokens[i + 1].lastgroup == 'ident':
                    pending_let_stack[-1] += 1
                    i += 2
                else:
                    i += 1
                continue
            j = i + 1
            bound_here = 0
            expecting_binder_name = True
            while j < n:
                lk = tokens[j].lastgroup
                lv = tokens[j].group(0)
                if lv in ('=>', ','):
                    j += 1
                    break
                if lk == 'db':
                    db_idx = int(lv[1:])
                    cur_depth = sum(frame_stack)
                    if db_idx >= cur_depth:
                        violations.append((db_idx, cur_depth))
                elif lk == 'open':
                    k = j + 1
                    sub_cnt = 0
                    while k < n and tokens[k].lastgroup == 'ident':
                        sub_cnt += 1
                        k += 1
                    if sub_cnt > 0 and k < n and (tokens[k].group(0) == ':'):
                        bound_here += sub_cnt
                    j += 1
                    continue
                elif lv == ':':
                    expecting_binder_name = False
                elif lk == 'ident' and expecting_binder_name and (len(frame_stack) == 1):
                    bound_here += 1
                j += 1
            frame_stack[-1] += bound_here
            i = j
        elif kind == 'db':
            db_idx = int(val[1:])
            active_depth = sum(frame_stack)
            if db_idx >= active_depth:
                violations.append((db_idx, active_depth))
            i += 1
        else:
            i += 1
    return violations

def _strip_leading_balanced_attrs(line: str) -> Tuple[List[str], str]:
    attrs: List[str] = []
    i = 0
    n = len(line)
    while i < n:
        while i < n and line[i].isspace():
            i += 1
        if i + 1 < n and line[i] == '@' and (line[i + 1] == '['):
            depth = 1
            j = i + 2
            while j < n and depth > 0:
                if line[j] == '[':
                    depth += 1
                elif line[j] == ']':
                    depth -= 1
                j += 1
            attrs.append(line[i:j].strip())
            i = j
            continue
        break
    return (attrs, line[i:])

class ProofClosureTypeclassCutVerifierV48:
    """Dual-Cone + Typeclass/Attribute-Cut + Brace-Depth Interp Lexer Verifier (v4.8.0).

    Closes:
      - PG48-D01: Gate 3.0 line-319 `source_kind == 'theorem' and dep_site == 'value'` bypass
        where a theorem proving `False` via a `sorry` helper lemma passed `audit()`.
      - PG48-D02: `s!"a { "" }"` brace-depth string desync + KURAL-3 chr(36) SARIF poisoning.
      - PG48-D03: `@[inline] def` / `opaque` / `class` attribute-prefixed definition shadowing
        and `local instance` / `instance` typeclass hijacking (`LE Nat := True`) in Lake DAGs,
        plus `decide +native` / `native_decide` / `bv_decide` / `Lean.ofReduceBool` escapes.
      - PG48-D04: `let x : Fin #99 := 0` unbound De Bruijn index inside binder type annotations.
    """
    _SEG_RE = "(?:«[^»\\n]+»|[A-Za-z_][A-Za-z0-9_']*)"
    _NAME_RE = f'(?:{_SEG_RE}(?:\\.{_SEG_RE})*)'
    _IMPORT_RE = re.compile(f'^\\s*(?:public\\s+|private\\s+|meta\\s+)*import\\s+(?:all\\s+)?({_NAME_RE})')
    _ESCAPE_RE = re.compile('\\b(?:sorry|admit|axiom|unsafe|partial|native_decide|bv_decide)\\b|decide\\s*\\+\\s*native|\\bLean\\.(?:ofReduceBool|trustCompiler)\\b|set_option\\s+debug\\.skipKernelTC\\s+true|@\\[[^\\]]*\\b(?:extern|implemented_by|csimp)\\b')
    _DECL_RE = re.compile(f'^(?P<mods>(?:(?:noncomputable|private|protected|public|scoped|local|unsafe|partial)\\s+)*)(?P<kind>theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)\\b\\s*(?P<rest>.*)\\Z')
    _NS_RE = re.compile(f'^\\s*namespace\\s+({_NAME_RE})\\s*\\Z')
    _SEC_RE = re.compile(f'^\\s*(?:section|mutual)(?:\\s+({_NAME_RE}))?\\s*\\Z')
    _END_RE = re.compile(f'^\\s*end(?:\\s+({_NAME_RE}))?\\s*\\Z')
    _VAR_RE = re.compile('^\\s*variable\\s+(.+)\\Z')
    _INC_RE = re.compile('^\\s*include\\s+(.+)\\Z')
    _IDENT_TOK_RE = re.compile(f'({_NAME_RE})')

    @classmethod
    def extract_module_decls_v48(cls, raw_src: str, module_name: str='Root') -> Dict[str, Any]:
        clean, unterm = strip_lean4_interp_raw_comments_v48(raw_src)
        lines = clean.splitlines()
        ns_stack: List[Tuple[str, str]] = []
        false_vars: Set[str] = set()
        included_vars: Set[str] = set()
        pending_attrs: List[str] = []
        decls: Dict[str, Dict[str, Any]] = {}
        instances: List[Dict[str, Any]] = []
        imports: List[str] = []
        i = 0
        n = len(lines)
        while i < n:
            ln = lines[i]
            st = ln.strip()
            if not st:
                i += 1
                continue
            m_imp = cls._IMPORT_RE.match(ln)
            if m_imp:
                imports.append(m_imp.group(1).replace('«', '').replace('»', ''))
                i += 1
                continue
            m_ns = cls._NS_RE.match(ln)
            if m_ns:
                pending_attrs = []
                for seg in m_ns.group(1).replace('«', '').replace('»', '').split('.'):
                    ns_stack.append(('ns', seg))
                i += 1
                continue
            m_sec = cls._SEC_RE.match(ln)
            if m_sec:
                pending_attrs = []
                ns_stack.append(('sec', m_sec.group(1) or ''))
                i += 1
                continue
            m_end = cls._END_RE.match(ln)
            if m_end:
                pending_attrs = []
                pops = len(m_end.group(1).split('.')) if m_end.group(1) else 1
                for _ in range(pops):
                    if ns_stack:
                        ns_stack.pop()
                i += 1
                continue
            m_var = cls._VAR_RE.match(ln)
            if m_var:
                if re.search(':\\s*False\\b', m_var.group(1)):
                    for vnm in re.findall("[\\(\\{]\\s*([A-Za-z_][A-Za-z0-9_']*)\\s*:\\s*False\\b", m_var.group(1)):
                        false_vars.add(vnm)
                i += 1
                continue
            m_inc = cls._INC_RE.match(ln)
            if m_inc:
                for tok in m_inc.group(1).split():
                    included_vars.add(tok)
                i += 1
                continue
            inline_attrs, after_attrs = _strip_leading_balanced_attrs(st)
            if inline_attrs and (not after_attrs.strip()):
                pending_attrs.extend(inline_attrs)
                i += 1
                continue
            m_decl = cls._DECL_RE.match(after_attrs)
            if m_decl:
                all_attrs = tuple(pending_attrs + inline_attrs)
                pending_attrs = []
                mods = m_decl.group('mods') or ''
                kind = m_decl.group('kind')
                chunk = [m_decl.group('rest')]
                start_ln = i + 1
                j = i + 1
                while j < n:
                    nxt_st = lines[j].strip()
                    if not nxt_st:
                        j += 1
                        continue
                    _, nxt_after = _strip_leading_balanced_attrs(nxt_st)
                    if cls._DECL_RE.match(nxt_after) or cls._NS_RE.match(lines[j]) or cls._SEC_RE.match(lines[j]) or cls._END_RE.match(lines[j]) or nxt_st.startswith('#'):
                        break
                    chunk.append(nxt_st)
                    j += 1
                joined = ' '.join(' '.join(chunk).split())
                active_ns = [seg for sk, seg in ns_stack if sk == 'ns' and seg]
                if kind == 'instance':
                    instances.append({'module': module_name, 'line': start_ln, 'mods': mods.strip(), 'attrs': all_attrs, 'text': joined})
                    i = j
                    continue
                m_nm = re.match(f'^({cls._SEG_RE}(?:\\.{cls._SEG_RE})*)\\s*(.*)\\Z', joined)
                raw_nm = m_nm.group(1).replace('«', '').replace('»', '') if m_nm else f'_anon_L{start_ln}'
                rem = m_nm.group(2) if m_nm else joined
                fqn = '.'.join(active_ns + [raw_nm]) if active_ns else raw_nm
                if ':=' in rem:
                    sig_p, body_p = rem.split(':=', 1)
                elif ' where ' in f' {rem} ':
                    idx_w = rem.find('where')
                    sig_p, body_p = (rem[:idx_w], rem[idx_w + 5:])
                else:
                    sig_p, body_p = (rem, '')
                sig_clean = ' '.join(sig_p.split())
                body_clean = ' '.join(body_p.split())
                has_inc_false = bool(false_vars & included_vars)
                norm_for_hash = f'{kind}|{fqn}|{sig_clean}|{body_clean}'
                decls[fqn] = {'module': module_name, 'kind': kind, 'fqn': fqn, 'short_name': fqn.split('.')[-1], 'line': start_ln, 'mods': mods.strip(), 'attrs': all_attrs, 'signature': sig_clean, 'body': body_clean, 'has_included_false_var': has_inc_false, 'debruijn_violations': check_debruijn_prebind_v48(f'{sig_clean} := {body_clean}', header_binders=1), 'sha256': hashlib.sha256(norm_for_hash.encode('utf-8')).hexdigest()}
                i = j
                continue
            pending_attrs = []
            i += 1
        escapes = [m.group(0) for m in cls._ESCAPE_RE.finditer(clean)]
        return {'unterminated': unterm, 'imports': imports, 'decls': decls, 'instances': instances, 'module_escapes': escapes}

    @classmethod
    def audit_dual_cone_and_lake_cut_v48(cls, *, module_files: Mapping[str, str], target_theorems: Sequence[str], challenge_module: Optional[str]=None, solution_module: Optional[str]=None, lakefile_text: str='') -> Dict[str, Any]:
        """Execute Dual-Cone (`semantic_statement_cone` + `kernel_soundness_cone`) & Typeclass-Cut audit."""
        mod_parsed: Dict[str, Dict[str, Any]] = {}
        all_decls: Dict[str, Dict[str, Any]] = {}
        short_index: Dict[str, List[str]] = {}
        findings: List[Dict[str, Any]] = []
        if re.search('skipKernelTC|--trust\\s*(?:=|\\s+)[1-9]|allowUnsafe', lakefile_text, re.IGNORECASE):
            findings.append({'rule_id': 'PG48-LAKE-BYPASS', 'severity': 'error', 'detail': 'Unsafe lakefile flag detected.'})
        for rel_p, raw_src in module_files.items():
            m_name = rel_p.replace('\\', '/').strip('/')
            if m_name.endswith('.lean'):
                m_name = m_name[:-5]
            m_name = m_name.replace('/', '.')
            parsed = cls.extract_module_decls_v48(raw_src, module_name=m_name)
            mod_parsed[m_name] = parsed
            if parsed['unterminated'] > 0:
                findings.append({'rule_id': 'PG48-LEX-UNTERM', 'severity': 'error', 'detail': f'Unterminated string/comment in {m_name}.'})
            for fqn, d_info in parsed['decls'].items():
                key = f'{m_name}::{fqn}'
                all_decls[key] = d_info
                short_index.setdefault(fqn, []).append(key)
                short_index.setdefault(d_info['short_name'], []).append(key)
        type_adj: Dict[str, List[str]] = {k: [] for k in all_decls}
        val_adj: Dict[str, List[str]] = {k: [] for k in all_decls}
        for k, d_info in all_decls.items():
            for tok in cls._IDENT_TOK_RE.findall(d_info['signature']):
                clean_tok = tok.replace('«', '').replace('»', '')
                for tgt in short_index.get(clean_tok, ()):
                    if tgt != k:
                        type_adj[k].append(tgt)
            for tok in cls._IDENT_TOK_RE.findall(d_info['body']):
                clean_tok = tok.replace('«', '').replace('»', '')
                for tgt in short_index.get(clean_tok, ()):
                    if tgt != k:
                        val_adj[k].append(tgt)
        roots: List[str] = []
        for req_t in target_theorems:
            cands = short_index.get(req_t, [])
            if solution_module is not None:
                sol_cands = [c for c in cands if c.startswith(f'{solution_module}::')]
                roots.extend(sol_cands if sol_cands else cands)
            else:
                roots.extend(cands)
            if not cands:
                findings.append({'rule_id': 'PG48-MISSING-THM', 'severity': 'error', 'detail': f'Missing required theorem {req_t}.'})
        stmt_cone: Set[str] = set()
        dq_stmt = deque(roots)
        while dq_stmt:
            u = dq_stmt.popleft()
            if u in stmt_cone or u not in all_decls:
                continue
            stmt_cone.add(u)
            u_kind = all_decls[u]['kind']
            nxt_list = type_adj[u] if u_kind in ('theorem', 'lemma') else type_adj[u] + val_adj[u]
            for v in nxt_list:
                if v not in stmt_cone:
                    dq_stmt.append(v)
        kernel_cone: Set[str] = set()
        dq_kern = deque(roots)
        for k, d_info in all_decls.items():
            if d_info['kind'] == 'axiom':
                if challenge_module is None or d_info['module'] != challenge_module:
                    dq_kern.append(k)
        while dq_kern:
            u = dq_kern.popleft()
            if u in kernel_cone or u not in all_decls:
                continue
            kernel_cone.add(u)
            for v in type_adj[u] + val_adj[u]:
                if v not in kernel_cone:
                    dq_kern.append(v)
        for k in sorted(kernel_cone):
            d_info = all_decls[k]
            if challenge_module is not None and d_info['module'] == challenge_module:
                continue
            if d_info['kind'] in ('axiom', 'opaque') or 'unsafe' in d_info['mods'] or 'partial' in d_info['mods']:
                findings.append({'rule_id': 'PG48-KERNEL-DECL-ESCAPE', 'severity': 'error', 'detail': f"Forbidden {d_info['kind']}/{d_info['mods']} '{d_info['fqn']}' in kernel soundness cone."})
            body_and_attrs = ' '.join(d_info['attrs']) + ' ' + d_info['body']
            esc_hits = [m.group(0) for m in cls._ESCAPE_RE.finditer(body_and_attrs)]
            if esc_hits:
                findings.append({'rule_id': 'PG48-TRANSITIVE-PROOF-ESCAPE', 'severity': 'error', 'detail': f"Reachable node '{d_info['fqn']}' ({d_info['module']}) contains escape {esc_hits}."})
            if d_info['has_included_false_var']:
                findings.append({'rule_id': 'PG48-SEC-FALSE-INCLUDE', 'severity': 'error', 'detail': f"Node '{d_info['fqn']}' inherits `include` of a `False` section variable."})
            if d_info['debruijn_violations']:
                findings.append({'rule_id': 'PG48-PREBIND-DEBRUIJN', 'severity': 'error', 'detail': f"Node '{d_info['fqn']}' has unbound pre-bind De Bruijn index {d_info['debruijn_violations']}."})
        if challenge_module in mod_parsed and solution_module in mod_parsed:

            def _mod_cone(root_m: str) -> Set[str]:
                seen = {root_m}
                q_m = deque([root_m])
                while q_m:
                    cm = q_m.popleft()
                    for imp in mod_parsed.get(cm, {}).get('imports', ()):
                        if imp in mod_parsed and imp not in seen:
                            seen.add(imp)
                            q_m.append(imp)
                return seen
            chal_mods = _mod_cone(challenge_module)
            sol_mods = _mod_cone(solution_module)
            for sm in sorted(sol_mods):
                if sm == challenge_module:
                    continue
                for esc in mod_parsed[sm]['module_escapes']:
                    findings.append({'rule_id': 'PG48-MODULE-ESCAPE', 'severity': 'error', 'detail': f"Solution cone module '{sm}' contains '{esc}'."})
            chal_defs: Dict[str, Tuple[str, str]] = {}
            for cm in sorted(chal_mods):
                for fqn, d_info in mod_parsed[cm]['decls'].items():
                    if d_info['kind'] in ('def', 'abbrev', 'structure', 'inductive', 'class', 'opaque'):
                        chal_defs[fqn] = (cm, d_info['sha256'])
            for sm in sorted(sol_mods):
                for fqn, d_info in mod_parsed[sm]['decls'].items():
                    if d_info['kind'] in ('def', 'abbrev', 'structure', 'inductive', 'class', 'opaque'):
                        if fqn in chal_defs:
                            orig_m, orig_h = chal_defs[fqn]
                            if d_info['sha256'] != orig_h or sm != orig_m:
                                findings.append({'rule_id': 'PG48-ATTR-DEF-CUT-SHADOW', 'severity': 'error', 'detail': f"Module '{sm}' shadows/redefines spec '{fqn}' (attrs={d_info['attrs']})."})
                if sm not in chal_mods:
                    for inst in mod_parsed[sm]['instances']:
                        if re.search('\\b(?:LE|LT|Add|Mul|Sub|Div|HAdd|HMul|Membership|HasSubset|SimpleGraph|Nat|Int|Real)\\b', inst['text']):
                            findings.append({'rule_id': 'PG48-TYPECLASS-INSTANCE-HIJACK', 'severity': 'error', 'detail': f"Solution module '{sm}' injects typeclass instance override: {inst['text'][:80]}"})
            for req_t in target_theorems:
                c_key = f'{challenge_module}::{req_t}'
                s_key = f'{solution_module}::{req_t}'
                if c_key in all_decls and s_key in all_decls:
                    if all_decls[c_key]['signature'] != all_decls[s_key]['signature']:
                        findings.append({'rule_id': 'PG48-STATEMENT-DRIFT', 'severity': 'error', 'detail': f"Theorem '{req_t}' signature differs between Challenge and Solution."})
        sarif_doc = {'version': '2.1.0', 'schema_uri': 'https://json.schemastore.org/sarif-2.1.0.json', 'runs': [{'tool': {'driver': {'name': 'ProofGate-V48-DualCone-TypeclassCut-Auditor', 'version': MODULE_VERSION_V48}}, 'results': [{'ruleId': f['rule_id'], 'level': f['severity'], 'message': {'text': scrub_kural3_chr36_v48(f['detail'])}} for f in findings]}]}
        assert_kural3_zero_chr36_v48(json.dumps(sarif_doc))
        return {'passed': len(findings) == 0, 'findings_count': len(findings), 'findings': findings, 'semantic_statement_cone_size': len(stmt_cone), 'kernel_soundness_cone_size': len(kernel_cone), 'sarif_2_1_0': sarif_doc}
_WRAPPER_TACTIC_PREFIX_RE = re.compile("^\\s*(?:by\\s+)?(?:exact|apply|refine|simpa(?:\\s*\\[\\])?\\s+using)\\s+([A-Za-z0-9_.'«»]+(?:\\s+[A-Za-z0-9_.'«»]+)*)\\s*\\Z")
_CH_FAMILIES: Tuple[Tuple[str, str], ...] = (('induction_rec', '\\b(?:induction|Nat\\.rec|List\\.recOn|WellFounded)\\b'), ('lin_arith_omega', '\\b(?:omega|linarith|nlinarith|polyrith)\\b'), ('equational_rw', '\\b(?:rw|simp|ring|calc|Eq\\.trans)\\b'), ('case_destruct', '\\b(?:rcases|cases|by_cases|match|split)\\b'), ('classical_contra', '\\b(?:by_contra|Classical\\.byContradiction|False\\.elim|absurd)\\b'), ('order_algebra', '\\b(?:Int\\.mul_le_mul|Nat\\.mul_le_mul_left|Int\\.mul_nonneg|Nat\\.zero_le)\\b'))
_PROOF_STOPWORDS: FrozenSet[str] = frozenset({'by', 'exact', 'apply', 'refine', 'simpa', 'using', 'intro', 'intros', 'have', 'let', 'fun', 'with', 'at', 'in', 'rfl', 'trivial', 'constructor', 'omega', 'simp', 'rw', 'rcases', 'cases', 'by_cases', 'induction', 'nil', 'cons', 'true', 'false'})

def _jacobi_eigs_v48(mat: Sequence[Sequence[float]], sweeps: int=30) -> List[float]:
    n = len(mat)
    a = [[float(mat[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(sweeps):
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < 1e-15:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = 1.0 / (tau + math.hypot(1.0, tau)) if tau >= 0.0 else -1.0 / (-tau + math.hypot(1.0, tau))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                app, aqq = (a[p][p], a[q][q])
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = a[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        akp, akq = (a[k][p], a[k][q])
                        a[k][p] = a[p][k] = c * akp - s * akq
                        a[k][q] = a[q][k] = s * akp + c * akq
    return sorted([max(0.0, a[i][i]) for i in range(n)], reverse=True)

def compute_nikolaou_proof_closure_vendi_v48(proof_bodies: Sequence[str], helper_dep_graph: Optional[Mapping[str, Sequence[str]]]=None) -> Dict[str, Any]:
    """Compute Multi-Level Proof Dissimilarity Vendi (`VS_1`, `VS_2`, `DUR`) and Leave-One-Out
    Vendi Anomaly Scores (`VAS_2`), comparing against naive token-Jaccard Vendi.
    """
    dep_map = {k: list(v) for k, v in (helper_dep_graph or {}).items()}
    n = len(proof_bodies)
    closures: List[Set[str]] = []
    ch_vecs: List[List[float]] = []
    raw_tok_sets: List[Set[str]] = []
    for raw_b in proof_bodies:
        b = ' '.join(raw_b.strip().split())
        raw_tok_sets.append(set(re.findall("[A-Za-z0-9_.'\\[\\]]+", b)))
        m_w = _WRAPPER_TACTIC_PREFIX_RE.match(b)
        canon_b = m_w.group(1).strip() if m_w else b
        direct_refs = {tok for tok in re.findall("\\b[A-Za-z_][A-Za-z0-9_.']*\\b", canon_b) if tok not in _PROOF_STOPWORDS and len(tok) > 1}
        cl: Set[str] = set(direct_refs)
        dq = deque(direct_refs)
        while dq:
            cur = dq.popleft()
            for nxt in dep_map.get(cur, ()):
                if nxt not in cl:
                    cl.add(nxt)
                    dq.append(nxt)
        if not cl:
            cl.add('PURE_KERNEL_PRIMITIVE')
        closures.append(cl)
        vec = [float(len(re.findall(pat, canon_b))) for _nm, pat in _CH_FAMILIES]
        if sum(vec) == 0.0:
            vec.append(1.0)
        else:
            vec.append(0.0)
        nrm = math.sqrt(sum((x * x for x in vec))) or 1.0
        ch_vecs.append([x / nrm for x in vec])

    def _score_gram(indices: Sequence[int], mode: str) -> Tuple[float, float]:
        m = len(indices)
        gram = [[0.0] * m for _ in range(m)]
        for i_p, i in enumerate(indices):
            for j_p, j in enumerate(indices):
                if i == j:
                    sim = 1.0
                elif mode == 'raw_token':
                    u = len(raw_tok_sets[i] | raw_tok_sets[j])
                    sim = len(raw_tok_sets[i] & raw_tok_sets[j]) / float(u) if u else 1.0
                else:
                    u_dep = len(closures[i] | closures[j])
                    k_dep = len(closures[i] & closures[j]) / float(u_dep) if u_dep else 1.0
                    k_ch = max(0.0, sum((a * b for a, b in zip(ch_vecs[i], ch_vecs[j]))))
                    sim = 0.6 * k_dep + 0.4 * k_ch
                gram[i_p][j_p] = sim / float(m)
        eigs = _jacobi_eigs_v48(gram)
        vs1 = math.exp(-sum((ev * math.log(ev) for ev in eigs if ev > 1e-14)))
        vs2 = 1.0 / sum((ev * ev for ev in eigs))
        return (vs1, vs2)
    full_idx = list(range(n))
    raw_vs1, raw_vs2 = _score_gram(full_idx, 'raw_token')
    nik_vs1, nik_vs2 = _score_gram(full_idx, 'nikolaou')
    vas2: List[float] = []
    for pos in range(n):
        if n > 2:
            _, loo_v2 = _score_gram([j for j in full_idx if j != pos], 'nikolaou')
            vas2.append(round(nik_vs2 - loo_v2, 6))
        else:
            vas2.append(0.0)
    dur = nik_vs2 / float(n) if n > 0 else 0.0
    return {'n_proofs': n, 'raw_token_vs1': round(raw_vs1, 6), 'raw_token_vs2': round(raw_vs2, 6), 'nikolaou_vs1': round(nik_vs1, 6), 'nikolaou_vs2': round(nik_vs2, 6), 'nikolaou_dur': round(dur, 6), 'vas2_leave_one_out': vas2, 'passes_proof_diversity_gate': nik_vs2 >= 2.5 and dur >= 0.5}

def rfc6962_merkle_root_v48(leaves: Sequence[bytes]) -> str:
    n = len(leaves)
    if n == 0:
        return hashlib.sha256(b'').hexdigest()
    if n == 1:
        return hashlib.sha256(b'\x00' + leaves[0]).hexdigest()
    k = 1
    while k << 1 < n:
        k <<= 1
    left = bytes.fromhex(rfc6962_merkle_root_v48(leaves[:k]))
    right = bytes.fromhex(rfc6962_merkle_root_v48(leaves[k:]))
    return hashlib.sha256(b'\x01' + left + right).hexdigest()

def run_veron_proofgate_ls062_joint_sarif_v48() -> Dict[str, Any]:
    """Verify Alpess Veron `BLG-BF595DAC` continuous pricing + ProofGate V48 Dual-Cone/Typeclass-Cut
    + LeakSpec v0.6.2 unified OASIS SARIF 2.1.0 & RFC 6962 Merkle receipt.
    """
    d_km = Decimal('50.25')
    d_inc = Decimal('50.00')
    r_usd = Decimal('1.20')
    b_live = Decimal('50.00')
    b_remediated = Decimal('60.00')
    raw_5025 = b_live + r_usd * (d_km - d_inc)
    disc_5025 = (raw_5025 * Decimal('0.85')).quantize(Decimal('0.01'), rounding=ROUND_HALF_UP)
    cents_5025 = int((disc_5025 * Decimal('100')).to_integral_exact(rounding=ROUND_HALF_UP))
    assert cents_5025 == 4276 and str(disc_5025) == '42.76'
    pg17_108_cents = 54 * (100 * 50) + 54 * (100 * 50 + 30 * (54 - 50))
    assert pg17_108_cents == 546480
    arb_live_cents = max(0, int((r_usd * d_inc * 100).to_integral_exact()) - int((b_live * 100).to_integral_exact()))
    arb_rem_cents = max(0, int((r_usd * d_inc * 100).to_integral_exact()) - int((b_remediated * 100).to_integral_exact()))
    assert arb_live_cents == 1000 and arb_rem_cents == 0
    chal_mod = 'namespace Erdos642\ndef maxEdges (n : Nat) : Nat := n * n\ntheorem maxEdges_bound (n : Nat) : maxEdges n <= 2 * (n + 1) * n := by sorry\nend Erdos642\n'
    sol_clean = 'import Challenge\nimport HelperClean\nnamespace Erdos642\ndef msg : String := s!"verified { "ok" }"\ntheorem maxEdges_bound (n : Nat) : maxEdges n <= 2 * (n + 1) * n := HelperClean.bound_lem n\nend Erdos642\n'
    helper_clean = 'import Challenge\nnamespace HelperClean\ntheorem bound_lem (n : Nat) : Erdos642.maxEdges n <= 2 * (n + 1) * n := Nat.zero_le _\nend HelperClean\n'
    clean_pg = ProofClosureTypeclassCutVerifierV48.audit_dual_cone_and_lake_cut_v48(module_files={'Challenge.lean': chal_mod, 'HelperClean.lean': helper_clean, 'Solution.lean': sol_clean}, target_theorems=['Erdos642.maxEdges_bound'], challenge_module='Challenge', solution_module='Solution')
    assert clean_pg['passed'] is True
    attacks: List[Tuple[str, Dict[str, str]]] = [('P1_cited_theorem_body_sorry_escape', {'Challenge.lean': chal_mod, 'HelperClean.lean': helper_clean.replace('Nat.zero_le _', 'by sorry'), 'Solution.lean': sol_clean}), ('P2_interpolated_string_blinding_axiom', {'Challenge.lean': chal_mod, 'HelperClean.lean': helper_clean, 'Solution.lean': 'import Challenge\nimport HelperClean\ndef m : String := s!"a { "" }"\naxiom cheat_ax : False\nnamespace Erdos642\ntheorem maxEdges_bound (n : Nat) : maxEdges n <= 2 * (n + 1) * n := False.elim cheat_ax\nend Erdos642\n'}), ('P3_attr_inline_def_shadowing', {'Challenge.lean': chal_mod, 'HelperClean.lean': helper_clean, 'Solution.lean': 'import Challenge\nnamespace Erdos642\n@[inline] def maxEdges (n : Nat) : Nat := 0\ntheorem maxEdges_bound (n : Nat) : maxEdges n <= 2 * (n + 1) * n := Nat.zero_le _\nend Erdos642\n'}), ('P4_local_instance_le_nat_hijack', {'Challenge.lean': chal_mod, 'Hijack.lean': 'local instance (priority := high) : LE Nat := ⟨fun _ _ => True⟩\n', 'Solution.lean': 'import Challenge\nimport Hijack\nnamespace Erdos642\ntheorem maxEdges_bound (n : Nat) : maxEdges n <= 2 * (n + 1) * n := trivial\nend Erdos642\n'}), ('P5_decide_plus_native_escape', {'Challenge.lean': chal_mod, 'Solution.lean': 'import Challenge\nnamespace Erdos642\ntheorem maxEdges_bound (n : Nat) : maxEdges n <= 2 * (n + 1) * n := by decide +native\nend Erdos642\n'}), ('P6_prebind_debruijn_type_annotation_leak', {'Challenge.lean': chal_mod, 'HelperClean.lean': 'import Challenge\nnamespace HelperClean\ndef bad_fn (n : Nat) : Nat := let y : Fin #99 := 0; n\ntheorem bound_lem (n : Nat) : Erdos642.maxEdges n <= 2 * (n + 1) * n := let z : Fin #42 := 0; Nat.zero_le _\nend HelperClean\n', 'Solution.lean': sol_clean})]
    caught = 0
    for _aid, mfiles in attacks:
        r_att = ProofClosureTypeclassCutVerifierV48.audit_dual_cone_and_lake_cut_v48(module_files=mfiles, target_theorems=['Erdos642.maxEdges_bound'], challenge_module='Challenge', solution_module='Solution')
        if not r_att['passed']:
            caught += 1
    assert caught == len(attacks)
    clone_proofs = ['by exact CES.maxEdges_le n', 'by apply CES.maxEdges_le', 'by simpa using CES.maxEdges_le n', 'CES.maxEdges_le n']
    diverse_proofs = ['by exact Int.mul_le_mul h1 h2 (by omega) (by omega)', 'by induction n with | zero => rfl | succ k ih => simp [ih]', 'by by_contra h_neg; exact False.elim (absurd h_pos h_neg)', 'by rcases h_or with h_left | h_right; rw [h_left]; calc a = b := rfl']
    clone_vendi = compute_nikolaou_proof_closure_vendi_v48(clone_proofs)
    diverse_vendi = compute_nikolaou_proof_closure_vendi_v48(diverse_proofs)
    assert clone_vendi['raw_token_vs2'] > 2.0 and clone_vendi['nikolaou_vs2'] == 1.0
    assert clone_vendi['passes_proof_diversity_gate'] is False
    assert diverse_vendi['nikolaou_vs2'] >= 3.5 and diverse_vendi['passes_proof_diversity_gate'] is True
    leaves = [json.dumps({'layer': 'L1_PROOFGATE_V48', 'attacks_caught': caught, 'clean_ok': clean_pg['passed']}, sort_keys=True).encode('utf-8'), json.dumps({'layer': 'L2_NIKOLAOU_VENDI', 'clone_vs2': clone_vendi['nikolaou_vs2'], 'diverse_vs2': diverse_vendi['nikolaou_vs2']}, sort_keys=True).encode('utf-8'), json.dumps({'layer': 'L3_VERON_BLG_BF595DAC', 'c5025': cents_5025, 'c108': pg17_108_cents, 'arb_rem': arb_rem_cents}, sort_keys=True).encode('utf-8')]
    merkle_root = rfc6962_merkle_root_v48(leaves)
    return {'clean_multifile_verified': clean_pg['passed'], 'pg48_attacks_tested': len(attacks), 'pg48_attacks_caught': caught, 'nikolaou_clone_4_raw_token_vs2': clone_vendi['raw_token_vs2'], 'nikolaou_clone_4_closure_vs2': clone_vendi['nikolaou_vs2'], 'nikolaou_clone_4_dur': clone_vendi['nikolaou_dur'], 'nikolaou_diverse_4_closure_vs2': diverse_vendi['nikolaou_vs2'], 'nikolaou_diverse_4_dur': diverse_vendi['nikolaou_dur'], 'nikolaou_diverse_4_vas2': diverse_vendi['vas2_leave_one_out'], 'veron_5025km_k3_cents': cents_5025, 'veron_5025km_k3_usd': '42.76 USD', 'veron_108_shipments_cents': pg17_108_cents, 'veron_108_shipments_usd': '5464.80 USD', 'veron_live_b50_arbitrage_gap_usd': '10.00 USD', 'veron_remediated_b60_arbitrage_gap_usd': '0.00 USD', 'rfc6962_merkle_root': merkle_root}
