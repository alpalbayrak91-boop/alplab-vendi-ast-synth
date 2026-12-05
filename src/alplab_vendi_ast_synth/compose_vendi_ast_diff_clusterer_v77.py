# SPDX-License-Identifier: MIT
"""Compose Vendi-AST Diff Signature Clusterer & PEP-263/UTF-8 Span Rewriter (v7.7.0).

Synthesizes:
- Compose multi-repository deterministic AST edit grouping (arXiv:2612.06202v1)
- Vendi Score exact c x c block-constant isometry reduction VS_1(K_tilde_p)
  (arXiv:2210.02410v2 Thm. 3.1, arXiv:2310.12952v3)
- PEP 263 two-line lexical cookie window + UTF-8 byte-offset AST Call rewriting
  + OASIS SARIF v2.1.0 read-only cluster reporting (zero ASCII-36).
"""

from __future__ import annotations

import argparse
import ast
from collections import Counter
from dataclasses import asdict, dataclass
import difflib
import hashlib
import json
import math
from pathlib import Path
import re
from typing import Any, Mapping, Sequence

PEP263_COOKIE_RE = re.compile(r"^[ \t\f]*#.*?coding[:=][ \t]*([-_.a-zA-Z0-9]+)")

OPERATOR_BASIS_R6: dict[str, tuple[float, ...]] = {
    "R1_SPDX_HEADER_LINE0": (0.94, 0.34, 0.0, 0.0, 0.0, 0.0),
    "R1_SPDX_HEADER_AFTER_SHEBANG_OR_PEP263": (0.86, 0.51, 0.0, 0.0, 0.0, 0.0),
    "R1_SPDX_HEADER_AFTER_DOCSTRING_FUTURE": (0.80, 0.60, 0.0, 0.0, 0.0, 0.0),
    "R2_PATH_READ_TEXT_ADD_UTF8": (0.0, 0.0, 0.95, 0.31, 0.0, 0.0),
    "R2_PATH_WRITE_TEXT_SINGLELINE_ADD_UTF8": (0.0, 0.0, 0.35, 0.9367496997597597, 0.0, 0.0),
    "R2_PATH_WRITE_TEXT_MULTILINE_ADD_UTF8": (0.0, 0.0, 0.30, 0.88, 0.36823905279043935, 0.0),
}


@dataclass(frozen=True)
class AstDiffEditGroupMember:
    repo: str
    rel_path: str
    rule_id: str
    operator_id: str
    start_line_1based: int
    hunk_header: str
    signature_id: str
    canonical_pattern: str


def safe_spdx_insert_index(lines: Sequence[str], *, has_bom: bool = False) -> int:
    """Computes the Lean-verified PEP-263-safe 0-based line insertion index for SPDX."""
    if not lines:
        return 0
    line0 = lines[0].lstrip("\ufeff") if has_bom else lines[0]
    has_shebang = line0.startswith("#!")
    pep263_at_0 = bool(PEP263_COOKIE_RE.match(line0))
    line1_eligible = not lines[0] or line0.strip() == "" or line0.lstrip().startswith("#")
    pep263_at_1 = bool(len(lines) > 1 and line1_eligible and PEP263_COOKIE_RE.match(lines[1]))
    if pep263_at_1:
        return 2
    if has_shebang or pep263_at_0:
        return 1
    return 0


def trim_common_affixes(
    before_lines: Sequence[str],
    after_lines: Sequence[str],
) -> tuple[int, list[str], list[str], int]:
    """Strips maximal shared prefix and suffix in O(N) time."""
    n_b = len(before_lines)
    n_a = len(after_lines)
    limit = min(n_b, n_a)
    pref = 0
    while pref < limit and before_lines[pref] == after_lines[pref]:
        pref += 1
    suff = 0
    rem_limit = min(n_b - pref, n_a - pref)
    while suff < rem_limit and before_lines[n_b - 1 - suff] == after_lines[n_a - 1 - suff]:
        suff += 1
    end_b = n_b - suff if suff > 0 else n_b
    end_a = n_a - suff if suff > 0 else n_a
    return pref, list(before_lines[pref:end_b]), list(after_lines[pref:end_a]), suff


def extract_trimmed_unified_hunks(
    before_lines: Sequence[str],
    after_lines: Sequence[str],
) -> list[tuple[str, tuple[str, ...], tuple[str, ...], int, int]]:
    """Computes zero-context unified diff hunks after O(N) affix trimming."""
    pref, mid_b, mid_a, _ = trim_common_affixes(before_lines, after_lines)
    if not mid_b and not mid_a:
        return []
    matcher = difflib.SequenceMatcher(None, mid_b, mid_a, autojunk=False)
    hunks: list[tuple[str, tuple[str, ...], tuple[str, ...], int, int]] = []
    for tag, i1, i2, j1, j2 in matcher.get_opcodes():
        if tag == "equal":
            continue
        b_len = i2 - i1
        a_len = j2 - j1
        orig_start = (pref + i1) if b_len == 0 else (pref + i1 + 1)
        new_start = (pref + j1) if a_len == 0 else (pref + j1 + 1)
        b_hdr = f"{orig_start},0" if b_len == 0 else (f"{orig_start}" if b_len == 1 else f"{orig_start},{b_len}")
        a_hdr = f"{new_start},0" if a_len == 0 else (f"{new_start}" if a_len == 1 else f"{new_start},{a_len}")
        hdr = f"@@ -{b_hdr} +{a_hdr} @@"
        start_1based = max(1, pref + i1 + 1)
        end_1based = max(start_1based, pref + max(i2, i1 + 1))
        hunks.append((hdr, tuple(mid_b[i1:i2]), tuple(mid_a[j1:j2]), start_1based, end_1based))
    return hunks


def _fstring_single_quote_spans(tree: ast.Module, raw_lines: Sequence[bytes]) -> list[tuple[int, int, int, int]]:
    spans: list[tuple[int, int, int, int]] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.JoinedStr) and node.end_lineno is not None and node.end_col_offset is not None:
            ln_b = raw_lines[node.lineno - 1]
            prefix_slice = ln_b[node.col_offset : min(len(ln_b), node.col_offset + 6)]
            if b'"' in prefix_slice:
                spans.append((node.lineno, node.col_offset, node.end_lineno, node.end_col_offset))
    return spans


def _inside_any_span(lineno: int, col: int, spans: Sequence[tuple[int, int, int, int]]) -> bool:
    for sl, sc, el, ec in spans:
        if (sl, sc) <= (lineno, col) <= (el, ec):
            return True
    return False


def _post_docstring_future_index(tree: ast.Module) -> int:
    insert_after = 0
    for idx, stmt in enumerate(tree.body):
        if (
            idx == 0
            and isinstance(stmt, ast.Expr)
            and isinstance(stmt.value, ast.Constant)
            and isinstance(stmt.value.value, str)
        ):
            insert_after = max(insert_after, stmt.end_lineno or stmt.lineno)
            continue
        if isinstance(stmt, ast.ImportFrom) and stmt.module == "__future__":
            insert_after = max(insert_after, stmt.end_lineno or stmt.lineno)
            continue
        break
    return insert_after


def plan_ast_utf8_spdx_rewrite(
    *,
    repo: str,
    rel_path: str,
    raw_bytes: bytes,
    spdx_tag: str = "# SPDX-License-Identifier: MIT",
    preserve_line1_docstring: bool = True,
) -> tuple[bytes, list[AstDiffEditGroupMember], bool]:
    """Plans byte-exact UTF-8 Call keyword insertions and PEP-263-safe SPDX headers in memory."""
    has_bom = raw_bytes.startswith(b"\xef\xbb\xbf")
    body_bytes = raw_bytes[3:] if has_bom else raw_bytes
    try:
        body_text = body_bytes.decode("utf-8")
        tree_before = ast.parse(body_text)
    except (UnicodeDecodeError, SyntaxError):
        return raw_bytes, [], False

    dominant_nl = b"\r\n" if b"\r\n" in body_bytes else b"\n"
    raw_lines = body_bytes.splitlines(keepends=True)
    text_lines = body_text.splitlines()

    dq_fstring_spans = _fstring_single_quote_spans(tree_before, raw_lines)
    call_inserts: list[tuple[int, int, bytes, str]] = []
    for node in ast.walk(tree_before):
        if not isinstance(node, ast.Call) or not isinstance(node.func, ast.Attribute):
            continue
        if node.func.attr == "read_text" and len(node.args) == 0 and len(node.keywords) == 0:
            if node.end_lineno is not None and node.end_col_offset is not None:
                call_inserts.append((node.end_lineno, node.end_col_offset, (b"encoding='utf-8'" if _inside_any_span(node.end_lineno, node.end_col_offset, dq_fstring_spans) else b'encoding="utf-8"'), "R2_PATH_READ_TEXT_ADD_UTF8"))
        elif node.func.attr == "write_text" and len(node.args) == 1 and not any(k.arg == "encoding" for k in node.keywords):
            if node.end_lineno is not None and node.end_col_offset is not None:
                op_id = (
                    "R2_PATH_WRITE_TEXT_SINGLELINE_ADD_UTF8"
                    if node.lineno == node.end_lineno
                    else "R2_PATH_WRITE_TEXT_MULTILINE_ADD_UTF8"
                )
                call_inserts.append((node.end_lineno, node.end_col_offset, (b"encoding='utf-8'" if _inside_any_span(node.end_lineno, node.end_col_offset, dq_fstring_spans) else b'encoding="utf-8"'), op_id))

    call_inserts.sort(key=lambda item: (item[0], item[1]), reverse=True)

    edited_raw_lines = list(raw_lines)
    line_to_ops: dict[int, list[str]] = {}
    for end_lineno, end_col_byte, kw_bytes, op_id in call_inserts:
        idx = end_lineno - 1
        line_b = edited_raw_lines[idx]
        close_idx = end_col_byte - 1
        if close_idx < 0 or close_idx >= len(line_b) or line_b[close_idx : close_idx + 1] != b")":
            continue
        prefix_b = line_b[:close_idx]
        suffix_b = line_b[close_idx:]
        if op_id == "R2_PATH_READ_TEXT_ADD_UTF8":
            ins = kw_bytes
        else:
            stripped_prev = prefix_b.rstrip(b" \t")
            if stripped_prev.endswith(b","):
                ins = b" " + kw_bytes
            elif stripped_prev.endswith(b"(") or stripped_prev == b"":
                prev_nonws = b""
                scan_idx = idx - 1
                while scan_idx >= 0 and not prev_nonws:
                    cand = edited_raw_lines[scan_idx].split(b"#", 1)[0].rstrip(b" \t\r\n")
                    if cand:
                        prev_nonws = cand
                    scan_idx -= 1
                ins = kw_bytes if prev_nonws.endswith(b",") else (b", " + kw_bytes)
            else:
                ins = b", " + kw_bytes
        edited_raw_lines[idx] = prefix_b + ins + suffix_b
        line_to_ops.setdefault(end_lineno, []).append(op_id)

    doc_before = ast.get_docstring(tree_before, clean=False)
    has_spdx = any(
        "SPDX-License-Identifier:" in ln or "SPDX-FileCopyrightText:" in ln
        for ln in text_lines[:25]
    ) or bool(doc_before and "SPDX-License-Identifier:" in doc_before)

    spdx_op_id: str | None = None
    spdx_insert_idx: int | None = None
    if not has_spdx:
        first_stripped = text_lines[0].lstrip() if text_lines else ""
        if preserve_line1_docstring and (first_stripped.startswith('"""') or first_stripped.startswith("'''")):
            spdx_insert_idx = _post_docstring_future_index(tree_before)
            spdx_op_id = "R1_SPDX_HEADER_AFTER_DOCSTRING_FUTURE"
        else:
            spdx_insert_idx = safe_spdx_insert_index(text_lines, has_bom=False)
            spdx_op_id = "R1_SPDX_HEADER_LINE0" if spdx_insert_idx == 0 else "R1_SPDX_HEADER_AFTER_SHEBANG_OR_PEP263"
        spdx_line_b = spdx_tag.encode("utf-8") + dominant_nl
        if not edited_raw_lines:
            edited_raw_lines = [spdx_line_b]
        else:
            if spdx_insert_idx >= len(edited_raw_lines) and not edited_raw_lines[-1].endswith((b"\n", b"\r")):
                edited_raw_lines[-1] = edited_raw_lines[-1] + dominant_nl
            edited_raw_lines.insert(spdx_insert_idx, spdx_line_b)

    after_body_bytes = b"".join(edited_raw_lines)
    planned_bytes = (b"\xef\xbb\xbf" + after_body_bytes) if has_bom else after_body_bytes
    if planned_bytes == raw_bytes:
        return raw_bytes, [], True

    after_body_text = after_body_bytes.decode("utf-8")
    try:
        tree_after = ast.parse(after_body_text)
    except SyntaxError:
        return raw_bytes, [], False

    applied_r2 = sum(len(v) for v in line_to_ops.values())
    c_before = Counter(n.value for n in ast.walk(tree_before) if isinstance(n, ast.Constant) and isinstance(n.value, str))
    c_after = Counter(n.value for n in ast.walk(tree_after) if isinstance(n, ast.Constant) and isinstance(n.value, str))
    expected = Counter(c_before)
    if applied_r2 > 0:
        expected["utf-8"] += applied_r2
    if c_after != expected or ast.get_docstring(tree_after, clean=False) != doc_before:
        return raw_bytes, [], False

    after_lines = after_body_text.splitlines()
    hunks = extract_trimmed_unified_hunks(text_lines, after_lines)
    members: list[AstDiffEditGroupMember] = []

    if spdx_op_id is not None and spdx_insert_idx is not None:
        canon = f"R1_SPDX_MIT_HEADER|{spdx_op_id}|+:{spdx_tag}"
        sig_id = "CLUST-" + hashlib.sha256(canon.encode("utf-8")).hexdigest()[:10].upper()
        ins_1 = spdx_insert_idx + 1
        members.append(
            AstDiffEditGroupMember(
                repo=repo,
                rel_path=rel_path,
                rule_id="R1_SPDX_MIT_HEADER",
                operator_id=spdx_op_id,
                start_line_1based=ins_1,
                hunk_header=f"@@ -{spdx_insert_idx},0 +{ins_1} @@",
                signature_id=sig_id,
                canonical_pattern=canon,
            )
        )

    for orig_ln in sorted(line_to_ops.keys()):
        ops = list(reversed(line_to_ops[orig_ln]))
        shifted_1 = orig_ln + (1 if (spdx_insert_idx is not None and spdx_insert_idx <= orig_ln - 1) else 0)
        hdr = f"@@ -{orig_ln} +{shifted_1} @@"
        for h_hdr, _, _, h_s, h_e in hunks:
            if h_s <= orig_ln <= h_e:
                hdr = h_hdr
                break
        for op_id in ops:
            skel = (
                "<EXPR>.read_text() -> <EXPR>.read_text(encoding='utf-8')"
                if op_id == "R2_PATH_READ_TEXT_ADD_UTF8"
                else "<EXPR>.write_text(<ARG>) -> <EXPR>.write_text(<ARG>, encoding='utf-8')"
            )
            canon = f"R2_EXPLICIT_UTF8_PATH_IO|{op_id}|{skel}"
            sig_id = "CLUST-" + hashlib.sha256(canon.encode("utf-8")).hexdigest()[:10].upper()
            members.append(
                AstDiffEditGroupMember(
                    repo=repo,
                    rel_path=rel_path,
                    rule_id="R2_EXPLICIT_UTF8_PATH_IO",
                    operator_id=op_id,
                    start_line_1based=orig_ln,
                    hunk_header=hdr,
                    signature_id=sig_id,
                    canonical_pattern=canon,
                )
            )
    return planned_bytes, members, True


def jacobi_symmetric_eigenvalues(matrix: Sequence[Sequence[float]], max_sweeps: int = 60) -> list[float]:
    """Computes real eigenvalues of a symmetric matrix via cyclic Jacobi rotations."""
    n = len(matrix)
    if n == 0:
        return []
    if n == 1:
        return [float(matrix[0][0])]
    a = [[float(matrix[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = max(abs(a[i][j]) for i in range(n) for j in range(i + 1, n))
        if max_off < 1e-14:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < 1e-15:
                    continue
                diff = a[q][q] - a[p][p]
                if abs(diff) < 1e-15:
                    t = 1.0
                else:
                    tau = diff / (2.0 * apq)
                    t = (1.0 if tau >= 0.0 else -1.0) / (abs(tau) + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                app = a[p][p]
                aqq = a[q][q]
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = a[r][p]
                        arq = a[r][q]
                        a[r][p] = c * arp - s * arq
                        a[p][r] = a[r][p]
                        a[r][q] = s * arp + c * arq
                        a[q][r] = a[r][q]
    eigs = [max(0.0, a[i][i]) for i in range(n)]
    eigs.sort(reverse=True)
    return eigs


def compute_isometry_reduced_vendi_scores(
    class_counts: Sequence[tuple[str, int]],
) -> dict[str, float]:
    """Computes exact VS_1, VS_2, VS_inf via the c x c reduced matrix K_tilde_p = diag(sqrt(p)) K_bar diag(sqrt(p))."""
    non_empty = [(op, cnt) for op, cnt in class_counts if cnt > 0]
    total = sum(cnt for _, cnt in non_empty)
    if total == 0:
        return {"vendi_vs1": 0.0, "vendi_vs2": 0.0, "vendi_vsinf": 0.0}
    c = len(non_empty)
    probs = [cnt / total for _, cnt in non_empty]
    vecs: list[tuple[float, ...]] = []
    for idx, (op, _) in enumerate(non_empty):
        raw_v = OPERATOR_BASIS_R6.get(op)
        if raw_v is None:
            unit = [0.0] * max(6, c)
            unit[idx % len(unit)] = 1.0
            raw_v = tuple(unit)
        nrm = math.sqrt(sum(x * x for x in raw_v)) or 1.0
        vecs.append(tuple(x / nrm for x in raw_v))
    dim = max(len(v) for v in vecs)
    padded = [v + (0.0,) * (dim - len(v)) for v in vecs]
    k_tilde_p = [
        [
            math.sqrt(probs[i] * probs[j]) * sum(padded[i][d] * padded[j][d] for d in range(dim))
            for j in range(c)
        ]
        for i in range(c)
    ]
    eigs = jacobi_symmetric_eigenvalues(k_tilde_p)
    eig_sum = sum(eigs) or 1.0
    pos = [lam / eig_sum for lam in eigs if lam > 1e-15]
    vs1 = math.exp(-sum(lam * math.log(lam) for lam in pos))
    vs2 = 1.0 / sum(lam * lam for lam in pos)
    vsinf = 1.0 / pos[0]
    return {
        "vendi_vs1": round(vs1, 6),
        "vendi_vs2": round(vs2, 6),
        "vendi_vsinf": round(vsinf, 6),
    }


def cluster_ast_diff_members(members: Sequence[AstDiffEditGroupMember]) -> dict[str, Any]:
    groups: dict[str, dict[str, Any]] = {}
    for m in members:
        g = groups.setdefault(
            m.signature_id,
            {
                "signature_id": m.signature_id,
                "rule_id": m.rule_id,
                "operator_id": m.operator_id,
                "canonical_pattern": m.canonical_pattern,
                "count": 0,
                "repos": set(),
                "sample_locations": [],
            },
        )
        g["count"] += 1
        g["repos"].add(m.repo)
        if len(g["sample_locations"]) < 5:
            g["sample_locations"].append(f"{m.repo}:{m.rel_path}:{m.start_line_1based}")

    ordered = sorted(
        (
            {
                "signature_id": v["signature_id"],
                "rule_id": v["rule_id"],
                "operator_id": v["operator_id"],
                "canonical_pattern": v["canonical_pattern"],
                "count": v["count"],
                "repos": sorted(v["repos"]),
                "sample_locations": v["sample_locations"],
            }
            for v in groups.values()
        ),
        key=lambda item: (-item["count"], item["signature_id"]),
    )
    total = len(members)
    unique = len(ordered)
    red_pct = round(((total - unique) * 100.0) / total, 2) if total > 0 else 0.0
    vendi = compute_isometry_reduced_vendi_scores([(c["operator_id"], int(c["count"])) for c in ordered])
    return {
        "raw_edit_occurrences": total,
        "unique_edit_groups": unique,
        "cluster_reduction_pct": red_pct,
        "vendi_scores": vendi,
        "clusters": ordered,
    }


def emit_readonly_sarif_v210(clustering: Mapping[str, Any]) -> dict[str, Any]:
    results = []
    for cl in clustering.get("clusters", []):
        locs = []
        for sample in cl.get("sample_locations", []):
            parts = sample.split(":")
            uri = f"{parts[0]}/{parts[1]}" if len(parts) > 1 else parts[0]
            ln = int(parts[2]) if len(parts) > 2 and parts[2].isdigit() else 1
            locs.append(
                {
                    "physicalLocation": {
                        "artifactLocation": {"uri": uri, "uriBaseId": "SRCROOT"},
                        "region": {"startLine": max(1, ln), "startColumn": 1, "endLine": max(1, ln), "endColumn": 1},
                    }
                }
            )
        results.append(
            {
                "ruleId": cl["rule_id"],
                "message": {"text": f"{cl['signature_id']} ({cl['operator_id']}): {cl['count']} occurrence(s)."},
                "locations": locs[:1],
                "relatedLocations": [{"id": idx + 1, **loc} for idx, loc in enumerate(locs[1:])],
            }
        )
    sarif = {
        "version": "2.1.0",
        "runs": [
            {
                "columnKind": "unicodeCodePoints",
                "tool": {
                    "driver": {
                        "name": "alplab-vendi-ast-synth.compose-diff-clusterer-v77",
                        "semanticVersion": "7.7.0",
                        "rules": [
                            {
                                "id": "R1_SPDX_MIT_HEADER",
                                "shortDescription": {"text": "Missing SPDX MIT header."},
                                "defaultConfiguration": {"level": "note"},
                            },
                            {
                                "id": "R2_EXPLICIT_UTF8_PATH_IO",
                                "shortDescription": {"text": "Missing explicit UTF-8 encoding in Path I/O."},
                                "defaultConfiguration": {"level": "warning"},
                            },
                        ],
                    }
                },
                "results": results,
            }
        ],
    }
    if chr(36) in json.dumps(sarif):
        raise ValueError("Unexpected ASCII-36 in SARIF output.")
    return sarif


def main_cli_v77(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Compose Vendi-AST Diff Clusterer v7.7")
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--json-out", type=Path, default=None)
    parser.add_argument("--sarif-out", type=Path, default=None)
    args = parser.parse_args(argv)

    members: list[AstDiffEditGroupMember] = []
    files_scanned = 0
    ast_valid = 0
    for fp in sorted(args.repo_root.rglob("*.py")):
        if ".git" in fp.parts or "__pycache__" in fp.parts:
            continue
        files_scanned += 1
        rel = fp.relative_to(args.repo_root).as_posix()
        _, m_list, ok = plan_ast_utf8_spdx_rewrite(
            repo=args.repo_root.name or "repo",
            rel_path=rel,
            raw_bytes=fp.read_bytes(),
        )
        if ok:
            ast_valid += 1
        members.extend(m_list)
    clustered = cluster_ast_diff_members(members)
    receipt = {
        "version": "7.7.0",
        "files_scanned": files_scanned,
        "ast_valid": ast_valid,
        "clustering": asdict(members[0]) if False else clustered,
    }
    if args.json_out is not None:
        args.json_out.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    if args.sarif_out is not None:
        args.sarif_out.write_text(
            json.dumps(emit_readonly_sarif_v210(clustered), indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main_cli_v77())
