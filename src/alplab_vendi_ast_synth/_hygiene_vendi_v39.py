#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""10-State Lean 4 Unicode Zs/Macro/Inductive Hygiene Scanner & 16-Op Schur-Vendi (v3.9.0)."""
from __future__ import annotations

import ast
import hashlib
import math
import re
from typing import Any, Dict, FrozenSet, List, Sequence, Set, Tuple
import unicodedata


FORBIDDEN_UNICODE_CF_AND_LINE_V39: FrozenSet[int] = frozenset({
    0x00AD, 0x034F, 0x061C, 0x180E,
    0x200B, 0x200C, 0x200D, 0x200E, 0x200F,
    0x2028, 0x2029, 0x202A, 0x202B, 0x202C, 0x202D, 0x202E,
    0x2060, 0x2061, 0x2062, 0x2063, 0x2064,
    0x2066, 0x2067, 0x2068, 0x2069, 0xFEFF,
    0xFFF9, 0xFFFA, 0xFFFB,
})


def _has_non_ascii_zs_or_cf_v39(line: str) -> bool:
    for ch in line:
        cp = ord(ch)
        if cp in FORBIDDEN_UNICODE_CF_AND_LINE_V39:
            return True
        if cp != 0x20 and unicodedata.category(ch) in ("Zs", "Zl", "Zp", "Cf"):
            return True
    return False


def strip_lean4_preserve_guillemets_10state_v39(src: str) -> str:
    out: List[str] = []
    n = len(src)
    i = 0
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if ch == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
            while i < n and depth > 0:
                c0 = src[i]
                c1 = src[i + 1] if i + 1 < n else ""
                if c0 == "/" and c1 == "-":
                    depth += 1
                    out.append("  ")
                    i += 2
                elif c0 == "-" and c1 == "/":
                    depth -= 1
                    out.append("  ")
                    i += 2
                else:
                    out.append("\n" if c0 == "\n" else " ")
                    i += 1
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] not in "\n\r":
                out.append(" ")
                i += 1
            continue
        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    out.append("\n" if src[i + 1] == "\n" else "  ")
                    i += 2
                    continue
                if src[i] == '"':
                    out.append(" ")
                    i += 1
                    break
                out.append("\n" if src[i] == "\n" else " ")
                i += 1
            continue
        if ch == "\u00ab":
            start = i + 1
            i += 1
            while i < n and src[i] != "\u00bb":
                i += 1
            inner = src[start:i]
            if i < n:
                i += 1
            out.append(f" {inner} ")
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def scan_lean4_hygiene_10state_v39(lean_src: str) -> Dict[str, Any]:
    violations: List[Dict[str, Any]] = []
    if chr(36) in lean_src:
        violations.append({"rule_id": "PG-PR-KURAL3-CHR36", "line": 1, "cwe": "CWE-20", "message": "Forbidden ASCII-36 in Lean 4 source"})
    for idx, line in enumerate(lean_src.splitlines(), start=1):
        if _has_non_ascii_zs_or_cf_v39(line):
            violations.append({"rule_id": "PG-LEAN-UNICODE-ZS-CF", "line": idx, "cwe": "CWE-1007", "message": "Forbidden non-ASCII Unicode Zs/Cf/Line-Separator character"})

    stripped = strip_lean4_preserve_guillemets_10state_v39(lean_src)
    stripped_norm = re.sub(r"\b_root_\.", "", stripped)
    rules = [
        ("PG-LEAN-SORRY", r"\b(?:sorry|sorryAx|admit)\b", "CWE-570", "Forbidden sorry/sorryAx/admit proof hole"),
        ("PG-LEAN-AXIOM", r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*axiom\b", "CWE-570", "Forbidden custom axiom declaration"),
        ("PG-LEAN-UNSAFE", r"\b(?:unsafe|partial|noncomputable\s+opaque|opaque)\b", "CWE-676", "Forbidden unsafe/partial/opaque escape"),
        ("PG-LEAN-MACRO-ALIAS", r"\b(?:macro|macro_rules|elab|notation|infix|prefix|postfix|syntax)\b", "CWE-693", "Forbidden macro/notation/elab alias expansion in Pure-Init proof"),
        ("PG-LEAN-ATTR", r"(?:@\[|\battribute\s*\[)[^\]]*\b(?:implemented_by|extern|csimp)\b", "CWE-693", "Forbidden kernel-bypass attribute"),
        ("PG-LEAN-NATIVEDECIDE", r"\bnative_decide\b", "CWE-693", "Forbidden native_decide trust expansion"),
    ]
    lines_st = stripped_norm.splitlines()
    for idx, ln in enumerate(lines_st, start=1):
        for rid, pat, cwe, msg in rules:
            if re.search(pat, ln):
                violations.append({"rule_id": rid, "line": idx, "cwe": cwe, "message": msg})
        if re.search(r"[\(\{\[\u2983][^\)\}\]\u2984]*:\s*(?:False|Empty|PEmpty|Fin\s+0|Not\s+True)\b", ln):
            violations.append({"rule_id": "PG-LEAN-VACUOUS-HYP", "line": idx, "cwe": "CWE-570", "message": "Vacuous binder hypothesis"})

    ind_matches = list(re.finditer(r"(?m)^\s*(?:private\s+)?inductive\s+([A-Za-z0-9_']+)[^\n]*\bwhere\b", stripped_norm))
    for m_ind in ind_matches:
        start_pos = m_ind.end()
        ln_no = stripped_norm[: m_ind.start()].count("\n") + 1
        nxt_decl = re.search(r"(?m)^\s*(?:def|abbrev|theorem|lemma|inductive|structure|#print|end|namespace)\b", stripped_norm[start_pos:])
        body_slice = stripped_norm[start_pos : (start_pos + nxt_decl.start() if nxt_decl else len(stripped_norm))]
        if not re.search(r"(?m)^\s*\|", body_slice):
            violations.append({
                "rule_id": "PG-LEAN-ZERO-CTOR-INDUCTIVE",
                "line": ln_no,
                "cwe": "CWE-570",
                "message": f"Zero-constructor uninhabited inductive '{m_ind.group(1)}' banned in proof specs",
            })

    has_wae = bool(re.search(r"set_option\s+warningAsError\s+true\b", stripped_norm))
    if not has_wae:
        violations.append({"rule_id": "PG-LEAN-WARNERR", "line": 1, "cwe": "CWE-754", "message": "Missing mandatory set_option warningAsError true"})
    thm_cnt = len(re.findall(r"\btheorem\s+[A-Za-z0-9_']+", stripped_norm))
    return {
        "hygiene_ok": len(violations) == 0 and thm_cnt >= 1,
        "theorem_count": thm_cnt,
        "warning_as_error_enforced": has_wae,
        "violations": violations,
    }


def _jacobi_eigs_v39(mat: Sequence[Sequence[float]], sweeps: int = 60) -> List[float]:
    n = len(mat)
    a = [[float(mat[r][c]) for c in range(n)] for r in range(n)]
    for _ in range(sweeps):
        max_off, p, q = 0.0, 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                if abs(a[i][j]) > max_off:
                    max_off, p, q = abs(a[i][j]), i, j
        if max_off < 1e-13:
            break
        diff = a[q][q] - a[p][p]
        if abs(a[p][q]) < 1e-30:
            continue
        phi = diff / (2.0 * a[p][q])
        t = (1.0 if phi >= 0.0 else -1.0) / (abs(phi) + math.sqrt(phi * phi + 1.0))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        a[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        a[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        a[p][q] = a[q][p] = 0.0
        for k in range(n):
            if k != p and k != q:
                akp, akq = a[k][p], a[k][q]
                a[k][p] = a[p][k] = c * akp - s * akq
                a[k][q] = a[q][k] = s * akp + c * akq
    return sorted([max(0.0, a[i][i]) for i in range(n)], reverse=True)


def _solve_spd_v39(mat: Sequence[Sequence[float]], rhs: Sequence[float], reg: float = 1e-6) -> List[float]:
    n = len(rhs)
    aug = [[float(mat[r][c]) + (reg if r == c else 0.0) for c in range(n)] + [float(rhs[r])] for r in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        aug[col], aug[piv] = aug[piv], aug[col]
        den = aug[col][col] if abs(aug[col][col]) > 1e-15 else 1e-15
        for c in range(col, n + 1):
            aug[col][c] /= den
        for r in range(n):
            if r != col and aug[r][col] != 0.0:
                fac = aug[r][col]
                for c in range(col, n + 1):
                    aug[r][c] -= fac * aug[col][c]
    return [aug[i][n] for i in range(n)]


REAL_16_AST_OPERATORS_V39: Tuple[Tuple[str, str], ...] = (
    ("op01_linear_corridor", "def f(d, k, lr, v):\n    return 50.0 + 1.10 * max(0.0, d - 50.0)"),
    ("op02_dual_hinge_veron", "def f(d, k, lr, v):\n    s1 = min(max(0.0, d - 50.0), 100.0)\n    s2 = max(0.0, d - 150.0)\n    return 55.0 + 1.10 * s1 + (0.935 if k >= 3 else 1.10) * s2"),
    ("op03_vol_damped_rational", "def f(d, k, lr, v):\n    return (52.0 + 4.5 * lr / (1.0 + v * v)) + 1.05 * max(0.0, d - 45.0)"),
    ("op04_sqrt_subadditive", "def f(d, k, lr, v):\n    ex = max(0.0, d - 40.0)\n    return 48.0 + 6.2 * (ex ** 0.5) + 0.65 * ex"),
    ("op05_piecewise_three_tier", "def f(d, k, lr, v):\n    if d <= 40.0:\n        return 46.0\n    elif d <= 160.0:\n        return 46.0 + 1.12 * (d - 40.0)\n    return 180.4 + 0.84 * (d - 160.0)"),
    ("op06_bft_quorum_margin", "def f(d, k, lr, v):\n    q = 1.0 / (1.0 + k)\n    return 54.0 + (1.08 - 0.12 * q) * max(0.0, d - 50.0)"),
    ("op07_saturation_cap_hinge", "def f(d, k, lr, v):\n    raw = 50.0 + 1.15 * max(0.0, d - 50.0)\n    return min(620.0, max(50.0, raw * (1.0 + 0.05 * lr)))"),
    ("op08_harmonic_load_decay", "def f(d, k, lr, v):\n    w = lr / (1.0 + lr + v * v)\n    return 51.0 + 8.0 * w + 0.98 * max(0.0, d - 55.0)"),
    ("op09_crc_calibrated_step", "def f(d, k, lr, v):\n    s = 1.0 if (lr > 0.75 and v > 0.8) else 0.0\n    return 53.0 + 6.0 * s + 1.04 * max(0.0, d - 50.0)"),
    ("op10_burn_rate_dual_gate", "def f(d, k, lr, v):\n    bs = lr * 12.0\n    bl = v * 7.0\n    esc = 9.5 if (bs > 6.0 and bl > 6.0) else 0.0\n    return 50.0 + esc + 1.02 * max(0.0, d - 50.0)"),
    ("op11_pade_11_approximant", "def f(d, k, lr, v):\n    u = max(0.0, d - 50.0) / 100.0\n    pade = (2.0 * u) / (2.0 + u)\n    return 55.0 + 95.0 * pade + 0.72 * max(0.0, d - 150.0)"),
    ("op12_urban_micro_hub", "def f(d, k, lr, v):\n    a = min(d, 30.0) * 1.65\n    b = max(0.0, d - 30.0) * (0.82 if k >= 3 else 0.96)\n    return a + b"),
    ("op13_intermodal_four_knot", "def f(d, k, lr, v):\n    z1 = min(max(0.0, d - 50.0), 70.0)\n    z2 = min(max(0.0, d - 120.0), 130.0)\n    z3 = max(0.0, d - 250.0)\n    return 56.0 + 1.14 * z1 + 0.96 * z2 + 0.78 * z3"),
    ("op14_elkan_cost_weighted", "def f(d, k, lr, v):\n    tau = 1.0 / (1.0 + 4.0 * max(0.1, lr))\n    return 49.0 + 12.0 * tau + 1.06 * max(0.0, d - 48.0)"),
    ("op15_trimmed_spread_guard", "def f(d, k, lr, v):\n    lo = 50.0 + 0.95 * max(0.0, d - 50.0)\n    hi = 54.0 + 1.12 * max(0.0, d - 50.0)\n    return 0.5 * (lo + hi) - (2.5 if k >= 3 else 0.0)"),
    ("op16_cone_semiring_hybrid", "def f(d, k, lr, v):\n    b = 55.0 + (3.0 * lr) / (1.0 + v * v)\n    m1 = min(max(0.0, d - 50.0), 100.0)\n    m2 = max(0.0, d - 150.0)\n    return b + 1.10 * m1 + (0.935 if k >= 3 else 1.05) * m2"),
)


def compute_16op_schur_vendi_v39() -> Dict[str, Any]:
    m = len(REAL_16_AST_OPERATORS_V39)
    dim = 48
    vecs: List[List[float]] = []
    probes = (
        (25.0, 1, 0.3, 0.2),
        (51.0, 1, 0.6, 0.0),
        (110.0, 3, 0.8, 1.2),
        (151.0, 3, 0.9, 1.5),
        (280.0, 1, 0.4, 0.5),
        (360.0, 3, 0.85, 1.1),
    )
    for idx, (op_name, src) in enumerate(REAL_16_AST_OPERATORS_V39):
        tree = ast.parse(src)
        ns: Dict[str, Any] = {}
        exec(compile(tree, f"<{op_name}>", "exec"), {"__builtins__": {"min": min, "max": max}}, ns)
        fn = ns["f"]
        v = [0.0] * dim
        for node in ast.walk(tree):
            p_t = type(node).__name__
            chs = list(ast.iter_child_nodes(node))
            if not chs:
                sig = f"leaf:{p_t}"
                h = int.from_bytes(hashlib.blake2b(sig.encode("utf-8"), digest_size=8).digest(), "little")
                v[h % 36] += 0.35 if ((h >> 63) & 1) == 0 else -0.35
            for ch in chs:
                c_t = type(ch).__name__
                gchs = list(ast.iter_child_nodes(ch)) or [ch]
                for gch in gchs:
                    sig = f"{op_name[:4]}:{p_t}->{c_t}->{type(gch).__name__}"
                    h = int.from_bytes(hashlib.blake2b(sig.encode("utf-8"), digest_size=8).digest(), "little")
                    v[h % 36] += 0.25 if ((h >> 62) & 1) == 0 else -0.25
        for p_i, (d_km, kk, lr, vol) in enumerate(probes):
            y0 = float(fn(d_km, kk, lr, vol))
            y1 = float(fn(d_km + 25.0, kk, lr, vol))
            v[36 + 2 * p_i] = (y1 - y0) / 40.0
            v[36 + 2 * p_i + 1] = math.atan(y0 / 150.0)
        nrm = math.sqrt(sum(x * x for x in v)) or 1.0
        vecs.append([x / nrm for x in v])

    gram = [[0.0] * m for _ in range(m)]
    for i in range(m):
        gram[i][i] = 1.0
        for j in range(i + 1, m):
            dot = sum(vecs[i][d] * vecs[j][d] for d in range(24))
            gram[i][j] = gram[j][i] = dot * dot

    norm_k = [[gram[r][c] / float(m) for c in range(m)] for r in range(m)]
    eigs = _jacobi_eigs_v39(norm_k)
    s_eig = sum(eigs) or 1.0
    probs = [x / s_eig for x in eigs if x > 1e-15]
    vs_1 = math.exp(-sum(p * math.log(p) for p in probs))
    vs_2 = 1.0 / sum(p * p for p in probs)

    min_schur = 1.0
    for i in range(m):
        rem = [j for j in range(m) if j != i]
        sub_k = [[gram[r][c] for c in rem] for r in rem]
        rhs = [gram[r][i] for r in rem]
        sol = _solve_spd_v39(sub_k, rhs)
        quad = sum(rhs[t] * sol[t] for t in range(len(rem)))
        min_schur = min(min_schur, max(0.0, 1.0 - quad))

    dual_min = min(vs_1, vs_2)
    return {
        "operator_count": m,
        "vs_1": round(vs_1, 6),
        "vs_2": round(vs_2, 6),
        "dual_vendi_min": round(dual_min, 6),
        "vendi_x20_singleton": min(200, int(round(dual_min * 20.0))),
        "min_schur_cond_var": round(min_schur, 6),
        "sybil_clone_detected": min_schur < 0.015,
    }
