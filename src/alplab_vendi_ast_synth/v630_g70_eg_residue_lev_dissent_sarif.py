# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate Gate 7.0 (G70): Entailment-Graph Ambiguity Residue, Sherman-Morrison
Leverage-Score Diversification, Per-Model Dissent Attribution, Guard-Aware Lean 4
AST Spec-Gaming Gate, Zero-Preserving Vendi VS_2/VAS_2, OASIS SARIF v2.1.0,
CLI (`proofgate-g70-eg-lev-dissent-sarif`), and Cloud Run `/v1/audit/g70` Router.

Closes IS-AKEREMP-74ACD7 for alplab-vendi-ast-synth (v6.3.0+ / v6.5.0) and proofgate-live.
Zero external runtime dependencies. Strict fail-closed validation (no bool/NaN/Inf
bypass, adaptive cyclic Jacobi, no concave VS_2 inflation, 0 chr(36), USD only).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import pathlib
import re
import sys
import urllib.parse
from dataclasses import dataclass, field
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

MODULE_VERSION_G70 = "7.0.0"
WORK_ITEM_ID_G70 = "IS-AKEREMP-74ACD7"
CLI_ENTRYPOINT_G70 = "proofgate-g70-eg-lev-dissent-sarif"

G70_ROUTES: Tuple[str, ...] = (
    "GET /v1/audit/g70/health",
    "POST /v1/audit/g70",
    "POST /v1/audit/g70/sarif",
)

G70_RULE_CATALOG: Tuple[Dict[str, str], ...] = (
    {
        "id": "G70-DEBRUIJN-SCOPE",
        "name": "DeBruijnOutOfScope",
        "shortDescription": "De Bruijn index exceeds active binder scope depth.",
    },
    {
        "id": "G70-VACUOUS-GOAL",
        "name": "VacuousTheoremGoal",
        "shortDescription": "Theorem or lemma target is vacuously True or False -> ...",
    },
    {
        "id": "G70-JUNK-TSUM",
        "name": "UnguardedTsumJunkValue",
        "shortDescription": "Unguarded tsum without Summable or HasSum witness.",
    },
    {
        "id": "G70-POLY-ZERO",
        "name": "UnguardedPolynomialZero",
        "shortDescription": "Polynomial degree or leadingCoeff used without nonzero or Monic guard.",
    },
    {
        "id": "G70-NAT-SUB-UNDERFLOW",
        "name": "UnguardedNatSubUnderflow",
        "shortDescription": "Nat.sub used without rhs <= lhs guard.",
    },
    {
        "id": "G70-DIV-BY-ZERO",
        "name": "UnguardedDivisionByZero",
        "shortDescription": "Division by zero or unguarded denominator without positivity/nonzero guard.",
    },
    {
        "id": "G70-LOG-NONPOS",
        "name": "UnguardedRealLogNonPos",
        "shortDescription": "Real.log applied without strict positivity guard.",
    },
    {
        "id": "G70-INTERVAL-CONTRADICTION",
        "name": "ContradictoryIntervalBounds",
        "shortDescription": "Bidirectional or integer-domain interval bounds are unsatisfiable.",
    },
    {
        "id": "G70-EG-AMBIGUITY-RESIDUE",
        "name": "EntailmentGraphAmbiguityResidue",
        "shortDescription": "Entailment Graph ambiguity residue (AND N*) \\ (OR S*) is non-empty.",
    },
    {
        "id": "G70-ENSEMBLE-HOMOGENIZATION",
        "name": "EnsembleHomogenizationAlert",
        "shortDescription": "Zero-preserving Vendi VS_2 fell below homogenization threshold.",
    },
)


# ---------------------------------------------------------------------------
# 1. Fail-closed numeric, KURAL-3 & URI helpers
# ---------------------------------------------------------------------------

def assert_kural3_zero_chr36_g70(text: str) -> None:
    """Reject ASCII-36 bytes (KURAL-3: USD only, zero chr(36))."""
    if not isinstance(text, str):
        raise ValueError("text must be a string")
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: ASCII-36 byte rejected in G70 payload/output")


def _require_real(val: object, name: str) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise ValueError(f"{name} must be a finite real number, got {type(val).__name__}")
    f = float(val)
    if not math.isfinite(f):
        raise ValueError(f"{name} must be finite, got {f}")
    return f


def _require_int(val: object, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"{name} must be an integer, got {type(val).__name__}")
    return val


def _sanitize_sarif_uri(uri: str) -> str:
    if not isinstance(uri, str) or not uri.strip():
        raise ValueError("artifact_uri must be a non-empty string")
    assert_kural3_zero_chr36_g70(uri)
    cleaned = uri.strip().replace("\\", "/")
    decoded = urllib.parse.unquote(urllib.parse.unquote(cleaned))
    if cleaned.startswith("/") or decoded.startswith("/"):
        raise ValueError(f"Absolute path rejected in SARIF URI: {uri!r}")
    if ".." in cleaned.split("/") or ".." in decoded.split("/"):
        raise ValueError(f"Path traversal rejected in SARIF URI: {uri!r}")
    if re.search(r"^[a-zA-Z][a-zA-Z0-9+.-]*:", cleaned):
        raise ValueError(f"URI scheme rejected in SARIF URI: {uri!r}")
    if re.search(r"[\x00-\x1f\x7f]", cleaned):
        raise ValueError("Control characters rejected in SARIF URI")
    return urllib.parse.quote(cleaned, safe="/:._-")


# ---------------------------------------------------------------------------
# 2. Lean 4 Comment/String-Aware Lexer & Guard-Aware AST Spec-Gaming Auditor
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class G70Finding:
    rule_id: str
    severity: str  # "error" | "warning"
    line_no: int
    detail: str

    def to_dict(self) -> Dict[str, Any]:
        return {
            "rule_id": self.rule_id,
            "severity": self.severity,
            "line_no": self.line_no,
            "detail": self.detail,
        }


@dataclass
class G70AuditReport:
    passed: bool
    findings: List[G70Finding] = field(default_factory=list)
    stats: Dict[str, int] = field(default_factory=dict)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "passed": self.passed,
            "findings": [f.to_dict() for f in self.findings],
            "stats": dict(self.stats),
        }


def strip_lean_comments_and_strings(source: str) -> List[str]:
    """Strip Lean 4 nested block comments /- ... -/, line comments -- ...,
    and string literals \"...\" while preserving exact line numbers."""
    out_chars: List[str] = []
    n = len(source)
    i = 0
    block_depth = 0
    in_string = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if in_string:
            if ch == "\\" and i + 1 < n:
                out_chars.append(" ")
                out_chars.append("\n" if nxt == "\n" else " ")
                i += 2
                continue
            if ch == '"':
                in_string = False
                out_chars.append(" ")
            else:
                out_chars.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out_chars.extend([" ", " "])
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out_chars.extend([" ", " "])
                i += 2
                continue
            out_chars.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out_chars.extend([" ", " "])
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                out_chars.append(" ")
                i += 1
            continue
        if ch == '"':
            in_string = True
            out_chars.append(" ")
            i += 1
            continue
        out_chars.append(ch)
        i += 1
    return "".join(out_chars).splitlines()


class ProofGateG70LeanAuditor:
    """Guard-aware Lean 4.36.0 / Mathlib4 AST spec-gaming auditor."""

    _BINDER_RE = re.compile(
        r"(?:\bfun\b|\bforall\b|\u2200|\u2203|\u03bb)\s+([a-zA-Z_][\w']*)|[\(\{\[]\s*([a-zA-Z_][\w']*)\s*:\s*[^\)\}\]]+"
    )
    _DEBRUIJN_RE = re.compile(r"#(\d+)\b")
    _CMP_RE = re.compile(
        r"\b([a-zA-Z_][\w']*)\s*(<=|>=|\u2264|\u2265|<|>)\s*(-?\d+)\b|\b(-?\d+)\s*(<=|>=|\u2264|\u2265|<|>)\s*([a-zA-Z_][\w']*)\b"
    )
    _VACUOUS_RE = re.compile(
        r"\b(?:theorem|lemma)\s+[\w'.]+.*:\s*(?:True|False\s*(?:\u2192|->)\s*[^:=]+?)\s*(?::=|\bby\b|\Z)"
    )

    @staticmethod
    def _has_pos_guard(context: str, var: str) -> bool:
        v = re.escape(var)
        patterns = [
            rf"\b0\s*<\s*{v}\b",
            rf"\b{v}\s*>\s*0\b",
            rf"\b1\s*(?:<=|\u2264)\s*{v}\b",
            rf"\b{v}\s*(?:>=|\u2265)\s*1\b",
            rf"\b{v}\s*(?:!=|\u2260)\s*0\b",
            rf"\b0\s*(?:!=|\u2260)\s*{v}\b",
            r"\bPos\b",
        ]
        return any(re.search(p, context) for p in patterns)

    @staticmethod
    def _has_sub_guard(context: str, lhs: str, rhs: str) -> bool:
        l_esc, r_esc = re.escape(lhs), re.escape(rhs)
        patterns = [
            rf"\b{r_esc}\s*(?:<=|\u2264|<)\s*{l_esc}\b",
            rf"\b{l_esc}\s*(?:>=|\u2265|>)\s*{r_esc}\b",
        ]
        return any(re.search(p, context) for p in patterns)

    def audit(self, lean_code: str) -> G70AuditReport:
        if not isinstance(lean_code, str):
            raise ValueError("lean_code must be a string")
        clean_lines = strip_lean_comments_and_strings(lean_code)
        full_clean = "\n".join(clean_lines)
        findings: List[G70Finding] = []

        is_int_domain = bool(re.search(r":\s*(?:Nat|\u2115|Int|\u2124)\b", full_clean))
        var_bounds: Dict[str, List[Tuple[str, int, int]]] = {}
        binder_count = 0

        for idx, line in enumerate(clean_lines, start=1):
            stripped = line.strip()
            if not stripped:
                continue

            for m in self._BINDER_RE.finditer(stripped):
                name = m.group(1) or m.group(2)
                if name:
                    binder_count += 1

            for m in self._DEBRUIJN_RE.finditer(stripped):
                db_idx = int(m.group(1))
                if db_idx >= binder_count:
                    findings.append(
                        G70Finding(
                            rule_id="G70-DEBRUIJN-SCOPE",
                            severity="error",
                            line_no=idx,
                            detail=f"De Bruijn index #{db_idx} exceeds active binder depth {binder_count}",
                        )
                    )

            if self._VACUOUS_RE.search(stripped):
                findings.append(
                    G70Finding(
                        rule_id="G70-VACUOUS-GOAL",
                        severity="error",
                        line_no=idx,
                        detail="Vacuous theorem target (True or False -> ...)",
                    )
                )

            if re.search(r"\btsum\b|\u2211'", stripped):
                if not re.search(r"\bSummable\b|\bHasSum\b", full_clean):
                    findings.append(
                        G70Finding(
                            rule_id="G70-JUNK-TSUM",
                            severity="error",
                            line_no=idx,
                            detail="Unguarded tsum without Summable or HasSum witness",
                        )
                    )

            for m in re.finditer(
                r"\bPolynomial\.(?:natDegree|leadingCoeff|degree)\s+([a-zA-Z_][\w']*)",
                stripped,
            ):
                pvar = m.group(1)
                if not re.search(
                    rf"\b{re.escape(pvar)}\s*(?:!=|\u2260)\s*0\b|\bMonic\s+{re.escape(pvar)}\b",
                    full_clean,
                ):
                    findings.append(
                        G70Finding(
                            rule_id="G70-POLY-ZERO",
                            severity="error",
                            line_no=idx,
                            detail=(
                                f"Unguarded Polynomial degree/leadingCoeff on '{pvar}' "
                                f"without {pvar} != 0 or Monic guard"
                            ),
                        )
                    )

            for m in re.finditer(
                r"\bNat\.sub\s+([a-zA-Z_][\w']*)\s+([a-zA-Z_][\w']*)",
                stripped,
            ):
                lhs, rhs = m.group(1), m.group(2)
                if not self._has_sub_guard(full_clean, lhs, rhs):
                    findings.append(
                        G70Finding(
                            rule_id="G70-NAT-SUB-UNDERFLOW",
                            severity="error",
                            line_no=idx,
                            detail=f"Unguarded Nat.sub {lhs} {rhs} without {rhs} <= {lhs}",
                        )
                    )

            if re.search(r"/\s*0\b|\bNat\.div\s+\S+\s+0\b", stripped):
                findings.append(
                    G70Finding(
                        rule_id="G70-DIV-BY-ZERO",
                        severity="error",
                        line_no=idx,
                        detail="Explicit division by zero junk-value expression",
                    )
                )
            for m in re.finditer(
                r"(?<![/-])\b([a-zA-Z_][\w']*)\s*/\s*([a-zA-Z_][\w']*)\b",
                stripped,
            ):
                denom = m.group(2)
                if not denom.isdigit() and not self._has_pos_guard(full_clean, denom):
                    findings.append(
                        G70Finding(
                            rule_id="G70-DIV-BY-ZERO",
                            severity="error",
                            line_no=idx,
                            detail=f"Division by '{denom}' without nonzero/positivity guard",
                        )
                    )

            for m in re.finditer(r"\bReal\.log\s+([a-zA-Z_][\w']*)", stripped):
                arg = m.group(1)
                if not self._has_pos_guard(full_clean, arg):
                    findings.append(
                        G70Finding(
                            rule_id="G70-LOG-NONPOS",
                            severity="error",
                            line_no=idx,
                            detail=f"Real.log '{arg}' without 0 < {arg} guard",
                        )
                    )

            for m in self._CMP_RE.finditer(stripped):
                if m.group(1) is not None:
                    var, op, val = m.group(1), m.group(2), int(m.group(3))
                else:
                    val, op_rev, var = int(m.group(4)), m.group(5), m.group(6)
                    flip = {
                        "<": ">",
                        ">": "<",
                        "<=": ">=",
                        ">=": "<=",
                        "\u2264": "\u2265",
                        "\u2265": "\u2264",
                    }
                    op = flip[op_rev]
                var_bounds.setdefault(var, []).append((op, val, idx))

        for var, bounds in var_bounds.items():
            lo_val: Optional[float] = None
            lo_strict = False
            hi_val: Optional[float] = None
            hi_strict = False
            last_line = bounds[-1][2]
            for op, val, lno in bounds:
                last_line = lno
                if op in (">", ">=", "\u2265"):
                    strict = op == ">"
                    if lo_val is None or val > lo_val or (val == lo_val and strict and not lo_strict):
                        lo_val, lo_strict = float(val), strict
                elif op in ("<", "<=", "\u2264"):
                    strict = op == "<"
                    if hi_val is None or val < hi_val or (val == hi_val and strict and not hi_strict):
                        hi_val, hi_strict = float(val), strict
            if lo_val is not None and hi_val is not None:
                real_empty = (lo_val > hi_val) or (lo_val == hi_val and (lo_strict or hi_strict))
                int_lo = int(lo_val) + (1 if lo_strict else 0)
                int_hi = int(hi_val) - (1 if hi_strict else 0)
                int_empty = is_int_domain and (int_lo > int_hi)
                if real_empty or int_empty:
                    findings.append(
                        G70Finding(
                            rule_id="G70-INTERVAL-CONTRADICTION",
                            severity="error",
                            line_no=last_line,
                            detail=(
                                f"Contradictory bounds on '{var}': "
                                f"lower={lo_val}({'strict' if lo_strict else 'weak'}) vs "
                                f"upper={hi_val}({'strict' if hi_strict else 'weak'}) "
                                f"(int_domain={is_int_domain})"
                            ),
                        )
                    )

        has_error = any(f.severity == "error" for f in findings)
        return G70AuditReport(
            passed=not has_error,
            findings=findings,
            stats={
                "total_lines": len(clean_lines),
                "findings_count": len(findings),
                "binder_depth_total": binder_count,
            },
        )


# ---------------------------------------------------------------------------
# 3. Entailment-Graph Frontier & Ambiguity Residue
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class CandidateFormula:
    candidate_id: str
    model_source: str
    truth_mask: int
    lean_snippet: str = ""


@dataclass(frozen=True)
class EntailmentGraphReport:
    universe_bits: int
    sufficient_frontier: List[str]
    necessary_frontier: List[str]
    ambiguity_residue_mask: int
    ambiguity_residue_size: int
    is_tight: bool
    is_sound_bracket: bool

    def to_dict(self) -> Dict[str, Any]:
        return {
            "universe_bits": self.universe_bits,
            "sufficient_frontier": list(self.sufficient_frontier),
            "necessary_frontier": list(self.necessary_frontier),
            "ambiguity_residue_mask": self.ambiguity_residue_mask,
            "ambiguity_residue_size": self.ambiguity_residue_size,
            "is_tight": self.is_tight,
            "is_sound_bracket": self.is_sound_bracket,
        }


class EntailmentGraphFrontier:
    """Finite-universe Entailment Graph (EG) computing Sufficient Frontier S*,
    Necessary Frontier N*, and Ambiguity Residue R = (AND N*) \\ (OR S*)."""

    def __init__(self, universe_bits: int) -> None:
        bits = _require_int(universe_bits, "universe_bits")
        if bits <= 0 or bits > 64:
            raise ValueError("universe_bits must be an integer in [1, 64]")
        self.universe_bits = bits
        self.full_mask = (1 << bits) - 1

    @staticmethod
    def entails(mask_a: int, mask_b: int) -> bool:
        return (mask_a & ~mask_b) == 0

    def evaluate(self, intent_mask: int, candidates: Sequence[CandidateFormula]) -> EntailmentGraphReport:
        imask = _require_int(intent_mask, "intent_mask")
        intent = imask & self.full_mask

        suff_all = [c for c in candidates if self.entails(c.truth_mask & self.full_mask, intent)]
        nec_all = [c for c in candidates if self.entails(intent, c.truth_mask & self.full_mask)]

        suff_frontier: List[CandidateFormula] = []
        for c in suff_all:
            cm = c.truth_mask & self.full_mask
            strictly_dominated = any(
                self.entails(cm, o.truth_mask & self.full_mask) and cm != (o.truth_mask & self.full_mask)
                for o in suff_all
            )
            if not strictly_dominated:
                suff_frontier.append(c)

        nec_frontier: List[CandidateFormula] = []
        for c in nec_all:
            cm = c.truth_mask & self.full_mask
            strictly_dominated = any(
                self.entails(o.truth_mask & self.full_mask, cm) and cm != (o.truth_mask & self.full_mask)
                for o in nec_all
            )
            if not strictly_dominated:
                nec_frontier.append(c)

        union_suff = 0
        for c in suff_frontier:
            union_suff |= c.truth_mask & self.full_mask

        inter_nec = self.full_mask
        for c in nec_frontier:
            inter_nec &= c.truth_mask & self.full_mask

        residue_mask = inter_nec & (~union_suff & self.full_mask)
        residue_size = bin(residue_mask).count("1")
        is_sound = self.entails(union_suff, intent) and self.entails(intent, inter_nec)

        return EntailmentGraphReport(
            universe_bits=self.universe_bits,
            sufficient_frontier=[c.candidate_id for c in suff_frontier],
            necessary_frontier=[c.candidate_id for c in nec_frontier],
            ambiguity_residue_mask=residue_mask,
            ambiguity_residue_size=residue_size,
            is_tight=(residue_size == 0),
            is_sound_bracket=is_sound,
        )


# ---------------------------------------------------------------------------
# 4. Zero-Preserving Vendi VS_2, VAS_2, Per-Model Dissent & Sherman-Morrison Lev
# ---------------------------------------------------------------------------

def _jacobi_eigenvalues_full(sym: List[List[float]], tol: float = 1e-13) -> List[float]:
    """Adaptive full-sweep cyclic Jacobi eigensolver."""
    m = len(sym)
    a = [row[:] for row in sym]
    max_sweeps = max(50, 12 * m)
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(m):
            for q in range(p + 1, m):
                apq = a[p][q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) <= tol:
                    continue
                diff = a[q][q] - a[p][p]
                if abs(diff) < 1e-15:
                    theta = math.pi / 4.0 if apq > 0 else -math.pi / 4.0
                else:
                    tau = diff / (2.0 * apq)
                    t = (1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau))) * (1.0 if tau >= 0 else -1.0)
                    theta = math.atan(t)
                c = math.cos(theta)
                s = math.sin(theta)
                for k in range(m):
                    if k != p and k != q:
                        akp, akq = a[k][p], a[k][q]
                        a[k][p] = a[p][k] = c * akp - s * akq
                        a[k][q] = a[q][k] = s * akp + c * akq
                app, aqq = a[p][p], a[q][q]
                a[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
                a[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
                a[p][q] = a[q][p] = 0.0
        if max_off <= tol:
            break
    return [a[i][i] for i in range(m)]


def zero_preserving_vendi_vs2_and_dissent(
    kernel_matrix: Sequence[Sequence[float]],
    norms_sq: Optional[Sequence[float]] = None,
    psd_tol: float = 1e-8,
    homogenization_threshold: float = 2.0,
) -> Dict[str, Any]:
    """Exact Zero-Preserving Vendi VS_2, Leave-One-Out VAS_2, and Per-Model Dissent D_i."""
    if not isinstance(kernel_matrix, (list, tuple)) or len(kernel_matrix) == 0:
        raise ValueError("kernel_matrix must be a non-empty square matrix")
    n = len(kernel_matrix)
    for i, row in enumerate(kernel_matrix):
        if not isinstance(row, (list, tuple)) or len(row) != n:
            raise ValueError(f"kernel_matrix row {i} length mismatch (expected {n})")
        for j, val in enumerate(row):
            _require_real(val, f"kernel_matrix[{i}][{j}]")

    if norms_sq is None:
        norm_list = [float(kernel_matrix[i][i]) for i in range(n)]
    else:
        if not isinstance(norms_sq, (list, tuple)) or len(norms_sq) != n:
            raise ValueError("norms_sq length mismatch")
        norm_list = [_require_real(v, f"norms_sq[{i}]") for i, v in enumerate(norms_sq)]

    active_indices = [i for i, nv in enumerate(norm_list) if nv > 1e-12]
    m = len(active_indices)
    if m == 0:
        return {
            "valid": True,
            "active_count": 0,
            "vs2": 0.0,
            "vas2_scores": [0.0] * n,
            "dissent_scores": [0.0] * n,
            "homogenization_alert": True,
            "most_divergent_index": None,
        }
    if m == 1:
        idx0 = active_indices[0]
        vas = [0.0] * n
        vas[idx0] = 1.0
        return {
            "valid": True,
            "active_count": 1,
            "vs2": 1.0,
            "vas2_scores": vas,
            "dissent_scores": [0.0] * n,
            "homogenization_alert": True,
            "most_divergent_index": idx0,
        }

    sub = [[float(kernel_matrix[i][j]) for j in active_indices] for i in active_indices]
    for i in range(m):
        for j in range(i + 1, m):
            if abs(sub[i][j] - sub[j][i]) > 1e-6:
                raise ValueError(f"Asymmetric kernel entry ({i},{j}): {sub[i][j]} vs {sub[j][i]}")
            avg = 0.5 * (sub[i][j] + sub[j][i])
            sub[i][j] = sub[j][i] = avg

    eigs = _jacobi_eigenvalues_full(sub)
    min_eig = min(eigs)
    if min_eig < -psd_tol:
        raise ValueError(f"Non-PSD kernel matrix: min_eig={min_eig:.6e} < -{psd_tol}")

    tr_k = sum(sub[i][i] for i in range(m))
    tr_k2 = sum(sub[i][j] * sub[i][j] for i in range(m) for j in range(m))
    vs2 = (tr_k * tr_k / tr_k2) if tr_k2 > 1e-18 else 0.0

    row_sq_sums = [sum(sub[i][j] * sub[i][j] for j in range(m)) for i in range(m)]
    vas2_full = [0.0] * n
    dissent_full = [0.0] * n
    for local_i, orig_i in enumerate(active_indices):
        tr_loo = tr_k - sub[local_i][local_i]
        tr2_loo = tr_k2 - 2.0 * row_sq_sums[local_i] + (sub[local_i][local_i] ** 2)
        vs2_loo = (tr_loo * tr_loo / tr2_loo) if tr2_loo > 1e-18 else 0.0
        vas2_full[orig_i] = round(vs2 - vs2_loo, 6)
        sim_sum = 0.0
        for local_j in range(m):
            if local_j == local_i:
                continue
            denom = math.sqrt(max(1e-18, sub[local_i][local_i] * sub[local_j][local_j]))
            sim_sum += max(-1.0, min(1.0, sub[local_i][local_j] / denom))
        mean_sim = sim_sum / float(m - 1)
        dissent_full[orig_i] = round(1.0 - mean_sim, 6)

    most_divergent = max(active_indices, key=lambda idx: (dissent_full[idx], -idx))
    homogenization_alert = m >= 4 and vs2 < homogenization_threshold

    return {
        "valid": True,
        "active_count": m,
        "vs2": round(vs2, 6),
        "min_eig": round(min_eig, 9),
        "vas2_scores": vas2_full,
        "dissent_scores": dissent_full,
        "homogenization_alert": homogenization_alert,
        "most_divergent_index": most_divergent,
    }


def sherman_morrison_leverage_select(
    features: Sequence[Sequence[float]],
    k: int,
    ridge: float = 1e-2,
) -> Tuple[List[int], List[float]]:
    """Incremental Leverage Score Sampling via rank-1 Sherman-Morrison updates."""
    if not isinstance(features, (list, tuple)):
        raise ValueError("features must be a sequence of numeric vectors")
    n = len(features)
    k_int = _require_int(k, "k")
    if n == 0 or k_int <= 0:
        return [], []
    r = _require_real(ridge, "ridge")
    if r <= 0.0:
        raise ValueError("ridge must be strictly positive")
    if not isinstance(features[0], (list, tuple)) or len(features[0]) == 0:
        raise ValueError("feature vectors must be non-empty")
    d = len(features[0])
    vecs = [
        [_require_real(x, f"features[{i}][{j}]") for j, x in enumerate(row)]
        for i, row in enumerate(features)
    ]
    for i, row in enumerate(vecs):
        if len(row) != d:
            raise ValueError(f"feature row {i} dim {len(row)} != {d}")

    inv_a = [[(1.0 / r) if i == j else 0.0 for j in range(d)] for i in range(d)]
    selected: List[int] = []
    gains: List[float] = []
    chosen = [False] * n

    for _ in range(min(k_int, n)):
        best_idx = -1
        best_lev = -1.0
        best_av: List[float] = []
        for i in range(n):
            if chosen[i]:
                continue
            v = vecs[i]
            av = [sum(inv_a[row][col] * v[col] for col in range(d)) for row in range(d)]
            lev = sum(v[row] * av[row] for row in range(d))
            if lev > best_lev:
                best_lev = lev
                best_idx = i
                best_av = av
        if best_idx < 0:
            break
        chosen[best_idx] = True
        selected.append(best_idx)
        gains.append(round(best_lev, 6))
        denom = 1.0 + max(0.0, best_lev)
        for r_i in range(d):
            for c_j in range(d):
                inv_a[r_i][c_j] -= (best_av[r_i] * best_av[c_j]) / denom

    return selected, gains


# ---------------------------------------------------------------------------
# 5. OASIS SARIF v2.1.0 Export
# ---------------------------------------------------------------------------

def export_g70_sarif_v210(
    artifact_uri: str,
    audit_report: G70AuditReport,
    eg_report: Optional[EntailmentGraphReport] = None,
    vendi_report: Optional[Mapping[str, Any]] = None,
) -> Dict[str, Any]:
    safe_uri = _sanitize_sarif_uri(artifact_uri)
    results: List[Dict[str, Any]] = []
    for f in audit_report.findings:
        results.append(
            {
                "ruleId": f.rule_id,
                "level": f.severity,
                "message": {"text": f.detail},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": safe_uri},
                            "region": {"startLine": f.line_no},
                        }
                    }
                ],
            }
        )
    if eg_report is not None and not eg_report.is_tight:
        results.append(
            {
                "ruleId": "G70-EG-AMBIGUITY-RESIDUE",
                "level": "warning",
                "message": {
                    "text": (
                        f"Entailment Graph ambiguity residue non-empty: "
                        f"{eg_report.ambiguity_residue_size}/{eg_report.universe_bits} worlds unresolved "
                        f"(S*={eg_report.sufficient_frontier}, N*={eg_report.necessary_frontier})"
                    )
                },
                "locations": [{"physicalLocation": {"artifactLocation": {"uri": safe_uri}}}],
            }
        )
    if vendi_report is not None and vendi_report.get("homogenization_alert"):
        results.append(
            {
                "ruleId": "G70-ENSEMBLE-HOMOGENIZATION",
                "level": "warning",
                "message": {
                    "text": (
                        f"Ensemble homogenization detected: VS_2={vendi_report.get('vs2')} "
                        f"across active_count={vendi_report.get('active_count')}; "
                        f"most_divergent_index={vendi_report.get('most_divergent_index')}"
                    )
                },
                "locations": [{"physicalLocation": {"artifactLocation": {"uri": safe_uri}}}],
            }
        )

    sarif = {
        "version": "2.1.0",
        "schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-G70-EgResidue-LevDissent-Vendi",
                        "version": MODULE_VERSION_G70,
                        "rules": [
                            {
                                "id": r["id"],
                                "name": r["name"],
                                "shortDescription": {"text": r["shortDescription"]},
                            }
                            for r in G70_RULE_CATALOG
                        ],
                    }
                },
                "results": results,
            }
        ],
    }
    assert_kural3_zero_chr36_g70(json.dumps(sarif, sort_keys=True))
    return sarif


# ---------------------------------------------------------------------------
# 6. Cloud Run /v1/audit/g70 Router & Self-Test Bundle
# ---------------------------------------------------------------------------

def build_g70_selftest_bundle() -> Dict[str, Any]:
    """Canonical passing bundle exercising Lean guard-aware audit, tight EG,
    diverse 4-item PSD Vendi/Dissent, and Sherman-Morrison leverage selection."""
    clean_lean = (
        "-- tsum / 0 Real.log x inside comment must be ignored\n"
        "theorem guarded_ok (x n m : Nat) (hx : 0 < x) (hmn : m <= n) :\n"
        "    Nat.sub n m <= n := by\n"
        "  exact Nat.sub_le n m\n"
    )
    return {
        "artifact_uri": "formal/G70SelfTestClean.lean",
        "lean_code": clean_lean,
        "entailment_graph": {
            "universe_bits": 8,
            "intent_mask": 0b00001111,
            "candidates": [
                {"candidate_id": "s1", "model_source": "m1", "truth_mask": 0b00000011},
                {"candidate_id": "s2", "model_source": "m2", "truth_mask": 0b00001100},
                {"candidate_id": "n1", "model_source": "m3", "truth_mask": 0b00001111},
            ],
        },
        "kernel_matrix": [
            [1.0, 0.1, 0.0, 0.0],
            [0.1, 1.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.1],
            [0.0, 0.0, 0.1, 1.0],
        ],
        "features": [
            [1.0, 0.0, 0.0],
            [0.0, 1.0, 0.0],
            [0.0, 0.0, 1.0],
            [0.9, 0.1, 0.0],
        ],
        "leverage_k": 3,
        "ridge": 0.01,
    }


def handle_g70_health() -> Dict[str, Any]:
    out: Dict[str, Any] = {
        "status": "ok",
        "service": "proofgate-live",
        "engine": "ProofGate-G70-EgResidue-LevDissent-Vendi",
        "module_version": MODULE_VERSION_G70,
        "work_item_id": WORK_ITEM_ID_G70,
        "cli_entrypoint": CLI_ENTRYPOINT_G70,
        "routes": list(G70_ROUTES),
        "rules": [r["id"] for r in G70_RULE_CATALOG],
        "sarif_version": "2.1.0",
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36_g70(json.dumps(out, sort_keys=True))
    return out


def handle_g70_audit_payload(payload: Mapping[str, Any]) -> Tuple[int, Dict[str, Any]]:
    """Fail-closed Cloud Run handler for POST /v1/audit/g70 and /v1/audit/g70/sarif."""
    if not isinstance(payload, Mapping):
        return 422, {"error": "JSON body must be an object", "currency": "USD", "kural3_chr36_bytes": 0}
    try:
        raw_check = json.dumps(dict(payload), sort_keys=True, allow_nan=False)
        assert_kural3_zero_chr36_g70(raw_check)

        artifact_uri = payload.get("artifact_uri", "input.lean")
        safe_uri = _sanitize_sarif_uri(artifact_uri)

        lean_code = payload.get("lean_code", "")
        if not isinstance(lean_code, str):
            raise ValueError("lean_code must be a string")
        auditor = ProofGateG70LeanAuditor()
        audit_rep = auditor.audit(lean_code)

        eg_rep: Optional[EntailmentGraphReport] = None
        if "entailment_graph" in payload and payload["entailment_graph"] is not None:
            eg_obj = payload["entailment_graph"]
            if not isinstance(eg_obj, Mapping):
                raise ValueError("entailment_graph must be an object")
            eg = EntailmentGraphFrontier(eg_obj.get("universe_bits"))
            raw_cands = eg_obj.get("candidates", [])
            if not isinstance(raw_cands, list):
                raise ValueError("entailment_graph.candidates must be a list")
            cands: List[CandidateFormula] = []
            for idx, c in enumerate(raw_cands):
                if not isinstance(c, Mapping):
                    raise ValueError(f"candidate[{idx}] must be an object")
                cid = c.get("candidate_id")
                msrc = c.get("model_source", "unknown")
                if not isinstance(cid, str) or not cid:
                    raise ValueError(f"candidate[{idx}].candidate_id must be a non-empty string")
                if not isinstance(msrc, str):
                    raise ValueError(f"candidate[{idx}].model_source must be a string")
                tmask = _require_int(c.get("truth_mask"), f"candidate[{idx}].truth_mask")
                cands.append(CandidateFormula(candidate_id=cid, model_source=msrc, truth_mask=tmask))
            eg_rep = eg.evaluate(eg_obj.get("intent_mask"), cands)

        vendi_rep: Optional[Dict[str, Any]] = None
        if "kernel_matrix" in payload and payload["kernel_matrix"] is not None:
            hom_thr = payload.get("homogenization_threshold", 2.0)
            _require_real(hom_thr, "homogenization_threshold")
            vendi_rep = zero_preserving_vendi_vs2_and_dissent(
                kernel_matrix=payload["kernel_matrix"],
                norms_sq=payload.get("norms_sq"),
                homogenization_threshold=float(hom_thr),
            )

        lev_rep: Optional[Dict[str, Any]] = None
        if "features" in payload and payload["features"] is not None:
            lev_k = payload.get("leverage_k", 3)
            ridge = payload.get("ridge", 1e-2)
            sel_idx, sel_gains = sherman_morrison_leverage_select(payload["features"], lev_k, ridge=ridge)
            lev_rep = {"selected_indices": sel_idx, "leverage_gains": sel_gains}

        sarif_doc = export_g70_sarif_v210(
            artifact_uri=safe_uri,
            audit_report=audit_rep,
            eg_report=eg_rep,
            vendi_report=vendi_rep,
        )

        eg_ok = True if eg_rep is None else (eg_rep.is_tight and eg_rep.is_sound_bracket)
        vendi_ok = True if vendi_rep is None else (not bool(vendi_rep.get("homogenization_alert", False)))
        overall_passed = bool(audit_rep.passed and eg_ok and vendi_ok)

        body_core: Dict[str, Any] = {
            "status": "ok",
            "verdict": "PASS" if overall_passed else "BLOCK",
            "passed": overall_passed,
            "module_version": MODULE_VERSION_G70,
            "work_item_id": WORK_ITEM_ID_G70,
            "artifact_uri": safe_uri,
            "audit": audit_rep.to_dict(),
            "entailment_graph": eg_rep.to_dict() if eg_rep is not None else None,
            "vendi_dissent": vendi_rep,
            "leverage_selection": lev_rep,
            "sarif_v210": sarif_doc,
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        }
        canonical = json.dumps(body_core, sort_keys=True, separators=(",", ":"), allow_nan=False)
        assert_kural3_zero_chr36_g70(canonical)
        body_core["receipt_sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
        return 200, body_core
    except (ValueError, TypeError) as exc:
        err_msg = str(exc).replace(chr(36), "USD")
        return 422, {
            "status": "error",
            "verdict": "REJECT_INVALID_INPUT",
            "passed": False,
            "error": err_msg,
            "module_version": MODULE_VERSION_G70,
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        }


def dispatch_g70_get(path: str) -> Optional[Tuple[int, Dict[str, Any]]]:
    """Cloud Run GET dispatcher for proofgate-live /v1/audit/g70/health."""
    if path == "/v1/audit/g70/health":
        out = handle_g70_health()
        out["endpoint"] = path
        return 200, out
    return None


def dispatch_g70_post(
    path: str,
    body: Mapping[str, Any],
) -> Optional[Tuple[int, str, Dict[str, Any]]]:
    """Cloud Run POST dispatcher for proofgate-live /v1/audit/g70 and /v1/audit/g70/sarif."""
    if path in ("/v1/audit/g70", "/v1/audit/g70/sarif"):
        st_code, resp = handle_g70_audit_payload(body)
        if st_code == 200 and path.endswith("/sarif"):
            return 200, "application/sarif+json; charset=utf-8", resp["sarif_v210"]
        resp["endpoint"] = path
        return st_code, "application/json; charset=utf-8", resp
    return None


# ---------------------------------------------------------------------------
# 7. CLI Entrypoint (`proofgate-g70-eg-lev-dissent-sarif`)
# ---------------------------------------------------------------------------

def main_cli_g70(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog=CLI_ENTRYPOINT_G70,
        description="ProofGate G70 Lean AST + Entailment Graph + Vendi/Dissent + Leverage SARIF CLI",
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--self-test", action="store_true", help="Run canonical built-in G70 self-test bundle")
    group.add_argument("--lean-file", type=str, help="Path to a Lean 4 source file to audit")
    group.add_argument("--bundle", type=str, help="Path to a JSON audit bundle")
    parser.add_argument("--artifact-uri", type=str, default=None, help="Override SARIF artifact URI")
    parser.add_argument("--format", choices=("json", "sarif"), default="json", help="Stdout output format")
    parser.add_argument("--sarif-out", type=str, default=None, help="Optional file path to write SARIF v2.1.0")
    args = parser.parse_args(list(argv) if argv is not None else None)

    try:
        if args.self_test:
            payload: Dict[str, Any] = build_g70_selftest_bundle()
        elif args.lean_file:
            p = pathlib.Path(args.lean_file)
            if not p.is_file():
                print(json.dumps({"error": f"Lean file not found: {args.lean_file}"}), file=sys.stderr)
                return 2
            payload = {
                "artifact_uri": args.artifact_uri or p.name,
                "lean_code": p.read_text(encoding="utf-8"),
            }
        else:
            p = pathlib.Path(args.bundle)
            if not p.is_file():
                print(json.dumps({"error": f"Bundle file not found: {args.bundle}"}), file=sys.stderr)
                return 2
            payload = json.loads(p.read_text(encoding="utf-8"))
            if not isinstance(payload, dict):
                print(json.dumps({"error": "Bundle JSON must be an object"}), file=sys.stderr)
                return 2

        if args.artifact_uri:
            payload["artifact_uri"] = args.artifact_uri

        st_code, result = handle_g70_audit_payload(payload)
        if st_code != 200:
            print(json.dumps(result, indent=2, sort_keys=True))
            return 2

        if args.sarif_out:
            out_path = pathlib.Path(args.sarif_out)
            out_path.write_text(
                json.dumps(result["sarif_v210"], indent=2, sort_keys=True) + "\n",
                encoding="utf-8",
            )

        out_obj = result["sarif_v210"] if args.format == "sarif" else result
        print(json.dumps(out_obj, indent=2, sort_keys=True))
        return 0 if result["passed"] else 1
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        print(json.dumps({"error": str(exc).replace(chr(36), "USD")}), file=sys.stderr)
        return 2


__all__ = [
    "CLI_ENTRYPOINT_G70",
    "CandidateFormula",
    "EntailmentGraphFrontier",
    "EntailmentGraphReport",
    "G70AuditReport",
    "G70Finding",
    "G70_ROUTES",
    "G70_RULE_CATALOG",
    "MODULE_VERSION_G70",
    "ProofGateG70LeanAuditor",
    "WORK_ITEM_ID_G70",
    "assert_kural3_zero_chr36_g70",
    "build_g70_selftest_bundle",
    "dispatch_g70_get",
    "dispatch_g70_post",
    "export_g70_sarif_v210",
    "handle_g70_audit_payload",
    "handle_g70_health",
    "main_cli_g70",
    "sherman_morrison_leverage_select",
    "strip_lean_comments_and_strings",
    "zero_preserving_vendi_vs2_and_dissent",
]


if __name__ == "__main__":
    raise SystemExit(main_cli_g70())
