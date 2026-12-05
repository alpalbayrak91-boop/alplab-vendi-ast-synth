# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""KONU-4-ONCU-ARGE-VITRIN / STRAT-0A93C6FB38 (EYLEM-95146):
Lexer-Aware Lean 4 Pure-Init C++ Kernel Unary-WHNF OOM Guard, 4-Way Sandbox
Cache-Poisoning Classifier, and Order-2 Vendi Failure-Mode Diversity Analyzer.

Empirically grounded in live EYLEM-95146 forensic telemetry:
- Unmodified `teg20_rfc3339_nanosecond_delta_no_collision` unfolded
  `ceilDivNat (expireNs - createNs) 1000000000` prior to `simp; omega`,
  exposing `(expireNs - createNs + 1000000000 - 1)` to C++ kernel `whnf` unary
  `Nat.succ` expansion (den=1000 -> 2150 ms OK; den=5000 -> >4000 ms timeout;
  den=10^9 -> 248,422 ms + 16 GB Docker OOM SIGKILL exit_code=137, bypassing
  `-DmaxHeartbeats`, `-DmaxRecDepth`, and `simp maxSteps`), starving the single
  `PURE_INIT` bulkhead slot (`load1=60.31 > 12*1.75`) for 180,147 ms.
- Production `AdaptiveLeanBulkheadCacheGuard` had 3 positive-cache poisoning
  defects (`{"durum": "MESGUL"}`, `exit_code=137`, and `"timed_out": true`
  with underscore) verified across 20,419 sandbox ledger records.
"""

from __future__ import annotations

from dataclasses import dataclass
import json
import math
import re
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

OUTCOME_POSITIVE_CACHE = "POSITIVE_CACHE"
OUTCOME_NEGATIVE_QUARANTINE = "NEGATIVE_QUARANTINE"
OUTCOME_TRANSIENT_RETRY = "TRANSIENT_RETRY"
OUTCOME_COMPILE_ERROR = "COMPILE_ERROR"

DEFAULT_UNARY_WHNF_LITERAL_THRESHOLD = 4096

_TRANSIENT_TEXT_MARKERS: Tuple[str, ...] = (
    "lean_bulkhead_busy",
    "lean_timeout_neg_cache_hit",
    "bulkhead_shed",
    "bulkhead",
    "connection_closed",
    "connection refused",
    "connection reset",
    "url_unreachable",
    "http 502",
    "http 503",
    "http 504",
)

_TIMEOUT_TEXT_MARKERS: Tuple[str, ...] = (
    "timed out",
    "timed_out",
    "deadline_exceeded",
    "timeoutexpired",
    "zaman asimi",
    "zaman_asimi",
)

_CHAR_LIT_RE = re.compile(r"'\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[^'\n])'|'[^'\\\n]'")
_DEF_CEIL_DIV_RE = re.compile(
    r"\bdef\s+([A-Za-z_][A-Za-z0-9_']*)\b[^=]*:=\s*(?:.|\n){0,240}?\(\s*[A-Za-z_][A-Za-z0-9_']*\s*\+\s*[A-Za-z_][A-Za-z0-9_']*\s*-\s*\d+\s*\)\s*/",
    re.MULTILINE,
)
_DECL_SPLIT_RE = re.compile(
    r"^(?=\s*(?:private\s+|protected\s+)?(?:theorem|lemma|example)\s+[A-Za-z_«])",
    re.MULTILINE,
)
_DECL_NAME_RE = re.compile(
    r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma|example)\s+([A-Za-z_«][A-Za-z0-9_'».]*)"
)
_UNSAFE_REDUCTION_TACTIC_RE = re.compile(r"\b(?:simp|dsimp|split|omega|decide)\b")
_DIRECT_SYM_ADD_SUB_RE = re.compile(
    r"\([^()\n]*[A-Za-z_][A-Za-z0-9_']*\s*\+\s*(\d(?:[\d_]*\d)?)\s*-\s*(\d(?:[\d_]*\d)?)\s*\)"
)
_NAT_PRED_ADD_RE = re.compile(
    r"\bNat\.pred\s*\(\s*[A-Za-z_][A-Za-z0-9_']*\s*\+\s*(\d(?:[\d_]*\d)?)\s*\)"
)


@dataclass(frozen=True)
class UnaryWhnfHazard:
    declaration: str
    pattern_kind: str
    helper_name: str
    literal_value: int
    line_hint: int
    remediation: str


@dataclass(frozen=True)
class SandboxOutcomeDecision:
    outcome: str
    is_positive_cacheable: bool
    is_negative_quarantine: bool
    exit_code: Optional[int]
    reason: str


def strip_lean4_comments_and_strings(code: str) -> str:
    """Strip Lean 4 line comments (--), nested block comments (/- ... -/), and string interiors."""
    src = str(code or "").replace("\r\n", "\n").replace("\r", "\n")
    n = len(src)
    out: List[str] = []
    i = 0
    block_depth = 0
    in_string = False
    escaped = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue

        if in_string:
            if escaped:
                escaped = False
                i += 1
                continue
            if ch == "\\":
                escaped = True
                i += 1
                continue
            if ch == '"':
                out.append('"')
                in_string = False
                i += 1
                continue
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue

        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue

        if ch == "«":
            out.append(ch)
            i += 1
            while i < n:
                c2 = src[i]
                out.append(c2)
                i += 1
                if c2 == "»":
                    break
            continue

        if ch == "'":
            prev_ch = src[i - 1] if i > 0 else ""
            if not (prev_ch.isalnum() or prev_ch in ("_", "'", "?", "!", "»")):
                m_char = _CHAR_LIT_RE.match(src, i)
                if m_char:
                    out.append("' '")
                    i = m_char.end()
                    continue

        if ch == '"':
            out.append('"')
            in_string = True
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def _parse_nat_literal(raw: str) -> int:
    return int(raw.replace("_", ""))


def scan_lean4_unary_whnf_hazards(
    code: str,
    *,
    literal_threshold: int = DEFAULT_UNARY_WHNF_LITERAL_THRESHOLD,
) -> List[UnaryWhnfHazard]:
    """Detect Pure-Init C++ kernel unary whnf OOM hazards in comment-stripped Lean 4 source."""
    thresh = max(64, int(literal_threshold))
    clean = strip_lean4_comments_and_strings(code)
    helper_defs = {m.group(1) for m in _DEF_CEIL_DIV_RE.finditer(clean)}

    hazards: List[UnaryWhnfHazard] = []
    chunks = _DECL_SPLIT_RE.split(clean)
    line_offset = 1

    for chunk in chunks:
        chunk_lines = chunk.count("\n")
        m_decl = _DECL_NAME_RE.match(chunk)
        if not m_decl:
            line_offset += chunk_lines
            continue
        decl_name = m_decl.group(1)
        parts = chunk.split(":=", 1)
        sig_part = parts[0]
        proof_part = parts[1] if len(parts) > 1 else ""

        for m_direct in _DIRECT_SYM_ADD_SUB_RE.finditer(chunk):
            val_k = _parse_nat_literal(m_direct.group(1))
            val_c = _parse_nat_literal(m_direct.group(2))
            if val_k >= thresh and val_c >= 1 and _UNSAFE_REDUCTION_TACTIC_RE.search(proof_part):
                rel_line = chunk[: m_direct.start()].count("\n")
                hazards.append(
                    UnaryWhnfHazard(
                        declaration=decl_name,
                        pattern_kind="DIRECT_SYMBOLIC_ADD_SUB_LITERAL",
                        helper_name="",
                        literal_value=val_k,
                        line_hint=line_offset + rel_line,
                        remediation=(
                            "Factor a parametric lemma over {num den : Nat} before instantiating "
                            f"large concrete literal {val_k}."
                        ),
                    )
                )

        for m_pred in _NAT_PRED_ADD_RE.finditer(chunk):
            val_k = _parse_nat_literal(m_pred.group(1))
            if val_k >= thresh:
                rel_line = chunk[: m_pred.start()].count("\n")
                hazards.append(
                    UnaryWhnfHazard(
                        declaration=decl_name,
                        pattern_kind="NAT_PRED_SYMBOLIC_ADD_LITERAL",
                        helper_name="Nat.pred",
                        literal_value=val_k,
                        line_hint=line_offset + rel_line,
                        remediation=(
                            "Avoid Nat.pred (sym + K) for large K; rewrite via Nat.add_assoc "
                            "or prove parametrically over {k : Nat} (hk : 1 <= k)."
                        ),
                    )
                )

        for helper in sorted(helper_defs):
            unfold_pat = re.compile(
                rf"\b(?:unfold\s+[^\n]*\b|rw\s*\[[^\]]*\b|simp\s*\[[^\]]*\b){re.escape(helper)}\b"
            )
            if not unfold_pat.search(proof_part):
                continue
            call_pat = re.compile(
                rf"\b{re.escape(helper)}\s+(?:\([^()\n]+\)|[A-Za-z_][A-Za-z0-9_']*)\s+(\d(?:[\d_]*\d)?)\b"
            )
            for m_call in call_pat.finditer(sig_part):
                val_k = _parse_nat_literal(m_call.group(1))
                if val_k >= thresh and _UNSAFE_REDUCTION_TACTIC_RE.search(proof_part):
                    rel_line = chunk[: m_call.start()].count("\n")
                    hazards.append(
                        UnaryWhnfHazard(
                            declaration=decl_name,
                            pattern_kind="UNFOLDED_CEILDIV_CONCRETE_DENOMINATOR",
                            helper_name=helper,
                            literal_value=val_k,
                            line_hint=line_offset + rel_line,
                            remediation=(
                                f"Prove `{helper}_pos {{num den : Nat}} (hNum : 1 <= num) (hDen : 1 <= den)` "
                                f"parametrically via `split` + `Nat.div_pos`, then apply `{helper}_pos` "
                                f"without unfolding `{helper}` at concrete denominator {val_k}."
                            ),
                        )
                    )

        line_offset += chunk_lines

    return hazards


def synthesize_parametric_ceildiv_lemma(helper_name: str = "ceilDivNat") -> str:
    """Synthesize a zero-sorry, zero-decide parametric positivity lemma for ceiling division."""
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*\Z", helper_name):
        raise ValueError("invalid Lean identifier")
    return (
        f"theorem {helper_name}_pos {{num den : Nat}} (hNum : 1 ≤ num) (hDen : 1 ≤ den) :\n"
        f"    {helper_name} num den ≥ 1 := by\n"
        f"  unfold {helper_name}\n"
        f"  split\n"
        f"  · omega\n"
        f"  · exact Nat.div_pos (by omega) (by omega)"
    )


def _extract_inner_sandbox_dict(raw_result: str) -> Tuple[Optional[Dict[str, object]], bool]:
    """Unwrap either direct JSON dict or MCP content[0].text JSON envelope."""
    text = str(raw_result or "").strip()
    if not text:
        return None, False
    try:
        outer = json.loads(text)
    except ValueError:
        return None, False
    if not isinstance(outer, dict):
        return None, False
    is_err_flag = bool(outer.get("isError") is True)
    content = outer.get("content")
    if isinstance(content, list) and content:
        first = content[0]
        if isinstance(first, dict) and isinstance(first.get("text"), str):
            inner_txt = first["text"].strip()
            try:
                inner = json.loads(inner_txt)
                if isinstance(inner, dict):
                    return inner, is_err_flag
            except ValueError:
                return None, is_err_flag
    return outer, is_err_flag


def classify_lean_sandbox_outcome(
    raw_result: str,
    elapsed_ms: int = 0,
    *,
    timeout_threshold_ms: int = 165_000,
) -> SandboxOutcomeDecision:
    """4-way sound sandbox classifier aligned with Lean4UnaryWhnfAndBulkheadCacheSoundness.lean."""
    text = str(raw_result or "").strip()
    if not text:
        return SandboxOutcomeDecision(
            outcome=OUTCOME_TRANSIENT_RETRY,
            is_positive_cacheable=False,
            is_negative_quarantine=False,
            exit_code=None,
            reason="empty_response",
        )

    low = text.lower()
    inner, is_err_envelope = _extract_inner_sandbox_dict(text)

    if inner is not None:
        durum = str(inner.get("durum") or "").strip().upper()
        if durum in ("MESGUL", "ISTISNA"):
            return SandboxOutcomeDecision(
                outcome=OUTCOME_TRANSIENT_RETRY,
                is_positive_cacheable=False,
                is_negative_quarantine=False,
                exit_code=None,
                reason=f"hub_lock_{durum.lower()}",
            )

    for marker in _TRANSIENT_TEXT_MARKERS:
        if marker in low:
            return SandboxOutcomeDecision(
                outcome=OUTCOME_TRANSIENT_RETRY,
                is_positive_cacheable=False,
                is_negative_quarantine=False,
                exit_code=None,
                reason=f"transient_marker:{marker}",
            )

    raw_ec: Optional[int] = None
    timed_out_flag = False
    if inner is not None:
        ec_val = inner.get("exit_code", inner.get("cikis_kodu"))
        if isinstance(ec_val, int) and not isinstance(ec_val, bool):
            raw_ec = ec_val
        if inner.get("timed_out") is True or inner.get("zaman_asimi") is True:
            timed_out_flag = True

    has_timeout_text = any(m in low for m in _TIMEOUT_TEXT_MARKERS)
    if (
        timed_out_flag
        or raw_ec in (137, -9, -15)
        or (has_timeout_text and inner is None)
        or (int(elapsed_ms) >= int(timeout_threshold_ms) and (raw_ec != 0 or is_err_envelope))
    ):
        reason = (
            "docker_oom_137"
            if raw_ec == 137
            else "sigkill_timeout"
            if (timed_out_flag or raw_ec in (-9, -15))
            else "rpc_timeout"
        )
        return SandboxOutcomeDecision(
            outcome=OUTCOME_NEGATIVE_QUARANTINE,
            is_positive_cacheable=False,
            is_negative_quarantine=True,
            exit_code=raw_ec,
            reason=reason,
        )

    if low.startswith("hata:") or low.startswith("hata (") or is_err_envelope or inner is None or raw_ec is None:
        return SandboxOutcomeDecision(
            outcome=OUTCOME_TRANSIENT_RETRY,
            is_positive_cacheable=False,
            is_negative_quarantine=False,
            exit_code=raw_ec,
            reason="unstructured_or_error_envelope",
        )

    if raw_ec == 0:
        return SandboxOutcomeDecision(
            outcome=OUTCOME_POSITIVE_CACHE,
            is_positive_cacheable=True,
            is_negative_quarantine=False,
            exit_code=0,
            reason="clean_zero_exit",
        )

    return SandboxOutcomeDecision(
        outcome=OUTCOME_COMPILE_ERROR,
        is_positive_cacheable=False,
        is_negative_quarantine=False,
        exit_code=raw_ec,
        reason=f"compile_exit_{raw_ec}",
    )


def compute_order2_vendi_score(feature_rows: Sequence[Sequence[float]]) -> float:
    """Compute Order-2 Vendi diversity score VS_2 = 1 / ||K / n||_F^2 on L2-normalized rows."""
    normed: List[List[float]] = []
    for row in feature_rows:
        vals = [float(x) for x in row]
        norm = math.sqrt(sum(v * v for v in vals))
        if norm > 0.0:
            normed.append([v / norm for v in vals])
    n = len(normed)
    if n == 0:
        return 0.0
    if n == 1:
        return 1.0
    frob_sq = 0.0
    for i in range(n):
        vi = normed[i]
        for j in range(n):
            vj = normed[j]
            dot = sum(a * b for a, b in zip(vi, vj))
            frob_sq += dot * dot
    mean_sq = frob_sq / float(n * n)
    if mean_sq <= 0.0:
        return 1.0
    return 1.0 / mean_sq


def summarize_bulkhead_failure_vendi(counts_by_mode: Mapping[str, int]) -> Dict[str, float]:
    """Evaluate orthogonalized failure-regime coverage and Order-2 Vendi diversity."""
    basis: Dict[str, Tuple[float, ...]] = {
        "PURE_INIT_SLOT_BUSY": (1.0, 0.2, 0.0, 0.0, 0.0, 0.0),
        "HEAVY_SANDBOX_SHED_503": (0.2, 1.0, 0.0, 0.0, 0.0, 0.0),
        "GLOBAL_FLOCK_MESGUL": (0.0, 0.2, 1.0, 0.0, 0.0, 0.0),
        "UNARY_WHNF_OOM_137": (0.0, 0.0, 0.1, 1.0, 0.2, 0.0),
        "SIGKILL_TIMEOUT_NEG9": (0.0, 0.0, 0.1, 0.2, 1.0, 0.0),
        "MATHLIB_PREFLIGHT_GUARD": (0.0, 0.0, 0.0, 0.0, 0.0, 1.0),
    }
    active_rows = [basis[k] for k, c in sorted(counts_by_mode.items()) if k in basis and int(c) > 0]
    vs2 = compute_order2_vendi_score(active_rows)
    total_events = float(sum(max(0, int(v)) for v in counts_by_mode.values()))
    return {
        "active_modes": float(len(active_rows)),
        "total_failure_events": total_events,
        "vendi_q2": round(vs2, 6),
    }
