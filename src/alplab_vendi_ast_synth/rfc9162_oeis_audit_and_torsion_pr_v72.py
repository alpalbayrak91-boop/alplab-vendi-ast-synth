# SPDX-License-Identifier: MIT
"""RFC 9162 K_RFC9162(n) & F_RFC9162(n) Independent Multi-Algorithm Verifier,
OEIS Style-Sheet / rifo Auditor, and Mathlib4 8-Torsion Involution PR Kit (v7.2.0).

Provides four independent algorithms for RFC 9162 Section 2.1.4 Merkle consistency
proof lengths over n = 1..4096:
  1. Exact 2-variable recursive SUBPROOF(m, D_n, b) (RFC 9162 Section 2.1.2).
  2. Iterative LSB-shift bitwise state machine (RFC 9162 Section 2.1.4.2, zero recursion).
  3. Non-recursive binary set-bit closed form via OEIS A396769 Sackin bridge:
       A396769(n) = sum_{j=0}^{r-1} (e_j + j + [j < r - 1]) * 2^{e_j},
       F_RFC9162(n) = A396769(n) + 1,
       K_RFC9162(n) = A396769(n) - ceil(log_2(n)).
  4. Logarithmic O(log n) structural recurrence.
"""

from __future__ import annotations

import hashlib
import html
import pathlib
import re
from dataclasses import dataclass
from typing import Dict, List, Sequence, Tuple


def largest_pow2_lt(n: int) -> int:
    """Return k = 2^(floor(log_2(n - 1))) for n >= 2, or 0 for n <= 1."""
    if n <= 1:
        return 0
    return 1 << ((n - 1).bit_length() - 1)


def ceil_log2(n: int) -> int:
    """Return ceil(log_2(n)) (OEIS A029837 for n >= 1)."""
    if n <= 1:
        return 0
    return (n - 1).bit_length()


def subproof_len_recursive_sec212(m: int, n: int, b: bool = True) -> int:
    """Algorithm 1: Direct 2-variable recursive RFC 9162 Section 2.1.2 SUBPROOF(m, D_n, b)."""
    if not (1 <= m <= n):
        raise ValueError(f"Expected 1 <= m <= n, got m={m}, n={n}")
    if m == n:
        return 0 if b else 1
    k = largest_pow2_lt(n)
    if m <= k:
        return subproof_len_recursive_sec212(m, k, b) + 1
    return subproof_len_recursive_sec212(m - k, n - k, False) + 1


def subproof_len_iterative_lsb_sec2142(m: int, n: int) -> int:
    """Algorithm 2: Independent RFC 9162 Section 2.1.4.2 iterative LSB-shift state machine.

    Computes |PROOF(m, D_n)| = |SUBPROOF(m, D_n, true)| without recursion or top-down
    subtree splitting by shifting (fn, sn) = (m - 1, n - 1) right until fn is odd or fn == sn.
    """
    if not (1 <= m <= n):
        raise ValueError(f"Expected 1 <= m <= n, got m={m}, n={n}")
    if m == n:
        return 0
    prepended = 1 if (m & (m - 1)) == 0 else 0
    fn = m - 1
    sn = n - 1
    while (fn & 1) == 1:
        fn >>= 1
        sn >>= 1
    consumed = 1
    while fn > 0 or sn > 0:
        if (fn & 1) == 1 or fn == sn:
            consumed += 1
            while fn > 0 and (fn & 1) == 0:
                fn >>= 1
                sn >>= 1
        else:
            consumed += 1
        fn >>= 1
        sn >>= 1
    return consumed - prepended


def sackin_a396769_setbit_closed_form(n: int) -> int:
    """Non-recursive binary set-bit closed form for OEIS A396769(n) (n >= 1).

    Writing n = sum_{j=0}^{r-1} 2^{e_j} with e_0 > e_1 > ... > e_{r-1} >= 0:
      A396769(n) = sum_{j=0}^{r-1} (e_j + j + [j < r - 1]) * 2^{e_j}.
    """
    if n < 1:
        raise ValueError(f"Expected n >= 1, got {n}")
    exponents: List[int] = []
    val = n
    bit = 0
    while val:
        if val & 1:
            exponents.append(bit)
        val >>= 1
        bit += 1
    exponents.reverse()
    r = len(exponents)
    total = 0
    for j, ej in enumerate(exponents):
        extra = 1 if j < (r - 1) else 0
        total += (ej + j + extra) << ej
    return total


def frfc9162_setbit_closed_form(n: int) -> int:
    """Algorithm 3a: Non-recursive closed form F_RFC9162(n) = A396769(n) + 1."""
    return sackin_a396769_setbit_closed_form(n) + 1


def krfc9162_setbit_closed_form(n: int) -> int:
    """Algorithm 3b: Non-recursive closed form K_RFC9162(n) = A396769(n) - ceil(log_2(n))."""
    return sackin_a396769_setbit_closed_form(n) - ceil_log2(n)


def krfc9162_and_frfc9162_fast_recurrence(n: int) -> Tuple[int, int]:
    """Algorithm 4: O(log n) structural recurrence returning (K_RFC9162(n), F_RFC9162(n))."""
    if n < 1:
        raise ValueError(f"Expected n >= 1, got {n}")
    if n == 1:
        return (0, 1)
    k = largest_pow2_lt(n)
    r = n - k
    kk, fk = krfc9162_and_frfc9162_fast_recurrence(k)
    _, fr = krfc9162_and_frfc9162_fast_recurrence(r)
    f_val = fk + fr + (n - 1)
    k_val = kk + fr + (n - 2)
    return (k_val, f_val)


def terms_sha256(terms: Sequence[int]) -> str:
    """Compute canonical SHA-256 hex digest of comma-joined integer sequence terms."""
    payload = ",".join(str(v) for v in terms).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


@dataclass(frozen=True)
class Rfc9162VerificationReport:
    max_n: int
    k_terms: Tuple[int, ...]
    f_terms: Tuple[int, ...]
    i_terms: Tuple[int, ...]
    k_sha256: str
    f_sha256: str
    exhaustive_pair_limit: int
    exhaustive_pairs_checked: int


def verify_krfc9162_and_frfc9162_range(
    max_n: int = 4096,
    exhaustive_pair_limit: int = 256,
) -> Rfc9162VerificationReport:
    """Cross-verify K_RFC9162(n) and F_RFC9162(n) over n = 1..max_n across independent algorithms."""
    if max_n < 1:
        raise ValueError("max_n must be >= 1")
    k_list: List[int] = []
    f_list: List[int] = []
    i_list: List[int] = []
    pairs_checked = 0

    for n in range(1, max_n + 1):
        k_cf = krfc9162_setbit_closed_form(n)
        f_cf = frfc9162_setbit_closed_form(n)
        i_cf = sackin_a396769_setbit_closed_form(n)
        k_rec, f_rec = krfc9162_and_frfc9162_fast_recurrence(n)
        if k_cf != k_rec or f_cf != f_rec:
            raise AssertionError(f"Recurrence mismatch at n={n}: {(k_cf, f_cf)} vs {(k_rec, f_rec)}")
        if f_cf != i_cf + 1:
            raise AssertionError(f"A396769+1 shift identity failed at n={n}")
        if k_cf + ceil_log2(n) != i_cf:
            raise AssertionError(f"Sackin bridge identity failed at n={n}")

        if n <= exhaustive_pair_limit:
            sum_k_sec212 = 0
            sum_f_sec212 = 0
            sum_k_lsb = 0
            for m in range(1, n + 1):
                s_true = subproof_len_recursive_sec212(m, n, True)
                s_false = subproof_len_recursive_sec212(m, n, False)
                s_lsb = subproof_len_iterative_lsb_sec2142(m, n)
                if s_true != s_lsb:
                    raise AssertionError(
                        f"Iterative LSB vs Sec 2.1.2 mismatch at (m={m}, n={n}): {s_lsb} != {s_true}"
                    )
                is_pow2_lt = (m < n) and ((m & (m - 1)) == 0)
                expected_diff = 1 if (m == n or is_pow2_lt) else 0
                if s_false - s_true != expected_diff:
                    raise AssertionError(
                        f"Per-pair difference theorem failed at (m={m}, n={n}): {s_false} - {s_true}"
                    )
                sum_k_sec212 += s_true
                sum_f_sec212 += s_false
                sum_k_lsb += s_lsb
                pairs_checked += 1
            if sum_k_sec212 != k_cf or sum_k_lsb != k_cf or sum_f_sec212 != f_cf:
                raise AssertionError(f"Pair sum mismatch at n={n}")

        k_list.append(k_cf)
        f_list.append(f_cf)
        i_list.append(i_cf)

    return Rfc9162VerificationReport(
        max_n=max_n,
        k_terms=tuple(k_list),
        f_terms=tuple(f_list),
        i_terms=tuple(i_list),
        k_sha256=terms_sha256(k_list),
        f_sha256=terms_sha256(f_list),
        exhaustive_pair_limit=min(max_n, exhaustive_pair_limit),
        exhaustive_pairs_checked=pairs_checked,
    )


def _oeis_surname_key(link_body: str) -> Tuple[str, str]:
    """Extract OEIS Style Sheet alphabetical surname sort key from a %H link body."""
    clean = html.unescape(link_body).strip()
    author_part = clean.split(",", 1)[0].strip()
    words = [w for w in re.split(r"\s+", author_part) if w]
    if not words:
        return ("~", clean.lower())
    if author_part.lower() in {"wikipedia", "oeis", "ietf"}:
        surname = author_part.lower()
    else:
        surname = words[-1].lower()
    return (surname, clean.lower())


def validate_oeis_submission_draft(draft_text: str) -> Dict[str, object]:
    """Validate an OEIS submission draft for K_RFC9162 against OEIS Style Sheet & KURAL-3."""
    issues: List[str] = []
    if chr(36) in draft_text:
        issues.append("Draft contains forbidden chr(36) character.")

    required_prefixes = ("%I ", "%S ", "%N ", "%C ", "%H ", "%F ", "%e ", "%o ", "%Y ", "%K ", "%O ")
    lines = [ln.rstrip() for ln in draft_text.splitlines() if ln.strip()]
    for pref in required_prefixes:
        if not any(ln.startswith(pref) for ln in lines):
            issues.append(f"Missing OEIS field prefix {pref.strip()}")

    h_bodies: List[str] = []
    for ln in lines:
        if ln.startswith("%H "):
            parts = ln.split(None, 2)
            if len(parts) < 3:
                issues.append(f"Malformed %H line: {ln}")
            else:
                body = parts[2].strip()
                h_bodies.append(body)
                if "," not in body or "<a href=" not in body:
                    issues.append(f"%H line missing '<Author>, <a href=...>' format: {body[:60]}")

    if h_bodies != sorted(h_bodies, key=_oeis_surname_key):
        issues.append("%H links are not sorted alphabetically by author surname.")

    data_vals: List[int] = []
    for ln in lines:
        if ln.startswith(("%S ", "%T ", "%U ")):
            parts = ln.split(None, 2)
            if len(parts) == 3:
                for tok in parts[2].split(","):
                    tok = tok.strip()
                    if tok:
                        data_vals.append(int(tok))

    expected = [krfc9162_setbit_closed_form(i) for i in range(1, len(data_vals) + 1)]
    if len(data_vals) < 40:
        issues.append(f"Expected >= 40 DATA terms, got {len(data_vals)}")
    if data_vals != expected:
        issues.append("DATA terms in %S/%T/%U do not match K_RFC9162(1..m).")

    return {
        "valid": len(issues) == 0,
        "issue_count": len(issues),
        "issues": issues,
        "data_term_count": len(data_vals),
        "h_link_count": len(h_bodies),
    }


def audit_torsion_involution_pr_bundle(repo_root: pathlib.Path) -> Dict[str, object]:
    """Verify integrity and KURAL-3 / zero-decide invariants of the Lean 4 & patch bundle."""
    pure_lean = repo_root / "formal" / "Konu4OeisKrfc9162SackinBridgeSoundness.lean"
    mathlib_lean = repo_root / "formal" / "MathlibGroupTheoryTorsionInvolution.lean"
    fc_patch = repo_root / "upstream_pr_mathlib_fc" / "0001-feat-GroupTheory-TorsionInvolution.patch"
    oeis_draft = repo_root / "upstream_pr_mathlib_fc" / "OEIS_KRFC9162_SUBMISSION_DRAFT.txt"

    for path in (pure_lean, mathlib_lean, fc_patch, oeis_draft):
        if not path.is_file():
            raise FileNotFoundError(f"Missing required artifact: {path}")
        content = path.read_text(encoding="utf-8")
        if chr(36) in content:
            raise AssertionError(f"Forbidden chr(36) found in {path}")

    for lean_path in (pure_lean, mathlib_lean):
        raw = lean_path.read_text(encoding="utf-8")
        stripped = re.sub(r"/-.*?-/?", "", raw, flags=re.S)
        stripped = re.sub(r"--[^\n]*", "", stripped)
        for forbidden in ("sorry", "admit", "native_decide", "decide", "sorryAx"):
            if re.search(rf"\b{forbidden}\b", stripped):
                raise AssertionError(f"Forbidden token {forbidden!r} in {lean_path.name}")

    draft_report = validate_oeis_submission_draft(oeis_draft.read_text(encoding="utf-8"))
    if not draft_report["valid"]:
        raise AssertionError(f"Invalid OEIS draft: {draft_report['issues']}")

    return {
        "pure_lean_sha256": hashlib.sha256(pure_lean.read_bytes()).hexdigest(),
        "mathlib_lean_sha256": hashlib.sha256(mathlib_lean.read_bytes()).hexdigest(),
        "fc_patch_sha256": hashlib.sha256(fc_patch.read_bytes()).hexdigest(),
        "oeis_draft_sha256": hashlib.sha256(oeis_draft.read_bytes()).hexdigest(),
        "oeis_validation": draft_report,
    }
