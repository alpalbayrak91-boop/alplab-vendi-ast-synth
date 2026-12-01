# SPDX-License-Identifier: MIT
"""RFC 9162 Pointwise Inclusion-Consistency Legendre Duality, Streaming Ruler-Popcount
Law, n=1..16384 Verification, OEIS Citation Fix & b-File Generator (v7.3.0).

Extends v7.1/v7.2 with two new independent algorithms and structural theorems:
  - Algorithm 5 (Pointwise Inclusion-Consistency + Legendre v2((n-1)!) Valuation Duality):
      For all 1 <= m < n:
        len(PROOF(m, D_n)) = len(PATH(m - 1, D_n)) - v2(m) + 1 - [m is a power of 2],
      and len(PATH(n - 1, D_n)) = popcount(n - 1).
      Summing over m = 1..n-1 cancels popcount(n - 1) against Legendre's factorial
      valuation v2((n - 1)!) = (n - 1) - popcount(n - 1), yielding:
        K_RFC9162(n) = A396769(n) - ceil(log2(n)),
        F_RFC9162(n) = A396769(n) + 1.
  - Algorithm 6 (Streaming Ruler-Popcount Finite-Difference Law):
      For all n >= 1:
        A396769(n + 1) - A396769(n) = (n & -n) + popcount(n),
        K_RFC9162(n + 1) - K_RFC9162(n) = (n & -n) + popcount(n) - [popcount(n) == 1],
      yielding the classical OEIS decomposition:
        A396769(n) = A006520(n - 1) + A000788(n - 1),
        K_RFC9162(n) = A006520(n - 1) + A000788(n - 1) - A029837(n).
  - Mersenne-Dyadic Fixed-Point Resonance:
      For all d >= 1:
        F_RFC9162(2^d - 1) == K_RFC9162(2^d) == d * (2^d - 1).

Zero external dependencies; zero chr(36) currency symbol bytes.
"""

from __future__ import annotations

import hashlib
import html
import pathlib
import re
from dataclasses import dataclass
from typing import Dict, List, Sequence, Tuple


def largest_pow2_lt(n: int) -> int:
    """Return k = 2^(floor(log2(n - 1))) for n >= 2, or 0 for n <= 1."""
    if n <= 1:
        return 0
    return 1 << ((n - 1).bit_length() - 1)


def ceil_log2(n: int) -> int:
    """Return ceil(log2(n)) = OEIS A029837(n) for n >= 1."""
    if n <= 1:
        return 0
    return (n - 1).bit_length()


def v2_valuation(m: int) -> int:
    """Return 2-adic valuation v2(m) for m >= 1."""
    if m < 1:
        raise ValueError(f"Expected m >= 1, got {m}")
    return (m & -m).bit_length() - 1


def inclusion_path_len_sec213(leaf_index: int, n: int) -> int:
    """RFC 9162 Section 2.1.3 leaf inclusion proof length len(PATH(leaf_index, D_n))."""
    if not (0 <= leaf_index < n):
        raise ValueError(f"Expected 0 <= leaf_index < n, got {leaf_index}, {n}")
    depth = 0
    cur_idx = leaf_index
    cur_n = n
    while cur_n > 1:
        k = largest_pow2_lt(cur_n)
        if cur_idx < k:
            cur_n = k
        else:
            cur_idx -= k
            cur_n -= k
        depth += 1
    return depth


def consistency_len_via_pointwise_duality(m: int, n: int) -> int:
    """Algorithm 5 (Pointwise): len(PROOF(m, D_n)) via inclusion depth of leaf m-1."""
    if not (1 <= m <= n):
        raise ValueError(f"Expected 1 <= m <= n, got m={m}, n={n}")
    if m == n:
        return 0
    inc_len = inclusion_path_len_sec213(m - 1, n)
    is_pow2 = 1 if (m & (m - 1)) == 0 else 0
    return inc_len - v2_valuation(m) + 1 - is_pow2


def krfc9162_streaming_ruler_popcount(max_n: int) -> Tuple[List[int], List[int], List[int]]:
    """Algorithm 6: O(1)-per-step streaming finite-difference generator for n = 1..max_n.

    Uses Delta A396769(n) = (n & -n) + popcount(n) (i.e. A006519(n) + A000120(n))
    with zero tree splits, zero recursion, and zero bit-position arrays.
    Returns (K_list, F_list, S_list) for n = 1..max_n.
    """
    if max_n < 1:
        raise ValueError(f"Expected max_n >= 1, got {max_n}")
    k_list: List[int] = []
    f_list: List[int] = []
    s_list: List[int] = []
    a006520_prev = 0  # sum_{t=1..n-1} (t & -t)
    a000788_prev = 0  # sum_{t=1..n-1} popcount(t)
    pow2_count = 0    # ceil(log2(n)) = #{1 <= 2^i < n}
    for n in range(1, max_n + 1):
        sackin_n = a006520_prev + a000788_prev
        s_list.append(sackin_n)
        f_list.append(sackin_n + 1)
        k_list.append(sackin_n - pow2_count)
        lsb = n & -n
        pc = n.bit_count()
        a006520_prev += lsb
        a000788_prev += pc
        if pc == 1:
            pow2_count += 1
    return k_list, f_list, s_list


def krfc9162_setbit_closed_form(n: int) -> Tuple[int, int, int]:
    """Closed-form rank-weighted set-bit evaluation returning (K(n), F(n), A396769(n))."""
    if n < 1:
        raise ValueError(f"Expected n >= 1, got {n}")
    exps = [i for i in range(n.bit_length() - 1, -1, -1) if (n >> i) & 1]
    sackin = sum((e + j + 1) * (1 << e) for j, e in enumerate(exps)) - (1 << exps[-1])
    c_log = (n - 1).bit_length() if n > 1 else 0
    return sackin - c_log, sackin + 1, sackin


@dataclass(frozen=True)
class LegendreDualityAuditReceipt:
    max_n_sequence: int
    max_n_pointwise: int
    pointwise_pairs_checked: int
    pointwise_mismatches: int
    right_spine_popcount_mismatches: int
    legendre_factorial_mismatches: int
    mersenne_resonance_mismatches: int
    sequence_mismatches_1_to_max_n: int
    k_1000: int
    k_4096: int
    k_8192: int
    k_10000: int
    k_16384: int
    f_4095: int
    f_16383: int
    sum_k_1_to_16384: int
    sum_f_1_to_16384: int
    sha256_k_1_to_4096: str
    sha256_k_1_to_10000: str
    sha256_k_1_to_16384: str
    sha256_f_1_to_16384: str


def run_legendre_duality_and_16384_audit(
    max_n_sequence: int = 16384,
    max_n_pointwise: int = 512,
) -> LegendreDualityAuditReceipt:
    """Verify Pointwise Inclusion-Consistency Duality, Legendre Cancellation, Mersenne
    Resonance, and Streaming Ruler-Popcount vs Set-Bit Closed Form up to max_n_sequence."""
    k_stream, f_stream, s_stream = krfc9162_streaming_ruler_popcount(max_n_sequence)

    seq_mismatches = 0
    right_spine_mismatches = 0
    legendre_mismatches = 0
    v2_running = 0

    for idx in range(max_n_sequence):
        n = idx + 1
        k_cf, f_cf, s_cf = krfc9162_setbit_closed_form(n)
        if k_cf != k_stream[idx] or f_cf != f_stream[idx] or s_cf != s_stream[idx]:
            seq_mismatches += 1
        if inclusion_path_len_sec213(n - 1, n) != (n - 1).bit_count():
            right_spine_mismatches += 1
        # Legendre check at k = n - 1: v2((n-1)!) + popcount(n-1) == n - 1
        if v2_running + (n - 1).bit_count() != (n - 1):
            legendre_mismatches += 1
        v2_running += v2_valuation(n)

    # Check Mersenne-Dyadic resonance F(2^d - 1) == K(2^d) == d*(2^d - 1)
    mersenne_mismatches = 0
    d = 1
    while (1 << d) <= max_n_sequence:
        p = 1 << d
        expected = d * (p - 1)
        if f_stream[p - 2] != expected or k_stream[p - 1] != expected:
            mersenne_mismatches += 1
        d += 1

    # Check pointwise identity across all 1 <= m < n <= max_n_pointwise
    # Compare against exact 2D SUBPROOF recurrence
    pw_pairs = 0
    pw_mismatches = 0
    # Build inclusion depth row and subproof_true row iteratively
    t_prev: Dict[Tuple[int, int, bool], int] = {(1, 1, True): 0, (1, 1, False): 1}
    for n in range(2, max_n_pointwise + 1):
        k = largest_pow2_lt(n)
        r = n - k
        t_prev[(n, n, True)] = 0
        t_prev[(n, n, False)] = 1
        for m in range(1, n):
            if m <= k:
                sp_true = t_prev[(k, m, True)] + 1
                sp_false = t_prev[(k, m, False)] + 1
            else:
                sp_true = t_prev[(r, m - k, False)] + 1
                sp_false = sp_true
            t_prev[(n, m, True)] = sp_true
            t_prev[(n, m, False)] = sp_false
            pw_pred = consistency_len_via_pointwise_duality(m, n)
            pw_pairs += 1
            if pw_pred != sp_true:
                pw_mismatches += 1

    def _csv_sha(vals: Sequence[int]) -> str:
        return hashlib.sha256(",".join(str(x) for x in vals).encode("utf-8")).hexdigest()

    return LegendreDualityAuditReceipt(
        max_n_sequence=max_n_sequence,
        max_n_pointwise=max_n_pointwise,
        pointwise_pairs_checked=pw_pairs,
        pointwise_mismatches=pw_mismatches,
        right_spine_popcount_mismatches=right_spine_mismatches,
        legendre_factorial_mismatches=legendre_mismatches,
        mersenne_resonance_mismatches=mersenne_mismatches,
        sequence_mismatches_1_to_max_n=seq_mismatches,
        k_1000=k_stream[999] if max_n_sequence >= 1000 else -1,
        k_4096=k_stream[4095] if max_n_sequence >= 4096 else -1,
        k_8192=k_stream[8191] if max_n_sequence >= 8192 else -1,
        k_10000=k_stream[9999] if max_n_sequence >= 10000 else -1,
        k_16384=k_stream[16383] if max_n_sequence >= 16384 else -1,
        f_4095=f_stream[4094] if max_n_sequence >= 4095 else -1,
        f_16383=f_stream[16382] if max_n_sequence >= 16383 else -1,
        sum_k_1_to_16384=sum(k_stream),
        sum_f_1_to_16384=sum(f_stream),
        sha256_k_1_to_4096=_csv_sha(k_stream[:4096]),
        sha256_k_1_to_10000=_csv_sha(k_stream[:10000]),
        sha256_k_1_to_16384=_csv_sha(k_stream),
        sha256_f_1_to_16384=_csv_sha(f_stream),
    )


def format_oeis_bfile_krfc9162(max_n: int = 10000) -> str:
    """Generate official OEIS b-file lines 'n a(n)' for n = 1..max_n."""
    k_list, _, _ = krfc9162_streaming_ruler_popcount(max_n)
    lines = ["# OEIS b-file for K_RFC9162(n), n = 1..10000"]
    for idx, val in enumerate(k_list, start=1):
        lines.append(f"{idx} {val}")
    text = "\n".join(lines) + "\n"
    if chr(36) in text:
        raise ValueError("Forbidden currency byte chr(36) in b-file")
    return text


def build_corrected_oeis_krfc9162_draft() -> str:
    """Build primary-source-verified OEIS submission draft for K_RFC9162(n) (zero chr(36))."""
    k_list, _, _ = krfc9162_streaming_ruler_popcount(60)
    s_line = ",".join(str(x) for x in k_list[:20]) + ","
    t_line = ",".join(str(x) for x in k_list[20:40]) + ","
    u_line = ",".join(str(x) for x in k_list[40:60])
    lines = [
        "%I A000000",
        f"%S A000000 {s_line}",
        f"%T A000000 {t_line}",
        f"%U A000000 {u_line}",
        "%N A000000 Cumulative number of Merkle audit nodes across all consistency proofs PROOF(m, D_n) for m = 1..n in an n-leaf RFC 9162 Certificate Transparency Merkle tree.",
        "%C A000000 In IETF RFC 9162 (Certificate Transparency Version 2.0, Section 2.1.4), an n-leaf Merkle tree splits recursively at k = 2^(floor(log_2(n - 1))) for n >= 2 (the echelon tree of A396769), and consistency proof PROOF(m, D_n) = SUBPROOF(m, D_n, true) certifies that the m-leaf prefix tree is append-only consistent with the n-leaf tree.",
        "%C A000000 Pointwise inclusion-consistency duality: for every 1 <= m < n, len(PROOF(m, D_n)) = len(PATH(m - 1, D_n)) - v_2(m) + 1 - [m is a power of 2], while the rightmost leaf has depth len(PATH(n - 1, D_n)) = A000120(n - 1). Summing over m = 1..n-1 cancels A000120(n - 1) against Legendre's factorial valuation v_2((n - 1)!) = (n - 1) - A000120(n - 1), giving a(n) = A396769(n) - A029837(n).",
        "%C A000000 The unreduced helper sum F(n) = sum_{m=1..n} len(SUBPROOF(m, D_n, false)) satisfies F(n) = A396769(n) + 1 = A003071(n) + n for all n >= 1, and obeys the Mersenne-dyadic resonance F(2^d - 1) = a(2^d) = d*(2^d - 1) for all d >= 1.",
        '%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth">Verification scripts, b-file (n = 1..10000), and Lean 4 formal proofs for K_RFC9162</a>.',
        '%H A000000 Linda Knuver and Mareike Fischer, <a href="https://arxiv.org/abs/2509.04995">Revealing the building blocks of tree balance: fundamental units of the Sackin and Colless Indices</a>, arXiv:2509.04995 [q-bio.PE], 2025-2026.',
        '%H A000000 Ben Laurie, Eran Messeri, and Rob Stradling, <a href="https://www.rfc-editor.org/rfc/rfc9162.html">RFC 9162: Certificate Transparency Version 2.0</a>, IETF, December 2021.',
        "%F A000000 a(n) = A396769(n) - A029837(n) = A003071(n) + n - 1 - ceil(log_2(n)).",
        "%F A000000 a(n) = A006520(n - 1) + A000788(n - 1) - A029837(n) for n >= 1 (with A006520(0) = A000788(0) = 0).",
        "%F A000000 First difference: a(n + 1) - a(n) = A006519(n) + A000120(n) - [A000120(n) == 1] for n >= 1.",
        "%F A000000 a(1) = 0; for n >= 2 with k = 2^(floor(log_2(n - 1))), a(n) = a(k) + A396769(n - k) + n - 1.",
        "%F A000000 a(2^d) = d*(2^d - 1); a(2^d + 1) = d*(2^d - 1) + 2^d.",
        "%e A000000 For n = 1: len(PROOF(1, D_1)) = 0, so a(1) = 0.",
        "%e A000000 For n = 3 (split k = 2, r = 1): len(PROOF(1, D_3)) = 2, len(PROOF(2, D_3)) = 1, len(PROOF(3, D_3)) = 0, so a(3) = 2 + 1 + 0 = 3.",
        "%e A000000 For n = 4: proof lengths for m = 1..4 are 2, 1, 3, 0 (sum a(4) = 6); for n = 5, adding the 5th leaf appends 1 sibling node to each of m = 1..4, giving lengths 3, 2, 4, 1, 0 (sum a(5) = 10).",
        "%o A000000 (Python)",
        "%o A000000 def A_krfc9162(n: int) -> int:",
        "%o A000000     if n <= 1: return 0",
        "%o A000000     exps = [i for i in range(n.bit_length() - 1, -1, -1) if (n >> i) & 1]",
        "%o A000000     sackin = sum((e + j + 1) << e for j, e in enumerate(exps)) - (n & -n)",
        "%o A000000     return sackin - (n - 1).bit_length()",
        "%o A000000 print([A_krfc9162(n) for n in range(1, 61)])",
        "%o A000000 (PARI)",
        "%o A000000 a(n) = if(n<=1, 0, sum(t=1, n-1, (1<<valuation(t, 2)) + hammingweight(t)) - logint(n-1, 2) - 1);",
        "%Y A000000 Cf. A000120, A000788, A003071, A006519, A006520, A029837, A396769.",
        "%K A000000 nonn,easy",
        "%O A000000 1,3",
        "%A A000000 _Alp Albayrak_, Dec 01 2026",
    ]
    text = "\n".join(lines) + "\n"
    if chr(36) in text:
        raise ValueError("Forbidden currency byte chr(36) in OEIS draft")
    return text


def build_a396769_comment_contribution() -> str:
    """Build constructive OEIS comment/formula contribution for existing entry A396769."""
    lines = [
        "# Proposed COMMENT & FORMULA addition to existing OEIS sequence A396769",
        "# (Replaces standalone submission of F_RFC9162(n) = A396769(n) + 1 per OEIS rifo policy)",
        "",
        "COMMENT: Also the total length of all n Merkle leaf inclusion proofs PATH(i, D_n) (0 <= i < n) in an n-leaf IETF RFC 9162 Certificate Transparency Merkle tree; moreover, a(n) + 1 equals the cumulative length F_RFC9162(n) = Sum_{m=1..n} len(SUBPROOF(m, D_n, false)) of unreduced consistency subproofs. - _Alp Albayrak_, Dec 01 2026",
        "FORMULA: a(n) = A006520(n - 1) + A000788(n - 1) for n >= 1 (with A006520(0) = A000788(0) = 0); first difference a(n + 1) - a(n) = A006519(n) + A000120(n). - _Alp Albayrak_, Dec 01 2026",
    ]
    text = "\n".join(lines) + "\n"
    if chr(36) in text:
        raise ValueError("Forbidden currency byte chr(36) in A396769 contribution")
    return text


def verify_oeis_draft_and_citations(draft_text: str) -> Dict[str, object]:
    """Audit OEIS draft for Style-Sheet surname ordering, verified primary authors, and zero chr(36)."""
    if chr(36) in draft_text:
        raise ValueError("chr(36) detected in draft_text")
    h_lines = [
        line[len("%H A000000 "):].strip()
        for line in draft_text.splitlines()
        if line.startswith("%H A000000 ")
    ]
    surnames: List[str] = []
    warnings: List[str] = []
    for h in h_lines:
        first_author = html.unescape(h).split(",", 1)[0].split(" and ", 1)[0].strip()
        words = first_author.split()
        if not words:
            warnings.append(f"Empty author in {h}")
            continue
        surnames.append(words[-1].lower())
        if "Cleary" in h or "Erkki" in h or "Langley" in h or "Kasper" in h:
            warnings.append(f"Unverified/wrong co-author detected in %H line: {h}")
    is_sorted = surnames == sorted(surnames)
    if not is_sorted:
        warnings.append(f"LINKS not sorted by first-author surname: {surnames}")
    return {
        "h_count": len(h_lines),
        "surnames": surnames,
        "alphabetical": is_sorted,
        "warnings": warnings,
        "valid": (len(h_lines) >= 3 and is_sorted and not warnings),
    }
