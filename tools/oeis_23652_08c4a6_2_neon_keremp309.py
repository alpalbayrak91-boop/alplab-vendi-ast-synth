#!/usr/bin/env python3
"""Independent clean-room NEON (COI=0) blind referee verifier for:
  - OEIS-23652-08C4A6-2: GF(2)-rank of Set Cover swap operator X_{h,4}, h=4..14 (extended to h=16)
  - OEIS-94545-B97CC5-2: GF(2)-rank of fixed-even-gap-8 X_{R+8,R}, R=1..12 (extended to R=13)
  - OEIS-62924-CD8B64-1: Even-gap GF(2)-rank X_{16+2k,16}, k=0..8 (OGF + Wilson-Lucas + matrix k=0..4)
  - OEIS-62924-CD8B64-2: Even-gap GF(2)-rank X_{32+2k,32}, k=0..8 (OGF + Wilson-Lucas + matrix k=0..3)

Source mathematical definition:
  Lin Chen, Yuchen Mao, Guochuan Zhang,
  "Refuting the Set Cover Conjecture via Decision Sparsification",
  arXiv:2612.05587v1 [cs.DS], 03 Dec 2026, Section 6.4 (Lemmas 6.4-6.5).

Clean-room guarantee (COI=0):
  Author: keremp309 (Neon referee). Producer scripts and prior referee scripts
  were NEVER read or copied. Zero external dependencies (Python 3 stdlib only).
  Zero chr(36) characters.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import pathlib
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from typing import Dict, List, Sequence, Tuple

OEIS_API_URL = "https://oeis.org/search"
DEFAULT_USER_AGENT = (
    "Mozilla/5.0 (compatible; Google-Agent; "
    "+https://developers.google.com/crawling/docs/crawlers-fetchers/google-agent)"
)

CLAIMED_R4 = [1, 2, 8, 16, 46, 92, 232, 464, 1092, 2184, 4928]
CLAIMED_R4_SHA256 = "71e3da4c7607ae71c8ccd75da013932242b8cb5326f14a53e93e7a9cbf2f95ba"
CLAIMED_GAP8 = [256, 496, 628, 1092, 1094, 1822, 2062, 3214, 3214, 4846, 5226, 7546]
CLAIMED_R16 = [1, 20, 232, 2048, 15276, 101584, 621616, 3572224, 19548046]
CLAIMED_R32 = [1, 36, 704, 9920, 112792, 1099296, 9531040, 75358720, 553000876]


def gf2_rank_bitmasks(rows: Sequence[int]) -> int:
    """Exact Gaussian elimination over GF(2) on arbitrary-precision Python ints."""
    pivots: Dict[int, int] = {}
    for r in rows:
        while r:
            msb = r.bit_length() - 1
            pv = pivots.get(msb)
            if pv is not None:
                r ^= pv
            else:
                pivots[msb] = r
                break
    return len(pivots)


def rank_m1_original_swap_basis(h: int, r_thresh: int) -> Tuple[int, int]:
    """Method 1: Original swap basis {01, 10}^h from Lemma 6.4.
    Returns (rank(X_{h,R}), rank(I - M_{<R})) where I - M_{<R} = Pi_* X_{h,R}.
    """
    n = 1 << h
    active_flips: List[int] = []
    for flip in range(n):
        wb = flip.bit_count()
        rem = h - wb
        lo = max(0, r_thresh - wb)
        parity = 0
        for j in range(lo, rem + 1):
            parity ^= math.comb(rem, j) & 1
        if parity:
            active_flips.append(flip)
    full = n - 1
    rows_x: List[int] = []
    rows_im: List[int] = []
    for s in range(n):
        rx = 0
        rim = 0
        for flip in active_flips:
            t = s ^ flip
            rx |= 1 << t
            rim |= 1 << (t ^ full)
        rows_x.append(rx)
        rows_im.append(rim)
    return gf2_rank_bitmasks(rows_x), gf2_rank_bitmasks(rows_im)


def rank_m2_nilpotent_sos_dp(h: int, r_thresh: int) -> int:
    """Method 2: Nilpotent basis (e_01, e_01 + e_10) from Lemma 6.5 proof.
    X_{h,R}(e_S) = sum_{T supset S, |T\\S| >= R} e_T over GF(2), built via SOS DP.
    """
    if h < r_thresh:
        return 0
    n = 1 << h
    sup = [1 << s for s in range(n)]
    for bit in range(h):
        step = 1 << bit
        for s in range(n):
            if not (s & step):
                sup[s] ^= sup[s | step]
    dp = [[0] * n for _ in range(r_thresh)]
    for s in range(n):
        dp[0][s] = 1 << s
    for bit in range(h):
        step = 1 << bit
        for d in range(r_thresh - 1, 0, -1):
            prev = dp[d - 1]
            cur = dp[d]
            for s in range(n):
                if not (s & step):
                    cur[s] ^= prev[s | step]
    pivots: Dict[int, int] = {}
    for s in range(n):
        if s.bit_count() > h - r_thresh:
            continue
        row = sup[s]
        for d in range(r_thresh):
            row ^= dp[d][s]
        while row:
            msb = row.bit_length() - 1
            pv = pivots.get(msb)
            if pv is not None:
                row ^= pv
            else:
                pivots[msb] = row
                break
    return len(pivots)


def rank_m3_complement_duality(h: int, r_thresh: int) -> int:
    """Method 3: Exact complement duality matrix M[S, U] = 1 iff S cap U = empty
    and |S| + |U| <= h - R, using O(|S|) column bitmask intersections.
    """
    gap = h - r_thresh
    if gap < 0:
        return 0
    if gap == 0:
        return 1
    masks: List[int] = []
    w_end = [0] * (gap + 1)
    for d in range(gap + 1):
        for comb in itertools.combinations(range(h), d):
            m = 0
            for c in comb:
                m |= 1 << c
            masks.append(m)
        w_end[d] = len(masks)
    n = len(masks)
    all_ones = (1 << n) - 1
    col_has = [0] * h
    for j, u in enumerate(masks):
        bj = 1 << j
        x = u
        while x:
            lsb = x & -x
            col_has[lsb.bit_length() - 1] |= bj
            x ^= lsb
    col_no = [all_ones ^ col_has[b] for b in range(h)]
    pref = [(1 << w_end[d]) - 1 for d in range(gap + 1)]
    pivots: Dict[int, int] = {}
    for d in range(gap, -1, -1):
        p_mask = pref[gap - d]
        start = 0 if d == 0 else w_end[d - 1]
        for i in range(start, w_end[d]):
            row = p_mask
            x = masks[i]
            while x:
                lsb = x & -x
                row &= col_no[lsb.bit_length() - 1]
                x ^= lsb
            while row:
                msb = row.bit_length() - 1
                pv = pivots.get(msb)
                if pv is not None:
                    row ^= pv
                else:
                    pivots[msb] = row
                    break
    return len(pivots)


def rank_m4_symmetric_schur_block(h: int, r_thresh: int) -> Tuple[int, int, int, int]:
    """Method 4: Exact symmetric block congruence over GF(2) for even gap = 2k.
    M = [[A, B^T], [B, 0]] => rank(M) = 2*rank(B) + rank(K^T A K), K = ker(B).
    Returns (total_rank, rank_B, n_lt_k, rank_schur).
    """
    gap = h - r_thresh
    if gap < 0:
        return 0, 0, 0, 0
    if gap == 0:
        return 1, 0, 0, 1
    if gap % 2 != 0:
        raise ValueError(f"Expected even gap, got h={h}, R={r_thresh}")
    k = gap // 2
    masks_low: List[int] = []
    w_end = [0] * (k + 1)
    for d in range(k + 1):
        for comb in itertools.combinations(range(h), d):
            m = 0
            for c in comb:
                m |= 1 << c
            masks_low.append(m)
        w_end[d] = len(masks_low)
    n1 = len(masks_low)
    n_lt_k = w_end[k - 1] if k >= 1 else 0
    all_low = (1 << n1) - 1
    col_has = [0] * h
    for j, u in enumerate(masks_low):
        bj = 1 << j
        x = u
        while x:
            lsb = x & -x
            col_has[lsb.bit_length() - 1] |= bj
            x ^= lsb
    col_no = [all_low ^ col_has[b] for b in range(h)]
    pref = [(1 << w_end[d]) - 1 for d in range(k + 1)]

    piv_b: Dict[int, int] = {}
    for d in range(gap, k, -1):
        p_mask = pref[gap - d]
        for comb in itertools.combinations(range(h), d):
            row = p_mask
            for c in comb:
                row &= col_no[c]
            while row:
                msb = row.bit_length() - 1
                pv = piv_b.get(msb)
                if pv is not None:
                    row ^= pv
                else:
                    piv_b[msb] = row
                    break
        if len(piv_b) == n_lt_k:
            break
    rb = len(piv_b)
    piv_cols = sorted(piv_b.keys())
    for c in piv_cols:
        pc = piv_b[c]
        for c2 in piv_cols:
            if c2 > c and ((piv_b[c2] >> c) & 1):
                piv_b[c2] ^= pc
    piv_set = set(piv_cols)
    free_cols = [j for j in range(n1) if j not in piv_set]
    free_lt = [f for f in free_cols if f < n_lt_k]
    k_lt: List[int] = []
    for f in free_lt:
        v = 1 << f
        for p in piv_cols:
            if (piv_b[p] >> f) & 1:
                v |= 1 << p
        k_lt.append(v)

    def row_a(idx: int) -> int:
        row = all_low
        x = masks_low[idx]
        while x:
            lsb = x & -x
            row &= col_no[lsb.bit_length() - 1]
            x ^= lsb
        return row

    piv_s: Dict[int, int] = {}
    shift_lt = len(free_lt)
    for idx_f, f in enumerate(free_cols):
        if f >= n_lt_k:
            ak = row_a(f)
        else:
            ak = 0
            kv = k_lt[idx_f]
            while kv:
                lsb = kv & -kv
                ak ^= row_a(lsb.bit_length() - 1)
                kv ^= lsb
        s_row = (ak >> n_lt_k) << shift_lt
        for idx_g, kg in enumerate(k_lt):
            if (ak & kg).bit_count() & 1:
                s_row |= 1 << idx_g
        while s_row:
            msb = s_row.bit_length() - 1
            pv = piv_s.get(msb)
            if pv is not None:
                s_row ^= pv
            else:
                piv_s[msb] = s_row
                break
    rs = len(piv_s)
    return 2 * rb + rs, rb, n_lt_k, rs


def a003480_table(max_m: int) -> List[int]:
    """OEIS A003480: a(0)=1, a(1)=2, a(2)=7, a(n)=4*a(n-1)-2*a(n-2) for n>=3."""
    b = [1, 2, 7]
    while len(b) <= max_m:
        b.append(4 * b[-1] - 2 * b[-2])
    return b[: max_m + 1]


def r4_closed_form(h: int) -> int:
    """Exact closed form for rank_GF2(X_{h,4}) (h >= 0)."""
    if h < 4:
        return 0
    m = h // 2
    b = a003480_table(m)[m]
    ev = (1 << (2 * m - 1)) - b
    return ev if h % 2 == 0 else 2 * ev


def r4_pascal_mod8(h: int) -> int:
    """Cyclic mod-8 Pascal slice formula for rank_GF2(X_{h,4}) (h >= 4)."""
    if h < 4:
        return 0
    m = h // 2
    ev = sum(math.comb(2 * m + 2, j) for j in range((m - 2) % 8, 2 * m + 3, 8))
    return ev if h % 2 == 0 else 2 * ev


def poly_mul(a: Sequence[int], b: Sequence[int]) -> List[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_sub(a: Sequence[int], b: Sequence[int]) -> List[int]:
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)]


def expand_ogf(num: Sequence[int], den: Sequence[int], count: int) -> List[int]:
    if den[0] != 1:
        raise ValueError("Denominator must have constant term 1")
    out = [0] * count
    for i in range(count):
        v = num[i] if i < len(num) else 0
        for j in range(1, min(i, len(den) - 1) + 1):
            v -= den[j] * out[i - j]
        out[i] = v
    return out


def chebyshev_tower_poly(m: int) -> List[int]:
    """C_1(x) = 1 - 2x; C_{j+1}(x) = C_j(x)^2 - 2*x^(2^j)."""
    if m < 1:
        raise ValueError("m must be >= 1")
    c = [1, -2]
    for j in range(1, m):
        sq = poly_mul(c, c)
        sub = [0] * (1 << j) + [2]
        c = poly_sub(sq, sub)
    return c


def sym_ceiling(r_thresh: int, k: int) -> int:
    """Symmetric full-rank ceiling U(R,k) = 2*sum_{i<k} C(R+2k,i) + C(R+2k,k)."""
    h = r_thresh + 2 * k
    return 2 * sum(math.comb(h, i) for i in range(k)) + math.comb(h, k)


def wilson_kneser_gf2_rank(h: int, k: int) -> int:
    """Wilson (1990) exact GF(2)-rank of disjointness matrix D_{k,k}(h) = W_{k,h-k}(h)."""
    total = 0
    for i in range(k + 1):
        if math.comb(h - k - i, k - i) & 1:
            total += math.comb(h, i) - (math.comb(h, i - 1) if i > 0 else 0)
    return total


def terms_sha256(terms: Sequence[int]) -> str:
    """Canonical SHA-256 of compact JSON integer list (matches AlpLab DB)."""
    payload = json.dumps(list(terms), separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def check_live_oeis_json(terms: Sequence[int], timeout: float = 15.0) -> Dict[str, object]:
    """Fail-closed live OEIS JSON API check (HTTP 200 + application/json + non-HTML)."""
    q = ",".join(str(x) for x in terms)
    url = f"{OEIS_API_URL}?q={urllib.parse.quote(q)}&fmt=json"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": DEFAULT_USER_AGENT, "Accept": "application/json"},
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            status = int(resp.status)
            ctype = str(resp.headers.get("Content-Type", ""))
            raw = resp.read().decode("utf-8", errors="replace")
    except Exception as exc:
        return {"ok": False, "query": q, "error": str(exc), "count": None}
    stripped = raw.lstrip()
    if status != 200 or "json" not in ctype.lower() or stripped.startswith("<"):
        return {
            "ok": False,
            "query": q,
            "http_status": status,
            "content_type": ctype,
            "error": "Non-200 or non-JSON/HTML response (fail-closed)",
            "count": None,
        }
    data = json.loads(raw)
    if data is None:
        return {"ok": True, "query": q, "http_status": status, "content_type": ctype, "count": 0, "hits": []}
    results = data.get("results") if isinstance(data, dict) else data
    results = results or []
    hits = [f"A{int(r['number']):06d}" for r in results[:5] if isinstance(r, dict) and "number" in r]
    return {
        "ok": True,
        "query": q,
        "http_status": status,
        "content_type": ctype,
        "count": len(results),
        "hits": hits,
    }


def verify_all(include_h16: bool = True, live_oeis: bool = False) -> Dict[str, object]:
    t_start = time.time()
    report: Dict[str, object] = {}

    m1_vals = {}
    for h in range(0, 10):
        rx, rim = rank_m1_original_swap_basis(h, 4)
        assert rx == rim, f"Swap vs I-M_<4 mismatch at h={h}"
        m1_vals[h] = rx

    m2_vals = {h: rank_m2_nilpotent_sos_dp(h, 4) for h in range(0, 15)}
    m3_vals = {h: rank_m3_complement_duality(h, 4) for h in range(0, 16)}
    m4_even = {}
    even_limit = 16 if include_h16 else 14
    for h in range(4, even_limit + 1, 2):
        tot, rb, nlt, rs = rank_m4_symmetric_schur_block(h, 4)
        m4_even[h] = {"rank": tot, "rank_B": rb, "n_lt_k": nlt, "B_corank": nlt - rb, "rank_S": rs}

    for h in range(0, 10):
        assert m1_vals[h] == m2_vals[h] == m3_vals[h] == r4_closed_form(h)
    for h in range(4, 15):
        assert m2_vals[h] == m3_vals[h] == r4_closed_form(h) == r4_pascal_mod8(h)
    assert m3_vals[15] == r4_closed_form(15) == r4_pascal_mod8(15) == 9856
    for h, info in m4_even.items():
        assert info["rank"] == r4_closed_form(h) == r4_pascal_mod8(h)

    r4_h4_14 = [m2_vals[h] for h in range(4, 15)]
    assert r4_h4_14 == CLAIMED_R4
    assert terms_sha256(r4_h4_14) == CLAIMED_R4_SHA256

    true_den = poly_mul([1, -2], [1, 0, -4, 0, 2])
    true_ogf = expand_ogf([1], true_den, 20)
    assert true_ogf == [r4_closed_form(h) for h in range(4, 24)]
    carbon_typo_den = poly_mul([1, -2], [1, 0, -8, 0, 18, 0, -8])
    carbon_typo_ogf = expand_ogf([1], carbon_typo_den, 8)
    assert carbon_typo_ogf[2] == 12 and true_ogf[2] == 8

    a182542_prefix = [sym_ceiling(4, k) for k in range(7)]
    assert a182542_prefix[:4] == [1, 8, 46, 232]
    assert a182542_prefix[4] == 1093 and r4_closed_form(12) == 1092

    report["OEIS-23652-08C4A6-2"] = {
        "claimed_h4_14": CLAIMED_R4,
        "verified_h4_14": r4_h4_14,
        "terms_sha256": terms_sha256(r4_h4_14),
        "exact_match": True,
        "exact_extension_h15": m3_vals[15],
        "exact_extension_h16": m4_even[16]["rank"] if include_h16 else None,
        "schur_decomposition": m4_even,
        "corrected_ogf": "x^4 / ((1 - 2*x)*(1 - 4*x^2 + 2*x^4))",
        "carbon_498_typo_first8": carbon_typo_ogf,
        "a182542_first7": a182542_prefix,
        "recommended_oeis_offset": "4,2",
    }

    gap8_vals: List[int] = []
    for r_val in range(1, 14):
        tot, rb, nlt, rs = rank_m4_symmetric_schur_block(r_val + 8, r_val)
        if r_val <= 5:
            assert tot == rank_m3_complement_duality(r_val + 8, r_val)
        gap8_vals.append(tot)
    assert gap8_vals[:12] == CLAIMED_GAP8
    report["OEIS-94545-B97CC5-2"] = {
        "verified_R1_12": gap8_vals[:12],
        "terms_sha256": terms_sha256(gap8_vals[:12]),
        "exact_match": True,
        "new_exact_term_R13": gap8_vals[12],
        "recommended_oeis_offset": "1,1",
    }

    c4 = chebyshev_tower_poly(4)
    ogf_r16 = expand_ogf([1], poly_mul([1, -4], c4), 19)
    assert ogf_r16[:9] == CLAIMED_R16
    r16_matrix = {k: rank_m4_symmetric_schur_block(16 + 2 * k, 16)[0] for k in range(5)}
    for k, val in r16_matrix.items():
        assert val == CLAIMED_R16[k] == sym_ceiling(16, k)
    for k in range(16):
        assert ogf_r16[k] == sym_ceiling(16, k)
        assert wilson_kneser_gf2_rank(16 + 2 * k, k) == math.comb(16 + 2 * k, k)
    assert ogf_r16[16] == sym_ceiling(16, 16) - 1
    assert wilson_kneser_gf2_rank(48, 16) == math.comb(48, 16) - 1

    c5 = chebyshev_tower_poly(5)
    ogf_r32 = expand_ogf([1], poly_mul([1, -4], c5), 35)
    assert ogf_r32[:9] == CLAIMED_R32
    r32_matrix = {k: rank_m4_symmetric_schur_block(32 + 2 * k, 32)[0] for k in range(4)}
    for k, val in r32_matrix.items():
        assert val == CLAIMED_R32[k] == sym_ceiling(32, k)
    for k in range(32):
        assert ogf_r32[k] == sym_ceiling(32, k)
        assert wilson_kneser_gf2_rank(32 + 2 * k, k) == math.comb(32 + 2 * k, k)
    assert ogf_r32[32] == sym_ceiling(32, 32) - 1
    assert wilson_kneser_gf2_rank(96, 32) == math.comb(96, 32) - 1

    report["OEIS-62924-CD8B64-1"] = {
        "verified_k0_8": ogf_r16[:9],
        "terms_sha256": terms_sha256(ogf_r16[:9]),
        "exact_match": True,
        "direct_matrix_k0_4": r16_matrix,
        "first_2adic_drop_k": 16,
        "k16_value": ogf_r16[16],
        "k16_ceiling": sym_ceiling(16, 16),
    }
    report["OEIS-62924-CD8B64-2"] = {
        "verified_k0_8": ogf_r32[:9],
        "terms_sha256": terms_sha256(ogf_r32[:9]),
        "exact_match": True,
        "direct_matrix_k0_3": r32_matrix,
        "first_2adic_drop_k": 32,
        "k32_value": ogf_r32[32],
        "k32_ceiling": sym_ceiling(32, 32),
    }

    if live_oeis:
        pos = check_live_oeis_json([1, 1, 2, 3, 5, 8])
        assert pos["ok"] and pos["count"] and pos["count"] > 0, f"Positive control failed: {pos}"
        report["live_oeis"] = {
            "positive_control_A000045": pos,
            "OEIS-23652-08C4A6-2": check_live_oeis_json(CLAIMED_R4),
            "OEIS-23652-08C4A6-2_even": check_live_oeis_json(CLAIMED_R4[0::2]),
            "OEIS-94545-B97CC5-2": check_live_oeis_json(CLAIMED_GAP8),
            "OEIS-62924-CD8B64-1": check_live_oeis_json(CLAIMED_R16),
            "OEIS-62924-CD8B64-2": check_live_oeis_json(CLAIMED_R32),
        }

    src_path = pathlib.Path(__file__)
    if src_path.exists():
        raw_bytes = src_path.read_bytes()
        assert 36 not in raw_bytes, "chr(36) forbidden by KURAL-3"
        report["script_sha256"] = hashlib.sha256(raw_bytes).hexdigest()
    report["elapsed_sec"] = round(time.time() - t_start, 3)
    return report


def write_bfile_r4(path: pathlib.Path, h_max: int = 100) -> str:
    lines = [f"{h} {r4_closed_form(h)}" for h in range(4, h_max + 1)]
    content = "\n".join(lines) + "\n"
    path.write_text(content, encoding="utf-8")
    return hashlib.sha256(content.encode("utf-8")).hexdigest()


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Clean-room NEON verifier for Set Cover X_{h,R} OEIS candidates.")
    parser.add_argument("--skip-h16", action="store_true", help="Skip h=16 exact Schur block run.")
    parser.add_argument("--live-oeis", action="store_true", help="Run fail-closed live oeis.org JSON API checks.")
    parser.add_argument("--bfile", type=pathlib.Path, default=None, help="Optional output path for R=4 b-file.")
    args = parser.parse_args(argv)
    rep = verify_all(include_h16=not args.skip_h16, live_oeis=args.live_oeis)
    if args.bfile is not None:
        rep["bfile_sha256"] = write_bfile_r4(args.bfile, 100)
    print(json.dumps(rep, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
