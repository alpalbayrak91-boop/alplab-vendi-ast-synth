# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Fail-closed OEIS A-number live reconciler and README showcase parity verifier
for `OEIS-21307-BBE819-1` (Threshold-5 Set Cover Decision-Sparsifier GF(2) Rank).
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple
import urllib.request


CANDIDATE_ID = "OEIS-21307-BBE819-1"
EXPECTED_H5_TO_H16: Tuple[int, ...] = (
    1, 2, 8, 16, 46, 92, 232, 464, 1094, 2188, 4960, 9920
)
EXPECTED_TERMS_SHA256 = "eac0fa63869145b5440591fa64085ae1c1a6ab02079fccccb1b07746eaf84a06"
EXPECTED_ODD_BISECTION: Tuple[int, ...] = (1, 8, 46, 232, 1094, 4960, 21932)
FORBIDDEN_NEIGHBOR_ANUMBERS = frozenset({"A000000", "A182542", "A001791"})
DEFAULT_USER_AGENT = (
    "Mozilla/5.0 (compatible; AlpLab-OEIS-Reconciler/1.0; +https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth)"
)


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def is_valid_assigned_anumber(a_number: str) -> bool:
    """Validate canonical OEIS A-number (`A` followed by 6 or 7 digits, excluding placeholders/neighbors)."""
    if not isinstance(a_number, str) or not a_number.startswith("A"):
        return False
    digits = a_number[1:]
    if not (6 <= len(digits) <= 7 and digits.isdigit()):
        return False
    if a_number in FORBIDDEN_NEIGHBOR_ANUMBERS:
        return False
    return int(digits) >= 390000


def parse_integer_csv(raw_data: str) -> Tuple[int, ...]:
    """Parse comma/whitespace-separated integer terms from an OEIS `data` or `%S` string."""
    out: List[int] = []
    for tok in re.split(r"[,\s]+", (raw_data or "").strip()):
        if not tok:
            continue
        if tok.lstrip("-").isdigit():
            out.append(int(tok))
    return tuple(out)


def terms_match_oeis_21307(terms: Sequence[int]) -> bool:
    """Verify exact contiguous appearance of the 12-term `h = 5..16` witness (rejecting `1093` and `1092`)."""
    t = tuple(terms)
    m = len(EXPECTED_H5_TO_H16)
    if len(t) < m:
        return False
    for idx in range(len(t) - m + 1):
        if t[idx : idx + m] == EXPECTED_H5_TO_H16:
            return True
    return False


def canonical_terms_sha256(terms: Sequence[int] = EXPECTED_H5_TO_H16) -> str:
    """Compute canonical JSON SHA-256 digest matching `public.alplab_oeis_adaylari.terimler_sha256`."""
    blob = json.dumps(list(terms), separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(blob).hexdigest()


def extract_verified_anumber_from_oeis_json(payload: Any) -> Optional[str]:
    """Extract an assigned OEIS A-number from `oeis.org/search?...&fmt=json` payload iff terms match."""
    if payload is None:
        return None
    entries: Sequence[Mapping[str, Any]]
    if isinstance(payload, list):
        entries = [x for x in payload if isinstance(x, Mapping)]
    elif isinstance(payload, Mapping):
        raw_res = payload.get("results")
        entries = [x for x in raw_res if isinstance(x, Mapping)] if isinstance(raw_res, list) else []
    else:
        return None

    for entry in entries:
        num = entry.get("number")
        data_str = str(entry.get("data", ""))
        if not isinstance(num, int):
            continue
        a_num = f"A{num:06d}" if num < 1000000 else f"A{num}"
        if not is_valid_assigned_anumber(a_num):
            continue
        if terms_match_oeis_21307(parse_integer_csv(data_str)):
            return a_num
    return None


def extract_verified_anumber_from_draft_text(draft_text: str) -> Optional[str]:
    """Extract an assigned OEIS draft A-number from `%I Axxxxxx` / `%S Axxxxxx ...` blocks."""
    if not draft_text:
        return None
    for match in re.finditer(r"%S\s+(A\d{6,7})\s+([0-9,\s-]+)", draft_text):
        a_num = match.group(1)
        seq_terms = parse_integer_csv(match.group(2))
        if is_valid_assigned_anumber(a_num) and terms_match_oeis_21307(seq_terms):
            return a_num
    return None


def build_pg17_anumber_update_plan(
    a_number: str,
    candidate_id: str = CANDIDATE_ID,
) -> Tuple[str, Tuple[str, str, str]]:
    """Build parameterized SQL update plan for `public.alplab_oeis_adaylari.oeis_a_numarasi`."""
    _require(is_valid_assigned_anumber(a_number), f"Invalid or forbidden OEIS A-number: {a_number!r}")
    _require(bool(candidate_id and candidate_id.strip()), "candidate_id must be non-empty")
    sql = (
        "UPDATE public.alplab_oeis_adaylari "
        "SET oeis_a_numarasi = %s, "
        "gonderim_tarihi = COALESCE(gonderim_tarihi, NOW()), "
        "updated_at = NOW() "
        "WHERE aday_id = %s AND (oeis_a_numarasi IS NULL OR oeis_a_numarasi = %s)"
    )
    return sql, (a_number, candidate_id, a_number)


def audit_readme_setcover_r5_vitrin_sync(repo_root: Path) -> Dict[str, Any]:
    """Verify that `README.md` contains the Set Cover `C_3`-carry GF(2) engine & Vendi `VS_2` showcase row."""
    readme_path = repo_root / "README.md"
    raw = readme_path.read_bytes()
    text = raw.decode("utf-8")
    required_tokens = (
        "setcover_r5_c3_carry_verifier.py",
        "rank_c3_carry_module",
        "select_diverse_setcover_r5_ast_engines",
        "105658802704000 / 47774964247249",
        "SetCoverR5C3CarryAndTrifurcation.lean",
        "OEIS-21307-BBE819-1",
    )
    missing = [tok for tok in required_tokens if tok not in text]
    _require(not missing, f"README.md missing SetCover-R5 showcase tokens: {missing}")
    _require(raw.count(36) == 0, "README.md must contain zero ASCII-36 bytes")
    return {
        "readme_synced": True,
        "chr36_count": 0,
        "verified_tokens": list(required_tokens),
        "terms_sha256": canonical_terms_sha256(),
    }


def check_live_oeis_assignment(timeout_sec: int = 15) -> Dict[str, Any]:
    """Query live `oeis.org` JSON API (with `id:A182542` positive control) for `OEIS-21307-BBE819-1`."""
    ctrl_url = "https://oeis.org/search?q=id:A182542&fmt=json"
    seq_q = ",".join(str(x) for x in EXPECTED_H5_TO_H16)
    seq_url = f"https://oeis.org/search?q={seq_q}&fmt=json"

    req_ctrl = urllib.request.Request(ctrl_url, headers={"User-Agent": DEFAULT_USER_AGENT})
    with urllib.request.urlopen(req_ctrl, timeout=timeout_sec) as resp_ctrl:
        ctrl_payload = json.loads(resp_ctrl.read().decode("utf-8"))
    ctrl_ok = isinstance(ctrl_payload, list) and any(
        isinstance(x, Mapping) and x.get("number") == 182542 for x in ctrl_payload
    )
    _require(ctrl_ok, "Live OEIS positive control id:A182542 failed")

    req_seq = urllib.request.Request(seq_url, headers={"User-Agent": DEFAULT_USER_AGENT})
    with urllib.request.urlopen(req_seq, timeout=timeout_sec) as resp_seq:
        seq_payload = json.loads(resp_seq.read().decode("utf-8"))
    assigned = extract_verified_anumber_from_oeis_json(seq_payload)

    return {
        "candidate_id": CANDIDATE_ID,
        "positive_control_a182542_ok": True,
        "assigned_a_number": assigned,
        "status": "ASSIGNED" if assigned is not None else "PENDING_OEIS_SUBMISSION",
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="OEIS-21307-BBE819-1 A-number reconciler and README vitrin parity check",
        allow_abbrev=False,
    )
    parser.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--check-live", action="store_true", help="Query live oeis.org JSON API")
    parser.add_argument("--apply-pg17-dsn", type=str, default="", help="Optional PG17 DSN to apply assigned A-number")
    args = parser.parse_args(argv)

    report: Dict[str, Any] = {
        "candidate_id": CANDIDATE_ID,
        "readme_audit": audit_readme_setcover_r5_vitrin_sync(args.repo_root),
        "status": "LOCAL_SYNC_OK",
        "assigned_a_number": None,
        "pg17_updated": False,
    }
    if args.check_live:
        live = check_live_oeis_assignment()
        report.update(live)
        if live["assigned_a_number"] is not None and args.apply_pg17_dsn:
            import psycopg  # type: ignore[import-not-found]

            sql, params = build_pg17_anumber_update_plan(live["assigned_a_number"], CANDIDATE_ID)
            with psycopg.connect(args.apply_pg17_dsn) as conn:
                with conn.cursor() as cur:
                    cur.execute(sql, params)
                    report["pg17_rowcount"] = cur.rowcount
                conn.commit()
            report["pg17_updated"] = True

    print(json.dumps(report, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
