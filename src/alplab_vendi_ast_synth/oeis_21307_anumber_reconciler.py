# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Fail-closed OEIS A-number live reconciler, draft-vs-published classifier,
and dual-table PG17 synchronization planner for `OEIS-21307-BBE819-1`
and `YAYIN-OEIS-21307-BBE819-1` (Threshold-5 Set Cover Decision-Sparsifier GF(2) Rank).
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
YAYIN_ID = "YAYIN-OEIS-21307-BBE819-1"
SOURCE_PACKAGE_CODE = "SAAT-fsporkulubu9-202612060005"
CARBON_REFEREE_SHA256 = "4b726d0bec527a1b86cc41494d598b7601bab96c430060393911f2d600bc226e"
NEON_REFEREE_SHA256 = "d6cea8f61577ba122546d5457a9b220dd8a17ec2e6e25032f200d732c9635a53"
EXPECTED_H5_TO_H16: Tuple[int, ...] = (
    1, 2, 8, 16, 46, 92, 232, 464, 1094, 2188, 4960, 9920
)
EXPECTED_TERMS_SHA256 = "eac0fa63869145b5440591fa64085ae1c1a6ab02079fccccb1b07746eaf84a06"
EXPECTED_ODD_BISECTION: Tuple[int, ...] = (1, 8, 46, 232, 1094, 4960, 21932)
FORBIDDEN_NEIGHBOR_ANUMBERS = frozenset(
    {"A000000", "A182542", "A001791", "A400028", "A400041", "A401861"}
)
UNPUBLISHED_OEIS_KEYWORDS = frozenset({"allocated", "draft", "uned"})
DEFAULT_USER_AGENT = (
    "Mozilla/5.0 (compatible; AlpLab-OEIS-Reconciler/1.1; +https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth)"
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


def classify_oeis_json_payload(payload: Any) -> Tuple[Optional[str], str]:
    """Classify `oeis.org/search?...&fmt=json` payload into `(a_number, state)` where state is
    `'PUBLISHED'`, `'DRAFT_IN_REVIEW'`, or `'PENDING_OEIS_SUBMISSION'`.
    """
    if payload is None:
        return None, "PENDING_OEIS_SUBMISSION"
    entries: Sequence[Mapping[str, Any]]
    if isinstance(payload, list):
        entries = [x for x in payload if isinstance(x, Mapping)]
    elif isinstance(payload, Mapping):
        raw_res = payload.get("results")
        entries = [x for x in raw_res if isinstance(x, Mapping)] if isinstance(raw_res, list) else []
    else:
        return None, "PENDING_OEIS_SUBMISSION"

    for entry in entries:
        num = entry.get("number")
        data_str = str(entry.get("data", ""))
        kw_str = str(entry.get("keyword", ""))
        if not isinstance(num, int):
            continue
        a_num = f"A{num:06d}" if num < 1000000 else f"A{num}"
        if not is_valid_assigned_anumber(a_num):
            continue
        if not terms_match_oeis_21307(parse_integer_csv(data_str)):
            continue
        kw_tokens = {tok.strip().lower() for tok in kw_str.split(",") if tok.strip()}
        if kw_tokens & UNPUBLISHED_OEIS_KEYWORDS:
            return a_num, "DRAFT_IN_REVIEW"
        return a_num, "PUBLISHED"
    return None, "PENDING_OEIS_SUBMISSION"


def extract_verified_anumber_from_oeis_json(payload: Any) -> Optional[str]:
    """Extract an assigned OEIS A-number from `oeis.org/search?...&fmt=json` payload iff published & terms match."""
    a_num, state = classify_oeis_json_payload(payload)
    if state == "PUBLISHED":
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
        "durum = 'GONDERILDI', "
        "ofset = 5, "
        "updated_at = NOW() "
        "WHERE aday_id = %s AND (oeis_a_numarasi IS NULL OR oeis_a_numarasi = %s)"
    )
    return sql, (a_number, candidate_id, a_number)


def build_pg17_dis_yayin_kapisi_upsert_plan(
    a_number: str,
    yayin_id: str = YAYIN_ID,
) -> Tuple[str, Tuple[str, ...]]:
    """Build parameterized SQL upsert plan moving `YAYIN-OEIS-21307-BBE819-1` to `YAYIMLANDI`."""
    _require(is_valid_assigned_anumber(a_number), f"Invalid or forbidden OEIS A-number: {a_number!r}")
    _require(bool(yayin_id and yayin_id.strip()), "yayin_id must be non-empty")
    oeis_url = f"https://oeis.org/{a_number}"
    title = (
        f"[{CANDIDATE_ID}] {a_number}: Exact GF(2)-rank of threshold-5 Set Cover "
        "decision-sparsifier matrix X_{h,5} (offset 5,2)"
    )
    sql = (
        "INSERT INTO public.alplab_dis_yayin_kapisi ("
        "yayin_id, kanal, eser_basligi, kaynak_paket_kodu, ureten_aile, icerik_sha256, "
        "carbon_onay, carbon_kod_sha256, carbon_kanit, "
        "neon_onay, neon_kod_sha256, neon_kanit, "
        "alp_onayi_gerekli, alp_onayladi, durum, dis_baglanti, created_at, updated_at"
        ") VALUES ("
        "%s, 'OEIS', %s, %s, 'carbon', %s, "
        "TRUE, %s, 'hakem_id=447', "
        "TRUE, %s, 'hakem_id=443', "
        "TRUE, TRUE, 'YAYIMLANDI', %s, NOW(), NOW()"
        ") ON CONFLICT (yayin_id) DO UPDATE SET "
        "eser_basligi = EXCLUDED.eser_basligi, "
        "alp_onayladi = TRUE, "
        "durum = 'YAYIMLANDI', "
        "dis_baglanti = EXCLUDED.dis_baglanti, "
        "updated_at = NOW()"
    )
    params = (
        yayin_id,
        title,
        SOURCE_PACKAGE_CODE,
        EXPECTED_TERMS_SHA256,
        CARBON_REFEREE_SHA256,
        NEON_REFEREE_SHA256,
        oeis_url,
    )
    return sql, params


def build_pg17_full_reconciliation_plan(
    a_number: str,
    candidate_id: str = CANDIDATE_ID,
    yayin_id: str = YAYIN_ID,
) -> Tuple[Tuple[str, Tuple[str, ...]], Tuple[str, Tuple[str, ...]]]:
    """Build atomic 2-statement parameterized SQL transaction for both PG17 tables."""
    aday_plan = build_pg17_anumber_update_plan(a_number, candidate_id)
    yayin_plan = build_pg17_dis_yayin_kapisi_upsert_plan(a_number, yayin_id)
    return aday_plan, yayin_plan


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


def check_live_oeis_assignment(timeout_sec: int = 15, check_draft_feed: bool = True) -> Dict[str, Any]:
    """Query live `oeis.org` JSON API (with `id:A182542` positive control) and `/draft` feed."""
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
    assigned, pub_state = classify_oeis_json_payload(seq_payload)

    draft_a_number: Optional[str] = None
    if assigned is None and check_draft_feed:
        req_draft = urllib.request.Request("https://oeis.org/draft", headers={"User-Agent": DEFAULT_USER_AGENT})
        with urllib.request.urlopen(req_draft, timeout=timeout_sec) as resp_draft:
            draft_txt = resp_draft.read().decode("utf-8", errors="replace")
        draft_a_number = extract_verified_anumber_from_draft_text(draft_txt)
        if draft_a_number is not None:
            pub_state = "DRAFT_IN_REVIEW"

    return {
        "candidate_id": CANDIDATE_ID,
        "yayin_id": YAYIN_ID,
        "positive_control_a182542_ok": True,
        "assigned_a_number": assigned if pub_state == "PUBLISHED" else None,
        "draft_a_number": assigned if pub_state == "DRAFT_IN_REVIEW" and assigned is not None else draft_a_number,
        "status": pub_state,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="OEIS-21307-BBE819-1 A-number & YAYIN-OEIS-21307-BBE819-1 live reconciler",
        allow_abbrev=False,
    )
    parser.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--check-live", action="store_true", help="Query live oeis.org JSON API and draft feed")
    parser.add_argument("--apply-pg17-dsn", type=str, default="", help="Optional PG17 DSN to apply published A-number")
    args = parser.parse_args(argv)

    report: Dict[str, Any] = {
        "candidate_id": CANDIDATE_ID,
        "yayin_id": YAYIN_ID,
        "readme_audit": audit_readme_setcover_r5_vitrin_sync(args.repo_root),
        "status": "LOCAL_SYNC_OK",
        "assigned_a_number": None,
        "draft_a_number": None,
        "pg17_updated": False,
    }
    if args.check_live:
        live = check_live_oeis_assignment()
        report.update(live)
        if live["status"] == "PUBLISHED" and live["assigned_a_number"] is not None and args.apply_pg17_dsn:
            import psycopg  # type: ignore[import-not-found]

            (sql_aday, params_aday), (sql_yayin, params_yayin) = build_pg17_full_reconciliation_plan(
                live["assigned_a_number"], CANDIDATE_ID, YAYIN_ID
            )
            with psycopg.connect(args.apply_pg17_dsn) as conn:
                with conn.cursor() as cur:
                    cur.execute(sql_aday, params_aday)
                    report["pg17_aday_rowcount"] = cur.rowcount
                    cur.execute(sql_yayin, params_yayin)
                    report["pg17_yayin_rowcount"] = cur.rowcount
                conn.commit()
            report["pg17_updated"] = True

    print(json.dumps(report, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
