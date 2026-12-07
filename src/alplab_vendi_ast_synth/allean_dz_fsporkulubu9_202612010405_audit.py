"""ALLEAN Audit Reconciliation & KONU-4 Exact Verifier (ALLEAN-DZ-SAAT-fsporkulubu9-202612010405)."""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path
from typing import Dict, List, Tuple


COMMIT_PROVENANCE: Dict[str, Dict[str, object]] = {
    "d005ab102755140e6eb02fcad787bd833a6b3764": {
        "repo": "alpalbayrak91-boop/extraction-gym",
        "commit_url": "https://github.com/alpalbayrak91-boop/extraction-gym/commit/d005ab102755140e6eb02fcad787bd833a6b3764",
        "committed_at_utc": "2026-12-01T04:40:31Z",
        "parent_sha": "903ba0f818b50608fe20ae9e0f03c35cb27bc50a",
        "original_branch": "feat/tw4-dp-coupled-dag-v710",
        "current_status": "ORPHANED_ON_GITHUB_AFTER_REWRITE",
        "superseded_by": [
            "5c525dc56bbab466ea838da209ee0614777bb27a",
            "c1647cc76abe8b788f98d108c49877f46c13d62c",
        ],
        "files_changed": [
            "src/extract/mod.rs",
            "src/extract/tw4_dp_coupled_dag.rs",
            "src/main.rs",
        ],
        "additions": 2761,
        "deletions": 0,
    },
    "5babe4eb8557b53c8b73d16e4cff60d462ce8db7": {
        "repo": "alpalbayrak91-boop/formal-conjectures",
        "commit_url": "https://github.com/alpalbayrak91-boop/formal-conjectures/commit/5babe4eb8557b53c8b73d16e4cff60d462ce8db7",
        "committed_at_utc": "2026-12-01T04:52:07Z",
        "current_status": "LIVE_HTTP_200",
    },
    "7d517075f8dd617c05f46e36b56dc7754359aa81": {
        "repo": "alpalbayrak91-boop/alplab-vendi-ast-synth",
        "commit_url": "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth/commit/7d517075f8dd617c05f46e36b56dc7754359aa81",
        "committed_at_utc": "2026-12-01T05:04:54Z",
        "current_status": "LIVE_HTTP_200",
    },
}


def eisen_conj(z: Tuple[int, int]) -> Tuple[int, int]:
    a, b = z
    return (a - b, -b)


def eisen_add(x: Tuple[int, int], y: Tuple[int, int]) -> Tuple[int, int]:
    return (x[0] + y[0], x[1] + y[1])


def eisen_mul(x: Tuple[int, int], y: Tuple[int, int]) -> Tuple[int, int]:
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def eisen_norm_sq(z: Tuple[int, int]) -> int:
    a, b = z
    return a * a - a * b + b * b


def verify_d2_tetrahedral_sic_povm() -> Dict[str, object]:
    omega_pows = [(1, 0), (0, 1), (-1, -1)]
    diag: List[int] = []
    off_diag: List[int] = []
    total_scaled9 = 0
    for i in range(4):
        for j in range(4):
            if i == 0 and j == 0:
                ov9 = 9
            elif i == 0 or j == 0:
                ov9 = 3
            else:
                prod = eisen_mul(eisen_conj(omega_pows[i - 1]), omega_pows[j - 1])
                inner = (1 + 2 * prod[0], 2 * prod[1])
                ov9 = eisen_norm_sq(inner)
            total_scaled9 += ov9
            if i == j:
                diag.append(ov9)
            else:
                off_diag.append(ov9)
    return {
        "d": 2,
        "num_vectors": 4,
        "ordered_distinct_pairs": len(off_diag),
        "all_normalized": all(v == 9 for v in diag),
        "all_pairwise_one_third": all(v == 3 for v in off_diag),
        "tight_frame_total_scaled9": total_scaled9,
        "tight_frame_exact": Fraction(total_scaled9, 9) == Fraction(8, 1),
    }


def verify_d3_hesse_sic_povm() -> Dict[str, object]:
    phases = {0: (-1, 0), 1: (0, -1), 2: (1, 1)}
    zero = (0, 0)
    one = (1, 0)
    vecs = []
    for idx in range(9):
        b, u = divmod(idx, 3)
        p = phases[u]
        if b == 0:
            vecs.append((zero, one, p))
        elif b == 1:
            vecs.append((p, zero, one))
        else:
            vecs.append((one, p, zero))
    diag: List[int] = []
    off_diag: List[int] = []
    total_scaled4 = 0
    for i in range(9):
        for j in range(9):
            acc = (0, 0)
            for k in range(3):
                acc = eisen_add(acc, eisen_mul(eisen_conj(vecs[i][k]), vecs[j][k]))
            ov4 = eisen_norm_sq(acc)
            total_scaled4 += ov4
            if i == j:
                diag.append(ov4)
            else:
                off_diag.append(ov4)
    return {
        "d": 3,
        "num_vectors": 9,
        "ordered_distinct_pairs": len(off_diag),
        "all_normalized": all(v == 4 for v in diag),
        "all_pairwise_one_fourth": all(v == 1 for v in off_diag),
        "tight_frame_total_scaled4": total_scaled4,
        "tight_frame_exact": Fraction(total_scaled4, 4) == Fraction(27, 1),
    }


def verify_welch_universal_range(d_min: int = 2, d_max: int = 20) -> Dict[str, object]:
    checked = []
    for d in range(d_min, d_max + 1):
        n = d * d
        c = Fraction(n * n // d - n, n * (n - 1))
        assert c == Fraction(1, d + 1)
        assert n + n * (n - 1) * c == Fraction(d ** 3, 1)
        checked.append(d)
    return {"d_min": d_min, "d_max": d_max, "count": len(checked), "all_match_1_over_d_plus_1": True}


def count_ordinary_and_rich_lines(pts: List[Tuple[int, int]]) -> Dict[str, object]:
    n = len(pts)
    lines: Dict[Tuple[int, ...], int] = {}
    for i in range(n):
        for j in range(i + 1, n):
            x1, y1 = pts[i]
            x2, y2 = pts[j]
            collinear_set = tuple(
                k for k in range(n)
                if (x2 - x1) * (pts[k][1] - y1) - (y2 - y1) * (pts[k][0] - x1) == 0
            )
            lines[collinear_set] = len(collinear_set)
    ordinary = [ln for ln, sz in lines.items() if sz == 2]
    rich = [ln for ln, sz in lines.items() if sz >= 3]
    pair_sum = sum(sz * (sz - 1) // 2 for sz in lines.values())
    return {
        "n": n,
        "total_lines": len(lines),
        "ordinary_lines": len(ordinary),
        "rich_lines": len(rich),
        "pair_sum_matches_nC2": pair_sum == n * (n - 1) // 2,
    }


def audit_exgym_v730_receipt(receipt_path: Path) -> Dict[str, object]:
    data = json.loads(receipt_path.read_text(encoding="utf-8"))
    errors = data.get("errors", [])
    tw4_errs = [e for e in errors if isinstance(e, list) and len(e) >= 1 and e[0] == "tw4-dp-coupled-dag"]
    fg_errs = [e for e in errors if isinstance(e, list) and len(e) >= 1 and e[0] == "faster-greedy-dag"]
    reported_tw4_errors = data.get("total_tw4_errors")
    return {
        "total_files": data.get("total_files"),
        "std_plus_lean_egg": data.get("std_files", 0) + data.get("lean_egg_files", 0),
        "total_errors_reported": data.get("total_errors"),
        "errors_list_len": len(errors),
        "fg_errors_in_list": len(fg_errs),
        "tw4_errors_in_list": len(tw4_errs),
        "reported_total_tw4_errors": reported_tw4_errors,
        "tw4_error_field_discrepancy_detected": reported_tw4_errors != len(tw4_errs),
    }


def run_audit(workspace_root: Path | None = None) -> Dict[str, object]:
    quad6 = [(0, 0), (4, 0), (6, 0), (0, 6), (0, 8), (2, 4)]
    km7 = [(0, 0), (6, 0), (0, 6), (3, 0), (3, 3), (0, 3), (2, 2)]
    out = {
        "paket_kodu": "ALLEAN-DZ-SAAT-fsporkulubu9-202612010405",
        "commit_provenance": COMMIT_PROVENANCE,
        "oqp23_d2_tetrahedral": verify_d2_tetrahedral_sic_povm(),
        "oqp23_d3_hesse": verify_d3_hesse_sic_povm(),
        "oqp23_welch_d2_to_d20": verify_welch_universal_range(2, 20),
        "erdos210_n6_quad": count_ordinary_and_rich_lines(quad6),
        "erdos210_n7_kelly_moser": count_ordinary_and_rich_lines(km7),
    }
    canon = json.dumps(out, sort_keys=True, separators=(",", ":"))
    out["sha256"] = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return out


if __name__ == "__main__":
    print(json.dumps(run_audit(), indent=2))
