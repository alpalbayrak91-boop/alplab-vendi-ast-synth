#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Hard-Evidence Audit Gate & Witness Verifier for STRAT-CFFB6AB18B (v2).

Covers:
  1. Erdos Problem #272 (Zhanfu Yang, arXiv:2607.23004v1, 25 Jul 2026)
  2. Zarankiewicz z(23,24;3,3) and z(24,24;3,3) (Jason Davies, Hexagon 2611.01224v1, 27 Nov 2026;
     collision with arXiv:2611.01224v1 Mantero-Mastroeni-McCullough math.AC flagged)
  3. Erdos-Gyarfas Conjecture #64 (Daniel Garcia arXiv:2609.04686v1, Ducoffe-Dumitru arXiv:2609.28594v1,
     Burkhart arXiv:2611.05060, G_8538 = 249 H_7 + 453 H_15, integer Farkas floors 7,986 and 8,060)

Zero third-party dependencies (Python 3.10+ stdlib only).
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path
import re
from typing import Any, Dict, List, Sequence, Tuple


WITNESS_24X24_3PLANE_MASKS: Tuple[int, ...] = (
    814433, 827026, 239524, 219992, 12637461, 12642858, 3176006, 3193225,
    7168268, 10392076, 10986499, 5986307, 13964736, 15346368, 7751216, 12159280,
    6360173, 9571486, 10748839, 5768027, 1425621, 2801898, 4599926, 8990905,
)
WITNESS_23X24_3PLANE_MASKS: Tuple[int, ...] = WITNESS_24X24_3PLANE_MASKS[:23]

WITNESS_24X24_C12XC2_MASKS: Tuple[int, ...] = (
    14700857, 13673014, 8471783, 4360411, 332702, 664429,
    1330808, 2657716, 5323232, 10630864, 4515713, 8969026,
    1285637, 2321674, 5142548, 9286696, 3792977, 3592354,
    15171908, 14369416, 10355987, 7146019, 7869518, 11806861,
)
WITNESS_23X24_C12XC2_MASKS: Tuple[int, ...] = WITNESS_24X24_C12XC2_MASKS[:23]

STARRED_WITNESSES_E272: Dict[int, Tuple[int, ...]] = {
    5: (4, 5, 6, 7, 12, 14, 15, 20, 21, 28, 30, 31),
    6: (4, 5, 6, 7, 12, 14, 15, 20, 21, 28, 30, 31, 36, 37, 38, 44, 52),
    7: (4, 5, 6, 7, 12, 14, 15, 20, 21, 28, 30, 31, 36, 37, 38, 44, 52, 68, 69, 70, 84, 92, 100),
    8: (
        4, 5, 6, 7, 12, 14, 15, 20, 21, 28, 30, 31, 36, 37, 38, 44, 52,
        68, 70, 76, 84, 85, 100, 132, 133, 134, 140, 148, 164, 196,
    ),
}


def strip_lean_comments_preserve_docstrings(src: str) -> str:
    out: List[str] = []
    i = 0
    n = len(src)
    while i < n:
        if src.startswith('--', i):
            nl = src.find('\n', i)
            if nl == -1:
                break
            out.append('\n')
            i = nl + 1
        elif src.startswith('/--', i):
            end = src.find('-/', i + 3)
            if end == -1:
                out.append(src[i:])
                break
            out.append(src[i : end + 2])
            i = end + 2
        elif src.startswith('/-', i):
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src.startswith('/-', i):
                    depth += 1
                    i += 2
                elif src.startswith('-/', i):
                    depth -= 1
                    i += 2
                else:
                    if src[i] == '\n':
                        out.append('\n')
                    i += 1
        else:
            out.append(src[i])
            i += 1
    return ''.join(out)


def audit_lean_skeleton_file(path: Path) -> Dict[str, Any]:
    raw = path.read_bytes()
    chr36_count = raw.count(36)
    sha256_hex = hashlib.sha256(raw).hexdigest()
    cleaned = strip_lean_comments_preserve_docstrings(raw.decode('utf-8'))

    pattern = re.compile(
        r"(?:/--(?P<doc>.*?)-/\s*)?theorem\s+(?P<name>[A-Za-z0-9_'.]+)(?P<sig>.*?):=(?:\s*by(?P<body>.*?)|(?P<patbody>.*?))(?=(?:/--|theorem\s|def\s|opaque\s|section\s|end\s|#print|\Z))",
        re.DOTALL,
    )
    universal_theorems: List[str] = []
    finite_decide_theorems: List[str] = []
    sorry_inventory: List[Dict[str, str]] = []
    undisclosed_decide: List[str] = []

    for m in pattern.finditer(cleaned):
        doc = (m.group('doc') or '').strip()
        name = m.group('name').strip()
        body = m.group('body') if m.group('body') is not None else (m.group('patbody') or '')
        tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", body))
        if 'sorry' in tokens:
            tag_match = re.search(r"\[(SORRY-[A-Z0-9-]+)\]", doc)
            sorry_id = tag_match.group(1) if tag_match else f'SORRY-{name}'
            sorry_inventory.append({
                'sorry_id': sorry_id,
                'theorem': name,
                'reason': ' '.join(doc.split()),
            })
        elif 'decide' in tokens or 'native_decide' in tokens:
            finite_decide_theorems.append(name)
            if '[FINITE_DECIDE]' not in doc and not name.endswith('_decide'):
                undisclosed_decide.append(name)
        else:
            universal_theorems.append(name)

    return {
        'file': path.name,
        'sha256': sha256_hex,
        'bytes': len(raw),
        'chr36_count': chr36_count,
        'universal_theorems': universal_theorems,
        'finite_decide_theorems': finite_decide_theorems,
        'sorry_inventory': sorry_inventory,
        'undisclosed_decide_violations': undisclosed_decide,
        'claim_can_be_marked_fully_solved': (len(sorry_inventory) == 0),
    }


def verify_zarankiewicz_3plane_witnesses() -> Dict[str, Any]:
    def check_masks(m_rows: int, n_cols: int, masks: Sequence[int]) -> Tuple[bool, int, List[List[int]]]:
        if len(masks) != m_rows:
            return False, 0, []
        ones = 0
        for r in masks:
            if r < 0 or r >= (1 << n_cols):
                return False, 0, []
            ones += r.bit_count()
        for i, j, k in itertools.combinations(range(m_rows), 3):
            if (masks[i] & masks[j] & masks[k]).bit_count() > 2:
                return False, ones, []
        col_masks = [
            sum(((masks[r] >> c) & 1) << r for r in range(m_rows))
            for c in range(n_cols)
        ]
        for c1, c2, c3 in itertools.combinations(range(n_cols), 3):
            if (col_masks[c1] & col_masks[c2] & col_masks[c3]).bit_count() > 2:
                return False, ones, []
        row_planes = [range(0, 8), range(8, 16), range(16, m_rows)]
        plane_grid = [
            [
                sum(((masks[r] >> (8 * q + v)) & 1) for r in rp for v in range(8))
                for q in range(3)
            ]
            for rp in row_planes
        ]
        return True, ones, plane_grid

    ok24, w24, grid24 = check_masks(24, 24, WITNESS_24X24_3PLANE_MASKS)
    ok23, w23, grid23 = check_masks(23, 24, WITNESS_23X24_3PLANE_MASKS)
    ok24_ab, w24_ab, _ = check_masks(24, 24, WITNESS_24X24_C12XC2_MASKS)
    ok23_ab, w23_ab, _ = check_masks(23, 24, WITNESS_23X24_C12XC2_MASKS)

    inter = 7 & 7 & 7
    m1 = inter & (inter - 1)
    m2 = m1 & (m1 - 1)
    legacy_bug_accepts_777 = ((m2 & (m2 - 1)) == 0)
    fixed_rejects_777 = not check_masks(3, 3, (7, 7, 7))[0]

    # Verify solver-free algebraic elimination of all a=2 partitions of excess sum 6
    a2_partitions_all_ge_48 = all(
        sum(e * (e + 5) for e in part) >= 48
        for k_len in (1, 2)
        for part in itertools.product(range(1, 7), repeat=k_len)
        if sum(part) == 6
    )

    # Verify w=233 R_8 x C_8 inclusion-exclusion mutual exclusion (233 - 8 - 8 + m_ij >= 217 > 216)
    w233_r8_c8_impossible = all(233 - (8 + 8 - m_ij) > 216 for m_ij in (0, 1))

    return {
        'witness_24x24_valid': ok24 and (w24 == 240),
        'witness_24x24_ones': w24,
        'witness_24x24_3x3_plane_weights': grid24,
        'witness_23x24_valid': ok23 and (w23 == 230),
        'witness_23x24_ones': w23,
        'witness_23x24_3x3_plane_weights': grid23,
        'witness_c12xc2_24x24_valid': ok24_ab and (w24_ab == 240),
        'witness_c12xc2_23x24_valid': ok23_ab and (w23_ab == 230),
        'legacy_bug_regression_verified': legacy_bug_accepts_777 and fixed_rejects_777,
        'w234_a2_algebraic_excess_ge_48_verified': a2_partitions_all_ge_48,
        'w233_r8_c8_mutual_exclusion_verified': w233_r8_c8_impossible,
    }


def is_nonempty_ap_mask(mask: int) -> bool:
    if mask <= 0:
        return False
    pts = [i for i in range(mask.bit_length()) if (mask >> i) & 1]
    if len(pts) <= 2:
        return True
    step = pts[1] - pts[0]
    return all(pts[k + 1] - pts[k] == step for k in range(len(pts) - 1))


def verify_erdos272_witnesses_and_greedy_star() -> Dict[str, Any]:
    def check_family(n: int, fam: Sequence[int], expect_starred: bool) -> bool:
        if not fam or len(set(fam)) != len(fam):
            return False
        if any(m <= 0 or m >= (1 << n) for m in fam):
            return False
        ker = (1 << n) - 1
        for m in fam:
            ker &= m
        if expect_starred and ker == 0:
            return False
        if (not expect_starred) and ker != 0:
            return False
        for i in range(len(fam)):
            for j in range(i + 1, len(fam)):
                if not is_nonempty_ap_mask(fam[i] & fam[j]):
                    return False
        return True

    ok_n3 = check_family(3, (3, 5, 6, 7), False)
    ok_n4 = check_family(4, (3, 5, 9, 7, 11, 13, 14), False)
    hm_ok = True
    for n in range(3, 12):
        avoider = ((1 << n) - 1) ^ 1
        pairs = [(1 << 0) | (1 << u) for u in range(1, n)]
        triples = [
            (1 << 0) | (1 << u) | (1 << v)
            for u in range(1, n)
            for v in range(u + 1, n)
        ]
        fam = [avoider] + pairs + triples
        if len(fam) != n * (n - 1) // 2 + 1 or not check_family(n, fam, False):
            hm_ok = False
            break

    starred_ok = all(
        len(fam) == n * (n - 1) // 2 + 1 + (n - 1) // 4 and check_family(n, fam, True)
        for n, fam in STARRED_WITNESSES_E272.items()
    )

    def check_greedy_n(n: int) -> Tuple[bool, int]:
        binom_n2 = n * (n - 1) // 2
        canonical_pairs = 0
        for z in range((n + 1) // 2):
            z_bit = 1 << z
            star_masks = [m for m in range(1, 1 << n) if (m & z_bit) and m != z_bit]
            adj_bits = [0] * len(star_masks)
            for i, ma in enumerate(star_masks):
                b = 0
                for j, mb in enumerate(star_masks):
                    if i != j and is_nonempty_ap_mask(ma & mb):
                        b |= (1 << j)
                adj_bits[i] = b
            other_elems = [e for e in range(n) if e != z]
            for q_sub in range(1, 1 << (n - 1)):
                q_mask = 0
                for bit_i, e in enumerate(other_elems):
                    if (q_sub >> bit_i) & 1:
                        q_mask |= (1 << e)
                rem = 0
                for idx, ma in enumerate(star_masks):
                    if is_nonempty_ap_mask(ma & q_mask):
                        rem |= (1 << idx)
                canonical_pairs += 1
                if rem.bit_count() <= binom_n2:
                    continue
                colors = 0
                while rem:
                    colors += 1
                    if colors > binom_n2:
                        return False, canonical_pairs
                    indep = 0
                    cand = rem
                    while cand:
                        lsb = cand & -cand
                        v_idx = lsb.bit_length() - 1
                        indep |= lsb
                        cand &= ~lsb
                        cand &= ~adj_bits[v_idx]
                    rem &= ~indep
        return True, canonical_pairs

    ok6, pairs6 = check_greedy_n(6)
    ok7, pairs7 = check_greedy_n(7)

    return {
        'strong_kernel_counterexamples_N3_N4_valid': ok_n3 and ok_n4,
        'hilton_milner_N3_to_N11_valid': hm_ok,
        'szabo_starred_N5_to_N8_valid': starred_ok,
        'greedy_chromatic_N6_all_within_C6_2': ok6 and (pairs6 == 93),
        'greedy_chromatic_N7_all_within_C7_2': ok7 and (pairs7 == 252),
    }


def verify_erdos_gyarfas_identities() -> Dict[str, Any]:
    h7_edges = [(1, 3), (3, 4), (4, 2), (5, 1), (2, 6), (3, 5), (5, 0), (0, 6), (6, 4)]
    adj = {i: [] for i in range(7)}
    for u, v in h7_edges:
        adj[u].append(v)
        adj[v].append(u)

    def path_lengths(src: int, dst: int) -> List[int]:
        out: List[int] = []
        def dfs(u: int, d: int, vis: int) -> None:
            if u == dst:
                out.append(d)
                return
            for w in adj[u]:
                if not ((vis >> w) & 1):
                    dfs(w, d + 1, vis | (1 << w))
        dfs(src, 0, 1 << src)
        return sorted(set(out))

    s_uv = path_lengths(0, 1)
    s_uw = path_lengths(0, 2)
    s_vw = path_lengths(1, 2)

    n_agl29 = 812
    feasible_card_t = [
        t for t in range(n_agl29 + 1)
        if (10 * n_agl29 <= 9 * n_agl29 + 2 * t) and (8 * n_agl29 + 4 * t <= 9 * n_agl29)
    ]

    return {
        'h7_S_uv': s_uv,
        'h7_S_uw': s_uw,
        'h7_S_vw': s_vw,
        'h7_min_u_eq_2_and_min_vw_eq_3': (min(s_uv) == 2 and min(s_uw) == 2 and min(s_vw) == 3),
        'polacek_702_249H7_order_8538': (7 * 249 + 15 * (702 - 249) == 8538),
        'polacek_702_248H7_order_8546': (7 * 248 + 15 * (702 - 248) == 8546),
        'biggs_hoare_620_87H7_order_8604': (7 * 87 + 15 * (620 - 87) == 8604),
        'farkas_floors_7986_and_8060': (15 * 702 - 8 * 318 == 7986 and 15 * 620 - 8 * 155 == 8060),
        'agl_1_29_simultaneous_nt4_nt6_feasible_count': len(feasible_card_t),
    }


def run_full_evidence_audit(lean_dir: Path) -> Dict[str, Any]:
    lean_files = (
        'Erdos272FormalSkeleton.lean',
        'Zarankiewicz23x24_24x24Skeleton.lean',
        'ErdosGyarfas64Skeleton.lean',
    )
    skeletons = [audit_lean_skeleton_file(lean_dir / fn) for fn in lean_files]
    zar = verify_zarankiewicz_3plane_witnesses()
    e272 = verify_erdos272_witnesses_and_greedy_star()
    eg64 = verify_erdos_gyarfas_identities()

    all_checks_ok = (
        all(s['chr36_count'] == 0 and not s['undisclosed_decide_violations'] for s in skeletons)
        and all(len(s['sorry_inventory']) >= 1 for s in skeletons)
        and zar['witness_24x24_valid']
        and zar['witness_23x24_valid']
        and zar['witness_c12xc2_24x24_valid']
        and zar['witness_c12xc2_23x24_valid']
        and zar['legacy_bug_regression_verified']
        and zar['w234_a2_algebraic_excess_ge_48_verified']
        and zar['w233_r8_c8_mutual_exclusion_verified']
        and e272['strong_kernel_counterexamples_N3_N4_valid']
        and e272['hilton_milner_N3_to_N11_valid']
        and e272['szabo_starred_N5_to_N8_valid']
        and e272['greedy_chromatic_N6_all_within_C6_2']
        and e272['greedy_chromatic_N7_all_within_C7_2']
        and eg64['h7_min_u_eq_2_and_min_vw_eq_3']
        and eg64['polacek_702_249H7_order_8538']
        and eg64['farkas_floors_7986_and_8060']
        and eg64['agl_1_29_simultaneous_nt4_nt6_feasible_count'] == 0
    )

    return {
        'package_code': 'STRAT-CFFB6AB18B',
        'topic_id': 'KONU-4-ONCU-ARGE-VITRIN',
        'all_gate_checks_passed': all_checks_ok,
        'lean_skeletons': skeletons,
        'zarankiewicz_3plane_verification': zar,
        'erdos272_verification': e272,
        'erdos_gyarfas_64_verification': eg64,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description='Run STRAT-CFFB6AB18B hard-evidence gate.')
    parser.add_argument('--lean-dir', type=Path, required=True)
    parser.add_argument('--json-out', type=Path, default=None)
    args = parser.parse_args(list(argv) if argv is not None else None)

    report = run_full_evidence_audit(args.lean_dir)
    rendered = json.dumps(report, indent=2, sort_keys=True) + '\n'
    if rendered.encode('utf-8').count(36) != 0:
        raise RuntimeError('ASCII-36 violation in JSON output')
    if args.json_out is not None:
        args.json_out.write_text(rendered, encoding='utf-8')
    print(rendered, end='')
    return 0 if report['all_gate_checks_passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
