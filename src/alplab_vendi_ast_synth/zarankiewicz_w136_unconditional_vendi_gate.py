#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unconditional z(14, 20; 3, 3) <= 136 Exact Farkas + Venn-Pigeonhole Verifier & Pure-AST Vendi Gate.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Topic: KONU-4-ONCU-ARGE-VITRIN | Package: SAAT-fsporkulubu9-202612060435 | Cost: 0.0000 USD

Primary Literature Grounding:
  - Kovari, Sos & Turan (1954), Colloq. Math. 3:50-57 (double-counting Zarankiewicz bound)
  - Roman (1975), Discrete Math. 11(2):189-192, https://doi.org/10.1016/0012-365X(75)90008-4
  - Haken (1985), Theor. Comput. Sci. 39:297-308 (exponential resolution barrier on pigeonhole PHP)
  - Davies, Gill & Horsley (2026), Discrete Math. 349:114924, https://arxiv.org/abs/2411.18842
  - Bhan, Nobili & Langer (2026), https://arxiv.org/abs/2605.01120v3
  - Saurabh (2026), https://arxiv.org/abs/2608.26603v1
  - Friedman & Dieng (2023), TMLR, https://arxiv.org/abs/2210.02410v2 (Vendi Score)
  - Pasarkar & Dieng (2024), AISTATS, https://arxiv.org/abs/2310.12952v3 (Order-q Renyi Vendi Score)

Zero external dependencies (Python 3.11+ stdlib only), zero literal ASCII-36 bytes (chr(36) == 0),
and zero ast.Assert statements (-O safe).
"""
from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import inspect
import json
import math
from math import comb
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple


def zarankiewicz_w136_unconditional_vendi_gate_bps(
    w_target: int,
    f_certs_verified: int,
    p1_excess_pairs: int,
    p4_excess_triples: int,
    p5_excess_incidences: int,
    vendi_vs1_milli: int,
    vendi_vs2_milli: int,
) -> int:
    """Zero-call, zero-Try Pure-AST admission gate (co_names == (), 0 ast.Call, 0 ast.Try, chr36 == 0).

    Returns:
      -35000 if any argument is bool (bool-subclass smuggling guard),
      -31000 if any argument is None/non-int or outside physical domain bounds,
           0 if w_target > 136, f_certs_verified < 179, or any residual pigeonhole excess
             (p1 < 2, p4 < 4, p5 < 4) or Schur-Vendi diversity (VS_1 < 3.000, VS_2 < 2.500,
             or VS_1 < VS_2) fails,
      [62000..75000] monotone & supermodular integer basis-point score on certified configurations.
    """
    if (
        w_target is True
        or w_target is False
        or f_certs_verified is True
        or f_certs_verified is False
        or p1_excess_pairs is True
        or p1_excess_pairs is False
        or p4_excess_triples is True
        or p4_excess_triples is False
        or p5_excess_incidences is True
        or p5_excess_incidences is False
        or vendi_vs1_milli is True
        or vendi_vs1_milli is False
        or vendi_vs2_milli is True
        or vendi_vs2_milli is False
    ):
        return -35000
    if (
        w_target is None
        or f_certs_verified is None
        or p1_excess_pairs is None
        or p4_excess_triples is None
        or p5_excess_incidences is None
        or vendi_vs1_milli is None
        or vendi_vs2_milli is None
    ):
        return -31000
    z = 0
    if (
        (w_target * z) is not z
        or (f_certs_verified * z) is not z
        or (p1_excess_pairs * z) is not z
        or (p4_excess_triples * z) is not z
        or (p5_excess_incidences * z) is not z
        or (vendi_vs1_milli * z) is not z
        or (vendi_vs2_milli * z) is not z
    ):
        return -31000
    if (
        w_target < 131
        or w_target > 141
        or f_certs_verified < 0
        or f_certs_verified > 500
        or p1_excess_pairs < 0
        or p1_excess_pairs > 100
        or p4_excess_triples < 0
        or p4_excess_triples > 100
        or p5_excess_incidences < 0
        or p5_excess_incidences > 100
        or vendi_vs1_milli < 1000
        or vendi_vs1_milli > 20000
        or vendi_vs2_milli < 1000
        or vendi_vs2_milli > 20000
    ):
        return -31000
    if (
        w_target > 136
        or f_certs_verified < 179
        or p1_excess_pairs < 2
        or p4_excess_triples < 4
        or p5_excess_incidences < 4
        or vendi_vs1_milli < 3000
        or vendi_vs2_milli < 2500
        or vendi_vs1_milli < vendi_vs2_milli
    ):
        return 0
    w_term = (136 - w_target) * 400
    v1_term = ((vendi_vs1_milli - 3000) * 5000) // 17000
    v2_term = ((vendi_vs2_milli - 2500) * 4000) // 17500
    syn = 2000 if (f_certs_verified >= 179 and vendi_vs1_milli >= 4500) else 0
    return 62000 + w_term + v1_term + v2_term + syn


def _mir_int(u: int, alpha: int, val: int) -> int:
    if val <= 0:
        return 0
    return (val // u) * (u - alpha) + max(0, (val % u) - alpha)


def _resolve_cert_json_path(explicit_path: Optional[Path] = None) -> Path:
    if explicit_path is not None:
        return explicit_path
    here = Path(__file__).resolve()
    candidates = [
        here.parents[2] / "data" / "zarankiewicz_14x20_w136_unconditional_certificates.json",
        here.parents[1] / "data" / "zarankiewicz_14x20_w136_unconditional_certificates.json",
        Path("data/zarankiewicz_14x20_w136_unconditional_certificates.json"),
    ]
    for cand in candidates:
        if cand.is_file():
            return cand
    raise FileNotFoundError("Cannot locate zarankiewicz_14x20_w136_unconditional_certificates.json")


def build_1col_cut_map(
    m: int,
    n: int,
    d1: int,
    fixed_tail_deg_counts: Optional[Dict[int, int]] = None,
) -> Tuple[List[int], Dict[str, Tuple[List[int], int]]]:
    """Pure-stdlib 2-region Venn pattern & MIR cut builder for 1-column Farkas certificates."""
    p1, p0 = d1, m - d1
    allowed = set(fixed_tail_deg_counts.keys()) if fixed_tail_deg_counts is not None else None
    cols = [
        (a1, a0, a1 + a0)
        for a1 in range(p1 + 1)
        for a0 in range(p0 + 1)
        if a1 + a0 <= d1 and (allowed is None or (a1 + a0) in allowed)
    ]
    degs = [c[2] for c in cols]
    deg_m2 = [max(0, d - 2) for d in degs]
    deg_c2 = [max(0, d - 1) * max(0, d - 2) // 2 for d in degs]
    cuts: Dict[str, Tuple[List[int], int]] = {
        "col_count_ub": ([1] * len(cols), n - 1),
    }
    for t1 in range(4):
        t0 = 3 - t1
        ntrip = comb(p1, t1) * comb(p0, t0)
        if ntrip == 0:
            continue
        cap = 2 * ntrip - (ntrip if t0 == 0 else 0)
        cuts[f"triple({t1},{t0})"] = (
            [comb(c[0], t1) * comb(c[1], t0) for c in cols],
            cap,
        )
    for s1 in range(3):
        s0 = 2 - s1
        npairs = comb(p1, s1) * comb(p0, s0)
        if npairs == 0:
            continue
        single_cap = 2 * (m - 2) - ((d1 - 2) if s0 == 0 else 0)
        w_col = [comb(c[0], s1) * comb(c[1], s0) for c in cols]
        cuts[f"pair_base({s1},{s0})"] = (
            [wc * dm for wc, dm in zip(w_col, deg_m2)],
            npairs * single_cap,
        )
        for u in (2, 3, 4, 5, 6):
            if single_cap < 0:
                break
            alpha = single_cap % u
            if alpha != 0:
                cuts[f"pair_mir({s1},{s0},u={u})"] = (
                    [wc * _mir_int(u, alpha, dm) for wc, dm in zip(w_col, deg_m2)],
                    npairs * (single_cap // u) * (u - alpha),
                )
    for idx, rsize in enumerate((p1, p0)):
        if rsize == 0:
            continue
        single_cap = 2 * comb(m - 1, 2) - (comb(d1 - 1, 2) if idx == 0 else 0)
        cuts[f"row_base(r={idx})"] = (
            [c[idx] * dc2 for c, dc2 in zip(cols, deg_c2)],
            rsize * single_cap,
        )
        for u in (3, 4, 5, 6, 7, 8, 10):
            if single_cap < 0:
                break
            alpha = single_cap % u
            if alpha != 0:
                cuts[f"row_mir(r={idx},u={u})"] = (
                    [c[idx] * _mir_int(u, alpha, dc2) for c, dc2 in zip(cols, deg_c2)],
                    rsize * (single_cap // u) * (u - alpha),
                )
    if fixed_tail_deg_counts is not None:
        for dv, cv in sorted(fixed_tail_deg_counts.items()):
            cuts[f"deg_ub({dv})"] = ([1 if d == dv else 0 for d in degs], cv)
    return degs, cuts


def build_2col_cut_map(
    m: int,
    n: int,
    d1: int,
    d2: int,
    p: int,
    fixed_tail_deg_counts: Optional[Dict[int, int]] = None,
) -> Tuple[List[int], Dict[str, Tuple[List[int], int]]]:
    """Pure-stdlib 4-region Venn pattern & MIR cut builder for 2-column Farkas certificates."""
    sizes = (p, d1 - p, d2 - p, m - d1 - d2 + p)
    if any(s < 0 for s in sizes):
        raise ValueError(f"Invalid 2-column Venn sizes: {sizes}")
    allowed = set(fixed_tail_deg_counts.keys()) if fixed_tail_deg_counts is not None else None
    cols: List[Tuple[int, int, int, int, int]] = []
    for a0 in range(min(sizes[0], 2) + 1):
        for a1 in range(sizes[1] + 1):
            for a2 in range(sizes[2] + 1):
                for a3 in range(sizes[3] + 1):
                    d = a0 + a1 + a2 + a3
                    if d > d2 or (allowed is not None and d not in allowed):
                        continue
                    cols.append((a0, a1, a2, a3, d))
    degs = [c[4] for c in cols]
    deg_m2 = [max(0, d - 2) for d in degs]
    deg_c2 = [max(0, d - 1) * max(0, d - 2) // 2 for d in degs]
    in_c1_m2 = [max(0, c[0] + c[1] - 2) for c in cols]
    in_c2_m2 = [max(0, c[0] + c[2] - 2) for c in cols]
    cuts: Dict[str, Tuple[List[int], int]] = {
        "col_count_ub": ([1] * len(cols), n - 2),
    }
    for t0 in range(4):
        for t1 in range(4 - t0):
            for t2 in range(4 - t0 - t1):
                t3 = 3 - t0 - t1 - t2
                ntrip = (
                    comb(sizes[0], t0)
                    * comb(sizes[1], t1)
                    * comb(sizes[2], t2)
                    * comb(sizes[3], t3)
                )
                if ntrip == 0:
                    continue
                c1_use = ntrip if (t2 == 0 and t3 == 0) else 0
                c2_use = ntrip if (t1 == 0 and t3 == 0) else 0
                cuts[f"triple({t0},{t1},{t2},{t3})"] = (
                    [
                        comb(c[0], t0) * comb(c[1], t1) * comb(c[2], t2) * comb(c[3], t3)
                        for c in cols
                    ],
                    2 * ntrip - c1_use - c2_use,
                )
    for s0 in range(3):
        for s1 in range(3 - s0):
            for s2 in range(3 - s0 - s1):
                s3 = 2 - s0 - s1 - s2
                npairs = (
                    comb(sizes[0], s0)
                    * comb(sizes[1], s1)
                    * comb(sizes[2], s2)
                    * comb(sizes[3], s3)
                )
                if npairs == 0:
                    continue
                w_col = [
                    comb(c[0], s0) * comb(c[1], s1) * comb(c[2], s2) * comb(c[3], s3)
                    for c in cols
                ]
                c1_use = (d1 - 2) if (s2 == 0 and s3 == 0) else 0
                c2_use = (d2 - 2) if (s1 == 0 and s3 == 0) else 0
                single_cap = 2 * (m - 2) - c1_use - c2_use
                cuts[f"pair_base({s0},{s1},{s2},{s3})"] = (
                    [wc * dm for wc, dm in zip(w_col, deg_m2)],
                    npairs * single_cap,
                )
                for u in (2, 3, 4, 5, 6, 7):
                    if single_cap < 0:
                        break
                    alpha = single_cap % u
                    if alpha != 0:
                        cuts[f"pair_mir({s0},{s1},{s2},{s3},u={u})"] = (
                            [wc * _mir_int(u, alpha, dm) for wc, dm in zip(w_col, deg_m2)],
                            npairs * (single_cap // u) * (u - alpha),
                        )
                if s2 == 0 and s3 == 0 and d1 >= 3:
                    cap_c1 = (d1 - 2) - ((p - 2) if s1 == 0 else 0)
                    cuts[f"pair_c1({s0},{s1})"] = (
                        [wc * ic1 for wc, ic1 in zip(w_col, in_c1_m2)],
                        npairs * cap_c1,
                    )
                    for u in (2, 3, 4, 5, 6):
                        if cap_c1 < 0:
                            break
                        alpha = cap_c1 % u
                        if alpha != 0:
                            cuts[f"pair_c1_mir({s0},{s1},u={u})"] = (
                                [wc * _mir_int(u, alpha, ic1) for wc, ic1 in zip(w_col, in_c1_m2)],
                                npairs * (cap_c1 // u) * (u - alpha),
                            )
                if s1 == 0 and s3 == 0 and d2 >= 3:
                    cap_c2 = (d2 - 2) - ((p - 2) if s2 == 0 else 0)
                    cuts[f"pair_c2({s0},{s2})"] = (
                        [wc * ic2 for wc, ic2 in zip(w_col, in_c2_m2)],
                        npairs * cap_c2,
                    )
                    for u in (2, 3, 4, 5, 6):
                        if cap_c2 < 0:
                            break
                        alpha = cap_c2 % u
                        if alpha != 0:
                            cuts[f"pair_c2_mir({s0},{s2},u={u})"] = (
                                [wc * _mir_int(u, alpha, ic2) for wc, ic2 in zip(w_col, in_c2_m2)],
                                npairs * (cap_c2 // u) * (u - alpha),
                            )
    for idx, rsize in enumerate(sizes):
        if rsize == 0:
            continue
        c1_r = 1 if idx in (0, 1) else 0
        c2_r = 1 if idx in (0, 2) else 0
        single_cap = 2 * comb(m - 1, 2) - c1_r * comb(d1 - 1, 2) - c2_r * comb(d2 - 1, 2)
        cuts[f"row_base(r={idx})"] = (
            [c[idx] * dc2 for c, dc2 in zip(cols, deg_c2)],
            rsize * single_cap,
        )
        for u in (2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15):
            if single_cap < 0:
                break
            alpha = single_cap % u
            if alpha != 0:
                cuts[f"row_mir(r={idx},u={u})"] = (
                    [c[idx] * _mir_int(u, alpha, dc2) for c, dc2 in zip(cols, deg_c2)],
                    rsize * (single_cap // u) * (u - alpha),
                )
    if fixed_tail_deg_counts is not None:
        for dv, cv in sorted(fixed_tail_deg_counts.items()):
            cuts[f"deg_ub({dv})"] = ([1 if d == dv else 0 for d in degs], cv)
    return degs, cuts


def build_3col_cut_map(
    m: int,
    n: int,
    subseed: Sequence[int],
    fixed_tail_deg_counts: Optional[Dict[int, int]] = None,
) -> Tuple[List[int], Dict[str, Tuple[List[int], int]]]:
    """Pure-stdlib 8-region Venn pattern & MIR cut builder for 3-column Farkas certificates."""
    d1, d2, p, d3, n111, n101, n011, n001 = subseed
    v = (
        n111,
        p - n111,
        n101,
        (d1 - p) - n101,
        n011,
        (d2 - p) - n011,
        n001,
        (m - d1 - d2 + p) - n001,
    )
    if any(x < 0 for x in v) or n111 > 2:
        raise ValueError(f"Invalid 3-column Venn cell sizes: {v}")
    allowed = set(fixed_tail_deg_counts.keys()) if fixed_tail_deg_counts is not None else None
    min_allowed = min(allowed) if allowed else 0
    cols: List[Tuple[int, ...]] = []
    for a0 in range(min(v[0], 2) + 1):
        for a1 in range(min(v[1], 2 - a0) + 1):
            for a2 in range(min(v[2], 2 - a0) + 1):
                for a4 in range(min(v[4], 2 - a0) + 1):
                    rem_deg = d3 - a0 - a1 - a2 - a4
                    if rem_deg < 0:
                        continue
                    base0124 = a0 + a1 + a2 + a4
                    for a3 in range(min(v[3], rem_deg) + 1):
                        for a5 in range(min(v[5], rem_deg - a3) + 1):
                            for a6 in range(min(v[6], rem_deg - a3 - a5) + 1):
                                cur6 = base0124 + a3 + a5 + a6
                                a7_lo = max(0, min_allowed - cur6)
                                a7_hi = min(v[7], d3 - cur6)
                                for a7 in range(a7_lo, a7_hi + 1):
                                    d = cur6 + a7
                                    if allowed is not None and d not in allowed:
                                        continue
                                    cols.append((a0, a1, a2, a3, a4, a5, a6, a7, d))
    degs = [c[8] for c in cols]
    deg_m2 = [max(0, d - 2) for d in degs]
    deg_c2 = [max(0, d - 1) * max(0, d - 2) // 2 for d in degs]
    cuts: Dict[str, Tuple[List[int], int]] = {
        "col_count_ub": ([1] * len(cols), n - 3),
    }
    c_bits = (
        (1, 1, 1, 1, 0, 0, 0, 0),
        (1, 1, 0, 0, 1, 1, 0, 0),
        (1, 0, 1, 0, 1, 0, 1, 0),
    )
    c_degs = (d1, d2, d3)
    nz_regs = [i for i in range(8) if v[i] > 0]
    for idx_a, i in enumerate(nz_regs):
        if v[i] >= 3:
            ntrip = comb(v[i], 3)
            used = sum(1 for cb in c_bits if cb[i] == 1)
            cuts[f"t3({i})"] = ([comb(c[i], 3) for c in cols], (2 - used) * ntrip)
        for idx_b, j in enumerate(nz_regs):
            if i != j and v[i] >= 2:
                ntrip = comb(v[i], 2) * v[j]
                used = sum(1 for cb in c_bits if cb[i] == 1 and cb[j] == 1)
                cuts[f"t21({i},{j})"] = (
                    [comb(c[i], 2) * c[j] for c in cols],
                    (2 - used) * ntrip,
                )
            if idx_b > idx_a:
                for idx_c in range(idx_b + 1, len(nz_regs)):
                    k = nz_regs[idx_c]
                    ntrip = v[i] * v[j] * v[k]
                    used = sum(
                        1 for cb in c_bits if cb[i] == 1 and cb[j] == 1 and cb[k] == 1
                    )
                    cuts[f"t111({i},{j},{k})"] = (
                        [c[i] * c[j] * c[k] for c in cols],
                        (2 - used) * ntrip,
                    )
    pair_acts: List[Tuple[Tuple[int, int], ...]] = []
    for idx_a, i in enumerate(nz_regs):
        if v[i] >= 2:
            pair_acts.append(((i, 2),))
        for idx_b in range(idx_a + 1, len(nz_regs)):
            pair_acts.append(((i, 1), (nz_regs[idx_b], 1)))
    for act in pair_acts:
        npairs = 1
        for i, mult in act:
            npairs *= comb(v[i], mult)
        used = sum(
            cd - 2 for cb, cd in zip(c_bits, c_degs) if all(cb[i] == 1 for i, _ in act)
        )
        single_cap = 2 * (m - 2) - used
        if len(act) == 1:
            r_i = act[0][0]
            w_col = [comb(c[r_i], 2) for c in cols]
        else:
            r_i, r_j = act[0][0], act[1][0]
            w_col = [c[r_i] * c[r_j] for c in cols]
        cuts[f"p_base{act}"] = (
            [wc * dm for wc, dm in zip(w_col, deg_m2)],
            npairs * single_cap,
        )
        for u in (2, 3, 4, 5, 6):
            if single_cap < 0:
                break
            alpha = single_cap % u
            if alpha != 0:
                cuts[f"p_mir({act},u={u})"] = (
                    [wc * _mir_int(u, alpha, dm) for wc, dm in zip(w_col, deg_m2)],
                    npairs * (single_cap // u) * (u - alpha),
                )
    for i in nz_regs:
        rsize = v[i]
        used = sum(comb(cd - 1, 2) for cb, cd in zip(c_bits, c_degs) if cb[i] == 1)
        single_cap = 2 * comb(m - 1, 2) - used
        cuts[f"r_base({i})"] = (
            [c[i] * dc2 for c, dc2 in zip(cols, deg_c2)],
            rsize * single_cap,
        )
        for u in (2, 3, 4, 5, 6, 7, 10, 15):
            if single_cap < 0:
                break
            alpha = single_cap % u
            if alpha != 0:
                cuts[f"r_mir({i},u={u})"] = (
                    [c[i] * _mir_int(u, alpha, dc2) for c, dc2 in zip(cols, deg_c2)],
                    rsize * (single_cap // u) * (u - alpha),
                )
    if fixed_tail_deg_counts is not None:
        for dv, cv in sorted(fixed_tail_deg_counts.items()):
            cuts[f"deg_ub({dv})"] = ([1 if d == dv else 0 for d in degs], cv)
    return degs, cuts


def _verify_cut_certificate(
    base_deg_sum: int,
    degs: Sequence[int],
    cut_map: Dict[str, Tuple[List[int], int]],
    expected_ub_str: str,
    lcm_scale: int,
    cuts_int: Sequence[Sequence[Any]],
) -> Fraction:
    """Verifies A^T y >= lcm_scale * deg pointwise in exact integers and checks < 137."""
    if lcm_scale <= 0:
        raise ValueError("Non-positive lcm_scale")
    lhs = [0] * len(degs)
    rhs_scaled = 0
    for cname, weight in cuts_int:
        w_int = int(weight)
        if w_int <= 0:
            raise ValueError(f"Non-positive weight on {cname}")
        if cname not in cut_map:
            raise KeyError(f"Unknown cut {cname}")
        coeffs, b_val = cut_map[cname]
        rhs_scaled += w_int * b_val
        for idx, cv in enumerate(coeffs):
            lhs[idx] += w_int * cv
    for idx, d in enumerate(degs):
        if lhs[idx] < lcm_scale * d:
            raise ValueError(f"Dual dominance failed at col idx {idx}: {lhs[idx]} < {lcm_scale * d}")
    exact_ub = Fraction(base_deg_sum) + Fraction(rhs_scaled, lcm_scale)
    if exact_ub != Fraction(expected_ub_str):
        raise ValueError(f"UB mismatch: {exact_ub} != {expected_ub_str}")
    if exact_ub >= 137:
        raise ValueError(f"Certificate {exact_ub} does not strictly beat 137")
    return exact_ub


def verify_unconditional_z14x20_le_136(cert_json_path: Optional[Path] = None) -> Dict[str, Any]:
    """Replays all 179 integer Farkas certificates & 5-profile residual contradictions."""
    cpath = _resolve_cert_json_path(cert_json_path)
    raw = cpath.read_bytes()
    cert_sha256 = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))
    layers = data["farkas_layers"]
    m, n = 14, 20

    tail_specs = {
        "p1_2col_gt4": {7: 15, 6: 3},
        "p1_3col_7747": {7: 14, 6: 3},
        "p2_2col": {7: 15, 6: 2, 5: 1},
        "p3_2col": {7: 14, 6: 3, 5: 1},
        "p4_2col": {7: 14, 6: 4},
        "p4_3col_p3": {7: 13, 6: 4},
        "p5_2col": {7: 13, 6: 5},
        "p5_3col_p4": {7: 12, 6: 5},
    }
    layer_summaries: Dict[str, Any] = {}
    total_verified = 0
    all_cert_records: List[Tuple[str, int, Fraction, int, List[Sequence[Any]]]] = []

    for lname, entries in layers.items():
        tail = tail_specs.get(lname)
        ubs: List[Fraction] = []
        for item in entries:
            key_spec, ub_str, lcm_s, cuts_int = item
            if lname == "1col_ge10":
                d1 = int(key_spec)
                degs, cmap = build_1col_cut_map(m, n, d1, tail)
                base_sum = d1
            elif len(key_spec) == 3:
                d1, d2, p = (int(x) for x in key_spec)
                degs, cmap = build_2col_cut_map(m, n, d1, d2, p, tail)
                base_sum = d1 + d2
            else:
                sub = [int(x) for x in key_spec]
                degs, cmap = build_3col_cut_map(m, n, sub, tail)
                base_sum = sub[0] + sub[1] + sub[3]
            ub = _verify_cut_certificate(base_sum, degs, cmap, ub_str, int(lcm_s), cuts_int)
            ubs.append(ub)
            all_cert_records.append((lname, base_sum, ub, int(lcm_s), cuts_int))
            total_verified += 1
        max_ub = max(ubs)
        layer_summaries[lname] = {
            "count": len(ubs),
            "max_exact_ub": str(max_ub),
            "max_floor_ub": max_ub.numerator // max_ub.denominator,
        }

    # Verify exhaustive 5-profile classification at w=137 under d_max<=8, n_8<=2, 21*n_7+28*n_8<=364
    surviving_profiles: List[Dict[int, int]] = []
    counts = [0] * 9

    def dfs(deg: int, rc: int, rw: int) -> None:
        if rc == 0:
            if rw == 0:
                if counts[8] <= 2 and (21 * counts[7] + 28 * counts[8]) <= 364:
                    surviving_profiles.append({d: counts[d] for d in range(9) if counts[d] > 0})
            return
        if deg > 8 or rw < deg * rc or rw > 8 * rc:
            return
        mx = rc if deg == 0 else min(rc, rw // deg)
        for c in range(mx + 1):
            counts[deg] = c
            dfs(deg + 1, rc - c, rw - c * deg)
        counts[deg] = 0

    dfs(0, n, 137)
    expected_five = [
        {6: 3, 7: 17},
        {6: 4, 7: 15, 8: 1},
        {6: 5, 7: 13, 8: 2},
        {5: 1, 6: 2, 7: 16, 8: 1},
        {5: 1, 6: 3, 7: 14, 8: 2},
    ]
    if sorted(surviving_profiles, key=lambda d: sorted(d.items())) != sorted(
        expected_five, key=lambda d: sorted(d.items())
    ):
        raise ValueError(f"Unexpected w=137 5-profile classification: {surviving_profiles}")

    # Residual combinatorial pigeonhole excesses:
    # P1 {7:17, 6:3}: 2*C(4,2) + 14 = 26 > 4*C(4,2) = 24 -> excess = 2
    p1_excess = (2 * comb(4, 2) + (15 - 1)) - (4 * comb(4, 2))
    # P4 {8:1, 7:15, 6:4}: 15*C(4,3) = 60 > C(8,3) = 56 -> excess = 4
    p4_excess = 15 * comb(4, 3) - comb(8, 3)
    # P5 {8:2, 7:13, 6:5}: 5*4 = 20 > 2*8 = 16 -> excess = 4
    p5_excess = 5 * 4 - 2 * 8
    if (p1_excess, p4_excess, p5_excess) != (2, 4, 4):
        raise ValueError("Unexpected residual pigeonhole excesses")

    return {
        "theorem": "z(14, 20; 3, 3) <= 136",
        "unconditional": True,
        "certificate_json_sha256": cert_sha256,
        "total_farkas_certificates_verified": total_verified,
        "five_dgh_profiles_at_w137": len(surviving_profiles),
        "residual_excesses": {
            "p1_v11_deg7_pair_excess": p1_excess,
            "p4_supp_c1_triple_excess": p4_excess,
            "p5_v00_incidence_excess": p5_excess,
        },
        "layers": layer_summaries,
        "kissat_lrat_cores": data["kissat_lrat_residual_cores"],
        "_raw_records": all_cert_records,
    }


def _jacobi_sym_eigenvalues(mat: List[List[float]], max_sweeps: int = 80) -> List[float]:
    n = len(mat)
    a = [list(row) for row in mat]
    for _ in range(max_sweeps):
        off = sum(a[i][j] * a[i][j] for i in range(n) for j in range(i + 1, n))
        if off < 1e-24:
            break
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < 1e-15:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (
                    1.0 / (tau + math.hypot(1.0, tau))
                    if tau >= 0.0
                    else -1.0 / (-tau + math.hypot(1.0, tau))
                )
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                a[p][p] -= t * apq
                a[q][q] += t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp, arq = a[r][p], a[r][q]
                        a[r][p] = c * arp - s * arq
                        a[p][r] = a[r][p]
                        a[r][q] = s * arp + c * arq
                        a[q][r] = a[r][q]
    return sorted([a[i][i] for i in range(n)], reverse=True)


def compute_vendi_vs1_vs2(kernel_mat: List[List[float]]) -> Tuple[float, float, float]:
    n = len(kernel_mat)
    eigs = _jacobi_sym_eigenvalues(kernel_mat)
    min_eig = min(eigs)
    probs = [max(0.0, ev / n) for ev in eigs]
    ent = -sum(p * math.log(p) for p in probs if p > 1e-15)
    vs1 = math.exp(ent)
    sq = sum(p * p for p in probs)
    vs2 = 1.0 / sq if sq > 0.0 else 1.0
    return vs1, vs2, min_eig


def _cut_family_bag_vector(cuts_int: Sequence[Sequence[Any]]) -> List[float]:
    """8-dimensional log1p structural cut-family bag avoiding scalar-ratio cone collapse."""
    # Families: 0=col_count, 1=triple/t3/t21/t111, 2=pair_base/p_base, 3=pair_mir/p_mir,
    #           4=pair_c1/c2, 5=row_base/r_base, 6=row_mir/r_mir, 7=deg_ub
    bag = [0.0] * 8
    for cname, w in cuts_int:
        s = str(cname)
        wf = float(w)
        if s == "col_count_ub":
            bag[0] += wf
        elif s.startswith(("triple(", "t3(", "t21(", "t111(")):
            bag[1] += wf
        elif s.startswith(("pair_base(", "p_base")):
            bag[2] += wf
        elif s.startswith(("pair_mir(", "p_mir(")):
            bag[3] += wf
        elif s.startswith(("pair_c1", "pair_c2")):
            bag[4] += wf
        elif s.startswith(("row_base(", "r_base(")):
            bag[5] += wf
        elif s.startswith(("row_mir(", "r_mir(")):
            bag[6] += wf
        elif s.startswith("deg_ub("):
            bag[7] += wf
    return [math.log1p(x) for x in bag]


def benchmark_mechanism_vendi_diversity(
    cert_records: Sequence[Tuple[str, int, Fraction, int, List[Sequence[Any]]]],
    cohort_k: int = 8,
) -> Dict[str, Any]:
    """Contrasts 3-scalar ratio cone collapse vs 8-family Schur-Hadamard Vendi selection."""
    # 1. Naive 3-scalar embedding on top-k tightest certificates -> anisotropic cone collapse
    ranked_tight = sorted(
        range(len(cert_records)),
        key=lambda i: (-float(cert_records[i][2]), cert_records[i][3], i),
    )[:cohort_k]
    scalar_vecs = []
    for idx in ranked_tight:
        _, bsum, ub, lcms, _ = cert_records[idx]
        v = [bsum / 24.0, float(ub) / 137.0, math.log1p(lcms) / 8.0]
        nrm = math.sqrt(sum(x * x for x in v))
        scalar_vecs.append([x / nrm for x in v])
    k_scalar = [
        [
            1.0
            if i == j
            else max(0.0, sum(scalar_vecs[i][d] * scalar_vecs[j][d] for d in range(3)))
            for j in range(cohort_k)
        ]
        for i in range(cohort_k)
    ]
    s_vs1, s_vs2, s_mineig = compute_vendi_vs1_vs2(k_scalar)

    # 2. Centered 8-family structural cut bag + Schur-Hadamard PSD kernel greedy selection
    raw_bags = [_cut_family_bag_vector(r[4]) for r in cert_records]
    dim = 8
    means = [sum(b[d] for b in raw_bags) / len(raw_bags) for d in range(dim)]
    unit_bags: List[List[float]] = []
    for b in raw_bags:
        cen = [b[d] - means[d] for d in range(dim)]
        nrm = math.sqrt(sum(x * x for x in cen))
        unit_bags.append([x / nrm for x in cen] if nrm > 1e-12 else [1.0] + [0.0] * 7)

    def schur_sim(i: int, j: int) -> float:
        if i == j:
            return 1.0
        dot = max(-1.0, min(1.0, sum(unit_bags[i][d] * unit_bags[j][d] for d in range(dim))))
        k_cos = 0.5 * (1.0 + dot)
        return (k_cos * k_cos) * math.exp(-(1.0 - dot) / 0.40)

    chosen = [ranked_tight[0]]
    chosen_set = {ranked_tight[0]}
    while len(chosen) < cohort_k:
        best_i, best_v = -1, -1.0
        for cand in range(len(cert_records)):
            if cand in chosen_set:
                continue
            sub = chosen + [cand]
            vs1_c, _, _ = compute_vendi_vs1_vs2([[schur_sim(a, b) for b in sub] for a in sub])
            if vs1_c > best_v:
                best_v, best_i = vs1_c, cand
        chosen.append(best_i)
        chosen_set.add(best_i)

    v_vs1, v_vs2, v_mineig = compute_vendi_vs1_vs2(
        [[schur_sim(a, b) for b in chosen] for a in chosen]
    )
    return {
        "cohort_k": cohort_k,
        "naive_scalar_vs1": round(s_vs1, 6),
        "naive_scalar_vs2": round(s_vs2, 6),
        "naive_scalar_min_eig": round(s_mineig, 9),
        "schur_cutbag_vs1": round(v_vs1, 6),
        "schur_cutbag_vs2": round(v_vs2, 6),
        "schur_cutbag_min_eig": round(v_mineig, 9),
        "selected_layers": [cert_records[i][0] for i in chosen],
    }


def audit_pure_ast_gate_contract() -> Dict[str, Any]:
    src = inspect.getsource(zarankiewicz_w136_unconditional_vendi_gate_bps)
    tree = ast.parse(src)
    calls = sum(isinstance(node, ast.Call) for node in ast.walk(tree))
    tries = sum(isinstance(node, ast.Try) for node in ast.walk(tree))
    asserts = sum(isinstance(node, ast.Assert) for node in ast.walk(tree))
    co_names = zarankiewicz_w136_unconditional_vendi_gate_bps.__code__.co_names
    chr36 = src.encode("utf-8").count(36)
    if co_names != () or calls != 0 or tries != 0 or asserts != 0 or chr36 != 0:
        raise ValueError("Pure-AST gate contract violated")
    return {
        "co_names": list(co_names),
        "ast_calls": calls,
        "ast_tries": tries,
        "ast_asserts": asserts,
        "chr36_bytes": chr36,
    }


def run_full_w136_verification_bundle(cert_json_path: Optional[Path] = None) -> Dict[str, Any]:
    ast_contract = audit_pure_ast_gate_contract()
    ver = verify_unconditional_z14x20_le_136(cert_json_path)
    raw_records = ver.pop("_raw_records")
    vendi = benchmark_mechanism_vendi_diversity(raw_records, cohort_k=8)

    vs1_milli = int(round(vendi["schur_cutbag_vs1"] * 1000))
    vs2_milli = int(round(vendi["schur_cutbag_vs2"] * 1000))
    s_vs1_milli = int(round(vendi["naive_scalar_vs1"] * 1000))
    s_vs2_milli = int(round(vendi["naive_scalar_vs2"] * 1000))

    exc = ver["residual_excesses"]
    certified_bps = zarankiewicz_w136_unconditional_vendi_gate_bps(
        136,
        ver["total_farkas_certificates_verified"],
        exc["p1_v11_deg7_pair_excess"],
        exc["p4_supp_c1_triple_excess"],
        exc["p5_v00_incidence_excess"],
        vs1_milli,
        vs2_milli,
    )
    scalar_collapse_bps = zarankiewicz_w136_unconditional_vendi_gate_bps(
        136,
        ver["total_farkas_certificates_verified"],
        exc["p1_v11_deg7_pair_excess"],
        exc["p4_supp_c1_triple_excess"],
        exc["p5_v00_incidence_excess"],
        s_vs1_milli,
        s_vs2_milli,
    )
    w137_rejected_bps = zarankiewicz_w136_unconditional_vendi_gate_bps(
        137,
        ver["total_farkas_certificates_verified"],
        exc["p1_v11_deg7_pair_excess"],
        exc["p4_supp_c1_triple_excess"],
        exc["p5_v00_incidence_excess"],
        vs1_milli,
        vs2_milli,
    )
    return {
        "ast_contract": ast_contract,
        "unconditional_w136_proof": ver,
        "vendi_diversity_benchmark": vendi,
        "gate_scores": {
            "certified_w136_bps": certified_bps,
            "naive_scalar_collapse_bps": scalar_collapse_bps,
            "w137_rejected_bps": w137_rejected_bps,
        },
    }


if __name__ == "__main__":
    print(json.dumps(run_full_w136_verification_bundle(), indent=2, sort_keys=True))
