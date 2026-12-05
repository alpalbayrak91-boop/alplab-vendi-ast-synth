#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Research
# SPDX-License-Identifier: MIT
"""Polyphonic 4-Voice J.S. Bach Chorale Evaluation of PILOT-P3-OT-MUSIC Operators.

Evaluates circular Wasserstein-1 (CEMD on Z_12) over 4-voice multiplicity distributions
versus unweighted pitch-class sets, linear W_1, 2D Neo-Riemannian Tonnetz OT, and
L1/L2/Cosine/JSD baselines on 12 J.S. Bach 4-part chorales (craigsapp/bach-370-chorales,
chor001..chor012), plus Schoenberg PSD critical gamma_c and Vendi diversity (VS_1, VS_2).
"""
from __future__ import annotations

import base64
import hashlib
import itertools
import json
import math
import os
from collections import Counter
from typing import Dict, List, Optional, Sequence, Tuple

BASE_SEMI: Dict[str, int] = {"c": 0, "d": 2, "e": 4, "f": 5, "g": 7, "a": 9, "b": 11}
S4_PERMS: List[Tuple[int, int, int, int]] = list(itertools.permutations(range(4)))
TON_INV: Dict[int, Tuple[int, int]] = {(3 * a + 4 * b) % 12: (a, b) for a in range(4) for b in range(3)}
C_TON: List[List[float]] = [
    [
        float(
            min(abs(TON_INV[i][0] - TON_INV[j][0]), 4 - abs(TON_INV[i][0] - TON_INV[j][0]))
            + min(abs(TON_INV[i][1] - TON_INV[j][1]), 3 - abs(TON_INV[i][1] - TON_INV[j][1]))
        )
        for j in range(12)
    ]
    for i in range(12)
]
DEFAULT_EPS = 0.05
GIBBS_TON: List[List[float]] = [[math.exp(-C_TON[i][j] / DEFAULT_EPS) for j in range(12)] for i in range(12)]


def norm_p(v: Sequence[float]) -> List[float]:
    s = sum(v)
    if s <= 0.0:
        raise ValueError("Probability vector sum must be positive")
    return [x / s for x in v]


def circular_w1(p: Sequence[float], q: Sequence[float]) -> float:
    """Exact circular Wasserstein-1 (CEMD) on Z_n via prefix-excess median cut."""
    pn, qn = norm_p(p), norm_p(q)
    n = len(pn)
    cd: List[float] = []
    acc = 0.0
    for pk, qk in zip(pn, qn):
        acc += pk - qk
        cd.append(acc)
    sd = sorted(cd)
    med = 0.5 * (sd[(n - 1) // 2] + sd[n // 2])
    return sum(abs(x - med) for x in sd)


def linear_w1(p: Sequence[float], q: Sequence[float]) -> float:
    """1D linear Wasserstein-1 with artificial cut between pitch classes 11 (B) and 0 (C)."""
    pn, qn = norm_p(p), norm_p(q)
    acc = 0.0
    tot = 0.0
    for pk, qk in zip(pn[:-1], qn[:-1]):
        acc += pk - qk
        tot += abs(acc)
    return tot


def sinkhorn_ot(p: Sequence[float], q: Sequence[float], cost_mat: List[List[float]] = C_TON, eps: float = DEFAULT_EPS, iters: int = 30) -> float:
    """Fast multiplicative Sinkhorn-Knopp scaling on active supports."""
    pn, qn = norm_p(p), norm_p(q)
    supp_p = [i for i in range(len(pn)) if pn[i] > 1e-12]
    supp_q = [j for j in range(len(qn)) if qn[j] > 1e-12]
    g_mat = GIBBS_TON if (cost_mat is C_TON and abs(eps - DEFAULT_EPS) < 1e-12) else [
        [math.exp(-cost_mat[i][j] / eps) for j in range(len(qn))] for i in range(len(pn))
    ]
    u = {i: 1.0 for i in supp_p}
    v = {j: 1.0 for j in supp_q}
    for _ in range(iters):
        for i in supp_p:
            gi = g_mat[i]
            u[i] = pn[i] / sum(gi[j] * v[j] for j in supp_q)
        for j in supp_q:
            v[j] = qn[j] / sum(g_mat[i][j] * u[i] for i in supp_p)
    return sum(u[i] * g_mat[i][j] * v[j] * cost_mat[i][j] for i in supp_p for j in supp_q)


def l1_d(p: Sequence[float], q: Sequence[float]) -> float:
    return sum(abs(a - b) for a, b in zip(norm_p(p), norm_p(q)))


def l2_d(p: Sequence[float], q: Sequence[float]) -> float:
    return math.sqrt(sum((a - b) ** 2 for a, b in zip(norm_p(p), norm_p(q))))


def cos_d(p: Sequence[float], q: Sequence[float]) -> float:
    pn, qn = norm_p(p), norm_p(q)
    return 1.0 - sum(a * b for a, b in zip(pn, qn)) / math.sqrt(sum(a * a for a in pn) * sum(b * b for b in qn))


def jsd_d(p: Sequence[float], q: Sequence[float]) -> float:
    pn, qn = norm_p(p), norm_p(q)
    m = [0.5 * (a + b) for a, b in zip(pn, qn)]
    kl = lambda x, y: sum(xi * math.log(xi / yi) for xi, yi in zip(x, y) if xi > 1e-15)
    return 0.5 * (kl(pn, m) + kl(qn, m))


def pearson(x: Sequence[float], y: Sequence[float]) -> float:
    mx = sum(x) / len(x)
    my = sum(y) / len(y)
    return sum((a - mx) * (b - my) for a, b in zip(x, y)) / math.sqrt(
        sum((a - mx) ** 2 for a in x) * sum((b - my) ** 2 for b in y)
    )


def z12_d(a: int, b: int) -> int:
    d = abs((a % 12) - (b % 12))
    return min(d, 12 - d)


def parse_kern_pitch(tok: str) -> Optional[Tuple[int, bool]]:
    tok = tok.split(" ")[0]
    if tok == "." or "r" in tok or tok.startswith(("=", "*", "!")):
        return None
    fermata = ";" in tok
    letters = [ch for ch in tok if ch in "cdefgabCDEFGAB"]
    if not letters:
        return None
    ch0 = letters[0]
    k = sum(1 for ch in letters if ch == ch0)
    base = BASE_SEMI[ch0.lower()]
    midi = (60 + 12 * (k - 1) + base) if ch0.islower() else (60 - 12 * k + base)
    midi += tok.count("#") - tok.count("-")
    return midi, fermata


def pc_multiset_dist(s4: Tuple[int, int, int, int]) -> List[float]:
    h = [0.0] * 12
    for x in s4:
        h[x % 12] += 0.25
    return h


def pc_set_dist(s4: Tuple[int, int, int, int]) -> List[float]:
    pcs = set(x % 12 for x in s4)
    w = 1.0 / len(pcs)
    return [w if k in pcs else 0.0 for k in range(12)]


def is_psd_pivoted_ldlt(mat_in: List[List[float]], tol: float = 1e-10) -> bool:
    """Fast O(N^3 / 6) diagonal-pivoted LDL^T positive semidefiniteness check."""
    n = len(mat_in)
    a = [row[:] for row in mat_in]
    for k in range(n):
        piv = max(range(k, n), key=lambda i: a[i][i])
        if a[piv][piv] < -tol:
            return False
        if piv != k:
            a[k], a[piv] = a[piv], a[k]
            for r in range(n):
                a[r][k], a[r][piv] = a[r][piv], a[r][k]
        akk = a[k][k]
        if akk <= tol:
            for i in range(k + 1, n):
                if a[i][i] < -tol or abs(a[i][k]) > 1e-7:
                    return False
            continue
        inv_akk = 1.0 / akk
        for i in range(k + 1, n):
            lik = a[i][k] * inv_akk
            ai = a[i]
            ak = a[k]
            for j in range(i, n):
                ai[j] -= lik * ak[j]
            for j in range(k + 1, i):
                ai[j] = a[j][i]
            if ai[i] < -tol:
                return False
    return True


def jacobi_eigs(mat_in: List[List[float]], sweeps: int = 5) -> List[float]:
    n = len(mat_in)
    a = [row[:] for row in mat_in]
    for _ in range(sweeps):
        max_off = 0.0
        for p in range(n):
            ap = a[p]
            for q in range(p + 1, n):
                apq = ap[q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) < 1e-11:
                    continue
                tau = (a[q][q] - ap[p]) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                app, aqq = ap[p], a[q][q]
                ap[p] = app - t * apq
                a[q][q] = aqq + t * apq
                ap[q] = a[q][p] = 0.0
                for k in range(p):
                    akp, akq = a[k][p], a[k][q]
                    a[k][p] = c * akp - s * akq
                    a[k][q] = s * akp + c * akq
                for k in range(p + 1, q):
                    apk, akq = ap[k], a[k][q]
                    ap[k] = c * apk - s * akq
                    a[k][q] = s * apk + c * akq
                for k in range(q + 1, n):
                    apk, aqk = ap[k], a[q][k]
                    ap[k] = c * apk - s * aqk
                    a[q][k] = s * apk + c * aqk
        if max_off < 1e-9:
            break
    return sorted(a[i][i] for i in range(n))


def evaluate_bach_corpus(corpus_path: Optional[str] = None) -> Dict[str, object]:
    if corpus_path is None:
        here = os.path.dirname(os.path.abspath(__file__))
        corpus_path = os.path.join(os.path.dirname(here), "artifacts", "bach_chorales_12_corpus.json")
    with open(corpus_path, "r", encoding="utf-8") as f:
        corpus = json.load(f)

    sha_matches = 0
    all_slices: List[Tuple[int, int, int, int]] = []
    all_transitions: List[Tuple[Tuple[int, int, int, int], Tuple[int, int, int, int], bool]] = []
    chorale_summaries = []

    for item in corpus["chorales"]:
        raw = base64.b64decode(item["content_b64"])
        git_sha = hashlib.sha1(f"blob {len(raw)}\0".encode("utf-8") + raw).hexdigest()
        if git_sha == item["sha"]:
            sha_matches += 1
        text = raw.decode("utf-8", errors="replace")
        active: List[Optional[int]] = [None, None, None, None]
        c_slices: List[Tuple[Tuple[int, int, int, int], bool]] = []
        for line in text.splitlines():
            if not line or line.startswith(("!", "*", "=")):
                continue
            parts = line.split("\t")
            if len(parts) < 4:
                continue
            parts = parts[:4]
            if any("r" in p for p in parts):
                active = [None, None, None, None]
                continue
            ferm = False
            for v in range(4):
                if parts[v] != ".":
                    res = parse_kern_pitch(parts[v])
                    if res is not None:
                        active[v], f_v = res
                        ferm = ferm or f_v
            if all(x is not None for x in active):
                tup = (int(active[0]), int(active[1]), int(active[2]), int(active[3]))
                if not c_slices or c_slices[-1][0] != tup or ferm:
                    if c_slices and c_slices[-1][0] == tup and ferm:
                        c_slices[-1] = (tup, True)
                    else:
                        c_slices.append((tup, ferm))
        c_trans = []
        for idx in range(len(c_slices) - 1):
            s1, f1 = c_slices[idx]
            s2, f2 = c_slices[idx + 1]
            if f1 or s1 == s2:
                continue
            c_trans.append((s1, s2, f2))
        all_slices.extend(s for s, _ in c_slices)
        all_transitions.extend(c_trans)
        chorale_summaries.append(
            {
                "name": item["name"],
                "bwv": item["bwv"],
                "sha": item["sha"],
                "git_sha_verified": git_sha == item["sha"],
                "salami_slices": len(c_slices),
                "within_phrase_transitions": len(c_trans),
                "cadential_arrivals": sum(1 for _, _, f2 in c_trans if f2),
            }
        )

    harm_trans = [(s1, s2, is_cad) for (s1, s2, is_cad) in all_transitions if pc_multiset_dist(s1) != pc_multiset_dist(s2)]
    d_t4_list, d_satb_mod12, d_satb_real = [], [], []
    w1_multi, w1_set, w1_lin, ton_sink, ton_exact, l1_m, l2_m, cos_m, jsd_m = [], [], [], [], [], [], [], [], []
    birkhoff_max_err = 0.0
    exact_opt_satb_hits = 0
    cad_excess, int_excess = [], []
    cad_ton_ratio, int_ton_ratio = [], []
    card_change_errs, same_card_errs = [], []
    sink_cache: Dict[Tuple[Tuple[float, ...], Tuple[float, ...]], float] = {}

    for s1, s2, is_cad in harm_trans:
        p1, p2 = pc_multiset_dist(s1), pc_multiset_dist(s2)
        ps1, ps2 = pc_set_dist(s1), pc_set_dist(s2)
        dt4 = min(sum(z12_d(s1[v], s2[perm[v]]) for v in range(4)) for perm in S4_PERMS)
        dton_ex = 0.25 * min(sum(C_TON[s1[v] % 12][s2[perm[v]] % 12] for v in range(4)) for perm in S4_PERMS)
        ds_m12 = sum(z12_d(s1[v], s2[v]) for v in range(4))
        ds_real = sum(abs(s2[v] - s1[v]) for v in range(4))
        cw1 = circular_w1(p1, p2)
        cw1_s = circular_w1(ps1, ps2)
        ckey = (tuple(p1), tuple(p2))
        if ckey not in sink_cache:
            sink_cache[ckey] = sinkhorn_ot(p1, p2)
        ton_s = sink_cache[ckey]
        birkhoff_max_err = max(birkhoff_max_err, abs(4.0 * cw1 - dt4))
        set_err = abs(4.0 * cw1_s - dt4)
        if len({x % 12 for x in s1}) != len({x % 12 for x in s2}):
            card_change_errs.append(set_err)
        else:
            same_card_errs.append(set_err)
        if ds_m12 == dt4:
            exact_opt_satb_hits += 1
        exc = ds_m12 - dt4
        if is_cad:
            cad_excess.append(exc)
            if cw1 > 1e-9:
                cad_ton_ratio.append(dton_ex / cw1)
        else:
            int_excess.append(exc)
            if cw1 > 1e-9:
                int_ton_ratio.append(dton_ex / cw1)
        d_t4_list.append(float(dt4))
        d_satb_mod12.append(float(ds_m12))
        d_satb_real.append(float(ds_real))
        w1_multi.append(cw1)
        w1_set.append(cw1_s)
        w1_lin.append(linear_w1(p1, p2))
        ton_sink.append(ton_s)
        ton_exact.append(dton_ex)
        l1_m.append(l1_d(p1, p2))
        l2_m.append(l2_d(p1, p2))
        cos_m.append(cos_d(p1, p2))
        jsd_m.append(jsd_d(p1, p2))

    vec_counts = Counter(tuple(pc_multiset_dist(s)) for s in all_slices)
    top_vecs = [v for v, _ in vec_counts.most_common(64)]
    m_u = len(top_vecs)
    top_pcs = [tuple(pc for pc, val in enumerate(v) for _ in range(round(val * 4))) for v in top_vecs]
    d_cemd = [[0.0] * m_u for _ in range(m_u)]
    d_ton = [[0.0] * m_u for _ in range(m_u)]
    d_l1_mat = [[0.0] * m_u for _ in range(m_u)]
    for i in range(m_u):
        for j in range(i + 1, m_u):
            d_cemd[i][j] = d_cemd[j][i] = circular_w1(top_vecs[i], top_vecs[j])
            d_l1_mat[i][j] = d_l1_mat[j][i] = l1_d(top_vecs[i], top_vecs[j])
            a4, b4 = top_pcs[i], top_pcs[j]
            d_ton[i][j] = d_ton[j][i] = 0.25 * min(sum(C_TON[a4[v]][b4[perm[v]]] for v in range(4)) for perm in S4_PERMS)

    lo, hi = 1.0, 2.0
    for _ in range(14):
        mid = 0.5 * (lo + hi)
        k_mid = [[math.exp(-mid * d_cemd[i][j]) for j in range(m_u)] for i in range(m_u)]
        if is_psd_pivoted_ldlt(k_mid):
            hi = mid
        else:
            lo = mid
    gamma_c_cemd = round(0.5 * (lo + hi), 4)

    vendi_profiles = {}
    for name, d_mat in [("CEMD", d_cemd), ("Tonnetz", d_ton), ("L1", d_l1_mat)]:
        vendi_profiles[name] = {}
        for gamma in (0.5, 1.0, 2.0, 4.0):
            k_mat = [[math.exp(-gamma * d_mat[i][j]) for j in range(m_u)] for i in range(m_u)]
            eigs = jacobi_eigs(k_mat, sweeps=4)
            lmin = eigs[0]
            peigs = [max(0.0, e) / m_u for e in eigs]
            ps = sum(peigs)
            peigs = [e / ps for e in peigs]
            vs1 = math.exp(-sum(e * math.log(e) for e in peigs if e > 1e-15))
            vs2 = 1.0 / sum(e * e for e in peigs)
            vendi_profiles[name][str(gamma)] = {
                "lambda_min": round(lmin, 6),
                "is_psd": bool(lmin >= -1e-9),
                "VS_1": round(vs1, 4),
                "VS_2": round(vs2, 4),
            }

    metrics = [
        ("CEMD_multiset", w1_multi),
        ("CEMD_set_unweighted", w1_set),
        ("Linear_W1_cutB_C", w1_lin),
        ("Tonnetz_2D_Sinkhorn", ton_sink),
        ("Tonnetz_2D_Exact", ton_exact),
        ("L1", l1_m),
        ("L2", l2_m),
        ("Cosine", cos_m),
        ("JSD", jsd_m),
    ]
    return {
        "chorale_count": len(corpus["chorales"]),
        "git_blob_sha_verified_count": sha_matches,
        "total_4voice_salami_slices": len(all_slices),
        "within_phrase_transitions": len(all_transitions),
        "harmonic_multiset_transitions": len(harm_trans),
        "cadential_transitions": sum(1 for _, _, c in harm_trans if c),
        "unique_4voice_pc_distributions": len(vec_counts),
        "birkhoff_4x_cemd_eq_dt4_max_abs_err": birkhoff_max_err,
        "exact_kantorovich_satb_optimality_hits": exact_opt_satb_hits,
        "exact_kantorovich_satb_optimality_rate": round(exact_opt_satb_hits / len(harm_trans), 6),
        "unweighted_set_distortion": {
            "cardinality_change_count": len(card_change_errs),
            "cardinality_change_mean_semitone_err": round(sum(card_change_errs) / len(card_change_errs), 4),
            "same_cardinality_count": len(same_card_errs),
            "same_cardinality_mean_semitone_err": round(sum(same_card_errs) / len(same_card_errs), 4),
        },
        "pearson_vs_d_T4_min": {k: round(pearson(d_t4_list, v), 6) for k, v in metrics},
        "pearson_vs_d_SATB_mod12": {k: round(pearson(d_satb_mod12, v), 6) for k, v in metrics},
        "pearson_vs_d_SATB_real_midi": {k: round(pearson(d_satb_real, v), 6) for k, v in metrics},
        "counterpoint_cadential_signature": {
            "cadential_excess_mean_semitones": round(sum(cad_excess) / len(cad_excess), 4),
            "interior_excess_mean_semitones": round(sum(int_excess) / len(int_excess), 4),
            "cadential_to_interior_excess_ratio": round(
                (sum(cad_excess) / len(cad_excess)) / (sum(int_excess) / len(int_excess)), 4
            ),
            "tonnetz_over_cemd_cadential": round(sum(cad_ton_ratio) / len(cad_ton_ratio), 4),
            "tonnetz_over_cemd_interior": round(sum(int_ton_ratio) / len(int_ton_ratio), 4),
        },
        "schoenberg_critical_gamma_c_cemd_top64": gamma_c_cemd,
        "vendi_top64_profiles": vendi_profiles,
        "chorales": chorale_summaries,
    }


if __name__ == "__main__":
    print(json.dumps(evaluate_bach_corpus(), indent=2))
