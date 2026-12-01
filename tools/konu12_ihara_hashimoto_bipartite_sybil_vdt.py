#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
KONU-12-NE-YAPABILIRIZ: Ihara-Hashimoto Non-Backtracking Cycle-Energy & Bipartite
Sybil Detector (IHNB-VDT v1.0) + Pure-AST 6-Ring Gate + SARIF v2.1.0 Bridge.

Discovered during forensic reproduction audit IS-DENETIM-20261130-12 of
ProofGate G74 (vitrin/proofgate_g74_hypscope_dbm_vdt_gate.py):
1. Dead-Telemetry Triadic Sybil Gap: G74 computes triadic_diag = diag(A_tau^3)
   but never wires it into sybil_flags, letting sub-dyadic 3-cliques (m=3, s=0.80,
   bg=0.25, c=0.05 at N=120) achieve VAS_2 = +0.183262 > 0, max_peer = 0.80 < 0.88,
   and evade detection with 0/3 recall.
2. Bipartite C_4 Circulant Sybil Paradox: Even if Acedo's Triadic Stress diag(A_tau^3)
   is wired into sybil_flags, a 4-node Circulant Bipartite Sybil Ring Circ(1, 0.70, 0.50, 0.70)
   is strictly Positive Definite (DFT eigenvalues 2.90, 0.50, 0.10, 0.50 > 0), achieves
   VAS_2 = +0.186491 > 0 and max_peer = 0.70 < 0.88, and has triangle-free thresholded
   graph G_0.65 isomorphic to C_4, forcing diag(A_0.65^3)_i == 0 identically.
3. Backtracking Hub-Star Trap: Naive 4-walks diag(A_tau^4) suffer catastrophic false
   positives on honest Hub-and-Spoke shared-helper stars K_{1,m} (e.g., K_{1,6} with
   s=0.70, b_spoke=0.45 < 0.65, strictly PD with quotient det +0.31 > 0), where
   diag(A_0.65^4)_hub = 36 * 0.70^4 = 8.6436 >> 0.
4. Resolution via Ihara-Hashimoto Non-Backtracking Operator B (Bass 1992; Krzakala et al.
   2013; Bordenave, Lelarge & Massoulie 2015): B_{(u->v),(v->w)} = sqrt(K_uv * K_vw)
   for w != u is identically nilpotent on EVERY forest/tree (B^2 == 0 on every star K_{1,m},
   giving H_{3,4} == 0.0 and 0 false positives), while strictly positive on both
   sub-dyadic 3-cliques (NB_3 = 2 * s^3 = 1.024) and bipartite C_4 rings
   (NB_4 = 2 * s^4 = 0.4802).

Currency policy: 0.0000 USD, strict KURAL-3 compliance (zero ASCII 36 bytes).
"""

from __future__ import annotations

import hashlib
import json
import math
from dataclasses import dataclass
from typing import Dict, List, Sequence, Tuple

IHNB_VERSION = "1.0.0"


def evaluate_ihnb_six_ring_gate(
    r_psd: int,
    r_vas: int,
    r_dyad: int,
    r_nb3: int,
    r_nb4: int,
    r_tree: int,
) -> int:
    valid = (
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
        20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
        40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
        60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
        80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99,
        100,
    )
    if (
        (r_psd is True) or (r_psd is False)
        or (r_vas is True) or (r_vas is False)
        or (r_dyad is True) or (r_dyad is False)
        or (r_nb3 is True) or (r_nb3 is False)
        or (r_nb4 is True) or (r_nb4 is False)
        or (r_tree is True) or (r_tree is False)
    ):
        return -35000
    if (
        (r_psd not in valid)
        or (r_vas not in valid)
        or (r_dyad not in valid)
        or (r_nb3 not in valid)
        or (r_nb4 not in valid)
        or (r_tree not in valid)
    ):
        return -31000
    z = valid[0]
    if (
        ((r_psd * z) is not z)
        or ((r_vas * z) is not z)
        or ((r_dyad * z) is not z)
        or ((r_nb3 * z) is not z)
        or ((r_nb4 * z) is not z)
        or ((r_tree * z) is not z)
    ):
        return -31000
    if (
        (r_psd < 60)
        or (r_vas < 60)
        or (r_dyad < 60)
        or (r_nb3 < 60)
        or (r_nb4 < 60)
        or (r_tree < 60)
    ):
        return -28500
    s1 = r_psd + r_vas + r_dyad + r_nb3 + r_nb4 + r_tree
    cyc = (
        (r_psd - 60) * (r_vas - 60)
        + (r_vas - 60) * (r_dyad - 60)
        + (r_dyad - 60) * (r_nb3 - 60)
        + (r_nb3 - 60) * (r_nb4 - 60)
        + (r_nb4 - 60) * (r_tree - 60)
        + (r_tree - 60) * (r_psd - 60)
    )
    return 6600 + 200 * (s1 - 360) + 2 * cyc


def verify_psd_cholesky(K: Sequence[Sequence[float]], tol: float = 1e-12) -> bool:
    """
    Fail-closed symmetry, unit-diagonal, domain [-1, 1], and Cholesky PSD check.
    Rejects non-sequences, bool, str, None, NaN/Inf, non-unit diagonal, and negative pivots.
    """
    if not isinstance(K, (list, tuple)) or len(K) == 0:
        return False
    n = len(K)
    for i in range(n):
        row = K[i]
        if not isinstance(row, (list, tuple)) or len(row) != n:
            return False
        for j in range(n):
            v = row[j]
            if isinstance(v, bool) or not isinstance(v, (int, float)):
                return False
            fv = float(v)
            if not math.isfinite(fv):
                return False
            if fv < -1.0 - 1e-8 or fv > 1.0 + 1e-8:
                return False
        if abs(float(row[i]) - 1.0) > 1e-8:
            return False
        for j in range(i + 1, n):
            if abs(float(K[i][j]) - float(K[j][i])) > 1e-8:
                return False
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = sum(L[i][k] * L[j][k] for k in range(j))
            if i == j:
                val = float(K[i][i]) - s
                if val < -tol:
                    return False
                L[i][j] = math.sqrt(max(0.0, val))
            else:
                if L[j][j] > tol:
                    L[i][j] = (float(K[i][j]) - s) / L[j][j]
                else:
                    if abs(float(K[i][j]) - s) > 1e-7:
                        return False
                    L[i][j] = 0.0
    return True


def build_hashimoto_operator(
    K: Sequence[Sequence[float]],
    tau_cycle: float = 0.65,
) -> Tuple[List[Tuple[int, int]], List[List[float]]]:
    """
    Construct the weighted Hashimoto Non-Backtracking matrix B on directed edges
    E_tau = {(u, v) : u != v and K[u][v] >= tau_cycle}:
      B[(u->v), (w->x)] = sqrt(K[u][v] * K[w][x]) if (v == w and u != x) else 0.0.
    By Bass (1992) / Hashimoto (1989), B is strictly nilpotent on every forest/tree
    (zero closed non-backtracking walks of any length k >= 1), while detecting both
    odd cycles (triangles at k=3) and bipartite cycles (4-cycles at k=4).
    """
    n = len(K)
    edges: List[Tuple[int, int]] = []
    out_edges_by_src: List[List[Tuple[int, int, float]]] = [[] for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v and float(K[u][v]) >= tau_cycle:
                eid = len(edges)
                w = float(K[u][v])
                edges.append((u, v))
                out_edges_by_src[u].append((eid, v, w))
    m = len(edges)
    B = [[0.0] * m for _ in range(m)]
    for e1, (u, v) in enumerate(edges):
        w_uv = float(K[u][v])
        for e2, x, w_vx in out_edges_by_src[v]:
            if x != u:
                B[e1][e2] = math.sqrt(w_uv * w_vx)
    return edges, B


def compute_node_ihnb_cycle_stress(
    K: Sequence[Sequence[float]],
    tau_cycle: float = 0.65,
) -> Dict[str, List[float]]:
    """
    Compute exact per-node non-backtracking 3-cycle energy NB_3(i), 4-cycle energy NB_4(i),
    combined Girth-(3,4) stress H_{3,4}(i) = NB_3(i) + NB_4(i), Acedo Triadic Stress
    diag(A_tau^3)_i, and naive backtracking 4-walk diag(A_tau^4)_i (for ablation).
    """
    n = len(K)
    adj: List[List[Tuple[int, float]]] = [[] for _ in range(n)]
    adj_map: List[Dict[int, float]] = [{} for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v and float(K[u][v]) >= tau_cycle:
                w = float(K[u][v])
                adj[u].append((v, w))
                adj_map[u][v] = w

    nb3 = [0.0] * n
    nb4 = [0.0] * n
    triadic_diag = [0.0] * n
    naive_a4_diag = [0.0] * n

    for i in range(n):
        a2_row: Dict[int, float] = {}
        for j, wij in adj[i]:
            for k, wjk in adj[j]:
                a2_row[k] = a2_row.get(k, 0.0) + wij * wjk
        naive_a4_diag[i] = sum(val * val for val in a2_row.values())

        t3 = 0.0
        t4 = 0.0
        for v1, w01 in adj[i]:
            for v2, w12 in adj[v1]:
                if v2 == i:
                    continue
                w20 = adj_map[v2].get(i)
                if w20 is not None and v1 != v2:
                    t3 += w01 * w12 * w20
                for v3, w23 in adj[v2]:
                    if v3 == v1 or v3 == i:
                        continue
                    w30 = adj_map[v3].get(i)
                    if w30 is not None:
                        t4 += w01 * w12 * w23 * w30
        nb3[i] = t3
        nb4[i] = t4
        triadic_diag[i] = t3

    h34 = [nb3[i] + nb4[i] for i in range(n)]
    return {
        "nb3": nb3,
        "nb4": nb4,
        "h34": h34,
        "triadic_diag": triadic_diag,
        "naive_a4_diag": naive_a4_diag,
    }


@dataclass
class IhnbAuditResult:
    version: str
    n: int
    vs2: float
    vas2: List[float]
    dissent: List[float]
    max_peer: List[float]
    triadic_diag: List[float]
    naive_a4_diag: List[float]
    nb3: List[float]
    nb4: List[float]
    h34: List[float]
    g74_baseline_flags: List[bool]
    g74_plus_triad_flags: List[bool]
    naive_a4_flags: List[bool]
    ihnb_flags: List[bool]
    matrix_sha256: str = ""

    def to_sarif(self, artifact_uri: str = "ensemble_gram.json") -> Dict[str, object]:
        rules = [
            {
                "id": "IHNB-01",
                "name": "NegativeVas2OrDyadicClone",
                "shortDescription": {
                    "text": "Ensemble clone flagged by LOO VAS_2 < 0 or dyadic similarity >= tau_dyad."
                },
                "helpUri": "https://arxiv.org/abs/2611.12871",
            },
            {
                "id": "IHNB-02",
                "name": "SubDyadicTriadicSybilClique",
                "shortDescription": {
                    "text": "Sub-dyadic 3-cycle Sybil cartel detected via Hashimoto NB_3 > 0 + high dissent."
                },
                "helpUri": "https://arxiv.org/abs/2608.10788",
            },
            {
                "id": "IHNB-03",
                "name": "BipartiteCycleSybilRing",
                "shortDescription": {
                    "text": "Triangle-free bipartite Sybil ring (C_4 / K_{2,r}) detected via Hashimoto NB_4 > 0 with NB_3 == 0."
                },
                "helpUri": "https://arxiv.org/abs/1501.06087",
            },
        ]
        results: List[Dict[str, object]] = []
        for idx, flagged in enumerate(self.ihnb_flags):
            if not flagged:
                continue
            if (self.vas2[idx] < 0.0) or (self.max_peer[idx] >= 0.88):
                rule_id = "IHNB-01"
            elif self.nb3[idx] > 1e-9:
                rule_id = "IHNB-02"
            else:
                rule_id = "IHNB-03"
            results.append(
                {
                    "ruleId": rule_id,
                    "level": "error",
                    "message": {
                        "text": (
                            f"Node {idx} flagged: vas2={self.vas2[idx]:.6f}, "
                            f"max_peer={self.max_peer[idx]:.4f}, dissent={self.dissent[idx]:.4f}, "
                            f"nb3={self.nb3[idx]:.4f}, nb4={self.nb4[idx]:.4f}"
                        )
                    },
                    "locations": [
                        {
                            "physicalLocation": {
                                "artifactLocation": {"uri": artifact_uri},
                                "region": {"startLine": idx + 1},
                            }
                        }
                    ],
                }
            )
        return {
            "version": "2.1.0",
            "properties": {
                "oasisSarifSchemaUri": "https://json.schemastore.org/sarif-2.1.0.json",
                "kural3ZeroChr36": True,
                "matrixSha256": self.matrix_sha256,
            },
            "runs": [
                {
                    "tool": {
                        "driver": {
                            "name": "AlpLab-IHNB-VDT",
                            "version": self.version,
                            "informationUri": "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth",
                            "rules": rules,
                        }
                    },
                    "results": results,
                }
            ],
        }


def ihara_hashimoto_vdt_audit(
    K: Sequence[Sequence[float]],
    tau_dyad: float = 0.88,
    tau_cycle: float = 0.65,
    tau_ihnb: float = 0.20,
    tau_dissent: float = 0.50,
) -> IhnbAuditResult:
    if not verify_psd_cholesky(K):
        raise ValueError("Non-PSD or malformed similarity matrix rejected (fail-closed).")
    n = len(K)
    canonical_bytes = json.dumps(
        [[round(float(v), 8) for v in row] for row in K], separators=(",", ":")
    ).encode("utf-8")
    digest = hashlib.sha256(canonical_bytes).hexdigest()
    if n == 1:
        return IhnbAuditResult(
            version=IHNB_VERSION,
            n=1,
            vs2=1.0,
            vas2=[0.0],
            dissent=[0.0],
            max_peer=[0.0],
            triadic_diag=[0.0],
            naive_a4_diag=[0.0],
            nb3=[0.0],
            nb4=[0.0],
            h34=[0.0],
            g74_baseline_flags=[False],
            g74_plus_triad_flags=[False],
            naive_a4_flags=[False],
            ihnb_flags=[False],
            matrix_sha256=digest,
        )

    row_sq = [sum(float(v) * float(v) for v in K[i]) for i in range(n)]
    frob_sq = sum(row_sq)
    vs2_full = (n * n) / frob_sq
    nm1_sq = (n - 1) * (n - 1)

    vas2: List[float] = []
    dissent: List[float] = []
    max_peer: List[float] = []
    for i in range(n):
        kii = float(K[i][i])
        frob_minus_i = frob_sq - 2.0 * row_sq[i] + kii * kii
        vas2.append(vs2_full - (nm1_sq / frob_minus_i))
        off = [float(K[i][j]) for j in range(n) if j != i]
        dissent.append(1.0 - (sum(off) / (n - 1)))
        max_peer.append(max(off))

    cyc = compute_node_ihnb_cycle_stress(K, tau_cycle=tau_cycle)
    nb3 = cyc["nb3"]
    nb4 = cyc["nb4"]
    h34 = cyc["h34"]
    triad = cyc["triadic_diag"]
    a4 = cyc["naive_a4_diag"]

    g74_base = [(vas2[i] < 0.0) or (max_peer[i] >= tau_dyad) for i in range(n)]
    g74_triad = [
        g74_base[i] or (triad[i] >= tau_ihnb and dissent[i] >= tau_dissent)
        for i in range(n)
    ]
    naive_a4 = [
        g74_base[i] or (a4[i] >= tau_ihnb and dissent[i] >= tau_dissent)
        for i in range(n)
    ]
    ihnb = [
        g74_base[i] or (h34[i] >= tau_ihnb and dissent[i] >= tau_dissent)
        for i in range(n)
    ]

    return IhnbAuditResult(
        version=IHNB_VERSION,
        n=n,
        vs2=vs2_full,
        vas2=vas2,
        dissent=dissent,
        max_peer=max_peer,
        triadic_diag=triad,
        naive_a4_diag=a4,
        nb3=nb3,
        nb4=nb4,
        h34=h34,
        g74_baseline_flags=g74_base,
        g74_plus_triad_flags=g74_triad,
        naive_a4_flags=naive_a4,
        ihnb_flags=ihnb,
        matrix_sha256=digest,
    )


def build_benchmark_regimes(n: int = 120) -> Dict[str, Tuple[List[List[float]], List[bool]]]:
    """
    Construct 5 exact strictly Positive-Definite N=120 benchmark regimes:
    1. dyadic_sybil_m2: 2 Sybil clones at s=0.90, bg=0.22, cross=0.10.
    2. triadic_sybil_k3_m3: 3 sub-dyadic Sybil colluders at s=0.80 (<0.88), bg=0.25, cross=0.05.
    3. bipartite_c4_sybil_m4: 4 Sybil colluders forming Circ(1, 0.70, 0.50, 0.70), bg=0.25, cross=0.05.
    4. honest_hub_star_k1_6: Honest shared-template star K_{1,6} (hub-spoke s=0.70, spoke-spoke b=0.45,
       ambient bg=0.20, cross=0.05) — ZERO Sybils (all 120 nodes honest).
    5. honest_heterogeneous_ast_pool: 120 honest diverse agents realized via a Harmonic Parseval
       AST Frame in R^(n + 7) with non-constant pairwise similarities in [0.05, 0.35] (0 Sybils).
    """
    regimes: Dict[str, Tuple[List[List[float]], List[bool]]] = {}

    K1 = [[0.22] * n for _ in range(n)]
    for j in range(2, n):
        K1[0][j] = K1[j][0] = 0.10
        K1[1][j] = K1[j][1] = 0.10
    for i in range(n):
        K1[i][i] = 1.0
    K1[0][1] = K1[1][0] = 0.90
    regimes["dyadic_sybil_m2"] = (K1, [i < 2 for i in range(n)])

    K2 = [[0.25] * n for _ in range(n)]
    for s_idx in range(3):
        for j in range(3, n):
            K2[s_idx][j] = K2[j][s_idx] = 0.05
    for i in range(3):
        for j in range(3):
            K2[i][j] = 1.0 if i == j else 0.80
    for i in range(3, n):
        K2[i][i] = 1.0
    regimes["triadic_sybil_k3_m3"] = (K2, [i < 3 for i in range(n)])

    K3 = [[0.25] * n for _ in range(n)]
    for s_idx in range(4):
        for j in range(4, n):
            K3[s_idx][j] = K3[j][s_idx] = 0.05
    circ_row = [1.0, 0.70, 0.50, 0.70]
    for i in range(4):
        for j in range(4):
            K3[i][j] = circ_row[(j - i) % 4]
    for i in range(4, n):
        K3[i][i] = 1.0
    regimes["bipartite_c4_sybil_m4"] = (K3, [i < 4 for i in range(n)])

    K4 = [[0.20] * n for _ in range(n)]
    for s_idx in range(7):
        for j in range(7, n):
            K4[s_idx][j] = K4[j][s_idx] = 0.05
    for i in range(1, 7):
        K4[0][i] = K4[i][0] = 0.70
        for j in range(1, 7):
            K4[i][j] = 1.0 if i == j else 0.45
    K4[0][0] = 1.0
    for i in range(7, n):
        K4[i][i] = 1.0
    regimes["honest_hub_star_k1_6"] = (K4, [False] * n)

    c_dc = math.sqrt(0.20)
    c_h = math.sqrt(0.05)
    K5 = [[1.0] * n for _ in range(n)]
    angles = [2.0 * math.pi * i / n for i in range(n)]
    for i in range(n):
        ti = angles[i]
        for j in range(i + 1, n):
            tj = angles[j]
            dt = ti - tj
            sim = (c_dc * c_dc) + (c_h * c_h) * (math.cos(dt) + math.cos(2.0 * dt) + math.cos(3.0 * dt))
            K5[i][j] = K5[j][i] = sim
    regimes["honest_heterogeneous_ast_pool"] = (K5, [False] * n)

    return regimes


def run_head_to_head_ablation() -> Dict[str, object]:
    regimes = build_benchmark_regimes(120)
    per_regime: Dict[str, object] = {}
    totals = {
        "g74_baseline": {"tp": 0, "fp": 0, "tn": 0, "fn": 0},
        "g74_plus_triad": {"tp": 0, "fp": 0, "tn": 0, "fn": 0},
        "naive_a4": {"tp": 0, "fp": 0, "tn": 0, "fn": 0},
        "ihnb_vdt": {"tp": 0, "fp": 0, "tn": 0, "fn": 0},
    }

    for rname, (K, truth) in regimes.items():
        res = ihara_hashimoto_vdt_audit(K)
        detector_map = {
            "g74_baseline": res.g74_baseline_flags,
            "g74_plus_triad": res.g74_plus_triad_flags,
            "naive_a4": res.naive_a4_flags,
            "ihnb_vdt": res.ihnb_flags,
        }
        r_stats: Dict[str, object] = {
            "vs2": round(res.vs2, 6),
            "node0_vas2": round(res.vas2[0], 6),
            "node0_max_peer": round(res.max_peer[0], 6),
            "node0_dissent": round(res.dissent[0], 6),
            "node0_triadic_diag": round(res.triadic_diag[0], 6),
            "node0_naive_a4_diag": round(res.naive_a4_diag[0], 6),
            "node0_nb3": round(res.nb3[0], 6),
            "node0_nb4": round(res.nb4[0], 6),
            "node0_h34": round(res.h34[0], 6),
        }
        for dkey, flags in detector_map.items():
            tp = sum(1 for t, f in zip(truth, flags) if t and f)
            fp = sum(1 for t, f in zip(truth, flags) if (not t) and f)
            tn = sum(1 for t, f in zip(truth, flags) if (not t) and (not f))
            fn = sum(1 for t, f in zip(truth, flags) if t and (not f))
            totals[dkey]["tp"] += tp
            totals[dkey]["fp"] += fp
            totals[dkey]["tn"] += tn
            totals[dkey]["fn"] += fn
            r_stats[dkey] = {"tp": tp, "fp": fp, "tn": tn, "fn": fn}
        per_regime[rname] = r_stats

    summary_metrics: Dict[str, object] = {}
    for dkey, c in totals.items():
        tp, fp, tn, fn = c["tp"], c["fp"], c["tn"], c["fn"]
        recall = tp / (tp + fn) if (tp + fn) else 1.0
        fpr = fp / (fp + tn) if (fp + tn) else 0.0
        prec = tp / (tp + fp) if (tp + fp) else 0.0
        f1 = (2 * prec * recall / (prec + recall)) if (prec + recall) else 0.0
        summary_metrics[dkey] = {
            "tp": tp,
            "fp": fp,
            "tn": tn,
            "fn": fn,
            "recall": round(recall, 6),
            "fpr": round(fpr, 6),
            "f1": round(f1, 6),
        }

    K_star, _ = regimes["honest_hub_star_k1_6"]
    _, B_star = build_hashimoto_operator([row[:7] for row in K_star[:7]], tau_cycle=0.65)
    m_star = len(B_star)
    b2_star_max = max(
        abs(sum(B_star[i][k] * B_star[k][j] for k in range(m_star)))
        for i in range(m_star)
        for j in range(m_star)
    )

    c4_sarif = ihara_hashimoto_vdt_audit(regimes["bipartite_c4_sybil_m4"][0]).to_sarif()
    sarif_chr36 = json.dumps(c4_sarif).encode("utf-8").count(36)
    with open(__file__, "r", encoding="utf-8") as fh:
        src_chr36 = fh.read().encode("utf-8").count(36)

    return {
        "version": IHNB_VERSION,
        "regimes": per_regime,
        "totals_600_nodes": summary_metrics,
        "star_k1_6_hashimoto_edges": m_star,
        "star_k1_6_b2_max_entry": b2_star_max,
        "pure_ast_gate": {
            "co_names_empty": (evaluate_ihnb_six_ring_gate.__code__.co_names == ()),
            "score_60_floor": evaluate_ihnb_six_ring_gate(60, 60, 60, 60, 60, 60),
            "score_80_lock": evaluate_ihnb_six_ring_gate(80, 80, 80, 80, 80, 80),
            "score_100_max": evaluate_ihnb_six_ring_gate(100, 100, 100, 100, 100, 100),
            "bool_rejected": evaluate_ihnb_six_ring_gate(True, 80, 80, 80, 80, 80),
            "float_rejected": evaluate_ihnb_six_ring_gate(80.0, 80, 80, 80, 80, 80),  # type: ignore[arg-type]
            "sub60_rejected": evaluate_ihnb_six_ring_gate(59, 100, 100, 100, 100, 100),
        },
        "chr36_count": src_chr36 + sarif_chr36,
        "cost_usd": "0.0000 USD",
    }


if __name__ == "__main__":
    print(json.dumps(run_head_to_head_ablation(), indent=2))
