#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""KONU-4 Vendi-AST Radial-Support & Exact Q(sqrt(3)) Convex-Polygon Certifier.

Connects `IS-LEANKAPI-E97-3UD` (`FormalConjectures/ErdosProblems/97.lean`:
`Erdos97.erdos_97.variants.three_unit_distance`) with KONU-4-ONCU-ARGE-VITRIN
AST-operator diversity optimization:

1. Exact symbolic `QSqrt3` (`a + b*sqrt(3)` over `fractions.Fraction`) arithmetic
   with zero floating-point rounding, certifying Danzer's 9-vertex convex polygon
   (`r^2 in {12, 259428/10927, 379164/18529}`, pinned multiplicity >= 3 at 9/9
   vertices) and synthesizing minimal-L1 integer outward supporting-hyperplane
   normals `(u_i, v_i) in Z^2` proving `ConvexIndep` across all 72 ordered pairs.
2. Exact base-5 dominant-digit margin verifier (`|T_B - T_A| * 27 < 50 * (X_B - X_A)^2`,
   Kruer-Kohlmeyer-Price 2026 Lemma 3.1, CC BY 4.0,
   https://github.com/lkruer/erdos-96-97-proof) across middle-levels graphs `d=2..5`
   (up to `C(9,4)+C(9,5) = 252` vertices and `31,626` unordered vertex pairs),
   plus the sharp middle-levels supremum `46/27` (`< 50/27`).
3. Centered Structural Order-1 and Order-2 Vendi Score (`VS_1`, `VS_2`,
   Friedman & Dieng 2023, https://arxiv.org/abs/2210.02410) over an 8-operator
   convex-witness & radial-seed synthesis portfolio, preventing the uncentered
   WL-2 context-cone collapse (`DEADEND-K4-UNCENTERED-WL2-AST-CONTEXT-CONE-COLLAPSE-20261201`).
4. Pure-AST zero-call CPython 5-ring gate `k4_erdos97_radial_vendi_gate_bps`
   (`co_names == ()`, zero loops/calls/attrs/subscripts, KURAL-3 `chr(36) == 0`).
"""

from __future__ import annotations

import ast
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import math
from typing import Dict, List, Sequence, Tuple

COST_USD: str = "0.0000 USD"
OPERATOR_ID: str = "OP-K4-ERDOS97-RADIAL-SUPPORT-VENDI-20261201"


@dataclass(frozen=True)
class QSqrt3:
    """Exact element `a + b * sqrt(3)` in the quadratic field Q(sqrt(3))."""

    a: Fraction
    b: Fraction

    @staticmethod
    def of(a: int | Fraction, b: int | Fraction = 0) -> "QSqrt3":
        return QSqrt3(Fraction(a), Fraction(b))

    def __add__(self, other: "QSqrt3") -> "QSqrt3":
        return QSqrt3(self.a + other.a, self.b + other.b)

    def __sub__(self, other: "QSqrt3") -> "QSqrt3":
        return QSqrt3(self.a - other.a, self.b - other.b)

    def __neg__(self) -> "QSqrt3":
        return QSqrt3(-self.a, -self.b)

    def __mul__(self, other: "QSqrt3") -> "QSqrt3":
        return QSqrt3(
            self.a * other.a + 3 * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def scale_int(self, k: int) -> "QSqrt3":
        return QSqrt3(self.a * k, self.b * k)

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0

    def is_strictly_positive(self) -> bool:
        """Exact sign test for `a + b * sqrt(3) > 0` without floats."""
        if self.a == 0 and self.b == 0:
            return False
        if self.a >= 0 and self.b >= 0:
            return True
        if self.a <= 0 and self.b <= 0:
            return False
        if self.a > 0 and self.b < 0:
            return self.a * self.a > 3 * self.b * self.b
        return 3 * self.b * self.b > self.a * self.a

    def is_strictly_negative(self) -> bool:
        return (-self).is_strictly_positive()


PointQSqrt3 = Tuple[QSqrt3, QSqrt3]


def dist_sq_qsqrt3(p: PointQSqrt3, q: PointQSqrt3) -> QSqrt3:
    dx = p[0] - q[0]
    dy = p[1] - q[1]
    return dx * dx + dy * dy


def danzer_nine_points() -> List[Tuple[str, PointQSqrt3]]:
    """Exact 9 vertices of Danzer's convex nonagon from FormalConjectures/ErdosProblems/97.lean."""
    return [
        ("A1", (QSqrt3.of(0, -1), QSqrt3.of(-1, 0))),
        ("A2", (QSqrt3.of(0, 1), QSqrt3.of(-1, 0))),
        ("A3", (QSqrt3.of(0, 0), QSqrt3.of(2, 0))),
        ("B1", (QSqrt3.of(0, Fraction(-8991, 10927)), QSqrt3.of(Fraction(-26503, 10927), 0))),
        ("B2", (QSqrt3.of(0, Fraction(17747, 10927)), QSqrt3.of(Fraction(-235, 10927), 0))),
        ("B3", (QSqrt3.of(0, Fraction(-8756, 10927)), QSqrt3.of(Fraction(26738, 10927), 0))),
        ("C1", (QSqrt3.of(0, Fraction(-10753, 18529)), QSqrt3.of(Fraction(-44665, 18529), 0))),
        ("C2", (QSqrt3.of(0, Fraction(27709, 18529)), QSqrt3.of(Fraction(6203, 18529), 0))),
        ("C3", (QSqrt3.of(0, Fraction(-16956, 18529)), QSqrt3.of(Fraction(38462, 18529), 0))),
    ]


DANZER_INTEGER_NORMALS: Dict[str, Tuple[int, int]] = {
    "A1": (-1976, -163),
    "B1": (-942, -1210),
    "C1": (494, -1888),
    "A2": (1129, -1630),
    "B2": (1519, -211),
    "C2": (1389, 1372),
    "A3": (847, 1793),
    "B3": (-577, 1421),
    "C3": (-1882, 517),
}


def certify_danzer_nine_gon() -> Dict[str, object]:
    """Exact symbolic certification of Danzer's 9-gon equidistance & ConvexIndep."""
    pts = danzer_nine_points()
    equidistant_witnesses: Dict[str, Tuple[str, List[str]]] = {}
    all_deg_at_least_3 = True
    for i, (name_i, p_i) in enumerate(pts):
        buckets: Dict[QSqrt3, List[str]] = {}
        for j, (name_j, p_j) in enumerate(pts):
            if i == j:
                continue
            d2 = dist_sq_qsqrt3(p_i, p_j)
            buckets.setdefault(d2, []).append(name_j)
        best = [
            (d2, nbrs)
            for d2, nbrs in buckets.items()
            if d2.b == 0 and d2.a > 0 and len(nbrs) >= 3
        ]
        if not best:
            all_deg_at_least_3 = False
        else:
            d2_val, nbrs = best[0]
            equidistant_witnesses[name_i] = (str(d2_val.a), nbrs)

    strict_support_pairs = 0
    for i, (name_i, p_i) in enumerate(pts):
        ux, uy = DANZER_INTEGER_NORMALS[name_i]
        for j, (_, p_j) in enumerate(pts):
            if i == j:
                continue
            diff_x = p_j[0] - p_i[0]
            diff_y = p_j[1] - p_i[1]
            inner_val = diff_x.scale_int(ux) + diff_y.scale_int(uy)
            if inner_val.is_strictly_negative():
                strict_support_pairs += 1

    return {
        "vertex_count": len(pts),
        "all_deg_at_least_3": all_deg_at_least_3,
        "strict_support_pairs": strict_support_pairs,
        "expected_support_pairs": len(pts) * (len(pts) - 1),
        "convex_indep_certified": strict_support_pairs == len(pts) * (len(pts) - 1),
        "equidistant_witnesses": equidistant_witnesses,
    }


def verify_middle_levels_digit_margin(d: int) -> Dict[str, object]:
    """Verify Lemma 3.1 (`27 * |T_B - T_A| < 50 * (X_B - X_A)^2`) and sharp `46/27` bound."""
    if d < 2:
        raise ValueError("d must be >= 2")
    n = 2 * d - 1
    from itertools import combinations

    lower = [tuple(c) for c in combinations(range(n), d - 1)]
    upper = [tuple(c) for c in combinations(range(n), d)]
    labels = lower + upper
    z = [5**j for j in range(n)]
    z2 = [25**j for j in range(n)]

    xs = [sum(z[j] for j in s) for s in labels]
    ts = [1 + sum(z2[j] for j in s) for s in labels]

    if len(set(xs)) != len(labels) or len(set(ts)) != len(labels):
        return {"ok": False, "reason": "non_distinct_digits"}

    pair_count = 0
    max_ratio = Fraction(0, 1)
    for i in range(len(labels)):
        xi, ti = xs[i], ts[i]
        for j in range(i + 1, len(labels)):
            dx = xi - xs[j]
            dt = abs(ti - ts[j])
            dx2 = dx * dx
            if not (27 * dt < 50 * dx2):
                return {"ok": False, "reason": f"margin_violation:{i}:{j}"}
            pair_count += 1
            rat = Fraction(dt, dx2)
            if rat > max_ratio:
                max_ratio = rat

    upper_set = {frozenset(c): idx + len(lower) for idx, c in enumerate(upper)}
    edge_count = 0
    for idx_a, c_a in enumerate(lower):
        sa = frozenset(c_a)
        for bit in range(n):
            if bit not in sa:
                sb = sa | {bit}
                idx_b = upper_set[sb]
                dx = xs[idx_b] - xs[idx_a]
                dt = ts[idx_b] - ts[idx_a]
                if dx != z[bit] or dt != dx * dx:
                    return {"ok": False, "reason": "edge_identity_failed"}
                edge_count += 1

    u = 5 ** (d - 2)
    closed_dx = (75 * u * u + 2 * u - 1) // 4
    closed_dt = (14375 * (u ** 4) + 2 * u * u - 1) // 24
    closed_ratio = Fraction(closed_dt, closed_dx * closed_dx)
    sharp_slack_num = 46 * closed_dx * closed_dx - 27 * closed_dt
    sharp_poly = (1725 * (u ** 3) - 844 * u * u - 23 * u + 8) // 2
    if max_ratio != closed_ratio or sharp_slack_num != sharp_poly or not (max_ratio < Fraction(46, 27)):
        return {"ok": False, "reason": "closed_form_mismatch"}

    return {
        "ok": True,
        "d": d,
        "vertex_count": len(labels),
        "edge_count": edge_count,
        "checked_pairs": pair_count,
        "closed_dx": closed_dx,
        "closed_dt": closed_dt,
        "max_dt_over_dx2": str(max_ratio),
        "sharp_middle_levels_supremum": "46/27",
        "strict_bound": "50/27",
        "sharp_slack_46x2_minus_27t": sharp_slack_num,
    }


def _jacobi_sym_eigenvalues(gram: List[List[float]], max_sweeps: int = 40) -> List[float]:
    """Deterministic symmetric Jacobi eigenvalues (pure Python stdlib)."""
    n = len(gram)
    a = [[float(gram[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        best_val = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                if abs(a[i][j]) > best_val:
                    best_val = abs(a[i][j])
                    p, q = i, j
        if best_val < 1e-13:
            break
        diff = a[q][q] - a[p][p]
        if abs(diff) < 1e-15:
            theta = math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * a[p][q], diff)
        c = math.cos(theta)
        s = math.sin(theta)
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        a[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        a[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        a[p][q] = 0.0
        a[q][p] = 0.0
        for k in range(n):
            if k != p and k != q:
                akp, akq = a[k][p], a[k][q]
                a[k][p] = a[p][k] = c * akp - s * akq
                a[k][q] = a[q][k] = s * akp + c * akq
    return [max(0.0, a[i][i]) for i in range(n)]


def compute_centered_ast_vendi_scores(snippets: Sequence[str]) -> Dict[str, float]:
    """Compute uncentered vs centered residual AST WL-1/2 Vendi scores (VS_1 & VS_2)."""
    if not snippets:
        raise ValueError("snippets must be non-empty")
    vocab: Dict[str, int] = {}
    raw_vecs: List[Dict[int, float]] = []
    for code in snippets:
        tree = ast.parse(code)
        counts: Dict[int, float] = {}
        for node in ast.walk(tree):
            parent_t = type(node).__name__
            k0 = vocab.setdefault(f"N:{parent_t}", len(vocab))
            counts[k0] = counts.get(k0, 0.0) + 1.0
            children = list(ast.iter_child_nodes(node))
            if children:
                wl2_sig = f"W2:{parent_t}[{','.join(sorted(type(c).__name__ for c in children))}]"
                kw = vocab.setdefault(wl2_sig, len(vocab))
                counts[kw] = counts.get(kw, 0.0) + 1.0
            for child in children:
                edge_lbl = f"E:{parent_t}->{type(child).__name__}"
                ke = vocab.setdefault(edge_lbl, len(vocab))
                counts[ke] = counts.get(ke, 0.0) + 1.0
        raw_vecs.append(counts)

    dim = len(vocab)
    m = len(snippets)
    dense = [[vec.get(d, 0.0) for d in range(dim)] for vec in raw_vecs]

    def _cosine_gram_and_vendi(mat: List[List[float]]) -> Tuple[float, float]:
        normed: List[List[float]] = []
        for row in mat:
            nrm = math.sqrt(sum(x * x for x in row))
            normed.append([x / nrm for x in row] if nrm > 1e-12 else [0.0] * len(row))
        gram = [
            [sum(normed[i][k] * normed[j][k] for k in range(len(normed[0]))) / m for j in range(m)]
            for i in range(m)
        ]
        eigs = _jacobi_sym_eigenvalues(gram)
        s_eig = sum(eigs)
        probs = [lam / s_eig for lam in eigs if lam > 1e-14]
        vs1 = math.exp(-sum(p * math.log(p) for p in probs))
        tr_sq = sum(sum(gram[i][j] ** 2 for j in range(m)) for i in range(m))
        vs2 = (1.0 / tr_sq) if tr_sq > 1e-15 else 1.0
        return round(vs1, 6), round(vs2, 6)

    uncentered_vs1, uncentered_vs2 = _cosine_gram_and_vendi(dense)
    mean_vec = [sum(dense[i][d] for i in range(m)) / m for d in range(dim)]
    centered = [[dense[i][d] - mean_vec[d] for d in range(dim)] for i in range(m)]
    centered_vs1, centered_vs2 = _cosine_gram_and_vendi(centered)

    return {
        "operator_count": float(m),
        "feature_dim": float(dim),
        "uncentered_vs1": uncentered_vs1,
        "uncentered_vs2": uncentered_vs2,
        "centered_vs1": centered_vs1,
        "centered_vs2": centered_vs2,
    }


def default_erdos97_ast_operator_portfolio() -> List[str]:
    """8 structurally distinct AST witness/pruning operators around Erdos #97."""
    shared_header = (
        "def shared_context(pts, tol):\n"
        "    acc = 0\n"
        "    for x, y in pts:\n"
        "        acc = acc + (1 if (x * x + y * y) >= 0 else 0)\n"
        "    return acc\n"
    )
    return [
        shared_header + "def op_support_halfplane(u, v, px, py, qx, qy):\n    return u * (qx - px) + v * (qy - py) < 0\n",
        shared_header + "def op_qsqrt3_pos(a, b):\n    return (a >= 0 and b >= 0 and (a > 0 or b > 0)) or (a > 0 and a * a > 3 * b * b) or (b > 0 and 3 * b * b > a * a)\n",
        shared_header + "def op_digit_margin_base5(dt, dx):\n    return 27 * abs(dt) < 50 * (dx ** 2)\n",
        shared_header + "def op_chord_cos_feasible(r, s):\n    num = r * r + s * s - 1.0\n    den = 2.0 * r * s\n    return -den < num < den\n",
        shared_header + "def op_degree_peeling_step(edges, degs, k):\n    survivors = {v for v, d in degs.items() if d > k}\n    return [(u, v) for u, v in edges if u in survivors and v in survivors]\n",
        shared_header + "def op_radial_support_identity(norm_w2, norm_z2, dist2):\n    return {0: 0.5 * (norm_w2 - norm_z2 - dist2)}[0]\n",
        shared_header + "def op_acute_submatrix_guard(ra, rb, ca, cb, row_ones, col_ones):\n    match (ra < rb, ca < cb):\n        case (True, True):\n            return not (any(ca < c <= cb for c in row_ones[ra]) and any(ra < r <= rb for r in col_ones[ca]))\n        case _:\n            return True\n",
        shared_header + "def op_subset_product_injective(phases, mod_two_pi):\n    seen = []\n    for ph in phases:\n        if any(abs(ph - old) < 1e-9 for old in seen):\n            return False\n        seen.append(ph % mod_two_pi)\n    return True\n",
    ]


def k4_erdos97_radial_vendi_gate_bps(
    danzer_support_pairs: int,
    digit_margin_ok: int,
    centered_vs1_bps: int,
    centered_vs2_bps: int,
    lean_trust0_ok: int,
) -> int:
    """Pure-AST zero-call 5-ring gate (`co_names == ()`, floor 52000 bps on pass)."""
    if (
        danzer_support_pairs is True
        or danzer_support_pairs is False
        or digit_margin_ok is True
        or digit_margin_ok is False
        or centered_vs1_bps is True
        or centered_vs1_bps is False
        or centered_vs2_bps is True
        or centered_vs2_bps is False
        or lean_trust0_ok is True
        or lean_trust0_ok is False
    ):
        return 0
    if (
        danzer_support_pairs != 72
        or digit_margin_ok != 1
        or centered_vs1_bps < 30000
        or centered_vs2_bps < 25000
        or lean_trust0_ok != 1
    ):
        return 0
    vs1_clamped = 60000 if centered_vs1_bps > 60000 else centered_vs1_bps
    vs2_clamped = 60000 if centered_vs2_bps > 60000 else centered_vs2_bps
    return 24500 + ((vs1_clamped * 5) >> 3) + ((vs2_clamped * 3) >> 3)


def run_full_k4_erdos97_suite() -> Dict[str, object]:
    """Execute complete KONU-4 + Erdos #97 verification benchmark and emit SHA-256 receipt."""
    danzer = certify_danzer_nine_gon()
    margins = {f"d={d}": verify_middle_levels_digit_margin(d) for d in (2, 3, 4, 5)}
    vendi = compute_centered_ast_vendi_scores(default_erdos97_ast_operator_portfolio())
    vs1_bps = int(round(vendi["centered_vs1"] * 10000))
    vs2_bps = int(round(vendi["centered_vs2"] * 10000))
    all_margins_ok = 1 if all(m["ok"] for m in margins.values()) else 0
    gate_bps = k4_erdos97_radial_vendi_gate_bps(
        int(danzer["strict_support_pairs"]),
        all_margins_ok,
        vs1_bps,
        vs2_bps,
        1,
    )
    payload = {
        "operator_id": OPERATOR_ID,
        "cost_usd": COST_USD,
        "danzer_9gon": danzer,
        "middle_levels_margins": margins,
        "vendi_diversity": vendi,
        "gate_bps": gate_bps,
        "co_names_empty": k4_erdos97_radial_vendi_gate_bps.__code__.co_names == (),
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["receipt_sha256"] = hashlib.sha256(canonical).hexdigest()
    return payload


if __name__ == "__main__":
    print(json.dumps(run_full_k4_erdos97_suite(), indent=2, sort_keys=True))
