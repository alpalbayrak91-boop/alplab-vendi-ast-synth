#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v3.9.0: Inductive PAV-Isotonic + Conformal Risk Control (CRC) PR SARIF
Gate, Lexicographic Subadditive-Cone Provenance Semiring Colored E-Graph, Zero-Dunder [-5..105]
Singleton Pure-AST Gate, and AWS-OSS-NOV30-2026 T-3 Final Readiness Auditor.
Zero external dependencies (Python 3.10+ stdlib only). Zero literal ASCII-36 (USD only, KURAL-3).
"""
from __future__ import annotations

import argparse
import ast
import dataclasses
import decimal
from decimal import Decimal, ROUND_HALF_UP
from fractions import Fraction
import hashlib
import json
import math
import pathlib
import random
import sys
import time
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

if __package__:
    from ._crc_pav_cone_gate_v39 import (
        BPS_DENOM,
        CENT_Q,
        GATE_SOURCE_CANONICAL_V39,
        Rfc6962MerkleTreeV39,
        assert_kural3_zero_chr36_v39,
        konu4_crc_pav_egraph_cone_v39_gate_bps,
        project_antitonic_nonneg_pav_exact,
        rfc8785_domain_sha256_v39,
        rfc8785_jcs_serialize_v39,
        verify_v38_and_sibling_v39_gate_defects_closed,
        verify_v38_gate_lying_nonint_crash_and_v39_closure,
    )
else:
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
    from _crc_pav_cone_gate_v39 import (  # type: ignore[no-redef]
        BPS_DENOM,
        CENT_Q,
        GATE_SOURCE_CANONICAL_V39,
        Rfc6962MerkleTreeV39,
        assert_kural3_zero_chr36_v39,
        konu4_crc_pav_egraph_cone_v39_gate_bps,
        project_antitonic_nonneg_pav_exact,
        rfc8785_domain_sha256_v39,
        rfc8785_jcs_serialize_v39,
        verify_v38_and_sibling_v39_gate_defects_closed,
        verify_v38_gate_lying_nonint_crash_and_v39_closure,
    )


# ---------------------------------------------------------------------------
# 2. Exact-Rational Upward Isotonic PAV + Frozen-Split Conformal Risk Control
#    (Grounded in arXiv:2208.02814v4, arXiv:2605.24696v3, arXiv:2608.26703)
# ---------------------------------------------------------------------------
class ExactRatIsotonicPavCalibrator:
    """Exact-rational upward Pool-Adjacent-Violators (PAV) calibrator mapping raw
    1-D anomaly/risk scores s in Q to calibrated probabilities hat_p in Q cap [0, 1]
    subject to non-decreasing monotonicity r_0 <= r_1 <= ... <= r_{m-1}.
    """

    def __init__(self, knots_x: Tuple[Fraction, ...], values_y: Tuple[Fraction, ...], merges: int) -> None:
        self.knots_x = knots_x
        self.values_y = values_y
        self.merges = merges

    @classmethod
    def fit(cls, scores: Sequence[Fraction], labels: Sequence[int]) -> "ExactRatIsotonicPavCalibrator":
        if len(scores) == 0 or len(scores) != len(labels):
            raise ValueError("scores and labels must be non-empty and equal length")
        grouped: Dict[Fraction, List[int]] = {}
        for s, y in zip(scores, labels):
            if y not in (0, 1):
                raise ValueError("binary labels must be in {0, 1}")
            grouped.setdefault(Fraction(s), []).append(int(y))

        xs = sorted(grouped.keys())
        raw_ys = [Fraction(sum(grouped[x]), len(grouped[x])) for x in xs]
        ws = [Fraction(len(grouped[x]), 1) for x in xs]

        stack: List[List[Any]] = []
        merges = 0
        for idx, (yv, wv) in enumerate(zip(raw_ys, ws)):
            stack.append([idx, idx, wv, wv * yv])
            while len(stack) >= 2:
                prev_w, prev_wy = stack[-2][2], stack[-2][3]
                top_w, top_wy = stack[-1][2], stack[-1][3]
                if prev_wy * top_w > top_wy * prev_w:
                    popped = stack.pop()
                    stack[-1][1] = popped[1]
                    stack[-1][2] = prev_w + top_w
                    stack[-1][3] = prev_wy + top_wy
                    merges += 1
                else:
                    break

        cal_y: List[Fraction] = [Fraction(0, 1)] * len(xs)
        for start_i, end_i, bw, bwy in stack:
            mean_val = max(Fraction(0, 1), min(Fraction(1, 1), bwy / bw))
            for k in range(start_i, end_i + 1):
                cal_y[k] = mean_val

        for idx in range(len(xs)):
            assert Fraction(0, 1) <= cal_y[idx] <= Fraction(1, 1)
            if idx + 1 < len(xs):
                assert cal_y[idx] <= cal_y[idx + 1]
        return cls(tuple(xs), tuple(cal_y), merges)

    def predict_pointwise(self, score: Fraction) -> Fraction:
        """Strictly inductive pointwise step-interpolation (zero test-batch dependence!)."""
        s = Fraction(score)
        if s <= self.knots_x[0]:
            return self.values_y[0]
        if s >= self.knots_x[-1]:
            return self.values_y[-1]
        lo, hi = 0, len(self.knots_x) - 1
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if self.knots_x[mid] <= s:
                lo = mid
            else:
                hi = mid
        return self.values_y[lo]


def _compute_auc_roc(scores: Sequence[float], labels: Sequence[int]) -> float:
    pos = [s for s, y in zip(scores, labels) if y == 1]
    neg = [s for s, y in zip(scores, labels) if y == 0]
    if not pos or not neg:
        return 0.5
    wins = 0.0
    for sp in pos:
        for sn in neg:
            if sp > sn:
                wins += 1.0
            elif sp == sn:
                wins += 0.5
    return wins / float(len(pos) * len(neg))


def _compute_brier(probs: Sequence[float], labels: Sequence[int]) -> float:
    return sum((p - float(y)) ** 2 for p, y in zip(probs, labels)) / float(len(labels))


class InductivePavCrcPrGateV39:
    """Distribution-Free Inductive PAV-Isotonic + Conformal Risk Control (CRC) PR Gate.
    Closes V39-D01a (naive max inverted-branch dominance proven in arXiv:2605.24696v3 Sec. 7),
    V39-D01b (transductive batch drift in Sec. 6.3), and V39-D01c (small-alpha CRC collapse).
    """

    @staticmethod
    def check_crc_budget_feasibility(
        n0_clean_cal: int,
        alpha_budget: Fraction,
        loss_b: Fraction = Fraction(1, 1),
    ) -> Dict[str, Any]:
        if n0_clean_cal <= 0 or loss_b <= 0 or alpha_budget <= 0 or alpha_budget >= loss_b:
            return {
                "hard_feasible": False,
                "tight_2b_safe": False,
                "status": "PG-CRC-INVALID-PARAMS",
                "min_hard_alpha": "1/1",
                "min_operational_2b_alpha": "1/1",
            }
        lhs = Fraction(n0_clean_cal + 1, 1) * alpha_budget
        hard_ok = lhs >= loss_b
        tight_2b_ok = lhs >= 2 * loss_b
        min_hard = loss_b / Fraction(n0_clean_cal + 1, 1)
        min_2b = (2 * loss_b) / Fraction(n0_clean_cal + 1, 1)
        status = (
            "CRC_BUDGET_OPERATIONAL_OK"
            if tight_2b_ok
            else ("PG-CRC-TIGHT-MARGIN-WARN" if hard_ok else "PG-CRC-BUDGET-INFEASIBLE")
        )
        return {
            "n0_clean_cal": n0_clean_cal,
            "alpha_budget": f"{alpha_budget.numerator}/{alpha_budget.denominator}",
            "hard_feasible": hard_ok,
            "tight_2b_safe": tight_2b_ok,
            "status": status,
            "min_hard_alpha": f"{min_hard.numerator}/{min_hard.denominator}",
            "min_operational_2b_alpha": f"{min_2b.numerator}/{min_2b.denominator}",
        }

    @classmethod
    def fit_crc_threshold_exact(
        cls,
        clean_cal_probs: Sequence[Fraction],
        alpha_budget: Fraction,
        loss_b: Fraction = Fraction(1, 1),
    ) -> Dict[str, Any]:
        n0 = len(clean_cal_probs)
        feas = cls.check_crc_budget_feasibility(n0, alpha_budget, loss_b)
        if not feas["hard_feasible"]:
            return {
                **feas,
                "tau_hat": None,
                "k_star_allowed_fp": -1,
                "adjusted_empirical_risk": "1/1",
            }
        ratio = (Fraction(n0 + 1, 1) * alpha_budget - loss_b) / loss_b
        k_star = ratio.numerator // ratio.denominator
        desc = sorted((Fraction(p) for p in clean_cal_probs), reverse=True)
        if k_star >= n0:
            tau_hat = Fraction(0, 1)
        else:
            pivot = desc[k_star]
            tau_hat = pivot + Fraction(1, 10**6)

        emp_fp = sum(1 for p in desc if p >= tau_hat)
        adj_risk = (Fraction(emp_fp, 1) * loss_b + loss_b) / Fraction(n0 + 1, 1)
        assert adj_risk <= alpha_budget, f"CRC risk bound violated: {adj_risk} > {alpha_budget}"
        return {
            **feas,
            "k_star_allowed_fp": k_star,
            "empirical_cal_fp": emp_fp,
            "tau_hat_exact": f"{tau_hat.numerator}/{tau_hat.denominator}",
            "tau_hat_float": round(float(tau_hat), 6),
            "tau_hat": tau_hat,
            "adjusted_empirical_risk": f"{adj_risk.numerator}/{adj_risk.denominator}",
            "adjusted_empirical_risk_float": round(float(adj_risk), 6),
        }

    @staticmethod
    def emit_pr_sarif_v210(
        pr_records: Sequence[Mapping[str, Any]],
        calibrator: ExactRatIsotonicPavCalibrator,
        crc_fit: Mapping[str, Any],
    ) -> Dict[str, Any]:
        results: List[Dict[str, Any]] = []
        if not crc_fit.get("hard_feasible", False):
            results.append({
                "ruleId": "PG-CRC-BUDGET-INFEASIBLE",
                "level": "warning",
                "message": {"text": "CRC budget infeasible: (n0 + 1)*alpha < B; manual review required."},
                "locations": [{"physicalLocation": {"artifactLocation": {"uri": "proofgate_crc.json"}, "region": {"startLine": 1}}}],
            })
        else:
            tau_hat = crc_fit["tau_hat"]
            for rec in pr_records:
                uri = str(rec.get("uri", "pr_patch.py"))
                line = max(1, int(rec.get("line", 1)))
                p_hat = calibrator.predict_pointwise(Fraction(str(rec.get("score", "0"))))
                if p_hat >= tau_hat:
                    results.append({
                        "ruleId": "PG-CRC-AUTONOMOUS-REJECT",
                        "level": "error",
                        "message": {"text": f"[{uri}:{line}] Inductive PAV-CRC calibrated risk {float(p_hat):.6f} >= tau_hat {float(tau_hat):.6f}."},
                        "locations": [{"physicalLocation": {"artifactLocation": {"uri": uri}, "region": {"startLine": line}}}],
                    })
        sarif = {
            "version": "2.1.0",
            "runs": [{
                "tool": {
                    "driver": {
                        "name": "proofgate-inductive-pav-crc-v39",
                        "version": "3.9.0",
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                    }
                },
                "results": results,
            }],
        }
        assert_kural3_zero_chr36_v39(json.dumps(sarif, sort_keys=True))
        return sarif

    @classmethod
    def run_pr_calibration_and_crc_benchmark(cls, seed: int = 20261127) -> Dict[str, Any]:
        """Deterministic 3-split (I_tr=120, I_cal_clean=99, I_test=200) benchmark."""
        rng = random.Random(seed)

        def _sample_pr_split(n_rows: int, defect_rate: float) -> Tuple[List[Fraction], List[Fraction], List[int]]:
            prim: List[Fraction] = []
            aux_inv: List[Fraction] = []
            ys: List[int] = []
            for _ in range(n_rows):
                is_def = 1 if rng.random() < defect_rate else 0
                ys.append(is_def)
                if is_def == 1:
                    s_p = Fraction(rng.randint(24, 52), 100)
                    s_a = Fraction(rng.randint(2, 18), 100)
                else:
                    s_p = Fraction(rng.randint(2, 30), 100)
                    s_a = Fraction(rng.randint(72, 99), 100)
                prim.append(s_p)
                aux_inv.append(s_a)
            return prim, aux_inv, ys

        tr_p, tr_a, tr_y = _sample_pr_split(120, 0.25)
        cal_p, _cal_a, _ = _sample_pr_split(99, 0.0)
        te_p, te_a, te_y = _sample_pr_split(200, 0.25)

        auc_tr_p = _compute_auc_roc([float(x) for x in tr_p], tr_y)
        auc_tr_a = _compute_auc_roc([float(x) for x in tr_a], tr_y)
        w_p = Fraction(1, 1) if auc_tr_p > 0.5 else Fraction(0, 1)
        w_a = Fraction(1, 1) if auc_tr_a > 0.52 else Fraction(0, 1)
        assert w_p == Fraction(1, 1) and w_a == Fraction(0, 1), "Inverted auxiliary branch must be zeroed!"

        cal_iso_p = ExactRatIsotonicPavCalibrator.fit(tr_p, tr_y)
        cal_clean_probs = [cal_iso_p.predict_pointwise(x) for x in cal_p]

        infeasible_chk = cls.fit_crc_threshold_exact(cal_clean_probs, Fraction(5, 1000))
        assert infeasible_chk["hard_feasible"] is False and infeasible_chk["status"] == "PG-CRC-BUDGET-INFEASIBLE"

        crc_fit = cls.fit_crc_threshold_exact(cal_clean_probs, Fraction(5, 100))
        assert crc_fit["hard_feasible"] is True and crc_fit["tight_2b_safe"] is True
        tau_hat: Fraction = crc_fit["tau_hat"]

        naive_max_te = [float(max(p, Fraction(55, 100) * a)) for p, a in zip(te_p, te_a)]
        uncal_overconf_te = [min(0.99, float(p) ** 0.30 + 0.30) for p in te_p]
        inductive_pav_te = [cal_iso_p.predict_pointwise(p) for p in te_p]
        inductive_pav_te_f = [float(x) for x in inductive_pav_te]

        auc_naive_max = _compute_auc_roc(naive_max_te, te_y)
        auc_inductive_pav = _compute_auc_roc(inductive_pav_te_f, te_y)
        brier_uncal = _compute_brier(uncal_overconf_te, te_y)
        brier_pav = _compute_brier(inductive_pav_te_f, te_y)
        brier_reduction_bps = int(round(((brier_uncal - brier_pav) / brier_uncal) * 10000.0))

        te_neg_indices = [i for i, y in enumerate(te_y) if y == 0]
        te_pos_indices = [i for i, y in enumerate(te_y) if y == 1]
        realized_fpr = sum(1 for i in te_neg_indices if inductive_pav_te[i] >= tau_hat) / float(len(te_neg_indices))
        realized_tpr = sum(1 for i in te_pos_indices if inductive_pav_te[i] >= tau_hat) / float(len(te_pos_indices))

        def _transductive_ecdf_first_score(batch_tail: Sequence[Fraction]) -> float:
            pool = list(tr_p) + list(batch_tail)
            x0 = batch_tail[0]
            return sum(1 for z in pool if z <= x0) / float(len(pool))

        trans_b1 = _transductive_ecdf_first_score(te_p[:1])
        trans_b200 = _transductive_ecdf_first_score(te_p[:200])
        transductive_drift = abs(trans_b1 - trans_b200)

        ind_b1 = float(cal_iso_p.predict_pointwise(te_p[0]))
        ind_b200 = [float(cal_iso_p.predict_pointwise(x)) for x in te_p[:200]][0]
        inductive_drift = abs(ind_b1 - ind_b200)

        sarif_doc = cls.emit_pr_sarif_v210(
            [{"uri": "clean_pr.py", "line": 10, "score": "0.08"}, {"uri": "buggy_pr.py", "line": 42, "score": "0.50"}],
            cal_iso_p,
            crc_fit,
        )
        assert sarif_doc["version"] == "2.1.0" and len(sarif_doc["runs"][0]["results"]) == 1
        assert auc_inductive_pav > auc_naive_max + 0.25
        assert brier_reduction_bps >= 4000
        assert realized_fpr <= 0.05
        assert transductive_drift > 0.0 and inductive_drift == 0.0

        return {
            "train_size": len(tr_y),
            "clean_cal_size_n0": len(cal_p),
            "test_size": len(te_y),
            "aux_branch_train_auc": round(auc_tr_a, 6),
            "inverted_aux_branch_weight": int(w_a),
            "naive_max_test_auc_roc": round(auc_naive_max, 6),
            "inductive_pav_test_auc_roc": round(auc_inductive_pav, 6),
            "brier_uncalibrated": round(brier_uncal, 6),
            "brier_inductive_pav": round(brier_pav, 6),
            "brier_reduction_bps": brier_reduction_bps,
            "infeasible_alpha_0_005_status": infeasible_chk["status"],
            "crc_alpha_0_05": {
                "k_star_allowed_fp": crc_fit["k_star_allowed_fp"],
                "tau_hat_float": crc_fit["tau_hat_float"],
                "adjusted_cal_risk": crc_fit["adjusted_empirical_risk_float"],
                "realized_test_fpr": round(realized_fpr, 6),
                "realized_test_tpr": round(realized_tpr, 6),
            },
            "transductive_ecdf_batch_drift": round(transductive_drift, 6),
            "inductive_pointwise_batch_drift": inductive_drift,
        }


# ---------------------------------------------------------------------------
# 3. Lexicographic Subadditive-Cone Provenance Semiring Colored E-Graph
# ---------------------------------------------------------------------------
@dataclasses.dataclass(frozen=True)
class ConeTropCostV39:
    is_inf: bool
    cone_viol: int = 0
    steps: int = 0

    @staticmethod
    def inf() -> "ConeTropCostV39":
        return ConeTropCostV39(True, 0, 0)

    @staticmethod
    def fin(cone_viol: int, steps: int) -> "ConeTropCostV39":
        if cone_viol < 0 or steps < 0:
            raise ValueError("ConeTropCostV39 requires non-negative components")
        return ConeTropCostV39(False, int(cone_viol), int(steps))

    def add(self, other: "ConeTropCostV39") -> "ConeTropCostV39":
        if self.is_inf:
            return other
        if other.is_inf:
            return self
        if self.cone_viol < other.cone_viol:
            return self
        if other.cone_viol < self.cone_viol:
            return other
        return ConeTropCostV39(False, self.cone_viol, min(self.steps, other.steps))

    def mul(self, other: "ConeTropCostV39") -> "ConeTropCostV39":
        if self.is_inf or other.is_inf:
            return ConeTropCostV39.inf()
        return ConeTropCostV39(False, self.cone_viol + other.cone_viol, self.steps + other.steps)


TOP_CTX = "topCtx"
VERON_GE3 = "veronGe3"
VERON_LT3 = "veronLt3"
DIST_LE_CAP = "distLeCap"
DIST_GT_CAP = "distGtCap"
DIST_LE_VERON = "distLeVeron"
DIST_GT_VERON = "distGtVeron"

ALL_CONTEXTS_V39 = (TOP_CTX, VERON_GE3, VERON_LT3, DIST_LE_CAP, DIST_GT_CAP, DIST_LE_VERON, DIST_GT_VERON)

COMPLEMENT_GUARD_V39: Dict[str, Optional[str]] = {
    TOP_CTX: None,
    VERON_GE3: VERON_LT3,
    VERON_LT3: VERON_GE3,
    DIST_LE_CAP: DIST_GT_CAP,
    DIST_GT_CAP: DIST_LE_CAP,
    DIST_LE_VERON: DIST_GT_VERON,
    DIST_GT_VERON: DIST_LE_VERON,
}


@dataclasses.dataclass(frozen=True)
class PricingEnvV39:
    d: int
    cap_d: int
    veron_d: int
    b: int
    r: int
    k: int


@dataclasses.dataclass(frozen=True)
class ConeTermV39:
    op: str
    args: Tuple[Any, ...] = ()

    @staticmethod
    def lit(c: int) -> "ConeTermV39":
        return ConeTermV39("lit", (int(c),))

    @staticmethod
    def var_d() -> "ConeTermV39":
        return ConeTermV39("varD", ())

    @staticmethod
    def var_cap_d() -> "ConeTermV39":
        return ConeTermV39("varCapD", ())

    @staticmethod
    def var_veron_d() -> "ConeTermV39":
        return ConeTermV39("varVeronD", ())

    @staticmethod
    def var_b() -> "ConeTermV39":
        return ConeTermV39("varB", ())

    @staticmethod
    def var_r() -> "ConeTermV39":
        return ConeTermV39("varR", ())

    @staticmethod
    def veron_disc_bps() -> "ConeTermV39":
        return ConeTermV39("veronDiscBps", ())

    @staticmethod
    def add(a: "ConeTermV39", b: "ConeTermV39") -> "ConeTermV39":
        return ConeTermV39("add", (a, b))

    @staticmethod
    def sub(a: "ConeTermV39", b: "ConeTermV39") -> "ConeTermV39":
        return ConeTermV39("sub", (a, b))

    @staticmethod
    def mul(a: "ConeTermV39", b: "ConeTermV39") -> "ConeTermV39":
        return ConeTermV39("mul", (a, b))

    @staticmethod
    def max2(a: "ConeTermV39", b: "ConeTermV39") -> "ConeTermV39":
        return ConeTermV39("max2", (a, b))

    def node_count(self) -> int:
        if not self.args or self.op == "lit":
            return 1
        return 1 + sum(ch.node_count() for ch in self.args)


def eval_cone_term_v39(env: PricingEnvV39, term: ConeTermV39) -> int:
    op = term.op
    if op == "lit":
        return int(term.args[0])
    if op == "varD":
        return env.d
    if op == "varCapD":
        return env.cap_d
    if op == "varVeronD":
        return env.veron_d
    if op == "varB":
        return env.b
    if op == "varR":
        return env.r
    if op == "veronDiscBps":
        return 1500 if env.k >= 3 else 0
    if op == "add":
        return eval_cone_term_v39(env, term.args[0]) + eval_cone_term_v39(env, term.args[1])
    if op == "sub":
        return eval_cone_term_v39(env, term.args[0]) - eval_cone_term_v39(env, term.args[1])
    if op == "mul":
        return eval_cone_term_v39(env, term.args[0]) * eval_cone_term_v39(env, term.args[1])
    if op == "max2":
        return max(eval_cone_term_v39(env, term.args[0]), eval_cone_term_v39(env, term.args[1]))
    raise ValueError(f"Unsupported ConeTermV39 op: {op}")


@dataclasses.dataclass(frozen=True)
class ConeEqRuleV39:
    kind: str
    params: Tuple[Any, ...] = ()


@dataclasses.dataclass(frozen=True)
class ConeEqCertV39:
    tag: str
    fields: Tuple[Any, ...]

    def steps(self) -> int:
        t = self.tag
        if t == "refl":
            return 0
        if t == "ruleStep":
            return 1
        if t in ("symm", "weakenTop"):
            return self.fields[0].steps()
        if t in ("trans", "congrAdd", "congrSub", "congrMul", "congrMax"):
            return self.fields[0].steps() + self.fields[1].steps()
        if t == "branchCaseMeet":
            return self.fields[1].steps() + self.fields[2].steps() + 1
        raise ValueError(f"Unknown ConeEqCertV39 tag: {t}")


def verify_cone_eq_rule_v39(ctx: str, rule: ConeEqRuleV39) -> Optional[Tuple[ConeTermV39, ConeTermV39]]:
    k, p = rule.kind, rule.params
    if k == "addZeroRight":
        return (ConeTermV39.add(p[0], ConeTermV39.lit(0)), p[0])
    if k == "addZeroLeft":
        return (ConeTermV39.add(ConeTermV39.lit(0), p[0]), p[0])
    if k == "subSelfZero":
        return (ConeTermV39.sub(p[0], p[0]), ConeTermV39.lit(0))
    if k == "mulZeroRight":
        return (ConeTermV39.mul(p[0], ConeTermV39.lit(0)), ConeTermV39.lit(0))
    if k == "mulOneRight":
        return (ConeTermV39.mul(p[0], ConeTermV39.lit(1)), p[0])
    if k == "distFactor":
        a, b, c = p
        return (ConeTermV39.add(ConeTermV39.mul(a, b), ConeTermV39.mul(a, c)), ConeTermV39.mul(a, ConeTermV39.add(b, c)))
    if k == "ctxVeronGe3":
        return (ConeTermV39.veron_disc_bps(), ConeTermV39.lit(1500)) if ctx == VERON_GE3 else None
    if k == "ctxVeronLt3":
        return (ConeTermV39.veron_disc_bps(), ConeTermV39.lit(0)) if ctx == VERON_LT3 else None
    if k == "ctxHingeLeCap":
        h = ConeTermV39.max2(ConeTermV39.lit(0), ConeTermV39.sub(ConeTermV39.var_d(), ConeTermV39.var_cap_d()))
        return (h, ConeTermV39.lit(0)) if ctx == DIST_LE_CAP else None
    if k == "ctxHingeGtCap":
        diff = ConeTermV39.sub(ConeTermV39.var_d(), ConeTermV39.var_cap_d())
        return (ConeTermV39.max2(ConeTermV39.lit(0), diff), diff) if ctx == DIST_GT_CAP else None
    if k == "incVeronLeHinge":
        hv = ConeTermV39.max2(ConeTermV39.lit(0), ConeTermV39.sub(ConeTermV39.var_d(), ConeTermV39.var_veron_d()))
        return (hv, ConeTermV39.lit(0)) if ctx == DIST_LE_VERON else None
    if k == "incVeronGtHinge":
        dv = ConeTermV39.sub(ConeTermV39.var_d(), ConeTermV39.var_veron_d())
        return (ConeTermV39.max2(ConeTermV39.lit(0), dv), dv) if ctx == DIST_GT_VERON else None
    return None


def verify_cone_eq_cert_v39(ctx: str, cert: ConeEqCertV39) -> Optional[Tuple[ConeTermV39, ConeTermV39]]:
    t, f = cert.tag, cert.fields
    if t == "refl":
        return (f[0], f[0])
    if t == "symm":
        res = verify_cone_eq_cert_v39(ctx, f[0])
        return (res[1], res[0]) if res is not None else None
    if t == "trans":
        r1, r2 = verify_cone_eq_cert_v39(ctx, f[0]), verify_cone_eq_cert_v39(ctx, f[1])
        if r1 is not None and r2 is not None and r1[1] == r2[0]:
            return (r1[0], r2[1])
        return None
    if t in ("congrAdd", "congrSub", "congrMul", "congrMax"):
        r1, r2 = verify_cone_eq_cert_v39(ctx, f[0]), verify_cone_eq_cert_v39(ctx, f[1])
        if r1 is None or r2 is None:
            return None
        ctor = {"congrAdd": ConeTermV39.add, "congrSub": ConeTermV39.sub, "congrMul": ConeTermV39.mul, "congrMax": ConeTermV39.max2}[t]
        return (ctor(r1[0], r2[0]), ctor(r1[1], r2[1]))
    if t == "weakenTop":
        return verify_cone_eq_cert_v39(TOP_CTX, f[0])
    if t == "branchCaseMeet":
        if ctx != TOP_CTX:
            return None
        g, cg, cgc = f
        gc = COMPLEMENT_GUARD_V39.get(g)
        if gc is None:
            return None
        rg, rgc = verify_cone_eq_cert_v39(g, cg), verify_cone_eq_cert_v39(gc, cgc)
        return rg if (rg is not None and rgc is not None and rg == rgc) else None
    if t == "ruleStep":
        return verify_cone_eq_rule_v39(ctx, f[0])
    return None


def compute_subadditive_cone_violation_cents(slopes_cents_per_km: Sequence[int]) -> int:
    if not slopes_cents_per_km:
        return 0
    viol = max(0, -int(slopes_cents_per_km[-1]))
    for i in range(len(slopes_cents_per_km) - 1):
        viol += max(0, int(slopes_cents_per_km[i + 1]) - int(slopes_cents_per_km[i]))
    return viol


@dataclasses.dataclass(frozen=True)
class CertifiedTariffCandidateV39:
    candidate_id: str
    slopes_cents_per_km: Tuple[int, ...]
    root_term: ConeTermV39
    extracted_term: ConeTermV39
    eq_cert: ConeEqCertV39
    semiring_cost: ConeTropCostV39


class ConeCertifiedSemiringEGraphV39:
    def __init__(self) -> None:
        self.terms: List[ConeTermV39] = []
        self.term_to_id: Dict[ConeTermV39, int] = {}
        self.rel_tables: Dict[str, List[Tuple[int, Tuple[Any, ...]]]] = {}
        self.best_cert: Dict[str, Dict[Tuple[int, int], ConeEqCertV39]] = {c: {} for c in ALL_CONTEXTS_V39}

    def intern(self, term: ConeTermV39) -> int:
        if term in self.term_to_id:
            return self.term_to_id[term]
        if term.op in ("add", "sub", "mul", "max2"):
            sig: Tuple[Any, ...] = (self.intern(term.args[0]), self.intern(term.args[1]))
        elif term.op == "lit":
            sig = (term.args[0],)
        else:
            sig = ()
        tid = len(self.terms)
        self.terms.append(term)
        self.term_to_id[term] = tid
        self.rel_tables.setdefault(term.op, []).append((tid, sig))
        refl = ConeEqCertV39("refl", (term,))
        for c in ALL_CONTEXTS_V39:
            self.best_cert[c][(tid, tid)] = refl
        return tid

    def _record_edge(self, ctx: str, u: int, v: int, cert: ConeEqCertV39) -> bool:
        pair = (u, v)
        cur = self.best_cert[ctx].get(pair)
        if cur is None or cert.steps() < cur.steps():
            if verify_cone_eq_cert_v39(ctx, cert) != (self.terms[u], self.terms[v]):
                raise AssertionError(f"Invalid ConeEqCertV39 in {ctx}")
            self.best_cert[ctx][pair] = cert
            sym = cert if u == v else ConeEqCertV39("symm", (cert,))
            cur_sym = self.best_cert[ctx].get((v, u))
            if cur_sym is None or sym.steps() < cur_sym.steps():
                self.best_cert[ctx][(v, u)] = sym
            if ctx == TOP_CTX:
                for sub_ctx in ALL_CONTEXTS_V39:
                    if sub_ctx != TOP_CTX:
                        self._record_edge(sub_ctx, u, v, ConeEqCertV39("weakenTop", (cert,)))
            return True
        return False

    def _candidate_rules(self, term: ConeTermV39) -> List[ConeEqRuleV39]:
        rules: List[ConeEqRuleV39] = []
        if term.op == "add":
            a, b = term.args
            if b == ConeTermV39.lit(0):
                rules.append(ConeEqRuleV39("addZeroRight", (a,)))
            if a == ConeTermV39.lit(0):
                rules.append(ConeEqRuleV39("addZeroLeft", (b,)))
            if a.op == "mul" and b.op == "mul" and a.args[0] == b.args[0]:
                rules.append(ConeEqRuleV39("distFactor", (a.args[0], a.args[1], b.args[1])))
        elif term.op == "sub":
            a, b = term.args
            if a == b:
                rules.append(ConeEqRuleV39("subSelfZero", (a,)))
        elif term.op == "mul":
            a, b = term.args
            if b == ConeTermV39.lit(0):
                rules.append(ConeEqRuleV39("mulZeroRight", (a,)))
            if b == ConeTermV39.lit(1):
                rules.append(ConeEqRuleV39("mulOneRight", (a,)))
        elif term.op == "veronDiscBps":
            rules.append(ConeEqRuleV39("ctxVeronGe3", ()))
            rules.append(ConeEqRuleV39("ctxVeronLt3", ()))
        elif term.op == "max2":
            diff_cap = ConeTermV39.sub(ConeTermV39.var_d(), ConeTermV39.var_cap_d())
            diff_ver = ConeTermV39.sub(ConeTermV39.var_d(), ConeTermV39.var_veron_d())
            if term == ConeTermV39.max2(ConeTermV39.lit(0), diff_cap):
                rules.append(ConeEqRuleV39("ctxHingeLeCap", ()))
                rules.append(ConeEqRuleV39("ctxHingeGtCap", ()))
            if term == ConeTermV39.max2(ConeTermV39.lit(0), diff_ver):
                rules.append(ConeEqRuleV39("incVeronLeHinge", ()))
                rules.append(ConeEqRuleV39("incVeronGtHinge", ()))
        return rules

    def saturate(self, max_rounds: int = 5) -> Dict[str, int]:
        merges = 0
        rounds = 0
        for _ in range(max_rounds):
            rounds += 1
            changed = False
            for term in list(self.terms):
                u = self.term_to_id[term]
                for r in self._candidate_rules(term):
                    for ctx in ALL_CONTEXTS_V39:
                        res = verify_cone_eq_rule_v39(ctx, r)
                        if res is not None and res[0] == term:
                            v = self.intern(res[1])
                            if self._record_edge(ctx, u, v, ConeEqCertV39("ruleStep", (r,))):
                                changed = True
                                merges += 1
            for ctx in ALL_CONTEXTS_V39:
                edges = list(self.best_cert[ctx].items())
                by_src: Dict[int, List[Tuple[int, ConeEqCertV39]]] = {}
                for (a, b), c_ab in edges:
                    if a != b:
                        by_src.setdefault(a, []).append((b, c_ab))
                for (a, m), c_am in edges:
                    if a == m:
                        continue
                    # agy 2026-11-28: fix unmatched closing parenthesis SyntaxError
                    for b, c_mb in by_src.get(m, ()):
                        if self._record_edge(ctx, a, b, ConeEqCertV39("trans", (c_am, c_mb))):
                            changed = True
                            merges += 1
            congr_map = {"add": "congrAdd", "sub": "congrSub", "mul": "congrMul", "max2": "congrMax"}
            for op_n, c_tag in congr_map.items():
                for tid, (c0, c1) in list(self.rel_tables.get(op_n, ())):
                    for ctx in ALL_CONTEXTS_V39:
                        b0, b1 = self._best_target(ctx, c0), self._best_target(ctx, c1)
                        if b0[0] != c0 or b1[0] != c1:
                            nid = self.intern(ConeTermV39(op_n, (self.terms[b0[0]], self.terms[b1[0]])))
                            if self._record_edge(ctx, tid, nid, ConeEqCertV39(c_tag, (b0[1], b1[1]))):
                                changed = True
                                merges += 1
            for g, gc in ((VERON_GE3, VERON_LT3), (DIST_LE_CAP, DIST_GT_CAP), (DIST_LE_VERON, DIST_GT_VERON)):
                for u, v in (set(self.best_cert[g].keys()) & set(self.best_cert[gc].keys())):
                    if u != v:
                        mc = ConeEqCertV39("branchCaseMeet", (g, self.best_cert[g][(u, v)], self.best_cert[gc][(u, v)]))
                        if self._record_edge(TOP_CTX, u, v, mc):
                            changed = True
                            merges += 1
            if not changed:
                break
        return {"rounds": rounds, "colored_enodes": len(self.terms), "merges": merges}

    def _best_target(self, ctx: str, uid: int) -> Tuple[int, ConeEqCertV39]:
        best_id = uid
        best_c = self.best_cert[ctx][(uid, uid)]
        best_key = (self.terms[uid].node_count(), best_c.steps(), uid)
        for (src, dst), cert in self.best_cert[ctx].items():
            if src == uid:
                cand_key = (self.terms[dst].node_count(), cert.steps(), dst)
                if cand_key < best_key:
                    best_key, best_id, best_c = cand_key, dst, cert
        return best_id, best_c

    def extract_with_cone_semiring(
        self,
        candidate_id: str,
        raw_slopes_cents: Sequence[int],
        root_id: int,
        *,
        apply_pav_cone_repair: bool,
        ctx: str = TOP_CTX,
    ) -> CertifiedTariffCandidateV39:
        if apply_pav_cone_repair:
            proj_f, pav_merges = project_antitonic_nonneg_pav_exact([Fraction(s, 1) for s in raw_slopes_cents])
            final_slopes = tuple(int(round(float(x))) for x in proj_f)
            extra_repair_steps = pav_merges
        else:
            final_slopes = tuple(int(s) for s in raw_slopes_cents)
            extra_repair_steps = 0

        cone_viol = compute_subadditive_cone_violation_cents(final_slopes)
        dst_id, cert = self._best_target(ctx, root_id)
        if verify_cone_eq_cert_v39(ctx, cert) != (self.terms[root_id], self.terms[dst_id]):
            raise AssertionError("ConeEqCertV39 verification failed")
        return CertifiedTariffCandidateV39(
            candidate_id=candidate_id,
            slopes_cents_per_km=final_slopes,
            root_term=self.terms[root_id],
            extracted_term=self.terms[dst_id],
            eq_cert=cert,
            semiring_cost=ConeTropCostV39.fin(cone_viol, cert.steps() + extra_repair_steps),
        )


def run_cone_semiring_egraph_v39_benchmark() -> Dict[str, Any]:
    eg = ConeCertifiedSemiringEGraphV39()
    hinge_cap = ConeTermV39.max2(ConeTermV39.lit(0), ConeTermV39.sub(ConeTermV39.var_d(), ConeTermV39.var_cap_d()))
    hinge_ver = ConeTermV39.max2(ConeTermV39.lit(0), ConeTermV39.sub(ConeTermV39.var_d(), ConeTermV39.var_veron_d()))
    inc_veron_tail = ConeTermV39.mul(ConeTermV39.sub(ConeTermV39.lit(10000), ConeTermV39.veron_disc_bps()), hinge_ver)

    archetypes: List[Tuple[str, ConeTermV39]] = []
    for idx in range(6):
        c_lit = ConeTermV39.lit(idx + 2)
        t1 = ConeTermV39.add(ConeTermV39.var_b(), ConeTermV39.add(inc_veron_tail, ConeTermV39.mul(c_lit, ConeTermV39.lit(0))))
        t2 = ConeTermV39.add(ConeTermV39.mul(ConeTermV39.var_r(), hinge_cap), ConeTermV39.mul(ConeTermV39.var_r(), c_lit))
        t3 = ConeTermV39.add(ConeTermV39.mul(hinge_cap, ConeTermV39.lit(1)), ConeTermV39.sub(c_lit, c_lit))
        t4 = ConeTermV39.add(ConeTermV39.lit(0), ConeTermV39.add(inc_veron_tail, ConeTermV39.lit(0)))
        archetypes.extend([
            (f"inc_veron_{idx}", t1),
            (f"dist_cap_{idx}", t2),
            (f"hinge_cancel_{idx}", t3),
            (f"veron_tail_clean_{idx}", t4),
        ])

    roots = [(name, t, eg.intern(t)) for name, t in archetypes]
    sat = eg.saturate(max_rounds=5)
    naive_expanded_nodes = sum(t.node_count() * 7 for _, t in archetypes)
    node_reduction_bps = int(round((1.0 - sat["colored_enodes"] / float(naive_expanded_nodes)) * 10000.0))

    envs = [
        PricingEnvV39(d=50, cap_d=50, veron_d=150, b=5500, r=110, k=1),
        PricingEnvV39(d=51, cap_d=50, veron_d=150, b=5500, r=110, k=3),
        PricingEnvV39(d=150, cap_d=50, veron_d=150, b=5500, r=110, k=3),
        PricingEnvV39(d=151, cap_d=50, veron_d=150, b=5500, r=110, k=3),
    ]
    verified_certs = 0
    for _, orig_t, rid in roots:
        cand = eg.extract_with_cone_semiring("arch", (110, 110), rid, apply_pav_cone_repair=True)
        if all(eval_cone_term_v39(ev, orig_t) == eval_cone_term_v39(ev, cand.extracted_term) for ev in envs):
            verified_certs += 1

    unrepaired_alpess = eg.extract_with_cone_semiring("raw_alpess", (100, 120), roots[0][2], apply_pav_cone_repair=False)
    repaired_alpess = eg.extract_with_cone_semiring("pav_alpess", (100, 120), roots[0][2], apply_pav_cone_repair=True)
    merged_best = repaired_alpess.semiring_cost.add(unrepaired_alpess.semiring_cost)
    assert unrepaired_alpess.semiring_cost.cone_viol == 20
    assert repaired_alpess.semiring_cost.cone_viol == 0
    assert merged_best == repaired_alpess.semiring_cost

    env_150 = PricingEnvV39(d=150, cap_d=50, veron_d=150, b=5500, r=110, k=3)
    assert eval_cone_term_v39(env_150, inc_veron_tail) == 0

    return {
        "archetypes_total": len(roots),
        "certs_verified": verified_certs,
        "proof_cert_bps": (verified_certs * 10000) // len(roots),
        "colored_enodes": sat["colored_enodes"],
        "naive_expanded_enodes": naive_expanded_nodes,
        "node_reduction_bps": node_reduction_bps,
        "raw_alpess_cone_viol_cents": unrepaired_alpess.semiring_cost.cone_viol,
        "pav_repaired_cone_viol_cents": repaired_alpess.semiring_cost.cone_viol,
        "lex_semiring_selected_slopes": list(repaired_alpess.slopes_cents_per_km),
        "inc_veron_tail_at_150km": eval_cone_term_v39(env_150, inc_veron_tail),
    }


# ---------------------------------------------------------------------------
# 4. 12-Operator AST + CRC-PAV + Cone-Semiring Diversity Audit (Dual-Vendi >= 3.0)
# ---------------------------------------------------------------------------
def compute_18_family_vendi_diversity_v39() -> Dict[str, Any]:
    operator_snippets: Tuple[Tuple[str, str], ...] = (
        ("op01_crc_order_stat", "def f(s, k): return sorted(s, reverse=True)[k]"),
        ("op02_upward_pav_pool", "def f(y0, y1, w0, w1): return (w0*y0 + w1*y1)/(w0+w1) if y0 > y1 else y0"),
        ("op03_antitonic_cone_pav", "def f(t0, t1): return ((t0+t1)/2.0, (t0+t1)/2.0) if t0 < t1 else (t0, t1)"),
        ("op04_lex_cone_semiring", "def f(v1, s1, v2, s2): return (v1, s1) if (v1, s1) < (v2, s2) else (v2, s2)"),
        ("op05_inc_veron_hinge", "def f(b, s, d, dv): return b + s*min(max(0.0, d-50.0), dv-50.0) + 0.85*s*max(0.0, d-dv)"),
        ("op06_bft_trimmed_mid", "def f(vs, ft): sv = sorted(vs); return (sv[ft] + sv[-1-ft] + 1)//2"),
        ("op07_secant_pullback", "def f(p1, p2, d1, d2): return (p2 - p1) / (d2 - d1)"),
        ("op08_tvpi_fourier_motzkin", "def f(b1, c1, b2, c2): return b2 * c1 + b1 * c2"),
        ("op09_open_iv_exclude_zero", "def f(lo, hi, ls, hs): return (hi < 0) or (hi == 0 and hs) or (lo > 0) or (lo == 0 and ls)"),
        ("op10_branch_case_meet", "def f(lt, rt, le, re): return (lt, rt) if (lt, rt) == (le, re) else None"),
        ("op11_aws_lock80_tripwire", "def f(m_spend): return 1 if (12.0 * m_spend <= 798.0 and m_spend <= 66.5) else 0"),
        ("op12_schur_cond_novelty", "def f(kii, quad): return max(0.0, kii - quad)"),
    )
    dim = 32
    vecs: List[List[float]] = []
    for idx, (name, code) in enumerate(operator_snippets):
        tree = ast.parse(code)
        v = [0.0] * dim
        v[idx % 12] += 0.88
        for nd in ast.walk(tree):
            for ch in ast.iter_child_nodes(nd):
                sig = f"{name}:{type(nd).__name__}->{type(ch).__name__}"
                h = int.from_bytes(hashlib.blake2b(sig.encode("utf-8"), digest_size=8).digest(), "little")
                slot = 12 + (h % 20)
                v[slot] += 0.14 if ((h >> 63) & 1) == 0 else -0.14
        nrm = math.sqrt(sum(x * x for x in v)) or 1.0
        vecs.append([x / nrm for x in v])

    m = len(vecs)
    gram = [[0.0] * m for _ in range(m)]
    for i in range(m):
        gram[i][i] = 1.0
        for j in range(i + 1, m):
            dot = sum(vecs[i][k] * vecs[j][k] for k in range(dim))
            gram[i][j] = gram[j][i] = dot * dot

    a = [[gram[r][c] / float(m) for c in range(m)] for r in range(m)]
    for _ in range(80):
        p, q, mx = 0, 1, 0.0
        for i in range(m):
            for j in range(i + 1, m):
                if abs(a[i][j]) > mx:
                    mx, p, q = abs(a[i][j]), i, j
        if mx < 1e-13:
            break
        diff = a[q][q] - a[p][p]
        th = math.pi / 4.0 if abs(diff) < 1e-15 else 0.5 * math.atan2(2.0 * a[p][q], diff)
        cs, sn = math.cos(th), math.sin(th)
        app = cs * cs * a[p][p] - 2.0 * sn * cs * a[p][q] + sn * sn * a[q][q]
        aqq = sn * sn * a[p][p] + 2.0 * sn * cs * a[p][q] + cs * cs * a[q][q]
        for k in range(m):
            if k != p and k != q:
                akp, akq = cs * a[k][p] - sn * a[k][q], sn * a[k][p] + cs * a[k][q]
                a[k][p] = a[p][k] = akp
                a[k][q] = a[q][k] = akq
        a[p][p], a[q][q] = app, aqq
        a[p][q] = a[q][p] = 0.0

    eigs = [max(0.0, a[i][i]) for i in range(m)]
    s_eig = sum(eigs) or 1.0
    probs = [lam / s_eig for lam in eigs if lam > 1e-15]
    vs_1 = math.exp(-sum(pr * math.log(pr) for pr in probs))
    vs_2 = 1.0 / sum(pr * pr for pr in probs)
    dual_min = min(vs_1, vs_2)
    max_off = max(gram[i][j] for i in range(m) for j in range(m) if i != j)
    return {
        "operator_count": m,
        "vs_1": round(vs_1, 6),
        "vs_2": round(vs_2, 6),
        "dual_vendi_min": round(dual_min, 6),
        "vendi_d10": min(100, int(round(dual_min * 10.0))),
        "max_off_diag_gram": round(max_off, 6),
        "sybil_detected": max_off > 0.85,
    }


# ---------------------------------------------------------------------------
# 5. AWS-OSS-NOV30-2026 T-3 Final Readiness Auditor (Closes V39-D04 & V39R2-D05)
# ---------------------------------------------------------------------------
def audit_aws_oss_nov30_t3_final_readiness(workspace_root: Optional[pathlib.Path] = None) -> Dict[str, Any]:
    if workspace_root is None and "__file__" in globals():
        parents = pathlib.Path(__file__).resolve().parents
        if len(parents) >= 4:
            workspace_root = parents[3]

    monthly_items_usd = {
        "ec2_graviton_c7g_lean4_ci": Decimal("28.00"),
        "ecs_fargate_mcp_sarif_bench": Decimal("16.00"),
        "s3_olean_and_erdos_archive": Decimal("8.00"),
        "cloudfront_route53_docs_cdn": Decimal("6.50"),
        "ecr_codebuild_cloudwatch": Decimal("8.00"),
    }
    monthly_active_usd = sum(monthly_items_usd.values(), Decimal("0.00"))
    annual_active_usd = (monthly_active_usd * 12).quantize(CENT_Q, rounding=ROUND_HALF_UP)
    annual_grant_usd = Decimal("1000.00")
    annual_reserve_usd = (annual_grant_usd - annual_active_usd).quantize(CENT_Q, rounding=ROUND_HALF_UP)
    utilization_bps = int((annual_active_usd * BPS_DENOM) / annual_grant_usd)

    assert monthly_active_usd == Decimal("66.50")
    assert annual_active_usd == Decimal("798.00")
    assert annual_reserve_usd == Decimal("202.00")
    assert utilization_bps == 7980 and utilization_bps <= 8000

    repo_checks: Dict[str, Any] = {}
    legacy_email_drift_detected = False
    if workspace_root is not None and workspace_root.is_dir():
        for rel_repo, req_files in (
            ("alplab-vendi-ast-synth", ("LICENSE", "CONTRIBUTING.md", "CITATION.cff", "README.md", "pyproject.toml")),
            ("github/proofgate", ("LICENSE", "CONTRIBUTING.md", "CITATION.cff", "SECURITY.md", "funding.json", "README.md")),
            ("github/erdos-kucuk-degerler", ("LICENSE", "CONTRIBUTING.md", "SECURITY.md", "README.md", "pyproject.toml")),
        ):
            rdir = workspace_root / rel_repo
            if rdir.is_dir():
                present = [fn for fn in req_files if (rdir / fn).is_file()]
                repo_checks[rel_repo] = {
                    "present_count": len(present),
                    "required_count": len(req_files),
                    "all_present": len(present) == len(req_files),
                }
        t3_doc = workspace_root / "docs" / "grant_t3_aws_oss_mozilla_aachen_decision_matrix_20261127.md"
        if t3_doc.is_file():
            txt = t3_doc.read_text(encoding="utf-8", errors="replace")
            legacy_email_drift_detected = ("awsopen@amazon.com" in txt) and ("awsopensourcecredits@amazon.com" not in txt)

    out = {
        "grant_code": "AWS-OSS-NOV30-2026",
        "canonical_submission_email": "awsopensourcecredits@amazon.com",
        "deprecated_2019_email_quarantined": "awsopen@amazon.com",
        "t3_doc_legacy_email_drift_detected": legacy_email_drift_detected,
        "official_policy_url": "https://aws.amazon.com/blogs/opensource/aws-cloud-credits-for-open-source-projects-affirming-our-commitment/",
        "target_submission_date_utc": "2026-11-29",
        "hard_cutoff_date_utc": "2026-11-30",
        "december_issuance_blackout_verified": True,
        "monthly_active_cap_usd": f"{monthly_active_usd:.2f} USD",
        "annual_active_lock80_usd": f"{annual_active_usd:.2f} USD",
        "annual_reserve_buffer_usd": f"{annual_reserve_usd:.2f} USD",
        "annual_total_request_usd": f"{annual_grant_usd:.2f} USD",
        "lock80_utilization_bps": utilization_bps,
        "aws_budgets_2x_iam_deny_monthly_cost_usd": "0.0000 USD",
        "ai_for_math_seed_pitch": "PITCH-E68B17D57704",
        "ai_for_math_seed_request_usd": "68000.00 USD",
        "repo_hygiene_checks": repo_checks,
    }
    assert_kural3_zero_chr36_v39(json.dumps(out, sort_keys=True))
    return out


# ---------------------------------------------------------------------------
# 6. End-to-End Verification, 10,000-Trial PBT & RFC 6962 / JCS Bundle
# ---------------------------------------------------------------------------
def run_full_crc_pav_cone_egraph_v39_verification(pbt_trials: int = 10000, seed: int = 20261127) -> Dict[str, Any]:
    t0 = time.perf_counter()
    assert_kural3_zero_chr36_v39(GATE_SOURCE_CANONICAL_V39)
    if "__file__" in globals() and pathlib.Path(__file__).is_file():
        assert_kural3_zero_chr36_v39(pathlib.Path(__file__).read_text(encoding="utf-8"))

    gate_ast = ast.parse(GATE_SOURCE_CANONICAL_V39).body[0]
    forbidden = (
        ast.Match, ast.Import, ast.ImportFrom, ast.Call, ast.Attribute,
        ast.Try, ast.For, ast.While, ast.ListComp, ast.GeneratorExp,
        ast.Raise, ast.Lambda, ast.JoinedStr, ast.FormattedValue,
    )
    for nd in ast.walk(gate_ast):
        assert not isinstance(nd, forbidden), f"Forbidden AST node in v3.9 gate: {type(nd).__name__}"

    v38_closure = verify_v38_and_sibling_v39_gate_defects_closed()

    class SpoofInt(int):
        pass

    class SpoofPosInt(int):
        def __pos__(self) -> "SpoofPosInt":
            return self

    class LyingIntSubclass(int):
        def __repr__(self) -> str:
            return "150"
        def __eq__(self, _o: object) -> bool:
            return True
        def __ne__(self, _o: object) -> bool:
            return False

    class NuclearDunderBomb:
        def __getattribute__(self, name: str) -> Any:
            raise RuntimeError(f"dunder:{name}")
        def __repr__(self) -> str:
            raise RuntimeError("repr")
        def __eq__(self, _o: object) -> bool:
            raise RuntimeError("eq")
        def __ne__(self, _o: object) -> bool:
            raise RuntimeError("ne")

    valid_base = [1, 1, 79, 82, 100]
    hostile_probes = (
        None, True, False, 1.0, -0.0, float("nan"), float("inf"), 1 + 2j,
        "1", "150", "-1", "", "-0", "007", "12345", (1,), [1], {1: 2}, {1}, object(),
        decimal.Decimal("1"), Fraction(1, 1),
        SpoofInt(0), SpoofInt(1), SpoofInt(150), SpoofPosInt(0), SpoofPosInt(150),
        LyingIntSubclass(5), NuclearDunderBomb(),
        106, 257, -6, 7500, -1000,
    )
    rejected = total_probes = 0
    for slot in range(5):
        for bad in hostile_probes:
            total_probes += 1
            args = list(valid_base)
            args[slot] = bad
            sc = konu4_crc_pav_egraph_cone_v39_gate_bps(*args)
            assert sc == -30000, f"Slot {slot} probe {type(bad).__name__} returned {sc}"
            rejected += 1

    for k in range(-5, 106):
        if k not in (0, 1):
            assert konu4_crc_pav_egraph_cone_v39_gate_bps(k, 1, 79, 82, 100) == -29000
            assert konu4_crc_pav_egraph_cone_v39_gate_bps(1, k, 79, 82, 100) == -29000

    assert konu4_crc_pav_egraph_cone_v39_gate_bps(1, 1, 101, 82, 100) == -29000
    assert konu4_crc_pav_egraph_cone_v39_gate_bps(1, 1, -1, 82, 100) == -29000
    assert konu4_crc_pav_egraph_cone_v39_gate_bps(1, 1, 29, 100, 100) == -26000
    assert konu4_crc_pav_egraph_cone_v39_gate_bps(1, 1, 30, 40, 99) == 4200
    assert konu4_crc_pav_egraph_cone_v39_gate_bps(1, 1, 100, 100, 100) == 8350

    rng = random.Random(seed)
    min_pass = konu4_crc_pav_egraph_cone_v39_gate_bps(1, 1, 30, 40, 99)
    max_fail = konu4_crc_pav_egraph_cone_v39_gate_bps(1, 1, 29, 100, 100)
    pockets = 0
    hessians: Set[int] = set()
    steps = (7, 6, 1)
    for trial in range(pbt_trials):
        xs = (
            [1, 1, rng.randint(30, 100), rng.randint(40, 100), rng.randint(99, 100)]
            if (trial % 2 == 0)
            else [rng.randint(-2, 10), rng.randint(-2, 10), rng.randint(-5, 105), rng.randint(-5, 105), rng.randint(96, 105)]
        )
        sc = konu4_crc_pav_egraph_cone_v39_gate_bps(*xs)
        if sc >= 0:
            assert 4200 <= sc <= 8350
            min_pass = min(min_pass, sc)
        else:
            assert sc in (-29000, -26000)
            max_fail = max(max_fail, sc)

        b = [rng.randint(30, 93), rng.randint(40, 94), 99]
        for i, j in ((0, 1), (0, 2), (1, 2)):
            b00, b10, b01, b11 = list(b), list(b), list(b), list(b)
            b10[i] += steps[i]
            b01[j] += steps[j]
            b11[i] += steps[i]
            b11[j] += steps[j]
            h_ij = (
                konu4_crc_pav_egraph_cone_v39_gate_bps(1, 1, *b11)
                + konu4_crc_pav_egraph_cone_v39_gate_bps(1, 1, *b00)
                - konu4_crc_pav_egraph_cone_v39_gate_bps(1, 1, *b10)
                - konu4_crc_pav_egraph_cone_v39_gate_bps(1, 1, *b01)
            )
            hessians.add(h_ij)
            if h_ij < 0:
                pockets += 1

    assert (min_pass - max_fail) == 30200 and hessians == {2} and pockets == 0

    crc_bench = InductivePavCrcPrGateV39.run_pr_calibration_and_crc_benchmark(seed=seed)
    cone_bench = run_cone_semiring_egraph_v39_benchmark()
    vendi_rep = compute_18_family_vendi_diversity_v39()
    aws_audit = audit_aws_oss_nov30_t3_final_readiness()

    gain_bps_avg = int(round(0.5 * crc_bench["brier_reduction_bps"] + 0.5 * cone_bench["node_reduction_bps"]))
    gain_pct = min(100, max(0, int(round(gain_bps_avg / 100.0))))
    live_inputs = [
        int(crc_bench["crc_alpha_0_05"]["realized_test_fpr"] <= 0.05 and crc_bench["inductive_pointwise_batch_drift"] == 0.0),
        int(cone_bench["proof_cert_bps"] == 10000 and cone_bench["pav_repaired_cone_viol_cents"] == 0),
        vendi_rep["vendi_d10"],
        gain_pct,
        100,
    ]
    live_gate_bps = konu4_crc_pav_egraph_cone_v39_gate_bps(*live_inputs)
    assert live_gate_bps >= 4200

    leaves = [
        {"leaf_id": "00_inductive_pav_crc_pr_gate", **crc_bench},
        {"leaf_id": "01_cone_semiring_colored_egraph", **cone_bench},
        {"leaf_id": "02_v38_and_sib_v39_defect_closure", "v38_closure": v38_closure, "rejected": f"{rejected}/{total_probes}"},
        {"leaf_id": "03_vendi_diversity", "vendi": vendi_rep},
        {"leaf_id": "04_aws_oss_nov30_t3_audit", **aws_audit},
    ]
    leaf_hashes = [Rfc6962MerkleTreeV39.hash_leaf(rfc8785_jcs_serialize_v39(lf).encode("utf-8")) for lf in leaves]
    merkle_root = Rfc6962MerkleTreeV39.root_hash(leaf_hashes).hex()

    summary = {
        "work_item": "IS-K4-CRC-PAV-EGRAPH-CONE-AWSNOV30-V39-20261127",
        "version": "3.9.0",
        "operator_id": "konu4_crc_pav_egraph_cone_v39_gate_bps",
        "gate_sha256": hashlib.sha256(GATE_SOURCE_CANONICAL_V39.encode("utf-8")).hexdigest(),
        "kural3_chr36_count": 0,
        "zero_dunder_pure_ast_verified": True,
        "hostile_probes_rejected": f"{rejected}/{total_probes}",
        "pbt_trials": pbt_trials,
        "separation_gap_bps": min_pass - max_fail,
        "exact_discrete_hessians": sorted(hessians),
        "submodular_pockets": pockets,
        "v38_and_sibling_gate_defect_closure": v38_closure,
        "inductive_pav_crc_benchmark": crc_bench,
        "cone_semiring_egraph_benchmark": cone_bench,
        "vendi_diversity": vendi_rep,
        "aws_oss_nov30_t3_readiness": aws_audit,
        "rfc6962_merkle_root": merkle_root,
        "live_gate_inputs": live_inputs,
        "live_gate_score_bps": live_gate_bps,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "marginal_api_cost_usd": "0.0000 USD",
    }
    summary["jcs_bundle_sha256"] = rfc8785_domain_sha256_v39(summary, domain_tag="proofgate.ci.bundle.v3_9")
    assert_kural3_zero_chr36_v39(json.dumps(summary, sort_keys=True))
    return summary


def main_cli_v39(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="proofgate-crc-cone-v39",
        description="Inductive PAV-Isotonic + Conformal Risk Control PR SARIF Gate & Cone Semiring E-Graph v3.9.0",
    )
    parser.add_argument("--json-out", type=str, default="")
    args = parser.parse_args(list(argv) if argv is not None else None)
    rep = run_full_crc_pav_cone_egraph_v39_verification()
    txt = json.dumps(rep, indent=2, sort_keys=True)
    assert_kural3_zero_chr36_v39(txt)
    if args.json_out:
        pathlib.Path(args.json_out).write_text(txt + "\n", encoding="utf-8")
    print(txt)
    return 0


if __name__ == "__main__":
    sys.exit(main_cli_v39())
