#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Unit and 1,000-trial Property-Based Test Suite for v6.7.0 PR #48 qVS-Beam."""
from __future__ import annotations

import pathlib
import random
import sys
import unittest

HERE = pathlib.Path(__file__).resolve().parent
for cand in (HERE, HERE.parent / "src" / "alplab_vendi_ast_synth"):
    if cand.is_dir() and str(cand) not in sys.path:
        sys.path.insert(0, str(cand))

import v670_pr48_qvs_beam_orphan_gc as m670  # noqa: E402


class TestV670Pr48QvsBeamOrphanGc(unittest.TestCase):
    def test_01_kural3_zero_chr36(self) -> None:
        src = pathlib.Path(m670.__file__).read_bytes()
        self.assertEqual(src.count(36), 0)

    def test_02_pure_ast_5ring_gate_boundaries(self) -> None:
        res = m670.verify_pure_ast_5ring_gate()
        self.assertTrue(res["pure_ast_verified"])
        self.assertEqual(res["ood_bps"], -31200)
        self.assertEqual(res["fail_bps"], -27200)
        self.assertEqual(res["min_pass_bps"], 5400)
        self.assertEqual(res["lock80_bps"], 27400)
        self.assertEqual(res["separation_gap_bps"], 32600)
        self.assertEqual(res["mixed_hessian_bps"], 2)

    def test_03_5ring_supermodularity_1000_pbt(self) -> None:
        rng = random.Random(20261128)
        for _ in range(1000):
            r = [rng.randint(60, 99) for _ in range(5)]
            idx = rng.randint(0, 4)
            nxt = (idx + 1) % 5
            r_a = list(r)
            r_a[idx] += 1
            r_b = list(r)
            r_b[nxt] += 1
            r_ab = list(r)
            r_ab[idx] += 1
            r_ab[nxt] += 1
            diff = (
                m670.op_k4_v670_pr48_qvs_beam_gate_bps(*r_ab)
                - m670.op_k4_v670_pr48_qvs_beam_gate_bps(*r_a)
                - m670.op_k4_v670_pr48_qvs_beam_gate_bps(*r_b)
                + m670.op_k4_v670_pr48_qvs_beam_gate_bps(*r)
            )
            self.assertEqual(diff, 2)

    def test_04_w1_pr48_d1_orphan_cost_inflation(self) -> None:
        w1 = m670.build_pr48_defect_witnesses()["W1_PR48_D1_orphan_inflation"]
        pr48 = m670.run_beam_extractor_v670(w1, beam_width=2, mode="pr48_committed")
        qvs = m670.run_beam_extractor_v670(w1, beam_width=2, mode="qvs_iai_v670")
        self.assertGreaterEqual(pr48.orphan_inflation_events, 1)
        self.assertEqual(pr48.true_dag_cost_micro, 18_000_000)
        self.assertEqual(qvs.true_dag_cost_micro, 13_000_000)
        self.assertEqual(qvs.orphan_inflation_events, 0)

    def test_05_w2_pr48_d2_todo2_partial_cutoff_false_prune(self) -> None:
        w2 = m670.build_pr48_defect_witnesses()["W2_PR48_D2_todo2_partial_cutoff"]
        pr48 = m670.run_beam_extractor_v670(w2, beam_width=2, mode="pr48_committed")
        qvs = m670.run_beam_extractor_v670(w2, beam_width=2, mode="qvs_iai_v670")
        self.assertGreaterEqual(pr48.partial_cutoff_false_prunes, 1)
        self.assertEqual(pr48.true_dag_cost_micro, 23_000_000)
        self.assertEqual(qvs.true_dag_cost_micro, 16_000_000)
        self.assertEqual(qvs.partial_cutoff_false_prunes, 0)

    def test_06_w3_pr48_d3_maxsat_negative_descendant_lb(self) -> None:
        w3 = m670.build_pr48_defect_witnesses()["W3_PR48_D3_maxsat_neg_lb"]
        pr48 = m670.run_beam_extractor_v670(w3, beam_width=1, mode="pr48_subcut")
        qvs = m670.run_beam_extractor_v670(w3, beam_width=2, mode="qvs_iai_v670")
        self.assertEqual(pr48.true_dag_cost_micro, -10_000_000)
        self.assertEqual(qvs.true_dag_cost_micro, -48_000_000)

    def test_07_w4_pr48_d4_four_clone_diamond_mode_collapse(self) -> None:
        w4 = m670.build_pr48_defect_witnesses()["W4_PR48_D4_clone_collapse_diamond"]
        cost_only = m670.run_beam_extractor_v670(w4, beam_width=4, mode="cost_fixed")
        qvs = m670.run_beam_extractor_v670(w4, beam_width=4, mode="qvs_iai_v670")
        self.assertEqual(cost_only.true_dag_cost_micro, 51_000_000)
        self.assertEqual(qvs.true_dag_cost_micro, 49_000_000)

    def test_08_vendi_operator_portfolio_exceeds_target(self) -> None:
        vp = m670.compute_v670_operator_portfolio_vendi()
        self.assertEqual(vp["operator_count"], 7)
        self.assertGreaterEqual(vp["vs1"], 3.0)
        self.assertLess(vp["parseval_residual"], 1e-12)

    def test_09_random_layered_dags_250_pbt_zero_regression_and_acyclic(self) -> None:
        rng = random.Random(480670)
        for trial in range(250):
            n_cls = rng.randint(5, 11)
            nodes = {}
            for c in range(n_cls):
                cid = f"C{c}"
                if c == 0:
                    nodes[f"N{c}_0"] = {"op": "leaf", "children": [], "eclass": cid, "cost": round(rng.uniform(-2.0, 8.0), 3)}
                else:
                    n_alts = rng.randint(1, 3)
                    for a in range(n_alts):
                        k_ch = rng.randint(0, min(2, c))
                        ch_cids = rng.sample(range(c), k_ch)
                        ch_nids = [f"N{cc}_0" for cc in ch_cids]
                        nodes[f"N{c}_{a}"] = {
                            "op": f"op_{c}_{a}",
                            "children": ch_nids,
                            "eclass": cid,
                            "cost": round(rng.uniform(-2.0, 8.0), 3),
                        }
            doc = {"nodes": nodes, "root_eclasses": [f"C{n_cls - 1}", f"C{max(0, n_cls - 2)}"]}
            eg = m670.EGraphV670.from_json_dict(doc, f"rand_{trial}")
            fg_c, _ = m670.extract_faster_greedy_dag_v670(eg)
            cf = m670.run_beam_extractor_v670(eg, beam_width=3, mode="cost_fixed")
            qv = m670.run_beam_extractor_v670(eg, beam_width=3, mode="qvs_iai_v670")
            self.assertTrue(qv.feasible)
            self.assertEqual(qv.reported_cost_micro, qv.true_dag_cost_micro)
            self.assertEqual(cf.reported_cost_micro, cf.true_dag_cost_micro)
            self.assertLessEqual(qv.true_dag_cost_micro, fg_c)
            self.assertLessEqual(qv.true_dag_cost_micro, cf.true_dag_cost_micro)

    def test_10_cli_self_test_receipt_deterministic(self) -> None:
        r1 = m670.run_self_test_and_optional_gym(gym_dir=None)
        r2 = m670.run_self_test_and_optional_gym(gym_dir=None)
        self.assertEqual(r1["receipt_sha256"], r2["receipt_sha256"])
        self.assertEqual(r1["kural3_chr36_bytes"], 0)


    def test_11_real_upstream_set_covering_test_breakthrough(self) -> None:
        raw_doc = {"nodes": {"0.0": {"children": [], "cost": 1.0, "eclass": "0", "op": "S_0"}, "1.0": {"children": [], "cost": 1.0, "eclass": "1", "op": "S_1"}, "2.0": {"children": [], "cost": 1.0, "eclass": "2", "op": "S_2"}, "3.0": {"children": [], "cost": 1.0, "eclass": "3", "op": "S_3"}, "4.0": {"children": ["0.0"], "cost": 0.0, "eclass": "4", "op": "u_1(S_0)"}, "5.0": {"children": ["0.0"], "cost": 0.0, "eclass": "5", "op": "u_2(S_0)"}, "5.1": {"children": ["1.0"], "cost": 0.0, "eclass": "5", "op": "u_2(S_1)"}, "6.0": {"children": ["0.0"], "cost": 0.0, "eclass": "6", "op": "u_3(S_0)"}, "6.1": {"children": ["2.0"], "cost": 0.0, "eclass": "6", "op": "u_3(S_2)"}, "7.0": {"children": ["1.0"], "cost": 0.0, "eclass": "7", "op": "u_4(S_1)"}, "7.1": {"children": ["2.0"], "cost": 0.0, "eclass": "7", "op": "u_4(S_2)"}, "7.2": {"children": ["3.0"], "cost": 0.0, "eclass": "7", "op": "u_4(S_3)"}, "8.0": {"children": ["3.0"], "cost": 0.0, "eclass": "8", "op": "u_5(S_3)"}, "9.0": {"children": ["4.0", "5.0", "6.0", "7.0", "8.0"], "cost": 0.0, "eclass": "9", "op": "root"}}, "root_eclasses": ["9"]}
        eg = m670.EGraphV670.from_json_dict(raw_doc, "set_covering_test.json")
        fg_c, _ = m670.extract_faster_greedy_dag_v670(eg)
        pr48 = m670.run_beam_extractor_v670(eg, beam_width=4, mode="pr48_committed")
        cf = m670.run_beam_extractor_v670(eg, beam_width=4, mode="cost_fixed")
        qvs = m670.run_beam_extractor_v670(eg, beam_width=4, mode="qvs_iai_v670")
        self.assertEqual(fg_c, 3_000_000)
        self.assertEqual(pr48.true_dag_cost_micro, 3_000_000)
        self.assertEqual(cf.true_dag_cost_micro, 3_000_000)
        self.assertEqual(qvs.true_dag_cost_micro, 2_000_000)


if __name__ == "__main__":
    unittest.main(verbosity=2)
