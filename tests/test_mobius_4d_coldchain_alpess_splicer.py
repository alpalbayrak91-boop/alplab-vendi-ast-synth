# SPDX-License-Identifier: MIT
"""
Comprehensive Unit & Deterministic 1500-PBT Test Suite for
KONU-4 / IS-K4-MOBIUS-4D-COLDCHAIN-ALPESS-20261129
(`FLEX-202611291406-649788` + `DEADEND-K4-SINGLE-ANCHOR-MOBIUS-CROSS-REGIME-LEAKAGE-20261129` + `TRT-60864E0D`).

KURAL-3 Compliance: Strictly zero ASCII-36 characters anywhere in this file.
"""

from __future__ import annotations

import ast
import asyncio
import copy
import pathlib
import unittest
from typing import List

import sys
for _cand_dir in (
    pathlib.Path(__file__).resolve().parent,
    pathlib.Path(__file__).resolve().parent.parent / "alplab-vendi-ast-synth",
    pathlib.Path(__file__).resolve().parent.parent / "src" / "alplab_vendi_ast_synth",
):
    if _cand_dir.exists() and str(_cand_dir) not in sys.path:
        sys.path.insert(0, str(_cand_dir))
import mobius_4d_coldchain_alpess_splicer as m4d

def _locate_m4d_file(fname: str) -> pathlib.Path:
    here = pathlib.Path(__file__).resolve().parent
    for base in (
        here,
        here.parent,
        here.parent / "formal",
        here.parent / "alplab-vendi-ast-synth",
        here.parent / "src" / "alplab_vendi_ast_synth",
        here.parent / "tests",
    ):
        cand = base / fname
        if cand.exists():
            return cand
    return here / fname


class TestMobius4DColdChainAlpessSplicer(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.splicer = m4d.Op_RegimeChartedMobius4DColdChainSplice()
        cls.champion = cls.splicer.synthesize()
        single_fdef, single_fn, single_code = m4d.Op_SingleAnchorMobius4DSplice().synthesize()
        cls.single_fdef = single_fdef
        cls.single_fn = staticmethod(single_fn)
        cls.single_code = single_code
        cls.pool = m4d.build_14_ast_operator_variant_pool(cls.champion)
        cls.train_cases = m4d.build_40_train_cases()
        cls.ood_cases = m4d.build_400_ood_cases()

    def test_01_kural3_zero_ascii36_across_codebase(self) -> None:
        forbidden_char = chr(36)
        here = pathlib.Path(__file__).resolve().parent
        target_files = [
            _locate_m4d_file("mobius_4d_coldchain_alpess_splicer.py"),
            _locate_m4d_file("test_mobius_4d_coldchain_alpess_splicer.py"),
            _locate_m4d_file("RegimeChartedMobius4DColdChainSoundness.lean"),
        ]
        for path in target_files:
            text = path.read_text(encoding="utf-8")
            self.assertEqual(
                text.count(forbidden_char),
                0,
                msg=f"KURAL-3 violation in {path.name}: found ASCII-36",
            )
        self.assertTrue(m4d.IDEMPOTENCY_KEY_PATTERN.pattern.endswith(r"\Z"))
        self.assertEqual(m4d.format_cents_usd(0), "0.00 USD")
        self.assertEqual(m4d.format_cents_usd(15343), "153.43 USD")
        self.assertEqual(m4d.format_cents_usd(-744), "-7.44 USD")
        self.assertNotIn(forbidden_char, m4d.format_cents_usd(12345))

    def test_02_haynes_mkt_usp1079_exact_arrhenius_laws(self) -> None:
        # Isothermal invariance: MKT([T, T, ..., T]) == T
        self.assertAlmostEqual(m4d.compute_haynes_mkt_celsius([2.0, 2.0, 2.0, 2.0]), 2.0, places=9)
        self.assertAlmostEqual(m4d.compute_haynes_mkt_celsius([8.0, 8.0, 8.0, 8.0]), 8.0, places=9)
        self.assertEqual(m4d.compute_haynes_mkt_dc([2.0, 2.0, 2.0]), 20)
        self.assertEqual(m4d.compute_haynes_mkt_dc([8.0, 8.0, 8.0]), 80)

        # Strict Arrhenius convexity: fluctuating temperatures yield MKT > arithmetic mean
        fluctuating_cold = [2.0, 8.0]
        mkt_cold_c = m4d.compute_haynes_mkt_celsius(fluctuating_cold)
        self.assertGreater(mkt_cold_c, 5.0)
        self.assertLess(mkt_cold_c, 8.0)

        # Classical CRT swing [20.0, 30.0] C (average 25.0 C -> MKT ~ 26.14 C)
        mkt_crt_c = m4d.compute_haynes_mkt_celsius([20.0, 30.0])
        self.assertGreater(mkt_crt_c, 26.0)
        self.assertLess(mkt_crt_c, 26.5)

        # Validation guards
        with self.assertRaises(ValueError):
            m4d.compute_haynes_mkt_dc([])
        with self.assertRaises(ValueError):
            m4d.compute_haynes_mkt_dc([-273.15])
        with self.assertRaises(ValueError):
            m4d.compute_haynes_mkt_dc([float("nan")])
        with self.assertRaises(TypeError):
            m4d.compute_haynes_mkt_dc([True])  # type: ignore[list-item]

    def test_03_eight_regime_cells_and_zero_weight_canonical_anchors(self) -> None:
        self.assertEqual(len(m4d.ALL_REGIME_KEYS_8), 8)
        sample_interior = {
            (0, 0, 0): (30, 240, 2, 55),
            (0, 0, 1): (30, 240, 2, 95),
            (0, 1, 0): (30, 240, 5, 55),
            (0, 1, 1): (30, 240, 5, 95),
            (1, 0, 0): (110, 240, 2, 55),
            (1, 0, 1): (110, 240, 2, 95),
            (1, 1, 0): (110, 240, 5, 55),
            (1, 1, 1): (110, 240, 5, 95),
        }
        for rk, x_pt in sample_interior.items():
            anchor = m4d.CANONICAL_REGIME_ANCHORS_8[rk]
            self.assertEqual(anchor[1], 0)
            self.assertEqual(m4d.classify_coldchain_regime(anchor[0], anchor[2], anchor[3]), rk)
            self.assertEqual(m4d.classify_coldchain_regime(x_pt[0], x_pt[2], x_pt[3]), rk)
            for r in range(5):
                for sub_t in m4d.itertools.combinations(range(4), r):
                    v_pt = m4d.splice_point_4d(x_pt, anchor, sub_t)
                    self.assertEqual(
                        m4d.classify_coldchain_regime(v_pt[0], v_pt[2], v_pt[3]),
                        rk,
                    )

    def test_04_rota_4d_boolean_cube_16_vertex_15_subset_inversion(self) -> None:
        self.assertEqual(len(m4d.ALL_NONEMPTY_SUBSETS_4D), 15)
        for rk in m4d.ALL_REGIME_KEYS_8:
            anchor = m4d.CANONICAL_REGIME_ANCHORS_8[rk]
            d_probe = 42 if rk[0] == 0 else 125
            k_probe = 2 if rk[1] == 0 else 5
            m_probe = 68 if rk[2] == 0 else 104
            x = (d_probe, 375, k_probe, m_probe)
            cell_fn = lambda dd, ww, kk, mm, _rk=rk: m4d.raw_coldchain_cell_cents(_rk, dd, ww, kk, mm)
            recon, deltas = m4d.mobius_reconstruct_4d_numeric(cell_fn, x, anchor)
            self.assertEqual(recon, cell_fn(*x))
            self.assertEqual(len(deltas), 15)

        rk_reg_cons = (1, 1, 0)
        cell_rc = lambda dd, ww, kk, mm: m4d.raw_coldchain_cell_cents(rk_reg_cons, dd, ww, kk, mm)
        _, deltas_rc = m4d.mobius_reconstruct_4d_numeric(
            cell_rc, (120, 500, 5, 65), m4d.CANONICAL_REGIME_ANCHORS_8[rk_reg_cons]
        )
        self.assertGreater(deltas_rc[(0, 1, 2)], 0)

        rk_reg_exc = (1, 0, 1)
        cell_re = lambda dd, ww, kk, mm: m4d.raw_coldchain_cell_cents(rk_reg_exc, dd, ww, kk, mm)
        _, deltas_re = m4d.mobius_reconstruct_4d_numeric(
            cell_re, (120, 500, 2, 104), m4d.CANONICAL_REGIME_ANCHORS_8[rk_reg_exc]
        )
        self.assertGreater(deltas_re[(0, 1, 3)], 0)

    def test_05_knot_arbitrage_cliffs_unlocked_vs_locked(self) -> None:
        # 1) Distance knot d=50 -> 51 under Veron consolidation (w=0, k=4, m=20):
        raw_d50 = m4d.raw_coldchain_cell_cents((0, 1, 0), 50, 0, 4, 20)
        raw_d51 = m4d.raw_coldchain_cell_cents((1, 1, 0), 51, 0, 4, 20)
        self.assertLess(raw_d51, raw_d50)
        locked_d50 = self.champion.compiled_saturated_fn(50, 0, 4, 20)
        locked_d51 = self.champion.compiled_saturated_fn(51, 0, 4, 20)
        self.assertGreaterEqual(locked_d51, locked_d50)
        self.assertEqual(locked_d51, locked_d50)

        # 2) Thermal GDP excursion knot mkt_dc=80 -> 81 under cryo-pallet consolidation (d=20, w=200, k=4):
        raw_m80 = m4d.raw_coldchain_cell_cents((0, 1, 0), 20, 200, 4, 80)
        raw_m81 = m4d.raw_coldchain_cell_cents((0, 1, 1), 20, 200, 4, 81)
        self.assertLess(raw_m81, raw_m80)
        locked_m80 = self.champion.compiled_saturated_fn(20, 200, 4, 80)
        locked_m81 = self.champion.compiled_saturated_fn(20, 200, 4, 81)
        self.assertGreaterEqual(locked_m81, locked_m80)
        self.assertEqual(locked_m81, locked_m80)

    def test_06_deadend_single_anchor_leakage_vs_multi_anchor_zero_rmse(self) -> None:
        s_train_rmse, _, _ = m4d.evaluate_rmse_cents(self.single_fn, self.train_cases)
        s_ood_rmse, _, _ = m4d.evaluate_rmse_cents(self.single_fn, self.ood_cases)
        self.assertGreater(s_train_rmse, 400.0)
        self.assertGreater(s_ood_rmse, 50000.0)

        c_train_rmse, c_train_max, c_train_exact = m4d.evaluate_rmse_cents(
            self.champion.compiled_saturated_fn, self.train_cases
        )
        c_ood_rmse, c_ood_max, c_ood_exact = m4d.evaluate_rmse_cents(
            self.champion.compiled_saturated_fn, self.ood_cases
        )
        self.assertEqual(c_train_rmse, 0.0)
        self.assertEqual(c_train_max, 0)
        self.assertEqual(c_train_exact, 40)
        self.assertEqual(c_ood_rmse, 0.0)
        self.assertEqual(c_ood_max, 0)
        self.assertEqual(c_ood_exact, 400)

    def test_07_deterministic_1500_pbt_zero_arbitrage_and_reconstruction(self) -> None:
        pbt = m4d.run_deterministic_1500_pbt(self.champion, num_trials=1500, seed=20261129)
        self.assertEqual(pbt.total_trials, 1500)
        self.assertEqual(pbt.reconstruction_mismatches, 0)
        self.assertEqual(pbt.egraph_equivalence_mismatches, 0)
        self.assertEqual(pbt.distance_arbitrage_violations, 0)
        self.assertEqual(pbt.weight_arbitrage_violations, 0)
        self.assertEqual(pbt.mkt_arbitrage_violations, 0)
        self.assertEqual(pbt.knot_50_51_violations, 0)
        self.assertEqual(pbt.knot_80_81_violations, 0)
        self.assertEqual(pbt.total_failures, 0)

    def test_08_egraph_equality_saturation_separable_axes_and_node_reduction(self) -> None:
        self.assertGreater(self.champion.total_raw_mobius_nodes, 50000)
        self.assertLess(self.champion.total_saturated_nodes, 1500)
        self.assertGreater(self.champion.overall_node_reduction_pct, 95.0)

        for rk, rep in self.champion.cell_reports.items():
            self.assertGreaterEqual(len(rep.zero_interaction_subsets), 4, msg=f"Cell {rk}")
            if rk[2] == 0:
                for expected_zero in ((0, 3), (2, 3), (0, 1, 3), (0, 2, 3), (1, 2, 3), (0, 1, 2, 3)):
                    self.assertIn(expected_zero, rep.zero_interaction_subsets)

        for pt in self.ood_cases:
            self.assertEqual(
                self.champion.compiled_raw_fn(*pt),
                self.champion.compiled_saturated_fn(*pt),
            )

    def test_09_schur_psd_vendi_diversity_14_ast_pool(self) -> None:
        self.assertGreaterEqual(len(self.pool), 12)
        self.assertEqual(len(self.pool), 14)
        vendi = m4d.compute_schur_psd_vendi_scores(self.pool)
        self.assertGreaterEqual(vendi.min_eigenvalue, -1e-12)
        self.assertAlmostEqual(vendi.trace_normalized, 1.0, places=9)
        self.assertGreaterEqual(vendi.vs_1, 4.0)
        self.assertGreaterEqual(vendi.vs_2, 3.2)
        self.assertGreaterEqual(vendi.vs_1, vendi.vs_2)

        clone_pool = [self.pool[0], self.pool[0], self.pool[0], self.pool[0]]
        vendi_clone = m4d.compute_schur_psd_vendi_scores(clone_pool)
        self.assertAlmostEqual(vendi_clone.vs_1, 1.0, places=7)
        self.assertAlmostEqual(vendi_clone.vs_2, 1.0, places=7)

    def test_10_pure_ast_co_names_empty_and_6ring_supermodular_gate(self) -> None:
        self.assertEqual(self.champion.raw_code_co_names, ())
        self.assertEqual(self.champion.saturated_code_co_names, ())
        for cand in self.pool:
            self.assertEqual(cand.co_names, (), msg=f"Non-empty co_names in {cand.variant_id}")
            for node in ast.walk(cand.func_def):
                self.assertNotIsInstance(node, ast.Call)

        gate = m4d.coldchain_mobius4d_6ring_gate(self.champion, pool=self.pool, pbt_trials=1500)
        self.assertTrue(gate.passed)
        self.assertEqual(gate.gate_score_bps, 100000)
        self.assertTrue(all(gate.ring_flags.values()))

        all_masks = list(m4d.itertools.product([False, True], repeat=6))
        for mask_a in all_masks:
            for mask_b in all_masks:
                union_ab = tuple(a or b for a, b in zip(mask_a, mask_b))
                inter_ab = tuple(a and b for a, b in zip(mask_a, mask_b))
                lhs = m4d.supermodular_6ring_score_bps(union_ab) + m4d.supermodular_6ring_score_bps(inter_ab)  # type: ignore[arg-type]
                rhs = m4d.supermodular_6ring_score_bps(mask_a) + m4d.supermodular_6ring_score_bps(mask_b)  # type: ignore[arg-type]
                self.assertGreaterEqual(lhs, rhs)

    def test_11_asgi_lifespan_health_and_quote_endpoint(self) -> None:
        app = m4d.AlpessColdChainMobius4DASGIApp(self.champion)

        async def _check_lifespan() -> List[str]:
            msgs = [{"type": "lifespan.startup"}, {"type": "lifespan.shutdown"}]
            idx = 0
            sent_types: List[str] = []

            async def receive():
                nonlocal idx
                m = msgs[idx]
                idx += 1
                return m

            async def send(ev):
                sent_types.append(ev["type"])

            await app({"type": "lifespan"}, receive, send)
            return sent_types

        self.assertEqual(
            asyncio.run(_check_lifespan()),
            ["lifespan.startup.complete", "lifespan.shutdown.complete"],
        )

        st_h, body_h = m4d.invoke_asgi_json(app, "GET", "/healthz")
        self.assertEqual(st_h, 200)
        self.assertTrue(body_h["ok"])

        st_404, _ = m4d.invoke_asgi_json(app, "GET", "/v1/unknown")
        self.assertEqual(st_404, 404)

        st_405, _ = m4d.invoke_asgi_json(app, "GET", app.QUOTE_PATH)
        self.assertEqual(st_405, 405)

        st_q, body_q = m4d.invoke_asgi_json(
            app,
            "POST",
            app.QUOTE_PATH,
            {"d_km": 95, "agirlik_kg": 300, "k_cas": 3, "temps_c": [4.0, 5.0, 6.0]},
        )
        self.assertEqual(st_q, 200)
        self.assertTrue(body_q["ok"])
        self.assertEqual(body_q["decision_code"], "QUOTE_APPROVED")
        self.assertTrue(body_q["gdp_2_to_8c_compliant"])
        self.assertEqual(
            body_q["tariff_cents"],
            m4d.oracle_coldchain_tariff_4d_cents(95, 300, 3, body_q["mkt_dc"]),
        )

    def test_12_asgi_consolidate_veron_savings_and_idempotent_replay(self) -> None:
        app = m4d.AlpessColdChainMobius4DASGIApp(self.champion)
        payload = {
            "idempotency_key": "IDEM-ALPESS-20261129-A1",
            "d_km": 110,
            "shipments": [
                {"shipment_id": "S1", "agirlik_kg": 140, "mkt_dc": 55},
                {"shipment_id": "S2", "agirlik_kg": 160, "mkt_dc": 62},
                {"shipment_id": "S3", "agirlik_kg": 200, "mkt_dc": 58},
            ],
        }
        st1, b1 = m4d.invoke_asgi_json(app, "POST", app.CONSOLIDATE_PATH, payload)
        self.assertEqual(st1, 200)
        self.assertTrue(b1["ok"])
        self.assertFalse(b1["idempotent_replay"])
        self.assertGreater(b1["net_veron_savings_cents"], 0)

        header_only_payload = {k: v for k, v in payload.items() if k != "idempotency_key"}
        st2, b2 = m4d.invoke_asgi_json(
            app,
            "POST",
            app.CONSOLIDATE_PATH,
            header_only_payload,
            headers={"Idempotency-Key": "IDEM-ALPESS-20261129-A1"},
        )
        self.assertEqual(st2, 200)
        self.assertTrue(b2["ok"])
        self.assertTrue(b2["idempotent_replay"])
        self.assertEqual(b2["consolidated_tariff_cents"], b1["consolidated_tariff_cents"])
        self.assertEqual(b2["request_sha256"], b1["request_sha256"])

    def test_13_trt_60864e0d_post_lock_sha256_mismatch_rejection(self) -> None:
        app = m4d.AlpessColdChainMobius4DASGIApp(self.champion)
        base_payload = {
            "idempotency_key": "TRT-60864E0D-KEY-001",
            "d_km": 85,
            "shipments": [
                {"shipment_id": "LOT-1", "agirlik_kg": 100, "temps_c": [3.0, 5.0]},
                {"shipment_id": "LOT-2", "agirlik_kg": 150, "temps_c": [4.0, 6.0]},
                {"shipment_id": "LOT-3", "agirlik_kg": 120, "temps_c": [3.5, 5.5]},
            ],
        }
        st_ok, b_ok = m4d.invoke_asgi_json(app, "POST", app.CONSOLIDATE_PATH, base_payload)
        self.assertEqual(st_ok, 200)
        self.assertTrue(b_ok["ok"])

        mutated_weight = copy.deepcopy(base_payload)
        mutated_weight["shipments"][1]["agirlik_kg"] = 151
        st_err1, b_err1 = m4d.invoke_asgi_json(app, "POST", app.CONSOLIDATE_PATH, mutated_weight)
        self.assertEqual(st_err1, 409)
        self.assertEqual(
            b_err1,
            {"ok": False, "decision_code": "REJECT_IDEMPOTENCY_PAYLOAD_SHA256_MISMATCH"},
        )

        mutated_temp = copy.deepcopy(base_payload)
        mutated_temp["shipments"][0]["temps_c"] = [3.0, 9.5]
        st_err2, b_err2 = m4d.invoke_asgi_json(app, "POST", app.CONSOLIDATE_PATH, mutated_temp)
        self.assertEqual(st_err2, 409)
        self.assertEqual(
            b_err2,
            {"ok": False, "decision_code": "REJECT_IDEMPOTENCY_PAYLOAD_SHA256_MISMATCH"},
        )

        st_rep, b_rep = m4d.invoke_asgi_json(app, "POST", app.CONSOLIDATE_PATH, base_payload)
        self.assertEqual(st_rep, 200)
        self.assertTrue(b_rep["idempotent_replay"])
        self.assertEqual(b_rep["consolidated_tariff_cents"], b_ok["consolidated_tariff_cents"])

    def test_14_trt_60864e0d_concurrent_async_race_serialization(self) -> None:
        app = m4d.AlpessColdChainMobius4DASGIApp(self.champion)
        clean_payload = {
            "idempotency_key": "TRT-60864E0D-RACE-LOCK",
            "d_km": 140,
            "shipments": [
                {"shipment_id": "R1", "agirlik_kg": 220, "mkt_dc": 64},
                {"shipment_id": "R2", "agirlik_kg": 180, "mkt_dc": 70},
                {"shipment_id": "R3", "agirlik_kg": 250, "mkt_dc": 66},
            ],
        }
        tampered_payload = copy.deepcopy(clean_payload)
        tampered_payload["d_km"] = 210

        async def _race() -> List[dict]:
            first_res = await app.consolidate_async(clean_payload)
            coros = [
                app.consolidate_async(copy.deepcopy(clean_payload) if i % 2 == 0 else copy.deepcopy(tampered_payload))
                for i in range(11)
            ]
            rest = await asyncio.gather(*coros)
            return [first_res] + list(rest)

        outcomes = asyncio.run(_race())
        committed = [r for r in outcomes if r.get("ok") and not r.get("idempotent_replay")]
        replays = [r for r in outcomes if r.get("ok") and r.get("idempotent_replay")]
        rejects = [
            r
            for r in outcomes
            if r == {"ok": False, "decision_code": "REJECT_IDEMPOTENCY_PAYLOAD_SHA256_MISMATCH"}
        ]
        self.assertEqual(len(committed), 1)
        self.assertEqual(len(replays), 6)
        self.assertEqual(len(rejects), 5)


if __name__ == "__main__":
    unittest.main(verbosity=2)
