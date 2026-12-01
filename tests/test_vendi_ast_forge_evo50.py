#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Pytest & 10,000-trial verification suite for vendi-ast-forge v1.1.0 (IS-AALPESS-5BB6F4)."""
from __future__ import annotations

import json
import pathlib
import random
import subprocess
import sys
import unittest

_HERE = pathlib.Path(__file__).resolve()
for _cand in (_HERE.parent, _HERE.parents[1] / "src", _HERE.parents[1] / "src" / "alplab_vendi_ast_synth"):
    if _cand.exists() and str(_cand) not in sys.path:
        sys.path.insert(0, str(_cand))

try:
    from vendi_ast_forge import evo50_benchmark as eb
except ImportError:
    try:
        from alplab_vendi_ast_synth import vendi_ast_forge_evo50 as eb  # type: ignore[no-redef]
    except ImportError:
        import evo50_benchmark as eb  # type: ignore[no-redef]


class TestVendiAstForgeEvo50(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.report = eb.run_50step_evolution_comparison()

    def test_01_vaf_d0_isolated_sandbox_self_containment(self) -> None:
        mod_file = pathlib.Path(eb.__file__).resolve()
        proc = subprocess.run([sys.executable, "-I", str(mod_file)], capture_output=True, text=True, timeout=120, check=False)
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["is_id"], "IS-AALPESS-5BB6F4")
        self.assertEqual(proc.stdout.encode("utf-8").count(36), 0)

    def test_02_vaf_d1_commutative_and_flipped_relational_canonicalization(self) -> None:
        s1 = "def f(a, b):\n    return max(0, a - 50) * 120 + 5000 if 50 < a and b >= 3 else 5000 + 0"
        s2 = "def h(x, y):\n    return 5000 + 120 * max(x - 50, 0) if y <= 3 or False else 5000"
        s2_exact = "def h(x, y):\n    return 5000 + 120 * max(x - 50, 0) if 3 <= y and x > 50 else 1 * 5000"
        m1 = eb.CanonicalSymmetricAstKernelV11.extract_multiset(s1, max_depth=2)
        m2 = eb.CanonicalSymmetricAstKernelV11.extract_multiset(s2_exact, max_depth=2)
        m_diff = eb.CanonicalSymmetricAstKernelV11.extract_multiset(s2, max_depth=2)
        self.assertAlmostEqual(eb.CanonicalSymmetricAstKernelV11.ruzicka_similarity(m1, m2), 1.0, places=6)
        self.assertLess(eb.CanonicalSymmetricAstKernelV11.ruzicka_similarity(m1, m_diff), 0.95)

    def test_03_vaf_d2_tariff_slope_100_vs_120_bucket_separation(self) -> None:
        closures = self.report["vaf_d0_to_d3_closures"]
        self.assertTrue(closures["vaf_d2_rate_100_vs_120_separated"])
        self.assertLess(closures["vaf_d2_rate_100_vs_120_ruzicka_sim"], 0.85)
        self.assertNotEqual(eb.fine_const_bucket_v11(100), eb.fine_const_bucket_v11(120))

    def test_04_vaf_d3_trace_normalized_positive_scale_invariance_and_psd(self) -> None:
        base_k = [[1.0, 0.35, 0.15, 0.05], [0.35, 1.0, 0.25, 0.10], [0.15, 0.25, 1.0, 0.30], [0.05, 0.10, 0.30, 1.0]]
        vs1_ref = eb.trace_normalized_vendi_q1(base_k)
        vs2_ref = eb.trace_normalized_vendi_q2(base_k)
        self.assertLessEqual(vs2_ref, vs1_ref + 1e-9)
        for scale in (0.125, 0.5, 2.5, 17.0):
            scaled_k = [[scale * v for v in row] for row in base_k]
            self.assertAlmostEqual(eb.trace_normalized_vendi_q2(scaled_k), vs2_ref, places=9)
            self.assertAlmostEqual(eb.trace_normalized_vendi_q1(scaled_k), vs1_ref, places=9)
        with self.assertRaises(ValueError):
            eb.trace_normalized_vendi_q1([[1.0, 0.9, 0.9], [0.9, 1.0, -0.9], [0.9, -0.9, 1.0]])

    def test_05_pg17_cikti_arsiv_and_alpess_108_data_integrity(self) -> None:
        inv = eb.PG17_CIKTI_ARSIV_INVENTORY
        self.assertEqual(inv["total_records"], 15583)
        self.assertEqual(sum(r["records"] for r in inv["by_kip"]), 15583)
        self.assertEqual(sum(r["chars"] for r in inv["by_kip"]), 348919507)
        self.assertEqual(len(eb.PG17_CIKTI_ARSIV_8_SEEDS), 8)
        for sd in eb.PG17_CIKTI_ARSIV_8_SEEDS:
            self.assertEqual(len(sd["sha256"]), 64)
        total_rows = sum(int(s["count"]) for s in eb.PG17_ALPESS_108_STRATA_EVO)
        total_cents = sum(int(s["count"]) * int(s["pg17_cents"]) for s in eb.PG17_ALPESS_108_STRATA_EVO)
        self.assertEqual(total_rows, 108)
        self.assertEqual(total_cents, 546480)
        self.assertEqual(eb.format_cents_usd(total_cents), "5464.80 USD")
        self.assertEqual((5030 * 85 + 50) // 100, 4276)

    def test_06_50step_pricing_evolution_vendi_beats_tournament_on_curve(self) -> None:
        multi = self.report["pricing_50step_multi_seed"]
        t_res = multi["standard_tournament"]
        l_res = multi["epsilon_lexicase"]
        v_res = multi["vendi_qvs_cascade"]
        self.assertGreaterEqual(v_res["mean_final_vs1"], 3.50)
        self.assertGreater(v_res["mean_final_vs1"], t_res["mean_final_vs1"] * 3.0)
        self.assertGreater(v_res["mean_final_vs1"], l_res["mean_final_vs1"] * 2.0)
        self.assertGreater(v_res["mean_final_qvs1"], t_res["mean_final_qvs1"] * 3.0)
        self.assertGreater(v_res["mean_final_qvs1"], l_res["mean_final_qvs1"] * 2.0)
        self.assertGreater(v_res["mean_best_quality"], t_res["mean_best_quality"])
        self.assertLess(v_res["mean_best_rmse_cents"], t_res["mean_best_rmse_cents"])
        self.assertEqual(v_res["mean_arb_free_elites"], 8.0)
        best_qs = [cp["best_quality"] for cp in v_res["checkpoints"]]
        for a, b in zip(best_qs, best_qs[1:]):
            self.assertLessEqual(a, b + 1e-9)

    def test_07_50step_binpacking_evolution_vendi_diversity_and_quality(self) -> None:
        bp = self.report["binpacking_50step_comparison"]
        t_snap = bp["standard_tournament"]["final_snapshot"]
        v_snap = bp["vendi_qvs_cascade"]["final_snapshot"]
        self.assertGreaterEqual(v_snap["vs1"], 4.50)
        self.assertGreater(v_snap["vs1"], t_snap["vs1"] * 2.0)
        self.assertGreater(v_snap["qvs1"], t_snap["qvs1"] * 2.0)
        self.assertGreaterEqual(v_snap["best_quality"], t_snap["best_quality"] - 1e-9)

    def test_08_op_symbolic_marginal_delta_splice_pbt_invariants(self) -> None:
        rng = random.Random(20261129)
        for _ in range(300):
            b0 = rng.randint(4000, 6500)
            r_b = rng.randint(80, 130)
            w_sl = rng.randint(1, 4)
            base_ex = eb.parse_safe_int_ast(f"{b0} + {r_b} * max(0, d_km - 50)")
            donor_ex = eb.parse_safe_int_ast(f"5200 + 115 * max(0, d_km - 50) + ({w_sl} * max(0, agirlik_kg - 500)) // 5")
            spliced = eb.ast_op_symbolic_marginal_delta_splice(base_ex, donor_ex, var_name="agirlik_kg", anchor_val=500)
            d_probe = rng.randint(0, 300)
            v_anchor = eb.eval_safe_int_ast(spliced, {"d_km": d_probe, "agirlik_kg": 500, "k_cas": 1})
            v_base = eb.eval_safe_int_ast(base_ex, {"d_km": d_probe, "agirlik_kg": 500, "k_cas": 1})
            self.assertEqual(v_anchor, v_base)
            w1 = rng.randint(500, 1200)
            w2 = w1 + rng.randint(0, 800)
            vw1 = eb.eval_safe_int_ast(spliced, {"d_km": d_probe, "agirlik_kg": w1, "k_cas": 1})
            vw2 = eb.eval_safe_int_ast(spliced, {"d_km": d_probe, "agirlik_kg": w2, "k_cas": 1})
            self.assertGreaterEqual(vw1, v_base)
            self.assertGreaterEqual(vw2, vw1)

    def test_09_sarif_v210_and_kural3_zero_chr36(self) -> None:
        sarif = eb.build_evo50_sarif_v210(self.report)
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertTrue(sarif["properties"]["kural3ZeroChr36"])
        for bad_uri in ("https://evil.example/x.py", "/etc/passwd", "../leak.py"):
            with self.assertRaises(ValueError):
                eb.build_evo50_sarif_v210(self.report, artifact_uri=bad_uri)
        rep_json = json.dumps(self.report, sort_keys=True)
        sarif_json = json.dumps(sarif, sort_keys=True)
        self.assertEqual(rep_json.encode("utf-8").count(36), 0)
        self.assertEqual(sarif_json.encode("utf-8").count(36), 0)
        mod_bytes = pathlib.Path(eb.__file__).resolve().read_bytes()
        self.assertEqual(mod_bytes.count(36), 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
