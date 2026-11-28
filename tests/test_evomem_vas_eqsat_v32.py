#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (github.com/alpalbayrak91-boop)
# SPDX-License-Identifier: MIT
"""Unit, adversarial Sybil/DoS regression, and SARIF v2.1.0 test suite for alplab-vendi-ast-synth v3.2.0."""
from __future__ import annotations

import json
import math
import pathlib
import random
import sys
import unittest

_ROOT = pathlib.Path(__file__).resolve().parents[1]
_SRC = _ROOT / "src"
if str(_SRC) not in sys.path:
    sys.path.insert(0, str(_SRC))

from alplab_vendi_ast_synth._evomem_vas_core_v32 import (
    ExactRatEqSatSplicerV32,
    compile_pure_veron_fn_v32,
    konu4_evomem_vas_exactrat_v32_gate_bps,
)
from alplab_vendi_ast_synth.evomem_vas_eqsat_v32 import (
    compute_leave_one_out_vas_v32,
    evaluate_evomem_vas_dag_request,
    export_evomem_vas_sarif_v210,
    handle_evomem_vas_http,
    run_full_v32_verification,
    verify_five_v31_defect_closures,
)
from alplab_vendi_ast_synth import bh_dago_gigaevo_ast_dag as _v30


class TestEvoMemVasEqSatV32(unittest.TestCase):
    def test_01_strict_int_gate_blocks_nan_float_bool_str(self) -> None:
        for bad in (None, True, False, 1.0, 5668.4, float("nan"), float("inf"), "1", [1], (1,)):
            self.assertEqual(konu4_evomem_vas_exactrat_v32_gate_bps(bad, 1, 5668, 430, 9327), -30000)
            self.assertEqual(konu4_evomem_vas_exactrat_v32_gate_bps(1, 1, bad, 430, 9327), -30000)
        self.assertEqual(konu4_evomem_vas_exactrat_v32_gate_bps(1, 1, 3000, 150, 9200), 4200)
        self.assertEqual(konu4_evomem_vas_exactrat_v32_gate_bps(1, 1, 10000, 3000, 10000), 8998)
        self.assertEqual(konu4_evomem_vas_exactrat_v32_gate_bps(1, 1, 5668, 430, 9327), 4716)

    def test_02_exactrat_eqsat_and_dag_hashconsing(self) -> None:
        self.assertEqual(ExactRatEqSatSplicerV32.eclass_hash("(x / 3.0) * 30.0"), ExactRatEqSatSplicerV32.eclass_hash("10 * x"))
        self.assertEqual(ExactRatEqSatSplicerV32.eclass_hash("((x / 7.0) * 7.0) - x"), ExactRatEqSatSplicerV32.eclass_hash("0"))
        self.assertEqual(ExactRatEqSatSplicerV32.eclass_hash("(0.1 * x + 0.2 * x) - 0.3 * x"), ExactRatEqSatSplicerV32.eclass_hash("0"))
        dag20 = ["def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):", "    x0 = math.sin(d_km)"]
        for k in range(1, 21):
            dag20.append(f"    x{k} = math.hypot(x{k-1}, x{k-1} + 0.5)")
        dag20.append("    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + x20))")
        eg, _ = ExactRatEqSatSplicerV32.build_egraph_root("\n".join(dag20))
        self.assertLessEqual(len(eg.nodes), 70)

    def test_03_evaluator_blocks_complex_and_chained_pow_bomb(self) -> None:
        cx = (
            "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
            "    z = (-4.0) ** 0.5\n"
            "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + abs(z)))\n"
        )
        pw = (
            "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
            "    a0 = int(10 ** 16)\n"
            "    a1 = a0 ** 16\n"
            "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd))\n"
        )
        fn_cx = compile_pure_veron_fn_v32(cx)
        fn_pw = compile_pure_veron_fn_v32(pw)
        self.assertIsNotNone(fn_cx)
        self.assertIsNotNone(fn_pw)
        with self.assertRaises(ValueError):
            assert fn_cx is not None
            fn_cx(50.0, 0.5, 0.5, 0.2, 40.0, 80.0)
        with self.assertRaises(ValueError):
            assert fn_pw is not None
            fn_pw(50.0, 0.5, 0.5, 0.2, 40.0, 80.0)

    def test_04_vas_sybil_subpopulation_and_sarif_v210(self) -> None:
        rng = random.Random(2026)
        fams = ["cliff51_tanh", "crunch_poly", "coldtail_root", "rational_pade", "log_barrier", "piecewise_hinge", "backhaul_inv"]
        srcs = [_v30.sample_initial_ast_proposal(rng, f)[0] for f in fams]
        syb_cands = [{"candidate_id": f"dup_{i}", "code": srcs[0], "regime_tag": "cliff51_tanh"} for i in range(3)] + [
            {"candidate_id": f"sp_{i}", "code": srcs[i + 1], "regime_tag": fams[i + 1]} for i in range(6)
        ]
        st, hdr, raw = handle_evomem_vas_http(
            "POST",
            "/v1/synth/evomem-vas-dag?format=sarif",
            {"Content-Type": "application/json"},
            json.dumps({"candidates": syb_cands, "artifact_uri": "src/evomem_vas_dag.py"}).encode("utf-8"),
        )
        self.assertEqual(st, 422)
        self.assertIn("application/sarif+json", hdr["Content-Type"])
        doc = json.loads(raw.decode("utf-8"))
        self.assertEqual(doc["version"], "2.1.0")
        self.assertEqual(raw.count(36), 0)

    def test_05_full_v32_suite(self) -> None:
        rep = run_full_v32_verification(pbt_trials=2500, num_seeds=2, seed=20261126)
        self.assertEqual(rep["kural3_chr36_count"], 0)
        self.assertGreaterEqual(rep["live_gate_score_bps"], 4200)
        self.assertEqual(rep["sybil_collapse_gate_score_bps"], -26000)


if __name__ == "__main__":
    unittest.main()
