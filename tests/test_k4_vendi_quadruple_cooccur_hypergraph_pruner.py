# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit, AST-purity, PBT, and manifest-sync tests for KONU-4 Quadruple-Cooccur Vendi Pruner."""

from __future__ import annotations

import ast
import dis
import inspect
from pathlib import Path
import random
import re
import unittest

from alplab_vendi_ast_synth.vendi_quadruple_cooccur_hypergraph_pruner import (
    compute_quadruple_incidence_duality,
    k4_quadruple_cooccur_vendi_gate_bps,
    run_quadruple_cooccur_benchmark,
)

REPO_ROOT = Path(__file__).resolve().parents[1]


def _lean_ref_gate(v1: int, v2: int, hp: int, qd: int, cd: int) -> int:
    if v1 < 3200 or v1 > 12000:
        return 0
    if v2 < 2800 or v2 > 12000:
        return 0
    if hp < 7500 or hp > 10000:
        return 0
    if qd < 3000 or qd > 10000:
        return 0
    if cd < 2000 or cd > 10000:
        return 0
    return (
        (13000 + (2000 if 4200 <= v1 else 0))
        + (12000 + (2000 if 4000 <= v2 else 0))
        + (12000 + (2000 if 9000 <= hp else 0))
        + (12000 + (2000 if 5000 <= qd else 0))
        + (11000 + (2000 if 3500 <= cd else 0))
        + (1000 if (4000 <= v2 and 9000 <= hp and 5000 <= qd) else 0)
    )


class TestQuadrupleCooccurVendiPruner(unittest.TestCase):
    def test_gate_pure_ast_and_zero_co_names(self) -> None:
        self.assertEqual(k4_quadruple_cooccur_vendi_gate_bps.__code__.co_names, ())
        src = inspect.getsource(k4_quadruple_cooccur_vendi_gate_bps)
        tree = ast.parse(src)
        forbidden = (
            ast.Call,
            ast.Attribute,
            ast.Subscript,
            ast.For,
            ast.While,
            ast.ListComp,
            ast.SetComp,
            ast.DictComp,
            ast.GeneratorExp,
        )
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, forbidden)
        opnames = {ins.opname for ins in dis.get_instructions(k4_quadruple_cooccur_vendi_gate_bps)}
        for bad_op in ("CALL", "LOAD_GLOBAL", "LOAD_ATTR", "BINARY_SUBSCR"):
            self.assertNotIn(bad_op, opnames)

    def test_gate_bool_rejection_and_5000_pbt_lean_parity(self) -> None:
        self.assertEqual(k4_quadruple_cooccur_vendi_gate_bps(True, 4500, 9500, 6000, 3000), 0)
        self.assertEqual(k4_quadruple_cooccur_vendi_gate_bps(4500, False, 9500, 6000, 3000), 0)
        self.assertEqual(k4_quadruple_cooccur_vendi_gate_bps(4826, 4655, 9835, 6835, 3226), 69000)
        rng = random.Random(20261201)
        for _ in range(5000):
            v1 = rng.randint(0, 14000)
            v2 = rng.randint(0, 14000)
            hp = rng.randint(0, 11000)
            qd = rng.randint(0, 11000)
            cd = rng.randint(0, 11000)
            got = k4_quadruple_cooccur_vendi_gate_bps(v1, v2, hp, qd, cd)
            exp = _lean_ref_gate(v1, v2, hp, qd, cd)
            self.assertEqual(got, exp)
            if got > 0:
                self.assertGreaterEqual(got, 60000)
                self.assertLessEqual(got, 71000)

    def test_quadruple_incidence_duality_random_hypergraphs(self) -> None:
        rng = random.Random(90421)
        vocab = [f"h{i}" for i in range(9)]
        for _ in range(100):
            hub_sets = [
                set(rng.sample(vocab, k=rng.randint(0, 5))) for _ in range(12)
            ]
            qv, qe = compute_quadruple_incidence_duality(hub_sets)
            self.assertEqual(qv, qe)

    def test_8task_multihub_benchmark_beats_cost_and_levi1(self) -> None:
        res = run_quadruple_cooccur_benchmark(beam_size=5)
        self.assertTrue(res["all_duality_exact"])
        self.assertTrue(res["all_tasks_pass_gate"])
        self.assertGreaterEqual(float(res["mean_quad_vs1"]), 4.5)
        self.assertGreater(float(res["mean_quad_vs1"]), float(res["mean_levi1_vs1"]))
        self.assertGreater(float(res["mean_quad_vs2"]), float(res["mean_levi1_vs2"]))
        self.assertGreater(
            float(res["mean_quad_hub_pair_cov"]),
            float(res["mean_levi1_hub_pair_cov"]),
        )
        self.assertLess(
            float(res["mean_quad_beam_quad_qe"]),
            float(res["mean_levi1_beam_quad_qe"]),
        )
        self.assertLess(
            float(res["mean_quad_beam_quad_qe"]),
            float(res["mean_cost_only_beam_quad_qe"]),
        )
        self.assertEqual(int(res["min_gate_bps"]), 69000)

    def test_lean_soundness_manifest_and_zero_chr36(self) -> None:
        lean_vendi = REPO_ROOT / "formal" / "Konu4QuadrupleCooccurVendiSoundness.lean"
        lean_e21 = REPO_ROOT / "formal" / "Erdos21V19N4NineElimination.lean"
        for p in (lean_vendi, lean_e21):
            self.assertTrue(p.is_file(), f"Missing {p}")
            raw = p.read_bytes()
            self.assertEqual(raw.count(36), 0, f"ASCII-36 found in {p}")
            txt = raw.decode("utf-8")
            self.assertNotIn("sorry", txt)
            self.assertNotIn("native_decide", txt)
            self.assertNotIn("by decide", txt)
        vtxt = lean_vendi.read_text(encoding="utf-8")
        pub_thms = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", vtxt, flags=re.M)
        ax_prints = re.findall(r"^#print\s+axioms\s+([A-Za-z0-9_']+)", vtxt, flags=re.M)
        self.assertEqual(len(pub_thms), 14)
        self.assertEqual(pub_thms, ax_prints)


if __name__ == "__main__":
    unittest.main()
