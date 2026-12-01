# SPDX-License-Identifier: MIT
"""Unit & property-based test suite for Monge-WQS-MultiCover-Flow v3.1 + KONU-4 AST-Vendi Showcase."""

from __future__ import annotations

import importlib.util
import itertools
import pathlib
import random
import sys
import unittest


def _load_v31_module():
    try:
        from tools import konu12_monge_wqs_circular_arc_parametric_flow_v31 as mod
        return mod
    except ImportError:
        pass
    try:
        from alplab_vendi_ast_synth import monge_wqs_circular_arc_parametric_flow_v31 as mod
        return mod
    except ImportError:
        pass
    here = pathlib.Path(__file__).resolve().parent
    for candidate in (
        here / "monge_wqs_circular_arc_parametric_flow_v31.py",
        here.parent / "tools" / "konu12_monge_wqs_circular_arc_parametric_flow_v31.py",
        here.parent / "src" / "alplab_vendi_ast_synth" / "monge_wqs_circular_arc_parametric_flow_v31.py",
    ):
        if candidate.exists():
            spec = importlib.util.spec_from_file_location("monge_wqs_v31_dyn", candidate)
            assert spec is not None and spec.loader is not None
            mod = importlib.util.module_from_spec(spec)
            sys.modules["monge_wqs_v31_dyn"] = mod
            spec.loader.exec_module(mod)
            return mod
    raise ImportError("Could not locate monge_wqs_circular_arc_parametric_flow_v31.py")


v31 = _load_v31_module()


class HostileSpoofInt(int):
    """Hostile int subclass that raises if ANY comparison, equality, arithmetic, or bool dunder runs."""

    def __eq__(self, other: object) -> bool:
        raise RuntimeError("Hostile __eq__ invoked")

    def __ne__(self, other: object) -> bool:
        raise RuntimeError("Hostile __ne__ invoked")

    def __lt__(self, other: object) -> bool:
        raise RuntimeError("Hostile __lt__ invoked")

    def __le__(self, other: object) -> bool:
        raise RuntimeError("Hostile __le__ invoked")

    def __gt__(self, other: object) -> bool:
        raise RuntimeError("Hostile __gt__ invoked")

    def __ge__(self, other: object) -> bool:
        raise RuntimeError("Hostile __ge__ invoked")

    def __add__(self, other: object) -> int:
        raise RuntimeError("Hostile __add__ invoked")

    def __sub__(self, other: object) -> int:
        raise RuntimeError("Hostile __sub__ invoked")

    def __hash__(self, /) -> int:
        raise RuntimeError("Hostile __hash__ invoked")


class TestMongeWqsCircularArcParametricFlowV31(unittest.TestCase):
    def test_01_single_pass_parametric_curve_brute_force_parity(self) -> None:
        rng = random.Random(2026112901)
        for _ in range(60):
            n = rng.randint(4, 8)
            arcs = []
            for idx in range(rng.randint(2, 8)):
                l_pt = rng.randint(1, n)
                r_pt = rng.randint(l_pt, n)
                c_req = rng.randint(1, r_pt - l_pt + 1)
                marg = tuple(sorted((rng.randint(0, 14) for _ in range(c_req)), reverse=True))
                arcs.append(v31.CircularMultiCoverArc(l_pt, r_pt, marg, idx))
            res = v31.solve_concave_multicover_parametric_curve_v31(arcs, n)
            self.assertTrue(res["zero_duality_gap_all"])
            self.assertTrue(res["binary_exact_k_all"])
            self.assertTrue(res["is_discrete_concave_curve"])
            for k in range(n + 1):
                bf = max(
                    v31.evaluate_circular_multicover(arcs, n, comb)
                    for comb in itertools.combinations(range(1, n + 1), k)
                )
                self.assertEqual(res["f_curve"][k], bf)
                self.assertEqual(res["dual_curve"][k], bf)
                self.assertEqual(len(res["witnesses"][k]), k)

    def test_02_single_pass_high_c_max_scaling_and_scratch_parity(self) -> None:
        rng = random.Random(2026112902)
        n = 35
        arcs = [
            v31.CircularMultiCoverArc.linear_capped(
                a := rng.randint(1, n),
                rng.randint(a, n),
                rng.randint(1, 40),
                rng.randint(1, min(18, n - a + 1)),
                idx,
            )
            for idx in range(70)
        ]
        sp = v31.solve_concave_multicover_parametric_curve_v31(arcs, n)
        self.assertTrue(sp["zero_duality_gap_all"])
        self.assertTrue(sp["binary_exact_k_all"])
        self.assertTrue(sp["is_discrete_concave_curve"])
        self.assertEqual(sp["chord_arcs"], 70)
        for k in (0, 1, 7, 15, 24, 35):
            rk = v31.solve_circular_arc_exact_k_flow_v31(arcs, n, k)
            self.assertEqual(sp["f_curve"][k], rk["optimal_value"])

    def test_03_circular_arc_wrapping_fixed_k_exact_and_concave_curve(self) -> None:
        rng = random.Random(2026112903)
        for _ in range(60):
            n = rng.randint(3, 8)
            arcs = []
            for idx in range(rng.randint(2, 9)):
                l_pt = rng.randint(1, n)
                r_pt = rng.randint(1, n)
                alen = (r_pt - l_pt + 1) if l_pt <= r_pt else ((n - l_pt + 1) + r_pt)
                c_req = rng.randint(1, alen)
                marg = tuple(sorted((rng.randint(1, 12) for _ in range(c_req)), reverse=True))
                arcs.append(v31.CircularMultiCoverArc(l_pt, r_pt, marg, idx))
            res = v31.solve_circular_arc_curve_v31(arcs, n)
            self.assertTrue(res["zero_duality_gap_all"])
            self.assertTrue(res["binary_exact_k_all"])
            self.assertTrue(res["is_discrete_concave_curve"])
            for k in range(n + 1):
                bf = max(
                    v31.evaluate_circular_multicover(arcs, n, comb)
                    for comb in itertools.combinations(range(1, n + 1), k)
                )
                self.assertEqual(res["f_curve"][k], bf)

    def test_04_four_regime_circular_arc_tu_classifier(self) -> None:
        lin_arcs = [v31.CircularMultiCoverArc.linear_capped(1, 3, 5, 2, 0)]
        c1 = v31.classify_circular_arc_multicover_instance(lin_arcs, 4)
        self.assertEqual(c1["regime"], "LINEAR_CONCAVE_GLOBAL_TU")
        self.assertTrue(c1["unfixed_k_lp_tu"])

        c3_arcs = [
            v31.CircularMultiCoverArc(1, 2, (4,), 0),
            v31.CircularMultiCoverArc(2, 3, (4,), 1),
            v31.CircularMultiCoverArc(3, 1, (4,), 2),
        ]
        c2 = v31.classify_circular_arc_multicover_instance(c3_arcs, 3)
        self.assertEqual(c2["regime"], "CIRCULAR_CONCAVE_SLICE_TU_FIXED_K_EXACT_UNFIXED_ODDHOLE_LP_GAP")
        self.assertTrue(c2["fixed_k_slice_tu"])
        self.assertFalse(c2["unfixed_k_lp_tu"])
        self.assertIsNotNone(c2["odd_hole_witness"])
        self.assertEqual(abs(c2["odd_hole_witness"]["determinant"]), 2)

        wrap_clean = [
            v31.CircularMultiCoverArc(4, 1, (5, 3), 0),
            v31.CircularMultiCoverArc(1, 2, (4,), 1),
        ]
        c3 = v31.classify_circular_arc_multicover_instance(wrap_clean, 4)
        self.assertEqual(c3["regime"], "CIRCULAR_CONCAVE_NO_ODDHOLE_TU")
        self.assertTrue(c3["unfixed_k_lp_tu"])

        thresh_arcs = [v31.CircularMultiCoverArc.threshold(3, 1, 10, 2, 0)]
        c4 = v31.classify_circular_arc_multicover_instance(thresh_arcs, 4)
        self.assertEqual(c4["regime"], "NONCONCAVE_CONVEX_JUMP_INT_AND_LP_GAP")
        self.assertFalse(c4["fixed_k_slice_tu"])

    def test_05_odd_hole_c2r1_universal_wqs_lp_gap_r1_to_r5(self) -> None:
        for r in (1, 2, 3, 4, 5):
            chk = v31.verify_odd_hole_continuous_lp_wqs_gap(r, w=5)
            self.assertTrue(chk["exact_match_lean_t15"])
            self.assertEqual(chk["gap_scaled2"], 5)

    def test_06_cyclic_alternating_equipartition_karamata_majorization(self) -> None:
        rng = random.Random(2026112906)
        n = 9
        all_arcs = [
            v31.CircularMultiCoverArc(l_pt, r_pt, (8, 5, 2), 0)
            for l_pt in range(1, n + 1)
            for r_pt in range(1, n + 1)
        ]
        for k in range(1, n):
            for _ in range(20):
                sx = rng.sample(range(1, n + 1), k - 1)
                sy = rng.sample(range(1, n + 1), k + 1)
                t1, t2 = v31.cyclic_alternating_equipartition(sx, sy, n)
                self.assertEqual(len(t1), k)
                self.assertEqual(len(t2), k)
                for arc in all_arcs:
                    pts = set(arc.covered_points(n))
                    hx = len(pts & set(sx))
                    hy = len(pts & set(sy))
                    h1 = len(pts & set(t1))
                    h2 = len(pts & set(t2))
                    self.assertEqual(h1 + h2, hx + hy)
                    self.assertLessEqual(abs(h1 - h2), 1)
                    self.assertLessEqual(arc.reward_at(hx) + arc.reward_at(hy), arc.reward_at(h1) + arc.reward_at(h2))

    def test_07_fail_closed_rejections_on_nonconcave_and_wrapping_in_linear_solver(self) -> None:
        with self.assertRaises(ValueError):
            v31.solve_concave_multicover_parametric_curve_v31(
                [v31.CircularMultiCoverArc.wrapping_capped(4, 1, 5, 1, 0)], 4
            )
        with self.assertRaises(ValueError):
            v31.solve_circular_arc_exact_k_flow_v31(
                [v31.CircularMultiCoverArc.threshold(4, 1, 10, 2, 0)], 4, 1
            )

    def test_08_konu4_ast_synthesis_and_vendi_diversity_target(self) -> None:
        ring_arcs = [
            v31.CircularMultiCoverArc.wrapping_capped(10, 3, 18, 3, 0),
            v31.CircularMultiCoverArc.linear_capped(2, 6, 14, 2, 1),
            v31.CircularMultiCoverArc.linear_capped(5, 9, 16, 3, 2),
            v31.CircularMultiCoverArc.wrapping_capped(11, 2, 12, 2, 3),
            v31.CircularMultiCoverArc(7, 12, (15, 10, 5), 4),
        ]
        out = v31.synthesize_circular_multicover_ast_family(ring_arcs, n=12, k=5)
        self.assertTrue(out["all_8_ast_programs_exact"])
        self.assertGreaterEqual(out["diverse_archive_vendi"]["vs_1"], 6.0)
        self.assertGreaterEqual(out["diverse_archive_vendi"]["vs_2"], 5.0)
        self.assertGreaterEqual(out["diverse_archive_vendi"]["qvs_2"], 5.0)
        self.assertAlmostEqual(out["tournament_clone_vendi"]["vs_1"], 1.0, places=5)
        self.assertAlmostEqual(out["tournament_clone_vendi"]["vs_2"], 1.0, places=5)

    def test_09_pure_ast_singleton_gate_zero_dunder_and_lean_parity(self) -> None:
        fn = v31.konu4_monge_wqs_circarc_v31_gate_bps
        self.assertEqual(fn.__code__.co_names, ())
        self.assertEqual(fn(60, 60, 60, 60, 60, 60), 6200)
        self.assertEqual(fn(80, 80, 80, 80, 80, 80), 32000)
        self.assertEqual(fn(100, 100, 100, 100, 100, 100), 67400)
        self.assertEqual(fn(59, 80, 80, 80, 80, 80), -28500)
        self.assertEqual(fn(0, 60, 60, 60, 60, 60), -28500)
        spoof = HostileSpoofInt(80)
        self.assertEqual(fn(spoof, 80, 80, 80, 80, 80), -34000)
        self.assertEqual(fn(True, 80, 80, 80, 80, 80), -34000)  # type: ignore[arg-type]
        self.assertEqual(fn(False, 80, 80, 80, 80, 80), -34000)  # type: ignore[arg-type]
        self.assertEqual(fn(80.0, 80, 80, 80, 80, 80), -34000)  # type: ignore[arg-type]
        self.assertEqual(fn(float("nan"), 80, 80, 80, 80, 80), -34000)  # type: ignore[arg-type]
        self.assertEqual(fn(None, 80, 80, 80, 80, 80), -34000)  # type: ignore[arg-type]
        self.assertEqual(fn(-1, 80, 80, 80, 80, 80), -34000)
        self.assertEqual(fn(101, 80, 80, 80, 80, 80), -34000)
        for base in (60, 73, 88, 99):
            step = fn(base + 1, 75, 80, 85, 90, 95) - fn(base, 75, 80, 85, 90, 95)
            self.assertGreaterEqual(step, 175)
            hess = (
                fn(base + 1, base + 1, 80, 85, 90, 95)
                - fn(base + 1, base, 80, 85, 90, 95)
                - fn(base, base + 1, 80, 85, 90, 95)
                + fn(base, base, 80, 85, 90, 95)
            )
            self.assertEqual(hess, 2)

    def test_10_comprehensive_benchmark_and_zero_chr36_hygiene(self) -> None:
        bench = v31.run_v31_comprehensive_benchmark()
        self.assertEqual(bench["linear_parametric_mismatches"], 0)
        self.assertEqual(bench["circular_arc_mismatches"], 0)
        self.assertEqual(bench["circular_arc_concavity_breaks"], 0)
        self.assertGreaterEqual(bench["gate_live_bps"], 65000)
        mod_file = pathlib.Path(v31.__file__).resolve()
        self.assertEqual(mod_file.read_bytes().count(b"\x24"), 0)
        this_file = pathlib.Path(__file__).resolve()
        self.assertEqual(this_file.read_bytes().count(b"\x24"), 0)


if __name__ == "__main__":
    unittest.main()
