# SPDX-License-Identifier: MIT
"""Independent unit test suite for Shifted-Cosine + Moving-Centroid k-DPP AST Operator.

KONU-4-ONCU-ARGE-VITRIN / KOMUTAN-DALGA-20261203-12-keremp309.
Validates shifted_cosine_sim, build_shifted_gram, beam_centroid_residuals,
select_shifted_centroid_kdpp, and run_comparative_benchmark.
"""

from __future__ import annotations

import math
import pathlib
import unittest
from collections import Counter
from typing import Dict, Mapping

from tools.eqsat_residual_kdpp_ast_operator import (
    BENCHMARK_TASKS,
    ast_to_str,
    jacobi_eigenvalues,
    vendi_score_vs1,
    wl2_histogram,
    wrap_context,
)
from tools.eqsat_shifted_centroid_kdpp_operator import (
    beam_centroid_residuals,
    build_shifted_gram,
    run_comparative_benchmark,
    select_shifted_centroid_kdpp,
    shifted_cosine_sim,
)


def _assert_sparse_vec_almost_equal(
    tc: unittest.TestCase,
    v1: Mapping[object, float],
    v2: Mapping[object, float],
    places: int = 9,
) -> None:
    keys = set(v1.keys()) | set(v2.keys())
    for key in keys:
        tc.assertAlmostEqual(float(v1.get(key, 0.0)), float(v2.get(key, 0.0)), places=places)


def _add_sparse(v: Mapping[object, float], delta: Mapping[object, float]) -> Dict[object, float]:
    out: Dict[object, float] = {k: float(val) for k, val in v.items()}
    for k, val in delta.items():
        nv = out.get(k, 0.0) + float(val)
        if abs(nv) <= 1e-15:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


class TestEqSatShiftedCentroidKdppOperator(unittest.TestCase):
    def test_shifted_cosine_bounds_and_antipodal(self) -> None:
        v = Counter({("L0", "add"): 3.0, ("L1", "mul(x,y)"): -4.0})
        neg_v = Counter({k: -val for k, val in v.items()})
        ortho = Counter({("L0", "add"): 4.0, ("L1", "mul(x,y)"): 3.0})
        v_zero = Counter()

        self.assertAlmostEqual(shifted_cosine_sim(v, neg_v), 0.0, places=9)
        self.assertAlmostEqual(shifted_cosine_sim(v, v), 1.0, places=9)
        self.assertAlmostEqual(shifted_cosine_sim(v, ortho), 0.5, places=9)

        s_zz = shifted_cosine_sim(v_zero, v_zero)
        s_zv = shifted_cosine_sim(v_zero, v)
        s_vz = shifted_cosine_sim(v, v_zero)
        self.assertAlmostEqual(s_zz, 1.0, places=9)
        self.assertAlmostEqual(s_zv, s_vz, places=9)
        self.assertGreaterEqual(s_zv, 0.0)
        self.assertLessEqual(s_zv, 1.0)
        self.assertTrue(math.isfinite(s_zv))

    def test_shifted_cosine_symmetry_and_scale_invariance(self) -> None:
        v1 = Counter({("L0", "add"): 1.5, ("L0", "sub"): -2.5, ("L1", "mul(a,b)"): 0.5})
        v2 = Counter({("L0", "add"): -0.5, ("L0", "mul"): 2.0, ("L1", "mul(a,b)"): 1.5})
        v2_scaled = Counter({k: 7.25 * val for k, val in v2.items()})

        s12 = shifted_cosine_sim(v1, v2)
        s21 = shifted_cosine_sim(v2, v1)
        s12_scaled = shifted_cosine_sim(v1, v2_scaled)
        self.assertAlmostEqual(s12, s21, places=12)
        self.assertAlmostEqual(s12, s12_scaled, places=12)
        self.assertGreaterEqual(s12, 0.0)
        self.assertLessEqual(s12, 1.0)

    def test_shifted_gram_psd_and_unit_trace(self) -> None:
        cands = [wrap_context(core, depth=6) for _, core, _ in BENCHMARK_TASKS[:8]]
        raw_vecs = [wl2_histogram(c) for c in cands]
        res_vecs = beam_centroid_residuals(raw_vecs)
        K = build_shifted_gram(res_vecs)
        n = len(res_vecs)
        self.assertEqual(len(K), n)
        trace = 0.0
        for i in range(n):
            self.assertEqual(len(K[i]), n)
            self.assertAlmostEqual(K[i][i], 1.0, places=9)
            trace += K[i][i]
            for j in range(n):
                self.assertAlmostEqual(K[i][j], K[j][i], places=9)
                self.assertGreaterEqual(K[i][j], -1e-12)
                self.assertLessEqual(K[i][j], 1.0 + 1e-12)
        self.assertAlmostEqual(trace, float(n), places=9)
        eigs = jacobi_eigenvalues(K)
        self.assertGreaterEqual(min(eigs), -1e-9)

    def test_antipodal_pair_preserves_vendi_and_kdpp(self) -> None:
        v = Counter({("L0", "add"): 2.0, ("L1", "mul(x,y)"): -1.0, ("L2", "sub[a,b]"): 3.0})
        neg_v = Counter({k: -val for k, val in v.items()})

        K = build_shifted_gram([v, neg_v])
        self.assertAlmostEqual(K[0][1], 0.0, places=9)
        self.assertAlmostEqual(K[1][0], 0.0, places=9)
        self.assertAlmostEqual(vendi_score_vs1(K), 2.0, delta=1e-6)

        c_a = wrap_context(("add", ("var", "x"), ("var", "y")), depth=6)
        c_b = wrap_context(("sub", ("var", "x"), ("var", "y")), depth=6)
        c_c = wrap_context(("mul", ("var", "x"), ("var", "y")), depth=6)

        sel_pair = select_shifted_centroid_kdpp([c_a, c_b], [v, neg_v], k=2, beta=0.0)
        self.assertEqual(set(sel_pair), {0, 1})

        sel_triple = select_shifted_centroid_kdpp([c_a, c_b, c_c], [v, v, neg_v], k=2, beta=0.0)
        self.assertEqual(len(sel_triple), 2)
        self.assertIn(2, sel_triple)
        self.assertTrue(0 in sel_triple or 1 in sel_triple)

    def test_centroid_residual_translation_invariance(self) -> None:
        cores = [core for _, core, _ in BENCHMARK_TASKS[:6]]
        raw_d6 = [wl2_histogram(wrap_context(core, depth=6)) for core in cores]
        raw_d18 = [wl2_histogram(wrap_context(core, depth=18)) for core in cores]

        res_d6 = beam_centroid_residuals(raw_d6)
        res_d18 = beam_centroid_residuals(raw_d18)
        self.assertEqual(len(res_d6), len(cores))
        self.assertEqual(len(res_d18), len(cores))
        for r6, r18 in zip(res_d6, res_d18):
            _assert_sparse_vec_almost_equal(self, r6, r18, places=9)

        delta_shared = Counter(
            {
                ("L0", "shared_ctx_anchor"): 11.5,
                ("L1", "wrap(var:shared,wrap)"): 24.0,
                ("L0", "add"): 3.25,
            }
        )
        raw_shifted = [_add_sparse(v, delta_shared) for v in raw_d6]
        res_shifted = beam_centroid_residuals(raw_shifted)
        for r6, rs in zip(res_d6, res_shifted):
            _assert_sparse_vec_almost_equal(self, r6, rs, places=9)

    def test_centroid_residuals_zero_sum_property(self) -> None:
        cands = [wrap_context(core, depth=6) for _, core, _ in BENCHMARK_TASKS[:6]]
        raw_vecs = [wl2_histogram(c) for c in cands]
        res_vecs = beam_centroid_residuals(raw_vecs)
        all_keys = set().union(*(r.keys() for r in res_vecs))
        for key in all_keys:
            total = sum(float(r.get(key, 0.0)) for r in res_vecs)
            self.assertAlmostEqual(total, 0.0, places=9)

        single_res = beam_centroid_residuals([raw_vecs[0]])
        self.assertEqual(len(single_res), 1)
        for val in single_res[0].values():
            self.assertAlmostEqual(float(val), 0.0, places=9)

    def test_permutation_invariance(self) -> None:
        cands = [wrap_context(core, depth=6) for _, core, _ in BENCHMARK_TASKS]
        raw_vecs = [wl2_histogram(c) for c in cands]
        res_vecs = beam_centroid_residuals(raw_vecs)

        sel_fwd = select_shifted_centroid_kdpp(cands, res_vecs, k=6, beta=0.35)
        chosen_fwd = {ast_to_str(cands[i]) for i in sel_fwd}
        self.assertEqual(len(chosen_fwd), 6)

        cands_rev = list(reversed(cands))
        res_rev = beam_centroid_residuals(list(reversed(raw_vecs)))
        sel_rev = select_shifted_centroid_kdpp(cands_rev, res_rev, k=6, beta=0.35)
        chosen_rev = {ast_to_str(cands_rev[i]) for i in sel_rev}
        self.assertEqual(chosen_fwd, chosen_rev)

        perm = [7, 2, 9, 0, 5, 1, 8, 3, 6, 4]
        cands_perm = [cands[i] for i in perm]
        res_perm = beam_centroid_residuals([raw_vecs[i] for i in perm])
        sel_perm = select_shifted_centroid_kdpp(cands_perm, res_perm, k=6, beta=0.35)
        chosen_perm = {ast_to_str(cands_perm[i]) for i in sel_perm}
        self.assertEqual(chosen_fwd, chosen_perm)

    def test_kdpp_determinism_and_uniqueness(self) -> None:
        cands = [wrap_context(core, depth=6) for _, core, _ in BENCHMARK_TASKS]
        res_vecs = beam_centroid_residuals([wl2_histogram(c) for c in cands])
        s1 = select_shifted_centroid_kdpp(cands, res_vecs, k=6, beta=0.35)
        s2 = select_shifted_centroid_kdpp(cands, res_vecs, k=6, beta=0.35)
        self.assertEqual(s1, s2)
        self.assertEqual(len(s1), 6)
        self.assertEqual(len(set(s1)), 6)

    def test_input_validation_errors(self) -> None:
        c0 = wrap_context(BENCHMARK_TASKS[0][1], depth=6)
        v0 = wl2_histogram(c0)

        with self.assertRaises(ValueError):
            select_shifted_centroid_kdpp([c0, c0], [v0, v0], k=-1)
        with self.assertRaises(ValueError):
            select_shifted_centroid_kdpp([c0, c0], [v0, v0], k=1, beta=-0.25)
        with self.assertRaises(ValueError):
            select_shifted_centroid_kdpp([c0, c0], [v0, v0], k=1, beta=float("nan"))
        with self.assertRaises(ValueError):
            select_shifted_centroid_kdpp([c0, c0], [v0, v0], k=1, beta=float("inf"))
        with self.assertRaises(ValueError):
            select_shifted_centroid_kdpp([c0, c0], [v0, v0], k=1, beta=float("-inf"))
        with self.assertRaises(ValueError):
            select_shifted_centroid_kdpp([c0, c0], [v0, v0], k=1, eps=-1e-6)
        with self.assertRaises(ValueError):
            select_shifted_centroid_kdpp([c0, c0], [v0, v0], k=1, eps=float("nan"))
        with self.assertRaises(ValueError):
            select_shifted_centroid_kdpp([c0, c0], [v0, v0], k=1, eps=float("inf"))
        with self.assertRaises(ValueError):
            select_shifted_centroid_kdpp([c0, c0], [v0], k=1)

    def test_edge_cases_empty_and_k_ge_n(self) -> None:
        c0 = wrap_context(BENCHMARK_TASKS[0][1], depth=6)
        c1 = wrap_context(BENCHMARK_TASKS[1][1], depth=6)
        v0 = wl2_histogram(c0)
        v1 = wl2_histogram(c1)

        self.assertEqual(select_shifted_centroid_kdpp([], [], k=3), [])
        self.assertEqual(select_shifted_centroid_kdpp([c0], [v0], k=0), [])
        self.assertEqual(select_shifted_centroid_kdpp([c0, c1], [v0, v1], k=2), [0, 1])
        self.assertEqual(select_shifted_centroid_kdpp([c0, c1], [v0, v1], k=5), [0, 1])
        self.assertEqual(build_shifted_gram([]), [])
        self.assertEqual(beam_centroid_residuals([]), [])

    def test_rank1_duplicate_pool_fallback(self) -> None:
        c0 = wrap_context(BENCHMARK_TASKS[0][1], depth=6)
        v0 = Counter({("L0", "add"): 1.0})
        sel = select_shifted_centroid_kdpp([c0] * 10, [v0] * 10, k=6, beta=0.35)
        self.assertEqual(len(sel), 6)
        self.assertEqual(len(set(sel)), 6)

    def test_extreme_beta_underflow_stability(self) -> None:
        cands = [wrap_context(core, depth=6) for _, core, _ in BENCHMARK_TASKS]
        res_vecs = beam_centroid_residuals([wl2_histogram(c) for c in cands])
        sel_hi = select_shifted_centroid_kdpp(cands, res_vecs, k=6, beta=100.0)
        sel_lo = select_shifted_centroid_kdpp(cands, res_vecs, k=6, beta=0.0)
        self.assertEqual(len(sel_hi), 6)
        self.assertEqual(len(set(sel_hi)), 6)
        self.assertEqual(len(sel_lo), 6)
        self.assertEqual(len(set(sel_lo)), 6)

    def test_comparative_benchmark_vendi_ge_3(self) -> None:
        res = run_comparative_benchmark()
        self.assertIsInstance(res, dict)
        summary = res["summary"] if "summary" in res and isinstance(res["summary"], dict) else res
        self.assertIn("shifted_centroid_kdpp", summary)
        shifted = summary["shifted_centroid_kdpp"]
        mean_vs1 = shifted.get("mean_vs1", shifted.get("mean_shifted_vs1"))
        self.assertIsNotNone(mean_vs1)
        self.assertGreaterEqual(float(mean_vs1), 3.0)

        shifted_solved = int(shifted["solved"])
        for method_name, metrics in summary.items():
            if method_name == "shifted_centroid_kdpp" or not isinstance(metrics, dict):
                continue
            if "solved" in metrics:
                self.assertGreaterEqual(
                    shifted_solved,
                    int(metrics["solved"]),
                    msg=f"shifted_centroid_kdpp solved fewer tasks than {method_name}",
                )

    def test_zero_chr36_opsec(self) -> None:
        for rel_path in (
            "tests/test_eqsat_shifted_centroid_kdpp_operator.py",
            "tools/eqsat_shifted_centroid_kdpp_operator.py",
        ):
            p = pathlib.Path(rel_path)
            if p.exists():
                self.assertEqual(
                    p.read_text(encoding="utf-8").count(chr(36)),
                    0,
                    msg=f"Forbidden chr(36) symbol detected in {rel_path}",
                )



    def test_redteam_non_transitivity_24_permutations(self) -> None:
        import itertools
        eps = 1e-9
        def make_vec(target_d2: float, key: str) -> Counter:
            # shifted_cosine k_+ = (1 + cos)/2; solve (1+cos)/2 = sqrt((1+eps)*(1+eps-target_d2))
            k_val = math.sqrt((1.0 + eps) * ((1.0 + eps) - target_d2))
            cos_val = 2.0 * k_val - 1.0
            orth = math.sqrt(max(0.0, 1.0 - cos_val * cos_val))
            return Counter({"u": cos_val, key: orth})
        items = [
            (("var", "0_piv"), Counter({"u": 1.0})),
            (("var", "1_A"), make_vec(0.5000000000000, "ka")),
            (("var", "2_B"), make_vec(0.5000000000007, "kb")),
            (("var", "3_C"), make_vec(0.5000000000014, "kc")),
        ]
        outs = set()
        for perm in itertools.permutations(range(4)):
            pc = [items[i][0] for i in perm]
            pv = [items[i][1] for i in perm]
            sel = select_shifted_centroid_kdpp(pc, pv, k=2, beta=0.0, eps=eps)
            outs.add(tuple(ast_to_str(pc[i]) for i in sel))
        self.assertEqual(len(outs), 1, f"Non-transitivity permutation break: {outs}")

    def test_redteam_high_beta_clone_rejection(self) -> None:
        cands = [
            ("var", "a"),
            ("add", ("var", "x"), ("var", "y")),
            ("add", ("var", "z"), ("var", "w")),
            ("add", ("add", ("var", "p"), ("var", "q")), ("var", "r")),
        ]
        vecs = [
            Counter({"f0": 1.0}),
            Counter({"f0": 1.0}),
            Counter({"f1": 1.0}),
            Counter({"f2": 1.0}),
        ]
        sel = select_shifted_centroid_kdpp(cands, vecs, k=2, beta=7.0, eps=1e-9)
        self.assertEqual(sel, [0, 2], f"Clone beat orthogonal at beta=7.0: {sel}")


if __name__ == "__main__":
    unittest.main()
