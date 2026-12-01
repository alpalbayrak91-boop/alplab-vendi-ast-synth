# SPDX-License-Identifier: MIT
"""Unit and property-based tests for KONU-4 Wave-16 Live-Slice, Polarity Kernel,
Active-Support Schur-Hadamard qVS, 6-Ring Pure-AST Gate, and Extraction-Gym Issue #28/#36 Kit.
"""

from __future__ import annotations

import ast
import inspect
import json
import math
import pathlib
import random
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from alplab_vendi_ast_synth.live_slice_schur_qvs_k4_cone_v36 import (  # noqa: E402
    OPERATOR_ID_V36,
    backward_def_use_live_slice,
    canonical_constant_key,
    compute_ast_cosine_kernel,
    evaluate_exgym_k4_liveslice_schur_6ring_gate_bps,
    run_v36_self_audit,
    schur_quality_bonded_vendi,
    vendi_score,
)


class TestLiveSliceSchurQvsK4ConeV36(unittest.TestCase):
    def test_ce_kol4_02_dead_augassign_and_identity_clones_collapse_to_one(self) -> None:
        clones = [
            "def f1(x):\n    return x + 1\n",
            "def f2(a):\n    _d = 0\n    _d += 1\n    1 - 2\n    return (a + 0) + 1\n",
            "def f3(z):\n    dead_ann: int = 99\n    for _i in range(7):\n        dead_ann += 2\n    return 1 * (z + 1)\n",
            "def f4(val):\n    if val > 0:\n        _tmp = val * 3\n    else:\n        _tmp = 4\n    1 < 2\n    return (val - 0) + (1 ** 1)\n",
            "def f5(n):\n    n += 0\n    n *= 1\n    return ((n * 1) + 1) + 0\n",
            "def f6(q):\n    '''doc noise'''\n    pass\n    _w = [1, 2, 3]\n    return 0 + (q + 1)\n",
        ]
        raw_k = compute_ast_cosine_kernel(clones, apply_live_slice=False)
        raw_vs1 = vendi_score(raw_k, alpha=1.0)
        self.assertGreater(raw_vs1, 2.5)

        sliced_k = compute_ast_cosine_kernel(clones, apply_live_slice=True)
        vs1 = vendi_score(sliced_k, alpha=1.0)
        vs2 = vendi_score(sliced_k, alpha=2.0)
        self.assertAlmostEqual(vs1, 1.0, places=9)
        self.assertAlmostEqual(vs2, 1.0, places=9)

    def test_diverse_six_algorithms_exceed_vendi_target_and_match_jacobi(self) -> None:
        algos = [
            "def bsearch(arr, target):\n    lo, hi = 0, len(arr) - 1\n    while lo <= hi:\n        mid = (lo + hi) // 2\n        if arr[mid] == target:\n            return mid\n        elif arr[mid] < target:\n            lo = mid + 1\n        else:\n            hi = mid - 1\n    return -1\n",
            "def gcd_iter(a, b):\n    while b != 0:\n        a, b = b, a % b\n    return a\n",
            "def max_window(xs, k):\n    cur = sum(xs[:k])\n    best = cur\n    for i in range(k, len(xs)):\n        cur += xs[i] - xs[i - k]\n        if cur > best:\n            best = cur\n    return best\n",
            "def rob_dp(nums):\n    prev2, prev1 = 0, 0\n    for v in nums:\n        nxt = prev1 if prev1 > prev2 + v else prev2 + v\n        prev2, prev1 = prev1, nxt\n    return prev1\n",
            "def bfs_reach(adj, start):\n    seen = {start}\n    q = [start]\n    idx = 0\n    while idx < len(q):\n        u = q[idx]\n        idx += 1\n        for w in adj.get(u, ()):\n            if w not in seen:\n                seen.add(w)\n                q.append(w)\n    return len(seen)\n",
            "def horner(coeffs, x):\n    acc = 0\n    for c in coeffs:\n        acc = acc * x + c\n    return acc\n",
        ]
        k_mat = compute_ast_cosine_kernel(algos, apply_live_slice=True)
        vs1_default = vendi_score(k_mat, alpha=1.0, force_pure_python=False)
        vs1_jacobi = vendi_score(k_mat, alpha=1.0, force_pure_python=True)
        self.assertGreaterEqual(vs1_default, 3.20)
        self.assertAlmostEqual(vs1_default, vs1_jacobi, places=8)

        audit = run_v36_self_audit()
        self.assertTrue(audit["co_names_empty"])
        self.assertGreaterEqual(audit["diverse_6algo_vs1"], 3.20)

    def test_redteam_traps_a_b_c_d_semantics_preserved(self) -> None:
        # Trap A: 3-stage loop-carried FIR delay chain (breaks 1-pass and 2-pass slicers)
        src_fir3 = (
            "def fir3(xs):\n"
            "    s = 0\n"
            "    d1 = 0\n"
            "    d2 = 0\n"
            "    d3 = 0\n"
            "    dead_noise = 77\n"
            "    for x in xs:\n"
            "        s += d3\n"
            "        d3 = d2\n"
            "        d2 = d1\n"
            "        d1 = x * 2\n"
            "        dead_noise += 1\n"
            "    return s\n"
        )
        sliced_fir3 = backward_def_use_live_slice(src_fir3, alpha_rename=False)
        self.assertNotIn("dead_noise", sliced_fir3)
        ns_orig: dict = {}
        ns_sliced: dict = {}
        exec(src_fir3, ns_orig)
        exec(sliced_fir3, ns_sliced)
        self.assertEqual(ns_orig["fir3"]([3, 5, 7, 11, 13]), ns_sliced["fir3"]([3, 5, 7, 11, 13]))
        self.assertEqual(ns_sliced["fir3"]([3, 5, 7, 11, 13]), 16)
        self.assertEqual(ns_orig["fir3"]([3, 5, 7, 11, 13, 17]), ns_sliced["fir3"]([3, 5, 7, 11, 13, 17]))
        self.assertEqual(ns_sliced["fir3"]([3, 5, 7, 11, 13, 17]), 30)

        # Trap B: Partial-live tuple unpack + container subscript mutation + side-effecting dead unpack
        src_unpack = (
            "def unpack_case(arr, pair_fn, log):\n"
            "    a, b_dead = pair_fn(5, log)\n"
            "    u_dead, v_dead = pair_fn(7, log)\n"
            "    arr[0] = a + 4\n"
            "    return a\n"
        )
        sliced_unpack = backward_def_use_live_slice(src_unpack, alpha_rename=False)
        ns_u1: dict = {}
        ns_u2: dict = {}
        exec(src_unpack, ns_u1)
        exec(sliced_unpack, ns_u2)

        def pair_fn(v: int, lg: list) -> tuple:
            lg.append(v)
            return (v * 3, v + 99)

        arr1, log1 = [0], []
        arr2, log2 = [0], []
        r1 = ns_u1["unpack_case"](arr1, pair_fn, log1)
        r2 = ns_u2["unpack_case"](arr2, pair_fn, log2)
        self.assertEqual((r1, arr1, log1), (r2, arr2, log2))

        # Trap C: 0 * side_effect_fn(x) and True + 0 type preservation
        src_trap_c = "def trap_c(fn):\n    _z = 0 * fn(9)\n    return True + 0\n"
        sliced_c = backward_def_use_live_slice(src_trap_c, alpha_rename=False)
        ns_c: dict = {}
        exec(sliced_c, ns_c)
        seen: list = []
        out_c = ns_c["trap_c"](lambda v: seen.append(v) or v)
        self.assertEqual(seen, [9])
        self.assertIs(type(out_c), int)
        self.assertEqual(out_c, 1)

        # Trap D & CE-KOL4-04: IEEE-754 -0.0 vs +0.0 and boolean/integer/comparison polarity
        self.assertNotEqual(canonical_constant_key(-0.0), canonical_constant_key(0.0))
        self.assertNotEqual(canonical_constant_key(True), canonical_constant_key(1))
        self.assertNotEqual(canonical_constant_key(False), canonical_constant_key(0))

        k_bool = compute_ast_cosine_kernel(["def f(): return True", "def f(): return False"])
        self.assertLess(k_bool[0][1], 0.60)
        k_cmp = compute_ast_cosine_kernel(["def f(a, b): return a < b", "def f(a, b): return a > b"])
        self.assertLess(k_cmp[0][1], 0.65)

    def test_ce_kol4_06_schur_zero_junk_invariance_and_dust_suppression(self) -> None:
        rng = random.Random(20261130)
        for _ in range(25):
            raw_v4 = [[rng.uniform(0.1, 1.0) for _ in range(5)] for _ in range(4)]
            vecs = [
                [x / math.sqrt(sum(y * y for y in v)) for x in v]
                for v in raw_v4
            ]
            k4 = [[sum(vecs[i][d] * vecs[j][d] for d in range(5)) for j in range(4)] for i in range(4)]
            q4 = [1.0, 0.85, 0.70, 0.95]

            raw_extra = [[rng.uniform(0.1, 1.0) for _ in range(5)] for _ in range(6)]
            extra_vecs = [
                [x / math.sqrt(sum(y * y for y in v)) for x in v]
                for v in raw_extra
            ]
            vecs10 = vecs + extra_vecs
            k10 = [[sum(vecs10[i][d] * vecs10[j][d] for d in range(5)) for j in range(10)] for i in range(10)]
            q10 = q4 + [0.0] * 6

            for alpha in (0.5, 1.0, 2.0, math.inf):
                for pwr in (1, 2):
                    base_s = schur_quality_bonded_vendi(
                        k4, q4, alpha=alpha, power=pwr, expectation_weighted=True
                    )
                    pad_s = schur_quality_bonded_vendi(
                        k10, q10, alpha=alpha, power=pwr, expectation_weighted=True
                    )
                    self.assertEqual(base_s, pad_s)

        # 2 identical high-quality clones (q=1.0) + 10 orthogonal junk items (q=0.05)
        k_attack = [[0.0] * 12 for _ in range(12)]
        for i in range(12):
            k_attack[i][i] = 1.0
        k_attack[0][1] = 1.0
        k_attack[1][0] = 1.0
        q_attack = [1.0, 1.0] + [0.05] * 10
        unbonded_qvs2 = (sum(q_attack) / 12.0) * vendi_score(k_attack, alpha=2.0)
        schur_quad_qvs2 = schur_quality_bonded_vendi(
            k_attack, q_attack, alpha=2.0, power=2, expectation_weighted=True
        )
        self.assertGreater(unbonded_qvs2, 2.10)
        self.assertLess(schur_quad_qvs2, 1.02)

        # Homogeneous tiny-quality scale-blindness check: q = [1e-6]*8
        k_eye8 = [[1.0 if i == j else 0.0 for j in range(8)] for i in range(8)]
        q_tiny = [1e-6] * 8
        ew_tiny = schur_quality_bonded_vendi(
            k_eye8, q_tiny, alpha=1.0, power=2, expectation_weighted=True
        )
        self.assertLess(ew_tiny, 1e-4)

        # Dust-flooding m=100 orthogonal q=0.01 suppressed by power=2 and locked to 1.0 by tau=0.05
        m_dust = 100
        n_tot = 1 + m_dust
        k_dust = [[1.0 if i == j else 0.0 for j in range(n_tot)] for i in range(n_tot)]
        q_dust = [1.0] + [0.01] * m_dust
        self.assertLess(
            schur_quality_bonded_vendi(k_dust, q_dust, alpha=2.0, power=2, expectation_weighted=True),
            1.05,
        )
        self.assertAlmostEqual(
            schur_quality_bonded_vendi(
                k_dust,
                q_dust,
                alpha=1.0,
                power=2,
                expectation_weighted=True,
                hard_floor_tau=0.05,
            ),
            1.0,
            places=12,
        )

    def test_pure_ast_6ring_gate_co_names_and_discrete_hessian(self) -> None:
        self.assertEqual(OPERATOR_ID_V36, "OP-K4-EXGYM-ISSUE28-K4CONE-LIVESLICE-SCHUR-V36")
        fn = evaluate_exgym_k4_liveslice_schur_6ring_gate_bps
        self.assertEqual(fn.__code__.co_names, ())

        src = inspect.getsource(fn)
        fn_ast = ast.parse(src)
        for node in ast.walk(fn_ast):
            self.assertNotIsInstance(
                node, (ast.Call, ast.For, ast.While, ast.AsyncFor, ast.Import, ast.ImportFrom)
            )

        # Fail-closed rejections
        self.assertEqual(fn(True, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(fn(80, False, 80, 80, 80, 80), -31000)
        self.assertEqual(fn("80", 80, 80, 80, 80, 80), -31000)  # type: ignore[arg-type]
        self.assertEqual(fn(80.0, 80, 80, 80, 80, 80), -31000)  # type: ignore[arg-type]
        self.assertEqual(fn(-1, 80, 80, 80, 80, 80), -29000)
        self.assertEqual(fn(101, 80, 80, 80, 80, 80), -29000)
        self.assertEqual(fn(59, 100, 100, 100, 100, 100), -26000)

        # Boundary, cliff, and C6 rotational symmetry
        self.assertEqual(fn(60, 60, 60, 60, 60, 60), 40800)
        self.assertEqual(fn(100, 100, 100, 100, 100, 100), 120000)
        vec = [63, 71, 79, 84, 92, 97]
        base_v = fn(*vec)
        for shift in range(1, 6):
            rot = vec[shift:] + vec[:shift]
            self.assertEqual(fn(*rot), base_v)

        # Exact mixed discrete Hessian: +2 on all 6 cyclic adjacent pairs, 0 on non-adjacent
        pt = [67, 73, 81, 88, 91, 95]
        for i in range(6):
            for j in range(i + 1, 6):
                p00 = list(pt)
                p10 = list(pt)
                p01 = list(pt)
                p11 = list(pt)
                p10[i] += 1
                p01[j] += 1
                p11[i] += 1
                p11[j] += 1
                hess = fn(*p11) - fn(*p10) - fn(*p01) + fn(*p00)
                is_adj = (j == i + 1) or (i == 0 and j == 5)
                self.assertEqual(hess, 2 if is_adj else 0)

    def test_upstream_extraction_gym_live_receipt_and_chr36_hygiene(self) -> None:
        receipt_p = REPO_ROOT / "upstream_pr_extraction_gym" / "issue28_k4_shared_bus_live_results.json"
        self.assertTrue(receipt_p.is_file())
        receipt = json.loads(receipt_p.read_text(encoding="utf-8"))
        self.assertEqual(receipt["upstream_base_commit"], "903ba0f818b50608fe20ae9e0f03c35cb27bc50a")
        self.assertTrue(receipt["all_monotone_le_baselines"])
        self.assertGreaterEqual(receipt["strict_improvements_vs_faster_greedy"], 5)

        by_ds = {row["dataset"]: row for row in receipt["benchmarks"]}
        self.assertEqual(
            by_ds["data/eggcc-bril/duplicate_branch.bril.json"]["extractors"]["global-greedy-dag"]["dag"],
            14.0,
        )
        self.assertEqual(
            by_ds["data/rover/box_filter_3iteration_egraph.json"]["extractors"]["root-cone-k4-shared-bus-dag"]["dag"],
            1701.0,
        )
        self.assertEqual(
            by_ds["data/rover/box_filter_4iteration_egraph.json"]["extractors"]["root-cone-k4-shared-bus-dag"]["dag"],
            1678.0,
        )
        self.assertEqual(
            by_ds["data/rover/mcm_3_7_21_original_8iteration_egraph.json"]["extractors"]["root-cone-k4-shared-bus-dag"]["dag"],
            1095.0,
        )

        checked_paths = [
            REPO_ROOT / "src" / "alplab_vendi_ast_synth" / "live_slice_schur_qvs_k4_cone_v36.py",
            REPO_ROOT / "upstream_pr_extraction_gym" / "global_greedy_dag_issue28_fixed.rs",
            REPO_ROOT / "upstream_pr_extraction_gym" / "root_cone_k4_shared_bus_dag.rs",
            REPO_ROOT / "upstream_pr_extraction_gym" / "run_issue28_k4_shared_bus_suite.py",
            receipt_p,
            pathlib.Path(__file__),
        ]
        for cp in checked_paths:
            raw = cp.read_bytes()
            self.assertNotIn(36, raw, f"Forbidden ASCII-36 byte in {cp}")


if __name__ == "__main__":
    unittest.main()
