#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import konu4_bfv_positive_cone_r100 as bfv100


class TestKonu4BfvPositiveConeR100(unittest.TestCase):
    summary = None

    @classmethod
    def setUpClass(cls) -> None:
        cls.summary = bfv100.verify_all_100_profiles()

    def test_all_712_witnesses_and_sha256(self) -> None:
        summary = self.summary
        self.assertEqual(summary["total_realizable_profiles_1_to_100"], 712)
        self.assertEqual(summary["total_realizable_profiles_60_to_100"], 416)
        self.assertEqual(summary["total_verified_k_root_certificates_1_to_100"], 2043)
        self.assertEqual(
            summary["witness_json_sha256"],
            "0dea7b15bda66dccc846522a8dc26f367d05eeda28a28cb4b62d0b1aa35d4fa5",
        )
        self.assertEqual(
            summary["result_payload_sha256"],
            "21e502807e0d92903ceb4a903b12cbec53841856b45ab59142e40d7817addc3a",
        )

    def test_exact_divergences_up_to_100(self) -> None:
        summary = self.summary
        divs = {d["n"]: (d["r_n"], d["u_n"], d["defect"]) for d in summary["divergences_1_to_100"]}
        expected = {
            30: (17, 18, 1),
            42: (17, 18, 1),
            60: (44, 48, 4),
            66: (17, 18, 1),
            70: (17, 18, 1),
            78: (17, 18, 1),
            84: (43, 48, 5),
            90: (43, 48, 5),
        }
        self.assertEqual(divs, expected)

    def test_small_n_bitmask_cross_check(self) -> None:
        data = bfv100.json.loads(bfv100.load_embedded_witness_bytes().decode("utf-8"))
        for n in (4, 6, 8, 9, 10, 12):
            divs = bfv100.proper_divisors(n)
            for expected_prof_list, runs_list in data[str(n)]:
                pi = bfv100.expand_runs([tuple(x) for x in runs_list])
                prof_b = tuple(d for d in divs if bfv100.bitmask_has_k_root_exact(pi, d))
                self.assertEqual(prof_b, tuple(expected_prof_list))

    def test_constructive_bipartite_cone_splits(self) -> None:
        m_60 = [
            [11, 9, 0, 0],
            [4, 6, 8, 2],
            [0, 0, 7, 13],
        ]
        x_60 = bfv100.bipartite_cone_split_flow(m_60, alpha=2, beta=1, lc=6)
        self.assertEqual([sum(row) for row in x_60], [12, 12, 12])
        self.assertEqual(
            [sum(m_60[i][j] - x_60[i][j] for i in range(3)) for j in range(4)],
            [6, 6, 6, 6],
        )

        m_165 = [
            [33, 22, 0, 0, 0],
            [0, 11, 33, 11, 0],
            [0, 0, 0, 22, 33],
        ]
        x_165 = bfv100.bipartite_cone_split_flow(m_165, alpha=2, beta=1, lc=15)
        self.assertEqual([sum(row) for row in x_165], [30, 30, 30])
        self.assertEqual(
            [sum(m_165[i][j] - x_165[i][j] for i in range(3)) for j in range(5)],
            [15, 15, 15, 15, 15],
        )

    def test_frobenius_105_and_higher_generators(self) -> None:
        self.assertEqual(bfv100.verify_frobenius_105_counterexample(), 136)
        self.assertEqual(
            len(bfv100.pair_cone_closed_subsets(105)),
            len(bfv100.upward_closed_subsets(bfv100.proper_divisors(105))),
        )
        odd_defects = [
            n
            for n in range(3, 201, 2)
            if len(bfv100.pair_cone_closed_subsets(n))
            < len(bfv100.upward_closed_subsets(bfv100.proper_divisors(n)))
        ]
        self.assertEqual(odd_defects, [165, 195])
        first_3gen = next(n for n in range(1, 500) if bfv100.has_strict_3gen_obstruction(n))
        self.assertEqual(first_3gen, 462)
        self.assertLess(
            len(bfv100.full_semigroup_closed_subsets(462)),
            len(bfv100.pair_cone_closed_subsets(462)),
        )

    def test_kural3_zero_chr36(self) -> None:
        for rel in (
            "tools/konu4_bfv_positive_cone_r100.py",
            "formal/Konu4BfvPositiveConeClosureSoundness.lean",
            "docs/konu4_bfv_positive_cone_r100_report.md",
        ):
            p = ROOT / rel
            if p.exists():
                self.assertEqual(p.read_text(encoding="utf-8").count(chr(36)), 0, rel)


if __name__ == "__main__":
    unittest.main()
