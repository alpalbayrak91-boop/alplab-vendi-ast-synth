# SPDX-License-Identifier: MIT
import pathlib
import unittest

from tools.konu12_cfdyck_and_tree_game_verifier import (
    CFDYCK_A_1_TO_24,
    CFDYCK_P_1_TO_24,
    TREE_CHI_G_4_1_TO_16,
    TREE_COL_G_4_1_TO_18,
    TREE_GAP_COL4_CHI3_10_TO_16,
    coloring_alice_wins_3_bnd,
    decode_cfdyck_from_midpoint_mask,
    enumerate_cfdyck_catalan,
    enumerate_cfdyck_lifo_stack,
    marking_alice_wins,
    otter_unlabeled_trees,
)


class TestKonu12CfDyckAndTreeGame(unittest.TestCase):
    def test_cfdyck_dual_engines_and_gaussian_decoder(self) -> None:
        a_seq, p_seq, f_table = enumerate_cfdyck_catalan(14)
        self.assertEqual(tuple(a_seq), CFDYCK_A_1_TO_24[:14])
        self.assertEqual(tuple(p_seq), CFDYCK_P_1_TO_24[:14])
        for n in range(1, 9):
            lifo = sorted((m, ar) for m, ar in enumerate_cfdyck_lifo_stack(n))
            cat = sorted((m, tuple(sorted(ar))) for m, ar in f_table[n])
            self.assertEqual(lifo, cat)
        for n in range(1, 14):
            for mask, arches in f_table[n]:
                self.assertEqual(decode_cfdyck_from_midpoint_mask(n, mask), tuple(sorted(arches)))

    def test_crossing_collision_at_n3(self) -> None:
        crossing = ((0, 3), (1, 4), (2, 5))
        noncrossing = ((0, 5), (1, 2), (3, 4))
        m_cross = sum(1 << ((a + b) // 2) for a, b in crossing)
        m_noncross = sum(1 << ((a + b) // 2) for a, b in noncrossing)
        self.assertEqual(m_cross, m_noncross)
        self.assertEqual(decode_cfdyck_from_midpoint_mask(3, m_noncross), tuple(sorted(noncrossing)))

    def test_tree_game_separation_and_spine_subdivision_nonmonotonicity(self) -> None:
        trees = otter_unlabeled_trees(11)
        for n in range(1, 12):
            c4 = sum(1 for ed in trees[n] if not marking_alice_wins(n, ed, 3))
            self.assertEqual(c4, TREE_COL_G_4_1_TO_18[n - 1])
        for i, n in enumerate(range(10, 17)):
            self.assertEqual(
                TREE_COL_G_4_1_TO_18[n - 1] - TREE_CHI_G_4_1_TO_16[n - 1],
                TREE_GAP_COL4_CHI3_10_TO_16[i],
            )
        base14 = [
            (0, 1), (1, 2), (2, 3),
            (0, 4), (0, 5), (0, 6),
            (1, 7), (1, 8),
            (2, 9), (2, 10),
            (3, 11), (3, 12), (3, 13),
        ]
        self.assertFalse(coloring_alice_wins_3_bnd(14, base14))
        subdiv_mid = [e for e in base14 if e != (1, 2)] + [(1, 14), (14, 2)]
        self.assertTrue(marking_alice_wins(15, subdiv_mid, 3))
        self.assertTrue(coloring_alice_wins_3_bnd(15, subdiv_mid))
        leaf_del13 = [e for e in base14 if e != (3, 13)]
        self.assertFalse(marking_alice_wins(13, leaf_del13, 3))
        self.assertTrue(coloring_alice_wins_3_bnd(13, leaf_del13))

    def test_opsec_no_chr36_or_host_leak(self) -> None:
        root = pathlib.Path(__file__).resolve().parent.parent
        for rel in (
            "formal/Konu12ConcentricFreeDyckMidpointInjectivity.lean",
            "tools/konu12_cfdyck_and_tree_game_solver.cpp",
            "tools/konu12_cfdyck_and_tree_game_verifier.py",
            "tests/test_konu12_cfdyck_and_tree_game.py",
        ):
            raw = (root / rel).read_bytes()
            self.assertEqual(raw.count(b"\x24"), 0, rel)
            self.assertNotIn(b"/" + b"home/", raw, rel)


if __name__ == "__main__":
    unittest.main()
