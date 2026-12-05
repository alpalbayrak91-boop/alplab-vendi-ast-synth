"""Fast live COI=0 unittest wrapper for tools/k10_metric_dim_braess_n15_live_verifier.py."""
from __future__ import annotations

import importlib.util
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
MOD_PATH = REPO_ROOT / "tools" / "k10_metric_dim_braess_n15_live_verifier.py"


def _load_mod():
    spec = importlib.util.spec_from_file_location("k10_md_braess_live", MOD_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


class TestK10MetricDimBraessLiveFast(unittest.TestCase):
    def test_jordan_centroid_counts_through_n15_and_live_braess_through_n10(self) -> None:
        mod = _load_mod()
        for n, expected_t in mod.OEIS_A000055_N3_TO_N15.items():
            self.assertEqual(len(mod.generate_unlabeled_free_trees(n)), expected_t)
        for n in range(3, 11):
            row = mod.compute_order_python(n)
            self.assertEqual(row["D_minus3_edges"], 0)
            self.assertEqual(row, mod.AUDITED_CENSUS_N3_TO_N15[n])


if __name__ == "__main__":
    unittest.main()
