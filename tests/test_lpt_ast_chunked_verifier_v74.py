#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit and adversarial tests for Bulkhead-Aware AST-Cost LPT Chunk Scheduler (v7.4.1)."""
from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from alplab_vendi_ast_synth.lpt_ast_chunked_verifier_v74 import (  # noqa: E402
    FORBIDDEN_BYTE,
    assert_zero_chr36,
    centered_order2_vendi_score,
    extract_ast_file_profile,
    rfc6962_merkle_root,
    run_unittest_chunk,
    schedule_lpt_bounded_chunks,
)


class LptAstChunkedVerifierV74Tests(unittest.TestCase):
    def test_currency_hygiene_zero_chr36_self(self) -> None:
        mod_path = SRC_DIR / "alplab_vendi_ast_synth" / "lpt_ast_chunked_verifier_v74.py"
        self.assertEqual(mod_path.read_bytes().count(FORBIDDEN_BYTE), 0)
        self.assertEqual(Path(__file__).read_bytes().count(FORBIDDEN_BYTE), 0)
        with self.assertRaises(ValueError):
            assert_zero_chr36(b"price: " + FORBIDDEN_BYTE + b"5", "bad_payload")

    def test_ast_profile_weights_subprocess_higher_than_pure_unit(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "tests").mkdir()
            pure = root / "tests" / "test_pure.py"
            heavy = root / "tests" / "test_subproc.py"
            pure.write_text(
                "import unittest\n"
                "class T(unittest.TestCase):\n"
                "    def test_a(self):\n"
                "        self.assertEqual(1 + 1, 2)\n",
                encoding="utf-8",
            )
            heavy.write_text(
                "import subprocess, tempfile, unittest\n"
                "class T(unittest.TestCase):\n"
                "    def test_b(self):\n"
                "        with tempfile.TemporaryDirectory() as d:\n"
                "            subprocess.run(['true'], cwd=d)\n"
                "            self.assertTrue(True)\n",
                encoding="utf-8",
            )
            p_pure = extract_ast_file_profile(root, "tests/test_pure.py")
            p_heavy = extract_ast_file_profile(root, "tests/test_subproc.py")
            self.assertEqual(p_pure.subprocess_io_calls, 0)
            self.assertGreaterEqual(p_heavy.subprocess_io_calls, 2)
            self.assertGreater(p_heavy.estimated_cost_ms, p_pure.estimated_cost_ms + 350.0)

    def test_ast_profile_isolates_10k_pbt_loops_and_cargo_compiler_tokens(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "tests").mkdir()
            light = root / "tests" / "test_light.py"
            cargo_pbt = root / "tests" / "test_cargo_pbt.py"
            light.write_text(
                "import unittest\n"
                "class TL(unittest.TestCase):\n"
                "    def test_fast(self):\n"
                "        self.assertEqual(sum(range(10)), 45)\n",
                encoding="utf-8",
            )
            cargo_pbt.write_text(
                "import subprocess, unittest\n"
                "class TH(unittest.TestCase):\n"
                "    def test_rust_and_10k_pbt(self):\n"
                "        acc = sum(i for i in range(10000))\n"
                "        cmd = ['cargo', 'test', '--release']\n"
                "        self.assertEqual(cmd[0], 'cargo')\n"
                "        self.assertGreater(acc, 0)\n",
                encoding="utf-8",
            )
            p_light = extract_ast_file_profile(root, "tests/test_light.py")
            p_cargo = extract_ast_file_profile(root, "tests/test_cargo_pbt.py")
            self.assertEqual(p_light.heavy_range_iters, 0)
            self.assertEqual(p_light.compiler_tokens, 0)
            self.assertEqual(p_cargo.heavy_range_iters, 10000)
            self.assertGreaterEqual(p_cargo.compiler_tokens, 2)
            self.assertGreater(p_cargo.estimated_cost_ms, 8000.0)

            sched = schedule_lpt_bounded_chunks(
                [p_light, p_cargo],
                chunk_budget_ms=4000.0,
                max_files_per_chunk=8,
                max_concurrency=1,
            )
            self.assertEqual(sched["chunk_count"], 2)
            solo_flags = [ch["solo_heavy_isolated"] for ch in sched["chunks"]]
            self.assertIn(True, solo_flags)
            for ch in sched["chunks"]:
                if ch["solo_heavy_isolated"]:
                    self.assertEqual(ch["files"], ["tests/test_cargo_pbt.py"])

    def test_lpt_scheduler_exact_partition_and_bulkhead_guard(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "tests").mkdir()
            profiles = []
            for idx in range(9):
                rel = f"tests/test_mod_{idx}.py"
                loops_code = "\n".join(f"        s += sum(x for x in range({idx + 2}))" for _ in range(idx + 1))
                (root / rel).write_text(
                    "import unittest\n"
                    f"class T{idx}(unittest.TestCase):\n"
                    f"    def test_case_{idx}(self):\n"
                    "        s = 0\n"
                    f"{loops_code}\n"
                    "        self.assertGreaterEqual(s, 0)\n",
                    encoding="utf-8",
                )
                profiles.append(extract_ast_file_profile(root, rel))

            with self.assertRaises(ValueError):
                schedule_lpt_bounded_chunks(profiles, max_concurrency=2)

            sched = schedule_lpt_bounded_chunks(
                profiles,
                chunk_budget_ms=260.0,
                max_files_per_chunk=4,
                max_concurrency=1,
            )
            self.assertTrue(sched["partition_exact"])
            self.assertEqual(sched["total_files"], 9)
            self.assertGreaterEqual(sched["chunk_count"], 3)
            self.assertGreater(sched["corpus_centered_vs2"], 1.0)
            for ch in sched["chunks"]:
                self.assertTrue(ch["within_budget"])
                self.assertLessEqual(ch["file_count"], 4)

            first_chunk_res = run_unittest_chunk(root, sched["chunks"][0]["files"], timeout_s=10)
            self.assertEqual(first_chunk_res["exit_code"], 0)
            self.assertEqual(first_chunk_res["ran_tests"], len(sched["chunks"][0]["files"]))

    def test_centered_vs2_clone_collapse_vs_orthogonal_diversity(self) -> None:
        clones = [[2.0, 3.0, 1.0, 0.5, 1.0, 0.0] for _ in range(6)]
        self.assertAlmostEqual(centered_order2_vendi_score(clones), 1.0, places=6)

        diverse = [
            [5.0, 1.0, 0.0, 0.0, 1.0, 0.0],
            [1.0, 5.0, 0.0, 0.0, 0.0, 1.0],
            [0.0, 1.0, 5.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 1.0, 5.0, 0.0, 1.0],
            [1.0, 0.0, 0.0, 1.0, 5.0, 0.0],
            [0.0, 1.0, 0.0, 1.0, 0.0, 5.0],
        ]
        vs2 = centered_order2_vendi_score(diverse)
        self.assertGreater(vs2, 3.2)
        self.assertLessEqual(vs2, 6.000001)

    def test_rfc6962_merkle_root_domain_separation(self) -> None:
        h1 = "11" * 32
        h2 = "22" * 32
        self.assertNotEqual(rfc6962_merkle_root([h1, h2]), rfc6962_merkle_root([h2, h1]))

    def test_pep562_package_root_lazy_exports_resolve_lpt_v74(self) -> None:
        import alplab_vendi_ast_synth as pkg

        self.assertGreaterEqual(len(pkg.__all__), 59)
        for sym in (
            "AstFileProfile",
            "centered_order2_vendi_score",
            "extract_ast_file_profile",
            "run_unittest_chunk",
            "schedule_lpt_bounded_chunks",
        ):
            self.assertIn(sym, pkg.__all__)
            self.assertIsNotNone(getattr(pkg, sym))


if __name__ == "__main__":
    unittest.main()
