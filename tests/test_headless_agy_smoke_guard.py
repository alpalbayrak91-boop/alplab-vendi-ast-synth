# SPDX-License-Identifier: MIT
"""Unit & process-group timeout tests for headless_agy_smoke_guard (KIMI-A583CF2A8C)."""

from __future__ import annotations

import json
import os
import pathlib
import sys
import tempfile
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from alplab_vendi_ast_synth.headless_agy_smoke_guard import (
    ASTGuardExpr,
    DEFAULT_WAIT_MS_BEFORE_ASYNC,
    HeadlessAgyConfig,
    MAX_TIMEOUT_CEILING_SEC,
    clamp_timeout_ceiling,
    classify_agy_outcome,
    count_guards,
    run_builtin_smoke_suite,
    run_supervised_command,
    safe_transform,
    unsafe_strip_top_guard,
    _pid_is_zombie,
    vendi_ast_guard_smoke_gate,
)


def _gen_expr(seed: int, depth: int = 3) -> ASTGuardExpr:
    if depth <= 0:
        return ASTGuardExpr.var(f"v{seed % 7}")
    tag = seed % 4
    if tag == 0:
        return ASTGuardExpr.guard(_gen_expr(seed * 3 + 1, depth - 1), tag=f"g{depth}")
    if tag == 1:
        return ASTGuardExpr.app(
            _gen_expr(seed * 5 + 2, depth - 1),
            _gen_expr(seed * 7 + 3, depth - 1),
        )
    if tag == 2:
        return ASTGuardExpr.lam(f"p{depth}", _gen_expr(seed * 11 + 5, depth - 1))
    return ASTGuardExpr.guard(
        ASTGuardExpr.app(
            _gen_expr(seed + 1, depth - 1),
            ASTGuardExpr.var(f"x{seed % 5}"),
        ),
        tag="audit",
    )


class HeadlessAgySmokeGuardTests(unittest.TestCase):
    def test_wait_ms_and_ceiling_invariants(self) -> None:
        cfg = HeadlessAgyConfig(timeout_sec=999, wait_ms_before_async=DEFAULT_WAIT_MS_BEFORE_ASYNC).validated()
        self.assertEqual(cfg.timeout_sec, MAX_TIMEOUT_CEILING_SEC)
        self.assertEqual(cfg.wait_ms_before_async, 10000)
        self.assertEqual(clamp_timeout_ceiling(0), 420)
        self.assertEqual(clamp_timeout_ceiling(180), 180)
        with self.assertRaises(ValueError):
            HeadlessAgyConfig(wait_ms_before_async=0).validated()
        with self.assertRaises(ValueError):
            HeadlessAgyConfig(wait_ms_before_async=15000).validated()

    def test_ast_guard_preservation_pbt_300(self) -> None:
        for seed in range(300):
            expr = _gen_expr(seed, depth=4)
            transformed = safe_transform(expr, rename_suffix="_rw")
            self.assertEqual(count_guards(transformed), count_guards(expr))

    def test_vendi_ast_guard_gate_rejects_stripped_guard(self) -> None:
        inc = ASTGuardExpr.guard(ASTGuardExpr.lam("x", ASTGuardExpr.guard(ASTGuardExpr.var("x"))))
        good1 = safe_transform(inc, "_a")
        good2 = ASTGuardExpr.app(safe_transform(inc, "_b"), ASTGuardExpr.var("z"))
        bad = unsafe_strip_top_guard(inc)
        res = vendi_ast_guard_smoke_gate(inc, [good1, good2, bad], beam_size=2)
        self.assertEqual(res["incumbent_guards"], 2)
        self.assertEqual(res["rejected_guard_drop_count"], 1)
        self.assertEqual(res["selected_count"], 2)
        self.assertTrue(res["all_selected_preserve_guards"])
        self.assertGreater(res["vendi_score_vs1"], 1.0)

    def test_process_group_timeout_reaps_parent_and_grandchild(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            pid_file = pathlib.Path(tmpdir) / "grandchild.pid"
            code = (
                "import pathlib, subprocess, sys, time; "
                "child = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(30)']); "
                "pathlib.Path(sys.argv[1]).write_text(str(child.pid)); "
                "time.sleep(30)"
            )
            res = run_supervised_command(
                [sys.executable, "-c", code, str(pid_file)],
                timeout_sec=0.45,
                wait_ms_before_async=10000,
                kill_grace_sec=0.2,
            )
            self.assertFalse(res["ok"])
            self.assertTrue(res["timed_out"])
            self.assertEqual(res["root_cause_code"], "WALL_CLOCK_TIMEOUT_PGKILL")
            self.assertFalse(res["cleanup"]["pgid_alive_after_cleanup"])
            self.assertTrue(len(res["cleanup"]["signals_sent"]) >= 1)
            if pid_file.exists():
                grandchild_pid = int(pid_file.read_text().strip())
                try:
                    os.kill(grandchild_pid, 0)
                except ProcessLookupError:
                    pass
                else:
                    self.assertTrue(_pid_is_zombie(grandchild_pid))

    def test_rc3_print_timeout_classification(self) -> None:
        code, detail = classify_agy_outcome(
            3,
            False,
            "",
            "[agy] print timeout after 7m0s with turn in progress; returning partial output",
        )
        self.assertEqual(code, "PRINT_TIMEOUT_RC3")
        self.assertIn("print-timeout", detail)

    def test_opsec_chr36_and_secret_path_blocked(self) -> None:
        bad_chr36 = "echo " + chr(36) + "HOME"
        r1 = run_supervised_command([sys.executable, "-c", bad_chr36], timeout_sec=5.0)
        self.assertFalse(r1["ok"])
        self.assertEqual(r1["root_cause_code"], "OPSEC_KURAL3_CHR36")

        r2 = run_supervised_command([sys.executable, "-c", "open('/root/.ssh/id_rsa')"], timeout_sec=5.0)
        self.assertFalse(r2["ok"])
        self.assertEqual(r2["root_cause_code"], "OPSEC_KURAL7_SECRET_PATH")

    def test_builtin_smoke_receipt_generation(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            out = pathlib.Path(tmpdir) / "receipt.json"
            payload = run_builtin_smoke_suite(verify_pg17=False, receipt_out=out)
            self.assertEqual(payload["exit_code"], 0)
            self.assertTrue(out.is_file())
            parsed = json.loads(out.read_text(encoding="utf-8"))
            self.assertEqual(parsed["is_id"], "IS-AWEBGEM-AFE1BE")
            self.assertEqual(parsed["wait_ms_before_async"], 10000)
            self.assertEqual(parsed["timeout_ceiling_sec"], 420)


if __name__ == "__main__":
    unittest.main()
