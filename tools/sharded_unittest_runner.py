#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (gugilokan7@gmail.com)
# SPDX-License-Identifier: MIT
"""Zero-dependency sharded unittest runner with Linux fork module pre-loading.

Splits alplab-vendi-ast-synth/tests/test_*.py into bounded N-file groups
(default 3 files per group) so each group finishes well inside the 30s MCP
sandbox budget, while supporting Linux fork pre-loading to amortize the
eager package import (~6-11s across 108 submodules) across worker processes.
"""

from __future__ import annotations

import argparse
import json
import multiprocessing
import os
import pathlib
import sys
import time
import unittest
from typing import Any


REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
TESTS_DIR = REPO_ROOT / "tests"
SRC_DIR = REPO_ROOT / "src"


def _ensure_repo_paths() -> None:
    for p in (str(SRC_DIR), str(REPO_ROOT)):
        if p not in sys.path:
            sys.path.insert(0, p)


def discover_test_files(tests_dir: pathlib.Path = TESTS_DIR) -> list[str]:
    """Return sorted basenames of all test_*.py files under tests_dir."""
    return sorted(p.name for p in tests_dir.glob("test_*.py") if p.is_file())


def partition_groups(files: list[str], group_size: int = 3) -> list[list[str]]:
    """Deterministically partition sorted test files into groups of size <= group_size."""
    if group_size <= 0:
        raise ValueError("group_size must be >= 1")
    return [files[i : i + group_size] for i in range(0, len(files), group_size)]


class _TimedResult(unittest.TestResult):
    def __init__(self) -> None:
        super().__init__()
        self.per_test_s: dict[str, float] = {}
        self._t0: float = 0.0

    def startTest(self, test: unittest.TestCase) -> None:
        super().startTest(test)
        self._t0 = time.perf_counter()

    def stopTest(self, test: unittest.TestCase) -> None:
        dt = time.perf_counter() - self._t0
        self.per_test_s[test.id().split(".")[-1]] = round(dt, 4)
        super().stopTest(test)


def run_single_test_file(filename: str, tests_dir: pathlib.Path = TESTS_DIR) -> dict[str, Any]:
    """Load and run one unittest file and return structured PASS/FAIL timings."""
    _ensure_repo_paths()
    t_load0 = time.perf_counter()
    loader = unittest.TestLoader()
    suite = loader.discover(str(tests_dir), pattern=filename)
    load_s = time.perf_counter() - t_load0

    res = _TimedResult()
    t_run0 = time.perf_counter()
    suite.run(res)
    run_s = time.perf_counter() - t_run0

    failures = [f"{t.id()}: {tb.splitlines()[-1]}" for t, tb in res.failures]
    errors = [f"{t.id()}: {tb.splitlines()[-1]}" for t, tb in res.errors]
    passed = res.testsRun - len(res.failures) - len(res.errors) - len(res.skipped)
    return {
        "file": filename,
        "run": res.testsRun,
        "pass": passed,
        "fail": len(res.failures),
        "err": len(res.errors),
        "skip": len(res.skipped),
        "status": "PASS" if (res.testsRun > 0 and not failures and not errors) else ("EMPTY" if res.testsRun == 0 else "FAIL"),
        "load_s": round(load_s, 4),
        "run_s": round(run_s, 4),
        "per_test_s": res.per_test_s,
        "defects": failures + errors,
    }


def run_file_group(
    files: list[str],
    tests_dir: pathlib.Path = TESTS_DIR,
    preload_pkg: bool = True,
    workers: int = 1,
) -> dict[str, Any]:
    """Run a group of test files, optionally pre-loading alplab_vendi_ast_synth before fork."""
    _ensure_repo_paths()
    t_wall0 = time.perf_counter()
    pkg_import_s = 0.0
    if preload_pkg:
        t_imp0 = time.perf_counter()
        import alplab_vendi_ast_synth  # noqa: F401

        pkg_import_s = time.perf_counter() - t_imp0

    if workers > 1 and len(files) > 1 and hasattr(os, "fork"):
        ctx = multiprocessing.get_context("fork")
        with ctx.Pool(processes=min(workers, len(files))) as pool:
            records = pool.starmap(run_single_test_file, [(fn, tests_dir) for fn in files])
    else:
        records = [run_single_test_file(fn, tests_dir) for fn in files]

    wall_s = time.perf_counter() - t_wall0
    tot_run = sum(r["run"] for r in records)
    tot_pass = sum(r["pass"] for r in records)
    tot_fail = sum(r["fail"] for r in records)
    tot_err = sum(r["err"] for r in records)
    return {
        "files": list(files),
        "workers": workers,
        "pkg_import_s": round(pkg_import_s, 4),
        "wall_s": round(wall_s, 4),
        "total_run": tot_run,
        "total_pass": tot_pass,
        "total_fail": tot_fail,
        "total_err": tot_err,
        "status": "PASS" if (tot_run > 0 and tot_fail == 0 and tot_err == 0) else "FAIL",
        "records": records,
    }


def format_markdown_table(summary: dict[str, Any]) -> str:
    lines = [
        "| Dosya | Test | PASS | FAIL | ERR | Load (s) | Run (s) | Durum |",
        "|---|---:|---:|---:|---:|---:|---:|---|",
    ]
    for r in summary["records"]:
        lines.append(
            f"| `{r['file']}` | {r['run']} | {r['pass']} | {r['fail']} | {r['err']} | {r['load_s']:.4f} | {r['run_s']:.4f} | {r['status']} |"
        )
    lines.append(
        f"| **TOPLAM** | **{summary['total_run']}** | **{summary['total_pass']}** | **{summary['total_fail']}** | **{summary['total_err']}** | - | **{summary['wall_s']:.4f}** | **{summary['status']}** |"
    )
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Sharded unittest runner for alplab-vendi-ast-synth")
    parser.add_argument("--group-size", type=int, default=3)
    parser.add_argument("--group-index", type=int, default=0)
    parser.add_argument("--files", nargs="*", default=None)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--no-preload", action="store_true")
    parser.add_argument("--list-groups", action="store_true")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)

    all_files = discover_test_files()
    groups = partition_groups(all_files, group_size=args.group_size)
    if args.list_groups:
        payload = {
            "total_files": len(all_files),
            "group_size": args.group_size,
            "group_count": len(groups),
            "groups": groups,
        }
        print(json.dumps(payload, indent=2))
        return 0

    target = args.files if args.files else groups[args.group_index]
    summary = run_file_group(
        target,
        preload_pkg=not args.no_preload,
        workers=args.workers,
    )
    if args.json:
        print(json.dumps(summary, indent=2))
    else:
        print(f"pkg_import_s={summary['pkg_import_s']:.4f} wall_s={summary['wall_s']:.4f}")
        print(format_markdown_table(summary))
    return 0 if summary["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
