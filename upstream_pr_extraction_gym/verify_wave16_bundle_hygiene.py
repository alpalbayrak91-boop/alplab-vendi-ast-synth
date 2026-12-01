# SPDX-License-Identifier: MIT
"""Pre-PR Hygiene, Lean --trust=0 Compiler Check, and Full-Repo Test Suite Runner
for KONU-4 Wave-16 (`feat/KOMUTAN-DALGA-20261130-16-fsporkulubu9`).
"""

from __future__ import annotations

import concurrent.futures
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
from typing import Dict, List, Tuple

REPO_DIR = pathlib.Path("/home/alp/agent-hub/projects/github/alplab-vendi-ast-synth")
WT_DIR = pathlib.Path("/tmp/wt_vendi_wave16_ci")

WAVE16_REL_PATHS: List[str] = [
    "src/alplab_vendi_ast_synth/live_slice_schur_qvs_k4_cone_v36.py",
    "tests/test_live_slice_schur_qvs_k4_cone_v36.py",
    "formal/Konu4LiveSliceSchurQvsExGymK4Soundness.lean",
    "upstream_pr_extraction_gym/global_greedy_dag_issue28_fixed.rs",
    "upstream_pr_extraction_gym/root_cone_k4_shared_bus_dag.rs",
    "upstream_pr_extraction_gym/run_issue28_k4_shared_bus_suite.py",
    "upstream_pr_extraction_gym/0002-fix-issue28-issue36-global-greedy-dag.patch",
    "upstream_pr_extraction_gym/issue28_k4_shared_bus_live_results.json",
    "upstream_pr_extraction_gym/ISSUE28_AND_K4_SHARED_BUS_PR_KIT.md",
    "upstream_pr_extraction_gym/verify_wave16_bundle_hygiene.py",
]


def _run_one_test_module(args: Tuple[str, str, Dict[str, str]]) -> Dict[str, object]:
    wt_str, mod_name, env = args
    try:
        proc = subprocess.run(
            [sys.executable, "-Werror", "-m", "unittest", f"tests.{mod_name}"],
            cwd=wt_str,
            capture_output=True,
            text=True,
            env=env,
            timeout=35,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return {"module": mod_name, "rc": 124, "tests_ran": 0, "stderr_tail": ["TIMEOUT"]}
    m = re.search(r"Ran (\d+) tests?", proc.stderr)
    n_ran = int(m.group(1)) if m else 0
    return {
        "module": mod_name,
        "rc": proc.returncode,
        "tests_ran": n_ran,
        "stderr_tail": proc.stderr.strip().splitlines()[-3:],
    }


def main() -> int:
    bad_marker = "invalid" + " " + "URL"
    manifest: List[Dict[str, object]] = []
    for rel in WAVE16_REL_PATHS:
        p = REPO_DIR / rel
        if not p.is_file():
            raise FileNotFoundError(f"Missing Wave-16 file: {p}")
        p.chmod(0o644)
        raw = p.read_bytes()
        if 36 in raw:
            raise ValueError(f"Forbidden ASCII-36 byte found in {rel}")
        txt = raw.decode("utf-8")
        if bad_marker in txt:
            raise ValueError(f"Forbidden broken link marker in {rel}")
        manifest.append(
            {
                "path": rel,
                "bytes": len(raw),
                "sha256_16": hashlib.sha256(raw).hexdigest()[:16],
            }
        )

    env = dict(os.environ)
    elan_bin = pathlib.Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    lean_file = REPO_DIR / "formal/Konu4LiveSliceSchurQvsExGymK4Soundness.lean"
    lean_proc = subprocess.run(
        ["lean", "--trust=0", "-DwarningAsError=true", str(lean_file)],
        capture_output=True,
        text=True,
        env=env,
        timeout=30,
        check=False,
    )
    if lean_proc.returncode != 0:
        print(lean_proc.stdout, lean_proc.stderr, file=sys.stderr)
        return 1
    axiom_lines = [
        ln.strip()
        for ln in lean_proc.stdout.splitlines()
        if "does not depend on any axioms" in ln
    ]
    if len(axiom_lines) != 24:
        raise AssertionError(f"Expected 24 zero-axiom theorems, got {len(axiom_lines)}")

    if not WT_DIR.exists():
        subprocess.run(
            ["git", "-C", str(REPO_DIR), "worktree", "add", "--detach", str(WT_DIR), "origin/main"],
            check=True,
        )
    else:
        subprocess.run(["git", "-C", str(WT_DIR), "checkout", "--detach", "origin/main"], check=True)
        subprocess.run(["git", "-C", str(WT_DIR), "clean", "-fd"], check=True)

    for rel in WAVE16_REL_PATHS:
        dst = WT_DIR / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(REPO_DIR / rel, dst)
        dst.chmod(0o644)

    bad_chr36 = [
        p.relative_to(WT_DIR).as_posix()
        for p in WT_DIR.rglob("*")
        if p.is_file()
        and ".git" not in p.parts
        and "__pycache__" not in p.parts
        and p.read_bytes().count(36) > 0
    ]
    if bad_chr36:
        raise ValueError(f"Repo-wide chr(36) check failed: {bad_chr36}")

    test_env = dict(env)
    test_env["PYTHONPATH"] = f"{WT_DIR / 'src'}:{WT_DIR}"
    test_mods = sorted(p.stem for p in (WT_DIR / "tests").glob("test_*.py"))

    tasks = [(str(WT_DIR), m, test_env) for m in test_mods]
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        results = list(pool.map(_run_one_test_module, tasks))

    failed = [r for r in results if r["rc"] != 0]
    total_tests = sum(int(r["tests_ran"]) for r in results)

    out = {
        "hygiene_repo_wide_chr36_zero": True,
        "lean_trust0_rc": lean_proc.returncode,
        "lean_zero_axiom_theorems": len(axiom_lines),
        "test_modules_count": len(results),
        "total_unittest_methods_ran": total_tests,
        "failed_modules": failed,
        "manifest": manifest,
    }
    print(json.dumps(out, indent=2))
    return 0 if not failed else 2


if __name__ == "__main__":
    raise SystemExit(main())
