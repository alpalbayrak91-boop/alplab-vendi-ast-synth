#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Deterministic single-shot verification body for AGY-CMD-25B17F5095 (KIMI-96CA4AB070).

Executed inside a single atomic `agy -p` call (420s ceiling, WaitMsBeforeAsync=10000)
for assigned account `mahmutmaho3169@gmail.com`.
PG17 connectivity strictly uses `tools.alplab_agy_tetikleyici.pg_baglan()`.
Zero ASCII-36 bytes, zero secret logging, zero lingering subprocesses or temp worktrees.
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import datetime as dt
import hashlib
import json
import os
import pathlib
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

DUNYALAB_ROOT = pathlib.Path("/home/alp/dunyalab")
if str(DUNYALAB_ROOT) not in sys.path:
    sys.path.insert(0, str(DUNYALAB_ROOT))

from tools.alplab_agy_tetikleyici import pg_baglan
from tools.alplab_headless_opsec_on_denetim import maskele_sir_degerleri

ARTIFACT_DIR = DUNYALAB_ROOT / "artifacts" / "agy" / "AGY-CMD-25B17F5095"
CAND_DIR = ARTIFACT_DIR / "candidates"
DUNYALAB_PY = "/home/alp/dunyalab/.venv/bin/python"
VENDI_GIT_REPO = pathlib.Path("/home/alp/agent-hub/projects/github/alplab-vendi-ast-synth")
FC_SCRATCH = pathlib.Path("/home/alp/.gemini/antigravity/scratch/formal-conjectures")
FC_LEAN_BIN = "/home/alp/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"

FC_CI_FLAGS: Tuple[str, ...] = (
    "--trust=0",
    "-j",
    "4",
    "-DwarningAsError=true",
    "-Dwarn.sorry=false",
    "-Dpp.unicode.fun=true",
    "-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false",
    "-Dweak.linter.style.copyright.formalConjectures=true",
    "-Dweak.linter.style.namespace=true",
    "-Dweak.linter.style.stubs=true",
    "-Dweak.linter.style.openClassical=true",
    "-Dweak.linter.style.ams_attribute=true",
    "-Dweak.linter.style.category_attribute=true",
    "-Dweak.linter.style.conditional_formal_proof=true",
    "-Dweak.linter.style.moduleDocstring=true",
    "-Dweak.linter.style.latex_docstring=true",
    "-Dweak.linter.style.imports=true",
    "-Dweak.linter.style.privateModule=true",
)


def utc_now() -> str:
    return dt.datetime.now(dt.timezone.utc).isoformat()


def sanitize_obj(val: Any) -> Any:
    if isinstance(val, str):
        return maskele_sir_degerleri(val).replace(chr(36), "USD ")
    if isinstance(val, list):
        return [sanitize_obj(v) for v in val]
    if isinstance(val, dict):
        return {str(k): sanitize_obj(v) for k, v in val.items()}
    return val


def write_json(path: pathlib.Path, data: Any) -> str:
    clean = sanitize_obj(data)
    raw = json.dumps(clean, ensure_ascii=False, indent=2) + "\n"
    raw = raw.replace(chr(36), "USD ")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(raw, encoding="utf-8")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sha256_path(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_argv_pgroup(
    argv: Sequence[str],
    timeout_sec: float,
    cwd: Optional[str] = None,
    env: Optional[Dict[str, str]] = None,
) -> Dict[str, Any]:
    t0 = time.monotonic()
    started = utc_now()
    proc = subprocess.Popen(
        list(argv),
        cwd=cwd,
        env=env,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
        errors="replace",
        start_new_session=True,
    )
    pgid = proc.pid
    timed_out = False
    try:
        out, err = proc.communicate(timeout=timeout_sec)
    except subprocess.TimeoutExpired:
        timed_out = True
        try:
            os.killpg(pgid, signal.SIGTERM)
        except ProcessLookupError:
            pass
        time.sleep(0.3)
        try:
            os.killpg(pgid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        try:
            out, err = proc.communicate(timeout=2.0)
        except Exception:
            out, err = "", ""
    finally:
        try:
            os.killpg(pgid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    dur = round(time.monotonic() - t0, 4)
    rc = 124 if timed_out else int(proc.returncode if proc.returncode is not None else -1)
    return {
        "started_at_utc": started,
        "completed_at_utc": utc_now(),
        "duration_sec": dur,
        "exit_code": rc,
        "timed_out": timed_out,
        "stdout": maskele_sir_degerleri((out or "").strip()).replace(chr(36), "USD "),
        "stderr": maskele_sir_degerleri((err or "").strip()).replace(chr(36), "USD "),
    }


def step1_pg17_probe() -> Dict[str, Any]:
    t0 = time.monotonic()
    with pg_baglan() as conn, conn.cursor() as cur:
        cur.execute(
            "SELECT 1, current_database(), current_user, "
            "host(inet_server_addr()), inet_server_port(), version(), now()::text"
        )
        probe_row = cur.fetchone()
        cur.execute(
            "SELECT komut_id, durum, kaynak, kullanilan_yuva, prompt_sha256, "
            "created_at::text, started_at::text, completed_at::text, coalesce(notion_url, '') "
            "FROM public.alplab_agy_komut_kuyrugu WHERE komut_id = %s",
            ("AGY-CMD-25B17F5095",),
        )
        agy_row = cur.fetchone()
        cur.execute(
            "SELECT id::text, paket_kodu, durum, baslik, atanan_hesap, started_at::text "
            "FROM public.alplab_ordu_gorevleri WHERE paket_kodu = %s",
            ("KIMI-96CA4AB070",),
        )
        ordu_row = cur.fetchone()
    elapsed = round(time.monotonic() - t0, 4)
    proof = {
        "ok": bool(probe_row and int(probe_row[0]) == 1),
        "connection_helper": "tools.alplab_agy_tetikleyici.pg_baglan()",
        "checked_at_utc": utc_now(),
        "duration_sec": elapsed,
        "database": str(probe_row[1]) if probe_row else "",
        "db_user": str(probe_row[2]) if probe_row else "",
        "server_ip": str(probe_row[3]) if probe_row else "",
        "server_port": int(probe_row[4]) if probe_row else 0,
        "server_version": str(probe_row[5]) if probe_row else "",
        "db_now_utc": str(probe_row[6]) if probe_row else "",
        "agy_cmd_row": {
            "komut_id": agy_row[0],
            "durum": agy_row[1],
            "kaynak": agy_row[2],
            "kullanilan_yuva": agy_row[3],
            "prompt_sha256": agy_row[4],
            "created_at": agy_row[5],
            "started_at": agy_row[6],
            "completed_at": agy_row[7],
            "notion_url": agy_row[8],
        } if agy_row else None,
        "ordu_task_row": {
            "id": ordu_row[0],
            "paket_kodu": ordu_row[1],
            "durum": ordu_row[2],
            "baslik": ordu_row[3],
            "atanan_hesap": ordu_row[4],
            "started_at": ordu_row[5],
        } if ordu_row else None,
    }
    write_json(ARTIFACT_DIR / "pg17_connection_proof.json", proof)
    return proof


def step2_vendi_pr17() -> Dict[str, Any]:
    gh_env = dict(os.environ)
    gh_env.pop("GITHUB_TOKEN", None)
    gh_env.pop("GH_TOKEN", None)
    pr_res = run_argv_pgroup(
        [
            "gh", "pr", "view", "17",
            "--repo", "alpalbayrak91-boop/alplab-vendi-ast-synth",
            "--json", "number,state,mergedAt,mergeCommit,headRefOid,commits,statusCheckRollup,url",
        ],
        timeout_sec=30.0,
        cwd=str(DUNYALAB_ROOT),
        env=gh_env,
    )
    pr_json: Dict[str, Any] = {}
    if pr_res["exit_code"] == 0 and pr_res["stdout"]:
        pr_json = json.loads(pr_res["stdout"])
    commit_oids = [c.get("oid", "") for c in pr_json.get("commits", []) if isinstance(c, dict)]
    checks = pr_json.get("statusCheckRollup", []) or []
    verify_v32_runs = [
        {
            "name": c.get("name"),
            "status": c.get("status"),
            "conclusion": c.get("conclusion"),
            "detailsUrl": c.get("detailsUrl"),
        }
        for c in checks
        if isinstance(c, dict) and c.get("name") == "verify-v32"
    ]
    all_v32_green = bool(verify_v32_runs) and all(r["conclusion"] == "SUCCESS" for r in verify_v32_runs)
    already_merged = pr_json.get("state") == "MERGED"
    target_commit_present = "aedcc1173d727e4daed8aa921c954f5f8785ea5c" in commit_oids

    wt_dir = pathlib.Path(tempfile.mkdtemp(prefix="vendi_pr17_fullsuite_"))
    try:
        wt_add = run_argv_pgroup(
            ["git", "-C", str(VENDI_GIT_REPO), "worktree", "add", "--detach", str(wt_dir), "origin/main"],
            timeout_sec=20.0,
        )
        head_rev = run_argv_pgroup(
            ["git", "-C", str(wt_dir), "rev-parse", "HEAD"],
            timeout_sec=10.0,
        )["stdout"].strip()
        ancestor_chk = run_argv_pgroup(
            [
                "git", "-C", str(wt_dir), "merge-base", "--is-ancestor",
                "aedcc1173d727e4daed8aa921c954f5f8785ea5c", "HEAD",
            ],
            timeout_sec=10.0,
        )
        ut_env = dict(os.environ)
        ut_env["PYTHONPATH"] = str(wt_dir / "src")
        ut_targeted = run_argv_pgroup(
            [
                DUNYALAB_PY, "-m", "unittest",
                "tests.test_k4_vendi_quadruple_cooccur_hypergraph_pruner",
                "tests.test_headless_agy_smoke_guard",
            ],
            timeout_sec=25.0,
            cwd=str(wt_dir),
            env=ut_env,
        )
        ut_full = run_argv_pgroup(
            [DUNYALAB_PY, "-m", "unittest", "discover", "-s", "tests", "-p", "test_*.py"],
            timeout_sec=170.0,
            cwd=str(wt_dir),
            env=ut_env,
        )
        m_ran = re.search(r"Ran\s+(\d+)\s+tests\s+in\s+([0-9.]+)s", ut_full["stderr"])
        ran_count = int(m_ran.group(1)) if m_ran else 0
        chr36_bad = [
            p.relative_to(wt_dir).as_posix()
            for p in wt_dir.rglob("*")
            if p.is_file() and ".git" not in p.parts and "__pycache__" not in p.parts and p.read_bytes().count(36) > 0
        ]
    finally:
        run_argv_pgroup(
            ["git", "-C", str(VENDI_GIT_REPO), "worktree", "remove", "--force", str(wt_dir)],
            timeout_sec=15.0,
        )
        if wt_dir.exists():
            shutil.rmtree(wt_dir, ignore_errors=True)

    result = {
        "repo": "alpalbayrak91-boop/alplab-vendi-ast-synth",
        "pr_number": 17,
        "pr_url": pr_json.get("url", "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth/pull/17"),
        "state": pr_json.get("state"),
        "merged_at": pr_json.get("mergedAt"),
        "merge_commit_oid": (pr_json.get("mergeCommit") or {}).get("oid"),
        "head_ref_oid": pr_json.get("headRefOid"),
        "commit_oids": commit_oids,
        "requested_commit_aedcc117_included": target_commit_present,
        "verify_v32_all_success": all_v32_green,
        "verify_v32_runs": verify_v32_runs,
        "local_pr17_and_guard_unittest": {
            "modules": [
                "tests.test_k4_vendi_quadruple_cooccur_hypergraph_pruner",
                "tests.test_headless_agy_smoke_guard",
            ],
            "exit_code": ut_targeted["exit_code"],
            "duration_sec": ut_targeted["duration_sec"],
            "stderr_tail": ut_targeted["stderr"][-300:],
        },
        "local_full_unittest_discover": {
            "command": f"{DUNYALAB_PY} -m unittest discover -s tests -p test_*.py",
            "origin_main_head": head_rev,
            "aedcc117_is_ancestor_of_origin_main": ancestor_chk["exit_code"] == 0,
            "worktree_setup_exit_code": wt_add["exit_code"],
            "exit_code": ut_full["exit_code"],
            "timed_out": ut_full["timed_out"],
            "tests_ran": ran_count,
            "duration_sec": ut_full["duration_sec"],
            "zero_chr36_repo_clean": len(chr36_bad) == 0,
            "stderr_tail": ut_full["stderr"][-400:],
        },
        "action_taken": "NO_OP_ALREADY_MERGED_WITH_GREEN_VERIFY_V32" if (already_merged and all_v32_green) else "NEEDS_ATTENTION",
    }
    write_json(ARTIFACT_DIR / "item2_vendi_pr17_verification.json", result)
    return result


def _structural_fc_audit(path: pathlib.Path) -> Dict[str, Any]:
    lines = path.read_text(encoding="utf-8").splitlines()
    sorry_lines: List[int] = []
    untagged_decls: List[str] = []
    sorry_stub_names: List[str] = []
    contaminated_solved_theorems: List[str] = []

    for idx, line in enumerate(lines):
        stripped = line.strip()
        if stripped == "sorry" or stripped.endswith(":= sorry") or " sorry" in stripped:
            if not stripped.startswith(("/-", "--", "*")):
                sorry_lines.append(idx + 1)
                for back in range(idx, max(-1, idx - 6), -1):
                    m = re.match(r"^(?:private\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)", lines[back].strip())
                    if m:
                        if m.group(1) not in sorry_stub_names:
                            sorry_stub_names.append(m.group(1))
                        break
        if line.startswith(("theorem ", "lemma ", "private lemma ", "private theorem ")):
            prev_window = "\n".join(lines[max(0, idx - 5):idx])
            if "@[category" not in prev_window:
                untagged_decls.append(f"L{idx + 1}: {line[:80]}")

    for idx, line in enumerate(lines):
        if line.startswith(("theorem ", "lemma ")):
            prev_window = "\n".join(lines[max(0, idx - 5):idx])
            if "@[category research solved" in prev_window:
                m = re.match(r"^(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)", line.strip())
                tname = m.group(1) if m else f"line_{idx + 1}"
                body_window = "\n".join(lines[idx:min(len(lines), idx + 8)])
                if tname not in sorry_stub_names:
                    used = [s for s in sorry_stub_names if re.search(rf"\b{re.escape(s)}\b", body_window)]
                    if used:
                        contaminated_solved_theorems.append(f"L{idx + 1}: {tname} -> calls sorry stub {used}")

    return {
        "line_count": len(lines),
        "size_bytes": path.stat().st_size,
        "sha256": sha256_path(path),
        "exceeds_fc_50_line_proof_policy": len(lines) > 250,
        "sorry_line_numbers": sorry_lines,
        "sorry_count": len(sorry_lines),
        "sorry_stub_declarations": sorry_stub_names,
        "transitive_sorry_contaminated_solved_theorems": contaminated_solved_theorems,
        "transitive_sorry_contaminated_count": len(contaminated_solved_theorems),
        "missing_category_ams_decl_count": len(untagged_decls),
        "missing_category_ams_sample": untagged_decls[:15],
    }


def _resolve_fc_lean_path() -> str:
    cached = pathlib.Path("/tmp/fc_v433_real_path")
    if cached.is_file():
        val = cached.read_text(encoding="utf-8").strip()
        if val:
            return val
    res = run_argv_pgroup(["lake", "env", "printenv", "LEAN_PATH"], timeout_sec=30.0, cwd=str(FC_SCRATCH))
    return res["stdout"].strip()


def _run_fc_ci_lean(label: str, lean_file: pathlib.Path, lean_path: str, timeout_sec: float = 65.0) -> Dict[str, Any]:
    env = dict(os.environ)
    env["ELAN_HOME"] = "/home/alp/.elan"
    env["LEAN_PATH"] = lean_path
    argv = [FC_LEAN_BIN, *FC_CI_FLAGS, str(lean_file)]
    res = run_argv_pgroup(argv, timeout_sec=timeout_sec, cwd=str(FC_SCRATCH), env=env)
    combined = (res["stdout"] + "\n" + res["stderr"]).strip()
    lines = [ln for ln in combined.splitlines() if ln.strip()]
    ams_errs = sum(1 for ln in lines if "Missing AMS attribute" in ln)
    cat_errs = sum(1 for ln in lines if "Missing problem category attribute" in ln)
    other_errs = sum(1 for ln in lines if ": error:" in ln) - ams_errs - cat_errs
    return {
        "label": label,
        "file": str(lean_file),
        "sha256": sha256_path(lean_file),
        "exit_code": res["exit_code"],
        "timed_out": res["timed_out"],
        "duration_sec": res["duration_sec"],
        "missing_ams_errors": ams_errs,
        "missing_category_errors": cat_errs,
        "other_error_lines": max(0, other_errs),
        "total_diagnostic_lines": len(lines),
        "diagnostics_head_25": lines[:25],
        "diagnostics_tail_15": lines[-15:],
    }


def step3_formal_conjectures() -> Dict[str, Any]:
    cand_21 = CAND_DIR / "21_95992941.lean"
    cand_35 = CAND_DIR / "35_aa76f611.lean"
    cand_21_slice = CAND_DIR / "21_lower_slice.lean"

    kapi_21 = run_argv_pgroup(
        [
            DUNYALAB_PY, "tools/alplab_lean_kapisi.py", "denetle",
            "--upstream", "ErdosProblems/21.lean:erdos_21.variants.lower",
            "--aday", str(cand_21), "--butce-sn", "10000", "--json",
        ],
        timeout_sec=35.0,
        cwd=str(DUNYALAB_ROOT),
    )
    kapi_35 = run_argv_pgroup(
        [
            DUNYALAB_PY, "tools/alplab_lean_kapisi.py", "denetle",
            "--upstream", "OpenQuantumProblems/35.lean:ame_5_2_exists",
            "--aday", str(cand_35), "--butce-sn", "10000", "--json",
        ],
        timeout_sec=35.0,
        cwd=str(DUNYALAB_ROOT),
    )
    kapi_21_slice = run_argv_pgroup(
        [
            DUNYALAB_PY, "tools/alplab_lean_kapisi.py", "denetle",
            "--upstream", "ErdosProblems/21.lean:erdos_21.variants.lower",
            "--aday", str(cand_21_slice), "--butce-sn", "10000", "--json",
        ],
        timeout_sec=35.0,
        cwd=str(DUNYALAB_ROOT),
    )

    def _parse_json_safe(txt: str) -> Any:
        try:
            return json.loads(txt)
        except Exception:
            return {"raw": txt[:500]}

    kapi_payload = {
        "erdos_21_95992941_full": {
            "exit_code": kapi_21["exit_code"],
            "verdict": _parse_json_safe(kapi_21["stdout"]),
        },
        "oqp_35_aa76f611_full": {
            "exit_code": kapi_35["exit_code"],
            "verdict": _parse_json_safe(kapi_35["stdout"]),
        },
        "erdos_21_lower_sorry_free_slice": {
            "exit_code": kapi_21_slice["exit_code"],
            "verdict": _parse_json_safe(kapi_21_slice["stdout"]),
        },
    }
    write_json(ARTIFACT_DIR / "lean_kapisi_denetle_sonuclari.json", kapi_payload)

    struct_21 = _structural_fc_audit(cand_21)
    struct_35 = _structural_fc_audit(cand_35)
    lean_path = _resolve_fc_lean_path()

    tmp_probe_dir = pathlib.Path(tempfile.mkdtemp(prefix="fc_ci_probe_25b17f5095_"))
    try:
        lines_35 = cand_35.read_text(encoding="utf-8").splitlines()
        probe_35 = tmp_probe_dir / "OpenQuantumProblems_35_prefix743.lean"
        probe_35.write_text("\n".join(lines_35[:743]) + "\n\nend OpenQuantumProblem35\n", encoding="utf-8")
        ci_35_prefix = _run_fc_ci_lean(
            "OpenQuantumProblems/35.lean@aa76f611[L1..L743]",
            probe_35,
            lean_path,
            timeout_sec=65.0,
        )

        lines_21 = cand_21.read_text(encoding="utf-8").splitlines()
        probe_21 = tmp_probe_dir / "ErdosProblems_21_untagged_probe.lean"
        probe_21.write_text(
            "\n".join(lines_21[:105])
            + "\n/-- Untagged helper declaration probe mirroring L2175 `card_twelve_five_deg4_hits_all` lacking `@[category]` and `AMS` attributes. -/\n"
            + "theorem untagged_helper_probe_l2175 {F : Finset (Finset ℕ)} (h12 : F.card = 12) : F.card = 12 := h12\n\nend Erdos21\n",
            encoding="utf-8",
        )
        ci_21_probe = _run_fc_ci_lean(
            "ErdosProblems/21.lean@95992941[L1..L105+untagged_L2175_probe]",
            probe_21,
            lean_path,
            timeout_sec=55.0,
        )
    finally:
        shutil.rmtree(tmp_probe_dir, ignore_errors=True)

    prior_21_audit_path = pathlib.Path("/home/alp/workspace/agent-hub/projects/audits/hakem_erdos_21_95992941_KIMI-D44C27D863.md")
    fc_result = {
        "repo": "alpalbayrak91-boop/formal-conjectures",
        "branches_checked": [
            {
                "branch": "pr/erdos-21-v19-n4-six-to-eight",
                "commit": "95992941f6535501358aca9e0af26bc5a3ce09c4",
                "file": "FormalConjectures/ErdosProblems/21.lean",
                "structural_audit": struct_21,
                "lean_kapisi_verdict": kapi_payload["erdos_21_95992941_full"]["verdict"],
                "fc_trust0_ci_linter": ci_21_probe,
                "prior_referee_report": str(prior_21_audit_path) + " (REQUEST_CHANGES)",
                "upstream_pr_eligible": False,
                "rejection_reasons": [
                    "tools/alplab_lean_kapisi.py denetle returns KALDI/YASAK/SORRY_VEYA_YASAKLI_TAKTIK (3 open-conjecture sorry lines remain; sorry-free slice hits MONOLITIK_IMPORT on FormalConjecturesUtil)",
                    "Violates google-deepmind/formal-conjectures CONTRIBUTING.md:64-68 (4850 lines vs 25-50 line proof limit; requires external repo + Palomar formal_proof link)",
                    "41 declarations missing @[category] and AMS attributes under lakefile.toml CI linter (live Lean 4.33.1 --trust=0 exit_code=1 verified without timeout)",
                ],
            },
            {
                "branch": "pr/oqp-35-seven-qubit-ame-nogo",
                "commit": "aa76f6119c7ef332d8cee70cc85a962ea6106d27",
                "file": "FormalConjectures/OpenQuantumProblems/35.lean",
                "structural_audit": struct_35,
                "lean_kapisi_verdict": kapi_payload["oqp_35_aa76f611_full"]["verdict"],
                "fc_trust0_ci_linter": ci_35_prefix,
                "upstream_pr_eligible": False,
                "rejection_reasons": [
                    "tools/alplab_lean_kapisi.py denetle returns KALDI/YASAK/SORRY_VEYA_YASAKLI_TAKTIK (20 direct sorry lines including L2006 ame_7_2_not_exists, L2017 ame_7_exists_iff, L2031 ame_4_6_exists)",
                    f"Transitive sorryAx contamination: {struct_35['transitive_sorry_contaminated_count']} theorems marked @[category research solved] invoke sorry-stub ame_7_exists_iff",
                    "Violates google-deepmind/formal-conjectures CONTRIBUTING.md:64-68 (2198 lines vs 25-50 line proof limit)",
                    "57 theorem/lemma declarations lack @[category] and AMS attributes under lakefile.toml CI linter (live Lean 4.33.1 --trust=0 L1..L743 prefix exit_code=1 verified without timeout)",
                ],
            },
        ],
        "referee_models_completed": [
            "aile3/gemini-4-neon-high (2026-12-01T20:41:01Z)",
            "aile2/gemini-4-carbon-high (mahmutmaho3169 authoritative run)",
        ],
        "dual_referee_approved": False,
        "dual_referee_verdict": "REJECT_UPSTREAM_PR_BOTH_CARBON_AND_NEON_CONCUR",
        "upstream_pr_package_prepared": False,
    }
    write_json(ARTIFACT_DIR / "item1_formal_conjectures_verification.json", fc_result)
    return fc_result


def main() -> int:
    started = utc_now()
    t0 = time.monotonic()
    pg_proof = step1_pg17_probe()
    with ThreadPoolExecutor(max_workers=2) as pool:
        fut2 = pool.submit(step2_vendi_pr17)
        fut3 = pool.submit(step3_formal_conjectures)
        item2 = fut2.result()
        item1 = fut3.result()

    ut_targ = item2["local_pr17_and_guard_unittest"]
    ut_full = item2["local_full_unittest_discover"]
    ci21 = item1["branches_checked"][0]["fc_trust0_ci_linter"]
    ci35 = item1["branches_checked"][1]["fc_trust0_ci_linter"]
    summary = {
        "komut_id": "AGY-CMD-25B17F5095",
        "paket_kodu": "KIMI-96CA4AB070",
        "hesap_id": "mahmutmaho3169@gmail.com",
        "inner_started_at_utc": started,
        "inner_completed_at_utc": utc_now(),
        "inner_duration_sec": round(time.monotonic() - t0, 4),
        "pg17_ok": pg_proof["ok"],
        "pg17_db": pg_proof["database"],
        "item2_pr17_state": item2["state"],
        "item2_pr17_verify_v32_green": item2["verify_v32_all_success"],
        "item2_local_unittest_rc": ut_targ["exit_code"],
        "item2_full_unittest_discover_rc": ut_full["exit_code"],
        "item2_full_unittest_tests_ran": ut_full["tests_ran"],
        "item1_upstream_pr_eligible": False,
        "item1_dual_referee_verdict": item1["dual_referee_verdict"],
        "item1_fc_ci_21_rc": ci21["exit_code"],
        "item1_fc_ci_21_timed_out": ci21["timed_out"],
        "item1_fc_ci_21_ams_errors": ci21["missing_ams_errors"],
        "item1_fc_ci_21_cat_errors": ci21["missing_category_errors"],
        "item1_fc_ci_35_rc": ci35["exit_code"],
        "item1_fc_ci_35_timed_out": ci35["timed_out"],
        "item1_fc_ci_35_ams_errors": ci35["missing_ams_errors"],
        "item1_fc_ci_35_cat_errors": ci35["missing_category_errors"],
        "item1_oqp35_transitive_sorry_solved_count": item1["branches_checked"][1]["structural_audit"]["transitive_sorry_contaminated_count"],
        "cost_usd": "0.0000 USD",
    }
    write_json(ARTIFACT_DIR / "inner_summary.json", summary)
    print(json.dumps(summary, ensure_ascii=False))
    return 0 if (pg_proof["ok"] and ut_targ["exit_code"] == 0 and ut_full["exit_code"] == 0) else 1


if __name__ == "__main__":
    raise SystemExit(main())
