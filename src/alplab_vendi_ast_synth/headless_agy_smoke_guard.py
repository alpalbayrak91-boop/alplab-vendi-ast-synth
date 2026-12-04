# SPDX-License-Identifier: MIT
"""Atomic Headless agy -p 420s Supervisor & AST Guard Vendi Smoke Gate (KONU-4 / IS-AWEBGEM-AFE1BE).

Resolves:
  1. YARIM_KIRIK dd0d02e536bd1433 (Headless single-shot agy -p execution with 420s ceiling,
     explicit WaitMsBeforeAsync=10000 contract, POSIX process-group SIGTERM->SIGKILL cleanup on
     timeout, deterministic root-cause classification, and canonical pg_baglan() PG17 probe).
  2. IS-AWEBGEM-AFE1BE (AST-safe transformation guard preservation paired with Vendi diversity
     beam selection so synthesized AST candidates never drop meta-audit Guard nodes).

KURAL-3 & KURAL-7/8 compliant: zero ASCII-36 bytes, argv-only shell=False execution, SHA-256
screen against forbidden accounts.
"""

from __future__ import annotations

import argparse
import dataclasses
import datetime as dt
import errno
import hashlib
import json
import math
import os
import pathlib
import re
import signal
import subprocess
import sys
import time
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

OPERATOR_ID = "OP-K4-HEADLESS-AGY-AST-GUARD-SMOKE-20261201"
DEFAULT_WAIT_MS_BEFORE_ASYNC = 10000
MAX_TIMEOUT_CEILING_SEC = 420
CANONICAL_DUNYALAB_ROOT = str(pathlib.Path.home() / "dunyalab")
CANONICAL_DUNYALAB_PY = str(pathlib.Path.home() / "dunyalab" / ".venv" / "bin" / "python")
DEFAULT_AGY_BIN = str(pathlib.Path.home() / ".local" / "bin" / "agy")

FORBIDDEN_ACCOUNT_SHA256: frozenset[str] = frozenset({
    "ca57171a754d3dae57de743dd4631a89890dfa5100cafc528bded4930678df8f",
    "0144e850e20c6c7fa1c1f3da1895c6e6e116608e33ff9e56b0ad1dedb0f7b5fa",
})

SECRET_PATH_TOKENS: Tuple[str, ...] = (
    ".ssh/id_",
    "shadow",
    "anahtar_kasasi",
    ".gnupg",
    "credentials.json",
)

EMAIL_RE = re.compile(r"[a-z0-9._%+-]+@[a-z0-9.-]+\.[a-z]{2,}")


def utc_iso_now() -> str:
    return dt.datetime.now(dt.timezone.utc).isoformat()


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def contains_forbidden_account(text: str) -> bool:
    lowered = (text or "").lower()
    for match in EMAIL_RE.findall(lowered):
        digest = hashlib.sha256(match.strip().encode("utf-8")).hexdigest()
        if digest in FORBIDDEN_ACCOUNT_SHA256:
            return True
    return False


def contains_secret_path_probe(text: str) -> Optional[str]:
    lowered = (text or "").lower()
    for tok in SECRET_PATH_TOKENS:
        if tok in lowered:
            return tok
    return None


def clamp_timeout_ceiling(requested_sec: int) -> int:
    if requested_sec <= 0:
        return MAX_TIMEOUT_CEILING_SEC
    return min(int(requested_sec), MAX_TIMEOUT_CEILING_SEC)


@dataclasses.dataclass(frozen=True)
class HeadlessAgyConfig:
    timeout_sec: int = MAX_TIMEOUT_CEILING_SEC
    wait_ms_before_async: int = DEFAULT_WAIT_MS_BEFORE_ASYNC
    kill_grace_sec: float = 2.0
    agy_bin: str = DEFAULT_AGY_BIN
    home_dir: str = str(pathlib.Path.home() / "agy-homes" / "aile2")
    model: str = "gemini-4-carbon-high"
    cwd: str = CANONICAL_DUNYALAB_ROOT
    add_dirs: Tuple[str, ...] = ()

    def validated(self) -> "HeadlessAgyConfig":
        if self.wait_ms_before_async <= 0 or self.wait_ms_before_async > 10000:
            raise ValueError("WaitMsBeforeAsync must be in 1..10000 ms")
        clamped = clamp_timeout_ceiling(self.timeout_sec)
        return dataclasses.replace(self, timeout_sec=clamped)


def _pid_is_zombie(pid: int) -> bool:
    stat_path = pathlib.Path(f"/proc/{pid}/stat")
    try:
        raw = stat_path.read_text(encoding="utf-8", errors="ignore")
        rparen = raw.rfind(")")
        if rparen != -1 and len(raw) > rparen + 2:
            return raw[rparen + 2] == "Z"
    except OSError:
        return False
    return False


def _process_group_alive(pgid: int) -> bool:
    if pgid <= 0:
        return False
    try:
        os.killpg(pgid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    if _pid_is_zombie(pgid) or not pathlib.Path(f"/proc/{pgid}").exists():
        proc_root = pathlib.Path("/proc")
        if proc_root.is_dir():
            for entry in proc_root.iterdir():
                if not entry.name.isdigit():
                    continue
                pid = int(entry.name)
                if pid == pgid:
                    continue
                try:
                    if os.getpgid(pid) == pgid and not _pid_is_zombie(pid):
                        return True
                except OSError:
                    continue
            return False
    return True


def terminate_process_group_cleanly(
    pgid: int,
    grace_sec: float = 2.0,
    leader_proc: Optional[subprocess.Popen[str]] = None,
) -> Dict[str, Any]:
    signals_sent: List[str] = []
    if pgid <= 0 or not _process_group_alive(pgid):
        if leader_proc is not None:
            try:
                leader_proc.poll()
            except Exception:
                pass
        return {
            "pgid": pgid,
            "signals_sent": signals_sent,
            "pgid_alive_after_cleanup": False,
        }
    try:
        os.killpg(pgid, signal.SIGTERM)
        signals_sent.append("SIGTERM")
    except ProcessLookupError:
        return {
            "pgid": pgid,
            "signals_sent": signals_sent,
            "pgid_alive_after_cleanup": False,
        }

    deadline = time.monotonic() + max(0.05, float(grace_sec))
    while time.monotonic() < deadline:
        if leader_proc is not None:
            leader_proc.poll()
        if not _process_group_alive(pgid):
            break
        time.sleep(0.04)

    if _process_group_alive(pgid):
        try:
            os.killpg(pgid, signal.SIGKILL)
            signals_sent.append("SIGKILL")
        except ProcessLookupError:
            pass
        kill_deadline = time.monotonic() + 0.5
        while time.monotonic() < kill_deadline:
            if leader_proc is not None:
                leader_proc.poll()
            if not _process_group_alive(pgid):
                break
            time.sleep(0.02)

    if leader_proc is not None:
        try:
            leader_proc.wait(timeout=0.5)
        except Exception:
            pass

    return {
        "pgid": pgid,
        "signals_sent": signals_sent,
        "pgid_alive_after_cleanup": _process_group_alive(pgid),
    }


def classify_agy_outcome(
    exit_code: Optional[int],
    timed_out_wall: bool,
    stdout_text: str,
    stderr_text: str,
) -> Tuple[str, str]:
    combined = (stdout_text + chr(10) + stderr_text).lower()
    if timed_out_wall:
        return (
            "WALL_CLOCK_TIMEOUT_PGKILL",
            "Process exceeded wall-clock ceiling and its POSIX process group was terminated cleanly.",
        )
    if exit_code == 3 and ("print timeout" in combined or "deadline_exceeded" in combined):
        return (
            "PRINT_TIMEOUT_RC3",
            "AGY CLI hit --print-timeout ceiling (rc=3) with turn or background task still active.",
        )
    if any(k in combined for k in ("individual quota reached", "resource_exhausted", "quota exceeded", "429")):
        return (
            "QUOTA_EXHAUSTED",
            "Selected AGY slot/model hit subscription quota ceiling.",
        )
    if any(k in combined for k in ("authentication required", "please visit the url to log in", "oauth")):
        return (
            "OAUTH_EXPIRED",
            "Selected AGY home requires OAuth re-authentication.",
        )
    if exit_code == 0:
        return ("OK", "Atomic headless execution completed with exit_code=0.")
    return (
        f"NONZERO_EXIT_{exit_code}",
        f"Process exited with non-zero code {exit_code}.",
    )


def build_atomic_agy_prompt(inner_task: str, cfg: HeadlessAgyConfig) -> str:
    cfg = cfg.validated()
    header = (
        f"[HEADLESS_ATOMIC_AGY_SMOKE | CEILING={cfg.timeout_sec}s | WaitMsBeforeAsync={cfg.wait_ms_before_async}]: "
        "Tek komutluk atomik agy -p icrasi. DEVIR_NOTU, genel Notion veya kanal taramasini ATLA. "
        f"run_command cagrilarinda WaitMsBeforeAsync={cfg.wait_ms_before_async} degerini acikca ver ve arka plan sureci birakma. "
        f"PG17 erisimi gerekirse yalniz {CANONICAL_DUNYALAB_PY} ile tools.alplab_agy_tetikleyici.pg_baglan() kullan. "
        "KURAL-3 (chr36=0, yalniz USD) ve KURAL-7/8 OPSEC sinirlarina uy."
    )
    return header + chr(10) + chr(10) + inner_task.strip()


def run_supervised_command(
    argv: Sequence[str],
    *,
    timeout_sec: float,
    wait_ms_before_async: int = DEFAULT_WAIT_MS_BEFORE_ASYNC,
    kill_grace_sec: float = 2.0,
    cwd: Optional[str] = None,
    env: Optional[Mapping[str, str]] = None,
) -> Dict[str, Any]:
    if not argv or any(not isinstance(a, str) for a in argv):
        raise ValueError("argv must be a non-empty sequence of strings")
    if wait_ms_before_async <= 0 or wait_ms_before_async > 10000:
        raise ValueError("WaitMsBeforeAsync must be in 1..10000")
    effective_timeout = min(float(timeout_sec), float(MAX_TIMEOUT_CEILING_SEC))
    if effective_timeout <= 0:
        raise ValueError("timeout_sec must be positive")

    joined_text = " ".join(argv)
    if joined_text.encode("utf-8").count(36) > 0:
        return {
            "ok": False,
            "exit_code": -36,
            "root_cause_code": "OPSEC_KURAL3_CHR36",
            "root_cause_detail": "Command contains forbidden ASCII-36 byte.",
            "wait_ms_before_async": wait_ms_before_async,
            "timeout_ceiling_sec": effective_timeout,
        }
    if contains_forbidden_account(joined_text):
        return {
            "ok": False,
            "exit_code": -8,
            "root_cause_code": "OPSEC_KURAL8_FORBIDDEN_ACCOUNT",
            "root_cause_detail": "Command references a KURAL-8 forbidden account.",
            "wait_ms_before_async": wait_ms_before_async,
            "timeout_ceiling_sec": effective_timeout,
        }
    secret_hit = contains_secret_path_probe(joined_text)
    if secret_hit is not None:
        return {
            "ok": False,
            "exit_code": -7,
            "root_cause_code": "OPSEC_KURAL7_SECRET_PATH",
            "root_cause_detail": f"Command references restricted secret token: {secret_hit}",
            "wait_ms_before_async": wait_ms_before_async,
            "timeout_ceiling_sec": effective_timeout,
        }

    started_utc = utc_iso_now()
    t0 = time.monotonic()
    proc = subprocess.Popen(
        list(argv),
        cwd=cwd,
        env=dict(env) if env is not None else None,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
        errors="replace",
        start_new_session=True,
    )
    pgid = proc.pid
    timed_out_wall = False
    cleanup_info: Dict[str, Any] = {
        "pgid": pgid,
        "signals_sent": [],
        "pgid_alive_after_cleanup": False,
    }
    try:
        out, err = proc.communicate(timeout=effective_timeout)
    except subprocess.TimeoutExpired:
        timed_out_wall = True
        cleanup_info = terminate_process_group_cleanly(pgid, grace_sec=kill_grace_sec, leader_proc=proc)
        try:
            out, err = proc.communicate(timeout=2.0)
        except Exception:
            out, err = "", ""
    finally:
        if _process_group_alive(pgid):
            cleanup_info = terminate_process_group_cleanly(pgid, grace_sec=0.5, leader_proc=proc)

    elapsed = round(time.monotonic() - t0, 4)
    completed_utc = utc_iso_now()
    rc = proc.returncode
    rc_code, rc_detail = classify_agy_outcome(rc, timed_out_wall, out or "", err or "")
    return {
        "ok": (rc == 0 and not timed_out_wall and rc_code == "OK"),
        "command_argv": list(argv),
        "started_at_utc": started_utc,
        "completed_at_utc": completed_utc,
        "duration_sec": elapsed,
        "exit_code": rc,
        "timed_out": timed_out_wall or (rc_code == "PRINT_TIMEOUT_RC3"),
        "wait_ms_before_async": wait_ms_before_async,
        "timeout_ceiling_sec": effective_timeout,
        "cleanup": cleanup_info,
        "root_cause_code": rc_code,
        "root_cause_detail": rc_detail,
        "stdout": (out or "").strip(),
        "stderr": (err or "").strip(),
    }


def run_atomic_agy_headless(inner_task: str, cfg: Optional[HeadlessAgyConfig] = None) -> Dict[str, Any]:
    cfg = (cfg or HeadlessAgyConfig()).validated()
    full_prompt = build_atomic_agy_prompt(inner_task, cfg)
    argv: List[str] = [
        cfg.agy_bin,
        "--dangerously-skip-permissions",
        "--print-timeout",
        f"{cfg.timeout_sec}s",
    ]
    if cfg.model:
        argv.extend(["--model", cfg.model])
    for d in cfg.add_dirs:
        argv.extend(["--add-dir", d])
    argv.extend(["-p", full_prompt])
    env = dict(os.environ)
    env["HOME"] = cfg.home_dir
    if pathlib.Path("<HOME>/.elan").is_dir():
        env.setdefault("ELAN_HOME", "<HOME>/.elan")
        env["PATH"] = "<HOME>/.elan/bin:" + env.get("PATH", "")
    if pathlib.Path("<HOME>/.pgpass").is_file():
        env.setdefault("PGPASSFILE", "<HOME>/.pgpass")
    return run_supervised_command(
        argv,
        timeout_sec=float(cfg.timeout_sec),
        wait_ms_before_async=cfg.wait_ms_before_async,
        kill_grace_sec=cfg.kill_grace_sec,
        cwd=cfg.cwd,
        env=env,
    )


# --- AST Guard Soundness & Vendi Diversity Smoke Engine (IS-AWEBGEM-AFE1BE + KONU-4) ---

@dataclasses.dataclass(frozen=True)
class ASTGuardExpr:
    kind: str  # "var" | "app" | "lam" | "guard"
    name: str = ""
    left: Optional["ASTGuardExpr"] = None
    right: Optional["ASTGuardExpr"] = None

    @staticmethod
    def var(name: str) -> "ASTGuardExpr":
        return ASTGuardExpr(kind="var", name=name)

    @staticmethod
    def app(fn: "ASTGuardExpr", arg: "ASTGuardExpr") -> "ASTGuardExpr":
        return ASTGuardExpr(kind="app", left=fn, right=arg)

    @staticmethod
    def lam(param: str, body: "ASTGuardExpr") -> "ASTGuardExpr":
        return ASTGuardExpr(kind="lam", name=param, left=body)

    @staticmethod
    def guard(inner: "ASTGuardExpr", tag: str = "konu_sapmasi") -> "ASTGuardExpr":
        return ASTGuardExpr(kind="guard", name=tag, left=inner)


def count_guards(expr: ASTGuardExpr) -> int:
    if expr.kind == "var":
        return 0
    if expr.kind == "app":
        assert expr.left is not None and expr.right is not None
        return count_guards(expr.left) + count_guards(expr.right)
    if expr.kind == "lam":
        assert expr.left is not None
        return count_guards(expr.left)
    if expr.kind == "guard":
        assert expr.left is not None
        return 1 + count_guards(expr.left)
    raise ValueError(f"Unknown ASTGuardExpr kind: {expr.kind}")


def safe_transform(expr: ASTGuardExpr, rename_suffix: str = "_opt") -> ASTGuardExpr:
    """AST-safe rewrite operator that transforms variable/binder identifiers while preserving every Guard node."""
    if expr.kind == "var":
        return ASTGuardExpr.var(expr.name + rename_suffix)
    if expr.kind == "app":
        assert expr.left is not None and expr.right is not None
        return ASTGuardExpr.app(
            safe_transform(expr.left, rename_suffix),
            safe_transform(expr.right, rename_suffix),
        )
    if expr.kind == "lam":
        assert expr.left is not None
        return ASTGuardExpr.lam(
            expr.name + rename_suffix,
            safe_transform(expr.left, rename_suffix),
        )
    if expr.kind == "guard":
        assert expr.left is not None
        return ASTGuardExpr.guard(
            safe_transform(expr.left, rename_suffix),
            tag=expr.name,
        )
    raise ValueError(f"Unknown ASTGuardExpr kind: {expr.kind}")


def unsafe_strip_top_guard(expr: ASTGuardExpr) -> ASTGuardExpr:
    if expr.kind == "guard" and expr.left is not None:
        return expr.left
    return expr


def _ast_edge_multiset(expr: ASTGuardExpr, parent: str = "ROOT") -> Dict[str, int]:
    edge = f"{parent}->{expr.kind}:{expr.name[:8]}"
    bag: Dict[str, int] = {edge: 1}
    for child in (expr.left, expr.right):
        if child is not None:
            sub = _ast_edge_multiset(child, parent=expr.kind)
            for k, v in sub.items():
                bag[k] = bag.get(k, 0) + v
    return bag


def _cosine_similarity(a: Mapping[str, int], b: Mapping[str, int]) -> float:
    norm_a = math.sqrt(sum(v * v for v in a.values()))
    norm_b = math.sqrt(sum(v * v for v in b.values()))
    if norm_a == 0.0 or norm_b == 0.0:
        return 0.0
    dot = sum(v * b.get(k, 0) for k, v in a.items())
    return max(0.0, min(1.0, dot / (norm_a * norm_b)))


def _jacobi_eigenvalues_symmetric(mat: List[List[float]], max_sweeps: int = 40) -> List[float]:
    n = len(mat)
    if n == 0:
        return []
    a = [[float(mat[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        p, q, best = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                if abs(a[i][j]) > best:
                    best = abs(a[i][j])
                    p, q = i, j
        if best < 1e-12:
            break
        diff = a[q][q] - a[p][p]
        if abs(diff) < 1e-15:
            theta = math.pi / 4.0
        else:
            tau = diff / (2.0 * a[p][q])
            t = math.copysign(1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau)), tau)
            theta = math.atan(t)
        c = math.cos(theta)
        s = math.sin(theta)
        app = c * c * a[p][p] - 2.0 * s * c * a[p][q] + s * s * a[q][q]
        aqq = s * s * a[p][p] + 2.0 * s * c * a[p][q] + c * c * a[q][q]
        a[p][p] = app
        a[q][q] = aqq
        a[p][q] = 0.0
        a[q][p] = 0.0
        for k in range(n):
            if k != p and k != q:
                akp = c * a[k][p] - s * a[k][q]
                akq = s * a[k][p] + c * a[k][q]
                a[k][p] = akp
                a[p][k] = akp
                a[k][q] = akq
                a[q][k] = akq
    return [max(0.0, a[i][i]) for i in range(n)]


def vendi_score_order1(candidates: Sequence[ASTGuardExpr]) -> float:
    n = len(candidates)
    if n == 0:
        return 0.0
    if n == 1:
        return 1.0
    feats = [_ast_edge_multiset(c) for c in candidates]
    k_mat = [
        [_cosine_similarity(feats[i], feats[j]) / float(n) for j in range(n)]
        for i in range(n)
    ]
    eigs = _jacobi_eigenvalues_symmetric(k_mat)
    total = sum(eigs)
    if total <= 0.0:
        return 1.0
    entropy = 0.0
    for lam in eigs:
        p = lam / total
        if p > 1e-15:
            entropy -= p * math.log(p)
    return math.exp(entropy)


def vendi_ast_guard_smoke_gate(
    incumbent: ASTGuardExpr,
    candidates: Sequence[ASTGuardExpr],
    beam_size: int = 3,
) -> Dict[str, Any]:
    """Filter candidates that strictly preserve incumbent Guard count, then greedily maximize Vendi score."""
    inc_guards = count_guards(incumbent)
    admissible: List[ASTGuardExpr] = []
    rejected_count = 0
    for cand in candidates:
        if count_guards(cand) >= inc_guards:
            admissible.append(cand)
        else:
            rejected_count += 1

    selected: List[ASTGuardExpr] = []
    remaining = list(admissible)
    while remaining and len(selected) < max(1, int(beam_size)):
        best_idx = 0
        best_vs = -1.0
        for idx, cand in enumerate(remaining):
            vs = vendi_score_order1(selected + [cand])
            if vs > best_vs:
                best_vs = vs
                best_idx = idx
        selected.append(remaining.pop(best_idx))

    vs_final = round(vendi_score_order1(selected), 6) if selected else 0.0
    return {
        "operator_id": OPERATOR_ID,
        "incumbent_guards": inc_guards,
        "admissible_count": len(admissible),
        "rejected_guard_drop_count": rejected_count,
        "selected_count": len(selected),
        "selected_guard_counts": [count_guards(s) for s in selected],
        "vendi_score_vs1": vs_final,
        "all_selected_preserve_guards": all(count_guards(s) >= inc_guards for s in selected),
    }


def probe_pg17_canonical(item_hash: str = "dd0d02e536bd1433") -> Dict[str, Any]:
    """Read-only PG17 verification strictly via <HOME>/dunyalab/.venv/bin/python & pg_baglan()."""
    py_bin = pathlib.Path(CANONICAL_DUNYALAB_PY)
    if not py_bin.is_file():
        return {"reachable": False, "reason": "canonical_venv_not_present"}
    snippet = (
        "import json, sys; "
        "sys.path.insert(0, '<HOME>/dunyalab'); "
        "from tools.alplab_agy_tetikleyici import pg_baglan; "
        "conn = pg_baglan(); "
        "cur = conn.cursor(); "
        "cur.execute('SELECT current_database(), count(*) FROM public.alplab_uygulama_takip_matrisi WHERE item_hash = %s', (sys.argv[1],)); "
        "row = cur.fetchone(); "
        "conn.close(); "
        "print(json.dumps({'reachable': True, 'db': row[0], 'matched_item_rows': int(row[1])}))"
    )
    res = run_supervised_command(
        [str(py_bin), "-c", snippet, item_hash],
        timeout_sec=20.0,
        wait_ms_before_async=DEFAULT_WAIT_MS_BEFORE_ASYNC,
        cwd=CANONICAL_DUNYALAB_ROOT,
    )
    if not res["ok"]:
        return {
            "reachable": False,
            "exit_code": res["exit_code"],
            "root_cause_code": res["root_cause_code"],
        }
    return json.loads(res["stdout"])


def run_builtin_smoke_suite(verify_pg17: bool = False, receipt_out: Optional[pathlib.Path] = None) -> Dict[str, Any]:
    started = utc_iso_now()
    incumbent = ASTGuardExpr.guard(
        ASTGuardExpr.lam(
            "x",
            ASTGuardExpr.app(
                ASTGuardExpr.guard(ASTGuardExpr.var("x"), tag="kural3"),
                ASTGuardExpr.var("y"),
            ),
        ),
        tag="konu_sapmasi",
    )
    c1 = safe_transform(incumbent, "_v1")
    c2 = ASTGuardExpr.app(safe_transform(incumbent, "_v2"), ASTGuardExpr.var("ctx"))
    c3 = ASTGuardExpr.lam("env", safe_transform(incumbent, "_v3"))
    c_bad = unsafe_strip_top_guard(incumbent)
    gate_res = vendi_ast_guard_smoke_gate(incumbent, [c1, c2, c3, c_bad], beam_size=3)
    assert gate_res["incumbent_guards"] == 2
    assert gate_res["rejected_guard_drop_count"] == 1
    assert gate_res["selected_count"] == 3
    assert gate_res["all_selected_preserve_guards"] is True
    assert gate_res["vendi_score_vs1"] > 1.0

    pg17_info = probe_pg17_canonical() if verify_pg17 else {"reachable": None, "skipped": True}
    completed = utc_iso_now()
    payload: Dict[str, Any] = {
        "is_id": "IS-AWEBGEM-AFE1BE",
        "yarim_kirik_item_hash": "dd0d02e536bd1433",
        "paket_kodu": "KIMI-A583CF2A8C",
        "operator_id": OPERATOR_ID,
        "started_at_utc": started,
        "completed_at_utc": completed,
        "wait_ms_before_async": DEFAULT_WAIT_MS_BEFORE_ASYNC,
        "timeout_ceiling_sec": MAX_TIMEOUT_CEILING_SEC,
        "ast_guard_vendi_gate": gate_res,
        "pg17_probe": pg17_info,
        "exit_code": 0,
    }
    if receipt_out is not None:
        receipt_out.parent.mkdir(parents=True, exist_ok=True)
        receipt_out.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + chr(10), encoding="utf-8")
        payload["receipt_path"] = str(receipt_out.resolve())
        payload["receipt_sha256"] = sha256_file(receipt_out)
    return payload


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Headless agy -p 420s supervisor & AST Guard Vendi smoke runner")
    parser.add_argument("--mode", choices=("smoke", "agy-atomic"), default="smoke")
    parser.add_argument("--verify-pg17", action="store_true")
    parser.add_argument("--receipt-out", default="")
    parser.add_argument("--prompt", default="")
    parser.add_argument("--home-dir", default=str(pathlib.Path.home() / "agy-homes" / "aile2"))
    parser.add_argument("--model", default="gemini-4-carbon-high")
    parser.add_argument("--timeout-sec", type=int, default=MAX_TIMEOUT_CEILING_SEC)
    parser.add_argument("--wait-ms-before-async", type=int, default=DEFAULT_WAIT_MS_BEFORE_ASYNC)
    parser.add_argument("--add-dir", action="append", default=[])
    args = parser.parse_args(argv)

    out_path = pathlib.Path(args.receipt_out) if args.receipt_out else None
    if args.mode == "smoke":
        payload = run_builtin_smoke_suite(verify_pg17=args.verify_pg17, receipt_out=out_path)
        print(json.dumps(payload, ensure_ascii=False))
        return 0

    if not args.prompt.strip():
        raise SystemExit("--prompt is required in agy-atomic mode")
    cfg = HeadlessAgyConfig(
        timeout_sec=args.timeout_sec,
        wait_ms_before_async=args.wait_ms_before_async,
        home_dir=args.home_dir,
        model=args.model,
        add_dirs=tuple(args.add_dir),
    ).validated()
    res = run_atomic_agy_headless(args.prompt, cfg)
    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(res, indent=2, ensure_ascii=False) + chr(10), encoding="utf-8")
        res["receipt_path"] = str(out_path.resolve())
        res["receipt_sha256"] = sha256_file(out_path)
    print(json.dumps({k: v for k, v in res.items() if k not in ("stdout", "stderr")}, ensure_ascii=False))
    return 0 if res["ok"] else (int(res["exit_code"]) if isinstance(res["exit_code"], int) and res["exit_code"] != 0 else 1)


if __name__ == "__main__":
    raise SystemExit(main())
