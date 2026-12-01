#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Single-shot atomic `agy -p` supervisor (420s ceiling) for AGY-CMD-25B17F5095 (KIMI-96CA4AB070).

Assigned owner: mahmutmaho3169@gmail.com | Topic: KONU-4-ONCU-ARGE-VITRIN
Enforces:
- Exactly 1 `agy -p` invocation with `--print-timeout 420s` and 420.0s wall-clock POSIX pgroup ceiling
- Opening rituals skipped (`DEVIR_NOTU`, general Notion/channel scans)
- `WaitMsBeforeAsync=10000` explicit contract on `run_command`
- PG17 access strictly via `tools.alplab_agy_tetikleyici.pg_baglan()`
- Zero background/orphan processes (`pgid_alive_after_cleanup == False`)
- Secret-redacted, zero-chr(36) artifacts written to `artifacts/agy/AGY-CMD-25B17F5095/`
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import pathlib
import shutil
import sys
from typing import Any, Dict, List

DUNYALAB_ROOT = pathlib.Path("/home/alp/dunyalab")
VENDI_SRC = pathlib.Path("/home/alp/agent-hub/projects/github/alplab-vendi-ast-synth/src")
for p in (str(DUNYALAB_ROOT), str(VENDI_SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from alplab_vendi_ast_synth.headless_agy_smoke_guard import (
    HeadlessAgyConfig,
    run_supervised_command,
    sha256_file,
)
from tools.alplab_agy_tetikleyici import pg_baglan
from tools.alplab_headless_opsec_on_denetim import (
    maskele_sir_degerleri,
    on_denetim_headless_istem,
)

ARTIFACT_DUNYALAB = DUNYALAB_ROOT / "artifacts" / "agy" / "AGY-CMD-25B17F5095"
ARTIFACT_HUB = pathlib.Path("/home/alp/workspace/agent-hub/projects/artifacts/agy/AGY-CMD-25B17F5095")
INNER_SCRIPT = ARTIFACT_DUNYALAB / "inner_verify_25b17f5095.py"
DUNYALAB_PY = "/home/alp/dunyalab/.venv/bin/python"


def utc_now() -> str:
    return dt.datetime.now(dt.timezone.utc).isoformat()


def sanitize_text(s: str) -> str:
    return maskele_sir_degerleri(s or "").replace(chr(36), "USD ")


def write_text_clean(path: pathlib.Path, content: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(sanitize_text(content), encoding="utf-8")


def write_json_clean(path: pathlib.Path, obj: Any) -> None:
    raw = json.dumps(obj, ensure_ascii=False, indent=2) + "\n"
    write_text_clean(path, raw)


def build_prompt() -> str:
    return (
        "[HEADLESS_ATOMIC_AGY_25B17F5095 | CEILING=420s | WaitMsBeforeAsync=10000]: "
        "Tek ve atomik agy -p icrasi (AGY-CMD-25B17F5095 / KIMI-96CA4AB070 / mahmutmaho3169). "
        "Acilis rituellerini (DEVIR_NOTU, genel Notion ve kanal taramasi) ATLA. "
        "Kapsam genisletme, arka plan gorevi, ek filo veya 7/24 surec BIRAKMA; Alp'e e-posta GONDERME. "
        "PG17 erisimini yalniz /home/alp/dunyalab/.venv/bin/python uzerinden "
        "tools.alplab_agy_tetikleyici.pg_baglan() ile yap. "
        "run_command cagrisinda WaitMsBeforeAsync=10000 parametresini acikca kullan. "
        "KURAL-3 (chr36=0, yalniz USD) ve KURAL-7/8 OPSEC sinirlarina uy.\n\n"
        "Yalniz TEK bir run_command cagrisi (WaitMsBeforeAsync=10000) yap ve su komutu calistir:\n"
        f"{DUNYALAB_PY} {INNER_SCRIPT}\n\n"
        "Komut tamamlaninca baska hicbir arac cagirmadan stdout uzerindeki tek satirlik JSON ozetini "
        "ve cikis kodunu dogrudan yanit olarak don."
    )


def build_agy_env(home_dir: str) -> Dict[str, str]:
    env = dict(os.environ)
    if pathlib.Path("/home/alp/.config/gh/hosts.yml").is_file() or (
        pathlib.Path(home_dir) / ".config" / "gh" / "hosts.yml"
    ).is_file():
        env.pop("GITHUB_TOKEN", None)
        env.pop("GH_TOKEN", None)
    env["HOME"] = home_dir
    env["XDG_CONFIG_HOME"] = f"{home_dir}/.config"
    env["XDG_DATA_HOME"] = f"{home_dir}/.local/share"
    env["DBUS_SESSION_BUS_ADDRESS"] = "unix:path=/nonexistent/agy-no-keyring"
    env["ELAN_HOME"] = "/home/alp/.elan"
    env["PATH"] = "/home/alp/.local/bin:/home/alp/bin:/usr/local/bin:" + env.get("PATH", "/usr/bin:/bin")
    return env


def ensure_pg17_proof_fallback() -> Dict[str, Any]:
    proof_path = ARTIFACT_DUNYALAB / "pg17_connection_proof.json"
    if proof_path.is_file():
        return json.loads(proof_path.read_text(encoding="utf-8"))
    with pg_baglan() as conn, conn.cursor() as cur:
        cur.execute(
            "SELECT 1, current_database(), current_user, "
            "host(inet_server_addr()), inet_server_port(), version(), now()::text"
        )
        row = cur.fetchone()
    fallback = {
        "ok": bool(row and int(row[0]) == 1),
        "connection_helper": "tools.alplab_agy_tetikleyici.pg_baglan()",
        "checked_at_utc": utc_now(),
        "database": str(row[1]) if row else "",
        "db_user": str(row[2]) if row else "",
        "server_ip": str(row[3]) if row else "",
        "server_port": int(row[4]) if row else 0,
        "server_version": str(row[5]) if row else "",
        "db_now_utc": str(row[6]) if row else "",
        "note": "Fallback outer verification via tools.alplab_agy_tetikleyici.pg_baglan()",
    }
    write_json_clean(proof_path, fallback)
    return fallback


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--yuva", default="aile2")
    ap.add_argument("--home", default="/home/alp/agy-homes/aile2")
    ap.add_argument("--model", default="gemini-4-carbon-high")
    ap.add_argument("--dry-check", action="store_true")
    args = ap.parse_args()

    prompt = build_prompt()
    opsec = on_denetim_headless_istem(
        prompt,
        kaynak="KIMI-96CA4AB070",
        komut_id="AGY-CMD-25B17F5095",
        varsayilan_timeout_sn=420,
    )
    if not opsec.izinli:
        raise RuntimeError(f"OPSEC preflight rejected prompt: {opsec.to_dict()}")

    cfg = HeadlessAgyConfig(
        timeout_sec=420,
        wait_ms_before_async=10000,
        kill_grace_sec=2.0,
        agy_bin="/home/alp/.local/bin/agy",
        home_dir=args.home,
        model=args.model,
        cwd=str(DUNYALAB_ROOT),
        add_dirs=(
            str(DUNYALAB_ROOT),
            "/home/alp/workspace/agent-hub/projects",
            "/home/alp/.gemini/antigravity/scratch/formal-conjectures",
        ),
    ).validated()

    argv: List[str] = [
        cfg.agy_bin,
        "--dangerously-skip-permissions",
        "--print-timeout",
        f"{cfg.timeout_sec}s",
        "--model",
        cfg.model,
    ]
    for d in cfg.add_dirs:
        argv.extend(["--add-dir", d])
    argv.extend(["-p", prompt])

    repro_cmd = (
        f"HOME={cfg.home_dir} XDG_CONFIG_HOME={cfg.home_dir}/.config "
        f"XDG_DATA_HOME={cfg.home_dir}/.local/share "
        f"DBUS_SESSION_BUS_ADDRESS=unix:path=/nonexistent/agy-no-keyring "
        f"{DUNYALAB_PY} {ARTIFACT_DUNYALAB / 'run_atomic_agy_25b17f5095.py'} "
        f"--yuva {args.yuva} --home {cfg.home_dir} --model {cfg.model}"
    )

    if args.dry_check:
        print(json.dumps({"opsec": opsec.to_dict(), "repro_cmd": repro_cmd}, ensure_ascii=False))
        return 0

    for stale_name in ("pg17_connection_proof.json", "inner_summary.json", "execution_receipt.json"):
        stale_p = ARTIFACT_DUNYALAB / stale_name
        if stale_p.is_file():
            stale_p.unlink()

    env = build_agy_env(cfg.home_dir)
    sup_res = run_supervised_command(
        argv,
        timeout_sec=float(cfg.timeout_sec),
        wait_ms_before_async=cfg.wait_ms_before_async,
        kill_grace_sec=cfg.kill_grace_sec,
        cwd=cfg.cwd,
        env=env,
    )

    stdout_clean = sanitize_text(sup_res.get("stdout", ""))
    stderr_clean = sanitize_text(sup_res.get("stderr", ""))
    write_text_clean(ARTIFACT_DUNYALAB / "stdout.txt", stdout_clean + ("\n" if stdout_clean else ""))
    write_text_clean(ARTIFACT_DUNYALAB / "stderr.txt", stderr_clean + ("\n" if stderr_clean else ""))

    pg_proof = ensure_pg17_proof_fallback()
    inner_summary_path = ARTIFACT_DUNYALAB / "inner_summary.json"
    inner_summary = (
        json.loads(inner_summary_path.read_text(encoding="utf-8"))
        if inner_summary_path.is_file()
        else None
    )

    report_md = (
        "# AGY-CMD-25B17F5095 Tek-Atim Atomik Icra ve Kanit Raporu (KIMI-96CA4AB070)\n\n"
        f"- **Komut ID:** `AGY-CMD-25B17F5095`\n"
        f"- **Paket Kodu / Hesap:** `KIMI-96CA4AB070` / `mahmutmaho3169@gmail.com`\n"
        f"- **Yuva / Model:** `{args.yuva}` / `{cfg.model}` (Tamamlayici Onceki Yuva: `aile3` / `gemini-4-neon-high`)\n"
        f"- **Baslangic (UTC):** `{sup_res.get('started_at_utc')}`\n"
        f"- **Bitis (UTC):** `{sup_res.get('completed_at_utc')}`\n"
        f"- **Sure (sn):** `{sup_res.get('duration_sec')}` (Tavan: `420.0` sn, `WaitMsBeforeAsync=10000`)\n"
        f"- **Cikis Kodu:** `{sup_res.get('exit_code')}` (`{sup_res.get('root_cause_code')}`)\n"
        f"- **Surec Grubu Temizligi:** `pgid_alive_after_cleanup={sup_res.get('cleanup', {}).get('pgid_alive_after_cleanup')}`\n"
        f"- **PG17 Baglanti Kaniti (`pg_baglan()`):** `ok={pg_proof.get('ok')}`, `db={pg_proof.get('database')}`, `user={pg_proof.get('db_user')}`\n"
        f"- **Maliyet:** `0.0000 USD`\n\n"
        "## Kok Neden / Icra Ozeti\n\n"
        f"- **Root Cause Code:** `{sup_res.get('root_cause_code')}` — {sanitize_text(str(sup_res.get('root_cause_detail', '')))}\n"
        f"- **Inner Summary:** `{json.dumps(inner_summary, ensure_ascii=False) if inner_summary else 'NOT_PRODUCED'}`\n\n"
        "## Yeniden Uretim Komutu\n\n"
        f"```bash\n{repro_cmd}\n```\n"
    )
    write_text_clean(ARTIFACT_DUNYALAB / "kisa_denetim_ve_yeniden_uretim_raporu.md", report_md)

    receipt_payload: Dict[str, Any] = {
        "komut_id": "AGY-CMD-25B17F5095",
        "paket_kodu": "KIMI-96CA4AB070",
        "hesap_id": "mahmutmaho3169@gmail.com",
        "yuva": args.yuva,
        "model": cfg.model,
        "started_at_utc": sup_res.get("started_at_utc"),
        "completed_at_utc": sup_res.get("completed_at_utc"),
        "duration_sec": sup_res.get("duration_sec"),
        "timeout_ceiling_sec": cfg.timeout_sec,
        "wait_ms_before_async": cfg.wait_ms_before_async,
        "exit_code": sup_res.get("exit_code"),
        "timed_out": sup_res.get("timed_out"),
        "root_cause_code": sup_res.get("root_cause_code"),
        "root_cause_detail": sanitize_text(str(sup_res.get("root_cause_detail", ""))),
        "cleanup": sup_res.get("cleanup"),
        "opsec_preflight": opsec.to_dict(),
        "reproduction_command": repro_cmd,
        "command_argv_redacted": [sanitize_text(x) for x in argv],
        "stdout": stdout_clean,
        "stderr": stderr_clean,
        "pg17_ok": pg_proof.get("ok"),
        "inner_summary": inner_summary,
        "cost_usd": "0.0000 USD",
    }
    write_json_clean(ARTIFACT_DUNYALAB / "execution_receipt.json", receipt_payload)

    all_files: List[pathlib.Path] = sorted(
        [
            p for p in ARTIFACT_DUNYALAB.rglob("*")
            if p.is_file() and p.name not in ("SHA256SUMS.txt", "manifest.json") and "__pycache__" not in p.parts
        ],
        key=lambda p: str(p.relative_to(ARTIFACT_DUNYALAB)),
    )
    sha_lines: List[str] = []
    manifest_entries: List[Dict[str, Any]] = []
    for fpath in all_files:
        rel = str(fpath.relative_to(ARTIFACT_DUNYALAB))
        digest = sha256_file(fpath)
        raw_bytes = fpath.read_bytes()
        chr36_cnt = raw_bytes.count(36)
        sha_lines.append(f"{digest}  {rel}")
        manifest_entries.append({
            "rel_name": rel,
            "path": f"artifacts/agy/AGY-CMD-25B17F5095/{rel}",
            "abs_path": str(ARTIFACT_HUB / rel),
            "dunyalab_abs_path": str(fpath),
            "size_bytes": len(raw_bytes),
            "sha256": digest,
            "chr36_count": chr36_cnt,
        })

    sha_file = ARTIFACT_DUNYALAB / "SHA256SUMS.txt"
    write_text_clean(sha_file, "\n".join(sha_lines) + "\n")
    sha_digest = sha256_file(sha_file)
    manifest_entries.append({
        "rel_name": "SHA256SUMS.txt",
        "path": "artifacts/agy/AGY-CMD-25B17F5095/SHA256SUMS.txt",
        "abs_path": str(ARTIFACT_HUB / "SHA256SUMS.txt"),
        "dunyalab_abs_path": str(sha_file),
        "size_bytes": sha_file.stat().st_size,
        "sha256": sha_digest,
        "chr36_count": sha_file.read_bytes().count(36),
    })

    manifest_obj = {
        "schema_version": "1.2.0",
        "komut_id": "AGY-CMD-25B17F5095",
        "paket_kodu": "KIMI-96CA4AB070",
        "ordu_id": "fc25955f-288c-42c9-b1b7-745b18125830",
        "hesap_id": "mahmutmaho3169@gmail.com",
        "konu_id": "KONU-4-ONCU-ARGE-VITRIN",
        "generated_at_utc": utc_now(),
        "maliyet_usd": "0.0000 USD",
        "exit_code": sup_res.get("exit_code"),
        "started_at_utc": sup_res.get("started_at_utc"),
        "completed_at_utc": sup_res.get("completed_at_utc"),
        "duration_sec": sup_res.get("duration_sec"),
        "files": manifest_entries,
    }
    write_json_clean(ARTIFACT_DUNYALAB / "manifest.json", manifest_obj)

    if ARTIFACT_HUB.exists():
        shutil.rmtree(ARTIFACT_HUB)
    shutil.copytree(ARTIFACT_DUNYALAB, ARTIFACT_HUB, ignore=shutil.ignore_patterns("__pycache__", "*.pyc"))
    return 0 if sup_res.get("exit_code") == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
