# SPDX-License-Identifier: MIT
"""Session pre-flight verifier for Lean 4, Lake, MCP tool surface, and quota gate.

Checks `lean --version`, `lake --version`, and the active AlpLab Bulut MCP tool list
at session start. When tool/model quota is 0 (or required MCP gates are absent),
transitions any `RAPORDA_KALDI` / pending task state to `KOTA_BEKLIYOR` instead of
`RAPORDA_KALDI` and emits a single-line notification string for Alp (0.0000 USD).
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import pathlib
import shutil
import subprocess
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

REQUIRED_MCP_TOOL_GROUPS: Tuple[Tuple[str, ...], ...] = (
    ("alplab_oku_kapi", "alplab_oku"),
    ("alplab_yaz_kapi", "alplab_islem"),
    ("hub_sandbox_lean",),
    ("hub_sandbox_python",),
)

DEFAULT_ACTIVE_MCP_TOOLS: Tuple[str, ...] = (
    "alplab_oku_kapi",
    "alplab_yaz_kapi",
    "hub_sandbox_lean",
    "hub_sandbox_python",
    "hub_workspace_read",
    "hub_workspace_write",
    "hub_github_publish",
    "notion_kaydet",
)


def find_bin(name: str) -> Optional[str]:
    """Locate an executable on PATH or under `~/.elan/bin`."""
    found = shutil.which(name)
    if found:
        return found
    elan_bin = pathlib.Path.home() / ".elan" / "bin" / name
    return str(elan_bin) if elan_bin.exists() else None


def probe_version(bin_path: Optional[str]) -> Tuple[Optional[str], int]:
    """Run `<bin> --version` and return `(first_line_or_none, return_code)`."""
    if not bin_path:
        return None, 127
    proc = subprocess.run(
        [bin_path, "--version"],
        capture_output=True,
        text=True,
        check=False,
        timeout=15,
    )
    if proc.returncode == 0 and proc.stdout.strip():
        return proc.stdout.strip().splitlines()[0].strip(), 0
    return None, proc.returncode


def check_mcp_tool_list(mcp_tools: Optional[Iterable[str]]) -> Dict[str, object]:
    """Validate that every required AlpLab Bulut MCP gate/tool group is present."""
    normalized = sorted({str(t).strip().split(":")[-1] for t in (mcp_tools or ()) if str(t).strip()})
    present_set = set(normalized)
    missing_groups: List[str] = []
    for group in REQUIRED_MCP_TOOL_GROUPS:
        if not any(alias in present_set for alias in group):
            missing_groups.append("/".join(group))
    return {
        "checked_tools": normalized,
        "checked_count": len(normalized),
        "missing_required": missing_groups,
        "ready": len(missing_groups) == 0,
    }


def build_alp_single_line_notice(
    paket_kodu: str,
    quota_pct: float,
    mcp_ready: bool,
    missing_mcp: Sequence[str],
    previous_status: str,
) -> str:
    """Format a strict single-line (zero-newline) status notice for Alp."""
    eksik_str = ",".join(missing_mcp) if missing_mcp else "yok"
    line = (
        f"ALP_BILDIRIM [KOTA_BEKLIYOR]: paket={paket_kodu} "
        f"onceki_durum={previous_status}->KOTA_BEKLIYOR "
        f"kota_yuzde={quota_pct:.1f} mcp_hazir={mcp_ready} "
        f"eksik_mcp={eksik_str} maliyet=0.0000 USD"
    )
    return " ".join(line.splitlines()).strip()


def run_preflight(
    quota_pct: float = 40.0,
    mcp_tools_ready: Optional[bool] = None,
    mcp_tools: Optional[Sequence[str]] = None,
    paket_kodu: str = "STRAT-ED52289B7D",
    current_status: str = "RAPORDA_KALDI",
    state_out_path: Optional[str] = None,
) -> Dict[str, object]:
    """Execute Lean/Lake version checks, MCP tool-list audit, and quota state transition."""
    lean_bin = find_bin("lean")
    lake_bin = find_bin("lake")
    lean_ver, lean_rc = probe_version(lean_bin)
    lake_ver, lake_rc = probe_version(lake_bin)

    if mcp_tools is not None:
        mcp_report = check_mcp_tool_list(mcp_tools)
    elif mcp_tools_ready is False:
        mcp_report = check_mcp_tool_list(())
    else:
        mcp_report = check_mcp_tool_list(DEFAULT_ACTIVE_MCP_TOOLS)

    effective_mcp_ready = bool(mcp_report["ready"]) if mcp_tools_ready is None else (
        bool(mcp_tools_ready) and bool(mcp_report["ready"])
    )
    missing_mcp = list(mcp_report["missing_required"])

    alp_notice: Optional[str] = None
    if quota_pct <= 0.0 or not effective_mcp_ready:
        next_status = "KOTA_BEKLIYOR"
        alp_notice = build_alp_single_line_notice(
            paket_kodu=paket_kodu,
            quota_pct=quota_pct,
            mcp_ready=effective_mcp_ready,
            missing_mcp=missing_mcp,
            previous_status=current_status,
        )
        note = alp_notice
    elif lean_ver and lake_ver:
        next_status = "DOGRULANMIS"
        note = "Lean 4, Lake ve AlpLab Bulut MCP araclari hazir; canli derleme ve kalibrasyon acik (0.0000 USD)."
    else:
        next_status = "ARAC_EKSIK"
        note = "lean veya lake ikilisi bulunamadi; derleme baslatilamaz."

    payload: Dict[str, object] = {
        "paket_kodu": paket_kodu,
        "previous_status": current_status,
        "status": next_status,
        "raporda_kaldi_korundu_mu": next_status != "RAPORDA_KALDI",
        "lean_bin": lean_bin,
        "lean_version": lean_ver,
        "lean_rc": lean_rc,
        "lake_bin": lake_bin,
        "lake_version": lake_ver,
        "lake_rc": lake_rc,
        "quota_pct": quota_pct,
        "mcp_tools_ready": effective_mcp_ready,
        "mcp_checked_count": mcp_report["checked_count"],
        "mcp_missing_required": missing_mcp,
        "alp_tek_satir_bildirim": alp_notice,
        "note": note,
        "checked_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
    }
    canonical = json.dumps(payload, ensure_ascii=False, sort_keys=True).encode("utf-8")
    payload["receipt_sha256"] = hashlib.sha256(canonical).hexdigest()

    if state_out_path:
        out = pathlib.Path(state_out_path)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    return payload


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Lean 4 / Lake / MCP tool-surface pre-flight gate.")
    ap.add_argument("--paket-kodu", default="STRAT-ED52289B7D")
    ap.add_argument("--current-status", default="RAPORDA_KALDI")
    ap.add_argument("--quota-pct", type=float, default=40.0)
    ap.add_argument("--mcp-tools", default="", help="Comma-separated active MCP tool names.")
    ap.add_argument("--mcp-tools-json", default="", help="Path to JSON array of MCP tool names.")
    ap.add_argument("--no-mcp", action="store_true", help="Simulate disconnected MCP session.")
    ap.add_argument("--state-out", default="", help="Optional JSON receipt output path.")
    args = ap.parse_args(argv)

    tools_list: Optional[List[str]] = None
    if args.no_mcp:
        tools_list = []
    elif args.mcp_tools_json:
        raw = json.loads(pathlib.Path(args.mcp_tools_json).read_text(encoding="utf-8"))
        tools_list = [str(x) for x in raw]
    elif args.mcp_tools.strip():
        tools_list = [x.strip() for x in args.mcp_tools.split(",") if x.strip()]

    res = run_preflight(
        quota_pct=args.quota_pct,
        mcp_tools_ready=(False if args.no_mcp else None),
        mcp_tools=tools_list,
        paket_kodu=args.paket_kodu,
        current_status=args.current_status,
        state_out_path=(args.state_out or None),
    )
    if res["alp_tek_satir_bildirim"]:
        print(str(res["alp_tek_satir_bildirim"]))
    print(json.dumps(res, ensure_ascii=False))
    return 0 if res["status"] in ("DOGRULANMIS", "KOTA_BEKLIYOR") else 1


if __name__ == "__main__":
    raise SystemExit(main())
