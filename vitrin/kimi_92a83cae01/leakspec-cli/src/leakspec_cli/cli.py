"""Command-line interface for leakspec-cli."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Sequence

from .auditor import (
    EXIT_INPUT_ERROR,
    IS_ID,
    STATUS_INPUT_ERROR,
    STATUS_LEAK,
    TOOL_NAME,
    TOOL_VERSION,
    InputValidationError,
    audit_all,
    build_sarif_log,
)


class _StrictArgumentParser(argparse.ArgumentParser):
    """Route CLI argument parsing errors to controlled EXIT_INPUT_ERROR (3)."""

    def error(self, message: str) -> None:
        raise InputValidationError(f"CLI argument error: {message}")


def _parse_nonneg_int(raw: str) -> int:
    stripped = raw.strip()
    if not stripped or not stripped.lstrip("-").isdigit():
        raise argparse.ArgumentTypeError(f"Expected integer seconds, got '{raw}'.")
    value = int(stripped)
    if value < 0:
        raise argparse.ArgumentTypeError(f"embargo-sec must be >= 0, got {value}.")
    return value


def build_parser() -> argparse.ArgumentParser:
    parser = _StrictArgumentParser(
        prog="leakspec-cli",
        description="Deterministic data and AST preprocessing leakage auditor.",
    )
    subparsers = parser.add_subparsers(dest="command", required=True)

    audit_cmd = subparsers.add_parser(
        "audit",
        help="Audit a dataset JSON file and optional Python pipeline script.",
    )
    audit_cmd.add_argument(
        "--dataset",
        required=True,
        help="Path to dataset JSON containing 'train' and 'test' splits.",
    )
    audit_cmd.add_argument(
        "--pipeline",
        default=None,
        help="Optional path to Python ML pipeline script for LS-AST-001 check.",
    )
    audit_cmd.add_argument(
        "--embargo-sec",
        type=_parse_nonneg_int,
        default=0,
        help="Minimum required seconds between max(train.timestamp) and min(test.timestamp).",
    )
    audit_cmd.add_argument(
        "--output",
        default=None,
        help="Optional path to write JSON audit report.",
    )
    audit_cmd.add_argument(
        "--sarif-out",
        default=None,
        help="Optional path to write OASIS SARIF v2.1.0 JSON output.",
    )
    return parser


def _write_json_file(target_path: str, payload: dict) -> None:
    out = Path(target_path)
    try:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    except OSError as exc:
        raise InputValidationError(f"Failed to write output file '{target_path}': {exc}") from exc


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    output_arg: str | None = None
    try:
        args = parser.parse_args(argv)
        output_arg = getattr(args, "output", None)

        report = audit_all(
            dataset_path=args.dataset,
            pipeline_path=args.pipeline,
            embargo_sec=args.embargo_sec,
        )
        report_dict = report.to_dict()

        if args.output:
            _write_json_file(args.output, report_dict)

        if args.sarif_out:
            sarif_payload = build_sarif_log(report)
            _write_json_file(args.sarif_out, sarif_payload)

        sys.stdout.write(json.dumps(report_dict, indent=2, ensure_ascii=False) + "\n")

        if report.status == STATUS_LEAK:
            sys.stderr.write(
                f"[leakspec-cli] status={report.status} exit_code={report.exit_code} "
                f"violated_rules={','.join(report.violated_rules)}\n"
            )
            for finding in report.findings:
                loc_suffix = f":{finding.line}" if finding.line is not None else ""
                sys.stderr.write(
                    f"  - [{finding.rule_id}] ({finding.location}{loc_suffix}) {finding.message}\n"
                )
        return report.exit_code

    except InputValidationError as exc:
        error_payload = {
            "is_id": IS_ID,
            "tool": TOOL_NAME,
            "version": TOOL_VERSION,
            "status": STATUS_INPUT_ERROR,
            "exit_code": EXIT_INPUT_ERROR,
            "error": str(exc),
        }
        if output_arg:
            try:
                _write_json_file(output_arg, error_payload)
            except InputValidationError:
                pass
        sys.stderr.write(
            f"[leakspec-cli] status={STATUS_INPUT_ERROR} exit_code={EXIT_INPUT_ERROR}: {exc}\n"
        )
        return EXIT_INPUT_ERROR


if __name__ == "__main__":
    raise SystemExit(main())
