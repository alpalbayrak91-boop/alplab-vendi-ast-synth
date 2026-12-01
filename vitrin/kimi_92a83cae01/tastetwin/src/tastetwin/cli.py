"""Command-line interface for TasteTwin."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Sequence

from .engine import ValidationError, run_recommendation


class _CLIArgumentParser(argparse.ArgumentParser):
    def error(self, message: str) -> None:
        sys.stderr.write(f"CLI argument error: {message}\n")
        raise SystemExit(2)


def build_parser() -> argparse.ArgumentParser:
    parser = _CLIArgumentParser(
        prog="tastetwin",
        description="TasteTwin 14-bit EU-1169 allergen-safe Schur-Hadamard Vendi menu recommender",
    )
    subparsers = parser.add_subparsers(dest="command", required=True)

    run_parser = subparsers.add_parser(
        "run",
        help="Run end-to-end slate recommendation, diversity scoring, and allergen safety audit",
    )
    run_parser.add_argument(
        "--input",
        required=True,
        help="Path to input JSON file",
    )
    run_parser.add_argument(
        "--output",
        required=True,
        help="Path to output JSON report file",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    try:
        args = parser.parse_args(list(argv) if argv is not None else None)
    except SystemExit as exc:
        code = exc.code if isinstance(exc.code, int) else 2
        return code

    if args.command != "run":
        sys.stderr.write(f"Unsupported command: {args.command}\n")
        return 2

    input_path = Path(args.input)
    output_path = Path(args.output)

    try:
        raw_text = input_path.read_text(encoding="utf-8")
    except OSError as exc:
        sys.stderr.write(f"Input file error: cannot read '{input_path}': {exc}\n")
        return 2

    try:
        payload = json.loads(raw_text)
    except json.JSONDecodeError as exc:
        sys.stderr.write(f"Invalid JSON syntax in '{input_path}': {exc}\n")
        return 2

    try:
        report = run_recommendation(payload)
    except ValidationError as exc:
        sys.stderr.write(f"Schema validation error: {exc}\n")
        return 2

    try:
        output_path.parent.mkdir(parents=True, exist_ok=True)
        output_path.write_text(
            json.dumps(report, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
        )
    except OSError as exc:
        sys.stderr.write(f"Output file error: cannot write '{output_path}': {exc}\n")
        return 2

    metrics = report["metrics"]
    sys.stdout.write(
        f"[{report['is_id']}] status=ok slate={metrics['slate_size']} "
        f"vendi_q2={metrics['vendi_q2']:.4f} lift={metrics['vendi_q2_lift']:+.4f}\n"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
