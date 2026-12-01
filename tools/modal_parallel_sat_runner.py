#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""CLI & Modal serverless entrypoint for parallel SAT and Python counterexample scans.

Local zero-dependency verification:
    python3 tools/modal_parallel_sat_runner.py --mode local --json-out vitrin/modal_parallel_sat_counterexample_receipt.json

Modal Starter serverless execution (once modal CLI & ~/.modal.toml token are configured):
    modal run tools/modal_parallel_sat_runner.py --card-verified
"""

from __future__ import annotations

import argparse
import json
import pathlib
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from alplab_vendi_ast_synth.modal_parallel_sat_counterexample_runner import (  # noqa: E402
    ModalBudgetPolicy,
    build_modal_app,
    run_full_verification_suite,
)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Modal Starter parallel SAT & Python counterexample runner (USD only)"
    )
    parser.add_argument(
        "--mode",
        choices=("local", "modal"),
        default="local",
        help="Execution backend: local deterministic pool or modal serverless fan-out",
    )
    parser.add_argument(
        "--card-verified",
        action="store_true",
        help="Enable 30.00 USD/month Starter credit (25.00 USD soft cap) instead of 5.00 USD zero-card cap",
    )
    parser.add_argument(
        "--json-out",
        type=str,
        default="",
        help="Optional output path for canonical SHA-256 receipt JSON",
    )
    args = parser.parse_args(argv)

    strict_zero_card = not args.card_verified
    if args.mode == "modal":
        policy = ModalBudgetPolicy(strict_zero_card=strict_zero_card)
        handles = build_modal_app(policy)
        with handles["app"].run():
            receipt = run_full_verification_suite(
                mode="modal", strict_zero_card=strict_zero_card
            )
    else:
        receipt = run_full_verification_suite(
            mode="local", strict_zero_card=strict_zero_card
        )

    rendered = json.dumps(receipt, indent=2, sort_keys=True)
    if args.json_out:
        out_path = pathlib.Path(args.json_out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(rendered + "\n", encoding="utf-8")
    print(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
