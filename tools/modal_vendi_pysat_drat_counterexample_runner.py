"""CLI entry point for KONU-4 Vendi-Guided Modal/PySAT SAT+DRAT & Pure-AST Sharder."""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from src.alplab_vendi_ast_synth.vendi_modal_pysat_drat_counterexample_sharder import (
    run_full_konu4_modal_vendi_suite,
)

if __name__ == "__main__":
    print(json.dumps(run_full_konu4_modal_vendi_suite(), indent=2, sort_keys=True))
