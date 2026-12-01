#!/usr/bin/env python3
"""Direct executable entry script for TasteTwin CLI."""

from __future__ import annotations

from pathlib import Path
import sys

SRC_DIR = Path(__file__).resolve().parent
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from tastetwin.cli import main


if __name__ == "__main__":
    raise SystemExit(main())
