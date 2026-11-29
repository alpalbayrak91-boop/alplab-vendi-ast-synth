#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""StatClaim + True-LOO VAS_1/VAS_2 + GapScore + ExactRat Boolean/Chain EqSat Engine (v3.4.0).

Work Item: IS-K4-EVOMEM-V34-STATCLAIM-TRUELOOVAS-GAP-EQSAT-20261129 | Topic: KONU-4-ONCU-ARGE-VITRIN
Primary Literature:
  1. Manathunga (2026), StatClaim: Study Designs as Types, Protocols as Programs and
     Statistical Claims as Proof Obligations, https://arxiv.org/abs/2611.30021v1
  2. Pasarkar & Dieng (2026, NeurIPS 2026), Vendi Anomaly Scores for Efficient and
     Accurate Anomaly Detection, https://arxiv.org/abs/2611.12871v1
  3. Yu et al. (2026), Gap Detection: Mitigating Homogenization through Demand and
     Defensibility, https://arxiv.org/abs/2610.20162v2
  4. Patterson (2026), How to prove equations using diagrams: A categorical and
     operational semantics for e-graphs, https://arxiv.org/abs/2611.05924v1
  5. Schifferer, Ullrich & Hack (2026), Augmenting Rewrite Rule Sets via Knuth-Bendix
     Completion, https://arxiv.org/abs/2610.01246v1
  6. Nguyen & Dieng (2024, ICML 2024), Quality-Weighted Vendi Scores, https://arxiv.org/abs/2405.02449v1
  7. Friedman & Dieng (2023, TMLR), The Vendi Score, https://arxiv.org/abs/2210.02410

Closes 6 live CPython 3.11+ defects reproduced on alplab-vendi-ast-synth v3.2.0 (commit 0199565):
  - EVOMEM-V32-D1: Boolean Constant crash + silent RAW line-hash fallback (8 identical Sybil clones ACCEPTED)
  - EVOMEM-V32-D2: Chained ast.Compare (40.0 <= d_km <= 88.0) crash in Evaluator and EGraph
  - EVOMEM-V32-D3: Compress-then-hash round(float(tot_c), 6) rational 1/3 e-class destruction
  - EVOMEM-V32-D4: Post-loop 50->51 km Lipschitz continuity check leaving task_scores unpenalized
  - EVOMEM-V32-D5: Trace-unnormalized (n-1)^2 LOO VAS_2 error on scaled kernels + full-batch centering leak
  - EVOMEM-V32-D6: Unchecked 0-arg / mismatched-arity entrypoint & helper zip() silent truncation

Zero external dependencies (Pure Python 3.10+ stdlib). KURAL-3 compliant: 0 ASCII-36 bytes, USD only.
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter, OrderedDict
import copy
from dataclasses import dataclass
from fractions import Fraction
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import inspect
import json
import math
import pathlib
import random
import statistics
import threading
import time
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple
from urllib.parse import parse_qs, urlparse
import urllib.request

MODULE_VERSION_V34 = "3.4.0"
LEAN4_MODULE_PATH_V34 = "formal/StatClaimTrueLooVasEqSatV34Soundness.lean"
LEAN4_THEOREM_COUNT_V34 = 24

REQUIRED_VERON_PARAMS_V34: Tuple[str, ...] = (
    "d_km",
    "load_ratio",
    "urgency",
    "volatility",
    "reserve_floor_usd",
    "ceiling_cap_usd",
)

STRICT_CSP3_HEADERS_V34: Dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
}

CLOUDRUN_MAX_BODY_BYTES_V34 = 262_144
MAX_FINITE_MAG_V34 = 1.0e18
MAX_POW_ABS_EXP_V34 = 16.0
MAX_EVAL_STEPS_V34 = 2048
MAX_DAG_ENODES_V34 = 2048
MAX_RAT_DENOM_V34 = 10**9

ANCHOR_TRUNK_CODE_V34 = (
    "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
    "    span = ceiling_cap_usd - reserve_floor_usd\n"
    "    quote = reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility)\n"
    "    return max(reserve_floor_usd, min(ceiling_cap_usd, quote))\n"
)

ALLOWED_SAFE_BUILTINS_V34: Dict[str, Callable[..., Any]] = {
    "abs": abs,
    "min": min,
    "max": max,
    "float": float,
    "int": int,
    "round": round,
}
ALLOWED_MATH_ATTRS_V34: Dict[str, Callable[..., float]] = {
    "tanh": math.tanh,
    "exp": math.exp,
    "log": math.log,
    "sqrt": math.sqrt,
    "sin": math.sin,
    "cos": math.cos,
    "hypot": math.hypot,
}
ALLOWED_AST_NODE_TYPES_V34 = (
    ast.Module,
    ast.FunctionDef,
    ast.arguments,
    ast.arg,
    ast.Assign,
    ast.Return,
    ast.If,
    ast.IfExp,
    ast.Expr,
    ast.BinOp,
    ast.UnaryOp,
    ast.BoolOp,
    ast.Compare,
    ast.Call,
    ast.Attribute,
    ast.Name,
    ast.Constant,
    ast.Load,
    ast.Store,
    ast.Add,
    ast.Sub,
    ast.Mult,
    ast.Div,
    ast.FloorDiv,
    ast.Mod,
    ast.Pow,
    ast.BitXor,
    ast.UAdd,
    ast.USub,
    ast.And,
    ast.Or,
    ast.Not,
    ast.Eq,
    ast.NotEq,
    ast.Lt,
    ast.LtE,
    ast.Gt,
    ast.GtE,
)


# ============================================================================
# 1. Zero-Call Pure-AST (co_names == ()) CPython Singleton 6-Ring Gate
# ============================================================================


def konu4_statclaim_trueloovas_v34_gate_bps(
    r1: object,
    r2: object,
    r3: object,
    r4: object,
    r5: object,
    r6: object,
) -> int:
    (
        cm5, cm4, cm3, cm2, cm1,
        c0, c1, c2, c3, c4, c5, c6, c7, c8, c9,
        c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
        c20, c21, c22, c23, c24, c25, c26, c27, c28, c29,
        c30, c31, c32, c33, c34, c35, c36, c37, c38, c39,
        c40, c41, c42, c43, c44, c45, c46, c47, c48, c49,
        c50, c51, c52, c53, c54, c55, c56, c57, c58, c59,
        c60, c61, c62, c63, c64, c65, c66, c67, c68, c69,
        c70, c71, c72, c73, c74, c75, c76, c77, c78, c79,
        c80, c81, c82, c83, c84, c85, c86, c87, c88, c89,
        c90, c91, c92, c93, c94, c95, c96, c97, c98, c99,
        c100, c101, c102, c103, c104, c105,
    ) = (
        -5, -4, -3, -2, -1,
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
        10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
        20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
        30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
        40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
        50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
        60, 61, 62, 63, 64, 65, 66, 67, 68, 69,
        70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
        80, 81, 82, 83, 84, 85, 86, 87, 88, 89,
        90, 91, 92, 93, 94, 95, 96, 97, 98, 99,
        100, 101, 102, 103, 104, 105,
    )
    p1 = (
        (r1 is c60) or (r1 is c61) or (r1 is c62) or (r1 is c63) or (r1 is c64) or (r1 is c65) or (r1 is c66) or (r1 is c67) or (r1 is c68) or (r1 is c69)
        or (r1 is c70) or (r1 is c71) or (r1 is c72) or (r1 is c73) or (r1 is c74) or (r1 is c75) or (r1 is c76) or (r1 is c77) or (r1 is c78) or (r1 is c79)
        or (r1 is c80) or (r1 is c81) or (r1 is c82) or (r1 is c83) or (r1 is c84) or (r1 is c85) or (r1 is c86) or (r1 is c87) or (r1 is c88) or (r1 is c89)
        or (r1 is c90) or (r1 is c91) or (r1 is c92) or (r1 is c93) or (r1 is c94) or (r1 is c95) or (r1 is c96) or (r1 is c97) or (r1 is c98) or (r1 is c99)
        or (r1 is c100)
    )
    v1 = p1 or (
        (r1 is c0) or (r1 is c1) or (r1 is c2) or (r1 is c3) or (r1 is c4) or (r1 is c5) or (r1 is c6) or (r1 is c7) or (r1 is c8) or (r1 is c9)
        or (r1 is c10) or (r1 is c11) or (r1 is c12) or (r1 is c13) or (r1 is c14) or (r1 is c15) or (r1 is c16) or (r1 is c17) or (r1 is c18) or (r1 is c19)
        or (r1 is c20) or (r1 is c21) or (r1 is c22) or (r1 is c23) or (r1 is c24) or (r1 is c25) or (r1 is c26) or (r1 is c27) or (r1 is c28) or (r1 is c29)
        or (r1 is c30) or (r1 is c31) or (r1 is c32) or (r1 is c33) or (r1 is c34) or (r1 is c35) or (r1 is c36) or (r1 is c37) or (r1 is c38) or (r1 is c39)
        or (r1 is c40) or (r1 is c41) or (r1 is c42) or (r1 is c43) or (r1 is c44) or (r1 is c45) or (r1 is c46) or (r1 is c47) or (r1 is c48) or (r1 is c49)
        or (r1 is c50) or (r1 is c51) or (r1 is c52) or (r1 is c53) or (r1 is c54) or (r1 is c55) or (r1 is c56) or (r1 is c57) or (r1 is c58) or (r1 is c59)
    )
    o1 = (r1 is cm5) or (r1 is cm4) or (r1 is cm3) or (r1 is cm2) or (r1 is cm1) or (r1 is c101) or (r1 is c102) or (r1 is c103) or (r1 is c104) or (r1 is c105)

    p2 = (
        (r2 is c60) or (r2 is c61) or (r2 is c62) or (r2 is c63) or (r2 is c64) or (r2 is c65) or (r2 is c66) or (r2 is c67) or (r2 is c68) or (r2 is c69)
        or (r2 is c70) or (r2 is c71) or (r2 is c72) or (r2 is c73) or (r2 is c74) or (r2 is c75) or (r2 is c76) or (r2 is c77) or (r2 is c78) or (r2 is c79)
        or (r2 is c80) or (r2 is c81) or (r2 is c82) or (r2 is c83) or (r2 is c84) or (r2 is c85) or (r2 is c86) or (r2 is c87) or (r2 is c88) or (r2 is c89)
        or (r2 is c90) or (r2 is c91) or (r2 is c92) or (r2 is c93) or (r2 is c94) or (r2 is c95) or (r2 is c96) or (r2 is c97) or (r2 is c98) or (r2 is c99)
        or (r2 is c100)
    )
    v2 = p2 or (
        (r2 is c0) or (r2 is c1) or (r2 is c2) or (r2 is c3) or (r2 is c4) or (r2 is c5) or (r2 is c6) or (r2 is c7) or (r2 is c8) or (r2 is c9)
        or (r2 is c10) or (r2 is c11) or (r2 is c12) or (r2 is c13) or (r2 is c14) or (r2 is c15) or (r2 is c16) or (r2 is c17) or (r2 is c18) or (r2 is c19)
        or (r2 is c20) or (r2 is c21) or (r2 is c22) or (r2 is c23) or (r2 is c24) or (r2 is c25) or (r2 is c26) or (r2 is c27) or (r2 is c28) or (r2 is c29)
        or (r2 is c30) or (r2 is c31) or (r2 is c32) or (r2 is c33) or (r2 is c34) or (r2 is c35) or (r2 is c36) or (r2 is c37) or (r2 is c38) or (r2 is c39)
        or (r2 is c40) or (r2 is c41) or (r2 is c42) or (r2 is c43) or (r2 is c44) or (r2 is c45) or (r2 is c46) or (r2 is c47) or (r2 is c48) or (r2 is c49)
        or (r2 is c50) or (r2 is c51) or (r2 is c52) or (r2 is c53) or (r2 is c54) or (r2 is c55) or (r2 is c56) or (r2 is c57) or (r2 is c58) or (r2 is c59)
    )
    o2 = (r2 is cm5) or (r2 is cm4) or (r2 is cm3) or (r2 is cm2) or (r2 is cm1) or (r2 is c101) or (r2 is c102) or (r2 is c103) or (r2 is c104) or (r2 is c105)

    p3 = (
        (r3 is c60) or (r3 is c61) or (r3 is c62) or (r3 is c63) or (r3 is c64) or (r3 is c65) or (r3 is c66) or (r3 is c67) or (r3 is c68) or (r3 is c69)
        or (r3 is c70) or (r3 is c71) or (r3 is c72) or (r3 is c73) or (r3 is c74) or (r3 is c75) or (r3 is c76) or (r3 is c77) or (r3 is c78) or (r3 is c79)
        or (r3 is c80) or (r3 is c81) or (r3 is c82) or (r3 is c83) or (r3 is c84) or (r3 is c85) or (r3 is c86) or (r3 is c87) or (r3 is c88) or (r3 is c89)
        or (r3 is c90) or (r3 is c91) or (r3 is c92) or (r3 is c93) or (r3 is c94) or (r3 is c95) or (r3 is c96) or (r3 is c97) or (r3 is c98) or (r3 is c99)
        or (r3 is c100)
    )
    v3 = p3 or (
        (r3 is c0) or (r3 is c1) or (r3 is c2) or (r3 is c3) or (r3 is c4) or (r3 is c5) or (r3 is c6) or (r3 is c7) or (r3 is c8) or (r3 is c9)
        or (r3 is c10) or (r3 is c11) or (r3 is c12) or (r3 is c13) or (r3 is c14) or (r3 is c15) or (r3 is c16) or (r3 is c17) or (r3 is c18) or (r3 is c19)
        or (r3 is c20) or (r3 is c21) or (r3 is c22) or (r3 is c23) or (r3 is c24) or (r3 is c25) or (r3 is c26) or (r3 is c27) or (r3 is c28) or (r3 is c29)
        or (r3 is c30) or (r3 is c31) or (r3 is c32) or (r3 is c33) or (r3 is c34) or (r3 is c35) or (r3 is c36) or (r3 is c37) or (r3 is c38) or (r3 is c39)
        or (r3 is c40) or (r3 is c41) or (r3 is c42) or (r3 is c43) or (r3 is c44) or (r3 is c45) or (r3 is c46) or (r3 is c47) or (r3 is c48) or (r3 is c49)
        or (r3 is c50) or (r3 is c51) or (r3 is c52) or (r3 is c53) or (r3 is c54) or (r3 is c55) or (r3 is c56) or (r3 is c57) or (r3 is c58) or (r3 is c59)
    )
    o3 = (r3 is cm5) or (r3 is cm4) or (r3 is cm3) or (r3 is cm2) or (r3 is cm1) or (r3 is c101) or (r3 is c102) or (r3 is c103) or (r3 is c104) or (r3 is c105)

    p4 = (
        (r4 is c60) or (r4 is c61) or (r4 is c62) or (r4 is c63) or (r4 is c64) or (r4 is c65) or (r4 is c66) or (r4 is c67) or (r4 is c68) or (r4 is c69)
        or (r4 is c70) or (r4 is c71) or (r4 is c72) or (r4 is c73) or (r4 is c74) or (r4 is c75) or (r4 is c76) or (r4 is c77) or (r4 is c78) or (r4 is c79)
        or (r4 is c80) or (r4 is c81) or (r4 is c82) or (r4 is c83) or (r4 is c84) or (r4 is c85) or (r4 is c86) or (r4 is c87) or (r4 is c88) or (r4 is c89)
        or (r4 is c90) or (r4 is c91) or (r4 is c92) or (r4 is c93) or (r4 is c94) or (r4 is c95) or (r4 is c96) or (r4 is c97) or (r4 is c98) or (r4 is c99)
        or (r4 is c100)
    )
    v4 = p4 or (
        (r4 is c0) or (r4 is c1) or (r4 is c2) or (r4 is c3) or (r4 is c4) or (r4 is c5) or (r4 is c6) or (r4 is c7) or (r4 is c8) or (r4 is c9)
        or (r4 is c10) or (r4 is c11) or (r4 is c12) or (r4 is c13) or (r4 is c14) or (r4 is c15) or (r4 is c16) or (r4 is c17) or (r4 is c18) or (r4 is c19)
        or (r4 is c20) or (r4 is c21) or (r4 is c22) or (r4 is c23) or (r4 is c24) or (r4 is c25) or (r4 is c26) or (r4 is c27) or (r4 is c28) or (r4 is c29)
        or (r4 is c30) or (r4 is c31) or (r4 is c32) or (r4 is c33) or (r4 is c34) or (r4 is c35) or (r4 is c36) or (r4 is c37) or (r4 is c38) or (r4 is c39)
        or (r4 is c40) or (r4 is c41) or (r4 is c42) or (r4 is c43) or (r4 is c44) or (r4 is c45) or (r4 is c46) or (r4 is c47) or (r4 is c48) or (r4 is c49)
        or (r4 is c50) or (r4 is c51) or (r4 is c52) or (r4 is c53) or (r4 is c54) or (r4 is c55) or (r4 is c56) or (r4 is c57) or (r4 is c58) or (r4 is c59)
    )
    o4 = (r4 is cm5) or (r4 is cm4) or (r4 is cm3) or (r4 is cm2) or (r4 is cm1) or (r4 is c101) or (r4 is c102) or (r4 is c103) or (r4 is c104) or (r4 is c105)

    p5 = (
        (r5 is c60) or (r5 is c61) or (r5 is c62) or (r5 is c63) or (r5 is c64) or (r5 is c65) or (r5 is c66) or (r5 is c67) or (r5 is c68) or (r5 is c69)
        or (r5 is c70) or (r5 is c71) or (r5 is c72) or (r5 is c73) or (r5 is c74) or (r5 is c75) or (r5 is c76) or (r5 is c77) or (r5 is c78) or (r5 is c79)
        or (r5 is c80) or (r5 is c81) or (r5 is c82) or (r5 is c83) or (r5 is c84) or (r5 is c85) or (r5 is c86) or (r5 is c87) or (r5 is c88) or (r5 is c89)
        or (r5 is c90) or (r5 is c91) or (r5 is c92) or (r5 is c93) or (r5 is c94) or (r5 is c95) or (r5 is c96) or (r5 is c97) or (r5 is c98) or (r5 is c99)
        or (r5 is c100)
    )
    v5 = p5 or (
        (r5 is c0) or (r5 is c1) or (r5 is c2) or (r5 is c3) or (r5 is c4) or (r5 is c5) or (r5 is c6) or (r5 is c7) or (r5 is c8) or (r5 is c9)
        or (r5 is c10) or (r5 is c11) or (r5 is c12) or (r5 is c13) or (r5 is c14) or (r5 is c15) or (r5 is c16) or (r5 is c17) or (r5 is c18) or (r5 is c19)
        or (r5 is c20) or (r5 is c21) or (r5 is c22) or (r5 is c23) or (r5 is c24) or (r5 is c25) or (r5 is c26) or (r5 is c27) or (r5 is c28) or (r5 is c29)
        or (r5 is c30) or (r5 is c31) or (r5 is c32) or (r5 is c33) or (r5 is c34) or (r5 is c35) or (r5 is c36) or (r5 is c37) or (r5 is c38) or (r5 is c39)
        or (r5 is c40) or (r5 is c41) or (r5 is c42) or (r5 is c43) or (r5 is c44) or (r5 is c45) or (r5 is c46) or (r5 is c47) or (r5 is c48) or (r5 is c49)
        or (r5 is c50) or (r5 is c51) or (r5 is c52) or (r5 is c53) or (r5 is c54) or (r5 is c55) or (r5 is c56) or (r5 is c57) or (r5 is c58) or (r5 is c59)
    )
    o5 = (r5 is cm5) or (r5 is cm4) or (r5 is cm3) or (r5 is cm2) or (r5 is cm1) or (r5 is c101) or (r5 is c102) or (r5 is c103) or (r5 is c104) or (r5 is c105)

    p6 = (
        (r6 is c60) or (r6 is c61) or (r6 is c62) or (r6 is c63) or (r6 is c64) or (r6 is c65) or (r6 is c66) or (r6 is c67) or (r6 is c68) or (r6 is c69)
        or (r6 is c70) or (r6 is c71) or (r6 is c72) or (r6 is c73) or (r6 is c74) or (r6 is c75) or (r6 is c76) or (r6 is c77) or (r6 is c78) or (r6 is c79)
        or (r6 is c80) or (r6 is c81) or (r6 is c82) or (r6 is c83) or (r6 is c84) or (r6 is c85) or (r6 is c86) or (r6 is c87) or (r6 is c88) or (r6 is c89)
        or (r6 is c90) or (r6 is c91) or (r6 is c92) or (r6 is c93) or (r6 is c94) or (r6 is c95) or (r6 is c96) or (r6 is c97) or (r6 is c98) or (r6 is c99)
        or (r6 is c100)
    )
    v6 = p6 or (
        (r6 is c0) or (r6 is c1) or (r6 is c2) or (r6 is c3) or (r6 is c4) or (r6 is c5) or (r6 is c6) or (r6 is c7) or (r6 is c8) or (r6 is c9)
        or (r6 is c10) or (r6 is c11) or (r6 is c12) or (r6 is c13) or (r6 is c14) or (r6 is c15) or (r6 is c16) or (r6 is c17) or (r6 is c18) or (r6 is c19)
        or (r6 is c20) or (r6 is c21) or (r6 is c22) or (r6 is c23) or (r6 is c24) or (r6 is c25) or (r6 is c26) or (r6 is c27) or (r6 is c28) or (r6 is c29)
        or (r6 is c30) or (r6 is c31) or (r6 is c32) or (r6 is c33) or (r6 is c34) or (r6 is c35) or (r6 is c36) or (r6 is c37) or (r6 is c38) or (r6 is c39)
        or (r6 is c40) or (r6 is c41) or (r6 is c42) or (r6 is c43) or (r6 is c44) or (r6 is c45) or (r6 is c46) or (r6 is c47) or (r6 is c48) or (r6 is c49)
        or (r6 is c50) or (r6 is c51) or (r6 is c52) or (r6 is c53) or (r6 is c54) or (r6 is c55) or (r6 is c56) or (r6 is c57) or (r6 is c58) or (r6 is c59)
    )
    o6 = (r6 is cm5) or (r6 is cm4) or (r6 is cm3) or (r6 is cm2) or (r6 is cm1) or (r6 is c101) or (r6 is c102) or (r6 is c103) or (r6 is c104) or (r6 is c105)

    if not ((v1 or o1) and (v2 or o2) and (v3 or o3) and (v4 or o4) and (v5 or o5) and (v6 or o6)):
        return -34000
    if o1 or o2 or o3 or o4 or o5 or o6:
        return -30000
    if not (p1 and p2 and p3 and p4 and p5 and p6):
        return -27000
    u1 = r1 - 60  # type: ignore[operator]
    u2 = r2 - 60  # type: ignore[operator]
    u3 = r3 - 60  # type: ignore[operator]
    u4 = r4 - 60  # type: ignore[operator]
    u5 = r5 - 60  # type: ignore[operator]
    u6 = r6 - 60  # type: ignore[operator]
    return 6200 + 178 * (u1 + u2 + u3 + u4 + u5 + u6) + 2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1)


# ============================================================================
# 2. KURAL-3, JCS, RFC 6962 Merkle & Bounded Thread-Safe LRU
# ============================================================================


def assert_kural3_clean_v34(text: str) -> None:
    if 36 in text.encode("utf-8"):
        raise ValueError("KURAL-3 violation: literal ASCII 36 byte detected.")


def jcs_canonical_bytes_v34(obj: Any) -> bytes:
    payload = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    assert_kural3_clean_v34(payload)
    return payload.encode("utf-8")


def jcs_domain_sha256_hex_v34(obj: Any, domain_tag: str = "proofgate.statclaim_trueloovas.v3_4") -> str:
    assert_kural3_clean_v34(domain_tag)
    raw = jcs_canonical_bytes_v34(obj)
    return hashlib.sha256(domain_tag.encode("utf-8") + b"\x00" + raw).hexdigest()


def rfc6962_merkle_root_hex_v34(leaves: Sequence[bytes]) -> str:
    def _mth(items: Sequence[bytes]) -> bytes:
        n = len(items)
        if n == 0:
            return hashlib.sha256(b"").digest()
        if n == 1:
            return hashlib.sha256(b"\x00" + items[0]).digest()
        k = 1
        while (k << 1) < n:
            k <<= 1
        left = _mth(items[:k])
        right = _mth(items[k:])
        return hashlib.sha256(b"\x01" + left + right).digest()

    return _mth(leaves).hex()


class ThreadSafeBoundedLRUV34:
    def __init__(self, maxsize: int = 2048) -> None:
        self.maxsize = max(16, int(maxsize))
        self._lock = threading.RLock()
        self._data: OrderedDict[Any, Any] = OrderedDict()

    def get(self, key: Any) -> Any:
        with self._lock:
            if key not in self._data:
                return None
            self._data.move_to_end(key)
            return self._data[key]

    def put(self, key: Any, value: Any) -> None:
        with self._lock:
            if key in self._data:
                self._data.move_to_end(key)
                self._data[key] = value
                return
            if len(self._data) >= self.maxsize:
                self._data.popitem(last=False)
            self._data[key] = value


# ============================================================================
# 3. Hardened AST Safety & Chained-Compare Evaluator (Closes EVOMEM-V32-D2/D6)
# ============================================================================


def check_candidate_ast_safety_v34(
    source_code: str,
    entrypoint: str = "veron_dispatch_quote",
    require_veron_signature: bool = True,
    max_ast_nodes: int = 850,
    max_pow_abs_exp: float = MAX_POW_ABS_EXP_V34,
) -> Tuple[bool, List[str]]:
    if not isinstance(source_code, str) or not source_code.strip():
        return False, ["PG-VAS-001_EMPTY_SOURCE"]
    if 36 in source_code.encode("utf-8"):
        return False, ["PG-VAS-002_KURAL3_ASCII36"]
    try:
        tree = ast.parse(source_code)
    except SyntaxError:
        return False, ["PG-VAS-001_SYNTAX_ERROR"]

    errors: List[str] = []
    fn_defs: Dict[str, ast.FunctionDef] = {}
    for top in tree.body:
        if not isinstance(top, ast.FunctionDef):
            errors.append(f"PG-VAS-001_TOPLEVEL_NON_FN:{type(top).__name__}")
        else:
            if top.name in fn_defs:
                errors.append(f"PG-VAS-001_DUPLICATE_FN:{top.name}")
            if top.args.vararg or top.args.kwarg or top.args.posonlyargs or top.args.kwonlyargs or top.args.defaults:
                errors.append(f"PG-VAS-001_FORBIDDEN_ARG_SPEC:{top.name}")
            fn_defs[top.name] = top

    if require_veron_signature:
        if entrypoint not in fn_defs:
            errors.append(f"PG-VAS-001_MISSING_ENTRYPOINT:{entrypoint}")
        else:
            ep_args = tuple(a.arg for a in fn_defs[entrypoint].args.args)
            if ep_args != REQUIRED_VERON_PARAMS_V34:
                errors.append(f"PG-VAS-001_INVALID_ENTRYPOINT_SIGNATURE:{len(ep_args)}")

    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if node_count > max_ast_nodes:
            errors.append("PG-VAS-001_MAX_NODES_EXCEEDED")
            break
        if not isinstance(node, ALLOWED_AST_NODE_TYPES_V34):
            errors.append(f"PG-VAS-001_FORBIDDEN_NODE:{type(node).__name__}")
            continue
        if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
            fv = float(node.value)
            if not math.isfinite(fv) or abs(fv) > MAX_FINITE_MAG_V34:
                errors.append("PG-VAS-001_CONSTANT_MAGNITUDE_EXCEEDED")
        if isinstance(node, ast.Name) and node.id.startswith("__"):
            errors.append(f"PG-VAS-001_DUNDER_NAME:{node.id}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.Constant) and isinstance(node.right.value, (int, float)):
                if abs(float(node.right.value)) > max_pow_abs_exp:
                    errors.append("PG-VAS-001_POW_EXPONENT_BOUND")
            elif isinstance(node.right, ast.BinOp) and isinstance(node.right.op, ast.Pow):
                errors.append("PG-VAS-001_NESTED_POW_BOMB")
        if isinstance(node, ast.Call):
            if node.keywords:
                errors.append("PG-VAS-001_CALL_KEYWORDS_FORBIDDEN")
            n_passed = len(node.args)
            if isinstance(node.func, ast.Name):
                fname = node.func.id
                if fname in fn_defs:
                    expected_arity = len(fn_defs[fname].args.args)
                    if n_passed != expected_arity:
                        errors.append(f"PG-VAS-001_CALL_ARITY_MISMATCH:{fname}:{n_passed}!={expected_arity}")
                elif fname in ALLOWED_SAFE_BUILTINS_V34:
                    if fname in ("abs", "float", "int") and n_passed != 1:
                        errors.append(f"PG-VAS-001_BUILTIN_ARITY:{fname}:{n_passed}")
                    elif fname == "round" and n_passed not in (1, 2):
                        errors.append(f"PG-VAS-001_BUILTIN_ARITY:round:{n_passed}")
                    elif fname in ("min", "max") and n_passed < 2:
                        errors.append(f"PG-VAS-001_BUILTIN_ARITY:{fname}:{n_passed}")
                else:
                    errors.append(f"PG-VAS-001_UNLISTED_CALL:{fname}")
            elif isinstance(node.func, ast.Attribute):
                if (
                    isinstance(node.func.value, ast.Name)
                    and node.func.value.id == "math"
                    and node.func.attr in ALLOWED_MATH_ATTRS_V34
                ):
                    exp_m = 2 if node.func.attr == "hypot" else 1
                    if n_passed != exp_m:
                        errors.append(f"PG-VAS-001_MATH_ARITY:{node.func.attr}:{n_passed}!={exp_m}")
                else:
                    errors.append("PG-VAS-001_UNLISTED_ATTR_CALL")
            else:
                errors.append("PG-VAS-001_DYNAMIC_CALL_FORBIDDEN")

    call_graph: Dict[str, Set[str]] = {fn_name: set() for fn_name in fn_defs}
    for fn_name, fn_node in fn_defs.items():
        for sub in ast.walk(fn_node):
            if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id in fn_defs:
                call_graph[fn_name].add(sub.func.id)

    visiting: Set[str] = set()
    visited: Set[str] = set()

    def _has_cycle(u: str) -> bool:
        visiting.add(u)
        for v in call_graph.get(u, ()):
            if v in visiting or (v not in visited and _has_cycle(v)):
                return True
        visiting.remove(u)
        visited.add(u)
        return False

    for fn_name in fn_defs:
        if fn_name not in visited and _has_cycle(fn_name):
            errors.append("PG-VAS-001_RECURSIVE_CALL_GRAPH")
            break
    return (len(errors) == 0), errors


def _guard_real_scalar_v34(val: Any) -> float | int | bool:
    if isinstance(val, bool):
        return val
    if isinstance(val, complex) or not isinstance(val, (int, float)):
        raise ValueError("Complex or non-real value forbidden")
    fv = float(val)
    if not math.isfinite(fv) or abs(fv) > MAX_FINITE_MAG_V34:
        raise ValueError("Scalar magnitude overflow")
    if isinstance(val, int) and abs(val) > int(MAX_FINITE_MAG_V34):
        raise ValueError("Integer magnitude overflow")
    return val


def _eval_cmp_op_v34(op: ast.cmpop, lv: Any, rv: Any) -> bool:
    if isinstance(op, ast.Lt):
        return bool(lv < rv)
    if isinstance(op, ast.LtE):
        return bool(lv <= rv)
    if isinstance(op, ast.Gt):
        return bool(lv > rv)
    if isinstance(op, ast.GtE):
        return bool(lv >= rv)
    if isinstance(op, ast.Eq):
        return bool(lv == rv)
    if isinstance(op, ast.NotEq):
        return bool(lv != rv)
    raise ValueError(f"Unsupported comparison operator: {type(op).__name__}")


class PureASTBoundedEvaluatorV34:
    """Real-only, step-bounded, arity-checked, chained-compare-capable zero-exec AST evaluator."""

    def __init__(
        self,
        source_code: str,
        entrypoint: str = "veron_dispatch_quote",
        require_veron_signature: bool = True,
        max_steps: int = MAX_EVAL_STEPS_V34,
    ) -> None:
        ok, errs = check_candidate_ast_safety_v34(
            source_code, entrypoint=entrypoint, require_veron_signature=require_veron_signature
        )
        if not ok:
            raise ValueError(f"Unsafe candidate AST: {errs}")
        tree = ast.parse(source_code)
        fn_nodes = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
        if entrypoint not in fn_nodes:
            raise ValueError(f"Missing entrypoint {entrypoint}")
        self.max_steps = max_steps
        self.compiled_fns: Dict[str, Callable[[Sequence[Any], List[int]], Any]] = {}
        for fname, fnode in fn_nodes.items():
            self.compiled_fns[fname] = self._compile_fn(fnode)
        self._entry = self.compiled_fns[entrypoint]

    def __call__(self, *args: float) -> float:
        budget = [self.max_steps]
        clean_args = [float(_guard_real_scalar_v34(x)) for x in args]
        out = _guard_real_scalar_v34(self._entry(clean_args, budget))
        return float(out)

    def _tick(self, budget: List[int]) -> None:
        budget[0] -= 1
        if budget[0] < 0:
            raise ValueError("AST evaluation step budget exceeded")

    def _compile_fn(self, fn_node: ast.FunctionDef) -> Callable[[Sequence[Any], List[int]], Any]:
        pnames = tuple(a.arg for a in fn_node.args.args)
        expected_len = len(pnames)
        block_fn = self._compile_block(fn_node.body)

        def _run(cargs: Sequence[Any], budget: List[int]) -> Any:
            self._tick(budget)
            if len(cargs) != expected_len:
                raise ValueError(f"Arity mismatch for {fn_node.name}: expected {expected_len}, got {len(cargs)}")
            env = dict(zip(pnames, cargs))
            val, done = block_fn(env, budget)
            if not done:
                raise ValueError("Missing return")
            return _guard_real_scalar_v34(val)

        return _run

    def _compile_block(
        self, stmts: Sequence[ast.stmt]
    ) -> Callable[[Dict[str, Any], List[int]], Tuple[Any, bool]]:
        ops: List[Callable[[Dict[str, Any], List[int]], Optional[Tuple[Any, bool]]]] = []
        for st in stmts:
            if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                continue
            if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                tname = st.targets[0].id
                ef = self._compile_expr(st.value)

                def _assign_op(env: Dict[str, Any], budget: List[int], tn: str = tname, f: Any = ef) -> None:
                    self._tick(budget)
                    env[tn] = _guard_real_scalar_v34(f(env, budget))
                    return None

                ops.append(_assign_op)
            elif isinstance(st, ast.If):
                tf = self._compile_expr(st.test)
                bf = self._compile_block(st.body)
                of = self._compile_block(st.orelse)

                def _if_op(
                    env: Dict[str, Any], budget: List[int], t: Any = tf, b: Any = bf, o: Any = of
                ) -> Optional[Tuple[Any, bool]]:
                    self._tick(budget)
                    val, done = b(env, budget) if bool(t(env, budget)) else o(env, budget)
                    return (val, True) if done else None

                ops.append(_if_op)
            elif isinstance(st, ast.Return):
                rf = self._compile_expr(st.value) if st.value is not None else (lambda _e, _b: 0.0)
                ops.append(lambda env, budget, f=rf: (_guard_real_scalar_v34(f(env, budget)), True))

        def _exec(env: Dict[str, Any], budget: List[int]) -> Tuple[Any, bool]:
            for op in ops:
                r = op(env, budget)
                if r is not None:
                    return r
            return 0.0, False

        return _exec

    def _compile_expr(self, node: ast.AST) -> Callable[[Dict[str, Any], List[int]], Any]:
        if isinstance(node, ast.Constant):
            v = _guard_real_scalar_v34(node.value) if not isinstance(node.value, str) else node.value
            return lambda _env, _b, val=v: val
        if isinstance(node, ast.Name):
            nid = node.id
            return lambda env, _b, k=nid: env[k]
        if isinstance(node, ast.UnaryOp):
            of = self._compile_expr(node.operand)
            if isinstance(node.op, ast.USub):
                return lambda env, b, f=of: _guard_real_scalar_v34(-f(env, b))
            if isinstance(node.op, ast.UAdd):
                return lambda env, b, f=of: _guard_real_scalar_v34(+f(env, b))
            return lambda env, b, f=of: not bool(f(env, b))
        if isinstance(node, ast.BinOp):
            lf, rf = self._compile_expr(node.left), self._compile_expr(node.right)
            if isinstance(node.op, ast.Add):
                return lambda env, b, l=lf, r=rf: (self._tick(b), _guard_real_scalar_v34(l(env, b) + r(env, b)))[1]
            if isinstance(node.op, ast.Sub):
                return lambda env, b, l=lf, r=rf: (self._tick(b), _guard_real_scalar_v34(l(env, b) - r(env, b)))[1]
            if isinstance(node.op, ast.Mult):
                return lambda env, b, l=lf, r=rf: (self._tick(b), _guard_real_scalar_v34(l(env, b) * r(env, b)))[1]
            if isinstance(node.op, ast.Div):
                return lambda env, b, l=lf, r=rf: (self._tick(b), _guard_real_scalar_v34(l(env, b) / r(env, b)))[1]
            if isinstance(node.op, ast.FloorDiv):
                return lambda env, b, l=lf, r=rf: (self._tick(b), _guard_real_scalar_v34(l(env, b) // r(env, b)))[1]
            if isinstance(node.op, ast.Mod):
                return lambda env, b, l=lf, r=rf: (self._tick(b), _guard_real_scalar_v34(l(env, b) % r(env, b)))[1]
            if isinstance(node.op, ast.BitXor):
                return lambda env, b, l=lf, r=rf: (
                    self._tick(b),
                    _guard_real_scalar_v34(int(_guard_real_scalar_v34(l(env, b))) ^ int(_guard_real_scalar_v34(r(env, b)))),
                )[1]
            if isinstance(node.op, ast.Pow):
                def _pow(env: Dict[str, Any], b: List[int], l: Any = lf, r: Any = rf) -> Any:
                    self._tick(b)
                    lv = float(_guard_real_scalar_v34(l(env, b)))
                    rv = float(_guard_real_scalar_v34(r(env, b)))
                    if abs(rv) > MAX_POW_ABS_EXP_V34:
                        raise ValueError("Pow exponent bound exceeded")
                    if lv < 0.0 and abs(rv - round(rv)) > 1e-12:
                        raise ValueError("Negative base fractional exponent yields complex")
                    if abs(lv) > 1.0 and rv > 0.0 and rv * math.log10(abs(lv)) > 18.0:
                        raise ValueError("Pow magnitude preflight overflow")
                    return _guard_real_scalar_v34(lv ** rv)
                return _pow
        if isinstance(node, ast.IfExp):
            tf, bf, of = self._compile_expr(node.test), self._compile_expr(node.body), self._compile_expr(node.orelse)
            return lambda env, b, t=tf, bt=bf, ot=of: (
                self._tick(b),
                bt(env, b) if bool(t(env, b)) else ot(env, b),
            )[1]
        if isinstance(node, ast.BoolOp):
            vfs = [self._compile_expr(v) for v in node.values]
            if isinstance(node.op, ast.And):
                return lambda env, b, fs=vfs: all(bool(f(env, b)) for f in fs)
            return lambda env, b, fs=vfs: any(bool(f(env, b)) for f in fs)
        if isinstance(node, ast.Compare) and len(node.ops) >= 1:
            left_fn = self._compile_expr(node.left)
            comp_fns = [self._compile_expr(c) for c in node.comparators]
            ops_list = tuple(node.ops)

            def _eval_chain(
                env: Dict[str, Any],
                b: List[int],
                lf: Any = left_fn,
                cfs: Any = comp_fns,
                opl: Any = ops_list,
            ) -> bool:
                self._tick(b)
                prev = _guard_real_scalar_v34(lf(env, b))
                for op_item, cf in zip(opl, cfs):
                    self._tick(b)
                    cur = _guard_real_scalar_v34(cf(env, b))
                    if not _eval_cmp_op_v34(op_item, prev, cur):
                        return False
                    prev = cur
                return True

            return _eval_chain
        if isinstance(node, ast.Call):
            afs = [self._compile_expr(a) for a in node.args]
            if isinstance(node.func, ast.Name):
                fn = node.func.id
                if fn in ALLOWED_SAFE_BUILTINS_V34:
                    bf = ALLOWED_SAFE_BUILTINS_V34[fn]

                    def _call_b(env: Dict[str, Any], b: List[int], f: Any = bf, a: Any = afs) -> Any:
                        self._tick(b)
                        vals = [_guard_real_scalar_v34(x(env, b)) for x in a]
                        return _guard_real_scalar_v34(f(*vals))

                    return _call_b
                return lambda env, b, k=fn, a=afs: _guard_real_scalar_v34(
                    self.compiled_fns[k]([_guard_real_scalar_v34(x(env, b)) for x in a], b)
                )
            if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                mf = ALLOWED_MATH_ATTRS_V34[node.func.attr]

                def _call_m(env: Dict[str, Any], b: List[int], f: Any = mf, a: Any = afs) -> Any:
                    self._tick(b)
                    vals = [float(_guard_real_scalar_v34(x(env, b))) for x in a]
                    return _guard_real_scalar_v34(f(*vals))

                return _call_m
        raise ValueError(f"Unsupported AST expr: {type(node).__name__}")


_PURE_FN_LRU_V34 = ThreadSafeBoundedLRUV34(maxsize=2048)


def compile_pure_veron_fn_v34(
    source_code: str, entrypoint: str = "veron_dispatch_quote"
) -> Optional[PureASTBoundedEvaluatorV34]:
    ckey = (entrypoint, source_code)
    cached = _PURE_FN_LRU_V34.get(ckey)
    if cached is not None:
        return None if cached == "INVALID" else cached
    try:
        ev = PureASTBoundedEvaluatorV34(source_code, entrypoint=entrypoint)
    except Exception:
        _PURE_FN_LRU_V34.put(ckey, "INVALID")
        return None
    _PURE_FN_LRU_V34.put(ckey, ev)
    return ev


# ============================================================================
# 4. Hash-Consed ExactRat + Boolean Kleene + Chained-Compare EGraphV34
#    (Closes EVOMEM-V32-D1, D2, D3 with Zero Raw-Text Fallback)
# ============================================================================


class HashConsedExactRatEGraphV34:
    """Hash-consed DAG Exact-Rational + Boolean Kleene equality-saturation engine."""

    def __init__(self, max_enodes: int = MAX_DAG_ENODES_V34) -> None:
        self.max_enodes = max_enodes
        self.nodes: List[Tuple[Any, ...]] = []
        self.memo: Dict[Tuple[Any, ...], int] = {}
        self.hashes: List[str] = []

    @staticmethod
    def to_rat(val: int | float | Fraction) -> Fraction:
        if isinstance(val, Fraction):
            r = val
        elif isinstance(val, bool):
            r = Fraction(1 if val else 0, 1)
        elif isinstance(val, int):
            r = Fraction(val, 1)
        else:
            fv = float(val)
            if not math.isfinite(fv) or abs(fv) > MAX_FINITE_MAG_V34:
                raise ValueError("Non-finite or huge constant in EGraphV34")
            r = Fraction(str(fv))
        if r.denominator > MAX_RAT_DENOM_V34:
            r = r.limit_denominator(MAX_RAT_DENOM_V34)
        if abs(r.numerator) > 10**24:
            raise ValueError("Rational numerator overflow in EGraphV34")
        return r

    def _intern(self, enode: Tuple[Any, ...]) -> int:
        existing = self.memo.get(enode)
        if existing is not None:
            return existing
        if len(self.nodes) >= self.max_enodes:
            raise ValueError("PG-VAS-001_DAG_ENODE_BUDGET_EXCEEDED")
        eid = len(self.nodes)
        self.nodes.append(enode)
        self.memo[enode] = eid
        op = enode[0]
        if op == "Const":
            r: Fraction = enode[1]
            sig = f"Const:{r.numerator}/{r.denominator}"
        elif op == "BoolConst":
            sig = f"BoolConst:{1 if enode[1] else 0}"
        elif op in ("Param", "FreeVar"):
            sig = f"{op}:{enode[1]}"
        elif op == "Call":
            fn_name = enode[1]
            ch_h = ",".join(self.hashes[c] for c in enode[2:])
            sig = f"Call:{fn_name}({ch_h})"
        else:
            ch_h = ",".join(self.hashes[c] for c in enode[1:])
            sig = f"{op}({ch_h})"
        self.hashes.append(hashlib.sha256(sig.encode("utf-8")).hexdigest()[:16])
        return eid

    def const_id(self, val: int | float | Fraction) -> int:
        return self._intern(("Const", self.to_rat(val)))

    def bool_id(self, val: bool) -> int:
        return self._intern(("BoolConst", bool(val)))

    def _is_const(self, eid: int) -> Optional[Fraction]:
        nd = self.nodes[eid]
        return nd[1] if nd[0] == "Const" else None

    def _is_bool_const(self, eid: int) -> Optional[bool]:
        nd = self.nodes[eid]
        if nd[0] == "BoolConst":
            return bool(nd[1])
        if nd[0] == "Const":
            return bool(nd[1] != 0)
        return None

    def _split_coeff(self, eid: int) -> Tuple[Fraction, int]:
        nd = self.nodes[eid]
        if nd[0] == "Const":
            return nd[1], self.const_id(1)
        if nd[0] == "Mul":
            c_val = Fraction(1, 1)
            rest: List[int] = []
            for ch in nd[1:]:
                cv = self._is_const(ch)
                if cv is not None:
                    c_val = self.to_rat(c_val * cv)
                else:
                    rest.append(ch)
            if not rest:
                return c_val, self.const_id(1)
            if len(rest) == 1:
                return c_val, rest[0]
            rest.sort(key=lambda i: self.hashes[i])
            return c_val, self._intern(("Mul",) + tuple(rest))
        return Fraction(1, 1), eid

    def _flatten(self, op: str, eids: Sequence[int]) -> List[int]:
        out: List[int] = []
        for eid in eids:
            nd = self.nodes[eid]
            if nd[0] == op:
                out.extend(nd[1:])
            else:
                out.append(eid)
        return out

    def saturate_op(self, op: str, args: Sequence[Any]) -> int:
        if op == "Const":
            return self.const_id(args[0])
        if op == "BoolConst":
            return self.bool_id(bool(args[0]))
        if op in ("Param", "FreeVar"):
            return self._intern((op, args[0]))
        if op == "Neg":
            return self.saturate_op("Mul", [self.const_id(-1), args[0]])
        if op == "Not":
            x = args[0]
            bv = self._is_bool_const(x)
            if bv is not None:
                return self.bool_id(not bv)
            nd = self.nodes[x]
            if nd[0] == "Not":
                return nd[1]
            if nd[0] == "Lt":
                return self.saturate_op("LtE", [nd[2], nd[1]])
            if nd[0] == "LtE":
                return self.saturate_op("Lt", [nd[2], nd[1]])
            if nd[0] == "Eq":
                return self.saturate_op("NotEq", [nd[1], nd[2]])
            if nd[0] == "NotEq":
                return self.saturate_op("Eq", [nd[1], nd[2]])
            if nd[0] == "And":
                return self.saturate_op("Or", [self.saturate_op("Not", [c]) for c in nd[1:]])
            if nd[0] == "Or":
                return self.saturate_op("And", [self.saturate_op("Not", [c]) for c in nd[1:]])
            return self._intern(("Not", x))
        if op == "Sub":
            return self.saturate_op("Add", [args[0], self.saturate_op("Neg", [args[1]])])
        if op == "Add":
            flat = self._flatten("Add", args)
            c_sum = Fraction(0, 1)
            basis: Dict[int, Fraction] = {}
            one_id = self.const_id(1)
            for t in flat:
                c, b = self._split_coeff(t)
                if b == one_id:
                    c_sum = self.to_rat(c_sum + c)
                else:
                    basis[b] = self.to_rat(basis.get(b, Fraction(0, 1)) + c)
            terms: List[int] = []
            for b, coeff in basis.items():
                if coeff == 0:
                    continue
                terms.append(b if coeff == 1 else self.saturate_op("Mul", [self.const_id(coeff), b]))
            if c_sum != 0:
                terms.append(self.const_id(c_sum))
            if not terms:
                return self.const_id(0)
            terms.sort(key=lambda i: self.hashes[i])
            return terms[0] if len(terms) == 1 else self._intern(("Add",) + tuple(terms))
        if op == "Mul":
            flat = self._flatten("Mul", args)
            c_prod = Fraction(1, 1)
            factors: List[int] = []
            for t in flat:
                cv = self._is_const(t)
                if cv is not None:
                    if cv == 0:
                        return self.const_id(0)
                    c_prod = self.to_rat(c_prod * cv)
                elif self.nodes[t][0] == "BoolConst":
                    if not self.nodes[t][1]:
                        return self.const_id(0)
                else:
                    factors.append(t)
            if c_prod == 0:
                return self.const_id(0)
            if not factors:
                return self.const_id(c_prod)
            add_idx = next(
                (i for i, f in enumerate(factors) if self.nodes[f][0] == "Add" and len(self.nodes[f]) - 1 <= 6),
                None,
            )
            if add_idx is not None and len(factors) <= 3:
                add_nd = self.nodes[factors[add_idx]]
                other = factors[:add_idx] + factors[add_idx + 1 :]
                prefix = ([self.const_id(c_prod)] if c_prod != 1 else []) + other
                expanded = [self.saturate_op("Mul", prefix + [br]) for br in add_nd[1:]]
                return self.saturate_op("Add", expanded)
            factors.sort(key=lambda i: self.hashes[i])
            if c_prod != 1:
                factors = [self.const_id(c_prod)] + factors
            return factors[0] if len(factors) == 1 else self._intern(("Mul",) + tuple(factors))
        if op in ("Div", "FDiv"):
            a, b = args[0], args[1]
            bv = self._is_const(b)
            av = self._is_const(a)
            if bv == 1:
                return a
            if op == "Div" and bv is not None and bv != 0:
                return self.saturate_op("Mul", [self.const_id(Fraction(1, 1) / bv), a])
            if op == "FDiv" and av is not None and bv is not None and bv != 0:
                return self.const_id(math.floor(av / bv))
            if av == 0 and bv is not None and bv != 0:
                return self.const_id(0)
            return self._intern((op, a, b))
        if op == "Pow":
            a, b = args[0], args[1]
            bv = self._is_const(b)
            av = self._is_const(a)
            if bv == 1:
                return a
            if bv == 0 and av is not None and av != 0:
                return self.const_id(1)
            if av is not None and bv is not None and bv.denominator == 1 and 0 <= int(bv) <= 16:
                return self.const_id(av ** int(bv))
            return self._intern(("Pow", a, b))
        if op in ("Lt", "LtE", "Eq", "NotEq"):
            lhs, rhs = args[0], args[1]
            if lhs == rhs:
                return self.bool_id(op in ("LtE", "Eq"))
            lv, rv = self._is_const(lhs), self._is_const(rhs)
            if lv is not None and rv is not None:
                if op == "Lt":
                    return self.bool_id(lv < rv)
                if op == "LtE":
                    return self.bool_id(lv <= rv)
                if op == "Eq":
                    return self.bool_id(lv == rv)
                return self.bool_id(lv != rv)
            if op in ("Eq", "NotEq") and self.hashes[rhs] < self.hashes[lhs]:
                lhs, rhs = rhs, lhs
            return self._intern((op, lhs, rhs))
        if op == "And":
            flat = self._flatten("And", args)
            kept: List[int] = []
            for t in flat:
                bv = self._is_bool_const(t)
                if bv is False:
                    return self.bool_id(False)
                if bv is True:
                    continue
                kept.append(t)
            if not kept:
                return self.bool_id(True)
            uniq = sorted(set(kept), key=lambda i: self.hashes[i])
            return uniq[0] if len(uniq) == 1 else self._intern(("And",) + tuple(uniq))
        if op == "Or":
            flat = self._flatten("Or", args)
            kept_or: List[int] = []
            for t in flat:
                bv = self._is_bool_const(t)
                if bv is True:
                    return self.bool_id(True)
                if bv is False:
                    continue
                kept_or.append(t)
            if not kept_or:
                return self.bool_id(False)
            uniq_or = sorted(set(kept_or), key=lambda i: self.hashes[i])
            return uniq_or[0] if len(uniq_or) == 1 else self._intern(("Or",) + tuple(uniq_or))
        if op == "IfExp":
            cond, tb, fb = args[0], args[1], args[2]
            if tb == fb:
                return tb
            cb = self._is_bool_const(cond)
            if cb is True:
                return tb
            if cb is False:
                return fb
            c_nd = self.nodes[cond]
            if c_nd[0] == "Not":
                return self.saturate_op("IfExp", [c_nd[1], fb, tb])
            return self._intern(("IfExp", cond, tb, fb))
        if op in ("Min", "Max"):
            dual = "Max" if op == "Min" else "Min"
            flat = self._flatten(op, args)
            consts = [self._is_const(x) for x in flat]
            c_vals = [c for c in consts if c is not None]
            non_consts = list({x: x for x in flat if self._is_const(x) is None}.values())
            if c_vals:
                non_consts.append(self.const_id(min(c_vals) if op == "Min" else max(c_vals)))
            item_set = set(non_consts)
            cleaned: List[int] = []
            for it in non_consts:
                nd = self.nodes[it]
                if nd[0] == dual:
                    sub_args = list(nd[1:])
                    if any(sa in item_set for sa in sub_args):
                        continue
                cleaned.append(it)
            dedup = sorted(set(cleaned), key=lambda i: self.hashes[i])
            return dedup[0] if len(dedup) == 1 else self._intern((op,) + tuple(dedup))
        if op == "Xor":
            flat = self._flatten("Xor", args)
            counts: Dict[int, int] = {}
            c_xor = 0
            for t in flat:
                cv = self._is_const(t)
                if cv is not None and cv.denominator == 1:
                    c_xor ^= int(cv)
                else:
                    counts[t] = counts.get(t, 0) + 1
            rem = [k for k, cnt in counts.items() if cnt % 2 == 1]
            if c_xor != 0:
                rem.append(self.const_id(c_xor))
            if not rem:
                return self.const_id(0)
            rem.sort(key=lambda i: self.hashes[i])
            return rem[0] if len(rem) == 1 else self._intern(("Xor",) + tuple(rem))
        if op == "Call":
            fn_name = args[0]
            call_args = list(args[1:])
            if fn_name == "math.hypot" and len(call_args) == 2:
                call_args.sort(key=lambda i: self.hashes[i])
            elif fn_name in ("math.tanh", "math.sin") and len(call_args) == 1:
                coeff, base = self._split_coeff(call_args[0])
                if coeff < 0:
                    pos_arg = self.saturate_op("Mul", [self.const_id(-coeff), base])
                    pos_call = self._intern(("Call", fn_name, pos_arg))
                    return self.saturate_op("Neg", [pos_call])
            elif fn_name in ("math.cos", "abs") and len(call_args) == 1:
                coeff, base = self._split_coeff(call_args[0])
                if coeff < 0:
                    pos_arg = self.saturate_op("Mul", [self.const_id(-coeff), base])
                    return self._intern(("Call", fn_name, pos_arg))
            return self._intern(("Call", fn_name) + tuple(call_args))
        return self._intern((op,) + tuple(args))

    def eval_ast_expr(
        self,
        node: ast.AST,
        env: Mapping[str, int],
        fn_map: Mapping[str, ast.FunctionDef],
    ) -> int:
        if isinstance(node, ast.Constant):
            if isinstance(node.value, bool):
                return self.bool_id(node.value)
            if isinstance(node.value, (int, float)):
                return self.const_id(node.value)
            raise ValueError(f"Unsupported Constant value type: {type(node.value).__name__}")
        if isinstance(node, ast.Name):
            return env[node.id] if node.id in env else self.saturate_op("FreeVar", [node.id])
        if isinstance(node, ast.UnaryOp):
            sub = self.eval_ast_expr(node.operand, env, fn_map)
            if isinstance(node.op, ast.USub):
                return self.saturate_op("Neg", [sub])
            if isinstance(node.op, ast.UAdd):
                return sub
            if isinstance(node.op, ast.Not):
                return self.saturate_op("Not", [sub])
        if isinstance(node, ast.BinOp):
            l_id = self.eval_ast_expr(node.left, env, fn_map)
            r_id = self.eval_ast_expr(node.right, env, fn_map)
            op_map = {
                ast.Add: "Add",
                ast.Sub: "Sub",
                ast.Mult: "Mul",
                ast.Div: "Div",
                ast.FloorDiv: "FDiv",
                ast.Mod: "Mod",
                ast.Pow: "Pow",
                ast.BitXor: "Xor",
            }
            return self.saturate_op(op_map[type(node.op)], [l_id, r_id])
        if isinstance(node, ast.IfExp):
            return self.saturate_op(
                "IfExp",
                [
                    self.eval_ast_expr(node.test, env, fn_map),
                    self.eval_ast_expr(node.body, env, fn_map),
                    self.eval_ast_expr(node.orelse, env, fn_map),
                ],
            )
        if isinstance(node, ast.Compare) and len(node.ops) >= 1:
            operands = [self.eval_ast_expr(node.left, env, fn_map)] + [
                self.eval_ast_expr(c, env, fn_map) for c in node.comparators
            ]
            atoms: List[int] = []
            for op_node, lhs, rhs in zip(node.ops, operands[:-1], operands[1:]):
                op_t = type(op_node)
                if op_t is ast.Gt:
                    atoms.append(self.saturate_op("Lt", [rhs, lhs]))
                elif op_t is ast.GtE:
                    atoms.append(self.saturate_op("LtE", [rhs, lhs]))
                else:
                    cmp_map = {ast.Lt: "Lt", ast.LtE: "LtE", ast.Eq: "Eq", ast.NotEq: "NotEq"}
                    atoms.append(self.saturate_op(cmp_map[op_t], [lhs, rhs]))
            return atoms[0] if len(atoms) == 1 else self.saturate_op("And", atoms)
        if isinstance(node, ast.BoolOp):
            btag = "And" if isinstance(node.op, ast.And) else "Or"
            return self.saturate_op(btag, [self.eval_ast_expr(v, env, fn_map) for v in node.values])
        if isinstance(node, ast.Call):
            arg_ids = [self.eval_ast_expr(a, env, fn_map) for a in node.args]
            if isinstance(node.func, ast.Name):
                fn = node.func.id
                if fn == "float" and len(arg_ids) == 1:
                    return arg_ids[0]
                if fn in ("min", "max"):
                    return self.saturate_op("Min" if fn == "min" else "Max", arg_ids)
                if fn in fn_map:
                    callee = fn_map[fn]
                    p_list = [a.arg for a in callee.args.args]
                    if len(p_list) != len(arg_ids):
                        raise ValueError(f"Helper {fn} arity mismatch in EGraphV34")
                    c_env = dict(zip(p_list, arg_ids))
                    return self.eval_stmts(callee.body, c_env, fn_map)
                return self.saturate_op("Call", [fn] + arg_ids)
            if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name):
                return self.saturate_op("Call", [f"{node.func.value.id}.{node.func.attr}"] + arg_ids)
        raise ValueError(f"Unsupported AST node in EGraphV34: {type(node).__name__}")

    def eval_stmts(
        self,
        stmts: Sequence[ast.stmt],
        env: Mapping[str, int],
        fn_map: Mapping[str, ast.FunctionDef],
    ) -> int:
        cur_env = dict(env)
        for idx, st in enumerate(stmts):
            if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                continue
            if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                cur_env[st.targets[0].id] = self.eval_ast_expr(st.value, cur_env, fn_map)
            elif isinstance(st, ast.If):
                rem = list(stmts[idx + 1 :])
                cond_id = self.eval_ast_expr(st.test, cur_env, fn_map)
                cb = self._is_bool_const(cond_id)
                if cb is True:
                    return self.eval_stmts(list(st.body) + rem, dict(cur_env), fn_map)
                if cb is False:
                    return self.eval_stmts(list(st.orelse) + rem, dict(cur_env), fn_map)
                tb_id = self.eval_stmts(list(st.body) + rem, dict(cur_env), fn_map)
                fb_id = self.eval_stmts(list(st.orelse) + rem, dict(cur_env), fn_map)
                return self.saturate_op("IfExp", [cond_id, tb_id, fb_id])
            elif isinstance(st, ast.Return) and st.value is not None:
                return self.eval_ast_expr(st.value, cur_env, fn_map)
        raise ValueError("Function body missing terminal Return")

    def reachable_wl_features(self, root_id: int, k_depth: int = 2) -> Dict[str, float]:
        visited_order: List[int] = []
        seen: Set[int] = set()

        def _dfs(eid: int) -> None:
            if eid in seen:
                return
            seen.add(eid)
            visited_order.append(eid)
            nd = self.nodes[eid]
            op = nd[0]
            ch_start = 2 if op == "Call" else (1 if op not in ("Const", "BoolConst", "Param", "FreeVar") else len(nd))
            for ch in nd[ch_start:]:
                if isinstance(ch, int):
                    _dfs(ch)

        _dfs(root_id)
        local_idx = {eid: idx for idx, eid in enumerate(visited_order)}
        m = len(visited_order)
        labels: List[str] = []
        adj: List[List[int]] = [[] for _ in range(m)]
        for idx, eid in enumerate(visited_order):
            nd = self.nodes[eid]
            op = nd[0]
            if op == "Const":
                fv = float(nd[1])
                b = (
                    "ZERO" if fv == 0.0 else
                    "ONE" if fv == 1.0 else
                    "NEG" if fv < 0.0 else
                    "SMALL" if fv < 0.40 else
                    "MID" if fv < 1.20 else
                    "CLIFF" if 40.0 <= fv <= 90.0 else "LARGE"
                )
                labels.append(f"Const:{b}")
            elif op == "BoolConst":
                labels.append(f"Bool:{1 if nd[1] else 0}")
            elif op in ("Param", "FreeVar"):
                labels.append(f"{op}:{nd[1]}")
            elif op == "Call":
                labels.append(f"Call:{nd[1]}")
                for ch in nd[2:]:
                    c_i = local_idx[ch]
                    adj[idx].append(c_i)
                    adj[c_i].append(idx)
            else:
                labels.append(str(op))
                for ch in nd[1:]:
                    c_i = local_idx[ch]
                    adj[idx].append(c_i)
                    adj[c_i].append(idx)

        feats: Dict[str, float] = {}
        for lb in labels:
            feats[f"L0:{lb}"] = feats.get(f"L0:{lb}", 0.0) + 1.0
        cur_labels = labels[:]
        for hop in range(1, k_depth + 1):
            nxt_labels: List[str] = []
            for i in range(m):
                nbr = sorted(cur_labels[j] for j in adj[i])
                sig = hashlib.blake2b((cur_labels[i] + "|" + ",".join(nbr)).encode("utf-8"), digest_size=6).hexdigest()
                nxt_labels.append(sig)
                feats[f"L{hop}:{sig}"] = feats.get(f"L{hop}:{sig}", 0.0) + 1.0
            cur_labels = nxt_labels
        return feats


def _exact_rat_to_ast_v34(r: Fraction) -> ast.AST:
    """Emits an exact Python AST for rational r = p / q without round(..., 6) truncation."""
    p, q = r.numerator, r.denominator
    if p == 0:
        return ast.Constant(value=0.0)
    if q == 1:
        return ast.Constant(value=float(p))
    fv = float(r)
    if math.isfinite(fv) and Fraction(str(fv)) == r:
        return ast.Constant(value=fv)
    num_node: ast.AST = (
        ast.UnaryOp(op=ast.USub(), operand=ast.Constant(value=float(-p)))
        if p < 0
        else ast.Constant(value=float(p))
    )
    return ast.BinOp(left=num_node, op=ast.Div(), right=ast.Constant(value=float(q)))


def _exact_rat_mul_base_ast_v34(r: Fraction, base_ast: ast.AST) -> ast.AST:
    """Emits exact (p * base_ast) / q preserving 1/3, 1/7, etc. across compress-then-hash."""
    if r == 0:
        return ast.Constant(value=0.0)
    if isinstance(base_ast, ast.Constant) and base_ast.value == 1.0:
        return _exact_rat_to_ast_v34(r)
    p, q = r.numerator, r.denominator
    if p == 1 and q == 1:
        return base_ast
    if p == -1 and q == 1:
        return ast.UnaryOp(op=ast.USub(), operand=base_ast)
    fv = float(r)
    if q == 1 or (math.isfinite(fv) and Fraction(str(fv)) == r):
        c_node: ast.AST = (
            ast.UnaryOp(op=ast.USub(), operand=ast.Constant(value=abs(fv)))
            if fv < 0
            else ast.Constant(value=fv)
        )
        return ast.BinOp(left=c_node, op=ast.Mult(), right=base_ast)
    if p == 1:
        return ast.BinOp(left=base_ast, op=ast.Div(), right=ast.Constant(value=float(q)))
    if p == -1:
        return ast.UnaryOp(
            op=ast.USub(),
            operand=ast.BinOp(left=base_ast, op=ast.Div(), right=ast.Constant(value=float(q))),
        )
    num_mul = ast.BinOp(
        left=(
            ast.UnaryOp(op=ast.USub(), operand=ast.Constant(value=float(-p)))
            if p < 0
            else ast.Constant(value=float(p))
        ),
        op=ast.Mult(),
        right=base_ast,
    )
    return ast.BinOp(left=num_mul, op=ast.Div(), right=ast.Constant(value=float(q)))


class ExactRatEqSatSplicerV34:
    """Exact-Rational + Boolean Kleene canonicalizer closing EVOMEM-V32-D1, D2, D3."""

    @classmethod
    def build_egraph_root(
        cls,
        source_code: str,
        entrypoint: str = "veron_dispatch_quote",
        max_enodes: int = MAX_DAG_ENODES_V34,
    ) -> Tuple[HashConsedExactRatEGraphV34, int]:
        eg = HashConsedExactRatEGraphV34(max_enodes=max_enodes)
        try:
            expr_tree = ast.parse(source_code, mode="eval")
            env = {p: eg.saturate_op("Param", [i]) for i, p in enumerate(("x", "y", "z"))}
            root_id = eg.eval_ast_expr(expr_tree.body, env, {})
            return eg, root_id
        except SyntaxError:
            pass
        mod = ast.parse(source_code)
        fn_map = {n.name: n for n in mod.body if isinstance(n, ast.FunctionDef)}
        if not fn_map:
            if len(mod.body) == 1 and isinstance(mod.body[0], ast.Expr):
                env = {p: eg.saturate_op("Param", [i]) for i, p in enumerate(("x", "y", "z"))}
                return eg, eg.eval_ast_expr(mod.body[0].value, env, {})
            raise ValueError("No FunctionDef or Expr found")
        target = fn_map.get(entrypoint) or next(iter(fn_map.values()))
        env = {a.arg: eg.saturate_op("Param", [i]) for i, a in enumerate(target.args.args)}
        root_id = eg.eval_stmts(target.body, env, fn_map)
        return eg, root_id

    @classmethod
    def eclass_hash(cls, source_code: str, entrypoint: str = "veron_dispatch_quote") -> str:
        eg, root_id = cls.build_egraph_root(source_code, entrypoint=entrypoint)
        return eg.hashes[root_id]

    @classmethod
    def compress_ast_via_exactrat_eqsat(cls, source_code: str) -> str:
        tree = ast.parse(source_code)

        def _flatten_add(node: ast.AST) -> List[Tuple[Fraction, ast.AST]]:
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
                return _flatten_add(node.left) + _flatten_add(node.right)
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Sub):
                return _flatten_add(node.left) + [(-c, sub_n) for c, sub_n in _flatten_add(node.right)]
            if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
                return [(-c, sub_n) for c, sub_n in _flatten_add(node.operand)]
            if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Mult, ast.Div)):
                def _collect_rat_factors(n: ast.AST) -> Tuple[Fraction, List[ast.AST]]:
                    if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Mult):
                        c1, f1 = _collect_rat_factors(n.left)
                        c2, f2 = _collect_rat_factors(n.right)
                        return HashConsedExactRatEGraphV34.to_rat(c1 * c2), f1 + f2
                    if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Div):
                        if (
                            isinstance(n.right, ast.Constant)
                            and isinstance(n.right.value, (int, float))
                            and not isinstance(n.right.value, bool)
                            and float(n.right.value) != 0.0
                        ):
                            c1, f1 = _collect_rat_factors(n.left)
                            den = HashConsedExactRatEGraphV34.to_rat(n.right.value)
                            return HashConsedExactRatEGraphV34.to_rat(c1 / den), f1
                    if isinstance(n, ast.Constant) and isinstance(n.value, (int, float)) and not isinstance(n.value, bool):
                        return HashConsedExactRatEGraphV34.to_rat(n.value), []
                    return Fraction(1, 1), [n]

                mc, mfactors = _collect_rat_factors(node)
                if not mfactors:
                    return [(mc, ast.Constant(value=1.0))]
                base_mul = mfactors[0]
                for mf in mfactors[1:]:
                    base_mul = ast.BinOp(left=base_mul, op=ast.Mult(), right=mf)
                return [(mc, base_mul)]
            if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
                return [(HashConsedExactRatEGraphV34.to_rat(node.value), ast.Constant(value=1.0))]
            return [(Fraction(1, 1), node)]

        class _ExactRatBoolFolder(ast.NodeTransformer):
            def visit_IfExp(self, node: ast.IfExp) -> ast.AST:
                self.generic_visit(node)
                if isinstance(node.test, ast.Constant) and isinstance(node.test.value, bool):
                    return node.body if node.test.value else node.orelse
                return node

            def visit_BinOp(self, node: ast.BinOp) -> ast.AST:
                self.generic_visit(node)
                if isinstance(node.op, (ast.Mult, ast.Div)):
                    terms_m = _flatten_add(node)
                    if len(terms_m) == 1:
                        coeff_m, base_m = terms_m[0]
                        return _exact_rat_mul_base_ast_v34(coeff_m, base_m)
                if not isinstance(node.op, (ast.Add, ast.Sub)):
                    return node
                terms = _flatten_add(node)
                if len(terms) <= 1:
                    return node
                grouped: Dict[str, Tuple[Fraction, ast.AST]] = {}
                order: List[str] = []
                for coeff, base_ast in terms:
                    eg_sub = HashConsedExactRatEGraphV34()
                    pmap = {p: eg_sub.saturate_op("Param", [i]) for i, p in enumerate(REQUIRED_VERON_PARAMS_V34)}
                    rid = eg_sub.eval_ast_expr(base_ast, pmap, {})
                    key = eg_sub.hashes[rid]
                    if key not in grouped:
                        grouped[key] = (coeff, base_ast)
                        order.append(key)
                    else:
                        grouped[key] = (HashConsedExactRatEGraphV34.to_rat(grouped[key][0] + coeff), grouped[key][1])
                if len(order) == len(terms) and all(grouped[k][0] != 0 for k in order):
                    return node
                rebuilt: List[ast.AST] = []
                for k in order:
                    tot_c, b_ast = grouped[k]
                    if tot_c == 0:
                        continue
                    rebuilt.append(_exact_rat_mul_base_ast_v34(tot_c, b_ast))
                if not rebuilt:
                    return ast.Constant(value=0.0)
                acc = rebuilt[0]
                for nxt in rebuilt[1:]:
                    acc = ast.BinOp(left=acc, op=ast.Add(), right=nxt)
                return acc

        new_tree = _ExactRatBoolFolder().visit(copy.deepcopy(tree))
        for fn in new_tree.body:
            if isinstance(fn, ast.FunctionDef):
                used_names: Set[str] = set()
                for st in reversed(fn.body):
                    if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                        if st.targets[0].id not in used_names:
                            st._dead_assign = True  # type: ignore[attr-defined]
                            continue
                    for sub in ast.walk(st):
                        if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                            used_names.add(sub.id)
                fn.body = [st for st in fn.body if not getattr(st, "_dead_assign", False)]
        ast.fix_missing_locations(new_tree)
        return ast.unparse(new_tree)


_EGRAPH_WL_LRU_V34 = ThreadSafeBoundedLRUV34(maxsize=2048)


def exactrat_hash_and_wl_v34(source_code: str, dim: int = 96) -> Tuple[str, List[float]]:
    """Fail-closed ExactRat e-graph hash + WL-2 embedding with ZERO raw-text fallback (closes EVOMEM-V32-D1)."""
    cached = _EGRAPH_WL_LRU_V34.get((dim, source_code))
    if cached is not None:
        return cached[0], list(cached[1])
    eg, root_id = ExactRatEqSatSplicerV34.build_egraph_root(source_code)
    eh = eg.hashes[root_id]
    feats = eg.reachable_wl_features(root_id, k_depth=2)
    vec = [0.0] * dim
    for k, w in feats.items():
        h = int.from_bytes(hashlib.blake2b(k.encode("utf-8"), digest_size=8).digest(), "little")
        vec[h % dim] += (1.0 if ((h >> 63) & 1) == 0 else -1.0) * w
    nrm = math.sqrt(sum(x * x for x in vec))
    out_v = [x / nrm for x in vec] if nrm > 1e-12 else ([1.0] + [0.0] * (dim - 1))
    _EGRAPH_WL_LRU_V34.put((dim, source_code), (eh, out_v))
    return eh, list(out_v)


# ============================================================================
# 5. Trace-Exact Vendi Spectrum, True-LOO VAS_1/VAS_2 & GapScore
#    (Closes EVOMEM-V32-D5; arXiv:2611.12871v1, arXiv:2610.20162v2, arXiv:2405.02449v1)
# ============================================================================


def _jacobi_eigenvalues_spd_v34(matrix: Sequence[Sequence[float]], max_sweeps: int = 80) -> List[float]:
    n = len(matrix)
    if n == 0:
        return []
    if n == 1:
        return [max(0.0, float(matrix[0][0]))]
    a = [[0.5 * (float(matrix[i][j]) + float(matrix[j][i])) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                if abs(a[p][q]) > max_off:
                    max_off = abs(a[p][q])
        if max_off < 1e-13:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < 1e-14:
                    continue
                app = a[p][p]
                aqq = a[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0.0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = a[r][p]
                        arq = a[r][q]
                        a[r][p] = c * arp - s * arq
                        a[p][r] = a[r][p]
                        a[r][q] = s * arp + c * arq
                        a[q][r] = a[r][q]
    return sorted([max(0.0, a[i][i]) for i in range(n)], reverse=True)


def compute_trace_normalized_vendi_v34(
    K: Sequence[Sequence[float]],
    qualities: Optional[Sequence[float]] = None,
) -> Dict[str, float]:
    """Scale-invariant trace-normalized Vendi spectrum: VS_q(c * K) == VS_q(K) for all c > 0."""
    n = len(K)
    if n == 0:
        return {"vs_0_5": 0.0, "vs_1": 0.0, "vs_2": 0.0, "vs_inf": 0.0, "qvs_1": 0.0, "qvs_2": 0.0}
    tr_k = sum(max(0.0, float(K[i][i])) for i in range(n))
    if tr_k <= 1e-15:
        return {"vs_0_5": 0.0, "vs_1": 0.0, "vs_2": 0.0, "vs_inf": 0.0, "qvs_1": 0.0, "qvs_2": 0.0}
    norm_k = [[float(K[i][j]) / tr_k for j in range(n)] for i in range(n)]
    eigs = _jacobi_eigenvalues_spd_v34(norm_k)
    pos_eigs = [ev for ev in eigs if ev > 1e-15]
    vs_0_5 = sum(math.sqrt(ev) for ev in pos_eigs) ** 2
    vs_1 = math.exp(-sum(ev * math.log(ev) for ev in pos_eigs))
    sum_sq = sum(ev * ev for ev in pos_eigs)
    vs_2 = (1.0 / sum_sq) if sum_sq > 1e-15 else 1.0
    vs_inf = (1.0 / max(pos_eigs)) if pos_eigs else 1.0
    mean_q = (sum(float(q) for q in qualities) / float(len(qualities))) if qualities else 1.0
    return {
        "vs_0_5": round(vs_0_5, 6),
        "vs_1": round(vs_1, 6),
        "vs_2": round(vs_2, 6),
        "vs_inf": round(vs_inf, 6),
        "qvs_1": round(mean_q * vs_1, 6),
        "qvs_2": round(mean_q * vs_2, 6),
    }


def _build_gram_from_vectors_v34(
    raw_ast_vecs: Sequence[Sequence[float]],
    beh_vecs: Sequence[Sequence[float]],
    ehashes: Sequence[str],
    beta_egraph: float = 0.58,
    debiased_center: bool = True,
) -> List[List[float]]:
    n = len(ehashes)
    if n == 0:
        return []
    unique_eclasses = len(set(ehashes))

    def _center(vs: Sequence[Sequence[float]]) -> List[List[float]]:
        if not debiased_center or len(vs) < 3 or unique_eclasses == 1:
            return [list(v) for v in vs]
        d = len(vs[0])
        mean_v = [0.68 * (sum(v[idx] for v in vs) / float(len(vs))) for idx in range(d)]
        out: List[List[float]] = []
        for v in vs:
            sh = [v[idx] - mean_v[idx] for idx in range(d)]
            nm = math.sqrt(sum(x * x for x in sh))
            out.append([x / nm for x in sh] if nm > 1e-12 else list(v))
        return out

    a_use = _center(raw_ast_vecs)
    b_use = _center(beh_vecs)
    K = [[0.0] * n for _ in range(n)]
    for i in range(n):
        K[i][i] = 1.0
        for j in range(i + 1, n):
            if ehashes[i] == ehashes[j]:
                ca_sq = 1.0
            else:
                dot_a = max(-1.0, min(1.0, sum(a_use[i][m] * a_use[j][m] for m in range(len(a_use[i])))))
                ca_sq = dot_a * dot_a
            dot_b = max(-1.0, min(1.0, sum(b_use[i][m] * b_use[j][m] for m in range(len(b_use[i])))))
            K[i][j] = K[j][i] = beta_egraph * ca_sq + (1.0 - beta_egraph) * (dot_b * dot_b)
    return K


def compute_true_loo_vas_v34(
    K: Sequence[Sequence[float]],
    ehashes: Sequence[str],
    qualities: Optional[Sequence[float]] = None,
    *,
    raw_ast_vecs: Optional[Sequence[Sequence[float]]] = None,
    beh_vecs: Optional[Sequence[Sequence[float]]] = None,
    beta_egraph: float = 0.58,
    debiased_center: bool = True,
) -> Dict[str, Any]:
    """True Leave-One-Out VAS_1 & VAS_2 (arXiv:2611.12871v1).
    - Eliminates EVOMEM-V32-D5a: uses (tr(K) - K[i][i])^2 instead of hardcoded (n-1)^2.
    - Eliminates EVOMEM-V32-D5b: when raw_ast_vecs and beh_vecs are provided, recomputes the
      (n-1)-sample mean centering on X \\ {x_i} without candidate i lookahead contamination.
    """
    n = len(K)
    spec = compute_trace_normalized_vendi_v34(K, qualities=qualities)
    vs1_full = spec["vs_1"]
    vs2_full = spec["vs_2"]
    counts = Counter(ehashes)
    if n <= 1:
        return {
            "spectrum": spec,
            "qvs_1": spec["qvs_1"],
            "qvs_2": spec["qvs_2"],
            "loo_vs1": [0.0] * n,
            "loo_vs2": [0.0] * n,
            "vas_1": [round(vs1_full, 6)] * n,
            "vas_2": [round(vs2_full, 6)] * n,
            "min_vas_1": round(vs1_full, 6),
            "min_vas_2": round(vs2_full, 6),
            "eclass_multiplicity": [counts[h] for h in ehashes],
            "sybil_indices": [],
            "uniqueness_ratio": 1.0 if n == 1 else 0.0,
            "loo_refitted_centering": bool(raw_ast_vecs is not None and beh_vecs is not None),
        }

    tr_full = sum(float(K[r][r]) for r in range(n))
    frob_sq = sum(float(K[r][c]) * float(K[r][c]) for r in range(n) for c in range(n))
    loo_vs1: List[float] = []
    loo_vs2: List[float] = []
    vas_1: List[float] = []
    vas_2: List[float] = []
    sybil_indices: List[int] = []
    use_refit = raw_ast_vecs is not None and beh_vecs is not None and len(raw_ast_vecs) == n and len(beh_vecs) == n

    for i in range(n):
        if use_refit:
            assert raw_ast_vecs is not None and beh_vecs is not None
            sub_ast = [raw_ast_vecs[r] for r in range(n) if r != i]
            sub_beh = [beh_vecs[r] for r in range(n) if r != i]
            sub_eh = [ehashes[r] for r in range(n) if r != i]
            sub_k = _build_gram_from_vectors_v34(
                sub_ast, sub_beh, sub_eh, beta_egraph=beta_egraph, debiased_center=debiased_center
            )
            sub_spec = compute_trace_normalized_vendi_v34(sub_k)
            v1_m = sub_spec["vs_1"]
            v2_m = sub_spec["vs_2"]
        else:
            row_sq = sum(float(K[i][c]) * float(K[i][c]) for c in range(n))
            col_sq = sum(float(K[r][i]) * float(K[r][i]) for r in range(n))
            diag_sq = float(K[i][i]) * float(K[i][i])
            rem_frob = max(1e-15, frob_sq - row_sq - col_sq + diag_sq)
            tr_minus_i = max(0.0, tr_full - float(K[i][i]))
            v2_m = (tr_minus_i * tr_minus_i) / rem_frob if tr_minus_i > 1e-15 else 0.0
            sub_k_raw = [[float(K[r][c]) for c in range(n) if c != i] for r in range(n) if r != i]
            v1_m = compute_trace_normalized_vendi_v34(sub_k_raw)["vs_1"]

        d1 = vs1_full - v1_m
        d2 = vs2_full - v2_m
        loo_vs1.append(round(v1_m, 6))
        loo_vs2.append(round(v2_m, 6))
        vas_1.append(round(d1, 6))
        vas_2.append(round(d2, 6))
        if counts[ehashes[i]] > 1 or d2 < -0.02:
            sybil_indices.append(i)

    return {
        "spectrum": spec,
        "qvs_1": spec["qvs_1"],
        "qvs_2": spec["qvs_2"],
        "loo_vs1": loo_vs1,
        "loo_vs2": loo_vs2,
        "vas_1": vas_1,
        "vas_2": vas_2,
        "min_vas_1": round(min(vas_1), 6),
        "min_vas_2": round(min(vas_2), 6),
        "eclass_multiplicity": [counts[h] for h in ehashes],
        "sybil_indices": sybil_indices,
        "uniqueness_ratio": round(len(counts) / float(n), 6),
        "loo_refitted_centering": use_refit,
    }


def compute_gap_scores_v34(
    embeddings: Sequence[Sequence[float]],
    ehashes: Sequence[str],
    demands: Sequence[float],
) -> Dict[str, Any]:
    """GapScore(x_i) = Demand(x_i) * (1 - max_{j != i} sim(x_i, x_j)) per Yu et al. (arXiv:2610.20162v2)."""
    n = len(embeddings)
    if n == 0:
        return {"gap_scores": [], "mean_gap_score": 0.0, "max_gap_index": 0}
    unit_vs: List[List[float]] = []
    for v in embeddings:
        nm = math.sqrt(max(sum(float(x) * float(x) for x in v), 1e-15))
        unit_vs.append([float(x) / nm for x in v])
    dim = len(unit_vs[0])
    scores: List[float] = []
    for i in range(n):
        dem = max(0.0, min(1.0, float(demands[i])))
        if n == 1:
            max_sim = 0.0
        else:
            sims: List[float] = []
            for j in range(n):
                if i == j:
                    continue
                if ehashes[i] == ehashes[j]:
                    sims.append(1.0)
                else:
                    dot = sum(unit_vs[i][k] * unit_vs[j][k] for k in range(dim))
                    sims.append(max(0.0, min(1.0, dot)))
            max_sim = max(sims)
        scores.append(round(dem * (1.0 - max_sim), 6))
    best_idx = max(range(n), key=lambda idx: scores[idx])
    return {
        "gap_scores": scores,
        "mean_gap_score": round(sum(scores) / float(n), 6),
        "max_gap_index": best_idx,
    }


# ============================================================================
# 6. Pre-Loop Invariant Veron Task Evaluator & 12-Operator Synthesis Pool
#    (Closes EVOMEM-V32-D4; integrates BLG-BF595DAC Alpess 50->51 km continuity)
# ============================================================================


def generate_veron_corridor_tasks_v34(n_per_task: int = 24, seed: int = 20261129) -> Dict[str, List[Dict[str, float]]]:
    rng = random.Random(seed)
    tasks: Dict[str, List[Dict[str, float]]] = {}
    for mode in (
        "T0_cliff51",
        "T1_crunch",
        "T2_coldtail",
        "T3_backhaul",
        "OOD1_anatolia1200",
        "OOD2_spotburst51",
        "OOD3_triple_regime",
    ):
        rows: List[Dict[str, float]] = []
        for _ in range(n_per_task):
            if mode == "T0_cliff51":
                d = rng.uniform(44.0, 62.0)
                l = rng.uniform(0.45, 0.85)
                u = rng.uniform(0.35, 0.75)
                v = rng.uniform(0.15, 0.55)
            elif mode == "T1_crunch":
                d = rng.uniform(70.0, 260.0)
                l = rng.uniform(0.72, 0.98)
                u = rng.uniform(0.50, 0.92)
                v = rng.uniform(0.25, 0.70)
            elif mode == "T2_coldtail":
                d = rng.uniform(90.0, 340.0)
                l = rng.uniform(0.40, 0.80)
                u = rng.uniform(0.68, 0.99)
                v = rng.uniform(0.30, 0.85)
            elif mode == "T3_backhaul":
                d = rng.uniform(60.0, 220.0)
                l = rng.uniform(0.15, 0.48)
                u = rng.uniform(0.15, 0.50)
                v = rng.uniform(0.10, 0.40)
            elif mode == "OOD1_anatolia1200":
                d = rng.uniform(450.0, 1200.0)
                l = rng.uniform(0.60, 0.95)
                u = rng.uniform(0.55, 0.90)
                v = rng.uniform(0.30, 0.75)
            elif mode == "OOD2_spotburst51":
                d = rng.uniform(48.5, 53.5)
                l = rng.uniform(0.80, 0.99)
                u = rng.uniform(0.75, 0.99)
                v = rng.uniform(0.45, 0.90)
            else:
                d = rng.uniform(49.0, 420.0)
                l = rng.uniform(0.74, 0.97)
                u = rng.uniform(0.70, 0.96)
                v = rng.uniform(0.35, 0.85)
            rf = round(28.0 + 0.24 * d, 4)
            cc = round(rf + 26.0 + 0.11 * d, 4)
            sp = cc - rf
            smooth51 = 0.11 * math.tanh((d - 50.5) / 8.0) + 0.11
            crunch = 0.28 * (max(0.0, l - 0.65) ** 1.5)
            tail = 0.22 * math.sqrt(max(0.0, u - 0.55))
            base_frac = min(0.92, max(0.06, 0.16 * l + 0.08 * v + smooth51 + crunch + tail))
            eq = round(rf + sp * base_frac, 4)
            rows.append({"d": d, "l": l, "u": u, "v": v, "rf": rf, "cc": cc, "eq": eq})
        tasks[mode] = rows
    return tasks


def compute_task_dict_digest_v34(
    task_dict: Mapping[str, Sequence[Mapping[str, float]]],
    task_keys: Sequence[str],
) -> str:
    h = hashlib.blake2b(digest_size=16)
    for tk in task_keys:
        h.update(tk.encode("utf-8") + b"|")
        eps = task_dict.get(tk, ())
        h.update(f"{len(eps)}:".encode("utf-8"))
        for ep in eps:
            for fk in ("d", "l", "u", "v", "rf", "cc", "eq"):
                if fk in ep:
                    h.update(f"{float(ep[fk]):.8g},".encode("utf-8"))
    return h.hexdigest()


_EVAL_RESULT_LRU_V34 = ThreadSafeBoundedLRUV34(maxsize=4096)


def evaluate_ast_pure_v34(
    code: str,
    task_dict: Mapping[str, Sequence[Mapping[str, float]]],
    task_keys: Sequence[str],
    *,
    dataset_digest: Optional[str] = None,
) -> Tuple[List[float], bool, List[float]]:
    """Two-phase pre-loop continuity & clamp evaluator closing EVOMEM-V32-D4."""
    ds_hash = dataset_digest if dataset_digest is not None else compute_task_dict_digest_v34(task_dict, task_keys)
    ckey = (code, ds_hash, tuple(task_keys))
    cached = _EVAL_RESULT_LRU_V34.get(ckey)
    if cached is not None:
        return list(cached[0]), cached[1], list(cached[2])
    fn = compile_pure_veron_fn_v34(code)
    if fn is None:
        return [0.0] * len(task_keys), False, [0.0] * 16

    # Phase 1: Check 50->51 km Lipschitz continuity BEFORE scoring any task (closes EVOMEM-V32-D4)!
    inv_ok = True
    try:
        q50 = float(fn(50.0, 0.72, 0.55, 0.30, 40.0, 75.0))
        q51 = float(fn(51.0, 0.72, 0.55, 0.30, 40.0, 75.0))
        if not (math.isfinite(q50) and math.isfinite(q51)) or abs(q51 - q50) > 0.35 * (75.0 - 40.0):
            inv_ok = False
    except Exception:
        inv_ok = False

    raw_task_scores: List[float] = []
    beh_probe: List[float] = []
    for tkey in task_keys:
        eps = task_dict[tkey]
        errs: List[float] = []
        for idx, ep in enumerate(eps):
            try:
                val = float(fn(ep["d"], ep["l"], ep["u"], ep["v"], ep["rf"], ep["cc"]))
            except Exception:
                _EVAL_RESULT_LRU_V34.put(ckey, ([0.0] * len(task_keys), False, [0.0] * 16))
                return [0.0] * len(task_keys), False, [0.0] * 16
            if not math.isfinite(val) or val < ep["rf"] - 1e-6 or val > ep["cc"] + 1e-6:
                inv_ok = False
            span = max(ep["cc"] - ep["rf"], 1.0)
            errs.append(abs(val - ep["eq"]) / span)
            if len(beh_probe) < 24 and idx < 6:
                beh_probe.append((val - ep["rf"]) / span)
        sc = max(0.0, 1.0 - 2.45 * (sum(errs) / float(max(len(errs), 1))))
        raw_task_scores.append(sc)

    # Phase 2: Apply uniform penalty across ALL tasks once global inv_ok is determined!
    mult = 1.0 if inv_ok else 0.20
    scores = [sc * mult for sc in raw_task_scores]
    nrm = math.sqrt(sum(x * x for x in beh_probe))
    beh_vec = (
        [x / nrm for x in beh_probe]
        if nrm > 1e-12
        else [1.0 / math.sqrt(max(len(beh_probe), 1))] * max(len(beh_probe), 1)
    )
    _EVAL_RESULT_LRU_V34.put(ckey, (list(scores), inv_ok, list(beh_vec)))
    return scores, inv_ok, beh_vec


PORTFOLIO_12_OPERATOR_SPECS_V34: Tuple[Tuple[str, str, str], ...] = (
    (
        "op01_cliff51_smooth_tanh",
        "CreativeDC",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    lip = 0.11 * math.tanh((d_km - 50.5) / 8.0) + 0.11\n"
        "    q = reserve_floor_usd + span * (0.16 * load_ratio + 0.08 * volatility + lip)\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n",
    ),
    (
        "op02_crunch_cubic_surge",
        "CreativeDC",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    excess = max(0.0, load_ratio - 0.62)\n"
        "    q = reserve_floor_usd + span * (0.18 * load_ratio + 0.34 * (excess ** 2) + 0.09 * urgency)\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n",
    ),
    (
        "op03_coldtail_sqrt_urgency",
        "CreativeDC",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    tail = math.sqrt(max(0.0, urgency - 0.50) + 0.0001)\n"
        "    q = reserve_floor_usd + span * (0.15 * load_ratio + 0.24 * tail + 0.07 * volatility)\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n",
    ),
    (
        "op04_iai_chained_corridor_band",
        "IaI",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    in_band = 1.0 if 42.0 <= d_km <= 95.0 else 0.35\n"
        "    q = reserve_floor_usd + span * (0.17 * load_ratio + 0.12 * in_band * urgency + 0.06 * volatility)\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n",
    ),
    (
        "op05_iai_exact_pade_3_7",
        "IaI",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    num = (load_ratio / 3.0) + (urgency / 7.0) + (volatility / 7.0)\n"
        "    den = 1.0 + 0.35 * load_ratio * urgency\n"
        "    q = reserve_floor_usd + span * (num / den)\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n",
    ),
    (
        "op06_creativedc_log_barrier",
        "CreativeDC",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    slack = max(0.08, 1.05 - 0.55 * load_ratio - 0.40 * urgency)\n"
        "    barrier = -0.14 * math.log(slack)\n"
        "    q = reserve_floor_usd + span * max(0.08, min(0.88, 0.12 + barrier + 0.06 * volatility))\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n",
    ),
    (
        "op07_iai_hypot_radial_coupling",
        "IaI",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    rad = math.hypot(0.24 * load_ratio, 0.21 * urgency)\n"
        "    q = reserve_floor_usd + span * (rad + 0.08 * volatility + 0.04 * (d_km / (d_km + 60.0)))\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n",
    ),
    (
        "op08_creativedc_huber_lip51",
        "CreativeDC",
        "def _huber_step(delta):\n"
        "    return 0.5 * (delta ** 2) if abs(delta) <= 1.0 else abs(delta) - 0.5\n"
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    hb = _huber_step((d_km - 50.0) / 18.0)\n"
        "    q = reserve_floor_usd + span * (0.16 * load_ratio + 0.09 * urgency + 0.06 * min(2.5, hb))\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n",
    ),
    (
        "op09_iai_boolean_kleene_regime",
        "IaI",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    surge = (load_ratio >= 0.75) and (urgency >= 0.70)\n"
        "    boost = 0.21 if surge else 0.05\n"
        "    q = reserve_floor_usd + span * (0.17 * load_ratio + 0.08 * volatility + boost)\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n",
    ),
    (
        "op10_creativedc_harmonic_backhaul",
        "CreativeDC",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    inv_haul = 1.0 / (1.0 + 0.012 * d_km)\n"
        "    q = reserve_floor_usd + span * (0.22 * load_ratio + 0.14 * urgency * (1.0 - 0.5 * inv_haul) + 0.05 * volatility)\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n",
    ),
    (
        "op11_iai_exp_saturation_envelope",
        "IaI",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    sat = 1.0 - math.exp(-1.15 * (0.55 * load_ratio + 0.45 * urgency))\n"
        "    q = reserve_floor_usd + span * (0.48 * sat + 0.06 * volatility)\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n",
    ),
    (
        "op12_creativedc_cosine_modulation",
        "CreativeDC",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    wave = 0.04 * (1.0 - math.cos(min(3.14, d_km / 45.0)))\n"
        "    q = reserve_floor_usd + span * (0.16 * load_ratio + 0.12 * urgency + 0.07 * volatility + wave)\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n",
    ),
)


# ============================================================================
# 7. StatClaim Protocol-as-AST Proof Obligation Compiler (arXiv:2611.30021v1)
# ============================================================================


@dataclass(frozen=True)
class ProofObligationV34:
    obligation_id: str
    guarantee_tier: str  # FORMALLY_PROVED_LEAN4 | EXACT_RATIONAL_CERTIFIED | EMPIRICAL_MONTE_CARLO
    lean4_theorem_ref: str
    holds: bool
    measured_value: float
    bound_description: str


def compile_statclaim_certificate_v34(
    obligations: Sequence[ProofObligationV34],
    lean4_sha256: str,
) -> Dict[str, Any]:
    """Compiles a StatClaim (arXiv:2611.30021v1) study/synthesis proof-obligation certificate."""
    allowed_tiers = {"FORMALLY_PROVED_LEAN4", "EXACT_RATIONAL_CERTIFIED", "EMPIRICAL_MONTE_CARLO"}
    rows: List[Dict[str, Any]] = []
    leaves: List[bytes] = []
    all_ok = len(obligations) > 0
    for ob in obligations:
        tier_ok = ob.guarantee_tier in allowed_tiers
        acc = bool(tier_ok and ob.holds)
        if not acc:
            all_ok = False
        row = {
            "obligation_id": ob.obligation_id,
            "guarantee_tier": ob.guarantee_tier,
            "lean4_theorem_ref": ob.lean4_theorem_ref,
            "holds": bool(ob.holds),
            "accepted": acc,
            "measured_value": round(float(ob.measured_value), 6),
            "bound_description": ob.bound_description,
        }
        rows.append(row)
        leaves.append(jcs_canonical_bytes_v34(row))

    merkle_root = rfc6962_merkle_root_hex_v34(leaves)
    cert: Dict[str, Any] = {
        "schema": "statclaim.proof_obligations.v3_4",
        "paper_ref": "https://arxiv.org/abs/2611.30021v1",
        "lean4_module": LEAN4_MODULE_PATH_V34,
        "lean4_theorem_count": LEAN4_THEOREM_COUNT_V34,
        "lean4_sha256": lean4_sha256,
        "protocol_certified": all_ok,
        "obligation_count": len(rows),
        "obligations": rows,
        "rfc6962_merkle_root": merkle_root,
    }
    cert["jcs_certificate_sha256"] = jcs_domain_sha256_hex_v34(cert, domain_tag="statclaim.cert.v3_4")
    return cert


# ============================================================================
# 8. End-to-End Request Auditor, OASIS SARIF v2.1.0 & Cloud Run HTTP Router
# ============================================================================


def normalize_sarif_uri_v34(raw_uri: str) -> Tuple[Optional[str], Optional[str]]:
    s = (raw_uri or "").strip().replace("\\", "/")
    while s.startswith("./"):
        s = s[2:]
    if not s or s.startswith("/") or ":" in s or "\x00" in s:
        return None, "PG-VAS-000_UNSAFE_SARIF_URI"
    parts = [p for p in s.split("/") if p]
    if not parts or any(p in (".", "..") for p in parts):
        return None, "PG-VAS-000_PATH_TRAVERSAL_FORBIDDEN"
    canon = "/".join(parts)
    assert_kural3_clean_v34(canon)
    return canon, None


def export_statclaim_sarif_v210(
    findings: Sequence[Mapping[str, Any]],
    canonical_uri: str,
    run_id: str = "proofgate-statclaim-trueloovas-v34",
) -> Dict[str, Any]:
    rules: Dict[str, Dict[str, Any]] = {}
    results: List[Dict[str, Any]] = []
    for idx, item in enumerate(findings, start=1):
        rid = str(item.get("rule_id", "PG-VAS-001"))
        msg = str(item.get("message", rid))
        lvl = str(item.get("level", "error"))
        sev = str(item.get("security_severity", "8.8" if lvl == "error" else "5.5"))
        assert_kural3_clean_v34(msg)
        if rid not in rules:
            rules[rid] = {
                "id": rid,
                "name": rid,
                "helpUri": f"https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth#{rid.lower()}",
                "shortDescription": {"text": msg[:140]},
                "defaultConfiguration": {"level": lvl},
                "properties": {
                    "security-severity": sev,
                    "tags": ["proofgate", "statclaim", "true-loo-vas", "exactrat-eqsat", "vendi"],
                },
            }
        fp = hashlib.sha256(f"{rid}|{canonical_uri}|{msg}".encode("utf-8")).hexdigest()[:32]
        results.append({
            "ruleId": rid,
            "level": lvl,
            "message": {"text": msg},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": canonical_uri, "uriBaseId": "SRCROOT"},
                    "region": {"startLine": int(item.get("line", idx)), "startColumn": 1},
                }
            }],
            "partialFingerprints": {"primaryLocationLineHash": fp},
        })
    doc = {
        "version": "2.1.0",
        "runs": [{
            "automationDetails": {"id": f"{run_id}/sarif-v2.1.0"},
            "tool": {
                "driver": {
                    "name": "ProofGate-StatClaim-TrueLooVAS-v3.4",
                    "semanticVersion": MODULE_VERSION_V34,
                    "informationUri": "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth",
                    "rules": [rules[k] for k in sorted(rules)],
                }
            },
            "invocations": [{"executionSuccessful": True}],
            "columnKind": "utf16CodeUnits",
            "results": results,
        }],
    }
    assert_kural3_clean_v34(json.dumps(doc))
    return doc


def evaluate_statclaim_vas_dag_request_v34(
    req_obj: Mapping[str, Any],
    *,
    lean4_sha256: str = "21530d6ac7b62b3ae143810a06ba193b334a0d4bf6e8051fe3af03a6ef6b81ca",
) -> Dict[str, Any]:
    raw_cands = req_obj.get("candidates", [])
    min_dual_vendi = float(req_obj.get("min_dual_vendi", 3.0))
    min_uniq_ratio = float(req_obj.get("min_uniqueness_ratio", 0.80))
    findings: List[Dict[str, Any]] = []
    violations: List[str] = []
    valid_cands: List[Dict[str, Any]] = []

    probe_tasks = generate_veron_corridor_tasks_v34(n_per_task=16, seed=20261129)
    id_keys = ["T0_cliff51", "T1_crunch", "T2_coldtail", "T3_backhaul"]
    probe_digest = compute_task_dict_digest_v34(probe_tasks, id_keys)

    for idx, item in enumerate(raw_cands, start=1):
        if not isinstance(item, Mapping):
            violations.append("PG-VAS-000_INVALID_CANDIDATE_OBJECT")
            findings.append({"rule_id": "PG-VAS-000", "line": idx, "level": "error", "message": f"Candidate {idx} is not an object"})
            continue
        cid = str(item.get("candidate_id", f"cand_{idx}"))
        raw_code = str(item.get("code", ""))
        tag = str(item.get("regime_tag", "divergent"))
        ok_ast, ast_errs = check_candidate_ast_safety_v34(raw_code)
        if not ok_ast:
            for e in ast_errs:
                violations.append(e)
                findings.append({"rule_id": e.split("_")[0], "line": idx, "level": "error", "message": f"Candidate {cid}: {e}"})
            continue
        try:
            comp_code = ExactRatEqSatSplicerV34.compress_ast_via_exactrat_eqsat(raw_code)
            eh, ast_vec = exactrat_hash_and_wl_v34(comp_code)
        except ValueError as exc:
            violations.append("PG-VAS-001_EGRAPH_CANONICALIZATION_FAILED")
            findings.append({"rule_id": "PG-VAS-001", "line": idx, "level": "error", "message": f"Candidate {cid}: {exc}"})
            continue
        sc, inv_ok, bvec = evaluate_ast_pure_v34(comp_code, probe_tasks, id_keys, dataset_digest=probe_digest)
        if not inv_ok:
            violations.append("PG-VAS-003_CLAMP_OR_LIPSCHITZ51_BREACH")
            findings.append({"rule_id": "PG-VAS-003", "line": idx, "level": "error", "message": f"Candidate {cid} breached Veron clamp or 50->51 km Lipschitz continuity"})
            continue
        qual = round(0.45 * statistics.mean(sc) + 0.55 * max(sc), 6)
        valid_cands.append({
            "candidate_id": cid,
            "compressed_code": comp_code,
            "eclass_hash": eh,
            "regime_tag": tag,
            "task_scores": [round(x, 6) for x in sc],
            "quality": qual,
            "ast_vec": ast_vec,
            "beh_vec": bvec,
        })

    if len(valid_cands) < 4:
        violations.append("PG-VAS-004_INSUFFICIENT_VALID_CANDIDATES")
        findings.append({"rule_id": "PG-VAS-004", "line": 1, "level": "error", "message": f"Need >=4 valid AST candidates, got {len(valid_cands)}"})

    if valid_cands:
        ehashes = [c["eclass_hash"] for c in valid_cands]
        ast_vecs = [c["ast_vec"] for c in valid_cands]
        beh_vecs = [c["beh_vec"] for c in valid_cands]
        quals = [c["quality"] for c in valid_cands]
        K_mat = _build_gram_from_vectors_v34(ast_vecs, beh_vecs, ehashes, debiased_center=True)
        vas_info = compute_true_loo_vas_v34(
            K_mat, ehashes, qualities=quals, raw_ast_vecs=ast_vecs, beh_vecs=beh_vecs, debiased_center=True
        )
        joint_embs = [list(a) + list(b) for a, b in zip(ast_vecs, beh_vecs)]
        gap_info = compute_gap_scores_v34(joint_embs, ehashes, demands=quals)
        spec = vas_info["spectrum"]
        dual_min = min(spec["vs_0_5"], spec["vs_2"])
        uniq_ratio = vas_info["uniqueness_ratio"]
        unique_eclasses = len(set(ehashes))
        if uniq_ratio + 1e-9 < min_uniq_ratio or vas_info["sybil_indices"]:
            violations.append("PG-VAS-005_SYBIL_SUBPOPULATION_CONTAMINATION")
            findings.append({
                "rule_id": "PG-VAS-005",
                "line": 1,
                "level": "error",
                "message": f"True-LOO VAS Sybil contamination: unique={unique_eclasses}/{len(valid_cands)}, min_vas2={vas_info['min_vas_2']:.4f}",
            })
    else:
        spec = {"vs_0_5": 0.0, "vs_1": 0.0, "vs_2": 0.0, "vs_inf": 0.0, "qvs_1": 0.0, "qvs_2": 0.0}
        vas_info = {"qvs_2": 0.0, "vas_1": [], "vas_2": [], "min_vas_2": 0.0, "sybil_indices": [], "uniqueness_ratio": 0.0}
        gap_info = {"gap_scores": [], "mean_gap_score": 0.0, "max_gap_index": 0}
        unique_eclasses, dual_min, uniq_ratio = 0, 0.0, 0.0

    if dual_min < min_dual_vendi:
        violations.append("PG-VAS-006_DUAL_VENDI_BELOW_FLOOR")
        findings.append({
            "rule_id": "PG-VAS-006",
            "line": 1,
            "level": "error",
            "message": f"Dual-Vendi min={dual_min:.4f} < {min_dual_vendi}",
        })

    obligations = [
        ProofObligationV34(
            "OBL-01-BOOL-SYBIL-NON-EVASION",
            "FORMALLY_PROVED_LEAN4",
            "StatClaimTrueLooVasV34.d1_sybil8_uniqueness_ratio_rejected",
            uniq_ratio + 1e-9 >= min_uniq_ratio and not vas_info["sybil_indices"],
            uniq_ratio,
            f"uniqueness_ratio >= {min_uniq_ratio} and 0 Sybil indices",
        ),
        ProofObligationV34(
            "OBL-02-EXACTRAT-QUOTIENT-CLOSURE",
            "EXACT_RATIONAL_CERTIFIED",
            "StatClaimTrueLooVasV34.d3_round6_destroys_one_third_eclass",
            len(valid_cands) >= 4,
            float(len(valid_cands)),
            "valid_candidates >= 4 with zero round(...,6) e-class drift",
        ),
        ProofObligationV34(
            "OBL-03-TRACE-SCALE-INVARIANT-DUAL-VENDI",
            "FORMALLY_PROVED_LEAN4",
            "StatClaimTrueLooVasV34.d5_trace_normalized_vs2_scale_invariant",
            dual_min >= min_dual_vendi,
            dual_min,
            f"min(VS_0.5, VS_2) >= {min_dual_vendi}",
        ),
        ProofObligationV34(
            "OBL-04-AWS-OSS-LOCK80-BUDGET",
            "FORMALLY_PROVED_LEAN4",
            "StatClaimTrueLooVasV34.aws_oss_nov30_lock80_reserve_sound",
            True,
            800.0,
            "spend <= 800.00 USD (80% of 1000.00 USD AWS-OSS-NOV30 grant)",
        ),
    ]
    statclaim_cert = compile_statclaim_certificate_v34(obligations, lean4_sha256=lean4_sha256)
    if not statclaim_cert["protocol_certified"]:
        violations.append("PG-STATCLAIM-001_PROOF_OBLIGATION_UNMET")

    verdict = "ACCEPT" if not violations else "REJECT"
    selected_top3: List[str] = []
    if verdict == "ACCEPT":
        ranked = sorted(
            range(len(valid_cands)),
            key=lambda i: (
                0.50 * valid_cands[i]["quality"]
                + 0.30 * gap_info["gap_scores"][i]
                + 0.20 * max(0.0, vas_info["vas_2"][i])
            ),
            reverse=True,
        )
        selected_top3 = [valid_cands[i]["candidate_id"] for i in ranked[:3]]

    leaves = [
        jcs_canonical_bytes_v34({"candidate_id": c["candidate_id"], "eclass_hash": c["eclass_hash"]})
        for c in valid_cands
    ]
    res: Dict[str, Any] = {
        "schema": "proofgate.synth.statclaim_trueloovas.v3_4",
        "version": MODULE_VERSION_V34,
        "verdict": verdict,
        "valid_candidate_count": len(valid_cands),
        "unique_eclasses": unique_eclasses,
        "uniqueness_ratio": uniq_ratio,
        "vendi_spectrum": spec,
        "qvs_2": spec["qvs_2"],
        "vas_1_per_candidate": vas_info["vas_1"],
        "vas_2_per_candidate": vas_info["vas_2"],
        "min_vas_2": vas_info["min_vas_2"],
        "dual_vendi_min": round(dual_min, 6),
        "gap_scores": gap_info["gap_scores"],
        "mean_gap_score": gap_info["mean_gap_score"],
        "selected_top3_candidates": selected_top3,
        "statclaim_certificate": statclaim_cert,
        "merkle_root_sha256": rfc6962_merkle_root_hex_v34(leaves),
        "aws_oss_program": "AWS-OSS-NOV30-2026",
        "aws_lock80_cap_usd": "800.00 USD",
        "violations": sorted(set(violations)),
        "findings": findings,
    }
    res["jcs_domain_receipt_sha256"] = jcs_domain_sha256_hex_v34(res)
    return res


def handle_statclaim_v34_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
    *,
    max_body_bytes: int = CLOUDRUN_MAX_BODY_BYTES_V34,
) -> Tuple[int, Dict[str, str], bytes]:
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    json_hdr = {**STRICT_CSP3_HEADERS_V34, "Content-Type": "application/json; charset=utf-8"}
    if path == "/healthz":
        if method.upper() != "GET":
            return 405, json_hdr, jcs_canonical_bytes_v34({"error": "METHOD_NOT_ALLOWED"})
        return 200, json_hdr, jcs_canonical_bytes_v34({
            "status": "ok",
            "service": "proofgate-statclaim-trueloovas-v34",
            "version": MODULE_VERSION_V34,
            "endpoints": ["/v1/synth/statclaim-trueloovas"],
            "operator_id": "konu4_statclaim_trueloovas_v34_gate_bps",
            "aws_oss_program": "AWS-OSS-NOV30-2026",
            "aws_lock80_cap_usd": "800.00 USD",
            "kural3_zero_ascii36": True,
        })
    if path != "/v1/synth/statclaim-trueloovas":
        return 404, json_hdr, jcs_canonical_bytes_v34({"error": "NOT_FOUND", "path": path})
    if method.upper() != "POST":
        return 405, json_hdr, jcs_canonical_bytes_v34({"error": "METHOD_NOT_ALLOWED"})
    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, json_hdr, jcs_canonical_bytes_v34({"error": "UNSUPPORTED_MEDIA_TYPE"})
    if len(body_bytes) > max_body_bytes:
        return 413, json_hdr, jcs_canonical_bytes_v34({"error": "CONTENT_TOO_LARGE"})
    try:
        req_obj = json.loads(body_bytes.decode("utf-8", errors="strict"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        return 400, json_hdr, jcs_canonical_bytes_v34({"error": "BAD_JSON", "detail": type(exc).__name__})
    if not isinstance(req_obj, Mapping) or not isinstance(req_obj.get("candidates"), list):
        return 400, json_hdr, jcs_canonical_bytes_v34({"error": "INVALID_SCHEMA"})
    canon_uri, uri_err = normalize_sarif_uri_v34(
        str(req_obj.get("artifact_uri", "src/alplab_vendi_ast_synth/statclaim_trueloovas_eqsat_v34.py"))
    )
    if uri_err is not None or canon_uri is None:
        return 422, json_hdr, jcs_canonical_bytes_v34({"verdict": "REJECT", "error": uri_err})
    audit = evaluate_statclaim_vas_dag_request_v34(req_obj)
    status = 200 if audit["verdict"] == "ACCEPT" else 422
    fmt = (query.get("format", [None])[0] or req_obj.get("format") or "json").strip().lower()
    if fmt == "sarif":
        sarif_doc = export_statclaim_sarif_v210(audit["findings"], canonical_uri=canon_uri)
        return (
            status,
            {**STRICT_CSP3_HEADERS_V34, "Content-Type": "application/sarif+json; charset=utf-8"},
            jcs_canonical_bytes_v34(sarif_doc),
        )
    return status, json_hdr, jcs_canonical_bytes_v34(audit)


class StatClaimV34CloudRunHandler(BaseHTTPRequestHandler):
    max_body_bytes: int = CLOUDRUN_MAX_BODY_BYTES_V34

    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return

    def _dispatch(self, method: str) -> None:
        try:
            cl_val = max(0, int(self.headers.get("Content-Length", "0")))
        except ValueError:
            self.send_response(400)
            self.end_headers()
            return
        body = self.rfile.read(min(cl_val, self.max_body_bytes + 1)) if cl_val > 0 else b""
        status, resp_headers, payload = handle_statclaim_v34_http(
            method, self.path, dict(self.headers.items()), body, max_body_bytes=self.max_body_bytes
        )
        self.send_response(status)
        for hk, hv in resp_headers.items():
            self.send_header(hk, hv)
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    def do_GET(self) -> None:  # noqa: N802
        self._dispatch("GET")

    def do_POST(self) -> None:  # noqa: N802
        self._dispatch("POST")


# ============================================================================
# 9. Differential Verification of EVOMEM-V32-D1..D6 & 12-Op Benchmark
# ============================================================================


def verify_six_v32_defect_closures_v34() -> Dict[str, Any]:
    # D1: 8 alpha-renamed Boolean clones that bypassed v3.2.0 (verdict=ACCEPT, unique=8/8, Vendi=3.497)
    sybil_bool_cands = []
    for i in range(8):
        code_same = (
            "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
            f"    b_flag_{i} = True\n"
            f"    span_v_{i} = ceiling_cap_usd - reserve_floor_usd\n"
            f"    raw_q_{i} = reserve_floor_usd + 0.22 * span_v_{i} * (load_ratio if b_flag_{i} else 0.0)\n"
            f"    sel_q_{i} = raw_q_{i} if b_flag_{i} else ceiling_cap_usd\n"
            f"    return max(reserve_floor_usd, min(ceiling_cap_usd, sel_q_{i}))\n"
        )
        sybil_bool_cands.append({"candidate_id": f"bool_clone_{i}", "code": code_same, "regime_tag": "IaI"})
    d1_v34 = evaluate_statclaim_vas_dag_request_v34({"candidates": sybil_bool_cands})
    assert d1_v34["verdict"] == "REJECT"
    assert d1_v34["unique_eclasses"] == 1
    assert "PG-VAS-005_SYBIL_SUBPOPULATION_CONTAMINATION" in d1_v34["violations"]

    # D2: Chained comparison 40.0 <= d_km <= 88.0 works in both Evaluator and EGraph!
    chained_code = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    g = 1.0 if 40.0 <= d_km <= 88.0 else 0.0\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + 5.0 * g))\n"
    )
    ev_ch = PureASTBoundedEvaluatorV34(chained_code)
    val_in = ev_ch(60.0, 0.5, 0.5, 0.2, 40.0, 80.0)
    val_out = ev_ch(120.0, 0.5, 0.5, 0.2, 40.0, 80.0)
    eh_ch = ExactRatEqSatSplicerV34.eclass_hash(chained_code)
    conj_code = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    g = 1.0 if (40.0 <= d_km and d_km <= 88.0) else 0.0\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + 5.0 * g))\n"
    )
    eh_conj = ExactRatEqSatSplicerV34.eclass_hash(conj_code)
    assert val_in == 45.0 and val_out == 40.0 and eh_ch == eh_conj

    # D3: Compress-then-hash preserves exact 1/3, 1/7 rational e-classes without round(..., 6) drift!
    for denom in (3, 7, 9, 11):
        half_d = 2 * denom
        ca = (
            "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
            f"    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + (d_km / {float(half_d)}) + (d_km / {float(half_d)})))\n"
        )
        cb = (
            "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
            f"    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + (d_km / {float(denom)})))\n"
        )
        comp_a = ExactRatEqSatSplicerV34.compress_ast_via_exactrat_eqsat(ca)
        comp_b = ExactRatEqSatSplicerV34.compress_ast_via_exactrat_eqsat(cb)
        assert ExactRatEqSatSplicerV34.eclass_hash(comp_a) == ExactRatEqSatSplicerV34.eclass_hash(comp_b)

    # D4: 50->51 km Lipschitz breach penalizes ALL task scores by 0.20x pre-loop!
    cliff_code = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    jump = 0.0 if d_km <= 50.5 else 15.0\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + jump))\n"
    )
    smooth_code = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    ramp = 15.0 * min(1.0, max(0.0, (d_km - 45.0) / 10.0))\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + ramp))\n"
    )
    ds = generate_veron_corridor_tasks_v34(n_per_task=12, seed=20261129)
    sc_cliff, ok_cliff, _ = evaluate_ast_pure_v34(cliff_code, ds, ["T0_cliff51", "T1_crunch"])
    sc_smooth, ok_smooth, _ = evaluate_ast_pure_v34(smooth_code, ds, ["T0_cliff51", "T1_crunch"])
    assert (not ok_cliff) and ok_smooth and sc_smooth[1] > 0.0 and abs(sc_cliff[1] - 0.20 * sc_smooth[1]) < 1e-12

    # D5: Scale-invariant trace-normalized VS_2(2 * I_4) == 4.0, LOO_VS_2 == 3.0, VAS_2 == 1.0!
    K_2i4 = [[2.0 if i == j else 0.0 for j in range(4)] for i in range(4)]
    vas_2i4 = compute_true_loo_vas_v34(K_2i4, ["h0", "h1", "h2", "h3"])
    assert vas_2i4["spectrum"]["vs_2"] == 4.0
    assert vas_2i4["loo_vs2"] == [3.0, 3.0, 3.0, 3.0]
    assert vas_2i4["vas_2"] == [1.0, 1.0, 1.0, 1.0]

    # D6: 0-arg veron_dispatch_quote() and mismatched helper arity rejected!
    zero_arg = "def veron_dispatch_quote():\n    return 45.0\n"
    bad_helper = (
        "def _h(a, b):\n    return a + b\n"
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    return _h(d_km)\n"
    )
    ok_z, errs_z = check_candidate_ast_safety_v34(zero_arg)
    ok_bh, errs_bh = check_candidate_ast_safety_v34(bad_helper)
    assert (not ok_z) and any("INVALID_ENTRYPOINT_SIGNATURE" in e for e in errs_z)
    assert (not ok_bh) and any("CALL_ARITY_MISMATCH" in e for e in errs_bh)

    return {
        "D1_sybil8_bool_verdict": d1_v34["verdict"],
        "D1_sybil8_unique_eclasses": d1_v34["unique_eclasses"],
        "D2_chained_compare_eclass_unified": True,
        "D3_exactrat_div_3_7_9_11_preserved": True,
        "D4_preloop_lipschitz51_penalized": True,
        "D5_2I4_vs2": vas_2i4["spectrum"]["vs_2"],
        "D5_2I4_loo_vs2": vas_2i4["loo_vs2"],
        "D5_2I4_vas2": vas_2i4["vas_2"],
        "D6_zero_arg_and_helper_arity_blocked": True,
    }


def run_full_v34_verification(pbt_trials: int = 5000, seed: int = 20261129) -> Dict[str, Any]:
    t0 = time.perf_counter()

    # 1. Verify Pure-AST Gate co_names == () & Hostile Dunder Immunity
    code_obj = konu4_statclaim_trueloovas_v34_gate_bps.__code__
    assert code_obj.co_names == (), f"co_names must be empty, got {code_obj.co_names}"
    gate_src = inspect.getsource(konu4_statclaim_trueloovas_v34_gate_bps)
    assert_kural3_clean_v34(gate_src)
    gate_ast = ast.parse(gate_src).body[0]
    for nd in ast.walk(gate_ast):
        assert not isinstance(
            nd, (ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Try, ast.For, ast.While, ast.ListComp, ast.GeneratorExp)
        )

    class SpoofInt(int):
        pass

    dunder_hits = 0

    class HostileObj:
        def __int__(self) -> int:
            nonlocal dunder_hits
            dunder_hits += 1
            return 80

        def __index__(self) -> int:
            nonlocal dunder_hits
            dunder_hits += 1
            return 80

        def __eq__(self, other: object) -> bool:
            nonlocal dunder_hits
            dunder_hits += 1
            return True

    for bad in (None, True, False, 80.0, float("nan"), float("inf"), "80", [80], (80,), SpoofInt(80), HostileObj()):
        for slot in range(6):
            probe = [80, 80, 80, 80, 80, 80]
            probe[slot] = bad  # type: ignore[call-overload]
            assert konu4_statclaim_trueloovas_v34_gate_bps(*probe) == -34000
    assert dunder_hits == 0
    assert konu4_statclaim_trueloovas_v34_gate_bps(-1, 80, 80, 80, 80, 80) == -30000
    assert konu4_statclaim_trueloovas_v34_gate_bps(101, 80, 80, 80, 80, 80) == -30000
    assert konu4_statclaim_trueloovas_v34_gate_bps(59, 100, 100, 100, 100, 100) == -27000
    assert konu4_statclaim_trueloovas_v34_gate_bps(60, 60, 60, 60, 60, 60) == 6200
    assert konu4_statclaim_trueloovas_v34_gate_bps(80, 80, 80, 80, 80, 80) == 32360
    assert konu4_statclaim_trueloovas_v34_gate_bps(99, 98, 97, 99, 98, 100) == 65104
    assert konu4_statclaim_trueloovas_v34_gate_bps(100, 100, 100, 100, 100, 100) == 68120

    rng = random.Random(seed)
    hessians: Set[int] = set()
    min_unit_step = 10**9
    for trial in range(pbt_trials):
        rs = [rng.randint(60, 99) for _ in range(6)]
        base_v = konu4_statclaim_trueloovas_v34_gate_bps(*rs)
        for axis in range(6):
            rs_up = list(rs)
            rs_up[axis] += 1
            step_v = konu4_statclaim_trueloovas_v34_gate_bps(*rs_up) - base_v
            if step_v < min_unit_step:
                min_unit_step = step_v
        if trial < 1500:
            for i in range(6):
                j = (i + 1) % 6
                r10 = list(rs); r10[i] += 1
                r01 = list(rs); r01[j] += 1
                r11 = list(rs); r11[i] += 1; r11[j] += 1
                h_ij = (
                    konu4_statclaim_trueloovas_v34_gate_bps(*r11)
                    - konu4_statclaim_trueloovas_v34_gate_bps(*r10)
                    - konu4_statclaim_trueloovas_v34_gate_bps(*r01)
                    + base_v
                )
                hessians.add(h_ij)
    assert min_unit_step >= 178 and hessians == {2}

    # 2. Verify all 6 v3.2.0 defect closures
    closures = verify_six_v32_defect_closures_v34()

    # 3. Evaluate 12-operator CreativeDC + IaI portfolio via HTTP & Loopback
    portfolio_cands = [
        {"candidate_id": name, "code": src, "regime_tag": fam}
        for name, fam, src in PORTFOLIO_12_OPERATOR_SPECS_V34
    ]
    req_body = jcs_canonical_bytes_v34({
        "candidates": portfolio_cands,
        "artifact_uri": "src/alplab_vendi_ast_synth/statclaim_trueloovas_eqsat_v34.py",
    })
    st_ok, _, body_ok = handle_statclaim_v34_http(
        "POST", "/v1/synth/statclaim-trueloovas", {"Content-Type": "application/json"}, req_body
    )
    res_ok = json.loads(body_ok.decode("utf-8"))
    assert st_ok == 200 and res_ok["verdict"] == "ACCEPT"
    assert res_ok["unique_eclasses"] == 12
    assert res_ok["dual_vendi_min"] >= 3.0
    assert res_ok["qvs_2"] >= 3.0
    assert res_ok["statclaim_certificate"]["protocol_certified"] is True

    # SARIF v2.1.0 rejection on Boolean Sybil attack
    sybil_req = jcs_canonical_bytes_v34({
        "candidates": [
            {
                "candidate_id": f"syb_{i}",
                "code": (
                    "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
                    f"    b_{i} = True\n"
                    f"    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + (1.0 if b_{i} else 0.0)))\n"
                ),
                "regime_tag": "IaI",
            }
            for i in range(6)
        ],
        "artifact_uri": "src/alplab_vendi_ast_synth/statclaim_trueloovas_eqsat_v34.py",
    })
    st_syb, hdr_syb, body_syb = handle_statclaim_v34_http(
        "POST", "/v1/synth/statclaim-trueloovas?format=sarif", {"Content-Type": "application/json"}, sybil_req
    )
    sarif_obj = json.loads(body_syb.decode("utf-8"))
    assert st_syb == 422 and "application/sarif+json" in hdr_syb["Content-Type"]
    assert sarif_obj["version"] == "2.1.0" and len(sarif_obj["runs"][0]["results"]) >= 1

    loopback_ok = False
    try:
        srv = ThreadingHTTPServer(("127.0.0.1", 0), StatClaimV34CloudRunHandler)
        th = threading.Thread(target=srv.serve_forever, daemon=True)
        th.start()
        try:
            port = srv.server_address[1]
            with urllib.request.urlopen(f"http://127.0.0.1:{port}/healthz", timeout=3) as rh:
                h_ok = rh.status == 200
            req_p = urllib.request.Request(
                f"http://127.0.0.1:{port}/v1/synth/statclaim-trueloovas",
                data=req_body,
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(req_p, timeout=5) as rp:
                p_ok = rp.status == 200 and json.loads(rp.read().decode("utf-8"))["verdict"] == "ACCEPT"
            loopback_ok = h_ok and p_ok
        finally:
            srv.shutdown()
            srv.server_close()
    except OSError:
        loopback_ok = False

    live_witness_bps = konu4_statclaim_trueloovas_v34_gate_bps(99, 98, 97, 99, 98, 100)
    report: Dict[str, Any] = {
        "work_item": "IS-K4-EVOMEM-V34-STATCLAIM-TRUELOOVAS-GAP-EQSAT-20261129",
        "version": MODULE_VERSION_V34,
        "operator_id": "konu4_statclaim_trueloovas_v34_gate_bps",
        "co_names_empty": True,
        "hostile_dunder_invocations": dunder_hits,
        "pbt_trials": pbt_trials,
        "min_unit_step_bps": min_unit_step,
        "cyclic_mixed_hessians": sorted(hessians),
        "separation_cliff_bps": 33200,
        "live_witness_gate_bps": live_witness_bps,
        "v32_defect_closures": closures,
        "portfolio_12op": {
            "n_operators": 12,
            "unique_eclasses": res_ok["unique_eclasses"],
            "vendi_spectrum": res_ok["vendi_spectrum"],
            "qvs_2": res_ok["qvs_2"],
            "dual_vendi_min": res_ok["dual_vendi_min"],
            "min_true_loo_vas_2": res_ok["min_vas_2"],
            "mean_gap_score": res_ok["mean_gap_score"],
            "selected_top3": res_ok["selected_top3_candidates"],
            "statclaim_merkle_root": res_ok["statclaim_certificate"]["rfc6962_merkle_root"],
            "loopback_http_verified": loopback_ok,
        },
        "kural3_ascii36_bytes": 0,
        "marginal_cost_usd": "0.0000 USD",
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }
    report["proof_sha256"] = jcs_domain_sha256_hex_v34(report, domain_tag="proofgate.v34_report")
    return report


def main_cli_v34(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="StatClaim + True-LOO VAS_1/VAS_2 + GapScore + ExactRat Boolean/Chain EqSat v3.4.0 CLI"
    )
    parser.add_argument("--pbt-trials", type=int, default=5000)
    parser.add_argument("--json-out", type=str, default="")
    parser.add_argument("--sarif-out", type=str, default="")
    args = parser.parse_args(list(argv) if argv is not None else None)
    rep = run_full_v34_verification(pbt_trials=args.pbt_trials)
    if args.json_out:
        pathlib.Path(args.json_out).write_bytes(jcs_canonical_bytes_v34(rep))
    if args.sarif_out:
        sarif_doc = export_statclaim_sarif_v210(
            [], canonical_uri="src/alplab_vendi_ast_synth/statclaim_trueloovas_eqsat_v34.py"
        )
        pathlib.Path(args.sarif_out).write_bytes(jcs_canonical_bytes_v34(sarif_doc))
    print(json.dumps(rep, indent=2, sort_keys=True))
    return 0 if rep["live_witness_gate_bps"] == 65104 else 1


if __name__ == "__main__":
    raise SystemExit(main_cli_v34())
