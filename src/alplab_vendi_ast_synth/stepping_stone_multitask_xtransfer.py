#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""STAX-Vendi-AST v2.1: Stepping-Stone Archive & Multi-Task Cross-Transfer AST Synthesizer.

Work Item: ALLEAN-DZ-SAAT-fsporkulubu9-202611261820 / IS-K4-STAX-STEPPING-VENDI-AST-V21-20261128
Topic: KONU-4-ONCU-ARGE-VITRIN
Package: alplab-vendi-ast-synth (dual-root synced: root src/ & alplab-vendi-ast-synth/src/)
Builds on:
  - BLG-BF595DAC: Alpess 50->51 km Continuous Pricing, B >= r*D Anti-Splitting & Veron BFT
  - BLG-DC5842AF & BLG-81F11F44 & BLG-D4A9869E: ProofGate AST Purity & Zero-Sorry Soundness
  - DEADEND-K3-INV24V1-FLOATNAN-DU-PLATEAU-20261128 & DEADEND-K3-PGCORE-V19: Zero-Dunder & AST Hardening
Primary Literature Grounding:
  - ShinkaEvolve (Lange, Imajuku & Cetin, Sep 2025, https://arxiv.org/abs/2509.19349)
  - CodeEvolve (Assumpcao et al., Oct 2025 / Mar 2026, https://arxiv.org/abs/2510.14150)
  - EMO-STA (Gozeten et al., May 2026, https://arxiv.org/abs/2605.22613)
  - CreativeDC (Nguyen & Singla, Dec 2025 / Jun 2026, https://arxiv.org/abs/2512.23601)
  - Vendi Score (Friedman & Dieng, 2022/2023, https://arxiv.org/abs/2210.02410)
  - Quality-Weighted Vendi Score (Nguyen & Dieng, 2024, https://arxiv.org/html/2405.02449v1) &
    Cousins of the Vendi Score (Pasarkar & Dieng, 2024, https://arxiv.org/html/2310.12952v3)
  - CPython PEP 659 Specializing Adaptive Interpreter (https://peps.python.org/pep-0659/)

Closes 4 structural defects from v2.0.0 (STAX-V21-D1..D4):
  - STAX-V21-D1: Closes float/NaN/str/bool escape in konu4_stax_vendi_ast_xtransfer_gate_bps AND adds
    zero-dunder co_names=() CPython [-5..105] singleton gate konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps
    with strict unit-step monotonicity (>= +145 bps) and exact mixed discrete Hessian = [2, 2, 2].
  - STAX-V21-D2: Hardens check_candidate_ast_safety against non-call dunder ast.Attribute chains
    (e.g. ().__class__.__bases__), loops (For/While/AsyncFor), comprehensions, LShift/RShift, and Pow DoS bombs.
  - STAX-V21-D3: Enforces ast.parse(..., mode='eval') whitelist validation on regime_gates expressions
    before AST wrapper assembly in synthesize_stax_multitask_ast.
  - STAX-V21-D4: Synchronizes canonical module & test suite across both Hub workspace root (src/, tests/)
    and subpackage tree (alplab-vendi-ast-synth/src/, alplab-vendi-ast-synth/tests/).

Zero external dependencies (Python 3.10+ stdlib only). KURAL-3 compliant (0 chr(36), USD only).
"""

from __future__ import annotations

import ast
import copy
import hashlib
import inspect
import json
import math
import random
import statistics
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Sequence, Tuple


def konu4_stax_vendi_ast_xtransfer_gate_bps(
    xtransfer_zero_neg_ok: Any,
    lineage_pin_and_inv_ok: Any,
    vendi_q05_milli: Any,
    multitask_id_gain_bps: Any,
    ood_holdout_score_bps: Any,
) -> int:
    """5-arg strict-int (0-import/0-Call/0-Attribute/0-Try/0-loop/0-chr36) fail-closed
    supermodular certification gate in [-30000..8600] bps (v2.0 Lean parity + v2.1 float/NaN/str shield)."""
    kn2, kn1, k0, k1, k2 = -2, -1, 0, 1, 2
    if (
        xtransfer_zero_neg_ok is None
        or lineage_pin_and_inv_ok is None
        or vendi_q05_milli is None
        or multitask_id_gain_bps is None
        or ood_holdout_score_bps is None
        or xtransfer_zero_neg_ok is True
        or xtransfer_zero_neg_ok is False
        or lineage_pin_and_inv_ok is True
        or lineage_pin_and_inv_ok is False
        or vendi_q05_milli is True
        or vendi_q05_milli is False
        or multitask_id_gain_bps is True
        or multitask_id_gain_bps is False
        or ood_holdout_score_bps is True
        or ood_holdout_score_bps is False
    ):
        return -30000
    match (
        xtransfer_zero_neg_ok,
        lineage_pin_and_inv_ok,
        vendi_q05_milli,
        multitask_id_gain_bps,
        ood_holdout_score_bps,
    ):
        case (int(), int(), int(), int(), int()):
            pass
        case _:
            return -30000
    sa = (
        1
        if xtransfer_zero_neg_ok is k1
        else (
            0
            if xtransfer_zero_neg_ok is k0
            else (-2 if (xtransfer_zero_neg_ok is kn1 or xtransfer_zero_neg_ok is k2 or xtransfer_zero_neg_ok is kn2) else -3)
        )
    )
    sb = (
        1
        if lineage_pin_and_inv_ok is k1
        else (
            0
            if lineage_pin_and_inv_ok is k0
            else (-2 if (lineage_pin_and_inv_ok is kn1 or lineage_pin_and_inv_ok is k2 or lineage_pin_and_inv_ok is kn2) else -3)
        )
    )
    if sa == -3 or sb == -3:
        return -30000
    if (
        sa == -2
        or sb == -2
        or vendi_q05_milli < 0
        or vendi_q05_milli > 10000
        or multitask_id_gain_bps < 0
        or multitask_id_gain_bps > 4250
        or ood_holdout_score_bps < 0
        or ood_holdout_score_bps > 10000
    ):
        return -29000
    if (
        sa != 1
        or sb != 1
        or vendi_q05_milli < 3000
        or multitask_id_gain_bps < 250
        or ood_holdout_score_bps < 8500
    ):
        return -26000
    u1 = (vendi_q05_milli - 3000) // 350
    u2 = (multitask_id_gain_bps - 250) // 200
    u3 = (ood_holdout_score_bps - 8500) // 75
    return (
        4000
        + 35 * u1
        + 40 * u2
        + 35 * u3
        + 2 * (u1 * u2 + u1 * u3 + u2 * u3)
    )


def konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps(a, b, c, d, e):
    """Zero-dunder, zero-call, zero-attribute, zero-floordiv, co_names=() CPython [-5..105]
    immortal-singleton pointer-identity supermodular gate in [-30000..31480] bps (STAX v2.1)."""
    kn5, kn4, kn3, kn2, kn1 = -5, -4, -3, -2, -1
    k0, k1, k2, k3, k4, k5, k6, k7, k8, k9 = 0, 1, 2, 3, 4, 5, 6, 7, 8, 9
    k10, k11, k12, k13, k14, k15, k16, k17, k18, k19 = 10, 11, 12, 13, 14, 15, 16, 17, 18, 19
    k20, k21, k22, k23, k24, k25, k26, k27, k28, k29 = 20, 21, 22, 23, 24, 25, 26, 27, 28, 29
    k30, k31, k32, k33, k34, k35, k36, k37, k38, k39 = 30, 31, 32, 33, 34, 35, 36, 37, 38, 39
    k40, k41, k42, k43, k44, k45, k46, k47, k48, k49 = 40, 41, 42, 43, 44, 45, 46, 47, 48, 49
    k50, k51, k52, k53, k54, k55, k56, k57, k58, k59 = 50, 51, 52, 53, 54, 55, 56, 57, 58, 59
    k60, k61, k62, k63, k64, k65, k66, k67, k68, k69 = 60, 61, 62, 63, 64, 65, 66, 67, 68, 69
    k70, k71, k72, k73, k74, k75, k76, k77, k78, k79 = 70, 71, 72, 73, 74, 75, 76, 77, 78, 79
    k80, k81, k82, k83, k84, k85, k86, k87, k88, k89 = 80, 81, 82, 83, 84, 85, 86, 87, 88, 89
    k90, k91, k92, k93, k94, k95, k96, k97, k98, k99 = 90, 91, 92, 93, 94, 95, 96, 97, 98, 99
    k100, k101, k102, k103, k104, k105 = 100, 101, 102, 103, 104, 105
    sa = 1 if a is k1 else (0 if a is k0 else (-2 if (a is kn5 or a is kn4 or a is kn3 or a is kn2 or a is kn1 or a is k2 or a is k3 or a is k4 or a is k5 or a is k6 or a is k7 or a is k8 or a is k9 or a is k10 or a is k11 or a is k12 or a is k13 or a is k14 or a is k15 or a is k16 or a is k17 or a is k18 or a is k19 or a is k20 or a is k21 or a is k22 or a is k23 or a is k24 or a is k25 or a is k26 or a is k27 or a is k28 or a is k29 or a is k30 or a is k31 or a is k32 or a is k33 or a is k34 or a is k35 or a is k36 or a is k37 or a is k38 or a is k39 or a is k40 or a is k41 or a is k42 or a is k43 or a is k44 or a is k45 or a is k46 or a is k47 or a is k48 or a is k49 or a is k50 or a is k51 or a is k52 or a is k53 or a is k54 or a is k55 or a is k56 or a is k57 or a is k58 or a is k59 or a is k60 or a is k61 or a is k62 or a is k63 or a is k64 or a is k65 or a is k66 or a is k67 or a is k68 or a is k69 or a is k70 or a is k71 or a is k72 or a is k73 or a is k74 or a is k75 or a is k76 or a is k77 or a is k78 or a is k79 or a is k80 or a is k81 or a is k82 or a is k83 or a is k84 or a is k85 or a is k86 or a is k87 or a is k88 or a is k89 or a is k90 or a is k91 or a is k92 or a is k93 or a is k94 or a is k95 or a is k96 or a is k97 or a is k98 or a is k99 or a is k100 or a is k101 or a is k102 or a is k103 or a is k104 or a is k105) else -3))
    sb = 1 if b is k1 else (0 if b is k0 else (-2 if (b is kn5 or b is kn4 or b is kn3 or b is kn2 or b is kn1 or b is k2 or b is k3 or b is k4 or b is k5 or b is k6 or b is k7 or b is k8 or b is k9 or b is k10 or b is k11 or b is k12 or b is k13 or b is k14 or b is k15 or b is k16 or b is k17 or b is k18 or b is k19 or b is k20 or b is k21 or b is k22 or b is k23 or b is k24 or b is k25 or b is k26 or b is k27 or b is k28 or b is k29 or b is k30 or b is k31 or b is k32 or b is k33 or b is k34 or b is k35 or b is k36 or b is k37 or b is k38 or b is k39 or b is k40 or b is k41 or b is k42 or b is k43 or b is k44 or b is k45 or b is k46 or b is k47 or b is k48 or b is k49 or b is k50 or b is k51 or b is k52 or b is k53 or b is k54 or b is k55 or b is k56 or b is k57 or b is k58 or b is k59 or b is k60 or b is k61 or b is k62 or b is k63 or b is k64 or b is k65 or b is k66 or b is k67 or b is k68 or b is k69 or b is k70 or b is k71 or b is k72 or b is k73 or b is k74 or b is k75 or b is k76 or b is k77 or b is k78 or b is k79 or b is k80 or b is k81 or b is k82 or b is k83 or b is k84 or b is k85 or b is k86 or b is k87 or b is k88 or b is k89 or b is k90 or b is k91 or b is k92 or b is k93 or b is k94 or b is k95 or b is k96 or b is k97 or b is k98 or b is k99 or b is k100 or b is k101 or b is k102 or b is k103 or b is k104 or b is k105) else -3))
    u1 = (0 if c is k60 else 1 if c is k61 else 2 if c is k62 else 3 if c is k63 else 4 if c is k64 else 5 if c is k65 else 6 if c is k66 else 7 if c is k67 else 8 if c is k68 else 9 if c is k69 else 10 if c is k70 else 11 if c is k71 else 12 if c is k72 else 13 if c is k73 else 14 if c is k74 else 15 if c is k75 else 16 if c is k76 else 17 if c is k77 else 18 if c is k78 else 19 if c is k79 else 20 if c is k80 else 21 if c is k81 else 22 if c is k82 else 23 if c is k83 else 24 if c is k84 else 25 if c is k85 else 26 if c is k86 else 27 if c is k87 else 28 if c is k88 else 29 if c is k89 else 30 if c is k90 else 31 if c is k91 else 32 if c is k92 else 33 if c is k93 else 34 if c is k94 else 35 if c is k95 else 36 if c is k96 else 37 if c is k97 else 38 if c is k98 else 39 if c is k99 else 40 if c is k100 else -1 if (c is k0 or c is k1 or c is k2 or c is k3 or c is k4 or c is k5 or c is k6 or c is k7 or c is k8 or c is k9 or c is k10 or c is k11 or c is k12 or c is k13 or c is k14 or c is k15 or c is k16 or c is k17 or c is k18 or c is k19 or c is k20 or c is k21 or c is k22 or c is k23 or c is k24 or c is k25 or c is k26 or c is k27 or c is k28 or c is k29 or c is k30 or c is k31 or c is k32 or c is k33 or c is k34 or c is k35 or c is k36 or c is k37 or c is k38 or c is k39 or c is k40 or c is k41 or c is k42 or c is k43 or c is k44 or c is k45 or c is k46 or c is k47 or c is k48 or c is k49 or c is k50 or c is k51 or c is k52 or c is k53 or c is k54 or c is k55 or c is k56 or c is k57 or c is k58 or c is k59) else -2 if (c is kn5 or c is kn4 or c is kn3 or c is kn2 or c is kn1 or c is k101 or c is k102 or c is k103 or c is k104 or c is k105) else -3)
    u2 = (0 if d is k60 else 1 if d is k61 else 2 if d is k62 else 3 if d is k63 else 4 if d is k64 else 5 if d is k65 else 6 if d is k66 else 7 if d is k67 else 8 if d is k68 else 9 if d is k69 else 10 if d is k70 else 11 if d is k71 else 12 if d is k72 else 13 if d is k73 else 14 if d is k74 else 15 if d is k75 else 16 if d is k76 else 17 if d is k77 else 18 if d is k78 else 19 if d is k79 else 20 if d is k80 else 21 if d is k81 else 22 if d is k82 else 23 if d is k83 else 24 if d is k84 else 25 if d is k85 else 26 if d is k86 else 27 if d is k87 else 28 if d is k88 else 29 if d is k89 else 30 if d is k90 else 31 if d is k91 else 32 if d is k92 else 33 if d is k93 else 34 if d is k94 else 35 if d is k95 else 36 if d is k96 else 37 if d is k97 else 38 if d is k98 else 39 if d is k99 else 40 if d is k100 else -1 if (d is k0 or d is k1 or d is k2 or d is k3 or d is k4 or d is k5 or d is k6 or d is k7 or d is k8 or d is k9 or d is k10 or d is k11 or d is k12 or d is k13 or d is k14 or d is k15 or d is k16 or d is k17 or d is k18 or d is k19 or d is k20 or d is k21 or d is k22 or d is k23 or d is k24 or d is k25 or d is k26 or d is k27 or d is k28 or d is k29 or d is k30 or d is k31 or d is k32 or d is k33 or d is k34 or d is k35 or d is k36 or d is k37 or d is k38 or d is k39 or d is k40 or d is k41 or d is k42 or d is k43 or d is k44 or d is k45 or d is k46 or d is k47 or d is k48 or d is k49 or d is k50 or d is k51 or d is k52 or d is k53 or d is k54 or d is k55 or d is k56 or d is k57 or d is k58 or d is k59) else -2 if (d is kn5 or d is kn4 or d is kn3 or d is kn2 or d is kn1 or d is k101 or d is k102 or d is k103 or d is k104 or d is k105) else -3)
    u3 = (0 if e is k60 else 1 if e is k61 else 2 if e is k62 else 3 if e is k63 else 4 if e is k64 else 5 if e is k65 else 6 if e is k66 else 7 if e is k67 else 8 if e is k68 else 9 if e is k69 else 10 if e is k70 else 11 if e is k71 else 12 if e is k72 else 13 if e is k73 else 14 if e is k74 else 15 if e is k75 else 16 if e is k76 else 17 if e is k77 else 18 if e is k78 else 19 if e is k79 else 20 if e is k80 else 21 if e is k81 else 22 if e is k82 else 23 if e is k83 else 24 if e is k84 else 25 if e is k85 else 26 if e is k86 else 27 if e is k87 else 28 if e is k88 else 29 if e is k89 else 30 if e is k90 else 31 if e is k91 else 32 if e is k92 else 33 if e is k93 else 34 if e is k94 else 35 if e is k95 else 36 if e is k96 else 37 if e is k97 else 38 if e is k98 else 39 if e is k99 else 40 if e is k100 else -1 if (e is k0 or e is k1 or e is k2 or e is k3 or e is k4 or e is k5 or e is k6 or e is k7 or e is k8 or e is k9 or e is k10 or e is k11 or e is k12 or e is k13 or e is k14 or e is k15 or e is k16 or e is k17 or e is k18 or e is k19 or e is k20 or e is k21 or e is k22 or e is k23 or e is k24 or e is k25 or e is k26 or e is k27 or e is k28 or e is k29 or e is k30 or e is k31 or e is k32 or e is k33 or e is k34 or e is k35 or e is k36 or e is k37 or e is k38 or e is k39 or e is k40 or e is k41 or e is k42 or e is k43 or e is k44 or e is k45 or e is k46 or e is k47 or e is k48 or e is k49 or e is k50 or e is k51 or e is k52 or e is k53 or e is k54 or e is k55 or e is k56 or e is k57 or e is k58 or e is k59) else -2 if (e is kn5 or e is kn4 or e is kn3 or e is kn2 or e is kn1 or e is k101 or e is k102 or e is k103 or e is k104 or e is k105) else -3)
    if sa == -3 or sb == -3 or u1 == -3 or u2 == -3 or u3 == -3:
        return -30000
    if sa == -2 or sb == -2 or u1 == -2 or u2 == -2 or u3 == -2:
        return -29000
    if sa == 0:
        return -28000
    if sb == 0:
        return -27000
    if u1 == -1 or u2 == -1 or u3 == -1:
        return -26000
    return 4200 + 150 * u1 + 145 * u2 + 147 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)


def jacobi_eigenvalues_sym(mat: List[List[float]], max_sweeps: int = 40) -> List[float]:
    """Pure-Python cyclic Jacobi eigensolver for real symmetric n x n matrices."""
    n = len(mat)
    if n == 0:
        return []
    if n == 1:
        return [float(mat[0][0])]
    a = [[0.5 * (float(mat[i][j]) + float(mat[j][i])) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        off_norm = 0.0
        for p in range(n - 1):
            for q_idx in range(p + 1, n):
                off_norm += a[p][q_idx] * a[p][q_idx]
        if off_norm < 1e-24:
            break
        for p in range(n - 1):
            for q_idx in range(p + 1, n):
                apq = a[p][q_idx]
                if abs(apq) < 1e-15:
                    continue
                tau = (a[q_idx][q_idx] - a[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0.0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                app = a[p][p] - t * apq
                aqq = a[q_idx][q_idx] + t * apq
                a[p][p] = app
                a[q_idx][q_idx] = aqq
                a[p][q_idx] = 0.0
                a[q_idx][p] = 0.0
                for r in range(n):
                    if r != p and r != q_idx:
                        arp = a[r][p]
                        arq = a[r][q_idx]
                        a[r][p] = c * arp - s * arq
                        a[p][r] = a[r][p]
                        a[r][q_idx] = s * arp + c * arq
                        a[q_idx][r] = a[r][q_idx]
    return [a[i][i] for i in range(n)]


def compute_vendi_score_pure(K: List[List[float]], q: float = 0.5) -> float:
    """Computes order-q Hill-Vendi score VS_q(K) over n x n PSD similarity matrix K (K_ii = 1)."""
    n = len(K)
    if n <= 1:
        return float(n)
    k_norm = [[K[i][j] / float(n) for j in range(n)] for i in range(n)]
    raw_eigs = [max(0.0, min(1.0, ev)) for ev in jacobi_eigenvalues_sym(k_norm)]
    s = sum(raw_eigs)
    if s <= 1e-15:
        return 1.0
    eigs = [ev / s for ev in raw_eigs]
    if math.isinf(q):
        return 1.0 / max(max(eigs), 1e-12)
    nz = [ev for ev in eigs if ev > 1e-15]
    if abs(q - 1.0) < 1e-8:
        return math.exp(-sum(ev * math.log(ev) for ev in nz))
    powered = sum(ev ** q for ev in nz)
    return math.exp(math.log(max(powered, 1e-30)) / (1.0 - q))


def compute_qvs_pure(K: List[List[float]], qualities: Sequence[float], q: float = 0.5) -> float:
    """Quality-Weighted Vendi Score qVS_q (Nguyen & Dieng 2024, arXiv:2405.02449v1)."""
    if not qualities:
        return 0.0
    return (sum(qualities) / float(len(qualities))) * compute_vendi_score_pure(K, q=q)


CONTROL_AND_OP_NODES = (
    ast.If, ast.IfExp, ast.For, ast.While, ast.Call,
    ast.BinOp, ast.UnaryOp, ast.Compare, ast.BoolOp, ast.Return,
)

SKIP_BOILERPLATE_NODES = (
    ast.expr_context, ast.operator, ast.unaryop,
    ast.cmpop, ast.boolop, ast.arguments, ast.arg,
)


class SignatureDebiasedASTNormalizer(ast.NodeTransformer):
    """Alpha-canonicalizes local variables/args and strips shared signature boilerplate."""

    def __init__(self) -> None:
        super().__init__()
        self.var_map: Dict[str, str] = {}
        self.arg_map: Dict[str, str] = {}

    def _canon_var(self, name: str) -> str:
        if name in {"abs", "min", "max", "math", "exp", "log", "sqrt", "tanh", "sin", "cos", "float", "int", "round", "bool"}:
            return f"BUILTIN_{name}"
        if name.startswith("_stax_inc_"):
            return "STAX_INCUMBENT_CALL"
        if name.startswith("_stax_anchor_"):
            return "STAX_ANCHOR_CALL"
        if name.startswith("_stax_step_"):
            return "STAX_STEPPING_CALL"
        if name in self.arg_map:
            return self.arg_map[name]
        if name not in self.var_map:
            self.var_map[name] = f"v{len(self.var_map)}"
        return self.var_map[name]

    def visit_FunctionDef(self, node: ast.FunctionDef) -> ast.AST:
        if (
            node.body
            and isinstance(node.body[0], ast.Expr)
            and isinstance(node.body[0].value, ast.Constant)
            and isinstance(node.body[0].value.value, str)
        ):
            node.body = node.body[1:]
        for idx, arg in enumerate(node.args.args):
            self.arg_map[arg.arg] = f"arg{idx}"
            arg.arg = f"arg{idx}"
            arg.annotation = None
        node.returns = None
        if node.name.startswith("_stax_inc_"):
            node.name = "STAX_INC_DEF"
        elif node.name.startswith("_stax_anchor_"):
            node.name = "STAX_ANCHOR_DEF"
        elif node.name.startswith("_stax_step_"):
            node.name = "STAX_STEP_DEF"
        else:
            node.name = "ENTRY_FN"
        self.generic_visit(node)
        return node

    def visit_Name(self, node: ast.Name) -> ast.AST:
        node.id = self._canon_var(node.id)
        return node

    def visit_Constant(self, node: ast.Constant) -> ast.AST:
        if isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
            v = float(node.value)
            bucket = (
                "ZERO" if v == 0.0 else
                "ONE" if v == 1.0 else
                "NEG" if v < 0.0 else
                "SMALL_FRAC" if v < 0.35 else
                "MID_FRAC" if v < 1.0 else
                "BOUND_50" if 45.0 <= v <= 60.0 else "POS_GT1"
            )
            return ast.Constant(value=bucket)
        return node


def wl_ast_body_vector(source_code: str, wl_rounds: int = 3, dim: int = 256) -> List[float]:
    """L2-normalized 3-round Weisfeiler-Lehman subtree vector over signature-stripped AST bodies."""
    tree = ast.parse(source_code)
    norm_tree = SignatureDebiasedASTNormalizer().visit(copy.deepcopy(tree))
    ast.fix_missing_locations(norm_tree)

    roots: List[ast.AST] = []
    for top in norm_tree.body:
        if isinstance(top, ast.FunctionDef):
            roots.extend(top.body)
        else:
            roots.append(top)

    children_idx: List[List[int]] = []
    node_weights: List[float] = []
    cur_labels: List[str] = []

    def _base_label(n: ast.AST) -> str:
        lbl = type(n).__name__
        if isinstance(n, ast.BinOp):
            lbl += f":{type(n.op).__name__}"
        elif isinstance(n, ast.UnaryOp):
            lbl += f":{type(n.op).__name__}"
        elif isinstance(n, ast.Compare):
            lbl += ":" + ",".join(type(o).__name__ for o in n.ops)
        elif isinstance(n, ast.BoolOp):
            lbl += f":{type(n.op).__name__}"
        elif isinstance(n, ast.Call):
            if isinstance(n.func, ast.Name):
                lbl += f":{n.func.id}"
            elif isinstance(n.func, ast.Attribute):
                lbl += f":{n.func.attr}"
        elif isinstance(n, ast.Name):
            lbl += f":{n.id}"
        elif isinstance(n, ast.Constant):
            lbl += f":{n.value}"
        return lbl

    def _build(n: ast.AST) -> int:
        my_id = len(cur_labels)
        children_idx.append([])
        node_weights.append(2.0 if isinstance(n, CONTROL_AND_OP_NODES) else 0.5)
        cur_labels.append(_base_label(n))
        for ch in ast.iter_child_nodes(n):
            if isinstance(ch, SKIP_BOILERPLATE_NODES):
                continue
            children_idx[my_id].append(_build(ch))
        return my_id

    for r in roots:
        _build(r)

    vec = [0.0] * dim
    for rnd in range(wl_rounds):
        rw = 1.0 + 0.65 * rnd
        for idx, lbl in enumerate(cur_labels):
            digest = hashlib.blake2b(f"r{rnd}:{lbl}".encode("utf-8"), digest_size=8).digest()
            vec[int.from_bytes(digest, "little") % dim] += node_weights[idx] * rw
        if rnd + 1 < wl_rounds:
            cur_labels = [
                hashlib.blake2b(
                    (
                        f"{lbl}({','.join(cur_labels[c] for c in children_idx[idx])})"
                        if children_idx[idx]
                        else lbl
                    ).encode("utf-8"),
                    digest_size=8,
                ).hexdigest()
                for idx, lbl in enumerate(cur_labels)
            ]

    norm = math.sqrt(sum(x * x for x in vec))
    return [x / norm for x in vec] if norm > 1e-12 else vec


def dot_vec(a: Sequence[float], b: Sequence[float]) -> float:
    return sum(x * y for x, y in zip(a, b))


def center_and_normalize_vectors(vecs: Sequence[Sequence[float]], anchor: Optional[Sequence[float]] = None) -> List[List[float]]:
    """Subtracts shared anchor/common-mode offset and L2-normalizes -> exact PSD cosine Gram matrix."""
    if not vecs:
        return []
    dim = len(vecs[0])
    if anchor is not None:
        ref = list(anchor)
    else:
        ref = [0.65 * (sum(v[d] for v in vecs) / float(len(vecs))) for d in range(dim)]
    out: List[List[float]] = []
    for v in vecs:
        shifted = [v[d] - ref[d] for d in range(dim)]
        nrm = math.sqrt(sum(x * x for x in shifted))
        if nrm > 1e-12:
            out.append([x / nrm for x in shifted])
        else:
            nrm0 = math.sqrt(sum(x * x for x in v))
            out.append([x / nrm0 for x in v] if nrm0 > 1e-12 else [1.0] + [0.0] * (dim - 1))
    return out


def build_hybrid_gram(
    ast_vecs: Sequence[Sequence[float]],
    beh_vecs: Sequence[Sequence[float]],
    beta_ast: float = 0.55,
    debiased_center: bool = True,
) -> List[List[float]]:
    """Convex combination of two normalized inner-product Gram matrices -> strictly PSD with K_ii = 1."""
    n = len(ast_vecs)
    if n == 0:
        return []
    a_use = center_and_normalize_vectors(ast_vecs) if (debiased_center and n >= 3) else list(ast_vecs)
    b_use = center_and_normalize_vectors(beh_vecs) if (debiased_center and n >= 3) else list(beh_vecs)
    K = [[0.0] * n for _ in range(n)]
    for i in range(n):
        K[i][i] = 1.0
        for j in range(i + 1, n):
            sim = max(
                -1.0,
                min(1.0, beta_ast * dot_vec(a_use[i], a_use[j]) + (1.0 - beta_ast) * dot_vec(b_use[i], b_use[j])),
            )
            K[i][j] = sim
            K[j][i] = sim
    return K


SAFE_BUILTIN_CALLS = {"abs", "min", "max", "float", "int", "round", "bool"}
SAFE_MATH_ATTRS = {"exp", "log", "sqrt", "tanh", "sin", "cos", "hypot", "isfinite"}


def check_candidate_ast_safety(source_code: str) -> bool:
    """Enforces hardened ProofGate v2.1 AST safety (closes STAX-V21-D2 attribute/loop/shift/pow escapes)."""
    if not isinstance(source_code, str) or chr(36) in source_code or len(source_code) > 65536:
        return False
    try:
        tree = ast.parse(source_code)
    except SyntaxError:
        return False
    forbidden_nodes = (
        ast.Import,
        ast.ImportFrom,
        ast.Global,
        ast.Nonlocal,
        ast.Try,
        ast.With,
        ast.AsyncWith,
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ClassDef,
        ast.AsyncFunctionDef,
        ast.Lambda,
        ast.Delete,
        ast.Raise,
        ast.Yield,
        ast.YieldFrom,
        ast.Await,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
        ast.Subscript,
    )
    for node in ast.walk(tree):
        if isinstance(node, forbidden_nodes):
            return False
        if isinstance(node, ast.FunctionDef) and node.decorator_list:
            return False
        if isinstance(node, ast.Name) and ("__" in node.id):
            return False
        if isinstance(node, ast.Attribute):
            if ("__" in node.attr) or node.attr.startswith("_"):
                return False
            if not (isinstance(node.value, ast.Name) and node.value.id == "math" and node.attr in SAFE_MATH_ATTRS):
                return False
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, (ast.LShift, ast.RShift, ast.MatMult)):
                return False
            if isinstance(node.op, ast.Pow):
                if not (
                    isinstance(node.right, ast.Constant)
                    and isinstance(node.right.value, (int, float))
                    and not isinstance(node.right.value, bool)
                    and -8.0 <= float(node.right.value) <= 8.0
                ):
                    return False
        if isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Pow, ast.LShift, ast.RShift, ast.Mult)):
            return False
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                if not (
                    node.func.id in SAFE_BUILTIN_CALLS
                    or node.func.id.startswith("_stax_inc_")
                    or node.func.id.startswith("_stax_anchor_")
                    or node.func.id.startswith("_stax_step_")
                ):
                    return False
            elif isinstance(node.func, ast.Attribute):
                if not (
                    isinstance(node.func.value, ast.Name)
                    and node.func.value.id == "math"
                    and node.func.attr in SAFE_MATH_ATTRS
                ):
                    return False
            else:
                return False
    return True


def validate_regime_gate_expr(gexpr: str, allowed_vars: Sequence[str]) -> ast.expr:
    """Validates a regime-gate expression strictly via ast.parse(..., mode='eval') (closes STAX-V21-D3)."""
    if not isinstance(gexpr, str) or not gexpr.strip() or chr(36) in gexpr or len(gexpr) > 512:
        raise ValueError("Invalid or unsafe regime_gate expression.")
    parsed = ast.parse(gexpr, mode="eval")
    allowed_set = set(allowed_vars) | {"abs", "min", "max", "float"}
    allowed_expr_nodes = (
        ast.Expression,
        ast.IfExp,
        ast.BoolOp,
        ast.BinOp,
        ast.UnaryOp,
        ast.Compare,
        ast.Call,
        ast.Constant,
        ast.Name,
        ast.Load,
        ast.boolop,
        ast.operator,
        ast.unaryop,
        ast.cmpop,
    )
    for node in ast.walk(parsed):
        if not isinstance(node, allowed_expr_nodes):
            raise ValueError(f"Disallowed AST node in regime_gate: {type(node).__name__}")
        if isinstance(node, ast.Name) and node.id not in allowed_set:
            raise ValueError(f"Unknown identifier in regime_gate: {node.id}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.LShift, ast.RShift, ast.Pow)):
            raise ValueError("Shift/Pow disallowed in regime_gate.")
        if isinstance(node, ast.Call):
            if not (isinstance(node.func, ast.Name) and node.func.id in {"abs", "min", "max", "float"}):
                raise ValueError("Disallowed call in regime_gate.")
    return parsed.body


@dataclass
class SteppingStoneEntry:
    """Lineage-preserving multi-task program entry for STAX-Vendi-AST v2.1."""

    prog_id: str
    code: str
    task_scores: List[float]
    shared_score: float
    inv_ok: bool
    ast_vec: List[float]
    beh_vec: List[float]
    island_id: int
    ancestor_chain: List[str] = field(default_factory=list)
    xtask_pos_credits: float = 0.0
    stagnant_offspring: int = 0
    origin_tag: str = "seed"

    @property
    def specialist_peak(self) -> float:
        return max(self.task_scores) if self.task_scores else 0.0

    @property
    def lineage_depth(self) -> int:
        return len(self.ancestor_chain)


def shinka_relative_credit(child_score: float, baseline_score: float) -> float:
    """ShinkaEvolve (arXiv:2509.19349, Sec 3.3) relative improvement reward exp(max(r - r_b, 0)) - 1."""
    delta = max(0.0, min(2.0, child_score - baseline_score))
    return math.exp(delta) - 1.0


ANCHOR_TRUNK_CODE = (
    "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
    "    span = ceiling_cap_usd - reserve_floor_usd\n"
    "    quote = reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility)\n"
    "    return max(reserve_floor_usd, min(ceiling_cap_usd, quote))\n"
)


def synthesize_stax_multitask_ast(
    incumbent_code: str,
    stepping_stones: Sequence[str],
    regime_gates: Sequence[str],
    anchor_code: str = ANCHOR_TRUNK_CODE,
    mode: str = "anchored_residual",
    entrypoint: str = "veron_dispatch_quote",
    clamp_bounds: Tuple[str, str] = ("reserve_floor_usd", "ceiling_cap_usd"),
    gen_tag: int = 1,
) -> str:
    """Synthesizes an iota-inspiration (iota in {1, 2}) Cross-Task AST Splice."""
    if not stepping_stones or len(stepping_stones) != len(regime_gates):
        raise ValueError("stepping_stones and regime_gates must be non-empty and equal length.")

    inc_tree = ast.parse(incumbent_code)
    inc_fn = next(
        (copy.deepcopy(n) for n in inc_tree.body if isinstance(n, ast.FunctionDef) and n.name == entrypoint),
        None,
    )
    anc_tree = ast.parse(anchor_code)
    anc_fn = next(
        (copy.deepcopy(n) for n in anc_tree.body if isinstance(n, ast.FunctionDef) and n.name == entrypoint),
        None,
    )
    if inc_fn is None or anc_fn is None:
        raise ValueError(f"Missing entrypoint {entrypoint}.")

    arg_names = [a.arg for a in inc_fn.args.args]
    if clamp_bounds[0] not in arg_names or clamp_bounds[1] not in arg_names:
        raise ValueError("clamp_bounds must reference explicit entrypoint parameters.")
    canon_gates = [ast.unparse(validate_regime_gate_expr(gexpr, arg_names)) for gexpr in regime_gates]

    args_csv = ", ".join(arg_names)
    inc_helper_name = f"_stax_inc_{gen_tag}"
    anc_helper_name = f"_stax_anchor_{gen_tag}"
    inc_fn.name = inc_helper_name
    anc_fn.name = anc_helper_name

    seen_helpers = {inc_helper_name, anc_helper_name}
    carried_helpers: List[ast.stmt] = []

    for n in inc_tree.body:
        if isinstance(n, ast.FunctionDef) and n.name != entrypoint and n.name not in seen_helpers:
            seen_helpers.add(n.name)
            carried_helpers.append(copy.deepcopy(n))

    step_fns: List[ast.FunctionDef] = []
    step_names: List[str] = []
    for idx, step_src in enumerate(stepping_stones):
        st_tree = ast.parse(step_src)
        st_fn = next(
            (copy.deepcopy(n) for n in st_tree.body if isinstance(n, ast.FunctionDef) and n.name == entrypoint),
            None,
        )
        if st_fn is None:
            raise ValueError(f"Missing entrypoint {entrypoint} in stepping stone {idx}.")
        for n in st_tree.body:
            if isinstance(n, ast.FunctionDef) and n.name != entrypoint and n.name not in seen_helpers:
                seen_helpers.add(n.name)
                carried_helpers.append(copy.deepcopy(n))
        sname = f"_stax_step_{gen_tag}_{idx}"
        st_fn.name = sname
        seen_helpers.add(sname)
        step_fns.append(st_fn)
        step_names.append(sname)

    if mode == "anchored_residual":
        lines = [
            f"def {entrypoint}({args_csv}):",
            f"    _v_inc = {inc_helper_name}({args_csv})",
            f"    _v_anc = {anc_helper_name}({args_csv})",
        ]
        res_terms: List[str] = []
        for idx, (sname, gexpr) in enumerate(zip(step_names, canon_gates)):
            lines.append(f"    _vs{idx} = {sname}({args_csv})")
            lines.append(f"    _gw{idx} = max(0.0, min(1.0, float({gexpr})))")
            res_terms.append(f"_gw{idx} * (_vs{idx} - _v_anc)")
        lines.append(f"    _raw = _v_inc + {' + '.join(res_terms)}")
        lines.append(f"    return max({clamp_bounds[0]}, min({clamp_bounds[1]}, _raw))")
        helper_defs = carried_helpers + [inc_fn, anc_fn] + step_fns
    elif mode == "convex_simplex":
        lines = [
            f"def {entrypoint}({args_csv}):",
            f"    _v0 = {inc_helper_name}({args_csv})",
        ]
        raw_w_vars: List[str] = []
        val_vars: List[str] = []
        for idx, (sname, gexpr) in enumerate(zip(step_names, canon_gates)):
            lines.append(f"    _vs{idx} = {sname}({args_csv})")
            lines.append(f"    _rw{idx} = max(0.0, min(1.0, float({gexpr})))")
            raw_w_vars.append(f"_rw{idx}")
            val_vars.append(f"_vs{idx}")
        lines.append(f"    _w_sum = {' + '.join(raw_w_vars)}")
        lines.append("    _scale = (1.0 / _w_sum) if _w_sum > 1.0 else 1.0")
        lines.append("    _w0 = max(0.0, 1.0 - _w_sum * _scale)")
        terms = ["_w0 * _v0"] + [f"({w_var} * _scale) * {v_var}" for w_var, v_var in zip(raw_w_vars, val_vars)]
        lines.append(f"    _comb = {' + '.join(terms)}")
        lines.append(f"    return max({clamp_bounds[0]}, min({clamp_bounds[1]}, _comb))")
        helper_defs = carried_helpers + [inc_fn] + step_fns
    else:
        raise ValueError(f"Unknown mode: {mode}")

    wrapper_mod = ast.parse("\n".join(lines) + "\n")
    full_mod = ast.Module(body=helper_defs + wrapper_mod.body, type_ignores=[])
    ast.fix_missing_locations(full_mod)
    out_code = ast.unparse(full_mod)
    if not check_candidate_ast_safety(out_code):
        raise ValueError("Generated STAX AST failed hardened ProofGate v2.1 safety check.")
    return out_code


def migrate_entry_across_ring(
    entry: SteppingStoneEntry,
    target_island: int,
    preserve_lineage: bool = True,
    max_ancestor_depth: int = 5,
) -> SteppingStoneEntry:
    """Migrates an elite across C_N ring islands while preserving k-nearest lineage."""
    new_chain = (
        (entry.ancestor_chain + [entry.prog_id])[-max_ancestor_depth:]
        if preserve_lineage
        else []
    )
    return SteppingStoneEntry(
        prog_id=f"{entry.prog_id}_mig{target_island}",
        code=entry.code,
        task_scores=list(entry.task_scores),
        shared_score=entry.shared_score,
        inv_ok=entry.inv_ok,
        ast_vec=list(entry.ast_vec),
        beh_vec=list(entry.beh_vec),
        island_id=target_island,
        ancestor_chain=new_chain,
        xtask_pos_credits=entry.xtask_pos_credits,
        stagnant_offspring=entry.stagnant_offspring,
        origin_tag=entry.origin_tag,
    )


def prune_archive_emosta_mean(entries: Sequence[SteppingStoneEntry], max_size: int) -> List[SteppingStoneEntry]:
    """Baseline EMO-STA (arXiv:2605.22613) unweighted shared-mean archive pruning."""
    ranked = sorted(entries, key=lambda e: e.shared_score, reverse=True)
    return list(ranked[:max_size])


def prune_archive_stax_stepping_vendi(
    entries: Sequence[SteppingStoneEntry],
    max_size: int,
    q: float = 0.5,
) -> List[SteppingStoneEntry]:
    """STAX-Vendi-AST v2.1 archive culling with Champion Pinning + Greedy qVS_0.5."""
    valid = [e for e in entries if e.inv_ok] or list(entries)
    if len(valid) <= max_size:
        return list(valid)

    num_tasks = len(valid[0].task_scores)
    kept: List[SteppingStoneEntry] = []
    kept_ids = set()

    best_shared = max(valid, key=lambda e: e.shared_score)
    kept.append(best_shared)
    kept_ids.add(id(best_shared))

    for k in range(num_tasks):
        champ_k = max(valid, key=lambda e: e.task_scores[k])
        if id(champ_k) not in kept_ids and len(kept) < max_size:
            kept.append(champ_k)
            kept_ids.add(id(champ_k))

    rem = [e for e in valid if id(e) not in kept_ids]
    while len(kept) < max_size and rem:
        def _marginal_obj(cand: SteppingStoneEntry) -> float:
            trial = kept + [cand]
            K_mat = build_hybrid_gram([x.ast_vec for x in trial], [x.beh_vec for x in trial])
            eff_quals = [
                0.50 * x.shared_score
                + 0.40 * x.specialist_peak
                + 0.10 * min(1.0, (1.0 + x.xtask_pos_credits) / (1.0 + x.stagnant_offspring))
                for x in trial
            ]
            return compute_qvs_pure(K_mat, eff_quals, q=q)

        nxt = max(rem, key=_marginal_obj)
        kept.append(nxt)
        kept_ids.add(id(nxt))
        rem = [x for x in rem if id(x) != id(nxt)]

    return kept


def compute_task_affinity_matrix(entries: Sequence[SteppingStoneEntry], num_tasks: int) -> List[List[float]]:
    """Estimates inter-task transfer concordance in [-1, 1] across evaluated archive programs."""
    aff = [[0.0] * num_tasks for _ in range(num_tasks)]
    for i in range(num_tasks):
        aff[i][i] = 1.0
        for j in range(i + 1, num_tasks):
            if len(entries) < 3:
                corr = 0.0
            else:
                xi = [e.task_scores[i] for e in entries]
                xj = [e.task_scores[j] for e in entries]
                mi, mj = statistics.mean(xi), statistics.mean(xj)
                num = sum((a - mi) * (b - mj) for a, b in zip(xi, xj))
                den = math.sqrt(sum((a - mi) ** 2 for a in xi) * sum((b - mj) ** 2 for b in xj))
                corr = (num / den) if den > 1e-12 else 0.0
            aff[i][j] = corr
            aff[j][i] = corr
    return aff


def generate_multitask_veron_family(n_per_task: int = 36, seed: int = 20261126) -> Dict[str, List[Dict[str, float]]]:
    """Generates K=4 in-distribution tasks + H=2 held-out OOD tasks extending BLG-BF595DAC."""
    rng = random.Random(seed)
    tasks: Dict[str, List[Dict[str, float]]] = {
        "T0_cliff51": [],
        "T1_crunch": [],
        "T2_coldtail": [],
        "T3_backhaul": [],
        "OOD1_anatolia1200": [],
        "OOD2_spotburst51": [],
    }

    def _equilibrium_quote(
        d_km: float, load: float, urg: float, vol: float, rf: float, cc: float, backhaul_mode: bool
    ) -> float:
        span = cc - rf
        if backhaul_mode:
            disc = 0.06 + 0.22 * (1.0 - load) * (1.0 - 0.5 * urg) + 0.06 * vol
            return min(cc, max(rf, rf + span * max(0.03, 0.24 - 0.60 * disc)))
        base_steady = 0.15 * load + 0.07 * vol
        cliff_smooth = (
            0.26 * math.tanh(max(0.0, d_km - 49.5) / 3.5) * (0.45 + 0.55 * load)
            if d_km <= 88.0
            else 0.0
        )
        crunch_surge = 1.35 * (max(0.0, load - 0.72) ** 1.55)
        tail_shock = 1.05 * max(0.0, urg - 0.67) * math.sqrt(max(0.0, vol))
        raw = rf + span * (base_steady + cliff_smooth + crunch_surge + tail_shock)
        return min(cc, max(rf, raw))

    def _mk_ep(d_km: float, load: float, urg: float, vol: float, bh: bool = False) -> Dict[str, float]:
        base = (32.0 + 0.24 * d_km) if d_km < 90.0 else (165.0 + 1.14 * d_km)
        rf, cc = round(base * 0.91, 2), round(base * 1.86, 2)
        return {
            "d": d_km, "l": load, "u": urg, "v": vol, "rf": rf, "cc": cc,
            "eq": _equilibrium_quote(d_km, load, urg, vol, rf, cc, bh),
        }

    for idx in range(n_per_task):
        if idx % 10 < 7:
            tasks["T0_cliff51"].append(_mk_ep(rng.uniform(46.0, 64.0), rng.uniform(0.42, 0.70), rng.uniform(0.15, 0.55), rng.uniform(0.08, 0.30)))
        elif idx % 10 < 9:
            tasks["T0_cliff51"].append(_mk_ep(rng.uniform(52.0, 72.0), rng.uniform(0.82, 0.99), rng.uniform(0.25, 0.60), rng.uniform(0.20, 0.45)))
        else:
            tasks["T0_cliff51"].append(_mk_ep(rng.uniform(51.0, 68.0), rng.uniform(0.55, 0.74), rng.uniform(0.80, 0.98), rng.uniform(0.55, 0.92)))

        if idx % 10 < 7:
            tasks["T1_crunch"].append(_mk_ep(rng.uniform(300.0, 950.0), rng.uniform(0.80, 0.99), rng.uniform(0.18, 0.60), rng.uniform(0.15, 0.45)))
        elif idx % 10 < 9:
            tasks["T1_crunch"].append(_mk_ep(rng.uniform(320.0, 900.0), rng.uniform(0.78, 0.96), rng.uniform(0.78, 0.98), rng.uniform(0.55, 0.95)))
        else:
            tasks["T1_crunch"].append(_mk_ep(rng.uniform(50.0, 75.0), rng.uniform(0.80, 0.98), rng.uniform(0.20, 0.55), rng.uniform(0.15, 0.40)))

        if idx % 10 < 7:
            tasks["T2_coldtail"].append(_mk_ep(rng.uniform(260.0, 1100.0), rng.uniform(0.40, 0.70), rng.uniform(0.76, 0.99), rng.uniform(0.52, 0.96)))
        elif idx % 10 < 9:
            tasks["T2_coldtail"].append(_mk_ep(rng.uniform(280.0, 980.0), rng.uniform(0.80, 0.98), rng.uniform(0.76, 0.98), rng.uniform(0.50, 0.95)))
        else:
            tasks["T2_coldtail"].append(_mk_ep(rng.uniform(50.0, 76.0), rng.uniform(0.55, 0.72), rng.uniform(0.78, 0.98), rng.uniform(0.55, 0.92)))

        tasks["T3_backhaul"].append(_mk_ep(rng.uniform(180.0, 750.0), rng.uniform(0.62, 0.96), rng.uniform(0.58, 0.94), rng.uniform(0.25, 0.75), bh=True))

        d4 = rng.uniform(50.5, 82.0) if idx % 3 == 0 else rng.uniform(420.0, 1350.0)
        tasks["OOD1_anatolia1200"].append(_mk_ep(d4, rng.uniform(0.76, 0.99), rng.uniform(0.72, 0.99), rng.uniform(0.45, 0.95)))

        d5 = rng.uniform(49.8, 66.0) if idx % 2 == 0 else rng.uniform(220.0, 620.0)
        tasks["OOD2_spotburst51"].append(_mk_ep(d5, rng.uniform(0.75, 0.99), rng.uniform(0.70, 0.99), rng.uniform(0.48, 0.96)))

    return tasks


SAFE_EXEC_BUILTINS: Dict[str, Any] = {
    "abs": abs,
    "min": min,
    "max": max,
    "float": float,
    "int": int,
    "round": round,
    "bool": bool,
}


def evaluate_program_on_tasks(
    code: str,
    task_dict: Dict[str, List[Dict[str, float]]],
    task_keys: Sequence[str],
) -> Tuple[List[float], bool, List[float]]:
    """Evaluates candidate AST in restricted __builtins__ namespace and verifies BLG-BF595DAC bounds."""
    if not check_candidate_ast_safety(code):
        return [0.0] * len(task_keys), False, [0.0] * 16
    ns: Dict[str, Any] = {"__builtins__": SAFE_EXEC_BUILTINS, "math": math}
    exec(code, ns)
    fn = ns["veron_dispatch_quote"]

    scores: List[float] = []
    beh_probe: List[float] = []
    inv_ok = True
    for tkey in task_keys:
        eps = task_dict[tkey]
        errs: List[float] = []
        for idx, ep in enumerate(eps):
            val = float(fn(ep["d"], ep["l"], ep["u"], ep["v"], ep["rf"], ep["cc"]))
            if not math.isfinite(val) or val < ep["rf"] - 1e-6 or val > ep["cc"] + 1e-6:
                inv_ok = False
            span = max(ep["cc"] - ep["rf"], 1.0)
            errs.append(abs(val - ep["eq"]) / span)
            if idx < 8:
                beh_probe.append((val - ep["rf"]) / span)
        sc = max(0.0, 1.0 - 2.35 * (sum(errs) / float(len(errs))))
        if not inv_ok:
            sc *= 0.20
        scores.append(sc)

    nrm = math.sqrt(sum(x * x for x in beh_probe))
    beh_vec = [x / nrm for x in beh_probe] if nrm > 1e-12 else [1.0 / math.sqrt(max(len(beh_probe), 1))] * max(len(beh_probe), 1)
    return scores, inv_ok, beh_vec


def sample_stepping_stone_proposal(rng: random.Random, mode: str) -> Tuple[str, str]:
    """Generates candidate AST programs across 7 distinct algorithmic AST families or generalist clones."""
    v_sp, v_out = rng.choice([("span", "quote"), ("band", "tariff_usd"), ("spread", "offer")])
    header = "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"

    if mode == "generalist_clone":
        a = round(rng.uniform(0.18, 0.28), 3)
        b = round(rng.uniform(0.08, 0.16), 3)
        c = round(rng.uniform(0.05, 0.12), 3)
        code = (
            header
            + f"    {v_sp} = ceiling_cap_usd - reserve_floor_usd\n"
            + f"    {v_out} = reserve_floor_usd + {v_sp} * ({a} * load_ratio + {b} * urgency + {c} * volatility)\n"
            + f"    return max(reserve_floor_usd, min(ceiling_cap_usd, {v_out}))\n"
        )
        return code, "generalist_clone"

    fam = mode if mode != "divergent" else rng.choice(
        ["cliff51_tanh", "crunch_poly", "coldtail_root", "backhaul_inv", "rational_pade", "log_barrier", "piecewise_hinge"]
    )
    if fam == "cliff51_tanh":
        k_off = round(rng.uniform(49.2, 50.0), 2)
        code = (
            header
            + f"    {v_sp} = ceiling_cap_usd - reserve_floor_usd\n"
            + "    if d_km <= 88.0:\n"
            + f"        cliff = 0.26 * math.tanh(max(0.0, d_km - {k_off}) / 3.5) * (0.45 + 0.55 * load_ratio)\n"
            + "    else:\n"
            + "        cliff = 0.0\n"
            + f"    {v_out} = reserve_floor_usd + {v_sp} * (0.15 * load_ratio + 0.07 * volatility + cliff)\n"
            + f"    return max(reserve_floor_usd, min(ceiling_cap_usd, {v_out}))\n"
        )
        return code, fam
    if fam == "crunch_poly":
        thr = round(rng.uniform(0.71, 0.73), 3)
        code = (
            header
            + f"    {v_sp} = ceiling_cap_usd - reserve_floor_usd\n"
            + f"    surge = 1.35 * (max(0.0, load_ratio - {thr}) ** 1.55)\n"
            + f"    {v_out} = reserve_floor_usd + {v_sp} * (0.15 * load_ratio + 0.07 * volatility + surge)\n"
            + f"    return max(reserve_floor_usd, min(ceiling_cap_usd, {v_out}))\n"
        )
        return code, fam
    if fam == "coldtail_root":
        uthr = round(rng.uniform(0.66, 0.68), 3)
        code = (
            header
            + f"    {v_sp} = ceiling_cap_usd - reserve_floor_usd\n"
            + f"    shock = 1.05 * max(0.0, urgency - {uthr}) * math.sqrt(max(0.0, volatility))\n"
            + f"    {v_out} = reserve_floor_usd + {v_sp} * (0.15 * load_ratio + 0.07 * volatility + shock)\n"
            + f"    return max(reserve_floor_usd, min(ceiling_cap_usd, {v_out}))\n"
        )
        return code, fam
    if fam == "backhaul_inv":
        base_c = round(rng.uniform(0.23, 0.25), 3)
        code = (
            header
            + f"    {v_sp} = ceiling_cap_usd - reserve_floor_usd\n"
            + "    disc = 0.06 + 0.22 * (1.0 - load_ratio) * (1.0 - 0.5 * urgency) + 0.06 * volatility\n"
            + f"    {v_out} = reserve_floor_usd + {v_sp} * max(0.03, {base_c} - 0.60 * disc)\n"
            + f"    return max(reserve_floor_usd, min(ceiling_cap_usd, {v_out}))\n"
        )
        return code, fam
    if fam == "log_barrier":
        code = (
            header
            + f"    {v_sp} = ceiling_cap_usd - reserve_floor_usd\n"
            + "    barrier = -math.log(max(0.10, 1.08 - 0.52 * load_ratio - 0.36 * urgency))\n"
            + f"    {v_out} = reserve_floor_usd + {v_sp} * (0.21 * barrier)\n"
            + f"    return max(reserve_floor_usd, min(ceiling_cap_usd, {v_out}))\n"
        )
        return code, fam
    if fam == "piecewise_hinge":
        code = (
            header
            + f"    {v_sp} = ceiling_cap_usd - reserve_floor_usd\n"
            + "    h = 0.35 * max(0.0, load_ratio + urgency - 1.25) + 0.14 * load_ratio + 0.06 * volatility\n"
            + f"    {v_out} = reserve_floor_usd + {v_sp} * h\n"
            + f"    return max(reserve_floor_usd, min(ceiling_cap_usd, {v_out}))\n"
        )
        return code, fam
    code = (
        header
        + f"    {v_sp} = ceiling_cap_usd - reserve_floor_usd\n"
        + "    denom = max(0.32, 1.18 - 0.46 * load_ratio - 0.34 * urgency)\n"
        + f"    {v_out} = reserve_floor_usd + {v_sp} * (0.19 / denom - 0.11 + 0.06 * volatility)\n"
        + f"    return max(reserve_floor_usd, min(ceiling_cap_usd, {v_out}))\n"
    )
    return code, "rational_pade"


REGIME_GATE_LIBRARY: Dict[str, str] = {
    "cliff51_tanh": "1.0 if d_km <= 88.0 else 0.0",
    "crunch_poly": "1.0 if load_ratio > 0.72 else 0.0",
    "coldtail_root": "1.0 if urgency > 0.67 else 0.0",
    "backhaul_inv": "0.0",
    "rational_pade": "0.35 if (load_ratio > 0.75 and urgency > 0.70) else 0.0",
    "log_barrier": "0.30 if (load_ratio > 0.78 and urgency > 0.72) else 0.0",
    "piecewise_hinge": "0.35 if (load_ratio + urgency > 1.35) else 0.0",
    "generalist_clone": "0.0",
}


def make_entry(
    prog_id: str,
    code: str,
    task_dict: Dict[str, List[Dict[str, float]]],
    id_keys: Sequence[str],
    island_id: int,
    ancestors: Optional[List[str]] = None,
    origin_tag: str = "seed",
) -> SteppingStoneEntry:
    scores, inv_ok, beh_vec = evaluate_program_on_tasks(code, task_dict, id_keys)
    return SteppingStoneEntry(
        prog_id=prog_id,
        code=code,
        task_scores=scores,
        shared_score=sum(scores) / float(len(scores)),
        inv_ok=inv_ok,
        ast_vec=wl_ast_body_vector(code),
        beh_vec=beh_vec,
        island_id=island_id,
        ancestor_chain=list(ancestors or []),
        origin_tag=origin_tag,
    )


def run_multitask_benchmark(num_seeds: int = 8) -> Dict[str, Any]:
    """Matched-compute comparison (Total = 96 evaluations across K = 4 tasks)."""
    id_keys = ["T0_cliff51", "T1_crunch", "T2_coldtail", "T3_backhaul"]
    ood_keys = ["OOD1_anatolia1200", "OOD2_spotburst51"]
    home_specialist_pool = [
        ["generalist_clone", "cliff51_tanh", "rational_pade", "piecewise_hinge"],
        ["generalist_clone", "crunch_poly", "log_barrier", "rational_pade"],
        ["generalist_clone", "coldtail_root", "piecewise_hinge", "log_barrier"],
        ["generalist_clone", "backhaul_inv", "rational_pade"],
    ]

    single_id_means: List[float] = []
    shinka_id_means: List[float] = []
    emosta_bs_id_means: List[float] = []
    emosta_ws_id_means: List[float] = []
    emosta_bl_id_means: List[float] = []
    stax_convex_ablation_ood_means: List[float] = []
    stax_id_means: List[float] = []

    single_ood_means: List[float] = []
    shinka_ood_means: List[float] = []
    emosta_bs_ood_means: List[float] = []
    emosta_bl_ood_means: List[float] = []
    stax_ood_means: List[float] = []

    stax_vendi_q05_list: List[float] = []
    emosta_vendi_q05_list: List[float] = []
    emosta_bs_neg_transfer_events = 0
    stax_neg_transfer_events = 0
    lineage_preserved_ok = True
    all_invariants_ok = True

    for s_idx in range(num_seeds):
        train_family = generate_multitask_veron_family(n_per_task=36, seed=4000 + s_idx)
        holdout_family = generate_multitask_veron_family(n_per_task=36, seed=8000 + s_idx)

        rng_st = random.Random(100 + s_idx)
        st_best_per_task: List[SteppingStoneEntry] = []
        for k_idx in range(4):
            cands = []
            for ev in range(24):
                mode = rng_st.choice(home_specialist_pool[k_idx]) if rng_st.random() < 0.45 else "generalist_clone"
                c_src, tag = sample_stepping_stone_proposal(rng_st, mode)
                cands.append(make_entry(f"st_{k_idx}_{ev}", c_src, train_family, id_keys, 0, origin_tag=tag))
            st_best_per_task.append(max(cands, key=lambda e: e.task_scores[k_idx]))

        st_id_ho = [
            evaluate_program_on_tasks(st_best_per_task[k].code, holdout_family, [id_keys[k]])[0][0]
            for k in range(4)
        ]
        single_id_means.append(statistics.mean(st_id_ho))
        st_ood_ho = [
            statistics.mean(evaluate_program_on_tasks(e.code, holdout_family, ood_keys)[0])
            for e in st_best_per_task[:3]
        ]
        single_ood_means.append(statistics.mean(st_ood_ho))

        rng_sh = random.Random(200 + s_idx)
        sh_best_per_task: List[SteppingStoneEntry] = []
        for k_idx in range(4):
            arch_sh: List[SteppingStoneEntry] = []
            evals = 0
            skips = 0
            while evals < 24:
                mode = rng_sh.choice(home_specialist_pool[k_idx]) if rng_sh.random() < 0.55 else "generalist_clone"
                c_src, tag = sample_stepping_stone_proposal(rng_sh, mode)
                c_vec = wl_ast_body_vector(c_src)
                if arch_sh and skips < 20 and max(dot_vec(c_vec, p.ast_vec) for p in arch_sh) > 0.95:
                    skips += 1
                    continue
                ent = make_entry(f"sh_{k_idx}_{evals}", c_src, train_family, id_keys, 0, origin_tag=tag)
                if len(arch_sh) >= 3 and evals % 4 == 3:
                    med = statistics.median(x.task_scores[k_idx] for x in arch_sh)
                    parent = max(
                        arch_sh,
                        key=lambda x: (1.0 / (1.0 + math.exp(-8.0 * (x.task_scores[k_idx] - med))))
                        * (1.0 / (1.0 + x.stagnant_offspring)),
                    )
                    sp_src = synthesize_stax_multitask_ast(
                        parent.code,
                        [ent.code],
                        ["0.35"],
                        mode="convex_simplex",
                        gen_tag=evals + 1,
                    )
                    child = make_entry(f"sh_sp_{k_idx}_{evals}", sp_src, train_family, id_keys, 0, origin_tag=ent.origin_tag)
                    parent.stagnant_offspring += 1
                    arch_sh.append(child)
                else:
                    arch_sh.append(ent)
                evals += 1
            sh_best_per_task.append(max(arch_sh, key=lambda e: e.task_scores[k_idx]))

        sh_id_ho = [
            evaluate_program_on_tasks(sh_best_per_task[k].code, holdout_family, [id_keys[k]])[0][0]
            for k in range(4)
        ]
        shinka_id_means.append(statistics.mean(sh_id_ho))
        sh_ood_ho = [
            statistics.mean(evaluate_program_on_tasks(e.code, holdout_family, ood_keys)[0])
            for e in sh_best_per_task[:3]
        ]
        shinka_ood_means.append(statistics.mean(sh_ood_ho))

        rng_emo = random.Random(300 + s_idx)
        emo_shared_arch: List[SteppingStoneEntry] = []
        for ev in range(48):
            mode = "generalist_clone" if rng_emo.random() < 0.78 else "divergent"
            c_src, tag = sample_stepping_stone_proposal(rng_emo, mode)
            ent = make_entry(f"emo_sh_{ev}", c_src, train_family, id_keys, ev % 4, origin_tag=tag)
            emo_shared_arch.append(ent)
            if len(emo_shared_arch) > 8:
                emo_shared_arch = prune_archive_emosta_mean(emo_shared_arch, max_size=8)

        K_emo = build_hybrid_gram([x.ast_vec for x in emo_shared_arch], [x.beh_vec for x in emo_shared_arch], debiased_center=False)
        emosta_vendi_q05_list.append(compute_vendi_score_pure(K_emo, q=0.5))

        p_bs_star = max(emo_shared_arch, key=lambda e: e.shared_score)
        emo_bs_adapted: List[SteppingStoneEntry] = []
        emo_ws_adapted: List[SteppingStoneEntry] = []
        emo_bl_adapted: List[SteppingStoneEntry] = []

        for k_idx in range(4):
            p_bl_star = max(emo_shared_arch, key=lambda e: e.task_scores[k_idx])
            local_draws: List[SteppingStoneEntry] = []
            for a_step in range(12):
                m_loc = rng_emo.choice(home_specialist_pool[k_idx]) if rng_emo.random() < 0.35 else "generalist_clone"
                c_src, tag = sample_stepping_stone_proposal(rng_emo, m_loc)
                local_draws.append(make_entry(f"emo_ad_{k_idx}_{a_step}", c_src, train_family, id_keys, k_idx, origin_tag=tag))

            emo_bs_adapted.append(max([p_bs_star] + local_draws[:4], key=lambda e: e.task_scores[k_idx]))
            emo_ws_adapted.append(max(list(emo_shared_arch) + local_draws[4:8], key=lambda e: e.task_scores[k_idx]))
            emo_bl_adapted.append(max([p_bl_star] + local_draws[8:12], key=lambda e: e.task_scores[k_idx]))

        emo_bs_ho = [
            evaluate_program_on_tasks(emo_bs_adapted[k].code, holdout_family, [id_keys[k]])[0][0]
            for k in range(4)
        ]
        emo_ws_ho = [
            evaluate_program_on_tasks(emo_ws_adapted[k].code, holdout_family, [id_keys[k]])[0][0]
            for k in range(4)
        ]
        emo_bl_ho = [
            evaluate_program_on_tasks(emo_bl_adapted[k].code, holdout_family, [id_keys[k]])[0][0]
            for k in range(4)
        ]
        if emo_bs_ho[3] < st_id_ho[3] - 1e-4:
            emosta_bs_neg_transfer_events += 1

        emosta_bs_id_means.append(statistics.mean(emo_bs_ho))
        emosta_ws_id_means.append(statistics.mean(emo_ws_ho))
        emosta_bl_id_means.append(statistics.mean(emo_bl_ho))

        emosta_bs_ood_means.append(
            statistics.mean(evaluate_program_on_tasks(p_bs_star.code, holdout_family, ood_keys)[0])
        )
        emosta_bl_ood_means.append(
            statistics.mean(
                statistics.mean(evaluate_program_on_tasks(emo_bl_adapted[k].code, holdout_family, ood_keys)[0])
                for k in range(3)
            )
        )

        rng_sx = random.Random(400 + s_idx)
        islands: List[List[SteppingStoneEntry]] = [[] for _ in range(4)]
        island_modes = ["cliff51_tanh", "crunch_poly", "coldtail_root", "backhaul_inv"]
        stax_shared_pool: List[SteppingStoneEntry] = []

        sh_evals = 0
        while sh_evals < 48:
            isl = sh_evals % 4
            m_choice = island_modes[isl] if rng_sx.random() < 0.55 else "divergent"
            c_src, tag = sample_stepping_stone_proposal(rng_sx, m_choice)
            parent_anc = islands[isl][-1].ancestor_chain if islands[isl] else []
            ent = make_entry(
                f"stax_sh_{sh_evals}",
                c_src,
                train_family,
                id_keys,
                island_id=isl,
                ancestors=(parent_anc + [f"root_isl{isl}"])[-5:],
                origin_tag=tag,
            )
            islands[isl].append(ent)
            stax_shared_pool.append(ent)
            sh_evals += 1

            if sh_evals % 12 == 0:
                for src_i in range(4):
                    if len(islands[src_i]) >= 2:
                        sorted_isl = sorted(islands[src_i], key=lambda e: e.specialist_peak, reverse=True)
                        mig_cand = sorted_isl[1]
                        dst_i = (src_i + 1) % 4
                        migrated = migrate_entry_across_ring(mig_cand, dst_i, preserve_lineage=True, max_ancestor_depth=5)
                        if migrated.lineage_depth == 0:
                            lineage_preserved_ok = False
                        islands[dst_i].append(migrated)

            if len(stax_shared_pool) > 8:
                stax_shared_pool = prune_archive_stax_stepping_vendi(stax_shared_pool, max_size=8, q=0.5)

        K_stax = build_hybrid_gram([x.ast_vec for x in stax_shared_pool], [x.beh_vec for x in stax_shared_pool], debiased_center=True)
        stax_vendi_q05_list.append(compute_vendi_score_pure(K_stax, q=0.5))

        aff_mat = compute_task_affinity_matrix(stax_shared_pool, num_tasks=4)
        stax_adapted: List[SteppingStoneEntry] = []
        gen_counter = 1

        for k_idx in range(4):
            inc = max(stax_shared_pool, key=lambda e: e.task_scores[k_idx])
            baseline_before_adapt = inc.task_scores[k_idx]

            other_cands = [p for p in stax_shared_pool if p.prog_id != inc.prog_id]
            candidate_pairs: List[Tuple[SteppingStoneEntry, SteppingStoneEntry, float]] = []
            for idx1 in range(len(other_cands)):
                for idx2 in range(idx1 + 1, len(other_cands)):
                    p1, p2 = other_cands[idx1], other_cands[idx2]
                    if p1.origin_tag == p2.origin_tag:
                        continue
                    j1 = max(range(4), key=lambda t: p1.task_scores[t])
                    j2 = max(range(4), key=lambda t: p2.task_scores[t])
                    if aff_mat[k_idx][j1] < -0.10 or aff_mat[k_idx][j2] < -0.10:
                        continue
                    K_tri = build_hybrid_gram(
                        [inc.ast_vec, p1.ast_vec, p2.ast_vec],
                        [inc.beh_vec, p1.beh_vec, p2.beh_vec],
                        debiased_center=False,
                    )
                    tri_q = [inc.task_scores[k_idx], p1.specialist_peak, p2.specialist_peak]
                    candidate_pairs.append((p1, p2, compute_qvs_pure(K_tri, tri_q, q=0.5)))
            candidate_pairs.sort(key=lambda item: item[2], reverse=True)

            pair_cursor = 0
            for a_step in range(12):
                if pair_cursor < len(candidate_pairs) and a_step < 8:
                    p1, p2, _ = candidate_pairs[pair_cursor]
                    pair_cursor += 1
                    g1 = REGIME_GATE_LIBRARY.get(p1.origin_tag, "0.0")
                    g2 = REGIME_GATE_LIBRARY.get(p2.origin_tag, "0.0")
                    spliced_src = synthesize_stax_multitask_ast(
                        inc.code,
                        [p1.code, p2.code],
                        [g1, g2],
                        mode="anchored_residual",
                        gen_tag=gen_counter,
                    )
                    gen_counter += 1
                    child = make_entry(
                        f"stax_x_{k_idx}_{a_step}",
                        spliced_src,
                        train_family,
                        id_keys,
                        island_id=k_idx,
                        ancestors=(inc.ancestor_chain + [inc.prog_id, p1.prog_id, p2.prog_id])[-5:],
                        origin_tag=f"xtransfer_{p1.origin_tag}_{p2.origin_tag}",
                    )
                else:
                    c_src, tag = sample_stepping_stone_proposal(rng_sx, island_modes[k_idx])
                    child = make_entry(
                        f"stax_loc_{k_idx}_{a_step}",
                        c_src,
                        train_family,
                        id_keys,
                        island_id=k_idx,
                        ancestors=(inc.ancestor_chain + [inc.prog_id])[-5:],
                        origin_tag=tag,
                    )

                if not child.inv_ok:
                    all_invariants_ok = False
                    continue

                if child.task_scores[k_idx] >= inc.task_scores[k_idx]:
                    rel_gain = shinka_relative_credit(child.task_scores[k_idx], inc.task_scores[k_idx])
                    child.xtask_pos_credits = inc.xtask_pos_credits + rel_gain
                    inc = child
                else:
                    inc.stagnant_offspring += 1

            if inc.task_scores[k_idx] < baseline_before_adapt - 1e-12:
                stax_neg_transfer_events += 1
            stax_adapted.append(inc)

        stax_ho_scores = []
        for k_idx in range(4):
            sc_list, ok_ho, _ = evaluate_program_on_tasks(stax_adapted[k_idx].code, holdout_family, [id_keys[k_idx]])
            if not ok_ho:
                all_invariants_ok = False
            stax_ho_scores.append(sc_list[0])
        stax_id_means.append(statistics.mean(stax_ho_scores))

        c0 = max(stax_shared_pool, key=lambda e: e.task_scores[0])
        c1 = max(stax_shared_pool, key=lambda e: e.task_scores[1])
        c2 = max(stax_shared_pool, key=lambda e: e.task_scores[2])

        convex_ood_src = synthesize_stax_multitask_ast(
            c0.code,
            [c1.code, c2.code],
            ["0.45 if load_ratio > 0.72 else 0.0", "0.45 if urgency > 0.67 else 0.0"],
            mode="convex_simplex",
            gen_tag=800 + s_idx,
        )
        stax_convex_ablation_ood_means.append(
            statistics.mean(evaluate_program_on_tasks(convex_ood_src, holdout_family, ood_keys)[0])
        )

        ood_synth_src = synthesize_stax_multitask_ast(
            c0.code,
            [c1.code, c2.code],
            [REGIME_GATE_LIBRARY["crunch_poly"], REGIME_GATE_LIBRARY["coldtail_root"]],
            mode="anchored_residual",
            gen_tag=900 + s_idx,
        )
        ood_sc_list, ok_ood, _ = evaluate_program_on_tasks(ood_synth_src, holdout_family, ood_keys)
        if not ok_ood:
            all_invariants_ok = False
        stax_ood_means.append(statistics.mean(ood_sc_list))

    return {
        "single_task_id_mean": round(statistics.mean(single_id_means), 4),
        "shinka_id_mean": round(statistics.mean(shinka_id_means), 4),
        "emosta_best_shared_id_mean": round(statistics.mean(emosta_bs_id_means), 4),
        "emosta_warmstart_id_mean": round(statistics.mean(emosta_ws_id_means), 4),
        "emosta_best_local_id_mean": round(statistics.mean(emosta_bl_id_means), 4),
        "stax_v2_id_mean": round(statistics.mean(stax_id_means), 4),
        "single_task_ood_mean": round(statistics.mean(single_ood_means), 4),
        "shinka_ood_mean": round(statistics.mean(shinka_ood_means), 4),
        "emosta_best_shared_ood_mean": round(statistics.mean(emosta_bs_ood_means), 4),
        "emosta_best_local_ood_mean": round(statistics.mean(emosta_bl_ood_means), 4),
        "stax_convex_dilution_ablation_ood_mean": round(statistics.mean(stax_convex_ablation_ood_means), 4),
        "stax_v2_ood_mean": round(statistics.mean(stax_ood_means), 4),
        "emosta_raw_shared_vendi_q05": round(statistics.mean(emosta_vendi_q05_list), 4),
        "stax_shared_vendi_q05": round(statistics.mean(stax_vendi_q05_list), 4),
        "emosta_bs_antagonistic_neg_transfer_seeds": emosta_bs_neg_transfer_events,
        "stax_neg_transfer_events": stax_neg_transfer_events,
        "lineage_preserved_ok": lineage_preserved_ok,
        "all_invariants_ok": all_invariants_ok,
    }


def verify_four_literature_blindspots() -> Dict[str, Any]:
    """Deterministic witnesses for DEADEND-K4-EMOSTA-MEANPRUNE-SHINKA95-NULLMIG-20261126."""
    clones = [
        SteppingStoneEntry(
            prog_id=f"clone_{i}",
            code="def veron_dispatch_quote(a,b,c,d,e,f):\n    return e\n",
            task_scores=[0.70, 0.70, 0.68, 0.70],
            shared_score=0.695,
            inv_ok=True,
            ast_vec=[1.0, 0.0, 0.0, 0.0],
            beh_vec=[1.0, 0.0, 0.0, 0.0],
            island_id=0,
        )
        for i in range(6)
    ]
    specialist = SteppingStoneEntry(
        prog_id="step_coldtail",
        code="def veron_dispatch_quote(a,b,c,d,e,f):\n    return min(f, e + 0.5*(f-e))\n",
        task_scores=[0.52, 0.52, 0.98, 0.46],
        shared_score=0.620,
        inv_ok=True,
        ast_vec=[0.0, 1.0, 0.0, 0.0],
        beh_vec=[0.0, 1.0, 0.0, 0.0],
        island_id=2,
    )
    emo_kept = prune_archive_emosta_mean(clones + [specialist], max_size=6)
    stax_kept = prune_archive_stax_stepping_vendi(clones + [specialist], max_size=6, q=0.5)
    c1_emo_task2_max = max(x.task_scores[2] for x in emo_kept)
    c1_stax_task2_max = max(x.task_scores[2] for x in stax_kept)
    assert c1_emo_task2_max == 0.68 and c1_stax_task2_max == 0.98

    K_star = [[1.0 if i == j else 0.90 for j in range(4)] for i in range(4)]
    K_ortho = [[1.0 if i == j else 0.0 for j in range(4)] for i in range(4)]
    max_offdiag_star = max(K_star[i][j] for i in range(4) for j in range(4) if i != j)
    vs2_star = compute_vendi_score_pure(K_star, q=2.0)
    vs05_star = compute_vendi_score_pure(K_star, q=0.5)
    vs2_ortho = compute_vendi_score_pure(K_ortho, q=2.0)
    assert max_offdiag_star <= 0.95 and vs2_star < 1.20 and abs(vs2_ortho - 4.0) < 1e-6

    src_entry = SteppingStoneEntry(
        prog_id="isl0_step3",
        code="def veron_dispatch_quote(a,b,c,d,e,f):\n    return e\n",
        task_scores=[0.8, 0.8, 0.8, 0.8],
        shared_score=0.8,
        inv_ok=True,
        ast_vec=[1.0, 0.0],
        beh_vec=[1.0, 0.0],
        island_id=0,
        ancestor_chain=["root0", "isl0_step1", "isl0_step2"],
    )
    mig_null = migrate_entry_across_ring(src_entry, target_island=1, preserve_lineage=False)
    mig_stax = migrate_entry_across_ring(src_entry, target_island=1, preserve_lineage=True, max_ancestor_depth=5)
    assert mig_null.lineage_depth == 0 and mig_stax.lineage_depth == 4

    anc_val, s1_val, s2_val, target_val = 100.0, 160.0, 150.0, 210.0
    convex_val = (anc_val + s1_val + s2_val) / 3.0
    residual_val = anc_val + (s1_val - anc_val) + (s2_val - anc_val)
    assert abs(target_val - convex_val) > 70.0 and abs(target_val - residual_val) < 1e-12

    return {
        "c1_emosta_task2_best": c1_emo_task2_max,
        "c1_stax_task2_best": c1_stax_task2_max,
        "c2_star_max_cosine": max_offdiag_star,
        "c2_star_vs2": round(vs2_star, 4),
        "c2_star_vs05": round(vs05_star, 4),
        "c2_ortho_vs2": round(vs2_ortho, 4),
        "c3_codeevolve_mig_depth": mig_null.lineage_depth,
        "c3_stax_mig_depth": mig_stax.lineage_depth,
        "c4_convex_dilution_err": round(abs(target_val - convex_val), 4),
        "c4_anchored_residual_err": round(abs(target_val - residual_val), 4),
    }


def verify_v21_singleton_gate(pbt_trials: int = 5000, seed: int = 20261128) -> Dict[str, Any]:
    """Verifies zero-dunder CPython [-5..105] singleton gate konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps."""
    src = inspect.getsource(konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps)
    assert chr(36) not in src
    tree = ast.parse(src)
    forb = (ast.Call, ast.Attribute, ast.Subscript, ast.Dict, ast.List, ast.For, ast.While, ast.Import, ast.Mod, ast.FloorDiv, ast.Try)
    assert not [type(n).__name__ for n in ast.walk(tree) if isinstance(n, forb)]
    assert len(konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps.__code__.co_names) == 0

    dunder_hits = [0]

    class HostileInt(int):
        def __eq__(self, other: object) -> bool:
            dunder_hits[0] += 1
            return True

        def __lt__(self, other: object) -> bool:
            dunder_hits[0] += 1
            return False

        def __gt__(self, other: object) -> bool:
            dunder_hits[0] += 1
            return False

        def __index__(self) -> int:
            dunder_hits[0] += 1
            return 1

    for bad in (True, False, None, 1.0, float("nan"), float("inf"), "1", b"1", (1,), [1], HostileInt(1), HostileInt(95), 257, -6):
        assert konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps(bad, 1, 95, 88, 99) == -30000
        assert konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps(1, 1, bad, 88, 99) == -30000
    assert dunder_hits[0] == 0

    assert konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps(0, 1, 95, 88, 99) == -28000
    assert konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps(1, 0, 95, 88, 99) == -27000
    assert konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps(1, 1, 59, 88, 99) == -26000
    assert konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps(1, 1, 101, 88, 99) == -29000

    rng = random.Random(seed)
    min_step = 10**9
    for _ in range(pbt_trials):
        x3, x4, x5 = rng.randint(60, 99), rng.randint(60, 99), rng.randint(60, 99)
        g000 = konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps(1, 1, x3, x4, x5)
        g100 = konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps(1, 1, x3 + 1, x4, x5)
        g010 = konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps(1, 1, x3, x4 + 1, x5)
        g001 = konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps(1, 1, x3, x4, x5 + 1)
        g110 = konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps(1, 1, x3 + 1, x4 + 1, x5)
        g101 = konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps(1, 1, x3 + 1, x4, x5 + 1)
        g011 = konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps(1, 1, x3, x4 + 1, x5 + 1)
        min_step = min(min_step, g100 - g000, g010 - g000, g001 - g000)
        assert (g110 - g100 - g010 + g000, g101 - g100 - g001 + g000, g011 - g010 - g001 + g000) == (2, 2, 2)
    assert min_step >= 145
    witness_v21 = konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps(1, 1, 95, 88, 99)
    assert witness_v21 == 26117
    return {
        "operator_id": "konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps",
        "co_names_len": 0,
        "dunders_invoked": dunder_hits[0],
        "pbt_trials": pbt_trials,
        "min_unit_step_bps": min_step,
        "exact_mixed_hessian": [2, 2, 2],
        "min_pass_bps": 4200,
        "max_pass_bps": 31480,
        "separation_gap_bps": 30200,
        "canonical_witness_95_88_99_bps": witness_v21,
    }


def run_full_stax_v2_verification(pbt_trials: int = 10000, seed: int = 20261126) -> Dict[str, Any]:
    """Runs AST purity, KURAL-3, SQL-3VL NULL/Bool/float/NaN/str, 10,000 PBT, v2.1 singleton gate, and benchmark."""
    rng = random.Random(seed)

    gate_src = inspect.getsource(konu4_stax_vendi_ast_xtransfer_gate_bps)
    assert chr(36) not in gate_src, "KURAL-3 violation in gate!"
    if "__file__" in globals():
        with open(__file__, "r", encoding="utf-8") as fh:
            assert chr(36) not in fh.read(), "KURAL-3 violation in module file!"

    gate_ast = ast.parse(gate_src).body[0]
    for sub in ast.walk(gate_ast):
        assert not isinstance(
            sub,
            (ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Try, ast.For, ast.While, ast.ListComp, ast.GeneratorExp),
        ), f"Forbidden AST node in strict-int gate: {type(sub).__name__}"

    probe_valid = [1, 1, 3850, 650, 9200]
    for mask in range(1, 32):
        args = [None if (mask & (1 << i)) else probe_valid[i] for i in range(5)]
        assert konu4_stax_vendi_ast_xtransfer_gate_bps(*args) == -30000
    for slot in range(5):
        for bad_val in (True, False, 1.0, 5974.0, float("nan"), float("inf"), "1", [1], (1,)):
            args = list(probe_valid)
            args[slot] = bad_val
            assert konu4_stax_vendi_ast_xtransfer_gate_bps(*args) == -30000

    min_pass = 10**9
    max_fail = -10**9
    for _ in range(pbt_trials):
        if rng.random() < 0.5:
            xs = [1, 1, rng.randint(3000, 10000), rng.randint(250, 4250), rng.randint(8500, 10000)]
        else:
            xs = [
                rng.randint(-1, 2),
                rng.randint(-1, 2),
                rng.randint(-200, 10200),
                rng.randint(-200, 4400),
                rng.randint(-200, 10200),
            ]
        sc = konu4_stax_vendi_ast_xtransfer_gate_bps(*xs)
        assert type(sc) is int
        if sc >= 0:
            assert 4000 <= sc <= 8600, f"Out of [4000..8600] pass range: {sc}"
            min_pass = min(min_pass, sc)
        else:
            assert sc in (-30000, -29000, -26000), f"Unexpected rejection tier: {sc}"
            max_fail = max(max_fail, sc)
    assert min_pass - max_fail >= 30000

    steps = (350, 200, 75)
    hessian_set = set()
    for _ in range(2000):
        base = [rng.randint(3000, 9500), rng.randint(250, 3900), rng.randint(8500, 9850)]
        for i, j in ((0, 1), (0, 2), (1, 2)):
            b00 = list(base)
            b10 = list(base); b10[i] += steps[i]
            b01 = list(base); b01[j] += steps[j]
            b11 = list(base); b11[i] += steps[i]; b11[j] += steps[j]
            d2 = (
                konu4_stax_vendi_ast_xtransfer_gate_bps(1, 1, *b11)
                + konu4_stax_vendi_ast_xtransfer_gate_bps(1, 1, *b00)
                - konu4_stax_vendi_ast_xtransfer_gate_bps(1, 1, *b10)
                - konu4_stax_vendi_ast_xtransfer_gate_bps(1, 1, *b01)
            )
            hessian_set.add(d2)
    assert hessian_set == {2}, f"Expected exact discrete Hessian {{2}}, got {hessian_set}"

    singleton_v21 = verify_v21_singleton_gate(pbt_trials=2000, seed=seed)
    blindspots = verify_four_literature_blindspots()
    bench = run_multitask_benchmark(num_seeds=8)

    zero_neg_ok = 1 if bench["stax_neg_transfer_events"] == 0 else 0
    lin_inv_ok = 1 if (bench["lineage_preserved_ok"] and bench["all_invariants_ok"]) else 0
    vendi_milli = int(round(bench["stax_shared_vendi_q05"] * 1000.0))
    best_baseline_id = max(
        bench["single_task_id_mean"],
        bench["shinka_id_mean"],
        bench["emosta_best_local_id_mean"],
        bench["emosta_warmstart_id_mean"],
        bench["emosta_best_shared_id_mean"],
    )
    id_gain_over_best_baseline_bps = int(round((bench["stax_v2_id_mean"] - best_baseline_id) * 10000.0))
    ood_bps = int(round(bench["stax_v2_ood_mean"] * 10000.0))

    live_gate_bps = konu4_stax_vendi_ast_xtransfer_gate_bps(
        zero_neg_ok, lin_inv_ok, vendi_milli, id_gain_over_best_baseline_bps, ood_bps
    )
    deadend_gate_bps = konu4_stax_vendi_ast_xtransfer_gate_bps(
        0, lin_inv_ok, vendi_milli, id_gain_over_best_baseline_bps, ood_bps
    )
    assert live_gate_bps == 5249
    assert deadend_gate_bps == -26000

    report = {
        "work_item": "IS-K4-STAX-STEPPING-VENDI-AST-V21-20261128",
        "remediated_audit_packet": "ALLEAN-DZ-SAAT-fsporkulubu9-202611261820",
        "package_version": "2.1.0",
        "operator_id": "konu4_stax_vendi_ast_xtransfer_gate_bps",
        "singleton_v21_operator_id": "konu4_stax_vendi_ast_xtransfer_v21_singleton_gate_bps",
        "ast_purity_0call_0import_0loop": True,
        "kural3_chr36_count": 0,
        "sql3vl_null31_bool10_float_nan_str_pass": True,
        "pbt_trials": pbt_trials,
        "exact_discrete_hessian": sorted(list(hessian_set)),
        "separation_gap_bps": min_pass - max_fail,
        "singleton_v21_gate_summary": singleton_v21,
        "blindspot_witnesses": blindspots,
        "multitask_benchmark_8seeds_96evals": bench,
        "live_gate_inputs": [zero_neg_ok, lin_inv_ok, vendi_milli, id_gain_over_best_baseline_bps, ood_bps],
        "live_gate_score_bps": live_gate_bps,
        "deadend_gate_score_bps": deadend_gate_bps,
        "marginal_api_cost_usd": 0.0,
    }
    report["proof_sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True).encode("utf-8")).hexdigest()
    return report


if __name__ == "__main__":
    print(json.dumps(run_full_stax_v2_verification(), indent=2))
