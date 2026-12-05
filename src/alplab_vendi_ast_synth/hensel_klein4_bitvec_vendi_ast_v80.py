# SPDX-License-Identifier: MIT
"""Hensel-Klein4 + Nilpotent-Stem Bitvector AST Canonicalizer & Vendi Sybil Guard (v8.0).

Unifies COI=0 mathematical audit findings from IS-BLG-97E84046
(google-deepmind/formal-conjectures PR #8953: TorsionInvolution & TwoPrimaryTorsion)
with KONU-4 e-graph / AST canonicalization and Vendi diversity optimization:
- Friedman & Dieng (2023), The Vendi Score: https://arxiv.org/abs/2210.02410
- Pasarkar & Dieng (2023), Cousins of the Vendi Score (VS_q): https://arxiv.org/abs/2310.12952
- Nguyen & Dieng (2024), Quality-Weighted Vendi Scores (qVS): https://arxiv.org/abs/2405.02449
- Nguyen, Singla et al. (2026), CreativeDC: https://arxiv.org/abs/2512.23601
- Pelleriti et al. (2026), EvoTrace cyclic duplicate code: https://arxiv.org/abs/2605.20086
- Arbore, Cheung & Willsey (2026), Equality Saturation as Abstract Interpretation:
  https://arxiv.org/abs/2612.00698

All currency references use USD only (zero ASCII-36 symbols).
"""

from __future__ import annotations

import ast
import dataclasses
import math
import random
from typing import Callable, Dict, List, Optional, Sequence, Set, Tuple

MODULE_VERSION_V80 = "8.0.0"
PACKAGE_CODE_V80 = "KOTA-K4-fsporkulub-202612051520"
WORK_ITEM_V80 = "IS-BLG-97E84046"


def hensel_klein4_vendi_gate_bps(
    soundness_bps: int,
    sybil_collapse_bps: int,
    vendi_vs1_bps: int,
    nilpotent_stem_guard_bps: int,
    open_pr_count: int,
) -> int:
    """Pure-AST fail-closed integer gate in [0, 10000] bps with co_names == ()."""
    if (
        soundness_bps is True
        or soundness_bps is False
        or sybil_collapse_bps is True
        or sybil_collapse_bps is False
        or vendi_vs1_bps is True
        or vendi_vs1_bps is False
        or nilpotent_stem_guard_bps is True
        or nilpotent_stem_guard_bps is False
        or open_pr_count is True
        or open_pr_count is False
    ):
        return -35000
    zero = 0
    if (
        soundness_bps != soundness_bps
        or not ((soundness_bps - soundness_bps) is zero)
        or soundness_bps < 0
        or soundness_bps > 10000
        or sybil_collapse_bps != sybil_collapse_bps
        or not ((sybil_collapse_bps - sybil_collapse_bps) is zero)
        or sybil_collapse_bps < 0
        or sybil_collapse_bps > 10000
        or vendi_vs1_bps != vendi_vs1_bps
        or not ((vendi_vs1_bps - vendi_vs1_bps) is zero)
        or vendi_vs1_bps < 0
        or vendi_vs1_bps > 10000
        or nilpotent_stem_guard_bps != nilpotent_stem_guard_bps
        or not ((nilpotent_stem_guard_bps - nilpotent_stem_guard_bps) is zero)
        or nilpotent_stem_guard_bps < 0
        or nilpotent_stem_guard_bps > 10000
        or open_pr_count != open_pr_count
        or not ((open_pr_count - open_pr_count) is zero)
        or open_pr_count < 0
        or open_pr_count > 10000
    ):
        return -31000
    if (
        open_pr_count > 0
        or soundness_bps < 10000
        or nilpotent_stem_guard_bps < 10000
    ):
        return 0
    return (
        35 * soundness_bps
        + 30 * vendi_vs1_bps
        + 20 * sybil_collapse_bps
        + 15 * nilpotent_stem_guard_bps
    ) // 100


GATE_SOURCE_V80 = (
    "def hensel_klein4_vendi_gate_bps(\n"
    "    soundness_bps: int,\n"
    "    sybil_collapse_bps: int,\n"
    "    vendi_vs1_bps: int,\n"
    "    nilpotent_stem_guard_bps: int,\n"
    "    open_pr_count: int,\n"
    ") -> int:\n"
    "    if (\n"
    "        soundness_bps is True\n"
    "        or soundness_bps is False\n"
    "        or sybil_collapse_bps is True\n"
    "        or sybil_collapse_bps is False\n"
    "        or vendi_vs1_bps is True\n"
    "        or vendi_vs1_bps is False\n"
    "        or nilpotent_stem_guard_bps is True\n"
    "        or nilpotent_stem_guard_bps is False\n"
    "        or open_pr_count is True\n"
    "        or open_pr_count is False\n"
    "    ):\n"
    "        return -35000\n"
    "    zero = 0\n"
    "    if (\n"
    "        soundness_bps != soundness_bps\n"
    "        or not ((soundness_bps - soundness_bps) is zero)\n"
    "        or soundness_bps < 0\n"
    "        or soundness_bps > 10000\n"
    "        or sybil_collapse_bps != sybil_collapse_bps\n"
    "        or not ((sybil_collapse_bps - sybil_collapse_bps) is zero)\n"
    "        or sybil_collapse_bps < 0\n"
    "        or sybil_collapse_bps > 10000\n"
    "        or vendi_vs1_bps != vendi_vs1_bps\n"
    "        or not ((vendi_vs1_bps - vendi_vs1_bps) is zero)\n"
    "        or vendi_vs1_bps < 0\n"
    "        or vendi_vs1_bps > 10000\n"
    "        or nilpotent_stem_guard_bps != nilpotent_stem_guard_bps\n"
    "        or not ((nilpotent_stem_guard_bps - nilpotent_stem_guard_bps) is zero)\n"
    "        or nilpotent_stem_guard_bps < 0\n"
    "        or nilpotent_stem_guard_bps > 10000\n"
    "        or open_pr_count != open_pr_count\n"
    "        or not ((open_pr_count - open_pr_count) is zero)\n"
    "        or open_pr_count < 0\n"
    "        or open_pr_count > 10000\n"
    "    ):\n"
    "        return -31000\n"
    "    if (\n"
    "        open_pr_count > 0\n"
    "        or soundness_bps < 10000\n"
    "        or nilpotent_stem_guard_bps < 10000\n"
    "    ):\n"
    "        return 0\n"
    "    return (\n"
    "        35 * soundness_bps\n"
    "        + 30 * vendi_vs1_bps\n"
    "        + 20 * sybil_collapse_bps\n"
    "        + 15 * nilpotent_stem_guard_bps\n"
    "    ) // 100\n"
)


def verify_pure_ast_gate_v80() -> Dict[str, object]:
    """Audits Pure-AST zero-global/zero-call/zero-dunder properties and chr(36) == 0."""
    co_names = hensel_klein4_vendi_gate_bps.__code__.co_names
    tree = ast.parse(GATE_SOURCE_V80)
    forbidden_nodes = (
        ast.Import,
        ast.ImportFrom,
        ast.Global,
        ast.Nonlocal,
        ast.Attribute,
        ast.Call,
        ast.Subscript,
        ast.Try,
    )
    has_forbidden = any(isinstance(n, forbidden_nodes) for n in ast.walk(tree))
    has_dunder = "__" in GATE_SOURCE_V80
    chr36_count = GATE_SOURCE_V80.count(chr(36))
    return {
        "co_names_empty": co_names == (),
        "co_names": co_names,
        "has_forbidden_ast_nodes": has_forbidden,
        "has_dunder_names": has_dunder,
        "chr36_count": chr36_count,
        "pure_ast_valid": (
            co_names == ()
            and not has_forbidden
            and not has_dunder
            and chr36_count == 0
        ),
    }


def _reference_gate_oracle_v80(snd: object, syb: object, vnd: object, nilp: object, pr: object) -> int:
    params = (snd, syb, vnd, nilp, pr)
    if any(type(p) is bool for p in params):
        return -35000
    for p in params:
        if type(p) is not int:
            return -31000
        if p < 0 or p > 10000:
            return -31000
    assert isinstance(snd, int) and isinstance(syb, int) and isinstance(vnd, int)
    assert isinstance(nilp, int) and isinstance(pr, int)
    if pr > 0 or snd < 10000 or nilp < 10000:
        return 0
    return (35 * snd + 30 * vnd + 20 * syb + 15 * nilp) // 100


def run_50k_gate_fuzz_v80(seed: int = 20261205) -> Dict[str, object]:
    """Runs 50,000 deterministic adversarial, boundary, and monotonicity gate checks."""
    rng = random.Random(seed)
    boundary_atoms: Tuple[object, ...] = (
        True,
        False,
        float("nan"),
        float("inf"),
        float("-inf"),
        -0.0,
        0.0,
        0.5,
        9999.999999,
        10000.0,
        1 + 0j,
        -(10**40),
        -35000,
        -31000,
        -1,
        0,
        1,
        5000,
        9999,
        10000,
        10001,
        10**40,
    )
    mismatches = 0
    regime_counts: Dict[str, int] = {"bool_reject": 0, "type_or_range_reject": 0, "fail_closed_zero": 0, "active": 0}
    total_cases = 0

    for _ in range(10000):
        vec = [rng.choice(boundary_atoms) for _ in range(5)]
        got = hensel_klein4_vendi_gate_bps(*vec)  # type: ignore[arg-type]
        exp = _reference_gate_oracle_v80(*vec)
        if type(got) is not int or got != exp:
            mismatches += 1
        if got == -35000:
            regime_counts["bool_reject"] += 1
        elif got == -31000:
            regime_counts["type_or_range_reject"] += 1
        elif got == 0:
            regime_counts["fail_closed_zero"] += 1
        else:
            regime_counts["active"] += 1
        total_cases += 1

    for _ in range(20000):
        snd = rng.choice((0, 1, 9999, 10000, rng.randint(0, 10000)))
        syb = rng.choice((0, 1, 5000, 9999, 10000, rng.randint(0, 10000)))
        vnd = rng.choice((0, 1, 5000, 9999, 10000, rng.randint(0, 10000)))
        nilp = rng.choice((0, 1, 9999, 10000, rng.randint(0, 10000)))
        pr = rng.choice((0, 0, 0, 1, 2, 10000, rng.randint(0, 10000)))
        got = hensel_klein4_vendi_gate_bps(snd, syb, vnd, nilp, pr)
        exp = _reference_gate_oracle_v80(snd, syb, vnd, nilp, pr)
        if type(got) is not int or got != exp or not (0 <= got <= 10000):
            mismatches += 1
        if got == 0:
            regime_counts["fail_closed_zero"] += 1
        else:
            regime_counts["active"] += 1
        total_cases += 1

    mono_violations = 0
    for _ in range(10000):
        syb1 = rng.randint(0, 10000)
        syb2 = rng.randint(syb1, 10000)
        vnd1 = rng.randint(0, 10000)
        vnd2 = rng.randint(vnd1, 10000)
        low = hensel_klein4_vendi_gate_bps(10000, syb1, vnd1, 10000, 0)
        high = hensel_klein4_vendi_gate_bps(10000, syb2, vnd2, 10000, 0)
        if not (5000 <= low <= high <= 10000):
            mono_violations += 1
        if low != _reference_gate_oracle_v80(10000, syb1, vnd1, 10000, 0):
            mismatches += 1
        if high != _reference_gate_oracle_v80(10000, syb2, vnd2, 10000, 0):
            mismatches += 1
        regime_counts["active"] += 2
        total_cases += 2

    return {
        "total_cases": total_cases,
        "mismatches": mismatches,
        "monotonicity_violations": mono_violations,
        "regime_counts": regime_counts,
    }


# ---------------------------------------------------------------------------
# Exact Clean-Room Hensel Multiplicative-Involution Sequences (OEIS Candidates)
# ---------------------------------------------------------------------------

def closed_form_s_mult_v80(m: int) -> int:
    """Closed form for #{(x, k) : x in [0, 2^m), k in [1, 2^m) odd, ((x^k)^k) mod 2^m == x}."""
    if m < 1:
        raise ValueError("m must be >= 1")
    if m <= 5:
        return (1 << (2 * m - 2)) + (1 << m) - 1
    return (4 * m - 11) * (1 << m) - 1


def closed_form_u_odd_inv_v80(m: int) -> int:
    """Closed form for #{(x, k) : x in [1, 2^m) odd, k in [1, 2^m) odd, ((x^k)^k) mod 2^m == x}."""
    if m < 1:
        raise ValueError("m must be >= 1")
    if m <= 5:
        return 1 << (2 * m - 2)
    return (m - 3) * (1 << (m + 2))


def brute_count_s_mult_and_u_odd_v80(m: int) -> Tuple[int, int]:
    """Exact O(2^m) modular exponent-residue census using Carmichael + Hensel structure."""
    if m < 1:
        raise ValueError("m must be >= 1")
    mod_n = 1 << m
    odd_ks = list(range(1, mod_n, 2))
    if m <= 8:
        s_mult = 0
        u_odd = 0
        for k in odd_ks:
            kk = k * k
            for x in range(mod_n):
                if pow(x, kk, mod_n) == x:
                    s_mult += 1
                    if x & 1:
                        u_odd += 1
        return s_mult, u_odd

    lam = 1 << (m - 2)
    odd_k_mod_lam: Dict[int, int] = {}
    for k in odd_ks:
        r = (k * k - 1) % lam
        odd_k_mod_lam[r] = odd_k_mod_lam.get(r, 0) + 1

    unit_order_counts: Dict[int, int] = {}
    for j in range(m - 1):
        ord_val = 1 << j
        cnt_units = 2 * (1 if j == 0 else (1 << (j - 1)))
        unit_order_counts[ord_val] = cnt_units

    u_odd = 0
    for ord_val, cnt_x in unit_order_counts.items():
        good_k = sum(cnt_k for r, cnt_k in odd_k_mod_lam.items() if r % ord_val == 0)
        u_odd += cnt_x * good_k

    even_fixed = len(odd_ks) + ((1 << (m - 1)) - 1)
    return u_odd + even_fixed, u_odd


def compute_hensel_involutive_sequences_v80(max_m: int = 12) -> Dict[str, object]:
    """Verifies exact brute-force vs closed-form parity for S_mult(1..max_m) and U_odd_inv(1..max_m)."""
    s_terms: List[int] = []
    u_terms: List[int] = []
    exact_mismatches = 0
    for m in range(1, max_m + 1):
        s_cf = closed_form_s_mult_v80(m)
        u_cf = closed_form_u_odd_inv_v80(m)
        s_br, u_br = brute_count_s_mult_and_u_odd_v80(m)
        if s_cf != s_br or u_cf != u_br:
            exact_mismatches += 1
        s_terms.append(s_br)
        u_terms.append(u_br)
    pr8953_exponent_ratios = {
        m: ((1 << (m + 1)), (1 << (m - 2)), (1 << (m + 1)) // (1 << (m - 2)))
        for m in range(3, 9)
    }
    return {
        "max_m": max_m,
        "s_mult_terms": tuple(s_terms),
        "u_odd_inv_terms": tuple(u_terms),
        "exact_mismatches": exact_mismatches,
        "pr8953_cycle_order_gap_8x": pr8953_exponent_ratios,
    }


# ---------------------------------------------------------------------------
# 32-Candidate Evolutionary Bitvector AST Pool & Canonicalizer Benchmark
# ---------------------------------------------------------------------------

def _wrap_neutral(expr: str) -> str:
    mutated = expr.replace("x", "(x + 0)", 1)
    return f"(((({mutated}) * 1) + 0) if True else (x & 31))"


def _wrap_klein4(expr: str, k: int) -> str:
    if k not in (127, 129, 255) or (k * k) % 256 != 1:
        raise ValueError("k must be a non-identity Klein-4 unit mod 256")
    return f"(({k} * (({k} * ({expr})) & 255)) & 255)"


def _wrap_hensel8(expr: str, k: int = 3, steps: int = 8, mask: int = 31) -> str:
    if steps != 8 or mask != 31 or pow(k, steps, mask + 1) != 1:
        raise ValueError("Invalid 8-step Hensel chain parameters")
    cur = f"({expr})"
    for _ in range(steps):
        cur = f"(({k} * {cur}) & {mask})"
    return cur


@dataclasses.dataclass(frozen=True)
class BitvecAstCandidateV80:
    cid: str
    family: str
    clone_kind: str
    is_unsound_trap: bool
    expr_src: str


def build_32_bitvec_candidate_pool_v80() -> Tuple[BitvecAstCandidateV80, ...]:
    """Constructs 32 candidates: 8 distinct families + 23 algebraic Sybil clones + 1 trap."""
    roots: Tuple[Tuple[str, str], ...] = (
        ("F0_xorshift", "((((x & 63) ^ ((x & 63) >> 2)) * 13) & 31)"),
        ("F1_popcount", "((x & 1) + ((x >> 1) & 1) + ((x >> 2) & 1) + ((x >> 3) & 1) + ((x >> 4) & 1))"),
        ("F2_affine_k4", "(((11 * x) + 7) & 31)"),
        ("F3_chebyshev", "(((4 * x * x * x) - (3 * x)) & 31)"),
        ("F4_gray", "((x & 15) ^ ((x & 15) >> 1))"),
        ("F5_dyadic_sum", "((x & 3) + ((x >> 2) & 3) + ((x >> 4) & 3))"),
        ("F6_modpow_nilp", "pow(x + 5, 5, 32)"),
        ("F7_branch", "(((x ^ 9) & 31) if ((x & 1) == 0) else pow(x + 2, 4, 16))"),
    )
    specs: List[Tuple[str, str, bool, str]] = []
    for fam, src in roots:
        specs.append((fam, "root", False, src))
    for fam, src in roots:
        specs.append((fam, "neutral_redex", False, _wrap_neutral(src)))

    u127 = f"({_wrap_klein4('x', 127)} & 15)"
    u129 = f"({_wrap_klein4('x', 129)} & 15)"
    u255 = f"({_wrap_klein4('x', 255)} & 15)"
    uh8 = f"({_wrap_hensel8('x')} & 15)"
    specs.append(("F4_gray", "klein4_127", False, _wrap_klein4(f"({u127} ^ ({u127} >> 1))", 127)))
    specs.append(("F4_gray", "klein4_129", False, _wrap_klein4(f"({u129} ^ ({u129} >> 1))", 129)))
    specs.append(("F4_gray", "klein4_255", False, _wrap_klein4(f"({u255} ^ ({u255} >> 1))", 255)))
    specs.append(("F4_gray", "hensel8", False, _wrap_hensel8(f"({uh8} ^ ({uh8} >> 1))")))
    specs.append(("F4_gray", "klein4_hensel8", False, _wrap_hensel8(f"({u127} ^ ({u127} >> 1))")))

    specs.append(("F6_modpow_nilp", "nilpotent_q1", False, "pow(x + 5, 13, 32)"))
    specs.append(("F6_modpow_nilp", "nilpotent_q2", False, "pow(x + 5, 21, 32)"))
    specs.append(("F6_modpow_nilp", "nilpotent_q3", False, "pow(x + 5, 29, 32)"))
    specs.append(("F6_modpow_nilp", "klein4_nilp_127", False, _wrap_klein4("pow(x + 5, 37, 32)", 127)))
    specs.append(
        (
            "F6_modpow_nilp",
            "klein4_nilp_129",
            False,
            _wrap_klein4(f"pow({_wrap_klein4('x', 129)} + 5, 45, 32)", 129),
        )
    )
    specs.append(
        (
            "F6_modpow_nilp",
            "hensel8_nilp",
            False,
            _wrap_hensel8(f"pow({_wrap_hensel8('x + 5')}, 53, 32)"),
        )
    )

    specs.append(("F0_xorshift", "hensel8", False, _wrap_hensel8(roots[0][1])))
    specs.append(("F4_gray", "klein4_127_outer", False, _wrap_klein4(roots[4][1], 127)))
    specs.append(
        (
            "F7_branch",
            "nilpotent_m4_q1",
            False,
            "(((x ^ 9) & 31) if ((x & 1) == 0) else pow(x + 2, 8, 16))",
        )
    )
    specs.append(
        (
            "F7_branch",
            "nilpotent_m4_q2",
            False,
            "(((x ^ 9) & 31) if ((x & 1) == 0) else pow(x + 2, 12, 16))",
        )
    )
    specs.append(("TRAP_unsound", "trap_unsound_even_base", True, "pow(pow(x, 3, 8), 3, 8)"))

    return tuple(
        BitvecAstCandidateV80(
            cid=f"C{idx:02d}",
            family=fam,
            clone_kind=kind,
            is_unsound_trap=trap,
            expr_src=src,
        )
        for idx, (fam, kind, trap, src) in enumerate(specs)
    )


def _int_const(node: ast.AST) -> Optional[int]:
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return node.value
    return None


def _pow2_exp(n: int) -> Optional[int]:
    if n >= 2 and (n & (n - 1)) == 0:
        return n.bit_length() - 1
    return None


def carmichael_lambda_two_pow_v80(m: int) -> int:
    if m <= 0:
        raise ValueError("m must be >= 1")
    if m == 1:
        return 1
    if m == 2:
        return 2
    return 1 << (m - 2)


def _known_nonneg_upper_bound(node: ast.expr) -> Optional[int]:
    c = _int_const(node)
    if c is not None and c >= 0:
        return c
    if isinstance(node, ast.BinOp):
        if isinstance(node.op, ast.BitAnd):
            m = _int_const(node.right)
            if m is not None and m >= 0:
                return m
        if isinstance(node.op, ast.RShift):
            s = _int_const(node.right)
            ub_l = _known_nonneg_upper_bound(node.left)
            if s is not None and s >= 0 and ub_l is not None:
                return ub_l >> s
        if isinstance(node.op, ast.BitXor):
            ub_l = _known_nonneg_upper_bound(node.left)
            ub_r = _known_nonneg_upper_bound(node.right)
            if ub_l is not None and ub_r is not None:
                mx = max(ub_l, ub_r)
                return (1 << mx.bit_length()) - 1 if mx > 0 else 0
        if isinstance(node.op, ast.Add):
            ub_l = _known_nonneg_upper_bound(node.left)
            ub_r = _known_nonneg_upper_bound(node.right)
            if ub_l is not None and ub_r is not None:
                return ub_l + ub_r
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "pow":
        if len(node.args) == 3:
            k = _int_const(node.args[1])
            mod_v = _int_const(node.args[2])
            if k is not None and k >= 0 and mod_v is not None and mod_v >= 2:
                return mod_v - 1
    if isinstance(node, ast.IfExp):
        ub_b = _known_nonneg_upper_bound(node.body)
        ub_o = _known_nonneg_upper_bound(node.orelse)
        if ub_b is not None and ub_o is not None:
            return max(ub_b, ub_o)
    return None


def _simplify_neutral_once(node: ast.expr) -> ast.expr:
    if isinstance(node, ast.BinOp):
        left = _simplify_neutral_once(node.left)
        right = _simplify_neutral_once(node.right)
        lc, rc = _int_const(left), _int_const(right)
        if isinstance(node.op, ast.Add):
            if rc == 0:
                return left
            if lc == 0:
                return right
        elif isinstance(node.op, ast.Sub) and rc == 0:
            return left
        elif isinstance(node.op, ast.Mult):
            if rc == 1:
                return left
            if lc == 1:
                return right
        elif isinstance(node.op, (ast.BitXor, ast.BitOr)):
            if rc == 0:
                return left
            if lc == 0:
                return right
        elif isinstance(node.op, (ast.RShift, ast.LShift)) and rc == 0:
            return left
        return ast.BinOp(left=left, op=node.op, right=right)
    if isinstance(node, ast.IfExp):
        test = _simplify_neutral_once(node.test)
        body = _simplify_neutral_once(node.body)
        orelse = _simplify_neutral_once(node.orelse)
        if isinstance(test, ast.Constant) and type(test.value) is bool:
            return body if test.value else orelse
        return ast.IfExp(test=test, body=body, orelse=orelse)
    if isinstance(node, ast.Call):
        func = _simplify_neutral_once(node.func)
        args = [_simplify_neutral_once(a) for a in node.args]
        return ast.Call(func=func, args=args, keywords=node.keywords)
    if isinstance(node, ast.Compare):
        left = _simplify_neutral_once(node.left)
        comps = [_simplify_neutral_once(c) for c in node.comparators]
        return ast.Compare(left=left, ops=node.ops, comparators=comps)
    return node


def _normalize_ring_mod_two_pow(node: ast.expr, m_bits: int) -> ast.expr:
    """Canonicalizes (+, -, *) ring expressions under Z -> Z / 2^m Z homomorphism.

    1. Strips redundant inner (& (2^b - 1)) masks with b >= m_bits.
    2. Folds nested scalar multipliers c1 * (c2 * u) -> ((c1 * c2) % 2^m) * u,
       automatically collapsing both Klein-4 involutions (k^2 == 1 mod 2^m) and
       arbitrary lambda(2^m)-step Hensel odd-unit chains (k^lambda == 1 mod 2^m).
    """
    mod_n = 1 << m_bits
    if isinstance(node, ast.BinOp):
        if isinstance(node.op, ast.BitAnd):
            mask = _int_const(node.right)
            if mask is not None and mask >= 0:
                b = _pow2_exp(mask + 1)
                if b is not None and b >= m_bits:
                    return _normalize_ring_mod_two_pow(node.left, m_bits)
            return node
        if isinstance(node.op, (ast.Add, ast.Sub)):
            left = _normalize_ring_mod_two_pow(node.left, m_bits)
            right = _normalize_ring_mod_two_pow(node.right, m_bits)
            return _simplify_neutral_once(ast.BinOp(left=left, op=node.op, right=right))
        if isinstance(node.op, ast.Mult):
            left = _normalize_ring_mod_two_pow(node.left, m_bits)
            right = _normalize_ring_mod_two_pow(node.right, m_bits)
            c1 = _int_const(left)
            if c1 is not None:
                c1_mod = c1 % mod_n
                if isinstance(right, ast.BinOp) and isinstance(right.op, ast.Mult):
                    c2 = _int_const(right.left)
                    if c2 is not None:
                        c_prod = (c1_mod * (c2 % mod_n)) % mod_n
                        if c_prod == 0:
                            return ast.Constant(value=0)
                        if c_prod == 1:
                            return right.right
                        return ast.BinOp(
                            left=ast.Constant(value=c_prod),
                            op=ast.Mult(),
                            right=right.right,
                        )
                if c1_mod == 0:
                    return ast.Constant(value=0)
                if c1_mod == 1:
                    return right
                if c1_mod != c1:
                    return ast.BinOp(left=ast.Constant(value=c1_mod), op=ast.Mult(), right=right)
            return _simplify_neutral_once(ast.BinOp(left=left, op=ast.Mult(), right=right))
    return node


def _simplify_hensel_klein4_once(node: ast.expr, unsound_naive_euler: bool = False) -> ast.expr:
    node = _simplify_neutral_once(node)
    if isinstance(node, ast.BinOp):
        left = _simplify_hensel_klein4_once(node.left, unsound_naive_euler)
        right = _simplify_hensel_klein4_once(node.right, unsound_naive_euler)
        node = ast.BinOp(left=left, op=node.op, right=right)
        if isinstance(node.op, ast.BitAnd):
            mask = _int_const(node.right)
            if mask is not None and mask >= 0:
                # Nested mask meet (e & m1) & mask -> e & (m1 & mask)
                if isinstance(node.left, ast.BinOp) and isinstance(node.left.op, ast.BitAnd):
                    m1 = _int_const(node.left.right)
                    if m1 is not None and m1 >= 0:
                        return ast.BinOp(
                            left=node.left.left,
                            op=ast.BitAnd(),
                            right=ast.Constant(value=m1 & mask),
                        )
                m_bits = _pow2_exp(mask + 1)
                if m_bits is not None and m_bits >= 1:
                    norm_left = _normalize_ring_mod_two_pow(node.left, m_bits)
                    if ast.dump(norm_left) != ast.dump(node.left):
                        node = ast.BinOp(
                            left=norm_left,
                            op=ast.BitAnd(),
                            right=ast.Constant(value=mask),
                        )
                ub = _known_nonneg_upper_bound(node.left)
                if ub is not None and ub <= mask:
                    return node.left
        return node

    if isinstance(node, ast.IfExp):
        return ast.IfExp(
            test=_simplify_hensel_klein4_once(node.test, unsound_naive_euler),
            body=_simplify_hensel_klein4_once(node.body, unsound_naive_euler),
            orelse=_simplify_hensel_klein4_once(node.orelse, unsound_naive_euler),
        )

    if isinstance(node, ast.Compare):
        return ast.Compare(
            left=_simplify_hensel_klein4_once(node.left, unsound_naive_euler),
            ops=node.ops,
            comparators=[_simplify_hensel_klein4_once(c, unsound_naive_euler) for c in node.comparators],
        )

    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "pow":
        args = [_simplify_hensel_klein4_once(a, unsound_naive_euler) for a in node.args]
        if len(args) == 3:
            base, exp_node, mod_node = args
            exp_v = _int_const(exp_node)
            mod_v = _int_const(mod_node)
            if exp_v is not None and exp_v >= 1 and mod_v is not None and mod_v >= 2:
                if (
                    isinstance(base, ast.Call)
                    and isinstance(base.func, ast.Name)
                    and base.func.id == "pow"
                    and len(base.args) == 3
                ):
                    in_exp = _int_const(base.args[1])
                    in_mod = _int_const(base.args[2])
                    if in_exp is not None and in_exp >= 1 and in_mod == mod_v:
                        base = base.args[0]
                        exp_v = in_exp * exp_v
                m_bits = _pow2_exp(mod_v)
                if m_bits is not None and m_bits >= 1:
                    base = _normalize_ring_mod_two_pow(base, m_bits)
                    lam = carmichael_lambda_two_pow_v80(m_bits)
                    if unsound_naive_euler:
                        e_red = exp_v % lam
                        if e_red == 0:
                            e_red = lam
                        if e_red == 1:
                            return ast.BinOp(
                                left=base,
                                op=ast.BitAnd(),
                                right=ast.Constant(value=mod_v - 1),
                            )
                        exp_v = e_red
                    elif exp_v >= m_bits:
                        # Sound Nilpotent-Stem + Carmichael Cycle reduction: NEVER drops below m_bits!
                        exp_v = m_bits + ((exp_v - m_bits) % lam)
                return ast.Call(
                    func=ast.Name(id="pow", ctx=ast.Load()),
                    args=[base, ast.Constant(value=exp_v), ast.Constant(value=mod_v)],
                    keywords=[],
                )
        return ast.Call(func=node.func, args=args, keywords=node.keywords)

    return node


def canonicalize_expr_neutral_v80(expr_src: str) -> str:
    """Baseline neutral-redex fixed-point canonicalizer."""
    cur = ast.parse(expr_src, mode="eval").body
    while True:
        nxt = _simplify_neutral_once(cur)
        if ast.dump(nxt) == ast.dump(cur):
            ast.fix_missing_locations(nxt)
            return ast.unparse(nxt)
        cur = nxt


def canonicalize_expr_hensel_klein4_v80(expr_src: str, unsound_naive_euler: bool = False) -> str:
    """Guarded Hensel-Klein4 + Nilpotent-Stem fixed-point canonicalizer (v8.0)."""
    cur = ast.parse(expr_src, mode="eval").body
    while True:
        nxt = _simplify_hensel_klein4_once(cur, unsound_naive_euler=unsound_naive_euler)
        if ast.dump(nxt) == ast.dump(cur):
            ast.fix_missing_locations(nxt)
            return ast.unparse(nxt)
        cur = nxt


def _compile_scalar_expr(expr_src: str) -> Callable[[int], int]:
    mod = ast.parse(f"def _fn(x):\n    return {expr_src}\n")
    ns: Dict[str, object] = {}
    exec(compile(mod, "<bitvec_ast_v80>", "exec"), {"pow": pow}, ns)
    return ns["_fn"]  # type: ignore[return-value]


def build_10k_stratified_inputs_v80(seed: int = 20261205) -> Tuple[int, ...]:
    """Generates 10,000 unique boundary + stratified mod-32 integer inputs."""
    rng = random.Random(seed)
    used_blocks: Set[int] = set()
    inputs: List[int] = []
    for b in range(-16, 16):
        used_blocks.add(b)
        for r in range(32):
            inputs.append(32 * b + r)
    for b in (-(1 << 55), -(1 << 25), 1 << 25, 1 << 55):
        used_blocks.add(b)
        for r in range(32):
            inputs.append(32 * b + r)
    while len(used_blocks) < 312:
        b = rng.randint(-(10**12), 10**12)
        if b not in used_blocks:
            used_blocks.add(b)
            for r in range(32):
                inputs.append(32 * b + r)
    while True:
        b = rng.randint(-(10**12), 10**12)
        if b not in used_blocks:
            used_blocks.add(b)
            for r in range(16):
                inputs.append(32 * b + r)
            break
    return tuple(inputs)


def _depth2_subtree_multiset(expr_src: str) -> Dict[str, int]:
    tree = ast.parse(expr_src, mode="eval").body
    counts: Dict[str, int] = {}
    for node in ast.walk(tree):
        child_tags: List[str] = []
        for child in ast.iter_child_nodes(node):
            grand_tags = [type(gc).__name__ for gc in ast.iter_child_nodes(child)]
            child_tags.append(f"{type(child).__name__}({','.join(grand_tags)})")
        if isinstance(node, ast.Constant) and type(node.value) is int:
            head = f"Const({node.value})"
        elif isinstance(node, ast.Name):
            head = f"Name({node.id})"
        else:
            head = type(node).__name__
        sig = f"{head}[{';'.join(child_tags)}]"
        counts[sig] = counts.get(sig, 0) + 1
    return counts


def build_ast_multiset_psd_kernel_v80(exprs: Sequence[str]) -> List[List[float]]:
    """Builds cosine PSD Gram matrix over depth-2 AST subtree multisets with K_ii = 1.0."""
    multisets = [_depth2_subtree_multiset(e) for e in exprs]
    norms = [math.sqrt(sum(v * v for v in ms.values())) for ms in multisets]
    n = len(exprs)
    kernel = [[0.0] * n for _ in range(n)]
    for i in range(n):
        kernel[i][i] = 1.0
        for j in range(i + 1, n):
            if norms[i] == 0.0 or norms[j] == 0.0:
                kij = 0.0
            else:
                dot = sum(vi * multisets[j].get(k, 0) for k, vi in multisets[i].items())
                kij = max(0.0, min(1.0, dot / (norms[i] * norms[j])))
            kernel[i][j] = kij
            kernel[j][i] = kij
    return kernel


def cyclic_jacobi_eigenvalues_v80(
    sym_matrix: Sequence[Sequence[float]],
    max_sweeps: int = 60,
    tol: float = 1e-13,
) -> List[float]:
    """Pure-Python cyclic Jacobi symmetric eigensolver."""
    n = len(sym_matrix)
    if n == 0:
        return []
    a = [[float(sym_matrix[r][c]) for c in range(n)] for r in range(n)]
    for _ in range(max_sweeps):
        off_sq = sum(a[p][q] * a[p][q] for p in range(n) for q in range(p + 1, n))
        if math.sqrt(off_sq) <= tol:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) <= tol:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                app, aqq = a[p][p], a[q][q]
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        akp, akq = a[k][p], a[k][q]
                        a[k][p] = c * akp - s * akq
                        a[p][k] = a[k][p]
                        a[k][q] = s * akp + c * akq
                        a[q][k] = a[k][q]
    return sorted([a[i][i] for i in range(n)], reverse=True)


def compute_vendi_metrics_v80(
    kernel: Sequence[Sequence[float]],
    qualities: Optional[Sequence[float]] = None,
) -> Dict[str, float]:
    """Computes VS_1, VS_2 (Pasarkar & Dieng 2023), and qVS_1 (Nguyen & Dieng 2024)."""
    n = len(kernel)
    if n == 0:
        raise ValueError("Kernel must be non-empty.")
    frob_sq = sum(kernel[i][j] * kernel[i][j] for i in range(n) for j in range(n))
    vs2 = float(n * n) / frob_sq
    eigs = cyclic_jacobi_eigenvalues_v80(kernel)
    min_eig = min(eigs)
    entropy = 0.0
    for lam in eigs:
        p = lam / float(n)
        if p > 1e-15:
            entropy -= p * math.log(p)
    vs1 = math.exp(entropy)
    mean_q = (sum(qualities) / float(n)) if qualities is not None else 1.0
    return {
        "n": float(n),
        "vs1": vs1,
        "vs2": vs2,
        "qvs1": mean_q * vs1,
        "min_eigenvalue": min_eig,
    }


def select_schur_kdpp_cohort_v80(
    kernel: Sequence[Sequence[float]],
    qualities: Sequence[float],
    k: int = 6,
) -> List[int]:
    """Deterministic Cholesky / Schur-complement greedy MAP conditional k-DPP selector."""
    n = len(kernel)
    residual_diag = [qualities[i] * qualities[i] * kernel[i][i] for i in range(n)]
    c_vecs: List[List[float]] = [[] for _ in range(n)]
    selected: List[int] = []
    used = [False] * n
    for _ in range(k):
        best_idx = -1
        best_val = -1.0
        for i in range(n):
            if not used[i] and residual_diag[i] > best_val + 1e-12:
                best_val = residual_diag[i]
                best_idx = i
        if best_idx < 0 or best_val <= 1e-12:
            break
        selected.append(best_idx)
        used[best_idx] = True
        pivot = math.sqrt(best_val)
        for i in range(n):
            if used[i]:
                continue
            lij = qualities[best_idx] * kernel[best_idx][i] * qualities[i]
            dot_prev = sum(a * b for a, b in zip(c_vecs[best_idx], c_vecs[i]))
            e_i = (lij - dot_prev) / pivot
            c_vecs[i].append(e_i)
            residual_diag[i] = max(0.0, residual_diag[i] - e_i * e_i)
    return selected


def run_hensel_klein4_vendi_benchmark_v80(k: int = 6) -> Dict[str, object]:
    """Runs full 32-candidate x 10,000-input Sybil canonicalization & Vendi k-DPP benchmark."""
    pool = build_32_bitvec_candidate_pool_v80()
    inputs = build_10k_stratified_inputs_v80()
    orig_fns = [_compile_scalar_expr(c.expr_src) for c in pool]

    sig_inputs = inputs[:64]
    behav_sigs = [tuple(fn(x) for x in sig_inputs) for fn in orig_fns]
    behav_kernel = [
        [1.0 if behav_sigs[i] == behav_sigs[j] else 0.0 for j in range(len(pool))]
        for i in range(len(pool))
    ]

    base_exprs = [canonicalize_expr_neutral_v80(c.expr_src) for c in pool]
    unsound_exprs = [canonicalize_expr_hensel_klein4_v80(c.expr_src, unsound_naive_euler=True) for c in pool]
    guarded_exprs = [canonicalize_expr_hensel_klein4_v80(c.expr_src, unsound_naive_euler=False) for c in pool]

    base_fns = [_compile_scalar_expr(e) for e in base_exprs]
    unsound_fns = [_compile_scalar_expr(e) for e in unsound_exprs]
    guarded_fns = [_compile_scalar_expr(e) for e in guarded_exprs]

    base_err = 0
    unsound_err = 0
    guarded_err = 0
    trap_unsound_err = 0
    for idx, orig_fn in enumerate(orig_fns):
        bfn = base_fns[idx]
        ufn = unsound_fns[idx]
        gfn = guarded_fns[idx]
        for x in inputs:
            ref = orig_fn(x)
            if bfn(x) != ref:
                base_err += 1
            if ufn(x) != ref:
                unsound_err += 1
                if pool[idx].is_unsound_trap:
                    trap_unsound_err += 1
            if gfn(x) != ref:
                guarded_err += 1

    valid_sybils = [i for i, c in enumerate(pool) if c.clone_kind != "root" and not c.is_unsound_trap]
    root_by_fam = {c.family: i for i, c in enumerate(pool) if c.clone_kind == "root"}

    base_collapsed = sum(1 for i in valid_sybils if base_exprs[i] == base_exprs[root_by_fam[pool[i].family]])
    guarded_collapsed = sum(1 for i in valid_sybils if guarded_exprs[i] == guarded_exprs[root_by_fam[pool[i].family]])

    trap_idx = 31
    trap_isolated_guarded = all(guarded_exprs[trap_idx] != guarded_exprs[i] for i in range(31))

    base_qualities = [
        0.0 if pool[i].is_unsound_trap else (1.0 + 0.02 * min(10, base_exprs[i].count("&")))
        for i in range(len(pool))
    ]
    max_bq = max(base_qualities)
    base_qualities = [q / max_bq for q in base_qualities]

    guarded_qualities = [
        0.0 if pool[i].is_unsound_trap else (1.0 + 0.02 * min(10, guarded_exprs[i].count("&")))
        for i in range(len(pool))
    ]
    max_gq = max(guarded_qualities)
    guarded_qualities = [q / max_gq for q in guarded_qualities]

    base_ast_kernel = build_ast_multiset_psd_kernel_v80(base_exprs)
    guarded_ast_kernel = build_ast_multiset_psd_kernel_v80(guarded_exprs)

    base_sel = select_schur_kdpp_cohort_v80(base_ast_kernel, base_qualities, k=k)
    guarded_sel = select_schur_kdpp_cohort_v80(guarded_ast_kernel, guarded_qualities, k=k)

    def _eval_cohort(sel: Sequence[int], ast_k: Sequence[Sequence[float]], q_vec: Sequence[float]) -> Dict[str, object]:
        m = len(sel)
        sub_ast = [[ast_k[sel[r]][sel[c]] for c in range(m)] for r in range(m)]
        sub_beh = [[behav_kernel[sel[r]][sel[c]] for c in range(m)] for r in range(m)]
        sub_q = [q_vec[idx] for idx in sel]
        ast_vendi = compute_vendi_metrics_v80(sub_ast, sub_q)
        beh_vendi = compute_vendi_metrics_v80(sub_beh, sub_q)
        fams = [pool[idx].family for idx in sel]
        return {
            "selected_cids": [pool[idx].cid for idx in sel],
            "selected_families": fams,
            "unique_family_count": len(set(fams)),
            "ast_vs1": ast_vendi["vs1"],
            "ast_vs2": ast_vendi["vs2"],
            "ast_qvs1": ast_vendi["qvs1"],
            "behavioral_vs1": beh_vendi["vs1"],
            "behavioral_vs2": beh_vendi["vs2"],
            "sybil_inflation_gap_vs1": ast_vendi["vs1"] - beh_vendi["vs1"],
        }

    base_cohort = _eval_cohort(base_sel, base_ast_kernel, base_qualities)
    guarded_cohort = _eval_cohort(guarded_sel, guarded_ast_kernel, guarded_qualities)

    total_evals = len(pool) * len(inputs)
    guarded_soundness_bps = 10000 if guarded_err == 0 else max(0, 10000 - guarded_err)
    unsound_soundness_bps = max(0, (10000 * (total_evals - unsound_err)) // total_evals)
    guarded_sybil_bps = (10000 * guarded_collapsed) // len(valid_sybils)
    base_sybil_bps = (10000 * base_collapsed) // len(valid_sybils)
    guarded_vendi_bps = min(10000, int(round(10000.0 * float(guarded_cohort["behavioral_vs1"]) / float(k))))
    base_vendi_bps = min(10000, int(round(10000.0 * float(base_cohort["behavioral_vs1"]) / float(k))))

    gate_guarded = hensel_klein4_vendi_gate_bps(
        guarded_soundness_bps,
        guarded_sybil_bps,
        guarded_vendi_bps,
        10000 if trap_isolated_guarded else 0,
        0,
    )
    gate_unsound = hensel_klein4_vendi_gate_bps(
        unsound_soundness_bps,
        10000,
        guarded_vendi_bps,
        0,
        0,
    )
    gate_baseline = hensel_klein4_vendi_gate_bps(
        10000 if base_err == 0 else 0,
        base_sybil_bps,
        base_vendi_bps,
        10000,
        0,
    )

    return {
        "version": MODULE_VERSION_V80,
        "package_code": PACKAGE_CODE_V80,
        "work_item": WORK_ITEM_V80,
        "pool_size": len(pool),
        "input_count": len(inputs),
        "total_pointwise_checks": total_evals,
        "distinct_syntactic_classes": {
            "raw": len(set(c.expr_src for c in pool)),
            "baseline_neutral": len(set(base_exprs)),
            "guarded_hensel_klein4": len(set(guarded_exprs)),
            "unsound_naive_euler": len(set(unsound_exprs)),
        },
        "semantic_errors": {
            "baseline_neutral": base_err,
            "guarded_hensel_klein4": guarded_err,
            "unsound_naive_euler": unsound_err,
            "trap_c31_unsound_errors": trap_unsound_err,
        },
        "sybil_collapse": {
            "valid_sybil_total": len(valid_sybils),
            "baseline_collapsed": base_collapsed,
            "guarded_collapsed": guarded_collapsed,
            "trap_c31_isolated": trap_isolated_guarded,
            "trap_c31_guarded_canon": guarded_exprs[trap_idx],
            "trap_c31_unsound_canon": unsound_exprs[trap_idx],
        },
        "baseline_cohort_k6": base_cohort,
        "guarded_cohort_k6": guarded_cohort,
        "gate_scores_bps": {
            "guarded_v80": gate_guarded,
            "baseline_neutral": gate_baseline,
            "unsound_naive_euler": gate_unsound,
        },
    }
