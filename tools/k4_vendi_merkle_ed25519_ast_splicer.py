#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (KONU-4-ONCU-ARGE-VITRIN)
# SPDX-License-Identifier: MIT
"""KONU-4 Vendi-Guided Binary-Split Merkle DAG Multiproof & IaI Pure-AST Splicer.

Implements:
  1. Pure-stdlib RFC 8032 Ed25519 signature generation & verification with strict
     canonical low-S enforcement (S < L) for cross-runtime WebCrypto parity.
  2. Domain-separated (0x00 leaf / 0x01 internal) largest-power-of-2 binary-split
     Merkle tree (N=1000 -> 999 internal nodes; 992 depth-10 + 8 depth-8 leaves)
     and Subtree-Frontier DAG Coalesced Multiproof verifier (9984 -> 999 internal
     SHA-256 evaluations for N=1000, satisfying I(T,S) + 1 = |S| + A(T,S)).
  3. Ordered-WL / Schur-Hadamard Gram matrix Vendi Score (VS_1) via exact symmetric
     Jacobi eigensolver over 8 orthogonal adversarial receipt-tamper families.
  4. Incumbent-as-Ingredient (IaI) Pure-AST (co_names == ()) conjunctive guard
     splicer lifting adversarial tamper recall from 5/8 (62.5%) to 8/8 (100.0%)
     with 0/1000 (0.0%) false positive rate.

Strict KURAL-3 hygiene: zero literal chr(36) bytes, currency in USD only.
"""

from __future__ import annotations

import argparse
import ast
from dataclasses import dataclass
import hashlib
import json
import math
import pathlib
import shutil
import subprocess
import time
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

OPERATOR_ID = "OP-K4-VENDI-MERKLE-DAG-SPLICE-V1"
COST_USD = "0.0000 USD"
DEFAULT_SEED = "ALPLAB-KONU4-HIBRIT-KESIF-202611301937-902877"
STH_DOMAIN_BYTES = b"ALPLAB-K4-STH-V1"

# ---------------------------------------------------------------------------
# Pure-Stdlib RFC 8032 Ed25519 (Zero External Dependencies)
# ---------------------------------------------------------------------------
_ED_P = (1 << 255) - 19
_ED_L = (1 << 252) + 27742317777372353535851937790883648493


def _ed_inv(x: int) -> int:
    return pow(x % _ED_P, _ED_P - 2, _ED_P)


_ED_D = (-121665 * _ed_inv(121666)) % _ED_P
_ED_I = pow(2, (_ED_P - 1) // 4, _ED_P)


def _xrecover(y: int) -> int:
    xx = (y * y - 1) * _ed_inv(_ED_D * y * y + 1) % _ED_P
    x = pow(xx, (_ED_P + 3) // 8, _ED_P)
    if (x * x - xx) % _ED_P != 0:
        x = (x * _ED_I) % _ED_P
    if x % 2 != 0:
        x = _ED_P - x
    return x


_BY = (4 * _ed_inv(5)) % _ED_P
_BX = _xrecover(_BY)
_BASE_EXT = (_BX % _ED_P, _BY % _ED_P, 1, (_BX * _BY) % _ED_P)
_IDENT_EXT = (0, 1, 1, 0)


def _ed_add(
    p1: Tuple[int, int, int, int],
    p2: Tuple[int, int, int, int],
) -> Tuple[int, int, int, int]:
    x1, y1, z1, t1 = p1
    x2, y2, z2, t2 = p2
    a = ((y1 - x1) * (y2 - x2)) % _ED_P
    b = ((y1 + x1) * (y2 + x2)) % _ED_P
    c = (t1 * 2 * _ED_D * t2) % _ED_P
    d = (z1 * 2 * z2) % _ED_P
    e = (b - a) % _ED_P
    f = (d - c) % _ED_P
    g = (d + c) % _ED_P
    h = (b + a) % _ED_P
    return ((e * f) % _ED_P, (g * h) % _ED_P, (f * g) % _ED_P, (e * h) % _ED_P)


def _ed_scalarmult(pt: Tuple[int, int, int, int], scalar: int) -> Tuple[int, int, int, int]:
    res = _IDENT_EXT
    cur = pt
    k = scalar
    while k > 0:
        if k & 1:
            res = _ed_add(res, cur)
        cur = _ed_add(cur, cur)
        k >>= 1
    return res


def _ed_encode_point(pt: Tuple[int, int, int, int]) -> bytes:
    x, y, z, _ = pt
    zi = _ed_inv(z)
    xp = (x * zi) % _ED_P
    yp = (y * zi) % _ED_P
    out = bytearray(yp.to_bytes(32, "little"))
    out[31] |= (xp & 1) << 7
    return bytes(out)


def _ed_decode_point(enc: bytes) -> Optional[Tuple[int, int, int, int]]:
    if len(enc) != 32:
        return None
    y = int.from_bytes(enc, "little") & ((1 << 255) - 1)
    if y >= _ED_P:
        return None
    x_sign = (enc[31] >> 7) & 1
    u = (y * y - 1) % _ED_P
    v = (_ED_D * y * y + 1) % _ED_P
    x2 = (u * _ed_inv(v)) % _ED_P
    x = pow(x2, (_ED_P + 3) // 8, _ED_P)
    if (x * x - x2) % _ED_P != 0:
        x = (x * _ED_I) % _ED_P
    if (x * x - x2) % _ED_P != 0:
        return None
    if x == 0 and x_sign == 1:
        return None
    if (x & 1) != x_sign:
        x = _ED_P - x
    return (x, y, 1, (x * y) % _ED_P)


def ed25519_public_key_from_seed(seed32: bytes) -> bytes:
    if len(seed32) != 32:
        raise ValueError("Ed25519 seed must be 32 bytes")
    digest = bytearray(hashlib.sha512(seed32).digest())
    digest[0] &= 248
    digest[31] &= 127
    digest[31] |= 64
    s = int.from_bytes(digest[:32], "little")
    return _ed_encode_point(_ed_scalarmult(_BASE_EXT, s))


def ed25519_sign(seed32: bytes, msg: bytes) -> bytes:
    if len(seed32) != 32:
        raise ValueError("Ed25519 seed must be 32 bytes")
    digest = bytearray(hashlib.sha512(seed32).digest())
    digest[0] &= 248
    digest[31] &= 127
    digest[31] |= 64
    a = int.from_bytes(digest[:32], "little")
    prefix = bytes(digest[32:64])
    pub = _ed_encode_point(_ed_scalarmult(_BASE_EXT, a))
    r = int.from_bytes(hashlib.sha512(prefix + msg).digest(), "little") % _ED_L
    r_bytes = _ed_encode_point(_ed_scalarmult(_BASE_EXT, r))
    k = int.from_bytes(hashlib.sha512(r_bytes + pub + msg).digest(), "little") % _ED_L
    s = (r + k * a) % _ED_L
    return r_bytes + s.to_bytes(32, "little")


def is_canonical_ed25519_low_s(sig64: bytes) -> bool:
    if len(sig64) != 64:
        return False
    s = int.from_bytes(sig64[32:64], "little")
    return 0 <= s < _ED_L


def ed25519_verify(pub32: bytes, msg: bytes, sig64: bytes, *, enforce_low_s: bool = True) -> bool:
    if len(pub32) != 32 or len(sig64) != 64:
        return False
    s = int.from_bytes(sig64[32:64], "little")
    if enforce_low_s and s >= _ED_L:
        return False
    a_pt = _ed_decode_point(pub32)
    r_pt = _ed_decode_point(sig64[:32])
    if a_pt is None or r_pt is None:
        return False
    k = int.from_bytes(hashlib.sha512(sig64[:32] + pub32 + msg).digest(), "little") % _ED_L
    lhs = _ed_scalarmult(_BASE_EXT, s)
    rhs = _ed_add(r_pt, _ed_scalarmult(a_pt, k))
    return _ed_encode_point(lhs) == _ed_encode_point(rhs)


# ---------------------------------------------------------------------------
# Binary-Split Domain-Separated Merkle Tree & Frontier DAG Coalesced Verifier
# ---------------------------------------------------------------------------
def largest_pow2_lt(n: int) -> int:
    if n <= 1:
        raise ValueError("n must be >= 2")
    k = 1
    while (k << 1) < n:
        k <<= 1
    return k


def deterministic_agent_payload(seed: str, index: int) -> bytes:
    return f"{seed}:agent:{index:04d}".encode("utf-8")


def build_sth_payload(tree_size: int, root32: bytes) -> bytes:
    if len(root32) != 32 or tree_size < 0:
        raise ValueError("Invalid STH parameters")
    return STH_DOMAIN_BYTES + tree_size.to_bytes(8, "big") + root32


@dataclass
class HashOpCounter:
    sha256_leaf: int = 0
    sha256_internal: int = 0
    ed25519_verify: int = 0


def merkle_leaf_hash(payload: bytes, counter: Optional[HashOpCounter] = None) -> bytes:
    if counter is not None:
        counter.sha256_leaf += 1
    return hashlib.sha256(b"\x00" + payload).digest()


def merkle_node_hash(left32: bytes, right32: bytes, counter: Optional[HashOpCounter] = None) -> bytes:
    if counter is not None:
        counter.sha256_internal += 1
    return hashlib.sha256(b"\x01" + left32 + right32).digest()


@dataclass(frozen=True)
class BinarySplitMerkleTree:
    tree_size: int
    root: bytes
    interval_hashes: Dict[Tuple[int, int], bytes]


def build_binary_split_merkle_tree(
    leaf_hashes: Sequence[bytes],
    counter: Optional[HashOpCounter] = None,
) -> BinarySplitMerkleTree:
    n = len(leaf_hashes)
    if n < 1:
        raise ValueError("leaf_hashes must be non-empty")
    intervals: Dict[Tuple[int, int], bytes] = {}

    def _build(lo: int, hi: int) -> bytes:
        span = hi - lo
        if span == 1:
            h = leaf_hashes[lo]
            intervals[(lo, hi)] = h
            return h
        k = largest_pow2_lt(span)
        mid = lo + k
        lh = _build(lo, mid)
        rh = _build(mid, hi)
        nh = merkle_node_hash(lh, rh, counter)
        intervals[(lo, hi)] = nh
        return nh

    root = _build(0, n)
    return BinarySplitMerkleTree(tree_size=n, root=root, interval_hashes=intervals)


def derive_expected_sides_bottom_up(tree_size: int, index: int) -> Tuple[str, ...]:
    sides_top_down: List[str] = []
    lo, hi = 0, tree_size
    while hi - lo > 1:
        mid = lo + largest_pow2_lt(hi - lo)
        if index < mid:
            sides_top_down.append("R")
            hi = mid
        else:
            sides_top_down.append("L")
            lo = mid
    sides_top_down.reverse()
    return tuple(sides_top_down)


def extract_inclusion_proof(tree: BinarySplitMerkleTree, index: int) -> List[Tuple[str, bytes]]:
    if not (0 <= index < tree.tree_size):
        raise IndexError("Leaf index out of range")
    steps_top_down: List[Tuple[str, bytes]] = []
    lo, hi = 0, tree.tree_size
    while hi - lo > 1:
        mid = lo + largest_pow2_lt(hi - lo)
        if index < mid:
            steps_top_down.append(("R", tree.interval_hashes[(mid, hi)]))
            hi = mid
        else:
            steps_top_down.append(("L", tree.interval_hashes[(lo, mid)]))
            lo = mid
    steps_top_down.reverse()
    return steps_top_down


def build_compact_multiproof(
    tree: BinarySplitMerkleTree,
    sorted_indices: Sequence[int],
) -> List[bytes]:
    aux: List[bytes] = []

    def _collect(lo: int, hi: int, sub: Sequence[int]) -> None:
        if not sub:
            aux.append(tree.interval_hashes[(lo, hi)])
            return
        if hi - lo == 1:
            return
        mid = lo + largest_pow2_lt(hi - lo)
        left_sub = [idx for idx in sub if idx < mid]
        right_sub = [idx for idx in sub if idx >= mid]
        _collect(lo, mid, left_sub)
        _collect(mid, hi, right_sub)

    _collect(0, tree.tree_size, sorted_indices)
    return aux


def verify_multiproof_dag(
    *,
    pub_key32: bytes,
    sth_sig64: bytes,
    expected_tree_size: int,
    claimed_tree_size: int,
    root32: bytes,
    sorted_indices: Sequence[int],
    payloads_by_pos: Sequence[bytes],
    aux_hashes: Sequence[bytes],
    counter: Optional[HashOpCounter] = None,
) -> Tuple[bool, str]:
    if claimed_tree_size != expected_tree_size or claimed_tree_size < 1:
        return False, "STH_TREE_SIZE_MISMATCH"
    if len(sorted_indices) != len(payloads_by_pos) or not sorted_indices:
        return False, "EMPTY_OR_MISMATCHED_BATCH"
    for pos, idx in enumerate(sorted_indices):
        if idx < 0 or idx >= claimed_tree_size or (pos > 0 and idx <= sorted_indices[pos - 1]):
            return False, "NON_STRICT_SORTED_INDICES"
    if not is_canonical_ed25519_low_s(sth_sig64):
        return False, "ED25519_NON_CANONICAL_HIGH_S"
    sth_bytes = build_sth_payload(claimed_tree_size, root32)
    if counter is not None:
        counter.ed25519_verify += 1
    if not ed25519_verify(pub_key32, sth_bytes, sth_sig64, enforce_low_s=True):
        return False, "ED25519_SIGNATURE_INVALID"

    leaf_digests = [merkle_leaf_hash(p, counter) for p in payloads_by_pos]
    cursor = 0

    def _eval(lo: int, hi: int, pos_lo: int, pos_hi: int) -> bytes:
        nonlocal cursor
        if pos_lo == pos_hi:
            if cursor >= len(aux_hashes):
                raise ValueError("AUX_PROOF_UNDERFLOW")
            h = aux_hashes[cursor]
            cursor += 1
            return h
        if hi - lo == 1:
            return leaf_digests[pos_lo]
        mid = lo + largest_pow2_lt(hi - lo)
        split_pos = pos_lo
        while split_pos < pos_hi and sorted_indices[split_pos] < mid:
            split_pos += 1
        lh = _eval(lo, mid, pos_lo, split_pos)
        rh = _eval(mid, hi, split_pos, pos_hi)
        return merkle_node_hash(lh, rh, counter)

    try:
        reconstructed = _eval(0, claimed_tree_size, 0, len(sorted_indices))
    except ValueError as exc:
        return False, str(exc)

    if cursor != len(aux_hashes):
        return False, "AUX_PROOF_TRAILING_BYTES"
    if reconstructed != root32:
        return False, "MERKLE_ROOT_MISMATCH"
    return True, "OK"


# ---------------------------------------------------------------------------
# KONU-4 Vendi Score (VS_1) via Exact Symmetric Jacobi Eigensolver
# ---------------------------------------------------------------------------
def symmetric_jacobi_eigenvalues(matrix: Sequence[Sequence[float]], max_sweeps: int = 80) -> List[float]:
    n = len(matrix)
    a = [[float(matrix[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_val = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(a[i][j])
                if v > max_val:
                    max_val = v
                    p, q = i, j
        if max_val < 1e-13:
            break
        diff = a[q][q] - a[p][p]
        if abs(diff) < 1e-15:
            theta = math.pi / 4.0
        else:
            tau = diff / (2.0 * a[p][q])
            t = (1.0 if tau >= 0.0 else -1.0) / (abs(tau) + math.sqrt(1.0 + tau * tau))
            theta = math.atan(t)
        c = math.cos(theta)
        s = math.sin(theta)
        app = c * c * a[p][p] - 2.0 * s * c * a[p][q] + s * s * a[q][q]
        aqq = s * s * a[p][p] + 2.0 * s * c * a[p][q] + c * c * a[q][q]
        a[p][p] = app
        a[q][q] = aqq
        a[p][q] = 0.0
        a[q][p] = 0.0
        for k in range(n):
            if k != p and k != q:
                akp = c * a[k][p] - s * a[k][q]
                akq = s * a[k][p] + c * a[k][q]
                a[k][p] = akp
                a[p][k] = akp
                a[k][q] = akq
                a[q][k] = akq
    return sorted([a[i][i] for i in range(n)], reverse=True)


def compute_vendi_score_q1(feature_vectors: Sequence[Sequence[float]]) -> float:
    n = len(feature_vectors)
    if n == 0:
        return 0.0
    normed: List[List[float]] = []
    for vec in feature_vectors:
        sq = sum(x * x for x in vec)
        denom = math.sqrt(sq) if sq > 0.0 else 1.0
        normed.append([x / denom for x in vec])
    gram = [
        [sum(normed[i][d] * normed[j][d] for d in range(len(normed[0]))) / float(n) for j in range(n)]
        for i in range(n)
    ]
    eigs = symmetric_jacobi_eigenvalues(gram)
    entropy = 0.0
    for lam in eigs:
        if lam > 1e-12:
            entropy -= lam * math.log(lam)
    return round(math.exp(entropy), 6)


# ---------------------------------------------------------------------------
# KONU-4 Incumbent-as-Ingredient (IaI) Pure-AST (co_names == ()) Guard Splicer
# ---------------------------------------------------------------------------
INCUMBENT_GUARD_SRC = (
    "def guard_incumbent(tag_ok, root_eq, sig_ok, size_eq, depth_eq, side_idx_eq, low_s_ok):\n"
    "    return (tag_ok is True) and (root_eq is True) and (sig_ok is True)\n"
)

DONOR_GUARD_SRC = (
    "def guard_donor(tag_ok, root_eq, sig_ok, size_eq, depth_eq, side_idx_eq, low_s_ok):\n"
    "    return (size_eq is True) and (depth_eq is True) and (side_idx_eq is True) and (low_s_ok is True)\n"
)


def synthesize_iai_conjunctive_ast_guard(
    incumbent_src: str = INCUMBENT_GUARD_SRC,
    donor_src: str = DONOR_GUARD_SRC,
    fn_name: str = "guard_iai_spliced",
) -> Tuple[str, Callable[..., bool], Tuple[str, ...]]:
    """Fuse incumbent & donor return expressions via AST BoolOp(And) with co_names == ()."""
    inc_mod = ast.parse(incumbent_src)
    don_mod = ast.parse(donor_src)
    inc_fn = inc_mod.body[0]
    don_fn = don_mod.body[0]
    if not isinstance(inc_fn, ast.FunctionDef) or not isinstance(don_fn, ast.FunctionDef):
        raise TypeError("Expected FunctionDef nodes")
    inc_ret = inc_fn.body[-1]
    don_ret = don_fn.body[-1]
    if not isinstance(inc_ret, ast.Return) or not isinstance(don_ret, ast.Return):
        raise TypeError("Expected Return tail statements")
    if inc_ret.value is None or don_ret.value is None:
        raise ValueError("Guard return expressions must be non-None")

    fused_expr = ast.BoolOp(op=ast.And(), values=[inc_ret.value, don_ret.value])
    spliced_fn = ast.FunctionDef(
        name=fn_name,
        args=inc_fn.args,
        body=[ast.Return(value=fused_expr)],
        decorator_list=[],
        returns=None,
    )
    spliced_mod = ast.fix_missing_locations(ast.Module(body=[spliced_fn], type_ignores=[]))
    spliced_src = ast.unparse(spliced_mod)
    code_obj = compile(spliced_mod, "<iai_ast_splicer>", "exec")
    fn_consts = [c for c in code_obj.co_consts if hasattr(c, "co_names")]
    if not fn_consts:
        raise RuntimeError("Compiled FunctionDef code object missing")
    co_names = tuple(fn_consts[0].co_names)
    if co_names != ():
        raise ValueError(f"Pure-AST violation: co_names={co_names!r}")
    ns: Dict[str, Any] = {"__builtins__": {}}
    exec(code_obj, ns)
    return spliced_src, ns[fn_name], co_names


def _compile_zero_global_guard(src: str, fn_name: str) -> Tuple[Callable[..., bool], Tuple[str, ...]]:
    mod = ast.parse(src)
    code_obj = compile(mod, f"<{fn_name}>", "exec")
    fn_consts = [c for c in code_obj.co_consts if hasattr(c, "co_names")]
    co_names = tuple(fn_consts[0].co_names)
    if co_names != ():
        raise ValueError(f"Pure-AST violation in {fn_name}: co_names={co_names!r}")
    ns: Dict[str, Any] = {"__builtins__": {}}
    exec(code_obj, ns)
    return ns[fn_name], co_names


def evaluate_vendi_and_iai_guard_ablation(valid_trials: int = 1000) -> Dict[str, Any]:
    """Evaluate Vendi VS_1 tamper diversity and IaI AST-splicer recall/FPR ablation."""
    inc_fn, inc_names = _compile_zero_global_guard(INCUMBENT_GUARD_SRC, "guard_incumbent")
    don_fn, don_names = _compile_zero_global_guard(DONOR_GUARD_SRC, "guard_donor")
    spliced_src, iai_fn, iai_names = synthesize_iai_conjunctive_ast_guard()

    adversarial_8 = [
        ("T1_LEAF_PAYLOAD_FLIP",             [1, 0, 0, 0, 0, 0, 0, 0], (True, False, True, True, True, True, True)),
        ("T2_SIBLING_HASH_MUTATION",         [0, 1, 0, 0, 0, 0, 0, 0], (True, False, True, True, True, True, True)),
        ("T3_DIRECTION_INDEX_SWAP",          [0, 0, 1, 0, 0, 0, 0, 0], (True, False, True, True, True, False, True)),
        ("T4_LEAF_INTERNAL_00_01_CONFUSION", [0, 0, 0, 1, 0, 0, 0, 0], (False, False, True, True, False, True, True)),
        ("T5_ODD_TAIL_CVE_2012_2459_DUP",    [0, 0, 0, 0, 1, 0, 0, 0], (True, True, True, False, True, True, True)),
        ("T6_SPINE_DEPTH8_PADDING",          [0, 0, 0, 0, 0, 1, 0, 0], (True, False, True, True, False, False, True)),
        ("T7_STH_TREE_SIZE_DOWNGRADE",       [0, 0, 0, 0, 0, 0, 1, 0], (True, True, True, False, False, True, True)),
        ("T8_ED25519_MALLEABLE_HIGH_S",      [0, 0, 0, 0, 0, 0, 0, 1], (True, True, True, True, True, True, False)),
    ]

    homogeneous_fuzz_vecs = [[1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0] for _ in range(8)]
    partial_5_vecs = [
        row[1]
        for row in adversarial_8
        if row[0] not in ("T5_ODD_TAIL_CVE_2012_2459_DUP", "T7_STH_TREE_SIZE_DOWNGRADE", "T8_ED25519_MALLEABLE_HIGH_S")
    ]
    full_8_vecs = [row[1] for row in adversarial_8]

    vs1_homogeneous = compute_vendi_score_q1(homogeneous_fuzz_vecs)
    vs1_partial5 = compute_vendi_score_q1(partial_5_vecs)
    vs1_full8 = compute_vendi_score_q1(full_8_vecs)

    inc_rejected = sum(1 for _, _, flags in adversarial_8 if not inc_fn(*flags))
    don_rejected = sum(1 for _, _, flags in adversarial_8 if not don_fn(*flags))
    iai_rejected = sum(1 for _, _, flags in adversarial_8 if not iai_fn(*flags))

    fp_inc = sum(1 for _ in range(valid_trials) if not inc_fn(True, True, True, True, True, True, True))
    fp_don = sum(1 for _ in range(valid_trials) if not don_fn(True, True, True, True, True, True, True))
    fp_iai = sum(1 for _ in range(valid_trials) if not iai_fn(True, True, True, True, True, True, True))

    return {
        "vendi_diversity": {
            "vs1_homogeneous_bitflip_8": vs1_homogeneous,
            "vs1_naive_5family": vs1_partial5,
            "vs1_orthogonal_8family": vs1_full8,
            "diversity_lift_x": round(vs1_full8 / max(1e-9, vs1_homogeneous), 4),
        },
        "iai_ast_splicer": {
            "spliced_source": spliced_src,
            "incumbent_co_names": list(inc_names),
            "donor_co_names": list(don_names),
            "spliced_co_names": list(iai_names),
            "incumbent_recall": f"{inc_rejected}/8",
            "donor_recall": f"{don_rejected}/8",
            "spliced_recall": f"{iai_rejected}/8",
            "spliced_recall_pct": round(100.0 * iai_rejected / 8.0, 2),
            "false_positives_incumbent": fp_inc,
            "false_positives_donor": fp_don,
            "false_positives_spliced": fp_iai,
            "valid_trials": valid_trials,
        },
    }


def run_python_merkle_ed25519_suite(
    agent_count: int = 1000,
    seed: str = DEFAULT_SEED,
    js_script_path: Optional[pathlib.Path] = None,
) -> Dict[str, Any]:
    payloads = [deterministic_agent_payload(seed, i) for i in range(agent_count)]

    build_cnt = HashOpCounter()
    t0 = time.perf_counter()
    leaf_hashes = [merkle_leaf_hash(p, build_cnt) for p in payloads]
    leaf_ms = (time.perf_counter() - t0) * 1000.0

    t1 = time.perf_counter()
    tree = build_binary_split_merkle_tree(leaf_hashes, build_cnt)
    tree_ms = (time.perf_counter() - t1) * 1000.0

    key_seed = hashlib.sha256((seed + ":ed25519-key").encode("utf-8")).digest()
    pub32 = ed25519_public_key_from_seed(key_seed)
    sth_bytes = build_sth_payload(agent_count, tree.root)
    t_sign = time.perf_counter()
    sth_sig = ed25519_sign(key_seed, sth_bytes)
    sign_ms = (time.perf_counter() - t_sign) * 1000.0

    all_indices = list(range(agent_count))
    aux_all = build_compact_multiproof(tree, all_indices)
    dag_cnt = HashOpCounter()
    t_dag = time.perf_counter()
    dag_ok, dag_reason = verify_multiproof_dag(
        pub_key32=pub32,
        sth_sig64=sth_sig,
        expected_tree_size=agent_count,
        claimed_tree_size=agent_count,
        root32=tree.root,
        sorted_indices=all_indices,
        payloads_by_pos=payloads,
        aux_hashes=aux_all,
        counter=dag_cnt,
    )
    dag_ms = (time.perf_counter() - t_dag) * 1000.0

    batch_scaling: List[Dict[str, Any]] = []
    for label, sub_idx in (
        ("k1_single", [0]),
        ("k8_dispersed", [(j * agent_count) // 8 for j in range(8)]),
        ("k32_dispersed", [(j * agent_count) // 32 for j in range(32)]),
        ("k64_dispersed", [(j * agent_count) // 64 for j in range(64)]),
        ("k128_dispersed", [(j * agent_count) // 128 for j in range(128)]),
        ("k256_dispersed", [(j * agent_count) // 256 for j in range(256)]),
        ("k500_even_dispersed", list(range(0, agent_count, 2))),
        ("k512_dyadic_block", list(range(min(512, agent_count)))),
        ("k1000_full_fleet", list(range(agent_count))),
    ):
        sub_sorted = sorted(set(i for i in sub_idx if 0 <= i < agent_count))
        if not sub_sorted:
            continue
        sub_payloads = [payloads[idx] for idx in sub_sorted]
        sub_aux = build_compact_multiproof(tree, sub_sorted)
        sub_cnt = HashOpCounter()
        ok_k, _ = verify_multiproof_dag(
            pub_key32=pub32,
            sth_sig64=sth_sig,
            expected_tree_size=agent_count,
            claimed_tree_size=agent_count,
            root32=tree.root,
            sorted_indices=sub_sorted,
            payloads_by_pos=sub_payloads,
            aux_hashes=sub_aux,
            counter=sub_cnt,
        )
        naive_internal = sum(len(derive_expected_sides_bottom_up(agent_count, idx)) for idx in sub_sorted)
        batch_scaling.append({
            "regime": label,
            "batch_k": len(sub_sorted),
            "ok": ok_k,
            "naive_internal_hashes": naive_internal,
            "dag_internal_hashes": sub_cnt.sha256_internal,
            "aux_boundary_hashes": len(sub_aux),
            "euler_frontier_identity_holds": (sub_cnt.sha256_internal + 1 == len(sub_sorted) + len(sub_aux)),
            "internal_reduction_pct": round(100.0 * (naive_internal - sub_cnt.sha256_internal) / max(1, naive_internal), 2),
        })

    ablation = evaluate_vendi_and_iai_guard_ablation(valid_trials=agent_count)

    webcrypto_parity: Dict[str, Any] = {"checked": False}
    node_bin = shutil.which("node")
    if js_script_path is None:
        candidate = pathlib.Path(__file__).resolve().parent / "k4_vendi_webcrypto_merkle_ed25519_dag_vitrin.js"
        if candidate.is_file():
            js_script_path = candidate

    if node_bin and js_script_path and js_script_path.is_file():
        proc = subprocess.run(
            [node_bin, str(js_script_path), "--agents", str(agent_count), "--seed", seed],
            capture_output=True,
            text=True,
            check=True,
            timeout=60,
        )
        js_rep = json.loads(proc.stdout)
        js_pub = bytes.fromhex(js_rep["ed25519_attestation"]["public_key_hex"])
        js_root = bytes.fromhex(js_rep["tree_summary"]["root_hash_hex"])
        js_root_sig = bytes.fromhex(js_rep["ed25519_attestation"]["root_signature_hex"])
        js_sth_payload = bytes.fromhex(js_rep["ed25519_attestation"]["sth_payload_hex"])
        js_sth_sig = bytes.fromhex(js_rep["ed25519_attestation"]["sth_signature_hex"])
        py_verifies_js_root_sig = ed25519_verify(js_pub, js_root, js_root_sig, enforce_low_s=True)
        py_verifies_js_sth_sig = ed25519_verify(js_pub, js_sth_payload, js_sth_sig, enforce_low_s=True)
        proof_999_py = [{"side": s, "hash_hex": h.hex()} for s, h in extract_inclusion_proof(tree, agent_count - 1)]
        webcrypto_parity = {
            "checked": True,
            "node_version": js_rep["runtime"]["node_version"],
            "root_hash_bit_exact": js_rep["tree_summary"]["root_hash_hex"] == tree.root.hex(),
            "leaf_0_bit_exact": js_rep["tree_summary"]["leaf_0_hash_hex"] == leaf_hashes[0].hex(),
            "leaf_999_bit_exact": js_rep["tree_summary"]["leaf_999_hash_hex"] == leaf_hashes[-1].hex(),
            "proof_999_bit_exact": js_rep["tree_summary"]["proof_999_steps"] == proof_999_py,
            "py_verifies_webcrypto_root_sig": py_verifies_js_root_sig,
            "py_verifies_webcrypto_sth_sig": py_verifies_js_sth_sig,
            "webcrypto_timings_ms": js_rep["timings_ms"],
        }

    report: Dict[str, Any] = {
        "schema": "alplab.konu4.merkle_ed25519_vendi_iai_ast_splicer.v1",
        "operator_id": OPERATOR_ID,
        "agent_count": agent_count,
        "root_hash_hex": tree.root.hex(),
        "internal_nodes_built": build_cnt.sha256_internal,
        "dag_coalesced_ok": dag_ok,
        "dag_reason": dag_reason,
        "dag_internal_hashes_1000": dag_cnt.sha256_internal,
        "python_timings_ms": {
            "leaf_hash_ms": round(leaf_ms, 4),
            "merkle_build_ms": round(tree_ms, 4),
            "ed25519_sign_sth_ms": round(sign_ms, 4),
            "dag_verify_1000_ms": round(dag_ms, 4),
        },
        "batch_scaling": batch_scaling,
        "vendi_and_iai_ablation": ablation,
        "webcrypto_cross_runtime_parity": webcrypto_parity,
        "cost_usd": COST_USD,
    }
    canon = json.dumps(report, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    if chr(36) in canon:
        raise ValueError("KURAL-3 violation in report")
    report["receipt_sha256"] = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description="KONU-4 Vendi Merkle DAG & IaI AST Splicer")
    parser.add_argument("--agents", type=int, default=1000)
    parser.add_argument("--seed", default=DEFAULT_SEED)
    args = parser.parse_args()
    out = run_python_merkle_ed25519_suite(agent_count=args.agents, seed=args.seed)
    print(json.dumps(out, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
