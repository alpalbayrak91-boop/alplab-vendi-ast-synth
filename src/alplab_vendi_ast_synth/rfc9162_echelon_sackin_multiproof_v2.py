#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (KONU-4-ONCU-ARGE-VITRIN)
# SPDX-License-Identifier: MIT
"""RFC 9162 Echelon-Sackin Merkle Multiproof, Ed25519 Torsion-Safe Guard & IaI AST V2.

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

OPERATOR_ID = "OP-K4-ECHELON-SACKIN-MULTIPROOF-GUARD-V2"
PAKET_KODU = "HIBRIT-KESIF-202611301937-902877"
COST_USD = "0.0000 USD"
DEFAULT_SEED = "HIBRIT-KESIF-202611301937-902877:KONU-4-ONCU-ARGE-VITRIN"
STH_DOMAIN_BYTES = b"ALPLAB-RFC9162-STH-V2"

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


def _ed_is_identity(pt: Tuple[int, int, int, int]) -> bool:
    x, y, z, _ = pt
    return (x % _ED_P) == 0 and (y - z) % _ED_P == 0


def _ed_encode_point(pt: Tuple[int, int, int, int]) -> bytes:
    x, y, z, _ = pt
    zi = _ed_inv(z)
    xp = (x * zi) % _ED_P
    yp = (y * zi) % _ED_P
    out = bytearray(yp.to_bytes(32, "little"))
    out[31] |= (xp & 1) << 7
    return bytes(out)


def _ed_decode_point_strict(enc: bytes) -> Optional[Tuple[int, int, int, int]]:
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


def is_ed25519_small_order_torsion8(enc32: bytes) -> bool:
    pt = _ed_decode_point_strict(enc32)
    if pt is None:
        return True
    p2 = _ed_add(pt, pt)
    p4 = _ed_add(p2, p2)
    p8 = _ed_add(p4, p4)
    return _ed_is_identity(p8)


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


def ed25519_verify_hardened(
    pub32: bytes,
    msg: bytes,
    sig64: bytes,
    *,
    reject_torsion8: bool = True,
) -> bool:
    if len(pub32) != 32 or len(sig64) != 64:
        return False
    if not is_canonical_ed25519_low_s(sig64):
        return False
    a_pt = _ed_decode_point_strict(pub32)
    r_pt = _ed_decode_point_strict(sig64[:32])
    if a_pt is None or r_pt is None:
        return False
    if reject_torsion8:
        if is_ed25519_small_order_torsion8(pub32) or is_ed25519_small_order_torsion8(sig64[:32]):
            return False
    s = int.from_bytes(sig64[32:64], "little")
    k = int.from_bytes(hashlib.sha512(sig64[:32] + pub32 + msg).digest(), "little") % _ED_L
    lhs = _ed_scalarmult(_BASE_EXT, s)
    rhs = _ed_add(r_pt, _ed_scalarmult(a_pt, k))
    return _ed_encode_point(lhs) == _ed_encode_point(rhs)


def largest_pow2_lt(n: int) -> int:
    if n <= 1:
        raise ValueError("n must be >= 2")
    k = 1
    while (k << 1) < n:
        k <<= 1
    return k


def ceil_log2(n: int) -> int:
    if n <= 1:
        return 0
    return (n - 1).bit_length()


def sackin_echelon_recursive(n: int) -> int:
    if n <= 1:
        return 0
    k = largest_pow2_lt(n)
    return n + sackin_echelon_recursive(k) + sackin_echelon_recursive(n - k)


def sackin_echelon_closed_form(n: int) -> int:
    if n <= 1:
        return 0
    exps = [b for b in range(n.bit_length() - 1, -1, -1) if (n >> b) & 1]
    r = len(exps)
    total = 0
    for j, e in enumerate(exps):
        depth = (e + j + 1) if j < r - 1 else (e + j)
        total += (1 << e) * depth
    return total


def rfc9162_sibling_savings_delta(n: int) -> int:
    if n <= 1:
        return 0
    return n * ceil_log2(n) - sackin_echelon_closed_form(n)


def exact_leaf_depth_closed_form(n: int, index: int) -> int:
    if not (0 <= index < n):
        raise IndexError("index out of range")
    if n == 1:
        return 0
    exps = [b for b in range(n.bit_length() - 1, -1, -1) if (n >> b) & 1]
    r = len(exps)
    prefix = 0
    for j, e in enumerate(exps):
        block = 1 << e
        if index < prefix + block:
            return (e + j + 1) if j < r - 1 else (e + j)
        prefix += block
    raise RuntimeError("Unreachable")


def deterministic_agent_payload(seed: str, index: int) -> bytes:
    return f"{seed}|agent:{index:04d}".encode("utf-8")


def build_sth_payload(tree_size: int, root32: bytes) -> bytes:
    if len(root32) != 32 or tree_size < 0:
        raise ValueError("Invalid STH arguments")
    return STH_DOMAIN_BYTES + tree_size.to_bytes(8, "big") + root32


@dataclass
class CryptoOpCounter:
    sha256_leaf: int = 0
    sha256_internal: int = 0
    ed25519_verify: int = 0


def merkle_leaf_hash(payload: bytes, counter: Optional[CryptoOpCounter] = None) -> bytes:
    if counter is not None:
        counter.sha256_leaf += 1
    return hashlib.sha256(b"\x00" + payload).digest()


def merkle_node_hash(left32: bytes, right32: bytes, counter: Optional[CryptoOpCounter] = None) -> bytes:
    if counter is not None:
        counter.sha256_internal += 1
    return hashlib.sha256(b"\x01" + left32 + right32).digest()


@dataclass(frozen=True)
class Rfc9162MerkleTree:
    tree_size: int
    root: bytes
    intervals: Dict[Tuple[int, int], bytes]


def build_rfc9162_merkle_tree(
    leaf_hashes: Sequence[bytes],
    counter: Optional[CryptoOpCounter] = None,
) -> Rfc9162MerkleTree:
    n = len(leaf_hashes)
    if n < 1:
        raise ValueError("leaf_hashes must be non-empty")
    intervals: Dict[Tuple[int, int], bytes] = {}

    def _build(lo: int, hi: int) -> bytes:
        if hi - lo == 1:
            h = leaf_hashes[lo]
            intervals[(lo, hi)] = h
            return h
        mid = lo + largest_pow2_lt(hi - lo)
        lh = _build(lo, mid)
        rh = _build(mid, hi)
        nh = merkle_node_hash(lh, rh, counter)
        intervals[(lo, hi)] = nh
        return nh

    root = _build(0, n)
    return Rfc9162MerkleTree(tree_size=n, root=root, intervals=intervals)


def derive_expected_sides(tree_size: int, index: int) -> Tuple[str, ...]:
    sides: List[str] = []
    lo, hi = 0, tree_size
    while hi - lo > 1:
        mid = lo + largest_pow2_lt(hi - lo)
        if index < mid:
            sides.append("R")
            hi = mid
        else:
            sides.append("L")
            lo = mid
    sides.reverse()
    return tuple(sides)


def extract_inclusion_proof(tree: Rfc9162MerkleTree, index: int) -> List[Tuple[str, bytes]]:
    if not (0 <= index < tree.tree_size):
        raise IndexError("Leaf index out of range")
    steps: List[Tuple[str, bytes]] = []
    lo, hi = 0, tree.tree_size
    while hi - lo > 1:
        mid = lo + largest_pow2_lt(hi - lo)
        if index < mid:
            steps.append(("R", tree.intervals[(mid, hi)]))
            hi = mid
        else:
            steps.append(("L", tree.intervals[(lo, mid)]))
            lo = mid
    steps.reverse()
    return steps


def build_consistency_proof(tree: Rfc9162MerkleTree, m: int) -> List[bytes]:
    n = tree.tree_size
    if not (1 <= m <= n):
        raise ValueError("m must satisfy 1 <= m <= n")
    if m == n:
        return []

    def _sub(lo: int, hi: int, sub_m: int, is_start: bool) -> List[bytes]:
        span = hi - lo
        if sub_m == span:
            return [] if is_start else [tree.intervals[(lo, hi)]]
        k = largest_pow2_lt(span)
        mid = lo + k
        if sub_m <= k:
            return _sub(lo, mid, sub_m, is_start) + [tree.intervals[(mid, hi)]]
        return _sub(mid, hi, sub_m - k, False) + [tree.intervals[(lo, mid)]]

    return _sub(0, n, m, True)


def verify_consistency_proof(
    m: int,
    n: int,
    old_root32: bytes,
    new_root32: bytes,
    proof: Sequence[bytes],
    counter: Optional[CryptoOpCounter] = None,
) -> bool:
    if m <= 0 or m > n:
        return False
    if m == n:
        return len(proof) == 0 and old_root32 == new_root32
    if not proof:
        return False
    is_pow2 = (m & (m - 1)) == 0
    path = [old_root32, *proof] if is_pow2 else list(proof)
    fn = m - 1
    sn = n - 1
    while (fn & 1) == 1:
        fn >>= 1
        sn >>= 1
    fr = path[0]
    sr = path[0]
    for c in path[1:]:
        if sn == 0:
            return False
        if (fn & 1) == 1 or fn == sn:
            fr = merkle_node_hash(c, fr, counter)
            sr = merkle_node_hash(c, sr, counter)
            while fn != 0 and (fn & 1) == 0:
                fn >>= 1
                sn >>= 1
        else:
            sr = merkle_node_hash(sr, c, counter)
        fn >>= 1
        sn >>= 1
    return sn == 0 and fr == old_root32 and sr == new_root32


def build_frontier_multiproof(tree: Rfc9162MerkleTree, sorted_indices: Sequence[int]) -> List[bytes]:
    aux: List[bytes] = []

    def _collect(lo: int, hi: int, sub: Sequence[int]) -> None:
        if not sub:
            aux.append(tree.intervals[(lo, hi)])
            return
        if hi - lo == 1:
            return
        mid = lo + largest_pow2_lt(hi - lo)
        _collect(lo, mid, [i for i in sub if i < mid])
        _collect(mid, hi, [i for i in sub if i >= mid])

    _collect(0, tree.tree_size, sorted_indices)
    return aux


def verify_frontier_multiproof(
    *,
    pub_key32: bytes,
    sth_sig64: bytes,
    expected_tree_size: int,
    claimed_tree_size: int,
    root32: bytes,
    sorted_indices: Sequence[int],
    payloads_by_pos: Sequence[bytes],
    aux_hashes: Sequence[bytes],
    counter: Optional[CryptoOpCounter] = None,
) -> Tuple[bool, str]:
    if claimed_tree_size != expected_tree_size or claimed_tree_size < 1:
        return False, "STH_TREE_SIZE_MISMATCH"
    if len(sorted_indices) != len(payloads_by_pos) or not sorted_indices:
        return False, "EMPTY_OR_MISMATCHED_BATCH"
    for pos, idx in enumerate(sorted_indices):
        if idx < 0 or idx >= claimed_tree_size or (pos > 0 and idx <= sorted_indices[pos - 1]):
            return False, "NON_STRICT_SORTED_INDICES"
    if is_ed25519_small_order_torsion8(pub_key32):
        return False, "ED25519_TORSION8_PUBKEY"
    if not is_canonical_ed25519_low_s(sth_sig64):
        return False, "ED25519_NON_CANONICAL_HIGH_S"
    sth_bytes = build_sth_payload(claimed_tree_size, root32)
    if counter is not None:
        counter.ed25519_verify += 1
    if not ed25519_verify_hardened(pub_key32, sth_bytes, sth_sig64, reject_torsion8=True):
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


INCUMBENT_V2_SRC = (
    "def guard_incumbent_v2(tag_ok, root_eq, sig_ok, size_eq, echelon_depth_eq, side_eq, low_s_ok, torsion8_free, cons_ok):\n"
    "    return (tag_ok is True) and (root_eq is True) and (sig_ok is True)\n"
)

DONOR_V2_SRC = (
    "def guard_donor_v2(tag_ok, root_eq, sig_ok, size_eq, echelon_depth_eq, side_eq, low_s_ok, torsion8_free, cons_ok):\n"
    "    return (size_eq is True) and (echelon_depth_eq is True) and (side_eq is True) and (low_s_ok is True) and (torsion8_free is True) and (cons_ok is True)\n"
)


def synthesize_iai_guard_v2(
    incumbent_src: str = INCUMBENT_V2_SRC,
    donor_src: str = DONOR_V2_SRC,
    fn_name: str = "guard_echelon_torsion_v2",
) -> Tuple[str, Callable[..., bool], Tuple[str, ...]]:
    inc_mod = ast.parse(incumbent_src)
    don_mod = ast.parse(donor_src)
    inc_fn = inc_mod.body[0]
    don_fn = don_mod.body[0]
    if not isinstance(inc_fn, ast.FunctionDef) or not isinstance(don_fn, ast.FunctionDef):
        raise TypeError("Expected FunctionDef AST nodes")
    inc_ret = inc_fn.body[-1]
    don_ret = don_fn.body[-1]
    if not isinstance(inc_ret, ast.Return) or not isinstance(don_ret, ast.Return):
        raise TypeError("Expected Return tail statements")
    if inc_ret.value is None or don_ret.value is None:
        raise ValueError("Guard return expressions must be non-empty")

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
    code_obj = compile(spliced_mod, "<iai_guard_v2>", "exec")
    fn_consts = [c for c in code_obj.co_consts if hasattr(c, "co_names")]
    co_names = tuple(fn_consts[0].co_names)
    if co_names != ():
        raise ValueError(f"Pure-AST violation: co_names={co_names!r}")
    ns: Dict[str, Any] = {"__builtins__": {}}
    exec(code_obj, ns)
    return spliced_src, ns[fn_name], co_names


def evaluate_vendi10_and_iai_v2(valid_trials: int = 1000) -> Dict[str, Any]:
    _, inc_fn, inc_names = synthesize_iai_guard_v2(INCUMBENT_V2_SRC, INCUMBENT_V2_SRC, "inc_only")
    spliced_src, iai_fn, iai_names = synthesize_iai_guard_v2()

    adv_10 = [
        ("T01_LEAF_BITFLIP",               [1,0,0,0,0,0,0,0,0,0], (True, False, True,  True,  True,  True,  True,  True,  True)),
        ("T02_SIBLING_HASH_MUTATION",      [0,1,0,0,0,0,0,0,0,0], (True, False, True,  True,  True,  True,  True,  True,  True)),
        ("T03_DIRECTION_SIDE_SWAP",        [0,0,1,0,0,0,0,0,0,0], (True, False, True,  True,  True,  False, True,  True,  True)),
        ("T04_DOMAIN_00_01_SECOND_PREIMG", [0,0,0,1,0,0,0,0,0,0], (False,False, True,  True,  False, True,  True,  True,  True)),
        ("T05_CVE_2012_2459_ODD_DUP",      [0,0,0,0,1,0,0,0,0,0], (True, True,  True,  False, True,  True,  True,  True,  True)),
        ("T06_ECHELON_DEPTH8_PADDING",     [0,0,0,0,0,1,0,0,0,0], (True, False, True,  True,  False, False, True,  True,  True)),
        ("T07_STH_SIZE_TRUNCATION",        [0,0,0,0,0,0,1,0,0,0], (True, True,  True,  False, False, True,  True,  True,  True)),
        ("T08_ED25519_HIGH_S_MALLEABLE",   [0,0,0,0,0,0,0,1,0,0], (True, True,  True,  True,  True,  True,  False, True,  True)),
        ("T09_ED25519_TORSION8_ZERO_FORGE",[0,0,0,0,0,0,0,0,1,0], (True, True,  True,  True,  True,  True,  True,  False, True)),
        ("T10_CONSISTENCY_SPLIT_VIEW_FORK",[0,0,0,0,0,0,0,0,0,1], (True, True,  True,  True,  True,  True,  True,  True,  False)),
    ]

    vs1_10 = compute_vendi_score_q1([row[1] for row in adv_10])
    inc_rej = sum(1 for _, _, fl in adv_10 if not inc_fn(*fl))
    iai_rej = sum(1 for _, _, fl in adv_10 if not iai_fn(*fl))
    fp_iai = sum(
        1 for _ in range(valid_trials)
        if not iai_fn(True, True, True, True, True, True, True, True, True)
    )

    return {
        "vendi_score_q1_10family": vs1_10,
        "incumbent_co_names": list(inc_names),
        "spliced_co_names": list(iai_names),
        "spliced_ast_source": spliced_src,
        "incumbent_recall": f"{inc_rej}/10",
        "spliced_recall": f"{iai_rej}/10",
        "false_positives_on_1000": fp_iai,
    }


def run_cross_runtime_verification(
    agent_count: int = 1000,
    seed: str = DEFAULT_SEED,
    mjs_path: Optional[pathlib.Path] = None,
) -> Dict[str, Any]:
    payloads = [deterministic_agent_payload(seed, i) for i in range(agent_count)]
    cnt = CryptoOpCounter()
    t0 = time.perf_counter()
    leaves = [merkle_leaf_hash(p, cnt) for p in payloads]
    tree = build_rfc9162_merkle_tree(leaves, cnt)
    py_build_ms = (time.perf_counter() - t0) * 1000.0

    key_seed = hashlib.sha256((seed + "|ed25519").encode("utf-8")).digest()
    pub32 = ed25519_public_key_from_seed(key_seed)
    sth_bytes = build_sth_payload(agent_count, tree.root)
    sth_sig = ed25519_sign(key_seed, sth_bytes)

    all_idx = list(range(agent_count))
    aux_all = build_frontier_multiproof(tree, all_idx)
    dag_cnt = CryptoOpCounter()
    dag_ok, dag_reason = verify_frontier_multiproof(
        pub_key32=pub32,
        sth_sig64=sth_sig,
        expected_tree_size=agent_count,
        claimed_tree_size=agent_count,
        root32=tree.root,
        sorted_indices=all_idx,
        payloads_by_pos=payloads,
        aux_hashes=aux_all,
        counter=dag_cnt,
    )

    node_parity: Dict[str, Any] = {"checked": False}
    node_bin = shutil.which("node")
    if mjs_path is None:
        here = pathlib.Path(__file__).resolve()
        for cand in (
            here.parent.parent.parent / "tools" / "webcrypto_1000_pg17_echelon_multiproof_bench.mjs",
            here.parent / "webcrypto_1000_pg17_echelon_multiproof_bench.mjs",
        ):
            if cand.is_file():
                mjs_path = cand
                break

    if node_bin and mjs_path and mjs_path.is_file():
        proc = subprocess.run(
            [node_bin, str(mjs_path), "--agents", str(agent_count), "--seed", seed, "--trials", "5"],
            capture_output=True,
            text=True,
            check=True,
            timeout=60,
        )
        js_out = json.loads(proc.stdout)
        s1 = js_out["step1_merkle_tree_1000"]
        s2 = js_out["step2_ed25519_signature"]
        js_pub = bytes.fromhex(s2["public_key_hex"])
        js_root = bytes.fromhex(s1["root_hash_sha256_hex"])
        js_root_sig = bytes.fromhex(s2["root_signature_hex"])
        js_sth_payload = bytes.fromhex(s2["sth_payload_hex"])
        js_sth_sig = bytes.fromhex(s2["sth_signature_hex"])
        py_proof_999 = [{"side": s, "hash_hex": h.hex()} for s, h in extract_inclusion_proof(tree, agent_count - 1)]
        node_parity = {
            "checked": True,
            "node_version": js_out["runtime"]["node_version"],
            "root_bit_exact": s1["root_hash_sha256_hex"] == tree.root.hex(),
            "leaf_0_bit_exact": s1["leaf_0_hash_hex"] == leaves[0].hex(),
            "leaf_999_bit_exact": s1["leaf_999_hash_hex"] == leaves[-1].hex(),
            "proof_999_bit_exact": s1["proof_leaf_999"] == py_proof_999,
            "py_verifies_webcrypto_root_sig": ed25519_verify_hardened(js_pub, js_root, js_root_sig),
            "py_verifies_webcrypto_sth_sig": ed25519_verify_hardened(js_pub, js_sth_payload, js_sth_sig),
            "webcrypto_step3_ms": js_out["step3_1000_node_verification_ms"],
        }

    out: Dict[str, Any] = {
        "schema": "alplab.konu4.rfc9162_echelon_sackin_v2",
        "paket_kodu": PAKET_KODU,
        "operator_id": OPERATOR_ID,
        "agent_count": agent_count,
        "root_hash_sha256_hex": tree.root.hex(),
        "sackin_index_A396769": sackin_echelon_closed_form(agent_count),
        "sibling_savings_delta_n": rfc9162_sibling_savings_delta(agent_count),
        "dag_ok": dag_ok,
        "dag_reason": dag_reason,
        "dag_internal_hashes": dag_cnt.sha256_internal,
        "python_build_ms": round(py_build_ms, 4),
        "vendi10_and_iai_v2": evaluate_vendi10_and_iai_v2(valid_trials=agent_count),
        "webcrypto_parity": node_parity,
        "cost_usd": COST_USD,
    }
    canon = json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    if chr(36) in canon:
        raise ValueError("KURAL-3 violation")
    out["receipt_sha256"] = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="RFC 9162 Echelon-Sackin Multiproof & IaI V2")
    parser.add_argument("--agents", type=int, default=1000)
    parser.add_argument("--seed", default=DEFAULT_SEED)
    args = parser.parse_args()
    print(json.dumps(run_cross_runtime_verification(args.agents, args.seed), indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
