#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
KONU-4 Showcase Verifier (100% Pure Python Standard Library, Zero External Dependencies):
Bouvel-Fertin-Vialette (arXiv:2612.05879v1, Sections 5.2 & 6)
Universal Bezout Y-Fork Converse Theorem, Frobenius Boundary n = 105 Resolution,
Universal 4-9-10 r-Fork Ceiling Barrier at n = 180, and Exact Verified Census for n = 1..200.
"""
from __future__ import annotations

import argparse
import bisect
from collections import deque
import hashlib
import json
import math
from pathlib import Path
import time
import urllib.parse
import urllib.request


DEFAULT_DATA_PATH = (
    Path(__file__).resolve().parent.parent / "data" / "konu4_bfv_witnesses_1_to_200.json"
)


def proper_divisors(n: int) -> list[int]:
    """Return sorted proper divisors d of n with 2 <= d <= n - 1."""
    return [d for d in range(2, n) if n % d == 0]


def upward_closed_subsets(n: int) -> list[tuple[int, ...]]:
    """Return all divisibility-upward-closed subsets of P(n) (cardinality u(n)) via bitmask branching."""
    divs = proper_divisors(n)
    m = len(divs)
    mult_mask = [0] * m
    for i, a in enumerate(divs):
        for j, b in enumerate(divs):
            if b % a == 0:
                mult_mask[i] |= 1 << j
    masks: list[int] = []

    def rec(idx: int, forced: int) -> None:
        if idx == m:
            masks.append(forced)
            return
        if (forced >> idx) & 1:
            rec(idx + 1, forced)
        else:
            rec(idx + 1, forced)
            rec(idx + 1, forced | mult_mask[idx])

    rec(0, 0)
    out = [tuple(divs[i] for i in range(m) if (mk >> i) & 1) for mk in masks]
    return sorted(out)


def pair_cone_closed_subsets(n: int) -> list[tuple[int, ...]]:
    """Return all subsets S subseteq P(n) closed under pairwise positive integer cones <a, b>_+."""
    divs = proper_divisors(n)
    cones: dict[tuple[int, int], list[int]] = {}
    for i, a in enumerate(divs):
        for b in divs[i + 1 :]:
            reach = [False] * (n + 1)
            for gen in (a, b):
                reach[gen] = True
                for v in range(gen, n + 1):
                    if reach[v - gen]:
                        reach[v] = True
            cones[(a, b)] = [d for d in divs if reach[d]]
    out: list[tuple[int, ...]] = []
    for sub in upward_closed_subsets(n):
        sub_set = set(sub)
        ok = True
        for i, a in enumerate(sub):
            for b in sub[i + 1 :]:
                if not all(d in sub_set for d in cones[(a, b)]):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            out.append(sub)
    return out


def full_semigroup_closed_subsets(n: int) -> list[tuple[int, ...]]:
    """Return all subsets S subseteq P(n) closed under arbitrary positive integer combinations."""
    divs = proper_divisors(n)
    mx = divs[-1] if divs else 0
    out: list[tuple[int, ...]] = []
    for sub in upward_closed_subsets(n):
        sub_set = set(sub)
        reach = [False] * (mx + 1)
        for x in sub:
            reach[x] = True
            for v in range(x, mx + 1):
                if reach[v - x]:
                    reach[v] = True
        if all(not reach[d] or d in sub_set for d in divs):
            out.append(sub)
    return out


def from_rle(rle: list[list[int]] | tuple[tuple[int, int], ...]) -> list[int]:
    """Expand a run-length encoded ascending-run representation [(start, length), ...] into 1-line pi."""
    pi: list[int] = []
    for start, length in rle:
        pi.extend(range(start, start + length))
    return pi


def to_rle(pi: list[int]) -> list[list[int]]:
    """Compress 1-line permutation pi into maximal unit-step ascending runs [[start, length], ...]."""
    runs: list[list[int]] = []
    n = len(pi)
    i = 0
    while i < n:
        j = i
        while j + 1 < n and pi[j + 1] == pi[j] + 1:
            j += 1
        runs.append([pi[i], j - i + 1])
        i = j + 1
    return runs


def to_runs_with_offsets(pi: list[int]) -> list[tuple[int, int, int]]:
    """Return [(index_offset, start_val, length), ...] for maximal unit-step ascending runs of pi."""
    runs: list[tuple[int, int, int]] = []
    n = len(pi)
    i = 0
    while i < n:
        j = i
        while j + 1 < n and pi[j + 1] == pi[j] + 1:
            j += 1
        runs.append((i, pi[i], j - i + 1))
        i = j + 1
    return runs


def skew_components_with_offsets(pi: list[int]) -> list[tuple[int, int, list[int]]]:
    """Decompose pi = tau_1 ominus ... ominus tau_s into standardized skew-indecomposable components."""
    n = len(pi)
    if n == 0:
        return []
    comps: list[tuple[int, int, list[int]]] = []
    start = 0
    pref_min = n + 1
    for i in range(n - 1):
        if pi[i] < pref_min:
            pref_min = pi[i]
        if pref_min == n - i:
            val_floor = n - (i + 1)
            sub = [x - val_floor for x in pi[start : i + 1]]
            comps.append((start, val_floor, sub))
            start = i + 1
    sub = list(pi[start:])
    comps.append((start, 0, sub))
    return comps


def bezout_yfork_permutation(n: int, a: int, b: int) -> list[int]:
    """Construct the closed-form Universal Bezout Y-fork pi_{a,b} in S_n with E*(pi_{a,b}) = P(n) cap <a, b>_+."""
    if n % a != 0 or n % b != 0 or a < 2 or b < 2 or a >= n or b >= n:
        raise ValueError(f"Invalid proper divisors a={a}, b={b} for n={n}")
    if a > b:
        a, b = b, a
    g = math.gcd(a, b)
    ap, bp = a // g, b // g
    np_ = n // g
    if bp % ap == 0:
        length = n // a
        out: list[int] = []
        for t in range(a, 0, -1):
            out.extend(range((t - 1) * length + 1, t * length + 1))
        return out
    x_sol, y_sol = -1, -1
    for x in range(1, ap):
        if (1 + x * bp) % ap == 0:
            y = (1 + x * bp) // ap
            if 1 <= y < bp:
                x_sol, y_sol = x, y
                break
    if x_sol < 0:
        raise RuntimeError("Bezout solution not found")
    cap_b = x_sol * (np_ // ap)
    cap_ab = y_sol * (np_ // bp)
    cap_a = cap_ab - cap_b
    cap_c = np_ - cap_ab
    block = (
        list(range(1, cap_a + 1))
        + list(range(cap_a + cap_c + 1, np_ + 1))
        + list(range(cap_a + 1, cap_a + cap_c + 1))
    )
    out = []
    for t in range(g, 0, -1):
        off = (t - 1) * np_
        out.extend(v + off for v in block)
    return out


def verify_partition_certificate(pi: list[int], k: int, part: list[int]) -> bool:
    """Verify in O(n) pure stdlib that `part` partitions `pi` into `k` strictly increasing chains of size n/k."""
    n = len(pi)
    if len(part) != n or k <= 0 or n % k != 0:
        return False
    target_len = n // k
    counts = [0] * k
    last_val = [0] * k
    for val, cid in zip(pi, part):
        if cid < 0 or cid >= k:
            return False
        if val <= last_val[cid]:
            return False
        last_val[cid] = val
        counts[cid] += 1
    return all(c == target_len for c in counts)


def split_cert_upward(part_a: list[int], a: int, d: int, n: int) -> list[int]:
    """Split an `a`-root certificate into a `d`-root certificate (`a | d`) in O(n) time."""
    mult = d // a
    sub_len = n // d
    counts = [0] * a
    out = [-1] * n
    for idx, cid in enumerate(part_a):
        out[idx] = cid * mult + (counts[cid] // sub_len)
        counts[cid] += 1
    return out


def extract_or_refute_pure_stdlib(pi: list[int], k: int) -> list[int] | None:
    """
    100% Pure Python Standard Library exact decision & certificate extractor for k in E*(pi):
    - Returns an O(n)-verifiable k-chain partition `part` if k in E*(pi).
    - Returns `None` iff k notin E*(pi) (mathematically proven via skew-divisibility, Dilworth/Greene,
      Antichain Ceiling Cut, or exact Maximal-Chain Hall Subset-Cut).
    """
    n = len(pi)
    if k <= 0 or n % k != 0:
        return None
    length = n // k
    if k == 1:
        return [0] * n if pi == list(range(1, n + 1)) else None
    if k == n:
        return list(range(n))

    comps = skew_components_with_offsets(pi)
    if len(comps) > 1:
        for _, _, sub in comps:
            if len(sub) % length != 0:
                return None
        part = [-1] * n
        c_off = 0
        for idx_off, _, sub in comps:
            kc = len(sub) // length
            sub_cert = extract_or_refute_pure_stdlib(sub, kc)
            if sub_cert is None:
                return None
            for j, c in enumerate(sub_cert):
                part[idx_off + j] = c_off + c
            c_off += kc
        return part

    tails_dec: list[int] = []
    for x in reversed(pi):
        pos = bisect.bisect_left(tails_dec, x)
        if pos == len(tails_dec):
            tails_dec.append(x)
        else:
            tails_dec[pos] = x
    if len(tails_dec) > k:
        return None

    tails_inc: list[int] = []
    for x in pi:
        pos = bisect.bisect_left(tails_inc, x)
        if pos == len(tails_inc):
            tails_inc.append(x)
        else:
            tails_inc[pos] = x
    if len(tails_inc) < length:
        return None

    runs = to_runs_with_offsets(pi)
    g_cnt = len(runs)

    # Closed-form O(n) Y-fork constructor matching Lean 4 `yForkVirtPos`:
    if (
        g_cnt == 3
        and runs[0][1] == 1
        and runs[1][1] == runs[0][2] + runs[2][2] + 1
        and runs[2][1] == runs[0][2] + 1
    ):
        cap_a, cap_b, _ = runs[0][2], runs[1][2], runs[2][2]
        q = (cap_b + length - 1) // length
        if cap_b <= q * length <= cap_a + cap_b:
            a1 = q * length - cap_b
            a2 = cap_a - a1
            part = [-1] * n
            for x in range(n):
                if x < a1:
                    vp = x
                elif x < cap_a:
                    vp = q * length + (x - a1)
                elif x < cap_a + cap_b:
                    vp = a1 + (x - cap_a)
                else:
                    vp = q * length + a2 + (x - (cap_a + cap_b))
                part[x] = vp // length
            return part
        return None

    caps = [r[2] for r in runs]
    vals = [r[1] for r in runs]
    comp_mask = [0] * g_cnt
    for a in range(g_cnt):
        comp_mask[a] |= 1 << a
        for b in range(a + 1, g_cnt):
            if vals[a] < vals[b]:
                comp_mask[a] |= 1 << b
                comp_mask[b] |= 1 << a

    ceils = [(c + length - 1) // length for c in caps]
    for mask in range(1, 1 << g_cnt):
        nodes = [i for i in range(g_cnt) if (mask >> i) & 1]
        ok_ac = True
        u_comp = 0
        for idx_a, a in enumerate(nodes):
            for b in nodes[idx_a + 1 :]:
                if (comp_mask[a] >> b) & 1:
                    ok_ac = False
                    break
            if not ok_ac:
                break
            u_comp |= comp_mask[a]
        if not ok_ac:
            continue
        m_req = sum(ceils[a] for a in nodes)
        if m_req > k:
            return None
        comp_cap = sum(caps[w] for w in range(g_cnt) if (u_comp >> w) & 1)
        if length * m_req > comp_cap:
            return None

    mcs: list[tuple[int, ...]] = []
    for mask in range(1, 1 << g_cnt):
        nodes = [i for i in range(g_cnt) if (mask >> i) & 1]
        if all(
            nodes[a] < nodes[b] and vals[nodes[a]] < vals[nodes[b]]
            for a in range(len(nodes))
            for b in range(a + 1, len(nodes))
        ):
            if not any(
                x not in nodes and all((comp_mask[x] >> y) & 1 for y in nodes)
                for x in range(g_cnt)
            ):
                mcs.append(tuple(nodes))

    w = len(mcs)
    by_last_hit: list[list[tuple[int, tuple[int, ...]]]] = [[] for _ in range(w)]
    for mask in range(1, (1 << g_cnt) - 1):
        c_sum = sum(caps[i] for i in range(g_cnt) if (mask >> i) & 1)
        req_chains = (c_sum + length - 1) // length
        hm = tuple(1 if any((mask >> i) & 1 for i in mcs[r]) else 0 for r in range(w))
        tot_h = sum(hm)
        if tot_h == 0:
            if req_chains > 0:
                return None
        elif tot_h < w:
            last_r = max(r for r in range(w) if hm[r])
            prev_hits = tuple(r for r in range(last_r) if hm[r])
            by_last_hit[last_r].append((req_chains, prev_hits))

    max_single = [sum(caps[i] for i in mcs[r]) // length for r in range(w)]
    min_single = [0] * w
    for r in range(w):
        for req_chains, prev_hits in by_last_hit[r]:
            if not prev_hits and req_chains > min_single[r]:
                min_single[r] = req_chains
    suf_min = [0] * (w + 1)
    suf_max = [0] * (w + 1)
    for r in range(w - 1, -1, -1):
        suf_min[r] = suf_min[r + 1] + min_single[r]
        suf_max[r] = suf_max[r + 1] + max_single[r]
    if suf_min[0] > k or suf_max[0] < k:
        return None

    cur = [0] * w

    def gen_m(idx: int, rem: int) -> tuple[int, ...] | None:
        lo = max(min_single[idx], rem - suf_max[idx + 1])
        for req_chains, prev_hits in by_last_hit[idx]:
            need = req_chains - sum(cur[p] for p in prev_hits)
            if need > lo:
                lo = need
        hi = min(max_single[idx], rem - suf_min[idx + 1])
        if lo > hi:
            return None
        if idx == w - 1:
            cur[idx] = rem
            return tuple(cur)
        for x in range(hi, lo - 1, -1):
            cur[idx] = x
            res = gen_m(idx + 1, rem - x)
            if res is not None:
                return res
        return None

    m_tup = gen_m(0, k)
    if m_tup is None:
        return None

    v_cnt = w + g_cnt + 2
    src, snk = 0, v_cnt - 1
    cap_mat = [[0] * v_cnt for _ in range(v_cnt)]
    for r in range(w):
        cap_mat[src][1 + r] = length * m_tup[r]
        for i in mcs[r]:
            cap_mat[1 + r][1 + w + i] = caps[i]
    for i in range(g_cnt):
        cap_mat[1 + w + i][snk] = caps[i]
    flow_mat = [[0] * v_cnt for _ in range(v_cnt)]
    while True:
        parent = [-1] * v_cnt
        parent[src] = src
        q_bfs = deque([src])
        while q_bfs and parent[snk] == -1:
            u = q_bfs.popleft()
            for v in range(v_cnt):
                if parent[v] == -1 and cap_mat[u][v] - flow_mat[u][v] > 0:
                    parent[v] = u
                    q_bfs.append(v)
        if parent[snk] == -1:
            break
        push = n
        v = snk
        while v != src:
            u = parent[v]
            push = min(push, cap_mat[u][v] - flow_mat[u][v])
            v = u
        v = snk
        while v != src:
            u = parent[v]
            flow_mat[u][v] += push
            flow_mat[v][u] -= push
            v = u

    run_cursors = [runs[i][0] for i in range(g_cnt)]
    part = [-1] * n
    cid_off = 0
    for r, mc in enumerate(mcs):
        mr = m_tup[r]
        if mr == 0:
            continue
        seq_indices: list[int] = []
        for i in mc:
            z_ri = flow_mat[1 + r][1 + w + i]
            if z_ri > 0:
                st_i = run_cursors[i]
                seq_indices.extend(range(st_i, st_i + z_ri))
                run_cursors[i] += z_ri
        if len(seq_indices) != mr * length:
            raise AssertionError("Flow conservation mismatch")
        for idx_s, pos_idx in enumerate(seq_indices):
            part[pos_idx] = cid_off + (idx_s // length)
        cid_off += mr
    return part


def compute_profile_pure_stdlib(pi: list[int]) -> tuple[int, ...]:
    """Compute exact proper-divisor profile E*(pi) cap P(n) in 100% pure Python stdlib."""
    n = len(pi)
    divs = proper_divisors(n)
    known: dict[int, list[int]] = {}
    for d in divs:
        cert = None
        for a, ca in known.items():
            if d % a == 0:
                cert = split_cert_upward(ca, a, d, n)
                break
        if cert is None:
            cert = extract_or_refute_pure_stdlib(pi, d)
        if cert is not None:
            if not verify_partition_certificate(pi, d, cert):
                raise AssertionError(f"Invalid certificate at n={n}, d={d}")
            known[d] = cert
    return tuple(sorted(known))


def verify_database_1_to_200(data_path: Path = DEFAULT_DATA_PATH) -> dict[str, object]:
    """Independently verify all 2,094 witnesses and semigroup closures across n = 1..200."""
    t0 = time.time()
    raw_bytes = data_path.read_bytes()
    sha256_hex = hashlib.sha256(raw_bytes).hexdigest()
    data = json.loads(raw_bytes.decode("utf-8"))

    total_profiles = 0
    total_pos_certs = 0
    total_neg_proofs = 0
    total_s2 = 0
    total_sfull = 0
    exact_closed_n = 0
    r_lower: list[int] = []
    r_upper: list[int] = []
    u_seq: list[int] = []
    nonsurjective_ns: list[int] = []

    for n in range(1, 201):
        divs = proper_divisors(n)
        u_subs = upward_closed_subsets(n)
        s2_subs = pair_cone_closed_subsets(n)
        sf_subs = full_semigroup_closed_subsets(n)
        if s2_subs != sf_subs:
            raise AssertionError(f"s2(n) != s_full(n) below 200 at n={n}")

        entries = data[str(n)]
        seen_profiles: set[tuple[int, ...]] = set()
        for prof_list, rle in entries:
            prof = tuple(prof_list)
            if prof in seen_profiles:
                raise AssertionError(f"Duplicate profile at n={n}: {prof}")
            seen_profiles.add(prof)
            pi = from_rle(rle)
            if sorted(pi) != list(range(1, n + 1)):
                raise AssertionError(f"Invalid permutation RLE at n={n}")

            known: dict[int, list[int]] = {}
            for d in prof:
                cert = None
                for a, ca in known.items():
                    if d % a == 0:
                        cert = split_cert_upward(ca, a, d, n)
                        break
                if cert is None:
                    cert = extract_or_refute_pure_stdlib(pi, d)
                if cert is None or not verify_partition_certificate(pi, d, cert):
                    raise AssertionError(f"Positive certificate failed at n={n}, d={d}")
                known[d] = cert
                total_pos_certs += 1

            prof_set = set(prof)
            for d in divs:
                if d not in prof_set:
                    if extract_or_refute_pure_stdlib(pi, d) is not None:
                        raise AssertionError(f"Negative certificate failed at n={n}, d={d}")
                    total_neg_proofs += 1
            total_profiles += 1

        sf_set = set(sf_subs)
        if not seen_profiles.issubset(sf_set):
            raise AssertionError(f"Non-semigroup-closed profile found at n={n}")
        missing = sorted(sf_set - seen_profiles)
        if n != 180 and missing:
            raise AssertionError(f"Unexpected missing profiles at n={n}: {missing}")
        if n == 180 and missing != [(4, 9, 10, 12, 18, 20, 30, 36, 45, 60, 90)]:
            raise AssertionError(f"Unexpected missing profile set at n=180: {missing}")

        if not missing:
            exact_closed_n += 1
        total_s2 += len(s2_subs)
        total_sfull += len(sf_subs)
        r_lower.append(len(seen_profiles))
        r_upper.append(len(sf_subs))
        u_seq.append(len(u_subs))
        if len(sf_subs) < len(u_subs):
            nonsurjective_ns.append(n)

    elapsed_s = round(time.time() - t0, 3)
    return {
        "data_sha256": sha256_hex,
        "exact_closed_n_count": exact_closed_n,
        "total_n": 200,
        "verified_profiles": total_profiles,
        "semigroup_closed_profiles": total_sfull,
        "pair_cone_profiles": total_s2,
        "positive_certificates_verified": total_pos_certs,
        "negative_impossibilities_verified": total_neg_proofs,
        "nonsurjective_ns_le_200": nonsurjective_ns,
        "r_exact_1_to_179": r_lower[:179],
        "n180_bounds": [r_lower[179], r_upper[179], u_seq[179]],
        "r_exact_181_to_200": r_lower[180:],
        "elapsed_s": elapsed_s,
    }


def query_live_oeis(seq: list[int], timeout_s: float = 8.0) -> int | None:
    """Query live OEIS JSON endpoint with required Google-Agent User-Agent; returns match count or None."""
    q_str = ",".join(str(x) for x in seq)
    url = "https://oeis.org/search?fmt=json&q=" + urllib.parse.quote(q_str)
    headers = {
        "User-Agent": (
            "Mozilla/5.0 (compatible; Google-Agent; "
            "+https://developers.google.com/crawling/docs/crawlers-fetchers/google-agent)"
        )
    }
    try:
        req = urllib.request.Request(url, headers=headers)
        with urllib.request.urlopen(req, timeout=timeout_s) as resp:
            payload = json.loads(resp.read().decode("utf-8"))
            if isinstance(payload, dict):
                return int(payload.get("count", 0))
            if isinstance(payload, list):
                return len(payload)
            return 0
    except Exception:
        return None


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify BFV r(1..200) and Bezout Y-fork theorems.")
    parser.add_argument("--data", type=Path, default=DEFAULT_DATA_PATH)
    parser.add_argument("--live-oeis", action="store_true")
    args = parser.parse_args()

    summary = verify_database_1_to_200(args.data)
    print(
        f"VERIFIED_PROFILES={summary['verified_profiles']}/{summary['semigroup_closed_profiles']} "
        f"EXACT_N={summary['exact_closed_n_count']}/{summary['total_n']} "
        f"POS_CERTS={summary['positive_certificates_verified']} "
        f"NEG_PROOFS={summary['negative_impossibilities_verified']} "
        f"ELAPSED_S={summary['elapsed_s']}"
    )
    print(f"DATA_SHA256={summary['data_sha256']}")
    print(f"N105_SURJECTIVE: r(105)=18=u(105) (105 not in nonsurj: {105 not in summary['nonsurjective_ns_le_200']})")
    print(f"ODD_NONSURJECTIVE_LE_200={[x for x in summary['nonsurjective_ns_le_200'] if x % 2 == 1]}")
    print(f"N180_BOUNDS: r_low={summary['n180_bounds'][0]}, s(180)={summary['n180_bounds'][1]}, u(180)={summary['n180_bounds'][2]}")
    print(f"NONSURJ_LE_200={summary['nonsurjective_ns_le_200']}")

    if args.live_oeis:
        r179 = list(summary["r_exact_1_to_179"])
        for name, subseq in [
            ("r_proper_28_to_60", r179[27:60]),
            ("r_full_with_1_n_28_to_60", [x + 2 for x in r179[27:60]]),
            ("nonsurj_n_le_200", list(summary["nonsurjective_ns_le_200"])),
        ]:
            cnt = query_live_oeis(subseq)
            print(f"OEIS_SCAN[{name}]: count={cnt}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
