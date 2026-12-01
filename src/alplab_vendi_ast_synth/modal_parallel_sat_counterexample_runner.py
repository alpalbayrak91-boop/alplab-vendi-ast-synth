# SPDX-License-Identifier: MIT
"""Zero-dependency Modal serverless parallel SAT & Python counterexample runner.

Offloads Cube-and-Conquer SAT shards, Ramsey R(3, k) circulant/bicirculant
counterexample scans, and AST rewrite counterexample fuzzing to Modal's
Starter free tier (30.00 USD/month card-verified, 5.00 USD/month strict
zero-card base) via standard @app.function().starmap() while enforcing
exact integer micro-USD cost guards and zero alp-bulut CPU overload.

All currency values are expressed strictly in integer micro-USD (1.00 USD =
1,000,000 micro-USD) or USD text (zero ASCII 36 characters).
"""

from __future__ import annotations

import hashlib
import itertools
import json
import math
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Tuple

# Official Modal Starter pricing rates (https://modal.com/pricing, verified 2026-12-01):
# Standard Function CPU: 0.0000131 USD / physical core / second = 13,100 nano-USD / core-sec
# Standard Function Memory: 0.00000222 USD / GiB / second = 2,220 nano-USD / GiB-sec
MODAL_CPU_NANO_USD_PER_CORE_SEC = 13_100
MODAL_MEM_NANO_USD_PER_GIB_SEC = 2_220

MODAL_STARTER_MAX_CONTAINERS = 250
MODAL_STARTER_MAX_GPUS = 10
MODAL_STARTER_MONTHLY_CREDIT_MICRO_USD = 30_000_000
MODAL_STARTER_SOFT_CAP_MICRO_USD = 25_000_000
MODAL_ZERO_CARD_MONTHLY_CREDIT_MICRO_USD = 5_000_000
MODAL_ZERO_CARD_SOFT_CAP_MICRO_USD = 4_500_000


class ModalPolicyViolation(RuntimeError):
    """Raised when a Modal dispatch violates zero-cash or cost-multiplier rules."""


@dataclass(frozen=True)
class ModalBudgetPolicy:
    """Fail-closed policy guard for Modal Starter serverless fan-out."""

    strict_zero_card: bool = True
    month_spent_micro_usd: int = 0
    max_containers: int = 32
    cpu_cores_per_container: float = 1.0
    memory_mib_per_container: int = 512
    timeout_seconds: int = 60
    shared_endpoint: bool = False
    sandbox_mode: bool = False
    non_preemptible: bool = False
    region_pinned: bool = False

    @property
    def monthly_credit_micro_usd(self) -> int:
        if self.strict_zero_card:
            return MODAL_ZERO_CARD_MONTHLY_CREDIT_MICRO_USD
        return MODAL_STARTER_MONTHLY_CREDIT_MICRO_USD

    @property
    def soft_cap_micro_usd(self) -> int:
        if self.strict_zero_card:
            return MODAL_ZERO_CARD_SOFT_CAP_MICRO_USD
        return MODAL_STARTER_SOFT_CAP_MICRO_USD


def estimate_shard_micro_usd(
    cpu_cores: float,
    memory_mib: int,
    duration_seconds: float,
) -> int:
    """Return conservative ceiling micro-USD cost for one standard Modal Function shard."""
    if cpu_cores <= 0 or memory_mib <= 0 or duration_seconds < 0:
        raise ValueError("cpu_cores and memory_mib must be positive; duration non-negative")
    cpu_nano = cpu_cores * duration_seconds * MODAL_CPU_NANO_USD_PER_CORE_SEC
    mem_gib = memory_mib / 1024.0
    mem_nano = mem_gib * duration_seconds * MODAL_MEM_NANO_USD_PER_GIB_SEC
    total_nano = cpu_nano + mem_nano
    return int(math.ceil(total_nano / 1000.0))


def assert_modal_dispatch_safe(
    policy: ModalBudgetPolicy,
    num_shards: int,
    est_seconds_per_shard: Optional[float] = None,
) -> Dict[str, Any]:
    """Validate Modal dispatch against all zero-cash and multiplier traps.

    Blocks:
      1. Modal Shared Endpoints (excluded from free credits since 2026-09-01).
      2. Modal Sandboxes (3x CPU/RAM multiplier).
      3. Non-preemptible execution (3x multiplier).
      4. Region pinning (1.15x to 1.75x multiplier).
      5. Concurrency exceeding Modal Starter limit (250 containers).
      6. Projected micro-USD spend exceeding monthly soft cap.
    """
    if num_shards <= 0:
        raise ModalPolicyViolation("BLOCKED: num_shards must be >= 1")
    if policy.shared_endpoint:
        raise ModalPolicyViolation(
            "BLOCKED: Modal Shared Endpoints are excluded from free credits since 2026-09-01"
        )
    if policy.sandbox_mode:
        raise ModalPolicyViolation(
            "BLOCKED: Modal Sandbox mode carries a 3x CPU/RAM multiplier; use @app.function()"
        )
    if policy.non_preemptible:
        raise ModalPolicyViolation(
            "BLOCKED: Non-preemptible mode carries a 3x multiplier; batch SAT shards are retryable"
        )
    if policy.region_pinned:
        raise ModalPolicyViolation(
            "BLOCKED: Region pinning carries a 1.15x-1.75x multiplier; omit region pinning"
        )
    if policy.max_containers < 1 or policy.max_containers > MODAL_STARTER_MAX_CONTAINERS:
        raise ModalPolicyViolation(
            f"BLOCKED: max_containers={policy.max_containers} outside 1..{MODAL_STARTER_MAX_CONTAINERS}"
        )
    if policy.month_spent_micro_usd < 0:
        raise ModalPolicyViolation("BLOCKED: month_spent_micro_usd cannot be negative")

    sec = float(policy.timeout_seconds if est_seconds_per_shard is None else est_seconds_per_shard)
    per_shard_micro = estimate_shard_micro_usd(
        cpu_cores=policy.cpu_cores_per_container,
        memory_mib=policy.memory_mib_per_container,
        duration_seconds=sec,
    )
    projected_micro = per_shard_micro * num_shards
    total_after = policy.month_spent_micro_usd + projected_micro
    if total_after > policy.soft_cap_micro_usd:
        raise ModalPolicyViolation(
            f"BLOCKED: projected spend {total_after} micro-USD exceeds soft cap "
            f"{policy.soft_cap_micro_usd} micro-USD"
        )

    return {
        "safe": True,
        "num_shards": num_shards,
        "per_shard_est_micro_usd": per_shard_micro,
        "projected_batch_micro_usd": projected_micro,
        "remaining_soft_cap_micro_usd": policy.soft_cap_micro_usd - total_after,
        "monthly_credit_micro_usd": policy.monthly_credit_micro_usd,
        "effective_containers": min(policy.max_containers, num_shards),
    }


# ---------------------------------------------------------------------------
# Task Family A: Zero-Dependency Cube-and-Conquer Parallel SAT Engine
# ---------------------------------------------------------------------------


def verify_cnf_model(clauses: Sequence[Sequence[int]], model: Dict[int, bool]) -> bool:
    """Independently verify that a boolean assignment satisfies every CNF clause."""
    for clause in clauses:
        satisfied = False
        for lit in clause:
            var = abs(lit)
            val = model.get(var, False)
            if (lit > 0 and val) or (lit < 0 and not val):
                satisfied = True
                break
        if not satisfied:
            return False
    return True


def _simplify_cnf(
    clauses: List[List[int]],
    assignment: Dict[int, bool],
    unit_queue: List[int],
) -> Optional[List[List[int]]]:
    """Iterative unit propagation returning simplified clauses or None on conflict."""
    cur = clauses
    while unit_queue:
        lit = unit_queue.pop()
        var = abs(lit)
        val = lit > 0
        if var in assignment:
            if assignment[var] != val:
                return None
            continue
        assignment[var] = val
        next_clauses: List[List[int]] = []
        neg_lit = -lit
        for clause in cur:
            if lit in clause:
                continue
            if neg_lit in clause:
                reduced = [x for x in clause if x != neg_lit]
                if not reduced:
                    return None
                if len(reduced) == 1:
                    unit_queue.append(reduced[0])
                next_clauses.append(reduced)
            else:
                next_clauses.append(clause)
        cur = next_clauses
    return cur


def solve_cnf_dpll(
    num_vars: int,
    clauses: Sequence[Sequence[int]],
    assumptions: Sequence[int] = (),
) -> Tuple[bool, Optional[Dict[int, bool]], int]:
    """Deterministic DPLL SAT solver with unit propagation and pure-literal elimination.

    Returns (is_sat, verified_model_or_none, branching_nodes).
    """
    nodes = 0
    base_clauses = [list(c) for c in clauses]
    for c in base_clauses:
        if not c:
            return False, None, 0

    init_assign: Dict[int, bool] = {}
    init_units: List[int] = list(assumptions)
    for c in base_clauses:
        if len(c) == 1:
            init_units.append(c[0])

    simplified = _simplify_cnf(base_clauses, init_assign, init_units)
    if simplified is None:
        return False, None, 0

    def _dpll(cur_clauses: List[List[int]], assign: Dict[int, bool]) -> Optional[Dict[int, bool]]:
        nonlocal nodes
        if not cur_clauses:
            full_model = {v: assign.get(v, False) for v in range(1, num_vars + 1)}
            return full_model

        # Pure literal elimination
        pos_seen = set()
        neg_seen = set()
        for c in cur_clauses:
            for lit in c:
                if lit > 0:
                    pos_seen.add(lit)
                else:
                    neg_seen.add(-lit)
        pure_units: List[int] = []
        for v in pos_seen - neg_seen:
            if v not in assign:
                pure_units.append(v)
        for v in neg_seen - pos_seen:
            if v not in assign:
                pure_units.append(-v)
        if pure_units:
            new_assign = dict(assign)
            reduced = _simplify_cnf(cur_clauses, new_assign, pure_units)
            if reduced is None:
                return None
            return _dpll(reduced, new_assign)

        # Choose variable from shortest clause (MOM-style deterministic tie-break)
        min_len = min(len(c) for c in cur_clauses)
        freq: Dict[int, int] = {}
        for c in cur_clauses:
            if len(c) == min_len:
                for lit in c:
                    v = abs(lit)
                    freq[v] = freq.get(v, 0) + 1
        branch_var = max(sorted(freq.keys()), key=lambda v: freq[v])
        nodes += 1

        for branch_lit in (branch_var, -branch_var):
            next_assign = dict(assign)
            reduced = _simplify_cnf(cur_clauses, next_assign, [branch_lit])
            if reduced is not None:
                res = _dpll(reduced, next_assign)
                if res is not None:
                    return res
        return None

    model = _dpll(simplified, init_assign)
    if model is not None:
        if not verify_cnf_model(clauses, model):
            raise AssertionError("Internal SAT solver produced invalid model")
        return True, model, nodes
    return False, None, nodes


def partition_cnf_cubes(
    num_vars: int,
    clauses: Sequence[Sequence[int]],
    cube_depth: int,
) -> List[List[int]]:
    """Partition a CNF formula into 2**cube_depth disjoint assumption cubes."""
    if cube_depth < 0:
        raise ValueError("cube_depth must be >= 0")
    if cube_depth == 0:
        return [[]]
    freq: Dict[int, int] = {v: 0 for v in range(1, num_vars + 1)}
    for c in clauses:
        for lit in c:
            v = abs(lit)
            if v in freq:
                freq[v] += 1
    ranked_vars = sorted(freq.keys(), key=lambda v: (-freq[v], v))
    chosen = ranked_vars[: min(cube_depth, len(ranked_vars))]
    cubes: List[List[int]] = []
    for bits in itertools.product((True, False), repeat=len(chosen)):
        cubes.append([v if b else -v for v, b in zip(chosen, bits)])
    return cubes


def encode_schur_cnf(n: int, colors: int = 2) -> Tuple[int, List[List[int]]]:
    """Encode 2-coloring of {1..n} with no monochromatic x + y = z (Schur S(2)=4)."""
    if colors != 2:
        raise ValueError("This compact encoder supports 2-coloring (variables 1..n)")
    clauses: List[List[int]] = []
    for x in range(1, n + 1):
        for y in range(x, n + 1):
            z = x + y
            if z <= n:
                # Not all True and not all False
                clauses.append([-x, -y, -z])
                clauses.append([x, y, z])
    return n, clauses


def encode_vdw_cnf(n: int, k: int = 3) -> Tuple[int, List[List[int]]]:
    """Encode 2-coloring of {1..n} with no monochromatic k-term AP (W(3,3)=9)."""
    clauses: List[List[int]] = []
    for a in range(1, n + 1):
        for d in range(1, n + 1):
            terms = [a + j * d for j in range(k)]
            if terms[-1] <= n:
                clauses.append([-t for t in terms])
                clauses.append([t for t in terms])
    return n, clauses


def encode_pigeonhole_cnf(pigeons: int, holes: int) -> Tuple[int, List[List[int]]]:
    """Encode PHP(pigeons, holes): pigeons placed into holes with at most one per hole."""
    def var_id(p: int, h: int) -> int:
        return p * holes + h + 1

    clauses: List[List[int]] = []
    for p in range(pigeons):
        clauses.append([var_id(p, h) for h in range(holes)])
    for h in range(holes):
        for p1 in range(pigeons):
            for p2 in range(p1 + 1, pigeons):
                clauses.append([-var_id(p1, h), -var_id(p2, h)])
    return pigeons * holes, clauses


def solve_sat_cube_shard(shard: Dict[str, Any]) -> Dict[str, Any]:
    """Execute one Cube-and-Conquer SAT shard (pure function suitable for Modal .starmap())."""
    t0 = time.perf_counter()
    num_vars = int(shard["num_vars"])
    clauses = shard["clauses"]
    cube = shard["cube"]
    sat, model, nodes = solve_cnf_dpll(num_vars, clauses, assumptions=cube)
    elapsed = time.perf_counter() - t0
    return {
        "shard_id": shard["shard_id"],
        "benchmark": shard["benchmark"],
        "cube": list(cube),
        "sat": sat,
        "model": model,
        "nodes": nodes,
        "elapsed_sec": round(elapsed, 6),
    }


# ---------------------------------------------------------------------------
# Task Family B: Parallel Python Counterexample Scanners (Ramsey + AST)
# ---------------------------------------------------------------------------


def make_circulant_graph(n: int, diffs: Sequence[int]) -> List[int]:
    """Build bitmask adjacency list for circulant graph on Z_n."""
    adj = [0] * n
    for i in range(n):
        for d in diffs:
            j = (i + d) % n
            if j != i:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def make_bicirculant_graph(
    m: int,
    diffs_a: Sequence[int],
    diffs_b: Sequence[int],
    cross_c: Sequence[int],
) -> List[int]:
    """Build bitmask adjacency list for 2-circulant graph over Z_m x {0, 1}."""
    adj = [0] * (2 * m)
    for i in range(m):
        for d in diffs_a:
            j = (i + d) % m
            if j != i:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        for d in diffs_b:
            j = (i + d) % m
            if j != i:
                u, v = m + i, m + j
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        for c in cross_c:
            v = m + ((i + c) % m)
            adj[i] |= 1 << v
            adj[v] |= 1 << i
    return adj


def is_bicirculant_triangle_free(
    m: int,
    diffs_a: Sequence[int],
    diffs_b: Sequence[int],
    cross_c: Sequence[int],
) -> bool:
    """Algebraic O(|A|^2 + |B|^2 + |C|^2) triangle-freeness test on Z_m x {0, 1}."""
    sa = set()
    for d in diffs_a:
        r = d % m
        if r == 0:
            return False
        sa.add(r)
        sa.add((m - r) % m)
    sb = set()
    for d in diffs_b:
        r = d % m
        if r == 0:
            return False
        sb.add(r)
        sb.add((m - r) % m)
    sc = {c % m for c in cross_c}

    for x in sa:
        for y in sa:
            if (x + y) % m in sa:
                return False
    for x in sb:
        for y in sb:
            if (x + y) % m in sb:
                return False
    for c1 in sc:
        for c2 in sc:
            diff = (c1 - c2) % m
            if diff in sa or diff in sb:
                return False
    return True


def is_graph_triangle_free(adj: Sequence[int]) -> bool:
    """Exact bitmask check for K_3-freeness."""
    n = len(adj)
    for u in range(n):
        nu = adj[u]
        rem = nu >> (u + 1)
        v = u + 1
        while rem:
            lsb = rem & -rem
            step = lsb.bit_length() - 1
            v += step
            if nu & adj[v]:
                return False
            rem >>= step + 1
            v += 1
    return True


def has_independent_set_of_size(adj: Sequence[int], k: int) -> Tuple[bool, Optional[List[int]]]:
    """Exact bitmask Bron-Kerbosch search for an independent set of size >= k."""
    n = len(adj)
    full = (1 << n) - 1
    comp = [full ^ int(adj[i]) ^ (1 << i) for i in range(n)]
    witness_mask: Optional[int] = None

    def bk(r_mask: int, r_size: int, p_mask: int, x_mask: int) -> bool:
        nonlocal witness_mask
        if r_size >= k:
            witness_mask = r_mask
            return True
        if r_size + p_mask.bit_count() < k:
            return False
        if p_mask == 0:
            return False
        ux = p_mask | x_mask
        pivot = -1
        max_d = -1
        tmp = ux
        while tmp:
            lsb = tmp & -tmp
            w = lsb.bit_length() - 1
            d = (p_mask & comp[w]).bit_count()
            if d > max_d:
                max_d = d
                pivot = w
            tmp ^= lsb
        cands = p_mask & ~comp[pivot]
        while cands:
            lsb = cands & -cands
            w = lsb.bit_length() - 1
            if bk(r_mask | lsb, r_size + 1, p_mask & comp[w], x_mask & comp[w]):
                return True
            p_mask ^= lsb
            x_mask |= lsb
            cands ^= lsb
        return False

    found = bk(0, 0, full, 0)
    if not found or witness_mask is None:
        return False, None
    verts = [i for i in range(n) if (witness_mask >> i) & 1]
    return True, verts


def run_ramsey_bicirculant_shard(shard: Dict[str, Any]) -> Dict[str, Any]:
    """Scan one disjoint shard of Z_m x {0, 1} bicirculant Ramsey R(3, k) candidates."""
    t0 = time.perf_counter()
    m = int(shard["m"])
    k = int(shard["k"])
    candidates = shard["candidates"]
    tested = 0
    triangle_free_count = 0
    witnesses: List[Dict[str, Any]] = []

    for diffs_a, diffs_b, cross_c in candidates:
        tested += 1
        if not is_bicirculant_triangle_free(m, diffs_a, diffs_b, cross_c):
            continue
        triangle_free_count += 1
        adj = make_bicirculant_graph(m, diffs_a, diffs_b, cross_c)
        has_ik, _ = has_independent_set_of_size(adj, k)
        if not has_ik:
            witnesses.append(
                {
                    "n": 2 * m,
                    "k": k,
                    "diffs_a": list(diffs_a),
                    "diffs_b": list(diffs_b),
                    "cross_c": list(cross_c),
                }
            )
    elapsed = time.perf_counter() - t0
    return {
        "shard_id": shard["shard_id"],
        "tested": tested,
        "triangle_free_count": triangle_free_count,
        "witnesses": witnesses,
        "elapsed_sec": round(elapsed, 6),
    }


def run_ast_rewrite_counterexample_shard(shard: Dict[str, Any]) -> Dict[str, Any]:
    """Search a disjoint bounded domain shard for counterexamples to candidate AST rewrites.

    Tests two algebraic rewrites across (a, b) in [lo, hi] x [1, max_b]:
      1. sound_xor_add:   (a ^ b) + 2 * (a & b) == a + b   (must hold universally)
      2. unsound_div_mul: (a // b) * b == a                (counterexample when a % b != 0)
    """
    t0 = time.perf_counter()
    lo = int(shard["a_lo"])
    hi = int(shard["a_hi"])
    max_b = int(shard["max_b"])
    sound_violations = 0
    unsound_first_cex: Optional[Dict[str, int]] = None
    pairs_checked = 0

    for a in range(lo, hi + 1):
        for b in range(1, max_b + 1):
            pairs_checked += 1
            if (a ^ b) + 2 * (a & b) != a + b:
                sound_violations += 1
            if unsound_first_cex is None and (a // b) * b != a:
                unsound_first_cex = {"a": a, "b": b, "lhs": (a // b) * b, "rhs": a}

    elapsed = time.perf_counter() - t0
    return {
        "shard_id": shard["shard_id"],
        "pairs_checked": pairs_checked,
        "sound_xor_add_violations": sound_violations,
        "unsound_div_mul_counterexample": unsound_first_cex,
        "elapsed_sec": round(elapsed, 6),
    }


# ---------------------------------------------------------------------------
# Dual-Mode Dispatcher: Local Deterministic Pool + Modal Serverless .starmap()
# ---------------------------------------------------------------------------


def dispatch_shards_local(
    worker_fn: Callable[[Dict[str, Any]], Dict[str, Any]],
    shards: Sequence[Dict[str, Any]],
    max_workers: int = 4,
) -> List[Dict[str, Any]]:
    """Execute shards locally with deterministic shard-id ordering."""
    if max_workers <= 1 or len(shards) <= 1:
        results = [worker_fn(s) for s in shards]
    else:
        with ThreadPoolExecutor(max_workers=min(max_workers, len(shards))) as pool:
            results = list(pool.map(worker_fn, shards))
    results.sort(key=lambda r: int(r["shard_id"]))
    return results


def build_modal_app(policy: ModalBudgetPolicy) -> Any:
    """Construct a Modal App with standard @app.function() workers (no Sandbox 3x trap).

    Requires the `modal` package and authenticated Modal token (~/.modal.toml or
    MODAL_TOKEN_ID / MODAL_TOKEN_SECRET). Raises ImportError if `modal` is absent.
    """
    import modal  # type: ignore[import-not-found]

    image = modal.Image.debian_slim(python_version="3.12").pip_install("python-sat")
    app = modal.App("alplab-parallel-sat-counterexample")

    @app.function(
        image=image,
        cpu=policy.cpu_cores_per_container,
        memory=policy.memory_mib_per_container,
        max_containers=policy.max_containers,
        timeout=policy.timeout_seconds,
    )
    def modal_sat_worker(shard: Dict[str, Any]) -> Dict[str, Any]:
        return solve_sat_cube_shard(shard)

    @app.function(
        image=image,
        cpu=policy.cpu_cores_per_container,
        memory=policy.memory_mib_per_container,
        max_containers=policy.max_containers,
        timeout=policy.timeout_seconds,
    )
    def modal_ramsey_worker(shard: Dict[str, Any]) -> Dict[str, Any]:
        return run_ramsey_bicirculant_shard(shard)

    @app.function(
        image=image,
        cpu=policy.cpu_cores_per_container,
        memory=policy.memory_mib_per_container,
        max_containers=policy.max_containers,
        timeout=policy.timeout_seconds,
    )
    def modal_ast_worker(shard: Dict[str, Any]) -> Dict[str, Any]:
        return run_ast_rewrite_counterexample_shard(shard)

    return {
        "app": app,
        "modal_sat_worker": modal_sat_worker,
        "modal_ramsey_worker": modal_ramsey_worker,
        "modal_ast_worker": modal_ast_worker,
    }


def run_parallel_sat_benchmark(
    name: str,
    num_vars: int,
    clauses: Sequence[Sequence[int]],
    cube_depth: int,
    policy: ModalBudgetPolicy,
    mode: str = "local",
    modal_handles: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """Run Cube-and-Conquer SAT benchmark across 2**cube_depth shards with budget guard."""
    cubes = partition_cnf_cubes(num_vars, clauses, cube_depth)
    guard = assert_modal_dispatch_safe(policy, num_shards=len(cubes), est_seconds_per_shard=1.0)
    shards = [
        {
            "shard_id": idx,
            "benchmark": name,
            "num_vars": num_vars,
            "clauses": clauses,
            "cube": cube,
        }
        for idx, cube in enumerate(cubes)
    ]

    if mode == "modal":
        if modal_handles is None:
            raise RuntimeError("modal_handles must be provided when mode='modal'")
        worker = modal_handles["modal_sat_worker"]
        results = list(worker.map(shards))
        results.sort(key=lambda r: int(r["shard_id"]))
    else:
        results = dispatch_shards_local(solve_sat_cube_shard, shards)

    sat_shards = [r for r in results if r["sat"]]
    is_sat = len(sat_shards) > 0
    witness_model = sat_shards[0]["model"] if is_sat else None
    if is_sat and witness_model is not None:
        assert verify_cnf_model(clauses, witness_model), "Merged SAT witness failed verification"

    total_nodes = sum(int(r["nodes"]) for r in results)
    total_sec = sum(float(r["elapsed_sec"]) for r in results)
    actual_proj_micro = estimate_shard_micro_usd(
        policy.cpu_cores_per_container,
        policy.memory_mib_per_container,
        max(total_sec, 0.001),
    )

    return {
        "benchmark": name,
        "num_vars": num_vars,
        "num_clauses": len(clauses),
        "cube_depth": cube_depth,
        "num_shards": len(shards),
        "status": "SAT" if is_sat else "UNSAT",
        "sat_shard_count": len(sat_shards),
        "total_branching_nodes": total_nodes,
        "projected_modal_micro_usd": actual_proj_micro,
        "policy_guard": guard,
        "witness_verified": bool(is_sat and witness_model is not None),
    }


def run_full_verification_suite(
    mode: str = "local",
    strict_zero_card: bool = True,
) -> Dict[str, Any]:
    """Run all SAT, Ramsey R(3,k), and AST counterexample benchmarks and emit SHA-256 receipt."""
    policy = ModalBudgetPolicy(
        strict_zero_card=strict_zero_card,
        max_containers=32,
        cpu_cores_per_container=1.0,
        memory_mib_per_container=512,
        timeout_seconds=60,
    )

    modal_handles = build_modal_app(policy) if mode == "modal" else None

    # 1. Cube-and-Conquer SAT suite
    s2_4_v, s2_4_c = encode_schur_cnf(4, colors=2)
    s2_5_v, s2_5_c = encode_schur_cnf(5, colors=2)
    w33_8_v, w33_8_c = encode_vdw_cnf(8, k=3)
    w33_9_v, w33_9_c = encode_vdw_cnf(9, k=3)
    php_v, php_c = encode_pigeonhole_cnf(5, 4)

    sat_results = [
        run_parallel_sat_benchmark("Schur_S2_n4", s2_4_v, s2_4_c, 3, policy, mode, modal_handles),
        run_parallel_sat_benchmark("Schur_S2_n5", s2_5_v, s2_5_c, 3, policy, mode, modal_handles),
        run_parallel_sat_benchmark("VdW_W33_n8", w33_8_v, w33_8_c, 4, policy, mode, modal_handles),
        run_parallel_sat_benchmark("VdW_W33_n9", w33_9_v, w33_9_c, 4, policy, mode, modal_handles),
        run_parallel_sat_benchmark("PHP_5_4", php_v, php_c, 3, policy, mode, modal_handles),
    ]

    # 2. Live Ramsey R(3,9) n=35 & R(3,10) n=38 witness verification + n=40 bicirculant shard scan
    adj_r39 = make_circulant_graph(35, [1, 7, 11, 16])
    r39_tf = is_graph_triangle_free(adj_r39)
    r39_has_i9, _ = has_independent_set_of_size(adj_r39, 9)

    adj_r310 = make_circulant_graph(38, [1, 3, 5, 12, 19])
    r310_tf = is_graph_triangle_free(adj_r310)
    r310_has_i10, _ = has_independent_set_of_size(adj_r310, 10)

    # Generate deterministic n=40 (m=20) bicirculant candidate slice across 4 shards
    sum_free_a_pool = [[1, 3], [1, 4], [1, 6], [1, 7], [2, 5], [3, 7], [1, 3, 7], [1, 4, 9]]
    cross_pool = [[0, 2, 5], [0, 3, 8], [0, 4, 9], [0, 2, 7, 12]]
    all_bicirc = [
        (da, db, cc)
        for da in sum_free_a_pool
        for db in sum_free_a_pool[:4]
        for cc in cross_pool
    ]
    num_r_shards = 4
    r_shards = [
        {
            "shard_id": i,
            "m": 20,
            "k": 10,
            "candidates": all_bicirc[i::num_r_shards],
        }
        for i in range(num_r_shards)
    ]
    assert_modal_dispatch_safe(policy, num_shards=num_r_shards, est_seconds_per_shard=2.0)
    if mode == "modal" and modal_handles is not None:
        ramsey_shard_res = list(modal_handles["modal_ramsey_worker"].map(r_shards))
        ramsey_shard_res.sort(key=lambda r: int(r["shard_id"]))
    else:
        ramsey_shard_res = dispatch_shards_local(run_ramsey_bicirculant_shard, r_shards)

    # 3. Parallel AST rewrite counterexample shards
    ast_shards = [
        {"shard_id": i, "a_lo": i * 25, "a_hi": (i + 1) * 25 - 1, "max_b": 20}
        for i in range(4)
    ]
    assert_modal_dispatch_safe(policy, num_shards=len(ast_shards), est_seconds_per_shard=1.0)
    if mode == "modal" and modal_handles is not None:
        ast_res = list(modal_handles["modal_ast_worker"].map(ast_shards))
        ast_res.sort(key=lambda r: int(r["shard_id"]))
    else:
        ast_res = dispatch_shards_local(run_ast_rewrite_counterexample_shard, ast_shards)

    payload: Dict[str, Any] = {
        "schema_version": "1.0.0",
        "execution_mode": mode,
        "policy": asdict(policy),
        "sat_cube_and_conquer": sat_results,
        "ramsey_certifications": {
            "R3_9_n35_circulant_1_7_11_16": {
                "triangle_free": r39_tf,
                "alpha_lt_9": not r39_has_i9,
                "certified": bool(r39_tf and not r39_has_i9),
            },
            "R3_10_n38_circulant_1_3_5_12_19": {
                "triangle_free": r310_tf,
                "alpha_lt_10": not r310_has_i10,
                "certified": bool(r310_tf and not r310_has_i10),
            },
            "R3_10_n40_bicirculant_scan": {
                "shards": num_r_shards,
                "total_candidates_tested": sum(int(r["tested"]) for r in ramsey_shard_res),
                "triangle_free_candidates": sum(
                    int(r["triangle_free_count"]) for r in ramsey_shard_res
                ),
                "n40_witnesses_found": sum(len(r["witnesses"]) for r in ramsey_shard_res),
            },
        },
        "ast_counterexample_scan": {
            "shards": len(ast_shards),
            "total_pairs_checked": sum(int(r["pairs_checked"]) for r in ast_res),
            "sound_xor_add_violations": sum(
                int(r["sound_xor_add_violations"]) for r in ast_res
            ),
            "unsound_div_mul_counterexamples_found": sum(
                1 for r in ast_res if r["unsound_div_mul_counterexample"] is not None
            ),
        },
        "cost_usd_actual_local": "0.0000 USD",
    }

    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    if canonical.count(36) != 0:
        raise AssertionError("Receipt contains forbidden ASCII 36 character")
    payload["receipt_sha256"] = hashlib.sha256(canonical).hexdigest()
    return payload
