# SPDX-License-Identifier: MIT
"""Modal Serverless + Vendi-Guided Parallel SAT Finite Magma Counterexample Scanner.

Targets finite-magma implication refutation (E1 =/=> E2) inspired by the
Equational Theories Project (teorth/equational_theories). Compiles arbitrary
parenthesized magma equations into finite-domain DIMACS CNF with Tseitin
subexpression grounding, partitions search into disjoint symmetry-broken
shards ranked by order-2 Vendi Score (VS_2), enforces an exact integer
nano-USD Modal Starter 30.00 USD/month budget guard, and supports three
execution backends:
  1. modal_cloud: Modal serverless parallel map/starmap (when token is present)
  2. modal_local_cadical195: modal.Function.local() + PySAT CaDiCaL195
  3. stdlib_dpll_fallback: zero-dependency pure-Python DPLL for CI
"""

from __future__ import annotations

import itertools
import json
import math
import os
import pathlib
import time
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple


# ---------------------------------------------------------------------------
# 1. Exact Integer Nano-USD Modal Starter Budget Guard (30.00 USD/month pool)
# ---------------------------------------------------------------------------

NANO_USD_PER_USD: int = 1_000_000_000
MODAL_STARTER_MONTHLY_POOL_NANO_USD: int = 30 * NANO_USD_PER_USD
MODAL_STARTER_SAFE_CAP_NANO_USD: int = 28_500_000_000  # 28.50 USD (1.50 USD buffer)
MODAL_CPU_NANO_USD_PER_CORE_SEC: int = 13_100  # 0.0000131 USD / core-s
MODAL_RAM_NANO_USD_PER_GIB_SEC: int = 2_220    # 0.00000222 USD / GiB-s


@dataclass(frozen=True)
class BudgetEstimate:
    shards: int
    cpu_cores: int
    ram_gib: float
    max_seconds_per_shard: int
    worst_case_nano_usd: int
    within_safe_cap: bool

    @property
    def worst_case_usd(self) -> float:
        return self.worst_case_nano_usd / NANO_USD_PER_USD


class ModalStarterBudgetGuard:
    """Exact integer nano-USD ledger for Modal Starter 30.00 USD/month free pool."""

    def __init__(
        self,
        monthly_pool_nano_usd: int = MODAL_STARTER_MONTHLY_POOL_NANO_USD,
        safe_cap_nano_usd: int = MODAL_STARTER_SAFE_CAP_NANO_USD,
        spent_nano_usd: int = 0,
    ) -> None:
        if monthly_pool_nano_usd <= 0:
            raise ValueError("monthly_pool_nano_usd must be positive")
        if not (0 < safe_cap_nano_usd <= monthly_pool_nano_usd):
            raise ValueError("safe_cap_nano_usd must be in (0, monthly_pool_nano_usd]")
        if spent_nano_usd < 0:
            raise ValueError("spent_nano_usd cannot be negative")
        self.monthly_pool_nano_usd = monthly_pool_nano_usd
        self.safe_cap_nano_usd = safe_cap_nano_usd
        self.spent_nano_usd = spent_nano_usd

    def estimate_batch(
        self,
        shards: int,
        cpu_cores: int = 1,
        ram_gib_milli: int = 512,
        max_seconds_per_shard: int = 30,
    ) -> BudgetEstimate:
        if shards <= 0 or cpu_cores <= 0 or ram_gib_milli <= 0 or max_seconds_per_shard <= 0:
            raise ValueError("All batch resource parameters must be positive")
        cpu_cost = shards * cpu_cores * max_seconds_per_shard * MODAL_CPU_NANO_USD_PER_CORE_SEC
        ram_cost = (
            shards * ram_gib_milli * max_seconds_per_shard * MODAL_RAM_NANO_USD_PER_GIB_SEC + 999
        ) // 1000
        worst_case = cpu_cost + ram_cost
        return BudgetEstimate(
            shards=shards,
            cpu_cores=cpu_cores,
            ram_gib=ram_gib_milli / 1000.0,
            max_seconds_per_shard=max_seconds_per_shard,
            worst_case_nano_usd=worst_case,
            within_safe_cap=(self.spent_nano_usd + worst_case) <= self.safe_cap_nano_usd,
        )

    def reserve(self, nano_usd: int) -> None:
        if nano_usd < 0:
            raise ValueError("nano_usd cannot be negative")
        if self.spent_nano_usd + nano_usd > self.safe_cap_nano_usd:
            raise RuntimeError(
                f"Modal Starter safe cap exceeded: spent={self.spent_nano_usd}, "
                f"requested={nano_usd}, safe_cap={self.safe_cap_nano_usd} nano-USD"
            )
        self.spent_nano_usd += nano_usd


def check_modal_runtime() -> Dict[str, object]:
    """Detect Modal SDK, cloud token presence, and PySAT CaDiCaL195 availability."""
    modal_available = False
    modal_version: Optional[str] = None
    try:
        import modal  # type: ignore

        modal_available = True
        modal_version = getattr(modal, "__version__", "unknown")
    except Exception:
        modal_available = False

    env_token = bool(os.environ.get("MODAL_TOKEN_ID") and os.environ.get("MODAL_TOKEN_SECRET"))
    home_toml = pathlib.Path.home() / ".modal.toml"
    toml_token = home_toml.is_file() and home_toml.stat().st_size > 0
    cloud_token_ready = env_token or toml_token

    pysat_available = False
    try:
        from pysat.solvers import Solver  # type: ignore

        with Solver(name="cadical195") as _s:
            pysat_available = True
    except Exception:
        pysat_available = False

    if modal_available and cloud_token_ready:
        recommended_backend = "modal_cloud"
    elif modal_available and pysat_available:
        recommended_backend = "modal_local_cadical195"
    elif pysat_available:
        recommended_backend = "local_cadical195"
    else:
        recommended_backend = "stdlib_dpll_fallback"

    return {
        "modal_sdk_available": modal_available,
        "modal_version": modal_version,
        "cloud_token_ready": cloud_token_ready,
        "pysat_cadical195_available": pysat_available,
        "recommended_backend": recommended_backend,
    }


# ---------------------------------------------------------------------------
# 2. Magma Equation AST Parser & Independent Pure-Python Verifier
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class VarNode:
    name: str


@dataclass(frozen=True)
class MulNode:
    left: "MagmaExpr"
    right: "MagmaExpr"


MagmaExpr = VarNode | MulNode


@dataclass(frozen=True)
class MagmaEquation:
    label: str
    raw: str
    lhs: MagmaExpr
    rhs: MagmaExpr
    variables: Tuple[str, ...]


def _tokenize(expr_str: str) -> List[str]:
    tokens: List[str] = []
    i = 0
    n = len(expr_str)
    while i < n:
        ch = expr_str[i]
        if ch.isspace():
            i += 1
        elif ch in ("(", ")", "*"):
            tokens.append(ch)
            i += 1
        elif ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (expr_str[j].isalnum() or expr_str[j] == "_"):
                j += 1
            tokens.append(expr_str[i:j])
            i = j
        else:
            raise ValueError(f"Unexpected character {ch!r} in magma expression {expr_str!r}")
    return tokens


def parse_expr(expr_str: str) -> MagmaExpr:
    tokens = _tokenize(expr_str)
    pos = 0

    def parse_mul() -> MagmaExpr:
        nonlocal pos
        node = parse_atom()
        while pos < len(tokens) and tokens[pos] == "*":
            pos += 1
            right = parse_atom()
            node = MulNode(node, right)
        return node

    def parse_atom() -> MagmaExpr:
        nonlocal pos
        if pos >= len(tokens):
            raise ValueError(f"Unexpected end of expression: {expr_str!r}")
        tok = tokens[pos]
        if tok == "(":
            pos += 1
            node = parse_mul()
            if pos >= len(tokens) or tokens[pos] != ")":
                raise ValueError(f"Missing closing parenthesis in {expr_str!r}")
            pos += 1
            return node
        if tok in (")", "*"):
            raise ValueError(f"Unexpected token {tok!r} in {expr_str!r}")
        pos += 1
        return VarNode(tok)

    root = parse_mul()
    if pos != len(tokens):
        raise ValueError(f"Trailing tokens {tokens[pos:]!r} in {expr_str!r}")
    return root


def _collect_vars(expr: MagmaExpr, out: List[str]) -> None:
    if isinstance(expr, VarNode):
        if expr.name not in out:
            out.append(expr.name)
    else:
        _collect_vars(expr.left, out)
        _collect_vars(expr.right, out)


def parse_equation(raw: str, label: str = "") -> MagmaEquation:
    if "=" not in raw:
        raise ValueError(f"Equation must contain '=': {raw!r}")
    parts = raw.split("=")
    if len(parts) != 2:
        raise ValueError(f"Equation must contain exactly one '=': {raw!r}")
    lhs = parse_expr(parts[0])
    rhs = parse_expr(parts[1])
    vs: List[str] = []
    _collect_vars(lhs, vs)
    _collect_vars(rhs, vs)
    return MagmaEquation(label=label or raw.strip(), raw=raw.strip(), lhs=lhs, rhs=rhs, variables=tuple(vs))


def eval_expr(expr: MagmaExpr, table: Sequence[Sequence[int]], env: Dict[str, int]) -> int:
    if isinstance(expr, VarNode):
        return env[expr.name]
    return table[eval_expr(expr.left, table, env)][eval_expr(expr.right, table, env)]


def holds_on_magma(eq: MagmaEquation, table: Sequence[Sequence[int]]) -> bool:
    n = len(table)
    for values in itertools.product(range(n), repeat=len(eq.variables)):
        env = dict(zip(eq.variables, values))
        if eval_expr(eq.lhs, table, env) != eval_expr(eq.rhs, table, env):
            return False
    return True


def find_violation_witness(eq: MagmaEquation, table: Sequence[Sequence[int]]) -> Optional[Dict[str, int]]:
    n = len(table)
    for values in itertools.product(range(n), repeat=len(eq.variables)):
        env = dict(zip(eq.variables, values))
        if eval_expr(eq.lhs, table, env) != eval_expr(eq.rhs, table, env):
            return env
    return None


def verify_counterexample(
    premise: MagmaEquation,
    conclusion: MagmaEquation,
    table: Sequence[Sequence[int]],
) -> Tuple[bool, Optional[Dict[str, int]]]:
    """Independently verify that `table` satisfies `premise` and violates `conclusion`."""
    n = len(table)
    if n == 0 or any(len(row) != n for row in table):
        return False, None
    for row in table:
        for val in row:
            if not (0 <= val < n):
                return False, None
    if not holds_on_magma(premise, table):
        return False, None
    witness = find_violation_witness(conclusion, table)
    return (witness is not None), witness


# ---------------------------------------------------------------------------
# 3. Exact Tseitin Finite-Domain CNF Compiler for Magma Implications
# ---------------------------------------------------------------------------


class MagmaCnfBuilder:
    """Compiles magma equations on domain {0..n-1} into DIMACS CNF."""

    def __init__(self, order: int) -> None:
        if order < 1:
            raise ValueError("Magma order must be >= 1")
        self.n = order
        self.clauses: List[List[int]] = []
        self._next_var = order * order * order + 1
        self._encode_cayley_axioms()

    def op_var(self, a: int, b: int, c: int) -> int:
        return a * self.n * self.n + b * self.n + c + 1

    def _alloc_domain_var(self) -> List[int]:
        """Allocate one-hot variables representing a value in {0..n-1}."""
        v = list(range(self._next_var, self._next_var + self.n))
        self._next_var += self.n
        self.clauses.append(list(v))
        for i in range(self.n):
            for j in range(i + 1, self.n):
                self.clauses.append([-v[i], -v[j]])
        return v

    def _encode_cayley_axioms(self) -> None:
        for a in range(self.n):
            for b in range(self.n):
                self.clauses.append([self.op_var(a, b, c) for c in range(self.n)])
                for c1 in range(self.n):
                    for c2 in range(c1 + 1, self.n):
                        self.clauses.append([-self.op_var(a, b, c1), -self.op_var(a, b, c2)])

    def _encode_expr_value(self, expr: MagmaExpr, env: Dict[str, int]) -> Tuple[Optional[int], Optional[List[int]]]:
        """Return either a constant value in {0..n-1} or a one-hot domain variable vector."""
        if isinstance(expr, VarNode):
            return env[expr.name], None
        l_const, l_vec = self._encode_expr_value(expr.left, env)
        r_const, r_vec = self._encode_expr_value(expr.right, env)
        if l_const is not None and r_const is not None:
            return None, [self.op_var(l_const, r_const, c) for c in range(self.n)]
        out = self._alloc_domain_var()
        if l_const is not None and r_vec is not None:
            for b in range(self.n):
                for c in range(self.n):
                    self.clauses.append([-r_vec[b], -self.op_var(l_const, b, c), out[c]])
        elif l_vec is not None and r_const is not None:
            for a in range(self.n):
                for c in range(self.n):
                    self.clauses.append([-l_vec[a], -self.op_var(a, r_const, c), out[c]])
        elif l_vec is not None and r_vec is not None:
            for a in range(self.n):
                for b in range(self.n):
                    for c in range(self.n):
                        self.clauses.append([-l_vec[a], -r_vec[b], -self.op_var(a, b, c), out[c]])
        return None, out

    def add_universal_equation(self, eq: MagmaEquation) -> None:
        for values in itertools.product(range(self.n), repeat=len(eq.variables)):
            env = dict(zip(eq.variables, values))
            lc, lv = self._encode_expr_value(eq.lhs, env)
            rc, rv = self._encode_expr_value(eq.rhs, env)
            if lc is not None and rc is not None:
                if lc != rc:
                    self.clauses.append([])
            elif lc is not None and rv is not None:
                self.clauses.append([rv[lc]])
            elif lv is not None and rc is not None:
                self.clauses.append([lv[rc]])
            elif lv is not None and rv is not None:
                for c in range(self.n):
                    self.clauses.append([-lv[c], rv[c]])
                    self.clauses.append([lv[c], -rv[c]])

    def add_violation_at_assignment(self, eq: MagmaEquation, env: Dict[str, int]) -> None:
        lc, lv = self._encode_expr_value(eq.lhs, env)
        rc, rv = self._encode_expr_value(eq.rhs, env)
        if lc is not None and rc is not None:
            if lc == rc:
                self.clauses.append([])
        elif lc is not None and rv is not None:
            self.clauses.append([-rv[lc]])
        elif lv is not None and rc is not None:
            self.clauses.append([-lv[rc]])
        elif lv is not None and rv is not None:
            for c in range(self.n):
                self.clauses.append([-lv[c], -rv[c]])

    def decode_table(self, model: Sequence[int]) -> List[List[int]]:
        pos = {lit for lit in model if lit > 0}
        table: List[List[int]] = []
        for a in range(self.n):
            row: List[int] = []
            for b in range(self.n):
                found = -1
                for c in range(self.n):
                    if self.op_var(a, b, c) in pos:
                        found = c
                        break
                if found < 0:
                    raise RuntimeError(f"Incomplete SAT model at ({a},{b})")
                row.append(found)
            table.append(row)
        return table


def canonical_witness_assignments(num_vars: int, order: int) -> List[Tuple[int, ...]]:
    """Generate canonical symmetry-broken witness tuples (restricted growth strings)."""
    if num_vars == 0:
        return [()]
    results: List[Tuple[int, ...]] = []

    def backtrack(prefix: List[int], next_fresh: int) -> None:
        if len(prefix) == num_vars:
            results.append(tuple(prefix))
            return
        limit = min(order, next_fresh + 1)
        for val in range(limit):
            prefix.append(val)
            backtrack(prefix, max(next_fresh, val + 1))
            prefix.pop()

    backtrack([], 0)
    return results


# ---------------------------------------------------------------------------
# 4. Vendi Score (VS_2) Structural Diversity & Shard Prioritization
# ---------------------------------------------------------------------------


def magma_structural_features(table: Sequence[Sequence[int]]) -> Tuple[float, ...]:
    """Compute a 6-D scale-free structural feature vector for a finite magma."""
    n = len(table)
    if n == 0:
        return (0.0, 0.0, 0.0, 0.0, 0.0, 0.0)
    idemp = sum(1 for i in range(n) if table[i][i] == i) / n
    comm_pairs = sum(1 for i in range(n) for j in range(i + 1, n) if table[i][j] == table[j][i])
    total_pairs = max(1, n * (n - 1) // 2)
    comm_ratio = comm_pairs / total_pairs
    row_div = sum(len(set(row)) for row in table) / (n * n)
    col_div = sum(len({table[r][c] for r in range(n)}) for c in range(n)) / (n * n)
    assoc_hits = 0
    for a in range(n):
        for b in range(n):
            ab = table[a][b]
            for c in range(n):
                if table[ab][c] == table[a][table[b][c]]:
                    assoc_hits += 1
    assoc_ratio = assoc_hits / (n * n * n)
    image_ratio = len({val for row in table for val in row}) / n
    return (idemp, comm_ratio, row_div, col_div, assoc_ratio, image_ratio)


def order2_vendi_score(feature_vectors: Sequence[Sequence[float]]) -> float:
    """Compute exact order-2 Vendi Score VS_2 = 1 / tr((K / m)^2) with cosine kernel."""
    m = len(feature_vectors)
    if m == 0:
        return 0.0
    if m == 1:
        return 1.0
    normed: List[Tuple[float, ...]] = []
    for vec in feature_vectors:
        norm = math.sqrt(sum(x * x for x in vec))
        if norm == 0.0:
            normed.append(tuple(0.0 for _ in vec))
        else:
            normed.append(tuple(x / norm for x in vec))
    sq_sum = 0.0
    for i in range(m):
        for j in range(m):
            dot = sum(a * b for a, b in zip(normed[i], normed[j]))
            k_ij = 0.5 * (1.0 + max(-1.0, min(1.0, dot)))
            sq_sum += k_ij * k_ij
    tr_rho_sq = sq_sum / (m * m)
    return 1.0 / tr_rho_sq if tr_rho_sq > 0.0 else 0.0


def rank_shards_by_vendi_diversity(shards: Sequence[Tuple[int, ...]]) -> List[Tuple[int, ...]]:
    """Greedy order-2 Vendi maximization ordering of canonical witness shards."""
    remaining = list(shards)
    if len(remaining) <= 2:
        return remaining
    selected: List[Tuple[int, ...]] = [remaining.pop(0)]
    while remaining:
        best_idx = 0
        best_score = -1.0
        for idx, cand in enumerate(remaining):
            feats = [[float(x + 1) for x in s] for s in selected] + [[float(x + 1) for x in cand]]
            score = order2_vendi_score(feats)
            if score > best_score:
                best_score = score
                best_idx = idx
        selected.append(remaining.pop(best_idx))
    return selected


# ---------------------------------------------------------------------------
# 5. Pure-Python Zero-Dependency DPLL Fallback + PySAT CaDiCaL195 Solver
# ---------------------------------------------------------------------------


def _dpll_solve(clauses: Sequence[Sequence[int]], num_vars: int) -> Optional[List[int]]:
    """Minimal pure-Python DPLL with unit propagation for zero-dependency CI."""
    cnf = [list(c) for c in clauses]
    assignment: Dict[int, bool] = {}

    def unit_propagate(
        cur_cnf: List[List[int]], cur_asgn: Dict[int, bool]
    ) -> Optional[Tuple[List[List[int]], Dict[int, bool]]]:
        cnf_work = cur_cnf
        asgn = dict(cur_asgn)
        while True:
            unit_lit: Optional[int] = None
            for clause in cnf_work:
                if not clause:
                    return None
                if len(clause) == 1:
                    unit_lit = clause[0]
                    break
            if unit_lit is None:
                return cnf_work, asgn
            var = abs(unit_lit)
            val = unit_lit > 0
            if var in asgn:
                if asgn[var] != val:
                    return None
            else:
                asgn[var] = val
            next_cnf: List[List[int]] = []
            for clause in cnf_work:
                if unit_lit in clause:
                    continue
                if -unit_lit in clause:
                    reduced = [lit for lit in clause if lit != -unit_lit]
                    if not reduced:
                        return None
                    next_cnf.append(reduced)
                else:
                    next_cnf.append(clause)
            cnf_work = next_cnf

    def search(cur_cnf: List[List[int]], cur_asgn: Dict[int, bool]) -> Optional[Dict[int, bool]]:
        prop = unit_propagate(cur_cnf, cur_asgn)
        if prop is None:
            return None
        cnf_work, asgn = prop
        if not cnf_work:
            return asgn
        shortest = min(cnf_work, key=len)
        branch_lit = shortest[0]
        res = search(cnf_work + [[branch_lit]], asgn)
        if res is not None:
            return res
        return search(cnf_work + [[-branch_lit]], asgn)

    solved = search(cnf, assignment)
    if solved is None:
        return None
    return [v if solved.get(v, False) else -v for v in range(1, num_vars + 1)]


def solve_shard_core(
    premise_raw: str,
    conclusion_raw: str,
    order: int,
    witness_tuple: Tuple[int, ...],
    prefer_cadical: bool = True,
) -> Dict[str, object]:
    """Solve one symmetry-broken finite-magma SAT shard and verify any counterexample."""
    t0 = time.perf_counter()
    premise = parse_equation(premise_raw)
    conclusion = parse_equation(conclusion_raw)
    env = dict(zip(conclusion.variables, witness_tuple))

    builder = MagmaCnfBuilder(order)
    builder.add_universal_equation(premise)
    builder.add_violation_at_assignment(conclusion, env)

    backend_used = "stdlib_dpll"
    model: Optional[List[int]] = None

    if prefer_cadical:
        try:
            from pysat.solvers import Solver  # type: ignore

            with Solver(name="cadical195", bootstrap_with=builder.clauses) as solver:
                sat = solver.solve()
                model = solver.get_model() if sat else None
                backend_used = "cadical195"
        except Exception:
            model = _dpll_solve(builder.clauses, builder._next_var - 1)
            backend_used = "stdlib_dpll"
    else:
        model = _dpll_solve(builder.clauses, builder._next_var - 1)

    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 3)
    if model is None:
        return {
            "order": order,
            "witness_shard": list(witness_tuple),
            "sat": False,
            "verified": False,
            "backend": backend_used,
            "clauses": len(builder.clauses),
            "vars": builder._next_var - 1,
            "elapsed_ms": elapsed_ms,
            "table": None,
        }

    table = builder.decode_table(model)
    ok, verified_witness = verify_counterexample(premise, conclusion, table)
    if not ok:
        raise RuntimeError("SAT model failed independent pure-Python magma verification")

    return {
        "order": order,
        "witness_shard": list(witness_tuple),
        "sat": True,
        "verified": True,
        "verified_witness": verified_witness,
        "backend": backend_used,
        "clauses": len(builder.clauses),
        "vars": builder._next_var - 1,
        "elapsed_ms": elapsed_ms,
        "table": table,
        "features": list(magma_structural_features(table)),
    }


# ---------------------------------------------------------------------------
# 6. Module-Level Modal Serverless App & Worker (Global Scope for Modal 1.7+)
# ---------------------------------------------------------------------------

MODAL_APP = None
modal_shard_worker = None

try:
    import modal as _modal  # type: ignore

    MODAL_APP = _modal.App("alplab-magma-sat-vendi-scanner")
    _MODAL_IMAGE = _modal.Image.debian_slim(python_version="3.12").pip_install("python-sat")

    @MODAL_APP.function(image=_MODAL_IMAGE, cpu=1.0, memory=512, timeout=30)
    def _modal_worker_impl(
        p_raw: str, c_raw: str, ord_n: int, w_tup: Tuple[int, ...], p_cad: bool
    ) -> Dict[str, object]:
        return solve_shard_core(p_raw, c_raw, ord_n, w_tup, prefer_cadical=p_cad)

    modal_shard_worker = _modal_worker_impl
except Exception:
    MODAL_APP = None
    modal_shard_worker = None


def run_implication_scan(
    premise_raw: str,
    conclusion_raw: str,
    orders: Sequence[int] = (2, 3, 4),
    use_modal_cloud: bool = False,
    prefer_cadical: bool = True,
    stop_at_first_order: bool = True,
    budget_guard: Optional[ModalStarterBudgetGuard] = None,
) -> Dict[str, object]:
    """Scan orders for a counterexample to `premise => conclusion` via Vendi-ordered shards."""
    guard = budget_guard or ModalStarterBudgetGuard()
    runtime = check_modal_runtime()
    conclusion = parse_equation(conclusion_raw)

    order_reports: List[Dict[str, object]] = []
    min_counterexample_order: Optional[int] = None
    found_tables: List[List[List[int]]] = []
    found_features: List[Sequence[float]] = []

    for n in orders:
        raw_shards = canonical_witness_assignments(len(conclusion.variables), n)
        ordered_shards = rank_shards_by_vendi_diversity(raw_shards)
        est = guard.estimate_batch(shards=len(ordered_shards), cpu_cores=1, ram_gib_milli=512, max_seconds_per_shard=30)
        if not est.within_safe_cap:
            raise RuntimeError(f"Budget guard blocked order={n} ({est.worst_case_usd:.6f} USD)")

        shard_results: List[Dict[str, object]] = []
        execution_mode = "stdlib_direct"

        if use_modal_cloud:
            if not (
                runtime["modal_sdk_available"]
                and runtime["cloud_token_ready"]
                and MODAL_APP is not None
                and modal_shard_worker is not None
            ):
                raise RuntimeError("Modal cloud token missing; run `modal token new` to enable cloud starmap.")
            guard.reserve(est.worst_case_nano_usd)
            execution_mode = "modal_cloud_starmap"
            with MODAL_APP.run():
                args = [(premise_raw, conclusion_raw, n, w, True) for w in ordered_shards]
                shard_results = list(modal_shard_worker.starmap(args))
        elif modal_shard_worker is not None:
            execution_mode = "modal_local"
            for w in ordered_shards:
                res = modal_shard_worker.local(premise_raw, conclusion_raw, n, w, prefer_cadical)
                shard_results.append(res)
                if res["sat"] and stop_at_first_order:
                    break
        else:
            for w in ordered_shards:
                res = solve_shard_core(premise_raw, conclusion_raw, n, w, prefer_cadical=prefer_cadical)
                shard_results.append(res)
                if res["sat"] and stop_at_first_order:
                    break

        sat_hits = [r for r in shard_results if r["sat"]]
        if sat_hits:
            if min_counterexample_order is None:
                min_counterexample_order = n
            for hit in sat_hits:
                if hit["table"] is not None:
                    found_tables.append(hit["table"])  # type: ignore[arg-type]
                    found_features.append(hit["features"])  # type: ignore[arg-type]

        order_reports.append(
            {
                "order": n,
                "total_canonical_shards": len(ordered_shards),
                "shards_executed": len(shard_results),
                "sat_hits": len(sat_hits),
                "execution_mode": execution_mode,
                "worst_case_modal_usd": round(est.worst_case_usd, 6),
                "first_counterexample": sat_hits[0]["table"] if sat_hits else None,
            }
        )
        if sat_hits and stop_at_first_order:
            break

    return {
        "premise": premise_raw,
        "conclusion": conclusion_raw,
        "runtime": runtime,
        "min_counterexample_order": min_counterexample_order,
        "counterexample_vendi_vs2": round(order2_vendi_score(found_features), 6),
        "order_reports": order_reports,
    }


def main() -> None:
    benchmarks = [
        ("Assoc_not_Comm", "(x * y) * z = x * (y * z)", "x * y = y * x", (2, 3)),
        ("CentralGroupoid_not_Comm", "(x * y) * (y * z) = y", "x * y = y * x", (2, 3, 4)),
        ("CentralGroupoid_not_Assoc", "(x * y) * (y * z) = y", "(x * y) * z = x * (y * z)", (2, 3, 4)),
        ("LeftDist_not_Idemp", "x * (y * z) = (x * y) * (x * z)", "x = x * x", (2, 3)),
        ("Medial_not_Assoc", "(x * y) * (z * w) = (x * z) * (y * w)", "(x * y) * z = x * (y * z)", (2, 3)),
        ("Eq14_not_Comm", "x = y * (x * y)", "x * y = y * x", (2, 3, 4)),
        ("Eq387_not_Assoc", "x * y = (y * y) * x", "(x * y) * z = x * (y * z)", (2, 3, 4)),
        ("Eq1689_not_Singleton", "x = (y * x) * ((x * z) * z)", "x = y", (2, 3, 4, 5)),
    ]
    summary = []
    for name, prem, conc, orders in benchmarks:
        report = run_implication_scan(prem, conc, orders=orders, use_modal_cloud=False)
        summary.append(
            {
                "benchmark": name,
                "min_counterexample_order": report["min_counterexample_order"],
                "vendi_vs2": report["counterexample_vendi_vs2"],
                "orders": report["order_reports"],
            }
        )
    print(json.dumps({"runtime": check_modal_runtime(), "benchmarks": summary}, indent=2))


if __name__ == "__main__":
    main()
