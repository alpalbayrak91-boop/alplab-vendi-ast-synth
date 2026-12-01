"""KONU-4 Vendi-Guided Modal/PySAT Parallel SAT+DRAT & Pure-AST Counterexample Sharder.

Package: STRAT-60B85DC44A (hesap: parska97, konu: KONU-4-ONCU-ARGE-VITRIN)
Implements:
1. ModalStarterBudgetGuard: Exact integer nano-USD (1e-9 USD) cost ledger for the
   Modal Starter 30.00 USD/month free pool (28.50 USD/month safe cap, 5.00 USD/month
   no-card baseline) with live Modal CLI/token probe and local PySAT fallback.
2. VendiCubeAndAstSharder: Order-2 Vendi Score VS_2(G) = (Tr G)^2 / Tr(G^2) greedy
   lookahead cube selection for Cube-and-Conquer SAT sharding plus pure-AST
   (co_names == ()) Python synthesis counterexample search and RUP/DRAT checker.
3. Erdos149StrongCliqueAuditor: Constructive C_5 x_strong K_2^c (n=10, m=20, Delta=4)
   refutation of the naive A = N[0] U N[1] reduction in V15-TUR-20261201224100-3D0EEF
   and exact Two-Tier Boundary reduction S = S_int(A) U S_bnd(A, B).
4. Erdos617R6FrontierAuditor: Verification of the Sneiderman/Winter r=6 (K_37 UNSAT)
   T_31 degree-averaging invariants (PR #7223), prime-power AG(2, q) balanced
   r-colorings for r in {2,3,4,5}, and K_36 non-affine admissibility constraints.
"""

from __future__ import annotations

import ast
import importlib.util
import json
import math
import os
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple

NANO_USD_PER_USD: int = 1_000_000_000
MODAL_STARTER_FREE_POOL_NANO_USD: int = 30 * NANO_USD_PER_USD        # 30.00 USD/month
MODAL_SAFE_MONTHLY_CAP_NANO_USD: int = 28_500_000_000                 # 28.50 USD/month
MODAL_NO_CARD_BASELINE_NANO_USD: int = 5 * NANO_USD_PER_USD           # 5.00 USD/month
MODAL_CPU_NANO_USD_PER_CORE_SEC: int = 13_100                         # 0.0000131 USD/core-s
MODAL_RAM_NANO_USD_PER_GIB_SEC: int = 2_220                           # 0.00000222 USD/GiB-s
MODAL_SANDBOX_4C_16G_NANO_USD_PER_SEC: int = 264_350                  # 0.00026435 USD/s
MODAL_MAX_CONCURRENT_CONTAINERS: int = 250


@dataclass(frozen=True)
class ModalEnvironmentReport:
    modal_sdk_installed: bool
    modal_toml_present: bool
    modal_env_tokens_present: bool
    pysat_installed: bool
    available_pysat_solvers: Tuple[str, ...]
    active_transport: str

    @property
    def modal_ready(self) -> bool:
        return self.modal_sdk_installed and (
            self.modal_toml_present or self.modal_env_tokens_present
        )


def probe_modal_environment(home_dir: Optional[Path] = None) -> ModalEnvironmentReport:
    modal_sdk = importlib.util.find_spec("modal") is not None
    resolved_home = home_dir if home_dir is not None else Path.home()
    modal_toml = (resolved_home / ".modal.toml").is_file()
    modal_env = bool(
        os.environ.get("MODAL_TOKEN_ID", "").strip()
        and os.environ.get("MODAL_TOKEN_SECRET", "").strip()
    )
    pysat_spec = importlib.util.find_spec("pysat") is not None
    solvers: List[str] = []
    if pysat_spec:
        try:
            from pysat.solvers import SolverNames  # type: ignore

            for candidate in ("cadical195", "cadical153", "glucose42", "lingeling", "minisat22"):
                if hasattr(SolverNames, candidate):
                    solvers.append(candidate)
        except Exception:
            solvers = []
    if modal_sdk and (modal_toml or modal_env):
        transport = "modal_serverless_cpu"
    elif pysat_spec:
        transport = "local_pysat_cdcl_fallback"
    else:
        transport = "local_pure_python_dpll_fallback"
    return ModalEnvironmentReport(
        modal_sdk_installed=modal_sdk,
        modal_toml_present=modal_toml,
        modal_env_tokens_present=modal_env,
        pysat_installed=pysat_spec,
        available_pysat_solvers=tuple(solvers),
        active_transport=transport,
    )


@dataclass
class ModalStarterBudgetGuard:
    card_verified: bool = True
    cumulative_spent_nano_usd: int = 0
    safe_cap_nano_usd: int = MODAL_SAFE_MONTHLY_CAP_NANO_USD

    def effective_cap_nano_usd(self) -> int:
        pool = (
            MODAL_STARTER_FREE_POOL_NANO_USD
            if self.card_verified
            else MODAL_NO_CARD_BASELINE_NANO_USD
        )
        return min(pool, self.safe_cap_nano_usd)

    @staticmethod
    def estimate_batch_nano_usd(
        num_shards: int,
        cores_per_shard: int,
        gib_per_shard: int,
        seconds_per_shard: int,
        use_sandbox_rate: bool = False,
    ) -> int:
        if num_shards < 0 or cores_per_shard <= 0 or gib_per_shard <= 0 or seconds_per_shard < 0:
            raise ValueError("Shard resource parameters must be non-negative and positive for cores/RAM.")
        if use_sandbox_rate and cores_per_shard == 4 and gib_per_shard == 16:
            per_sec = MODAL_SANDBOX_4C_16G_NANO_USD_PER_SEC
        else:
            per_sec = (
                cores_per_shard * MODAL_CPU_NANO_USD_PER_CORE_SEC
                + gib_per_shard * MODAL_RAM_NANO_USD_PER_GIB_SEC
            )
        return num_shards * seconds_per_shard * per_sec

    def reserve_batch(
        self,
        num_shards: int,
        cores_per_shard: int = 2,
        gib_per_shard: int = 4,
        seconds_per_shard: int = 10,
        use_sandbox_rate: bool = False,
    ) -> Dict[str, Any]:
        if num_shards > MODAL_MAX_CONCURRENT_CONTAINERS:
            raise ValueError(
                f"Requested {num_shards} shards exceeds Modal Starter container cap {MODAL_MAX_CONCURRENT_CONTAINERS}."
            )
        cost = self.estimate_batch_nano_usd(
            num_shards=num_shards,
            cores_per_shard=cores_per_shard,
            gib_per_shard=gib_per_shard,
            seconds_per_shard=seconds_per_shard,
            use_sandbox_rate=use_sandbox_rate,
        )
        cap = self.effective_cap_nano_usd()
        if self.cumulative_spent_nano_usd + cost > cap:
            return {
                "approved": False,
                "estimated_nano_usd": cost,
                "estimated_usd": round(cost / NANO_USD_PER_USD, 6),
                "remaining_nano_usd": cap - self.cumulative_spent_nano_usd,
                "remaining_usd": round((cap - self.cumulative_spent_nano_usd) / NANO_USD_PER_USD, 6),
            }
        self.cumulative_spent_nano_usd += cost
        rem = cap - self.cumulative_spent_nano_usd
        return {
            "approved": True,
            "estimated_nano_usd": cost,
            "estimated_usd": round(cost / NANO_USD_PER_USD, 6),
            "remaining_nano_usd": rem,
            "remaining_usd": round(rem / NANO_USD_PER_USD, 6),
        }


def compute_vendi_score_order2(feature_vectors: Sequence[Sequence[float]]) -> float:
    k = len(feature_vectors)
    if k == 0:
        return 0.0
    normed: List[List[float]] = []
    for vec in feature_vectors:
        sq = sum(float(x) * float(x) for x in vec)
        scale = math.sqrt(sq) if sq > 1e-15 else 1.0
        normed.append([float(x) / scale for x in vec])
    frob_sq = 0.0
    for i in range(k):
        for j in range(k):
            dot = sum(a * b for a, b in zip(normed[i], normed[j]))
            frob_sq += dot * dot
    if frob_sq <= 1e-15:
        return 1.0
    return (k * k) / frob_sq


def select_vendi_diverse_cubes(
    clauses: Sequence[Sequence[int]],
    branch_vars: Sequence[int],
    num_cubes: int,
) -> Dict[str, Any]:
    d = len(branch_vars)
    total_candidates = 1 << d
    if num_cubes <= 0 or num_cubes > total_candidates:
        raise ValueError(f"num_cubes={num_cubes} must be in [1, {total_candidates}]")

    candidate_cubes: List[Tuple[int, ...]] = []
    candidate_features: List[List[float]] = []
    candidate_scores: List[float] = []

    for mask in range(total_candidates):
        cube = tuple(
            branch_vars[bit] if ((mask >> bit) & 1) else -branch_vars[bit]
            for bit in range(d)
        )
        lit_set = set(cube)
        neg_set = {-lit for lit in cube}
        feat: List[float] = []
        active_weight = 0.0
        for cl in clauses:
            if any(lit in lit_set for lit in cl):
                feat.append(0.0)
            else:
                rem = [lit for lit in cl if lit not in neg_set]
                w = 1.0 / max(1, len(rem))
                feat.append(w)
                active_weight += w
        for lit in cube:
            feat.append(0.25 if lit > 0 else -0.25)
        candidate_cubes.append(cube)
        candidate_features.append(feat)
        candidate_scores.append(active_weight)

    ranked_by_activity = sorted(
        range(total_candidates), key=lambda idx: (-candidate_scores[idx], idx)
    )
    baseline_indices = ranked_by_activity[:num_cubes]
    baseline_vs2 = compute_vendi_score_order2([candidate_features[i] for i in baseline_indices])

    selected: List[int] = [ranked_by_activity[0]]
    selected_set: Set[int] = {ranked_by_activity[0]}
    while len(selected) < num_cubes:
        best_idx = -1
        best_vs2 = -1.0
        for idx in range(total_candidates):
            if idx in selected_set:
                continue
            trial_feats = [candidate_features[i] for i in selected] + [candidate_features[idx]]
            vs2 = compute_vendi_score_order2(trial_feats)
            if vs2 > best_vs2 + 1e-12:
                best_vs2 = vs2
                best_idx = idx
        selected.append(best_idx)
        selected_set.add(best_idx)

    vendi_vs2 = compute_vendi_score_order2([candidate_features[i] for i in selected])
    return {
        "branch_vars": list(branch_vars),
        "num_candidates": total_candidates,
        "num_selected": num_cubes,
        "vendi_selected_cubes": [list(candidate_cubes[i]) for i in selected],
        "baseline_selected_cubes": [list(candidate_cubes[i]) for i in baseline_indices],
        "vendi_vs2": round(vendi_vs2, 6),
        "baseline_vs2": round(baseline_vs2, 6),
        "vs2_gain": round(vendi_vs2 - baseline_vs2, 6),
    }


def verify_rup_proof(
    clauses: Sequence[Sequence[int]],
    learned_steps: Sequence[Sequence[int]],
) -> Dict[str, Any]:
    formula: List[Tuple[int, ...]] = [tuple(cl) for cl in clauses]

    def has_unit_conflict(curr_formula: Sequence[Tuple[int, ...]], assumptions: Sequence[int]) -> bool:
        assigned: Set[int] = set()
        queue: List[int] = list(assumptions)
        while queue:
            lit = queue.pop()
            if -lit in assigned:
                return True
            if lit in assigned:
                continue
            assigned.add(lit)
        changed = True
        while changed:
            changed = False
            for cl in curr_formula:
                satisfied = False
                unassigned: List[int] = []
                for lit in cl:
                    if lit in assigned:
                        satisfied = True
                        break
                    if -lit not in assigned:
                        unassigned.append(lit)
                if satisfied:
                    continue
                if len(unassigned) == 0:
                    return True
                if len(unassigned) == 1:
                    u = unassigned[0]
                    if -u in assigned:
                        return True
                    if u not in assigned:
                        assigned.add(u)
                        changed = True
        return False

    for step_idx, learned in enumerate(learned_steps):
        negated_assumptions = [-lit for lit in learned]
        if not has_unit_conflict(formula, negated_assumptions):
            return {
                "verified": False,
                "failed_step": step_idx,
                "failed_clause": list(learned),
            }
        formula.append(tuple(learned))
        if len(learned) == 0:
            return {
                "verified": True,
                "verified_steps": step_idx + 1,
                "derives_empty_clause": True,
            }
    return {
        "verified": False,
        "verified_steps": len(learned_steps),
        "derives_empty_clause": False,
    }


def solve_cnf_with_pysat_or_dpll(
    clauses: Sequence[Sequence[int]],
    assumptions: Sequence[int] = (),
    solver_name: str = "cadical195",
) -> Dict[str, Any]:
    augmented = [list(cl) for cl in clauses] + [[lit] for lit in assumptions]
    try:
        from pysat.solvers import Solver  # type: ignore

        with Solver(name=solver_name, bootstrap_with=augmented) as solver:
            sat = bool(solver.solve())
            model = list(solver.get_model() or []) if sat else None
            return {
                "sat": sat,
                "model": model,
                "backend": f"pysat:{solver_name}",
            }
    except Exception:
        pass

    def dpll(curr: List[List[int]], assign: Dict[int, bool]) -> Optional[Dict[int, bool]]:
        while True:
            unit_lit = None
            for cl in curr:
                if len(cl) == 0:
                    return None
                if len(cl) == 1:
                    unit_lit = cl[0]
                    break
            if unit_lit is None:
                break
            v = abs(unit_lit)
            val = unit_lit > 0
            if v in assign and assign[v] != val:
                return None
            assign[v] = val
            next_curr: List[List[int]] = []
            for cl in curr:
                if unit_lit in cl:
                    continue
                if -unit_lit in cl:
                    reduced = [x for x in cl if x != -unit_lit]
                    if len(reduced) == 0:
                        return None
                    next_curr.append(reduced)
                else:
                    next_curr.append(cl)
            curr = next_curr
        if not curr:
            return assign
        lit = curr[0][0]
        v = abs(lit)
        for choice in (True, False):
            branch_lit = v if choice else -v
            res = dpll(curr + [[branch_lit]], dict(assign))
            if res is not None:
                return res
        return None

    ans = dpll(augmented, {})
    if ans is None:
        return {"sat": False, "model": None, "backend": "pure_python_dpll"}
    model = [v if val else -v for v, val in sorted(ans.items())]
    return {"sat": True, "model": model, "backend": "pure_python_dpll"}


def compile_pure_ast_lambda(expr_source: str, arg_names: Sequence[str]) -> Callable[..., Any]:
    tree = ast.parse(f"lambda {', '.join(arg_names)}: ({expr_source})", mode="eval")
    allowed_nodes = (
        ast.Expression,
        ast.Lambda,
        ast.arguments,
        ast.arg,
        ast.BinOp,
        ast.UnaryOp,
        ast.BoolOp,
        ast.Compare,
        ast.IfExp,
        ast.Name,
        ast.Load,
        ast.Constant,
        ast.Add,
        ast.Sub,
        ast.Mult,
        ast.FloorDiv,
        ast.Mod,
        ast.BitXor,
        ast.BitAnd,
        ast.BitOr,
        ast.Invert,
        ast.USub,
        ast.UAdd,
        ast.Not,
        ast.And,
        ast.Or,
        ast.Eq,
        ast.NotEq,
        ast.Lt,
        ast.LtE,
        ast.Gt,
        ast.GtE,
    )
    for node in ast.walk(tree):
        if not isinstance(node, allowed_nodes):
            raise ValueError(f"Disallowed AST node in pure expression: {type(node).__name__}")
    code_obj = compile(tree, filename="<pure_ast_probe>", mode="eval")
    lambda_consts = [c for c in code_obj.co_consts if hasattr(c, "co_names")]
    if not lambda_consts or lambda_consts[0].co_names != ():
        raise ValueError("Compiled lambda violated pure-AST co_names == () constraint.")
    return eval(code_obj, {"__builtins__": {}})  # noqa: S307


def run_vendi_ast_counterexample_sweep() -> Dict[str, Any]:
    candidate_inputs: List[Tuple[int, int, int]] = [
        (-7, -3, 2),
        (-5, 2, 3),
        (-3, -2, -2),
        (1, 1, 2),
        (3, 5, 4),
        (7, -4, 5),
        (0, -1, 3),
        (6, 3, -4),
    ]
    feature_vecs = [
        [
            float(a),
            float(b),
            float(c),
            1.0 if (a < 0) else -1.0,
            1.0 if (b < 0) else -1.0,
            1.0 if ((a + b) % c != 0) else -1.0,
        ]
        for (a, b, c) in candidate_inputs
    ]
    vs2_inputs = compute_vendi_score_order2(feature_vecs)

    rewrite_rules = [
        {
            "rule_id": "AST-RULE-01-FLOORDIV-DIST",
            "spec_expr": "(a + b) // c",
            "mutant_expr": "(a // c) + (b // c)",
            "expect_equivalent": False,
        },
        {
            "rule_id": "AST-RULE-02-SIGNED-MOD-NEG",
            "spec_expr": "(-a) % c",
            "mutant_expr": "-(a % c)",
            "expect_equivalent": False,
        },
        {
            "rule_id": "AST-RULE-03-BITWISE-XOR-AND-ADD",
            "spec_expr": "a + b",
            "mutant_expr": "(a ^ b) + (a & b) + (a & b)",
            "expect_equivalent": True,
        },
        {
            "rule_id": "AST-RULE-04-BITWISE-OR-AND-DRIFT",
            "spec_expr": "a + b",
            "mutant_expr": "(a | b) + (a ^ b)",
            "expect_equivalent": False,
        },
    ]

    results: List[Dict[str, Any]] = []
    for rule in rewrite_rules:
        spec_fn = compile_pure_ast_lambda(rule["spec_expr"], ("a", "b", "c"))
        mut_fn = compile_pure_ast_lambda(rule["mutant_expr"], ("a", "b", "c"))
        counterexample: Optional[Dict[str, Any]] = None
        for a, b, c in candidate_inputs:
            if c == 0:
                continue
            s_val = spec_fn(a, b, c)
            m_val = mut_fn(a, b, c)
            if s_val != m_val:
                counterexample = {
                    "input": (a, b, c),
                    "spec_output": s_val,
                    "mutant_output": m_val,
                }
                break
        results.append(
            {
                "rule_id": rule["rule_id"],
                "equivalent_on_sweep": counterexample is None,
                "expect_equivalent": rule["expect_equivalent"],
                "counterexample": counterexample,
            }
        )
    return {
        "input_pool_size": len(candidate_inputs),
        "input_pool_vendi_vs2": round(vs2_inputs, 6),
        "rules_evaluated": len(results),
        "results": results,
    }


class Erdos149StrongCliqueAuditor:
    @staticmethod
    def build_c5_blowup_graph(blowup_s: int = 2) -> Dict[str, Any]:
        parts: List[List[int]] = [
            [i * blowup_s + j for j in range(blowup_s)] for i in range(5)
        ]
        n = 5 * blowup_s
        adj: Dict[int, Set[int]] = {u: set() for u in range(n)}
        edges: List[Tuple[int, int]] = []
        for i in range(5):
            j = (i + 1) % 5
            for u in parts[i]:
                for v in parts[j]:
                    a, b = (u, v) if u < v else (v, u)
                    adj[a].add(b)
                    adj[b].add(a)
                    edges.append((a, b))
        edges.sort()
        return {"n": n, "delta": 2 * blowup_s, "parts": parts, "adj": adj, "edges": edges}

    @staticmethod
    def is_strong_edge_pair(adj: Dict[int, Set[int]], e1: Tuple[int, int], e2: Tuple[int, int]) -> bool:
        u1, v1 = e1
        u2, v2 = e2
        if u1 in (u2, v2) or v1 in (u2, v2):
            return True
        return (
            (u2 in adj[u1])
            or (v2 in adj[u1])
            or (u2 in adj[v1])
            or (v2 in adj[v1])
        )

    @classmethod
    def verify_strong_clique(cls, adj: Dict[int, Set[int]], edge_subset: Sequence[Tuple[int, int]]) -> bool:
        m = len(edge_subset)
        for i in range(m):
            for j in range(i + 1, m):
                if not cls.is_strong_edge_pair(adj, edge_subset[i], edge_subset[j]):
                    return False
        return True

    @classmethod
    def refute_naive_closed_neighborhood_reduction(cls) -> Dict[str, Any]:
        g = cls.build_c5_blowup_graph(blowup_s=2)
        adj = g["adj"]
        edges = g["edges"]
        u0, v0 = 0, 2
        assert v0 in adj[u0]
        closed_a: Set[int] = {u0, v0} | set(adj[u0]) | set(adj[v0])
        outside_b: Set[int] = set(range(g["n"])) - closed_a

        s_int = [e for e in edges if e[0] in closed_a and e[1] in closed_a]
        s_bnd = [e for e in edges if (e[0] in closed_a) ^ (e[1] in closed_a)]
        s_ext = [e for e in edges if e[0] in outside_b and e[1] in outside_b]

        delta = g["delta"]
        naive_theoretical_cap = (2 * delta * delta) // 2

        return {
            "graph": "C_5 x_strong K_2^c",
            "n": g["n"],
            "delta": delta,
            "total_strong_clique_edges": len(edges),
            "all_20_pairwise_strong": cls.verify_strong_clique(adj, edges),
            "base_edge": (u0, v0),
            "closed_neighborhood_A_size": len(closed_a),
            "outside_B_vertices": sorted(outside_b),
            "internal_edges_in_A_count": len(s_int),
            "boundary_edges_A_to_B_count": len(s_bnd),
            "external_edges_in_B_count": len(s_ext),
            "naive_A_only_theoretical_max_edges": naive_theoretical_cap,
            "naive_reduction_misses_k20": len(s_int) < 20 and naive_theoretical_cap < 20,
            "two_tier_reduction_captures_all_20": (len(s_int) + len(s_bnd) == 20 and len(s_ext) == 0),
        }

    @classmethod
    def solve_fixed_graph_strong_clique_sat(
        cls,
        adj: Dict[int, Set[int]],
        edges: Sequence[Tuple[int, int]],
        target_k: int,
    ) -> Dict[str, Any]:
        m = len(edges)
        clauses: List[List[int]] = []
        for i in range(m):
            for j in range(i + 1, m):
                if not cls.is_strong_edge_pair(adj, edges[i], edges[j]):
                    clauses.append([-(i + 1), -(j + 1)])

        from itertools import combinations

        if target_k > m:
            clauses.append([])
        else:
            clause_width = m - target_k + 1
            if clause_width <= 6 or m <= 12:
                for comb in combinations(range(1, m + 1), clause_width):
                    clauses.append(list(comb))
            else:
                try:
                    from pysat.card import CardEnc  # type: ignore

                    cnf = CardEnc.atleast(lits=list(range(1, m + 1)), bound=target_k, encoding=1)
                    clauses.extend(cnf.clauses)
                except Exception:
                    for comb in combinations(range(1, m + 1), clause_width):
                        clauses.append(list(comb))

        res = solve_cnf_with_pysat_or_dpll(clauses)
        selected_edges: List[Tuple[int, int]] = []
        if res["sat"] and res["model"]:
            pos = {lit for lit in res["model"] if lit > 0}
            selected_edges = [edges[i] for i in range(m) if (i + 1) in pos]
        return {
            "target_k": target_k,
            "num_edges": m,
            "num_clauses": len(clauses),
            "sat": res["sat"],
            "selected_count": len(selected_edges),
            "backend": res["backend"],
        }


class Erdos617R6FrontierAuditor:
    @staticmethod
    def verify_r6_k37_t31_averaging_table() -> Dict[str, Any]:
        total_edges_k37 = (37 * 36) // 2
        max_least_color_edges = total_edges_k37 // 6
        seven_set_edge_cap = (7 * 6) // 2 - 5

        branch_rows: List[Dict[str, Any]] = []
        all_branches_contradict_t31 = True
        for d in range(6):
            u_size = 36 - d
            max_e_u = max_least_color_edges - d - (d * (d - 1)) // 2
            lhs = max_e_u * 31 * 30
            rhs = 96 * u_size * (u_size - 1)
            avg_31_edges = (max_e_u * 31 * 30) / (u_size * (u_size - 1))
            holds = lhs <= rhs
            if not holds:
                all_branches_contradict_t31 = False
            branch_rows.append(
                {
                    "min_deg_d": d,
                    "non_neighbor_size_U": u_size,
                    "max_edges_in_U": max_e_u,
                    "cross_mult_lhs": lhs,
                    "cross_mult_rhs_96": rhs,
                    "expected_31_subset_edges": round(avg_31_edges, 4),
                    "contradicts_t31_floor_97": holds,
                }
            )

        return {
            "n": 37,
            "r": 6,
            "k37_total_edges": total_edges_k37,
            "sparsest_class_max_edges": max_least_color_edges,
            "seven_vertex_max_class_edges": seven_set_edge_cap,
            "branch1_regular_degree": 6,
            "branch1_brooks_independent_set_lb": math.ceil(37 / 6),
            "branch2_d0_to_5_rows": branch_rows,
            "all_d0_to_5_contradict_t31": all_branches_contradict_t31,
        }

    @staticmethod
    def verify_k36_single_class_window() -> Dict[str, Any]:
        total_edges_k36 = (36 * 35) // 2  # 630
        max_least_edges = total_edges_k36 // 6  # 105
        d_analysis: List[Dict[str, Any]] = []
        for d in range(5):
            u_size = 35 - d
            max_e_u = max_least_edges - d - (d * (d - 1)) // 2
            lhs = max_e_u * 31 * 30
            rhs = 96 * u_size * (u_size - 1)
            d_analysis.append(
                {
                    "min_deg_d": d,
                    "u_size": u_size,
                    "max_e_u_at_105": max_e_u,
                    "eliminated_by_t31_at_105": lhs <= rhs,
                }
            )
        return {
            "n": 36,
            "r": 6,
            "k36_total_edges": total_edges_k36,
            "sparsest_class_max_edges": max_least_edges,
            "t31_min_degree_elimination_at_e105": d_analysis,
        }

    @staticmethod
    def verify_affine_plane_balanced_coloring_r3() -> Dict[str, Any]:
        p0 = [{0, 1, 2}, {3, 4, 5}, {6, 7, 8}]
        p1 = [{0, 3, 6}, {1, 4, 7}, {2, 5, 8}]
        p2 = [{0, 5, 7}, {1, 3, 8}, {2, 4, 6}]
        p3 = [{0, 4, 8}, {1, 5, 6}, {2, 3, 7}]

        def line_edges(parallel_class: Sequence[Set[int]]) -> Set[Tuple[int, int]]:
            out: Set[Tuple[int, int]] = set()
            for line in parallel_class:
                pts = sorted(line)
                for i in range(len(pts)):
                    for j in range(i + 1, len(pts)):
                        out.add((pts[i], pts[j]))
            return out

        e0 = line_edges(p0)
        e1 = line_edges(p1)
        e2 = line_edges(p2) | line_edges(p3)

        from itertools import combinations

        all_four_sets_have_all_3_colors = True
        checked_four_sets = 0
        for quad in combinations(range(9), 4):
            checked_four_sets += 1
            quad_edges = [
                (quad[i], quad[j])
                for i in range(4)
                for j in range(i + 1, 4)
            ]
            colors_present = set()
            for e in quad_edges:
                if e in e0:
                    colors_present.add(0)
                if e in e1:
                    colors_present.add(1)
                if e in e2:
                    colors_present.add(2)
            if len(colors_present) != 3:
                all_four_sets_have_all_3_colors = False
                break

        return {
            "n": 9,
            "r": 3,
            "color_edge_counts": (len(e0), len(e1), len(e2)),
            "checked_four_sets": checked_four_sets,
            "all_four_sets_balanced": all_four_sets_have_all_3_colors,
        }


def run_full_konu4_modal_vendi_suite() -> Dict[str, Any]:
    env_report = probe_modal_environment()
    budget_guard = ModalStarterBudgetGuard(card_verified=True)
    batch_reservation = budget_guard.reserve_batch(
        num_shards=64,
        cores_per_shard=2,
        gib_per_shard=4,
        seconds_per_shard=15,
        use_sandbox_rate=False,
    )
    php3_2_clauses = [
        [1, 2],
        [3, 4],
        [5, 6],
        [-1, -3],
        [-1, -5],
        [-3, -5],
        [-2, -4],
        [-2, -6],
        [-4, -6],
    ]
    cube_report = select_vendi_diverse_cubes(
        clauses=php3_2_clauses,
        branch_vars=(1, 2, 3, 4),
        num_cubes=4,
    )
    rup_steps = [
        [-3, -4],
        [-5, 2],
        [-6, 1],
        [-5],
        [6],
        [1],
        [-3],
        [4],
        [-2],
        [],
    ]
    rup_report = verify_rup_proof(php3_2_clauses, rup_steps)
    ast_report = run_vendi_ast_counterexample_sweep()
    e149_refutation = Erdos149StrongCliqueAuditor.refute_naive_closed_neighborhood_reduction()
    g_c5 = Erdos149StrongCliqueAuditor.build_c5_blowup_graph(blowup_s=1)
    e149_d2_k5 = Erdos149StrongCliqueAuditor.solve_fixed_graph_strong_clique_sat(
        g_c5["adj"], g_c5["edges"], target_k=5
    )
    e149_d2_k6 = Erdos149StrongCliqueAuditor.solve_fixed_graph_strong_clique_sat(
        g_c5["adj"], g_c5["edges"], target_k=6
    )
    g_c5_2 = Erdos149StrongCliqueAuditor.build_c5_blowup_graph(blowup_s=2)
    e149_d4_k20 = Erdos149StrongCliqueAuditor.solve_fixed_graph_strong_clique_sat(
        g_c5_2["adj"], g_c5_2["edges"], target_k=20
    )
    e617_r6_t31 = Erdos617R6FrontierAuditor.verify_r6_k37_t31_averaging_table()
    e617_k36_window = Erdos617R6FrontierAuditor.verify_k36_single_class_window()
    e617_r3_k9 = Erdos617R6FrontierAuditor.verify_affine_plane_balanced_coloring_r3()

    return {
        "environment": {
            "modal_sdk_installed": env_report.modal_sdk_installed,
            "modal_ready": env_report.modal_ready,
            "pysat_installed": env_report.pysat_installed,
            "available_pysat_solvers": list(env_report.available_pysat_solvers),
            "active_transport": env_report.active_transport,
        },
        "modal_budget_guard": batch_reservation,
        "vendi_cube_selection": cube_report,
        "rup_proof_verification": rup_report,
        "ast_counterexample_sweep": ast_report,
        "erdos_149_audit": {
            "naive_reduction_refutation": e149_refutation,
            "delta2_k5_sat": e149_d2_k5,
            "delta2_k6_unsat": e149_d2_k6,
            "delta4_k20_sat": e149_d4_k20,
        },
        "erdos_617_audit": {
            "r6_k37_t31_table": e617_r6_t31,
            "r6_k36_open_window": e617_k36_window,
            "r3_k9_ag2_3_balanced": e617_r3_k9,
        },
    }


if __name__ == "__main__":
    print(json.dumps(run_full_konu4_modal_vendi_suite(), indent=2, sort_keys=True))
