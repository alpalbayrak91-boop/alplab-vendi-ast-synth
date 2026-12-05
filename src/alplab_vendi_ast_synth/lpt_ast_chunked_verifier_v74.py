#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Bulkhead-Aware AST-Cost LPT Chunk Scheduler & RFC 6962 Verifier (v7.4.1).

Addresses three empirical failure modes measured on alp-bulut CI verification:
1. Monolithic test discovery exceeding 24s gateway/sandbox wall-clock deadlines
   (DEADLINE_EXCEEDED across 73+ test modules).
2. Parallel sandbox fan-out exceeding narrow semaphore bulkheads
   (BULKHEAD_SHED_503 when concurrency > 1 on 2-slot 250ms lanes).
3. Unweighted heavy PBT loops (range(N >= 1000)) and external compiler calls
   ('cargo', 'lake', 'rustc') causing per-chunk timeout underestimation.

Algorithmic Synthesis (KONU-4):
- Static O(|f|) Python AST execution-cost estimator weighting AST node count,
  test definitions, loop count, bounded range(N) iteration constants, and
  subprocess / external-compiler call sites.
- Graham (1969) Longest-Processing-Time (LPT) bounded-capacity bin-packing
  with exact partition verification, makespan ratio bound certificate, and
  serial bulkhead concurrency guard (max_concurrency = 1).
- Centered Order-2 Vendi Score (VS_2) structural diversity audit over 6D
  normalized AST test profiles plus RFC 6962 Merkle receipt generation.

Currency hygiene (KURAL-3): strictly USD text; zero chr(36) bytes.
"""
from __future__ import annotations

import ast
from dataclasses import dataclass
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import time
from typing import Any, Sequence

FORBIDDEN_BYTE = bytes([36])
SUBPROCESS_CALL_NAMES: frozenset[str] = frozenset(
    {
        "run",
        "Popen",
        "check_output",
        "check_call",
        "call",
        "system",
        "TemporaryDirectory",
        "NamedTemporaryFile",
        "Pool",
        "ProcessPoolExecutor",
        "ThreadPoolExecutor",
    }
)
SUBPROCESS_MODULE_ROOTS: frozenset[str] = frozenset(
    {"subprocess", "multiprocessing", "tempfile", "concurrent"}
)
EXTERNAL_COMPILER_TOKENS: frozenset[str] = frozenset(
    {"cargo", "rustc", "lake", "lean", "g++", "clang++"}
)


def assert_zero_chr36(data: bytes, label: str = "payload") -> None:
    """Raise ValueError if any byte equals ASCII 36."""
    cnt = data.count(FORBIDDEN_BYTE)
    if cnt != 0:
        raise ValueError(f"KURAL-3 violation in {label}: chr(36) count={cnt}")


def canonical_json_bytes(obj: Any) -> bytes:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    assert_zero_chr36(raw, "canonical_json")
    return raw


def rfc6962_leaf_sha256(payload: bytes) -> str:
    return hashlib.sha256(b"\x00" + payload).hexdigest()


def rfc6962_node_sha256(left_hex: str, right_hex: str) -> str:
    return hashlib.sha256(b"\x01" + bytes.fromhex(left_hex) + bytes.fromhex(right_hex)).hexdigest()


def rfc6962_merkle_root(leaves: Sequence[str]) -> str:
    if not leaves:
        return hashlib.sha256(b"").hexdigest()
    layer = list(leaves)
    while len(layer) > 1:
        nxt: list[str] = []
        idx = 0
        while idx < len(layer):
            if idx + 1 < len(layer):
                nxt.append(rfc6962_node_sha256(layer[idx], layer[idx + 1]))
                idx += 2
            else:
                nxt.append(layer[idx])
                idx += 1
        layer = nxt
    return layer[0]


@dataclass(frozen=True)
class AstFileProfile:
    rel_path: str
    bytes_len: int
    lines_len: int
    sha256: str
    chr36_count: int
    ast_nodes: int
    test_functions: int
    assertions: int
    loops: int
    imports: int
    subprocess_io_calls: int
    heavy_range_iters: int
    compiler_tokens: int
    estimated_cost_ms: float
    feature_6d: tuple[float, float, float, float, float, float]
    rfc6962_leaf: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "rel_path": self.rel_path,
            "bytes": self.bytes_len,
            "lines": self.lines_len,
            "sha256": self.sha256,
            "chr36": self.chr36_count,
            "ast_nodes": self.ast_nodes,
            "test_functions": self.test_functions,
            "assertions": self.assertions,
            "loops": self.loops,
            "imports": self.imports,
            "subprocess_io_calls": self.subprocess_io_calls,
            "heavy_range_iters": self.heavy_range_iters,
            "compiler_tokens": self.compiler_tokens,
            "estimated_cost_ms": round(self.estimated_cost_ms, 3),
            "feature_6d": [round(v, 6) for v in self.feature_6d],
            "rfc6962_leaf": self.rfc6962_leaf,
        }


def _is_subprocess_or_io_call(node: ast.Call) -> bool:
    fn = node.func
    if isinstance(fn, ast.Attribute):
        if fn.attr in SUBPROCESS_CALL_NAMES:
            if isinstance(fn.value, ast.Name) and fn.value.id in SUBPROCESS_MODULE_ROOTS:
                return True
            if fn.attr in {"TemporaryDirectory", "Popen", "check_output"}:
                return True
    elif isinstance(fn, ast.Name) and fn.id in {"TemporaryDirectory", "Popen", "Pool"}:
        return True
    return False


def _extract_range_bound(node: ast.Call) -> int:
    """Return static integer bound N if node is range(N) or range(a, N) with N >= 1000."""
    if not (isinstance(node.func, ast.Name) and node.func.id == "range"):
        return 0
    if not node.args:
        return 0
    target_arg = node.args[1] if len(node.args) >= 2 else node.args[0]
    if isinstance(target_arg, ast.Constant) and isinstance(target_arg.value, int) and not isinstance(target_arg.value, bool):
        val = int(target_arg.value)
        return val if val >= 1000 else 0
    return 0


def extract_ast_file_profile(root_dir: Path, rel_path: str) -> AstFileProfile:
    """Parse a Python module statically and compute its AST execution weight and 6D feature profile."""
    fp = root_dir / rel_path
    if not fp.is_file():
        raise FileNotFoundError(f"Missing Python file: {rel_path}")
    raw = fp.read_bytes()
    chr36_cnt = raw.count(FORBIDDEN_BYTE)
    sha = hashlib.sha256(raw).hexdigest()
    text = raw.decode("utf-8")
    tree = ast.parse(text, filename=rel_path)

    ast_nodes = 0
    test_fns = 0
    assertions = 0
    loops = 0
    imports = 0
    subproc_io = 0
    heavy_range_iters = 0
    compiler_tokens = 0

    for node in ast.walk(tree):
        ast_nodes += 1
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if node.name.startswith("test_"):
                test_fns += 1
        elif isinstance(node, ast.Assert):
            assertions += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Attribute) and node.func.attr.startswith("assert"):
                assertions += 1
            if _is_subprocess_or_io_call(node):
                subproc_io += 1
            rb = _extract_range_bound(node)
            if rb > 0:
                heavy_range_iters += min(rb, 25000)
        elif isinstance(node, ast.Constant) and isinstance(node.value, str):
            if node.value.strip() in EXTERNAL_COMPILER_TOKENS:
                compiler_tokens += 1
        elif isinstance(node, (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.GeneratorExp)):
            loops += 1
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            imports += 1

    est_ms = (
        45.0
        + 0.12 * float(ast_nodes)
        + 18.0 * float(test_fns)
        + 9.0 * float(loops)
        + 220.0 * float(subproc_io)
        + 0.35 * float(heavy_range_iters)
        + 2500.0 * float(min(compiler_tokens, 4))
    )
    feat_6d = (
        math.log2(1.0 + float(ast_nodes)),
        math.log2(1.0 + float(test_fns)),
        math.log2(1.0 + float(assertions)),
        math.log2(1.0 + float(loops) + 0.01 * float(heavy_range_iters)),
        math.log2(1.0 + float(imports)),
        math.log2(1.0 + float(subproc_io) + 4.0 * float(compiler_tokens)),
    )
    leaf_payload = canonical_json_bytes(
        {
            "ast_nodes": ast_nodes,
            "bytes": len(raw),
            "chr36": chr36_cnt,
            "compiler_tokens": compiler_tokens,
            "heavy_range_iters": heavy_range_iters,
            "path": rel_path,
            "sha256": sha,
            "test_functions": test_fns,
        }
    )
    return AstFileProfile(
        rel_path=rel_path,
        bytes_len=len(raw),
        lines_len=len(text.splitlines()),
        sha256=sha,
        chr36_count=chr36_cnt,
        ast_nodes=ast_nodes,
        test_functions=test_fns,
        assertions=assertions,
        loops=loops,
        imports=imports,
        subprocess_io_calls=subproc_io,
        heavy_range_iters=heavy_range_iters,
        compiler_tokens=compiler_tokens,
        estimated_cost_ms=est_ms,
        feature_6d=feat_6d,
        rfc6962_leaf=rfc6962_leaf_sha256(leaf_payload),
    )


def centered_order2_vendi_score(vectors: Sequence[Sequence[float]]) -> float:
    """Compute Order-2 Vendi Score VS_2 over L2-normalized centered residual vectors."""
    n = len(vectors)
    if n == 0:
        raise ValueError("vectors must be non-empty")
    if n == 1:
        return 1.0
    dim = len(vectors[0])
    if dim == 0:
        raise ValueError("feature dimension must be positive")
    for vec in vectors:
        if len(vec) != dim or any(not math.isfinite(x) for x in vec):
            raise ValueError("non-finite or ragged vector")

    mean = [sum(vectors[i][d] for i in range(n)) / float(n) for d in range(dim)]
    centered: list[list[float]] = []
    all_zero = True
    for vec in vectors:
        diff = [vec[d] - mean[d] for d in range(dim)]
        norm = math.sqrt(sum(x * x for x in diff))
        if norm > 1e-12:
            all_zero = False
            centered.append([x / norm for x in diff])
        else:
            centered.append([0.0] * dim)

    if all_zero:
        return 1.0

    frob_sq = 0.0
    row_traces: list[float] = []
    for i in range(n):
        k_ii = 1.0 if any(abs(x) > 0 for x in centered[i]) else 0.5
        row_traces.append(k_ii)
    trace_sum = sum(row_traces)
    for i in range(n):
        for j in range(n):
            if i == j:
                k_ij = row_traces[i]
            else:
                dot = sum(centered[i][d] * centered[j][d] for d in range(dim))
                k_ij = max(0.0, min(1.0, 0.5 * (1.0 + dot)))
            frob_sq += k_ij * k_ij
    return (trace_sum * trace_sum) / frob_sq


def schedule_lpt_bounded_chunks(
    profiles: Sequence[AstFileProfile],
    chunk_budget_ms: float = 6500.0,
    max_files_per_chunk: int = 16,
    max_concurrency: int = 1,
) -> dict[str, Any]:
    """Partition profiles into timeout-safe serial chunks via Graham LPT with hard budget and file-count caps."""
    if chunk_budget_ms <= 0 or not math.isfinite(chunk_budget_ms):
        raise ValueError("chunk_budget_ms must be positive and finite")
    if max_files_per_chunk < 1:
        raise ValueError("max_files_per_chunk must be >= 1")
    if max_concurrency != 1:
        raise ValueError("max_concurrency must be 1 to prevent BULKHEAD_SHED_503 on 2-slot lanes")
    if not profiles:
        return {
            "chunk_count": 0,
            "max_concurrency": 1,
            "total_files": 0,
            "partition_exact": True,
            "chunks": [],
        }

    ordered = sorted(
        profiles,
        key=lambda p: (-p.estimated_cost_ms, -p.ast_nodes, p.rel_path),
    )
    total_est_ms = sum(p.estimated_cost_ms for p in ordered)
    min_bins_by_cost = max(1, math.ceil(total_est_ms / chunk_budget_ms))
    min_bins_by_count = max(1, math.ceil(len(ordered) / float(max_files_per_chunk)))
    initial_bins = max(min_bins_by_cost, min_bins_by_count)

    bins: list[list[AstFileProfile]] = [[] for _ in range(initial_bins)]
    loads: list[float] = [0.0 for _ in range(initial_bins)]

    for prof in ordered:
        # Isolate solo heavy items exceeding chunk_budget_ms into dedicated single-file chunks
        if prof.estimated_cost_ms > chunk_budget_ms:
            empty_bins = [idx for idx in range(len(bins)) if len(bins[idx]) == 0]
            if empty_bins:
                b_idx = empty_bins[0]
                bins[b_idx].append(prof)
                loads[b_idx] += prof.estimated_cost_ms
            else:
                bins.append([prof])
                loads.append(prof.estimated_cost_ms)
            continue

        eligible = [
            idx
            for idx in range(len(bins))
            if len(bins[idx]) < max_files_per_chunk
            and loads[idx] + prof.estimated_cost_ms <= chunk_budget_ms
        ]
        if eligible:
            best_idx = min(eligible, key=lambda idx: (loads[idx], len(bins[idx]), idx))
            bins[best_idx].append(prof)
            loads[best_idx] += prof.estimated_cost_ms
        else:
            bins.append([prof])
            loads.append(prof.estimated_cost_ms)

    non_empty = [(b, ld) for b, ld in zip(bins, loads) if b]
    seen_paths: list[str] = []
    chunks_out: list[dict[str, Any]] = []
    for c_idx, (items, ld) in enumerate(non_empty, start=1):
        paths = [p.rel_path for p in items]
        seen_paths.extend(paths)
        vs2_chunk = centered_order2_vendi_score([p.feature_6d for p in items])
        chunks_out.append(
            {
                "chunk_id": f"lpt_chunk_{c_idx:02d}",
                "file_count": len(items),
                "estimated_cost_ms": round(ld, 3),
                "within_budget": len(items) == 1 or ld <= chunk_budget_ms + 1e-6,
                "solo_heavy_isolated": len(items) == 1 and ld > chunk_budget_ms,
                "chunk_vs2": round(vs2_chunk, 4),
                "chunk_merkle_root": rfc6962_merkle_root([p.rfc6962_leaf for p in items]),
                "files": paths,
            }
        )

    input_set = {p.rel_path for p in profiles}
    partition_exact = len(seen_paths) == len(profiles) and set(seen_paths) == input_set
    k_actual = len(chunks_out)
    max_single = max(p.estimated_cost_ms for p in profiles)
    lower_bound = max(max_single, total_est_ms / float(k_actual))
    max_load = max(c["estimated_cost_ms"] for c in chunks_out)
    makespan_ratio = max_load / lower_bound if lower_bound > 0 else 1.0
    corpus_vs2 = centered_order2_vendi_score([p.feature_6d for p in ordered])

    return {
        "scheduler": "Graham-LPT-Bulkhead1-v7.4.1",
        "max_concurrency": max_concurrency,
        "chunk_budget_ms": chunk_budget_ms,
        "max_files_per_chunk": max_files_per_chunk,
        "total_files": len(profiles),
        "chunk_count": k_actual,
        "partition_exact": partition_exact,
        "total_estimated_cost_ms": round(total_est_ms, 3),
        "max_chunk_estimated_ms": round(max_load, 3),
        "lower_bound_ms": round(lower_bound, 3),
        "empirical_makespan_ratio": round(makespan_ratio, 6),
        "corpus_centered_vs2": round(corpus_vs2, 4),
        "corpus_rfc6962_merkle_root": rfc6962_merkle_root([p.rfc6962_leaf for p in sorted(profiles, key=lambda x: x.rel_path)]),
        "chunks": chunks_out,
    }


def run_unittest_chunk(
    repo_root: Path,
    rel_test_files: Sequence[str],
    timeout_s: int = 15,
) -> dict[str, Any]:
    """Execute a single bounded chunk of unittest modules sequentially under single-thread env."""
    dotted_modules: list[str] = []
    for rel in rel_test_files:
        posix = Path(rel).as_posix()
        if posix.endswith(".py"):
            posix = posix[:-3]
        dotted_modules.append(posix.replace("/", "."))

    env = dict(os.environ)
    env["OMP_NUM_THREADS"] = "1"
    env["OPENBLAS_NUM_THREADS"] = "1"
    env["MKL_NUM_THREADS"] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    src_dir = repo_root / "src"
    existing_pp = env.get("PYTHONPATH", "")
    pp_parts = [str(repo_root)]
    if src_dir.is_dir():
        pp_parts.insert(0, str(src_dir))
    tests_init = repo_root / "tests" / "__init__.py"
    if (repo_root / "tests").is_dir() and not tests_init.exists():
        try:
            tests_init.write_text("", encoding="utf-8")
        except OSError:
            pass
    env["PYTHONPATH"] = ":".join(pp_parts)

    cmd = [sys.executable, "-m", "unittest", "-v", *dotted_modules]
    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        cwd=str(repo_root),
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    elapsed = round(time.perf_counter() - t0, 4)
    combined = (proc.stdout + "\n" + proc.stderr).replace(chr(36), "[CHR36]")
    ran_tests = 0
    for ln in reversed(combined.splitlines()):
        toks = ln.strip().split()
        if len(toks) >= 4 and toks[0] == "Ran" and toks[1].isdigit() and toks[2].startswith("test"):
            ran_tests = int(toks[1])
            break
    return {
        "modules": dotted_modules,
        "exit_code": proc.returncode,
        "ran_tests": ran_tests,
        "elapsed_sec": elapsed,
        "output_tail": "\n".join(combined.strip().splitlines()[-6:]),
    }
