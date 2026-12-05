"""Unit and property-based tests for vendi_triad_3simplex_v3v4_hypergraph_pruner.py."""

from __future__ import annotations

from pathlib import Path

from alplab_vendi_ast_synth.vendi_triad_3simplex_v3v4_hypergraph_pruner import (
    DEADEND_CLOSED,
    MODULE_VERSION,
    OPERATOR_ID_3SIMPLEX,
    WORK_ITEM,
    build_12cand_multihub_ast_suite,
    compute_3simplex_triad_incidence_duality,
    compute_quadruple_incidence_duality,
    compute_v3_v4_joint_coupling_duality,
    extract_ast_wl2_multiset,
    k4_triad_3simplex_v3v4_vendi_gate_bps,
    k4_triad_cooccur_vendi_beam_gate_bps,
    run_triad_3simplex_v3v4_benchmark,
    verify_erdos21_v19_n4eight_v3_v4_theorems,
    verify_pure_ast_gates_and_pbt,
)


def test_metadata_and_zero_ascii36() -> None:
    assert MODULE_VERSION == "1.2.0"
    assert OPERATOR_ID_3SIMPLEX == "OP-K4-TRIAD-3SIMPLEX-V3V4-VENDI-GATE-BPS-20261201"
    assert WORK_ITEM == "GOREV-K4-E21-N4EIGHT-20261202"
    assert DEADEND_CLOSED == "DEADEND-K4-E21-V19-N4EIGHT-V4-CLIQUE-ONLY-500PLUS-SURVIVORS-20261201"
    src_path = (
        Path(__file__).resolve().parents[1]
        / "src"
        / "alplab_vendi_ast_synth"
        / "vendi_triad_3simplex_v3v4_hypergraph_pruner.py"
    )
    raw = src_path.read_bytes()
    assert 36 not in raw


def test_6ring_gate_anchors_and_zero_globals_ast() -> None:
    assert k4_triad_3simplex_v3v4_vendi_gate_bps(60, 60, 60, 60, 60, 60) == 6400
    assert k4_triad_3simplex_v3v4_vendi_gate_bps(80, 80, 80, 80, 80, 80) == 32800
    assert k4_triad_3simplex_v3v4_vendi_gate_bps(100, 100, 100, 100, 100, 100) == 68800
    assert k4_triad_3simplex_v3v4_vendi_gate_bps(99, 98, 97, 99, 97, 100) == 65428
    assert k4_triad_3simplex_v3v4_vendi_gate_bps(59, 100, 100, 100, 100, 100) == -28500
    assert k4_triad_3simplex_v3v4_vendi_gate_bps(100, 100, 100, 100, 100, 59) == -28500
    assert k4_triad_3simplex_v3v4_vendi_gate_bps(-1, 90, 90, 90, 90, 90) == -31000
    assert k4_triad_3simplex_v3v4_vendi_gate_bps(101, 90, 90, 90, 90, 90) == -31000
    assert k4_triad_3simplex_v3v4_vendi_gate_bps(None, 90, 90, 90, 90, 90) == -35000
    assert k4_triad_3simplex_v3v4_vendi_gate_bps.__code__.co_names == ()
    assert k4_triad_cooccur_vendi_beam_gate_bps.__code__.co_names == ()

    gate_info = verify_pure_ast_gates_and_pbt(pbt_trials=500)
    assert gate_info["co_names_empty"] is True
    assert gate_info["zero_subscript_ast"] is True
    assert gate_info["separation_cliff_bps"] == 34900
    assert gate_info["cyclic_hessian_bps"] == 2
    assert gate_info["min_observed_unit_step_bps"] >= 180


def test_bipartite_2simplex_3simplex_and_joint_v3v4_dualities() -> None:
    for _, inc, cands in build_12cand_multihub_ast_suite():
        inc_toks = extract_ast_wl2_multiset(inc)
        residuals = []
        for src in cands:
            ct = extract_ast_wl2_multiset(src)
            keys = set(ct.keys()) | set(inc_toks.keys())
            residuals.append(
                {f"{k}:d{ct.get(k, 0) - inc_toks.get(k, 0)}" for k in keys if ct.get(k, 0) != inc_toks.get(k, 0)}
            )
        deg_v = {}
        for rset in residuals:
            for feat in rset:
                deg_v[feat] = deg_v.get(feat, 0) + 1
        bridge_v3 = {feat for feat, d in deg_v.items() if d == 3}
        hub_v4 = {feat for feat, d in deg_v.items() if d >= 4}
        hub_sets = [r & hub_v4 for r in residuals]
        v34_sets = [r & (bridge_v3 | hub_v4) for r in residuals]

        qv, qe = compute_quadruple_incidence_duality(hub_sets)
        assert qv == qe and qv > 0

        t3v, t3e = compute_3simplex_triad_incidence_duality(v34_sets)
        assert t3v == t3e and t3v > 0

        jv, je = compute_v3_v4_joint_coupling_duality(v34_sets, bridge_v3)
        assert jv == je and jv > 0


def test_erdos21_v19_n4eight_combinatorial_audit() -> None:
    audit = verify_erdos21_v19_n4eight_v3_v4_theorems()
    assert audit["oa4322_delta_t3_closed_form"] == 165888
    assert audit["valid_v3_columns_170"] == 170
    assert audit["valid_v4_columns_280"] == 280
    assert audit["valid_v3_by_v2free_hits"] == [80, 80, 10]
    assert audit["valid_v4_by_v2free_hits"] == [80, 160, 40]
    profiles = audit["v19_profiles_n4_9_to_6"]
    assert len(profiles) == 4
    assert profiles[1]["n4"] == 8
    assert profiles[1]["n2"] == 5
    assert profiles[1]["n3"] == 6
    assert profiles[1]["unordered_levi_excess"] == 5
    assert profiles[1]["v2_free_edges_f_d2_0"] == 2


def test_8kernel_triad_3simplex_benchmark_and_beam_gate() -> None:
    report = run_triad_3simplex_v3v4_benchmark(beam_size=5)
    assert report["all_dualities_exact"] is True
    assert report["all_tasks_pass_beam_gate"] is True
    assert report["min_beam_gate_bps"] == 74000
    assert report["max_beam_gate_bps"] == 74000
    assert report["mean_triad3_beam_t3e"] < report["mean_quad2_beam_t3e"]
    assert report["mean_triad3_beam_je"] < report["mean_quad2_beam_je"]
    assert report["mean_joint_drop_bps"] >= 9700
    assert report["mean_triad_drop_bps"] >= 8200
    assert k4_triad_cooccur_vendi_beam_gate_bps(3000, 4500, 8600, 8200, 3200) == 0
