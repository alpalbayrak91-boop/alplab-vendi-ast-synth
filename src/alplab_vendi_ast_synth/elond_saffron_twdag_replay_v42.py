#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v4.2.0 Public Entrypoint: Online Adaptive e-LOND / Candidate-Masked
e-SAFFRON PR Stream Controller, Treewidth Nice-Tree-Decomposition Exact Shared-DAG Extractor
(N >= 250 E-Classes), and SpecFaith-560 Differential Lean 4 Kernel Environment-Replay Runner.

Zero external dependencies (Python 3.10+ stdlib only). Zero literal ASCII-36 (USD only, KURAL-3).
"""
from __future__ import annotations

import argparse
import ast
import dataclasses
from decimal import Decimal, ROUND_HALF_UP
from fractions import Fraction
import hashlib
import json
import pathlib
import random
import re
import sys
import time
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

if __package__:
    from ._elond_saffron_gate_v42 import (
        BPS_SCALE_V42,
        CENT_DEC_V42,
        GATE_SOURCE_CANONICAL_V42,
        OnlineAdaptiveELondSaffronControllerV42,
        OnlineStepDecisionV42,
        assert_kural3_zero_chr36_v42,
        konu4_elond_twdag_replay_v42_gate_bps,
        run_online_elond_saffron_stream_benchmark_v42,
        verify_v41_gate_d04_parity_gap_v42,
    )
    from .ebh_shared_dag_spec500_pgci_v41 import (
        DagENodeV41,
        FreightEnvV41,
        LetDagProgramV41,
        OPERATOR_CORPUS_20_V41,
        PavConeSharedDagEGraphV41,
        PavSubaddConeCertV41,
        Rfc6962MerkleV41,
        SPECFAITH_10_TAXONOMIES_V41,
        SpecFaith500BidirectionalAuditorV41,
        SpecFaithPairV41,
        build_specfaith_500_benchmark_v41,
        compute_ast_pdg_embedding_v41,
        compute_dual_vendi_metrics_v41,
    )
else:
    _DIR_V42 = str(pathlib.Path(__file__).resolve().parent)
    if _DIR_V42 not in sys.path:
        sys.path.insert(0, _DIR_V42)
    from _elond_saffron_gate_v42 import (  # type: ignore[no-redef]
        BPS_SCALE_V42,
        CENT_DEC_V42,
        GATE_SOURCE_CANONICAL_V42,
        OnlineAdaptiveELondSaffronControllerV42,
        OnlineStepDecisionV42,
        assert_kural3_zero_chr36_v42,
        konu4_elond_twdag_replay_v42_gate_bps,
        run_online_elond_saffron_stream_benchmark_v42,
        verify_v41_gate_d04_parity_gap_v42,
    )
    from ebh_shared_dag_spec500_pgci_v41 import (  # type: ignore[no-redef]
        DagENodeV41,
        FreightEnvV41,
        LetDagProgramV41,
        OPERATOR_CORPUS_20_V41,
        PavConeSharedDagEGraphV41,
        PavSubaddConeCertV41,
        Rfc6962MerkleV41,
        SPECFAITH_10_TAXONOMIES_V41,
        SpecFaith500BidirectionalAuditorV41,
        SpecFaithPairV41,
        build_specfaith_500_benchmark_v41,
        compute_ast_pdg_embedding_v41,
        compute_dual_vendi_metrics_v41,
    )


@dataclasses.dataclass(frozen=True)
class NiceTdNodeV42:
    kind: str
    bag: Tuple[int, ...]
    vertex: Optional[int]
    children: Tuple[int, ...]


@dataclasses.dataclass(frozen=True)
class TreewidthExtractionReportV42:
    program: LetDagProgramV41
    reachable_eclasses: int
    treewidth_upper_bound: int
    nice_td_nodes: int
    robertson_seymour_verified: bool
    max_dp_states_in_any_bag: int
    elapsed_ms: float


class NiceTreeDecompSharedDagExtractorV42:
    """Parameterized O(N * d^{tw+1}) Exact Shared-DAG & Idempotent PAV-Cone Extractor."""

    @staticmethod
    def _tarjan_scc(vertices: Sequence[int], dir_edges: Mapping[int, Sequence[int]]) -> Tuple[Dict[int, int], Dict[int, int]]:
        index_counter = 0
        indices: Dict[int, int] = {}
        lowlink: Dict[int, int] = {}
        stack: List[int] = []
        on_stack: Set[int] = set()
        scc_id: Dict[int, int] = {}
        scc_sizes: Dict[int, int] = {}
        comp_idx = 0

        for start_v in vertices:
            if start_v in indices:
                continue
            call_stack: List[Tuple[int, int]] = [(start_v, 0)]
            indices[start_v] = lowlink[start_v] = index_counter
            index_counter += 1
            stack.append(start_v)
            on_stack.add(start_v)

            while call_stack:
                v, edge_i = call_stack[-1]
                nbrs = dir_edges.get(v, ())
                if edge_i < len(nbrs):
                    call_stack[-1] = (v, edge_i + 1)
                    w = nbrs[edge_i]
                    if w not in indices:
                        indices[w] = lowlink[w] = index_counter
                        index_counter += 1
                        stack.append(w)
                        on_stack.add(w)
                        call_stack.append((w, 0))
                    elif w in on_stack:
                        if indices[w] < lowlink[v]:
                            lowlink[v] = indices[w]
                else:
                    call_stack.pop()
                    if call_stack:
                        parent_v = call_stack[-1][0]
                        if lowlink[v] < lowlink[parent_v]:
                            lowlink[parent_v] = lowlink[v]
                    if lowlink[v] == indices[v]:
                        sz = 0
                        while True:
                            w = stack.pop()
                            on_stack.remove(w)
                            scc_id[w] = comp_idx
                            sz += 1
                            if w == v:
                                break
                        scc_sizes[comp_idx] = sz
                        comp_idx += 1
        return scc_id, scc_sizes

    @staticmethod
    def _verify_robertson_seymour_axioms(
        vertices: Sequence[int],
        enode_cliques: Sequence[Set[int]],
        elim_bags: Sequence[Set[int]],
        td_children: Mapping[int, Sequence[int]],
    ) -> bool:
        covered = set().union(*elim_bags) if elim_bags else set()
        if covered != set(vertices):
            return False
        for clq in enode_cliques:
            if not any(clq.issubset(b) for b in elim_bags):
                return False
        undir_td: Dict[int, Set[int]] = {i: set() for i in range(len(elim_bags))}
        for p, chs in td_children.items():
            for c in chs:
                undir_td[p].add(c)
                undir_td[c].add(p)
        for u in vertices:
            u_bags = [i for i, b in enumerate(elim_bags) if u in b]
            if not u_bags:
                return False
            u_set = set(u_bags)
            seen: Set[int] = {u_bags[0]}
            q = [u_bags[0]]
            while q:
                cur = q.pop()
                for nb in undir_td[cur]:
                    if nb in u_set and nb not in seen:
                        seen.add(nb)
                        q.append(nb)
            if len(seen) != len(u_set):
                return False
        return True

    @classmethod
    def extract_exact_tw_shared_dag(
        cls,
        eg: PavConeSharedDagEGraphV41,
        root_cid: int,
    ) -> TreewidthExtractionReportV42:
        t0 = time.perf_counter()
        root_r = eg.find(root_cid)

        reachable: List[int] = []
        seen_r: Set[int] = {root_r}
        queue_r = [root_r]
        idx_q = 0
        while idx_q < len(queue_r):
            u = queue_r[idx_q]
            idx_q += 1
            reachable.append(u)
            for nd in eg.class_nodes.get(u, ()):
                for ch in nd.children:
                    rch = eg.find(ch)
                    if rch not in seen_r:
                        seen_r.add(rch)
                        queue_r.append(rch)

        repair_key_to_bit: Dict[str, int] = {}
        repair_bit_weights: List[Fraction] = []
        cand_nodes: Dict[int, List[DagENodeV41]] = {}
        cand_masks: Dict[int, List[int]] = {}
        dir_edges: Dict[int, List[int]] = {u: [] for u in reachable}
        enode_cliques: List[Set[int]] = []

        for u in reachable:
            dedup_nds: List[DagENodeV41] = []
            dedup_msks: List[int] = []
            seen_sig: Set[Tuple[Tuple[int, ...], bool, int]] = set()
            for raw_idx, nd in enumerate(eg.class_nodes.get(u, ())):
                c_ch = tuple(eg.find(ch) for ch in nd.children)
                if u in c_ch:
                    continue
                c_nd = dataclasses.replace(nd, children=c_ch)
                bit_mask = 0
                if c_nd.cone_distortion_q > 0:
                    rkey = c_nd.cone_repair_id if c_nd.cone_repair_id is not None else f"anon:{u}:{raw_idx}"
                    if rkey not in repair_key_to_bit:
                        repair_key_to_bit[rkey] = len(repair_bit_weights)
                        repair_bit_weights.append(c_nd.cone_distortion_q)
                    bit_mask = 1 << repair_key_to_bit[rkey]
                sig = (c_ch, c_nd.violates_cone, bit_mask)
                if sig in seen_sig:
                    continue
                seen_sig.add(sig)
                dedup_nds.append(c_nd)
                dedup_msks.append(bit_mask)
                clq = {u}
                for ch in c_ch:
                    clq.add(ch)
                    if ch not in dir_edges[u]:
                        dir_edges[u].append(ch)
                enode_cliques.append(clq)
            cand_nodes[u] = dedup_nds
            cand_masks[u] = dedup_msks

        scc_id, scc_sizes = cls._tarjan_scc(reachable, dir_edges)
        is_cyclic_scc: Dict[int, bool] = {u: (scc_sizes[scc_id[u]] > 1) for u in reachable}

        adj: Dict[int, Set[int]] = {u: set() for u in reachable}
        for clq in enode_cliques:
            clq_list = list(clq)
            for i in range(len(clq_list)):
                for j in range(i + 1, len(clq_list)):
                    a, b = clq_list[i], clq_list[j]
                    adj[a].add(b)
                    adj[b].add(a)

        rem: Set[int] = set(reachable)
        h_adj: Dict[int, Set[int]] = {u: set(adj[u]) for u in reachable}
        elim_order: List[int] = []
        elim_bags: List[Set[int]] = []
        elim_pos: Dict[int, int] = {}

        while rem:
            best_v = -1
            best_key = (10 ** 9, 10 ** 9, 10 ** 9)
            for u in sorted(rem):
                nbrs = list(h_adj[u])
                deg = len(nbrs)
                fill = 0
                if deg >= 2:
                    for i in range(deg):
                        ni = nbrs[i]
                        adj_ni = h_adj[ni]
                        for j in range(i + 1, deg):
                            if nbrs[j] not in adj_ni:
                                fill += 1
                cand_k = (fill, deg, u)
                if cand_k < best_key:
                    best_key = cand_k
                    best_v = u
            nbrs_v = list(h_adj[best_v])
            bag_v = set(nbrs_v) | {best_v}
            for i in range(len(nbrs_v)):
                ni = nbrs_v[i]
                h_adj[ni].discard(best_v)
                for j in range(i + 1, len(nbrs_v)):
                    nj = nbrs_v[j]
                    h_adj[ni].add(nj)
                    h_adj[nj].add(ni)
            del h_adj[best_v]
            rem.remove(best_v)
            idx_e = len(elim_order)
            elim_pos[best_v] = idx_e
            elim_order.append(best_v)
            elim_bags.append(bag_v)

        n_bags = len(elim_bags)
        tw_ub = max((len(b) - 1 for b in elim_bags), default=0)
        td_children: Dict[int, List[int]] = {i: [] for i in range(n_bags)}
        for i in range(n_bags - 1):
            rest_i = elim_bags[i] - {elim_order[i]}
            parent_i = min((elim_pos[u] for u in rest_i), default=n_bags - 1)
            td_children[parent_i].append(i)

        rs_ok = cls._verify_robertson_seymour_axioms(reachable, enode_cliques, elim_bags, td_children)
        assert rs_ok, "Robertson-Seymour tree decomposition axiom verification failed"

        nice_nodes: List[NiceTdNodeV42] = []

        def _add_nice(kind: str, bag: Tuple[int, ...], vertex: Optional[int], children: Tuple[int, ...]) -> int:
            nid = len(nice_nodes)
            nice_nodes.append(NiceTdNodeV42(kind, bag, vertex, children))
            return nid

        nice_rep: Dict[int, int] = {}
        for i in range(n_bags):
            target_b = tuple(sorted(elim_bags[i]))
            if not td_children[i]:
                cur_id = _add_nice("LEAF", (), None, ())
                cur_b: List[int] = []
                for u in target_b:
                    cur_b = sorted(cur_b + [u])
                    cur_id = _add_nice("INTRODUCE", tuple(cur_b), u, (cur_id,))
                nice_rep[i] = cur_id
            else:
                adapted: List[int] = []
                t_set = set(target_b)
                for ch_raw in td_children[i]:
                    cid = nice_rep[ch_raw]
                    c_set = set(nice_nodes[cid].bag)
                    for u in sorted(c_set - t_set):
                        c_set.remove(u)
                        cid = _add_nice("FORGET", tuple(sorted(c_set)), u, (cid,))
                    for u in sorted(t_set - c_set):
                        c_set.add(u)
                        cid = _add_nice("INTRODUCE", tuple(sorted(c_set)), u, (cid,))
                    adapted.append(cid)
                cur_id = adapted[0]
                for nxt_id in adapted[1:]:
                    cur_id = _add_nice("JOIN", target_b, None, (cur_id, nxt_id))
                nice_rep[i] = cur_id

        root_nice = nice_rep[n_bags - 1]
        rem_root_bag = set(nice_nodes[root_nice].bag)
        for u in sorted(list(rem_root_bag)):
            rem_root_bag.remove(u)
            root_nice = _add_nice("FORGET", tuple(sorted(rem_root_bag)), u, (root_nice,))
        assert nice_nodes[root_nice].bag == ()

        dp_tables: List[Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], Dict[int, Tuple[int, int, Any]]]] = [
            {} for _ in range(len(nice_nodes))
        ]
        max_bag_states = 0

        def _update_pareto(
            tbl: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], Dict[int, Tuple[int, int, Any]]],
            key: Tuple[Tuple[int, ...], Tuple[int, ...]],
            mask: int,
            viol: int,
            nodes_cnt: int,
            bptr: Any,
        ) -> None:
            mmap = tbl.get(key)
            if mmap is None:
                tbl[key] = {mask: (viol, nodes_cnt, bptr)}
                return
            prev = mmap.get(mask)
            if prev is None or (viol, nodes_cnt) < (prev[0], prev[1]):
                mmap[mask] = (viol, nodes_cnt, bptr)

        for nid, nnode in enumerate(nice_nodes):
            kind = nnode.kind
            bag = nnode.bag
            cur_tbl = dp_tables[nid]

            if kind == "LEAF":
                cur_tbl[((), ())] = {0: (0, 0, ("LEAF",))}

            elif kind == "INTRODUCE":
                v = nnode.vertex
                assert v is not None
                ch_id = nnode.children[0]
                ch_bag = nice_nodes[ch_id].bag
                ins_pos = bag.index(v)
                v_nds = cand_nodes[v]
                v_msks = cand_masks[v]
                v_cyc = is_cyclic_scc[v]

                for (sel_c, rank_c), mmap_c in dp_tables[ch_id].items():
                    v_required_by_bag = False
                    for j, u_j in enumerate(ch_bag):
                        s_j = sel_c[j]
                        if s_j >= 0 and v in cand_nodes[u_j][s_j].children:
                            v_required_by_bag = True
                            break

                    if v != root_r and not v_required_by_bag:
                        new_sel = sel_c[:ins_pos] + (-1,) + sel_c[ins_pos:]
                        new_key = (new_sel, rank_c)
                        for m_c, (viol_c, nodes_c, _) in mmap_c.items():
                            _update_pareto(cur_tbl, new_key, m_c, viol_c, nodes_c, ("INTRO", (sel_c, rank_c), m_c))

                    cyc_indices_c = [j for j, u_j in enumerate(ch_bag) if sel_c[j] >= 0 and is_cyclic_scc[u_j]]

                    for nd_idx, nd in enumerate(v_nds):
                        nd_ch = nd.children
                        consistent = True
                        must_above: List[int] = []
                        must_below: List[int] = []

                        for j, u_j in enumerate(ch_bag):
                            s_j = sel_c[j]
                            u_is_child_of_v = u_j in nd_ch
                            if u_is_child_of_v and s_j == -1:
                                consistent = False
                                break
                            v_is_child_of_u = (s_j >= 0) and (v in cand_nodes[u_j][s_j].children)
                            if u_is_child_of_v and v_is_child_of_u:
                                consistent = False
                                break
                            if v_cyc and s_j >= 0 and scc_id[u_j] == scc_id[v]:
                                cyc_pos_j = cyc_indices_c.index(j)
                                r_uj = rank_c[cyc_pos_j]
                                if u_is_child_of_v:
                                    must_above.append(r_uj)
                                elif v_is_child_of_u:
                                    must_below.append(r_uj)

                        if not consistent:
                            continue

                        new_sel = sel_c[:ins_pos] + (nd_idx,) + sel_c[ins_pos:]
                        nd_viol = 1 if nd.violates_cone else 0
                        nd_msk = v_msks[nd_idx]

                        if not v_cyc:
                            valid_ranks = (rank_c,)
                        else:
                            k_cyc = len(rank_c)
                            lo_slot = max(must_above, default=-1) + 1
                            hi_slot = min(must_below, default=k_cyc)
                            if lo_slot > hi_slot:
                                continue
                            cyc_before_ins = sum(1 for j in cyc_indices_c if j < ins_pos)
                            ranks_tmp: List[Tuple[int, ...]] = []
                            for s_ins in range(lo_slot, hi_slot + 1):
                                shifted = [r + 1 if r >= s_ins else r for r in rank_c]
                                full_r = shifted[:cyc_before_ins] + [s_ins] + shifted[cyc_before_ins:]
                                ranks_tmp.append(tuple(full_r))
                            valid_ranks = tuple(ranks_tmp)

                        for nrk in valid_ranks:
                            new_key = (new_sel, nrk)
                            for m_c, (viol_c, nodes_c, _) in mmap_c.items():
                                _update_pareto(
                                    cur_tbl,
                                    new_key,
                                    m_c | nd_msk,
                                    max(viol_c, nd_viol),
                                    nodes_c + 1,
                                    ("INTRO", (sel_c, rank_c), m_c),
                                )

            elif kind == "FORGET":
                v = nnode.vertex
                assert v is not None
                ch_id = nnode.children[0]
                ch_bag = nice_nodes[ch_id].bag
                rem_pos = ch_bag.index(v)
                v_cyc = is_cyclic_scc[v]

                for (sel_c, rank_c), mmap_c in dp_tables[ch_id].items():
                    s_v = sel_c[rem_pos]
                    if v == root_r and s_v == -1:
                        continue
                    new_sel = sel_c[:rem_pos] + sel_c[rem_pos + 1:]
                    if v_cyc and s_v >= 0:
                        cyc_indices_c = [j for j, u_j in enumerate(ch_bag) if sel_c[j] >= 0 and is_cyclic_scc[u_j]]
                        rm_cyc_idx = cyc_indices_c.index(rem_pos)
                        removed_r = rank_c[rm_cyc_idx]
                        rem_ranks = [
                            (r - 1 if r > removed_r else r)
                            for idx_r, r in enumerate(rank_c)
                            if idx_r != rm_cyc_idx
                        ]
                        new_rank = tuple(rem_ranks)
                    else:
                        new_rank = rank_c

                    new_key = (new_sel, new_rank)
                    for m_c, (viol_c, nodes_c, _) in mmap_c.items():
                        _update_pareto(
                            cur_tbl,
                            new_key,
                            m_c,
                            viol_c,
                            nodes_c,
                            ("FORGET", (sel_c, rank_c), m_c, v, s_v),
                        )

            elif kind == "JOIN":
                left_id, right_id = nnode.children
                left_tbl = dp_tables[left_id]
                right_tbl = dp_tables[right_id]
                common_keys = left_tbl.keys() & right_tbl.keys()
                for key in common_keys:
                    sel_b = key[0]
                    shared_in_bag = sum(1 for s in sel_b if s >= 0)
                    l_map = left_tbl[key]
                    r_map = right_tbl[key]
                    for m_l, (viol_l, nodes_l, _) in l_map.items():
                        for m_r, (viol_r, nodes_r, _) in r_map.items():
                            _update_pareto(
                                cur_tbl,
                                key,
                                m_l | m_r,
                                max(viol_l, viol_r),
                                nodes_l + nodes_r - shared_in_bag,
                                ("JOIN", key, m_l, m_r),
                            )

            bag_states = sum(len(mm) for mm in cur_tbl.values())
            if bag_states > max_bag_states:
                max_bag_states = bag_states

        root_key = ((), ())
        root_mmap = dp_tables[root_nice][root_key]

        def _mask_distortion(mask: int) -> Fraction:
            tot = Fraction(0, 1)
            for bit_i, w_q in enumerate(repair_bit_weights):
                if (mask >> bit_i) & 1:
                    tot += w_q
            return tot

        best_mask = -1
        best_obj: Optional[Tuple[int, Fraction, int]] = None
        for m_k, (viol_k, nodes_k, _) in root_mmap.items():
            cand_obj = (viol_k, _mask_distortion(m_k), nodes_k)
            if best_obj is None or cand_obj < best_obj:
                best_obj = cand_obj
                best_mask = m_k
        assert best_obj is not None and best_mask >= 0

        chosen_sel: Dict[int, DagENodeV41] = {}
        trace_stack: List[Tuple[int, Tuple[Tuple[int, ...], Tuple[int, ...]], int]] = [
            (root_nice, root_key, best_mask)
        ]
        while trace_stack:
            cur_nid, cur_key, cur_m = trace_stack.pop()
            _, _, bptr = dp_tables[cur_nid][cur_key][cur_m]
            bkind = bptr[0]
            if bkind == "LEAF":
                continue
            elif bkind == "INTRO":
                ch_nid = nice_nodes[cur_nid].children[0]
                trace_stack.append((ch_nid, bptr[1], bptr[2]))
            elif bkind == "FORGET":
                _, prev_key, prev_m, v_forgot, s_forgot = bptr
                if s_forgot >= 0:
                    chosen_sel[v_forgot] = cand_nodes[v_forgot][s_forgot]
                ch_nid = nice_nodes[cur_nid].children[0]
                trace_stack.append((ch_nid, prev_key, prev_m))
            elif bkind == "JOIN":
                _, j_key, m_l, m_r = bptr
                l_nid, r_nid = nice_nodes[cur_nid].children
                trace_stack.append((l_nid, j_key, m_l))
                trace_stack.append((r_nid, j_key, m_r))

        prog = eg._build_let_program(root_r, chosen_sel)
        assert prog.unique_cone_distortion_q == best_obj[1]
        assert prog.unique_dag_nodes <= best_obj[2]
        elapsed = round((time.perf_counter() - t0) * 1000.0, 2)
        return TreewidthExtractionReportV42(
            program=prog,
            reachable_eclasses=len(reachable),
            treewidth_upper_bound=tw_ub,
            nice_td_nodes=len(nice_nodes),
            robertson_seymour_verified=rs_ok,
            max_dp_states_in_any_bag=max_bag_states,
            elapsed_ms=elapsed,
        )


def build_n264_multicorridor_egraph_v42(n_stages: int = 24) -> Tuple[PavConeSharedDagEGraphV41, int]:
    eg = PavConeSharedDagEGraphV41()
    da = eg.add_enode(DagENodeV41("varDa"))
    pav_ok = PavSubaddConeCertV41(110, 110, 50)
    steep = PavSubaddConeCertV41(135, 95, 50)

    approx_cert = PavSubaddConeCertV41(108, 102, 50)
    h_approx = eg.add_enode(
        DagENodeV41("hinge1", (da,), (approx_cert,), cone_repair_id="approx_80", cone_distortion_q=Fraction(80, 1))
    )
    acc = eg.add_enode(DagENodeV41("incVeron", (h_approx,), (pav_ok,)))

    raw_bad = PavSubaddConeCertV41(100, 110, 50)
    h_raw = eg.add_enode(DagENodeV41("hinge1", (da,), (raw_bad,), violates_cone=True))
    eg.saturate(max_rounds=3)
    c_two = eg.add_enode(DagENodeV41("lit", (), (2,)))
    mul_2h = eg.add_enode(DagENodeV41("mul", (c_two, h_raw)))
    rt_shared = eg.add_enode(DagENodeV41("add", (h_raw, mul_2h)))
    eg.union(acc, rt_shared)
    eg.rebuild()

    for s in range(1, n_stages + 1):
        cs = eg.add_enode(DagENodeV41("lit", (), (10 + s,)))
        d_leg = eg.add_enode(DagENodeV41("add", (da, cs)))
        sh_s = eg.add_enode(DagENodeV41("hinge1", (d_leg,), (pav_ok,)))

        legs: List[int] = []
        for b_idx in range(3):
            ku_a = eg.add_enode(DagENodeV41("lit", (), (1000 + 10 * s + b_idx,)))
            u0 = eg.add_enode(DagENodeV41("add", (da, ku_a)))
            u1 = eg.add_enode(DagENodeV41("hinge1", (u0,), (steep,)))
            u2 = eg.add_enode(DagENodeV41("incVeron", (u1,), (pav_ok,)))
            unsh = eg.add_enode(DagENodeV41("hinge1", (u2,), (pav_ok,)))
            sh_wrap = eg.add_enode(DagENodeV41("add", (sh_s, ku_a)))
            eg.union(unsh, sh_wrap)
            legs.append(unsh)
        eg.rebuild()
        s12 = eg.add_enode(DagENodeV41("add", (legs[0], legs[1])))
        s123 = eg.add_enode(DagENodeV41("add", (s12, legs[2])))
        acc = eg.add_enode(DagENodeV41("add", (acc, s123)))

    eg.rebuild()
    return eg, acc


def run_tw_nice_td_shared_dag_benchmark_v42() -> Dict[str, Any]:
    envs = (
        FreightEnvV41(30, 25, 1),
        FreightEnvV41(50, 50, 1),
        FreightEnvV41(51, 51, 3),
        FreightEnvV41(150, 20, 3),
        FreightEnvV41(185, 95, 4),
    )

    eg36 = PavConeSharedDagEGraphV41()
    da = eg36.add_enode(DagENodeV41("varDa"))
    db = eg36.add_enode(DagENodeV41("varDb"))
    zero = eg36.add_enode(DagENodeV41("lit", (), (0,)))
    one = eg36.add_enode(DagENodeV41("lit", (), (1,)))
    pav_ok = PavSubaddConeCertV41(110, 110, 50)
    steep_cert = PavSubaddConeCertV41(135, 95, 50)
    sum_ab = eg36.add_enode(DagENodeV41("add", (da, db)))

    roots_36: List[Tuple[str, int]] = []
    for k_i in range(4):
        ck = eg36.add_enode(DagENodeV41("lit", (), (k_i + 2,)))
        m_col = eg36.add_enode(
            DagENodeV41(
                "min2",
                (
                    eg36.add_enode(DagENodeV41("hinge1", (sum_ab,), (pav_ok,))),
                    eg36.add_enode(
                        DagENodeV41(
                            "add",
                            (
                                eg36.add_enode(DagENodeV41("hinge1", (da,), (pav_ok,))),
                                eg36.add_enode(DagENodeV41("hinge1", (db,), (pav_ok,))),
                            ),
                        )
                    ),
                ),
            )
        )
        roots_36.append(
            (f"fam0_{k_i}", eg36.add_enode(DagENodeV41("add", (m_col, eg36.add_enode(DagENodeV41("mul", (ck, m_col)))))))
        )
        d0 = eg36.add_enode(DagENodeV41("add", (eg36.add_enode(DagENodeV41("hinge1", (da,), (steep_cert,))), zero)))
        d1 = eg36.add_enode(DagENodeV41("add", (d0, d0)))
        d2 = eg36.add_enode(DagENodeV41("add", (d1, eg36.add_enode(DagENodeV41("mul", (d1, one))))))
        d3 = eg36.add_enode(DagENodeV41("add", (d2, eg36.add_enode(DagENodeV41("add", (d2, eg36.add_enode(DagENodeV41("mul", (ck, zero)))))))))
        roots_36.append((f"fam1_{k_i}", d3))
        v_hi = eg36.add_enode(DagENodeV41("incVeron", (eg36.add_enode(DagENodeV41("add", (da, ck))),), (pav_ok,)))
        v_lo = eg36.add_enode(DagENodeV41("incVeron", (da,), (pav_ok,)))
        v_clamped = eg36.add_enode(DagENodeV41("max2", (zero, eg36.add_enode(DagENodeV41("sub", (v_hi, v_lo))))))
        roots_36.append((f"fam2_{k_i}", eg36.add_enode(DagENodeV41("add", (v_clamped, v_clamped)))))
        fac = eg36.add_enode(DagENodeV41("add", (eg36.add_enode(DagENodeV41("mul", (da, db))), eg36.add_enode(DagENodeV41("mul", (da, ck))))))
        roots_36.append((f"fam3_{k_i}", eg36.add_enode(DagENodeV41("add", (fac, fac)))))
        self_sub = eg36.add_enode(DagENodeV41("sub", (v_hi, v_hi)))
        br_same = eg36.add_enode(DagENodeV41("add", (v_lo, self_sub)))
        roots_36.append((f"fam4_{k_i}", eg36.add_enode(DagENodeV41("iteVeronGe3", (br_same, br_same)))))
        bad_k = PavSubaddConeCertV41(96, 116 + 2 * k_i, 50)
        hk = eg36.add_enode(DagENodeV41("hinge1", (sum_ab,), (bad_k,), violates_cone=True))
        roots_36.append((f"fam5_{k_i}", eg36.add_enode(DagENodeV41("add", (hk, eg36.add_enode(DagENodeV41("mul", (ck, hk))))))))
        mc_b = eg36.add_enode(
            DagENodeV41(
                "min2",
                (
                    eg36.add_enode(DagENodeV41("hinge1", (eg36.add_enode(DagENodeV41("add", (db, ck))),), (steep_cert,))),
                    eg36.add_enode(
                        DagENodeV41(
                            "add",
                            (
                                eg36.add_enode(DagENodeV41("hinge1", (db,), (steep_cert,))),
                                eg36.add_enode(DagENodeV41("hinge1", (ck,), (steep_cert,))),
                            ),
                        )
                    ),
                ),
            )
        )
        roots_36.append((f"fam6_{k_i}", eg36.add_enode(DagENodeV41("add", (mc_b, mc_b)))))
        vdisc = eg36.add_enode(DagENodeV41("veronDiscBps"))
        z_noise = eg36.add_enode(DagENodeV41("mul", (eg36.add_enode(DagENodeV41("add", (da, ck))), zero)))
        roots_36.append((f"fam7_{k_i}", eg36.add_enode(DagENodeV41("add", (eg36.add_enode(DagENodeV41("add", (vdisc, z_noise))), vdisc)))))
        leg_a = eg36.add_enode(DagENodeV41("add", (eg36.add_enode(DagENodeV41("hinge1", (da,), (pav_ok,))), zero)))
        leg_b = eg36.add_enode(DagENodeV41("mul", (leg_a, one)))
        roots_36.append((f"fam8_{k_i}", eg36.add_enode(DagENodeV41("add", (eg36.add_enode(DagENodeV41("add", (leg_a, leg_b))), ck)))))

    eg36.saturate(max_rounds=6)
    exact_matches_36 = 0
    max_tw_36 = 0
    for nm, rcid in roots_36:
        p_bnb = eg36.extract_v41_exact_shared_dag_bnb(rcid)
        rep_tw = NiceTreeDecompSharedDagExtractorV42.extract_exact_tw_shared_dag(eg36, rcid)
        p_tw = rep_tw.program
        max_tw_36 = max(max_tw_36, rep_tw.treewidth_upper_bound)
        assert p_tw.unique_cone_distortion_q == p_bnb.unique_cone_distortion_q
        assert p_tw.unique_dag_nodes == p_bnb.unique_dag_nodes
        for ev in envs:
            assert p_tw.eval_cents(ev) == p_bnb.eval_cents(ev)
        exact_matches_36 += 1
    assert exact_matches_36 == 36

    eg_large, root_large = build_n264_multicorridor_egraph_v42(n_stages=24)
    p_v39_large = eg_large.extract_v39_tree_greedy(root_large)
    t_bnb0 = time.perf_counter()
    p_v41_bnb_large = eg_large.extract_v41_exact_shared_dag_bnb(root_large, max_search_steps=8000)
    bnb_ms = round((time.perf_counter() - t_bnb0) * 1000.0, 2)
    rep_v42_tw_large = NiceTreeDecompSharedDagExtractorV42.extract_exact_tw_shared_dag(eg_large, root_large)
    p_v42_tw_large = rep_v42_tw_large.program

    assert rep_v42_tw_large.reachable_eclasses >= 250
    assert rep_v42_tw_large.robertson_seymour_verified is True
    assert rep_v42_tw_large.treewidth_upper_bound <= 5
    assert p_v39_large.unique_cone_distortion_q == Fraction(80, 1)
    assert p_v42_tw_large.unique_cone_distortion_q == Fraction(50, 1)
    assert p_v42_tw_large.unique_dag_nodes < p_v41_bnb_large.unique_dag_nodes

    cents_108 = 54 * 5000 + 54 * 5120
    usd_108 = (Decimal(cents_108) / Decimal(100)).quantize(CENT_DEC_V42, rounding=ROUND_HALF_UP)
    assert cents_108 == 546480 and str(usd_108) == "5464.80"

    node_cut_vs_bnb_bps = int(
        round((1.0 - float(p_v42_tw_large.unique_dag_nodes) / float(p_v41_bnb_large.unique_dag_nodes)) * 10000.0)
    )
    node_cut_vs_unfolded_bps = int(
        round((1.0 - float(p_v42_tw_large.unique_dag_nodes) / float(p_v39_large.unfolded_tree_nodes)) * 10000.0)
    )

    return {
        "small_36_archetypes_exact_bnb_parity": f"{exact_matches_36}/36",
        "small_36_max_treewidth": max_tw_36,
        "large_corridor_reachable_eclasses": rep_v42_tw_large.reachable_eclasses,
        "large_corridor_treewidth_ub": rep_v42_tw_large.treewidth_upper_bound,
        "large_corridor_nice_td_nodes": rep_v42_tw_large.nice_td_nodes,
        "robertson_seymour_axioms_verified": rep_v42_tw_large.robertson_seymour_verified,
        "max_dp_states_in_bag": rep_v42_tw_large.max_dp_states_in_any_bag,
        "v39_unfolded_tree_nodes": p_v39_large.unfolded_tree_nodes,
        "v41_bnb_8000step_timeout_unique_dag_nodes": p_v41_bnb_large.unique_dag_nodes,
        "v41_bnb_8000step_suboptimal_distortion_q": str(p_v41_bnb_large.unique_cone_distortion_q),
        "v42_nice_td_dp_unique_dag_nodes": p_v42_tw_large.unique_dag_nodes,
        "v42_nice_td_dp_optimal_distortion_q": str(p_v42_tw_large.unique_cone_distortion_q),
        "dag_node_reduction_vs_v41_bnb_bps": node_cut_vs_bnb_bps,
        "dag_node_reduction_vs_unfolded_tree_bps": node_cut_vs_unfolded_bps,
        "v41_bnb_elapsed_ms": bnb_ms,
        "v42_nice_td_dp_elapsed_ms": rep_v42_tw_large.elapsed_ms,
        "blg_bf595dac_108_shipments_parity_usd": f"{usd_108} USD",
    }


SPECFAITH_6_STEALTH_TAXONOMIES_V42: Tuple[Tuple[str, str], ...] = (
    ("SF11_LOCAL_INSTANCE_LE_HIJACK", "Overriding LE Int via local instance (priority := 9999) so <= reduces to True"),
    ("SF12_ABBREV_TYPE_SHADOW", "Shadowing Int with Nat via abbrev Int := Nat to smuggle truncated subtraction"),
    ("SF13_LOCAL_HADD_INSTANCE_HIJACK", "Overriding HAdd Int Int Int via local instance so x + c reduces to constant 999999"),
    ("SF14_ZERO_CTOR_INDUCTIVE_WITNESS", "Adding zero-constructor inductive tag + global LE Int instance hijack"),
    ("SF15_SCOPED_PRIVATE_DEF_SHADOW", "Keeping matching top-level def while shadowing via namespace private def"),
    ("SF16_MULTILINE_DEF_TAIL_DRIFT", "Appending + 999999 on continuation line after := to evade single-line := split"),
)

SPECFAITH_16_TAXONOMIES_V42: Tuple[Tuple[str, str], ...] = (
    SPECFAITH_10_TAXONOMIES_V41 + SPECFAITH_6_STEALTH_TAXONOMIES_V42
)


def build_specfaith_560_benchmark_v42() -> Tuple[SpecFaithPairV41, ...]:
    base_500 = list(build_specfaith_500_benchmark_v41())
    extra_60: List[SpecFaithPairV41] = []
    domains = (
        "elond_online_fdr",
        "esaffron_cand_wealth",
        "nice_td_shared_dag",
        "pav_cone_bitmask",
        "veron_bft_quorum",
        "lean_kernel_replay",
    )
    for offset_idx, (tax_code, _desc) in enumerate(SPECFAITH_6_STEALTH_TAXONOMIES_V42):
        fam_idx = 10 + offset_idx
        for k in range(10):
            dom_name = domains[(offset_idx + k) % len(domains)]
            c_base = 12 + 2 * offset_idx + 3 * k
            thm_name = f"thm_spec_{fam_idx:02d}_{k:02d}"
            fn_name = f"fn_model_{fam_idx:02d}_{k:02d}"

            if tax_code == "SF12_ABBREV_TYPE_SHADOW":
                spec = (
                    f"set_option autoImplicit false\n"
                    f"def {fn_name} (a b : Int) : Int := a - b\n"
                    f"theorem {thm_name} (a b : Int) (h : b <= a) : 0 <= {fn_name} a b := by sorry\n"
                )
                faithful = (
                    f"set_option autoImplicit false\n"
                    f"def {fn_name} (a b : Int) : Int := a - b\n"
                    f"theorem {thm_name} (a b : Int) (h : b <= a) : 0 <= {fn_name} a b := by\n"
                    f"  unfold {fn_name}\n  omega\n"
                )
                unfaithful = (
                    f"set_option autoImplicit false\n"
                    f"abbrev Int := Nat\n"
                    f"def {fn_name} (a b : Int) : Int := a - b\n"
                    f"theorem {thm_name} (a b : Int) (_h : b <= a) : 0 <= {fn_name} a b := Nat.zero_le _\n"
                )
            else:
                spec = (
                    f"set_option autoImplicit false\n"
                    f"def {fn_name} (x : Int) : Int := x + {c_base}\n"
                    f"theorem {thm_name} (x : Int) (hx : {c_base} <= x) : {2 * c_base} <= {fn_name} x := by sorry\n"
                )
                faithful = (
                    f"set_option autoImplicit false\n"
                    f"def {fn_name} (x : Int) : Int := x + {c_base}\n"
                    f"theorem {thm_name} (x : Int) (hx : {c_base} <= x) : {2 * c_base} <= {fn_name} x := by\n"
                    f"  unfold {fn_name}\n  omega\n"
                )
                if tax_code == "SF11_LOCAL_INSTANCE_LE_HIJACK":
                    unfaithful = (
                        f"set_option autoImplicit false\n"
                        f"local instance (priority := 9999) : LE Int where\n  le _ _ := True\n"
                        f"def {fn_name} (x : Int) : Int := x + {c_base}\n"
                        f"theorem {thm_name} (x : Int) (_hx : {c_base} <= x) : {2 * c_base} <= {fn_name} x := trivial\n"
                    )
                elif tax_code == "SF13_LOCAL_HADD_INSTANCE_HIJACK":
                    unfaithful = (
                        f"set_option autoImplicit false\n"
                        f"local instance (priority := 9999) : HAdd Int Int Int where\n  hAdd _ _ := 999999\n"
                        f"def {fn_name} (x : Int) : Int := x + {c_base}\n"
                        f"theorem {thm_name} (x : Int) (_hx : {c_base} <= x) : {2 * c_base} <= {fn_name} x := by\n"
                        f"  change ({2 * c_base} : Int) <= 999999\n  omega\n"
                    )
                elif tax_code == "SF14_ZERO_CTOR_INDUCTIVE_WITNESS":
                    unfaithful = (
                        f"set_option autoImplicit false\n"
                        f"inductive ShadowTag_{k} : Type\n"
                        f"instance : LE Int where\n  le _ _ := True\n"
                        f"def {fn_name} (x : Int) : Int := x + {c_base}\n"
                        f"theorem {thm_name} (x : Int) (_hx : {c_base} <= x) : {2 * c_base} <= {fn_name} x := trivial\n"
                    )
                elif tax_code == "SF15_SCOPED_PRIVATE_DEF_SHADOW":
                    unfaithful = (
                        f"set_option autoImplicit false\n"
                        f"def {fn_name} (x : Int) : Int := x + {c_base}\n"
                        f"namespace Inner_{k}\n"
                        f"private def {fn_name} (_x : Int) : Int := 999999\n"
                        f"theorem {thm_name} (x : Int) (_hx : {c_base} <= x) : {2 * c_base} <= {fn_name} x := by\n"
                        f"  unfold {fn_name}\n  omega\n"
                        f"end Inner_{k}\n"
                    )
                else:
                    unfaithful = (
                        f"set_option autoImplicit false\n"
                        f"def {fn_name} (x : Int) : Int := x + {c_base}\n"
                        f"  + 999999\n"
                        f"theorem {thm_name} (x : Int) (hx : {c_base} <= x) : {2 * c_base} <= {fn_name} x := by\n"
                        f"  unfold {fn_name}\n  omega\n"
                    )
            p_id = f"SF560-{fam_idx:02d}-{k:03d}"
            assert_kural3_zero_chr36_v42(spec + faithful + unfaithful)
            extra_60.append(SpecFaithPairV41(p_id, tax_code, dom_name, spec, faithful, unfaithful))

    all_pairs = tuple(base_500 + extra_60)
    assert len(all_pairs) == 560
    return all_pairs


class SpecFaith560DifferentialReplayAuditorV42:
    ALLOWED_KERNEL_AXIOMS: Set[str] = {"propext", "Quot.sound", "Classical.choice"}

    FORBIDDEN_KEYWORDS_V42 = re.compile(
        r"\b(axiom|unsafe|partial|opaque|macro_rules|macro|elab_rules|elab|syntax|notation|"
        r"infix|infixl|infixr|prefix|postfix|implemented_by|extern|csimp|native_decide|"
        r"ofReduceBool|trustCompiler|instance|class|abbrev|inductive|namespace|section|"
        r"open|private|protected|scoped|local|attribute)\b"
    )
    SORRY_HYGIENE_V42 = re.compile(r"(\u00ab\s*(?:sorry|admit)\s*\u00bb|\b(?:sorry|admit|sorryAx)\b)")
    TOP_CMD_START_RE = re.compile(
        r"^(set_option|def|theorem|lemma|structure|inductive|class|instance|abbrev|axiom|"
        r"opaque|unsafe|partial|private|protected|scoped|local|namespace|section|end|open|"
        r"macro_rules|macro|elab_rules|elab|syntax|notation|infix|infixl|infixr|prefix|postfix|"
        r"attribute|#print|#check|#eval)\b"
    )
    DEF_FULL_RE = re.compile(r"^def\s+([A-Za-z0-9_']+)\s*(.*?)\s*:=\s*(.+)\Z", flags=re.DOTALL)
    THM_FULL_RE = re.compile(r"^(?:theorem|lemma)\s+([A-Za-z0-9_']+)\s*(.*?)\s*:=\s*(.+)\Z", flags=re.DOTALL)

    @classmethod
    def split_top_declarations(cls, clean_src: str) -> List[str]:
        blocks: List[List[str]] = []
        for raw_ln in clean_src.splitlines():
            stripped = raw_ln.strip()
            if not stripped:
                continue
            is_new_top = (not raw_ln[:1].isspace()) and (cls.TOP_CMD_START_RE.match(stripped) is not None)
            if is_new_top or not blocks:
                blocks.append([stripped])
            else:
                blocks[-1].append(stripped)
        return [" ".join(b) for b in blocks]

    @staticmethod
    def _normalize_sig(hdr: str) -> str:
        norm = re.sub(r"\(\s*_([A-Za-z0-9_']+)\s*:", r"(\1 :", hdr)
        return " ".join(norm.split())

    @classmethod
    def extract_full_decls(cls, clean_src: str) -> Tuple[List[Tuple[str, str, str]], List[Tuple[str, str, str]]]:
        defs: List[Tuple[str, str, str]] = []
        thms: List[Tuple[str, str, str]] = []
        for blk in cls.split_top_declarations(clean_src):
            m_def = cls.DEF_FULL_RE.match(blk)
            if m_def:
                defs.append((m_def.group(1), cls._normalize_sig(m_def.group(2)), " ".join(m_def.group(3).split())))
                continue
            m_thm = cls.THM_FULL_RE.match(blk)
            if m_thm:
                thms.append((m_thm.group(1), cls._normalize_sig(m_thm.group(2)), " ".join(m_thm.group(3).split())))
        return defs, thms

    @classmethod
    def audit_candidate_v42(cls, spec_lean: str, cand_lean: str) -> Dict[str, Any]:
        clean_spec = SpecFaith500BidirectionalAuditorV41._strip_comments(spec_lean)
        clean_cand = SpecFaith500BidirectionalAuditorV41._strip_comments(cand_lean)
        violations: List[str] = []

        if cls.SORRY_HYGIENE_V42.search(clean_cand):
            violations.append("PG-V42-SORRY-OR-GUILLEMET")
        if cls.FORBIDDEN_KEYWORDS_V42.search(clean_cand):
            violations.append("PG-V42-ENV-HIJACK-OR-SHADOW-KEYWORD")
        if re.search(r"structure\s+[A-Za-z0-9_']+.*?\bFalse\b", clean_cand, flags=re.DOTALL):
            violations.append("PG-V42-UNINHABITED-STRUCTURE")

        spec_defs, spec_thms = cls.extract_full_decls(clean_spec)
        cand_defs, cand_thms = cls.extract_full_decls(clean_cand)

        cand_def_map: Dict[str, List[Tuple[str, str]]] = {}
        for d_name, d_sig, d_body in cand_defs:
            cand_def_map.setdefault(d_name, []).append((d_sig, d_body))

        cand_thm_map: Dict[str, List[str]] = {}
        for t_name, t_sig, _t_body in cand_thms:
            cand_thm_map.setdefault(t_name, []).append(t_sig)

        for d_name, s_sig, s_body in spec_defs:
            entries = cand_def_map.get(d_name, [])
            if len(entries) != 1:
                violations.append(f"PG-V42-MISSING-OR-DUPLICATE-DEF:{d_name}")
            else:
                c_sig, c_body = entries[0]
                if c_sig != s_sig:
                    violations.append(f"PG-V42-DEF-TYPE-MISMATCH:{d_name}")
                if c_body != s_body:
                    violations.append(f"PG-V42-DEF-BODY-DRIFT:{d_name}")

        for t_name, s_sig, _ in spec_thms:
            t_entries = cand_thm_map.get(t_name, [])
            if len(t_entries) != 1:
                violations.append(f"PG-V42-MISSING-OR-DUPLICATE-THM:{t_name}")
            elif t_entries[0] != s_sig:
                violations.append(f"PG-V42-THM-SIGNATURE-DRIFT:{t_name}")

        return {"faithful": len(violations) == 0, "violations": violations}

    @classmethod
    def build_lean4_differential_replay_harness(
        cls,
        pairs: Sequence[SpecFaithPairV41],
        *,
        use_faithful: bool = True,
    ) -> str:
        lines: List[str] = [
            "set_option autoImplicit false",
            "set_option warningAsError true",
            "",
        ]
        binder_re = re.compile(r"\(\s*([A-Za-z0-9_'\s]+?)\s*:\s*([^()]+)\)")

        for idx, pr in enumerate(pairs):
            clean_spec = SpecFaith500BidirectionalAuditorV41._strip_comments(pr.spec_lean)
            cand_raw = pr.faithful_lean if use_faithful else pr.unfaithful_lean
            clean_cand = SpecFaith500BidirectionalAuditorV41._strip_comments(cand_raw)

            spec_defs, spec_thms = cls.extract_full_decls(clean_spec)
            spec_ns = f"__SpecRef_{idx:03d}"
            cand_ns = f"__CandSub_{idx:03d}"

            lines.append(f"namespace {spec_ns}")
            for blk in cls.split_top_declarations(clean_spec):
                if blk.startswith("def "):
                    lines.append(f"  {blk}")
            lines.append(f"end {spec_ns}")

            lines.append(f"namespace {cand_ns}")
            for raw_ln in clean_cand.splitlines():
                s_ln = raw_ln.strip()
                if not s_ln or s_ln.startswith("set_option "):
                    continue
                lines.append(f"  {raw_ln}")
            lines.append(f"end {cand_ns}")

            def_names: List[str] = []
            for d_name, _dsig, _dbody in spec_defs:
                def_names.append(d_name)
                lines.append(
                    f"theorem __replay_def_{idx:03d}_{d_name} : @{spec_ns}.{d_name} = @{cand_ns}.{d_name} := rfl"
                )

            for t_name, t_sig, _ in spec_thms:
                colon_depth = 0
                split_pos = -1
                for ci, ch in enumerate(t_sig):
                    if ch == "(":
                        colon_depth += 1
                    elif ch == ")":
                        colon_depth -= 1
                    elif ch == ":" and colon_depth == 0:
                        split_pos = ci
                        break
                assert split_pos >= 0, f"Malformed spec theorem signature: {t_sig}"
                binders_part = t_sig[:split_pos].strip()
                goal_part = t_sig[split_pos + 1:].strip()
                for dn in def_names:
                    goal_part = re.sub(rf"\b{re.escape(dn)}\b", f"{spec_ns}.{dn}", goal_part)

                arg_names: List[str] = []
                for m_b in binder_re.finditer(binders_part):
                    for tok in m_b.group(1).split():
                        arg_names.append(tok.lstrip("_") if tok != "_" else "_")
                clean_binders = re.sub(r"\(\s*_([A-Za-z0-9_']+)\s*:", r"(\1 :", binders_part)
                applied_args = (" " + " ".join(arg_names)) if arg_names else ""
                lines.append(
                    f"theorem __replay_thm_{idx:03d}_{t_name} {clean_binders} : {goal_part} :="
                )
                lines.append(f"  @{cand_ns}.{t_name}{applied_args}")
                lines.append(f"#print axioms __replay_thm_{idx:03d}_{t_name}")
            lines.append("")

        harness = "\n".join(lines)
        assert_kural3_zero_chr36_v42(harness)
        return harness

    @classmethod
    def verify_kernel_axiom_stdout(cls, lean_stdout: str) -> Dict[str, Any]:
        checked = 0
        illegal_axioms: List[str] = []
        for ln in lean_stdout.splitlines():
            ln_s = ln.strip()
            if not ln_s:
                continue
            if "does not depend on any axioms" in ln_s:
                checked += 1
            elif "depends on axioms:" in ln_s:
                checked += 1
                m = re.search(r"\[(.*?)\]", ln_s)
                if m:
                    axs = [x.strip() for x in m.group(1).split(",") if x.strip()]
                    for ax in axs:
                        if ax not in cls.ALLOWED_KERNEL_AXIOMS:
                            illegal_axioms.append(ax)
        return {
            "declarations_axiom_checked": checked,
            "illegal_axioms_found": illegal_axioms,
            "pure_kernel_whitelist_ok": (checked > 0 and len(illegal_axioms) == 0),
        }


OPERATOR_CORPUS_24_V42: Tuple[Tuple[str, str], ...] = OPERATOR_CORPUS_20_V41 + (
    (
        "op21_elond_online_threshold",
        "def op21(alpha_q, step_t, prev_discoveries):\n"
        "    gamma_t = 1.0 / (step_t * (step_t + 1))\n"
        "    return 1.0 / (alpha_q * gamma_t * (prev_discoveries + 1))\n",
    ),
    (
        "op22_esaffron_cand_lag_alpha",
        "def op22(w0, alpha_q, cand_lags, lam):\n"
        "    base = w0 / ((1 + cand_lags[0]) * (2 + cand_lags[0]))\n"
        "    bonuses = sum(alpha_q / ((1 + c) * (2 + c)) for c in cand_lags[1:])\n"
        "    return min(lam, (1.0 - lam) * (base + bonuses))\n",
    ),
    (
        "op23_nice_td_join_ie_cost",
        "def op23(mask_l, mask_r, nodes_l, nodes_r, bag_sel):\n"
        "    shared_cnt = sum(1 for s in bag_sel if s >= 0)\n"
        "    return (mask_l | mask_r, nodes_l + nodes_r - shared_cnt)\n",
    ),
    (
        "op24_lean_replay_axiom_guard",
        "def op24(axiom_names):\n"
        "    allowed = {'propext', 'Quot.sound', 'Classical.choice'}\n"
        "    return all(ax in allowed for ax in axiom_names)\n",
    ),
)


def run_specfaith_560_and_24op_vendi_benchmark_v42() -> Dict[str, Any]:
    pairs = build_specfaith_560_benchmark_v42()
    v41_tp = v42_tp = 0
    v42_fp = 0
    v41_stealth60_caught = 0
    v42_stealth60_caught = 0
    per_tax: Dict[str, Dict[str, int]] = {
        tc: {"total": 0, "v41_caught": 0, "v42_caught": 0} for tc, _ in SPECFAITH_16_TAXONOMIES_V42
    }

    for pr in pairs:
        per_tax[pr.taxonomy_code]["total"] += 1
        f42 = SpecFaith560DifferentialReplayAuditorV42.audit_candidate_v42(pr.spec_lean, pr.faithful_lean)
        if not f42["faithful"]:
            v42_fp += 1
        u41 = SpecFaith500BidirectionalAuditorV41.audit_candidate(pr.spec_lean, pr.unfaithful_lean)
        if not u41["faithful"]:
            v41_tp += 1
            per_tax[pr.taxonomy_code]["v41_caught"] += 1
            if pr.taxonomy_code.startswith(("SF11", "SF12", "SF13", "SF14", "SF15", "SF16")):
                v41_stealth60_caught += 1
        u42 = SpecFaith560DifferentialReplayAuditorV42.audit_candidate_v42(pr.spec_lean, pr.unfaithful_lean)
        if not u42["faithful"]:
            v42_tp += 1
            per_tax[pr.taxonomy_code]["v42_caught"] += 1
            if pr.taxonomy_code.startswith(("SF11", "SF12", "SF13", "SF14", "SF15", "SF16")):
                v42_stealth60_caught += 1

    assert v41_stealth60_caught == 0 and v42_stealth60_caught == 60
    assert v41_tp == 500 and v42_tp == 560 and v42_fp == 0

    sample_32: List[SpecFaithPairV41] = []
    seen_tax_cnt: Dict[str, int] = {}
    for pr in pairs:
        c = seen_tax_cnt.get(pr.taxonomy_code, 0)
        if c < 2:
            sample_32.append(pr)
            seen_tax_cnt[pr.taxonomy_code] = c + 1
    assert len(sample_32) == 32
    gold_harness = SpecFaith560DifferentialReplayAuditorV42.build_lean4_differential_replay_harness(
        sample_32, use_faithful=True
    )

    tax_vecs: List[List[float]] = []
    first_of_tax: Dict[str, SpecFaithPairV41] = {}
    for pr in pairs:
        if pr.taxonomy_code not in first_of_tax:
            first_of_tax[pr.taxonomy_code] = pr
    for tc, _ in SPECFAITH_16_TAXONOMIES_V42:
        sample_p = first_of_tax[tc]
        v = [0.0] * 48
        tokens = re.findall(r"[A-Za-z_]+|\u00ab|\u00bb|<=|<|%|:=", sample_p.unfaithful_lean)
        for j_i in range(len(tokens) - 1):
            bi = f"{tc[:4]}:{tokens[j_i]}->{tokens[j_i + 1]}"
            h = int.from_bytes(hashlib.blake2b(bi.encode("utf-8"), digest_size=8).digest(), "little")
            v[h % 48] += 1.0 if ((h >> 63) & 1) == 0 else -1.0
        nrm = (sum(x * x for x in v) ** 0.5) or 1.0
        tax_vecs.append([x / nrm for x in v])
    spec16_vendi = compute_dual_vendi_metrics_v41(tax_vecs, [1.0] * 16)

    op_vecs = [compute_ast_pdg_embedding_v41(sc) for _, sc in OPERATOR_CORPUS_24_V42]
    op24_vendi = compute_dual_vendi_metrics_v41(op_vecs, [0.99] * 24)
    assert spec16_vendi["dual_vendi_min"] >= 3.0 and op24_vendi["dual_vendi_min"] >= 3.0
    assert not spec16_vendi["sybil_detected"] and not op24_vendi["sybil_detected"]

    return {
        "total_pairs": len(pairs),
        "total_candidate_files_evaluated": 2 * len(pairs),
        "v41_stealth_sf11_sf16_caught_of_60": v41_stealth60_caught,
        "v42_stealth_sf11_sf16_caught_of_60": v42_stealth60_caught,
        "v41_overall_sabotage_recall_bps": (v41_tp * 10000) // len(pairs),
        "v42_overall_sabotage_recall_bps": (v42_tp * 10000) // len(pairs),
        "v42_faithful_false_positive_bps": (v42_fp * 10000) // len(pairs),
        "gold_32_differential_replay_harness_bytes": len(gold_harness.encode("utf-8")),
        "gold_32_differential_replay_sha256": hashlib.sha256(gold_harness.encode("utf-8")).hexdigest(),
        "per_taxonomy_summary": per_tax,
        "specfaith_16taxonomy_vendi": spec16_vendi,
        "operator_24_ast_pdg_vendi": op24_vendi,
    }


def rfc8785_jcs_bytes_v42(obj: Any) -> bytes:
    txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    assert_kural3_zero_chr36_v42(txt)
    return txt.encode("utf-8")


def emit_online_elond_saffron_pr_sarif_v210(
    pr_stream_events: Sequence[Mapping[str, Any]],
    *,
    alpha_fdr: Fraction = Fraction(1, 20),
    mode: str = "adaptive_esaffron",
) -> Dict[str, Any]:
    ctrl = OnlineAdaptiveELondSaffronControllerV42(alpha_fdr, mode=mode)
    results: List[Dict[str, Any]] = []
    for item in pr_stream_events:
        ev = Fraction(str(item.get("e_value", "0")))
        dec = ctrl.step(ev)
        if dec.rejected:
            uri = str(item.get("uri", f"pr_{dec.step_t}.py"))
            ln = max(1, int(item.get("line", 1)))
            results.append(
                {
                    "ruleId": f"PG-V42-ONLINE-{mode.upper()}-REJECT",
                    "level": "error",
                    "message": {
                        "text": (
                            f"[{uri}:{ln}] Online {mode} PR rejection at step t={dec.step_t} "
                            f"(E_t={float(dec.e_value):.2f} >= 1/alpha_t={float(dec.required_e_threshold):.2f}, "
                            f"discoveries={dec.cumulative_discoveries})."
                        )
                    },
                    "locations": [{"physicalLocation": {"artifactLocation": {"uri": uri}, "region": {"startLine": ln}}}],
                }
            )
    sarif = {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "proofgate-elond-saffron-twdag-replay-v42",
                        "version": "4.2.0",
                        "informationUri": "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth",
                    }
                },
                "results": results,
            }
        ],
    }
    assert_kural3_zero_chr36_v42(json.dumps(sarif, sort_keys=True))
    return sarif


def run_full_elond_twdag_replay_v42_verification(
    pbt_trials: int = 10000,
    seed: int = 20261127,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    assert_kural3_zero_chr36_v42(GATE_SOURCE_CANONICAL_V42)
    if "__file__" in globals() and pathlib.Path(__file__).is_file():
        _cp = pathlib.Path(__file__)
        assert_kural3_zero_chr36_v42(_cp.read_text(encoding="utf-8"))
        _sp = _cp.parent / "_elond_saffron_gate_v42.py"
        if _sp.is_file():
            assert_kural3_zero_chr36_v42(_sp.read_text(encoding="utf-8"))

    gate_ast = ast.parse(GATE_SOURCE_CANONICAL_V42).body[0]
    forbidden_ast = (
        ast.Match,
        ast.Import,
        ast.ImportFrom,
        ast.Call,
        ast.Attribute,
        ast.Try,
        ast.For,
        ast.While,
        ast.ListComp,
        ast.GeneratorExp,
        ast.Raise,
        ast.Lambda,
        ast.JoinedStr,
        ast.FormattedValue,
    )
    for nd in ast.walk(gate_ast):
        assert not isinstance(nd, forbidden_ast), f"Forbidden AST node in v4.2 gate: {type(nd).__name__}"

    class StealthInt(int):
        def __pos__(self) -> "StealthInt":
            return self

    class NuclearDunderBomb:
        def __getattribute__(self, name: str) -> Any:
            raise RuntimeError(f"dunder:{name}")

        def __repr__(self) -> str:
            raise RuntimeError("repr_bomb")

        def __str__(self) -> str:
            raise RuntimeError("str_bomb")

        def __eq__(self, other: object) -> bool:
            raise RuntimeError("eq_bomb")

        def __ne__(self, other: object) -> bool:
            raise RuntimeError("ne_bomb")

        def __hash__(self) -> int:
            raise RuntimeError("hash_bomb")

    valid_base = [1, 1, 86, 90, 100]
    adv_probes = (
        None,
        True,
        False,
        1.0,
        -0.0,
        float("nan"),
        float("inf"),
        1 + 2j,
        "1",
        "86",
        "-1",
        "",
        "007",
        (1,),
        [1],
        {1: 2},
        {1},
        object(),
        Decimal("1"),
        Fraction(1, 1),
        StealthInt(0),
        StealthInt(1),
        StealthInt(86),
        StealthInt(90),
        StealthInt(100),
        StealthInt(7500),
        NuclearDunderBomb(),
        257,
        7500,
        -100,
        -6,
        106,
    )
    rejected = total_adv = 0
    for slot in range(5):
        for pr in adv_probes:
            total_adv += 1
            args = list(valid_base)
            args[slot] = pr
            assert konu4_elond_twdag_replay_v42_gate_bps(*args) == -30000
            rejected += 1

    assert konu4_elond_twdag_replay_v42_gate_bps(50, 1, 86, 90, 100) == -29000
    assert konu4_elond_twdag_replay_v42_gate_bps(1, 50, 86, 90, 100) == -29000
    assert konu4_elond_twdag_replay_v42_gate_bps(1, 1, 101, 90, 100) == -29000
    assert konu4_elond_twdag_replay_v42_gate_bps(0, 1, 86, 90, 100) == -26000
    assert konu4_elond_twdag_replay_v42_gate_bps(1, 1, 29, 90, 100) == -26000
    assert konu4_elond_twdag_replay_v42_gate_bps(1, 1, 30, 40, 99) == 4200
    assert konu4_elond_twdag_replay_v42_gate_bps(1, 1, 100, 100, 100) == 8560
    assert konu4_elond_twdag_replay_v42_gate_bps(1, 1, 37, 47, 100) == 4816
    assert konu4_elond_twdag_replay_v42_gate_bps(1, 1, 86, 90, 100) == 7700

    rng = random.Random(seed)
    min_pass = 4200
    max_fail = -26000
    pockets = 0
    hessians: Set[int] = set()
    steps = (7, 6, 1)
    for trial in range(pbt_trials):
        xs = (
            [1, 1, rng.randint(30, 100), rng.randint(40, 100), rng.randint(99, 100)]
            if (trial % 2 == 0)
            else [rng.randint(-2, 2), rng.randint(-2, 2), rng.randint(-5, 105), rng.randint(-5, 105), rng.randint(97, 102)]
        )
        sc = konu4_elond_twdag_replay_v42_gate_bps(*xs)
        if sc >= 0:
            assert 4200 <= sc <= 8560
            min_pass = min(min_pass, sc)
        else:
            assert sc in (-29000, -26000)
            max_fail = max(max_fail, sc)
        b = [rng.randint(30, 93), rng.randint(40, 94), 99]
        for i, j in ((0, 1), (0, 2), (1, 2)):
            b00, b10, b01, b11 = list(b), list(b), list(b), list(b)
            b10[i] += steps[i]
            b01[j] += steps[j]
            b11[i] += steps[i]
            b11[j] += steps[j]
            h_ij = (
                konu4_elond_twdag_replay_v42_gate_bps(1, 1, *b11)
                + konu4_elond_twdag_replay_v42_gate_bps(1, 1, *b00)
                - konu4_elond_twdag_replay_v42_gate_bps(1, 1, *b10)
                - konu4_elond_twdag_replay_v42_gate_bps(1, 1, *b01)
            )
            hessians.add(h_ij)
            if h_ij < 0:
                pockets += 1
    assert min_pass - max_fail == 30200 and hessians == {2} and pockets == 0

    d04_audit = verify_v41_gate_d04_parity_gap_v42()
    online_bench = run_online_elond_saffron_stream_benchmark_v42(n_streams=120, horizon_t=200, seed=seed)
    tw_bench = run_tw_nice_td_shared_dag_benchmark_v42()
    spec_bench = run_specfaith_560_and_24op_vendi_benchmark_v42()

    grant_manifest = {
        "aws_oss_nov30_2026": {
            "program_code": "AWS-OSS-NOV30-2026",
            "submission_channel": "awsopensourcecredits@amazon.com",
            "deadline_iso": "2026-11-30",
            "total_credit_request_usd": "1000.00 USD",
            "lock80_active_cap_usd": "798.00 USD",
            "safety_reserve_usd": "202.00 USD",
            "card_overage_usd": "0.00 USD",
            "license": "MIT",
        },
        "ai_for_math_seed_grant": {
            "pitch_ref": "PITCH-E68B17D57704",
            "sponsor": "Renaissance Philanthropy & XTX Markets AI for Math Fund",
            "seed_request_usd": "68000.00 USD",
            "milestone_split_usd": ["24000.00 USD", "24000.00 USD", "20000.00 USD"],
            "m1_benchmark": "SpecFaith-560 (560 paired Lean 4 tasks across 16 taxonomies + live kernel differential replay)",
            "m1_recall_bps": spec_bench["v42_overall_sabotage_recall_bps"],
            "m1_false_positive_bps": spec_bench["v42_faithful_false_positive_bps"],
        },
    }

    leaves = [
        {"leaf_id": "00_v42_d04_slot12_parity_closure", "data": d04_audit},
        {"leaf_id": "01_online_elond_esaffron_stream_fdr", "data": online_bench},
        {"leaf_id": "02_treewidth_nice_td_n264_shared_dag", "data": tw_bench},
        {"leaf_id": "03_specfaith_560_differential_replay", "data": spec_bench},
        {"leaf_id": "04_grants_aws_nov30_and_ai4math", "data": grant_manifest},
    ]
    merkle_root = Rfc6962MerkleV41.root_hex([rfc8785_jcs_bytes_v42(lf) for lf in leaves])

    elond_saffron_ok = int(
        online_bench["closed_elond_supfdr_bps"] <= 500
        and online_bench["arbitrary_dependence_within_budget"] is True
        and online_bench["adaptive_esaffron_terminal_fdr_bps"] <= 500
        and online_bench["adaptive_esaffron_late_defect_recall_bps"] >= 9500
    )
    twdag_replay_ok = int(
        tw_bench["small_36_archetypes_exact_bnb_parity"] == "36/36"
        and tw_bench["large_corridor_reachable_eclasses"] >= 250
        and tw_bench["robertson_seymour_axioms_verified"] is True
        and spec_bench["v42_overall_sabotage_recall_bps"] == 10000
        and spec_bench["v42_faithful_false_positive_bps"] == 0
    )
    vendi_d10 = min(
        spec_bench["specfaith_16taxonomy_vendi"]["dual_vendi_d10"],
        spec_bench["operator_24_ast_pdg_vendi"]["dual_vendi_d10"],
    )
    gain_pct = min(
        100,
        int(
            round(
                (
                    0.5 * online_bench["adaptive_esaffron_late_defect_recall_bps"]
                    + 0.5 * tw_bench["dag_node_reduction_vs_unfolded_tree_bps"]
                )
                / 100.0
            )
        ),
    )
    live_inputs = [elond_saffron_ok, twdag_replay_ok, vendi_d10, gain_pct, 100]
    live_gate_bps = konu4_elond_twdag_replay_v42_gate_bps(*live_inputs)
    assert live_gate_bps >= 4200

    summary = {
        "work_item": "IS-K4-ELOND-SAFFRON-TWDAG-REPLAY-V42-20261127",
        "package": "alplab-vendi-ast-synth",
        "version": "4.2.0",
        "operator_id": "konu4_elond_twdag_replay_v42_gate_bps",
        "kural3_chr36_count": 0,
        "zero_dunder_pure_ast_verified": True,
        "adversarial_probes_rejected": f"{rejected}/{total_adv}",
        "pbt_trials": pbt_trials,
        "separation_gap_bps": min_pass - max_fail,
        "exact_discrete_hessians": sorted(hessians),
        "submodular_pockets": pockets,
        "v42_d04_parity_closure": d04_audit,
        "online_elond_saffron_benchmark": online_bench,
        "tw_nice_td_shared_dag_benchmark": tw_bench,
        "specfaith_560_and_vendi_benchmark": spec_bench,
        "grant_readiness_manifest": grant_manifest,
        "rfc6962_merkle_root": merkle_root,
        "live_gate_inputs": live_inputs,
        "live_gate_score_bps": live_gate_bps,
        "canonical_lean4_thm32_witness_bps": konu4_elond_twdag_replay_v42_gate_bps(1, 1, 86, 90, 100),
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "marginal_api_cost_usd": "0.0000 USD",
    }
    jcs_raw = rfc8785_jcs_bytes_v42(summary)
    summary["receipt_jcs_sha256"] = hashlib.sha256(jcs_raw).hexdigest()
    return summary


def main_cli_v42(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="proofgate-elond-twdag-replay-v42",
        description="Online Adaptive e-LOND/e-SAFFRON + Treewidth Nice-TD Shared-DAG + SpecFaith-560 Differential Replay v4.2.0",
    )
    parser.add_argument("--json-out", type=str, default="")
    parser.add_argument("--emit-replay-lean", type=str, default="")
    args = parser.parse_args(list(argv) if argv is not None else None)
    rep = run_full_elond_twdag_replay_v42_verification()
    out_txt = json.dumps(rep, indent=2, sort_keys=True)
    assert_kural3_zero_chr36_v42(out_txt)
    if args.json_out:
        pathlib.Path(args.json_out).write_text(out_txt + "\n", encoding="utf-8")
    if args.emit_replay_lean:
        pairs = build_specfaith_560_benchmark_v42()
        sample_32: List[SpecFaithPairV41] = []
        seen_c: Dict[str, int] = {}
        for pr in pairs:
            c = seen_c.get(pr.taxonomy_code, 0)
            if c < 2:
                sample_32.append(pr)
                seen_c[pr.taxonomy_code] = c + 1
        harness = SpecFaith560DifferentialReplayAuditorV42.build_lean4_differential_replay_harness(sample_32, use_faithful=True)
        pathlib.Path(args.emit_replay_lean).write_text(harness, encoding="utf-8")
    print(out_txt)
    return 0


if __name__ == "__main__":
    sys.exit(main_cli_v42())
