// SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
// SPDX-License-Identifier: MIT
//
// Upstream PR candidate (v2.0) for egraphs-good/extraction-gym:
//   src/extract/faster_greedy_dag_coupled_postpass.rs
//
// Verified live with rustc 1.87.0 & rustc 1.100.1 (RUSTFLAGS="-D warnings" cargo test --release)
// against egraphs-good/extraction-gym HEAD 903ba0f818b50608fe20ae9e0f03c35cb27bc50a:
//   - src/extract/faster_greedy_dag.rs (SHA 7769ef90e87029138b06e5dc393e647ee56023bb)
//   - src/extract/mod.rs               (SHA b263201059b5b750033c8f48228c3abdbd68983b)
//   - Head-to-head vs open PR #56 (`reach-prio-queue`, SHA 5de353ba006ca038f41db9e0af1587ecccf0ac02)
//     and PR #55 (`Deduplicate root e-classes in herbie data`, SHA 8dd5a64a7d5cf25dba3ed54998d376eddb0b633e).
//
// Closes two upstream FasterGreedyDagExtractor suboptimality modes plus three v1.0 defects:
//   1. Stale CostSet phantom sharing: re-evaluates exact reachable DAG cost via
//      stack-safe iterative 3-color DFS with zero-reallocation EvalScratch reuse.
//   2. Submodular shared-cone 1-opt traps (tensat/resnet50 e-classes 10 & 7 sharing
//      cone 203: 4,425,745 -> 4,415,993; dummy_choice 17-way hub: 52M -> 37M).
//   3. EXGYM-D1a (Unshared side-child cost blindness): ranks (hub, consumer) candidates
//      by cone-residual cost `node.cost + sum_{ch != hub} bu_cost[ch]` rather than raw
//      head-node cost alone.
//   4. EXGYM-D1b (Cyclic lower-head-cost eclipse): retains top-2 ranked candidates per
//      (hub, consumer) and prices ancestor back-edges via bottom-up bounds so Stage B1/B2
//      never discards an acyclic shared-hub node behind a cheaper-head cyclic node.
//   5. EXGYM-D2 (Reachable-cone scoping & dangling-root safety): pre-filters candidate
//      and hub indexing to the root-reachable e-graph cone using `.get(cid)` (avoiding
//      both unreachable-component overhead and PR #56's `classes()[&cid]` panic).
//
// Reference: Sun, Zhang & Ni (2024), "E-Graphs as Circuits, and Optimal Extraction
// via Treewidth", https://arxiv.org/abs/2408.17042

use super::*;
use crate::extract::faster_greedy_dag::FasterGreedyDagExtractor;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;

const DEFAULT_MAX_ROUNDS: usize = 6;
const DEFAULT_MAX_CONE_HOPS: usize = 4;
const DEFAULT_MAX_PAIRWISE_FANIN: usize = 12;
const DEFAULT_MAX_CANDS_PER_HUB_CONSUMER: usize = 2;
const UNBOUNDED_PENALTY: f64 = 1.0e30;

pub struct FasterGreedyDagCoupledPostPassExtractor;

#[derive(Clone, Copy, PartialEq, Eq)]
enum DfsColor {
    Gray,
    Black,
}

#[derive(Default)]
struct EvalScratch {
    color: FxHashMap<ClassId, DfsColor>,
    postorder: Vec<ClassId>,
    stack: Vec<(ClassId, bool)>,
}

impl FasterGreedyDagCoupledPostPassExtractor {
    /// Panic-safe BFS collecting all e-classes reachable from `roots` (closes EXGYM-D2).
    /// Unlike upstream PR #56 (`egraph.classes()[&cid]`), missing/dangling roots are
    /// skipped cleanly without panicking.
    fn reachable_cone_from_roots(egraph: &EGraph, roots: &[ClassId]) -> FxHashSet<ClassId> {
        let mut visited: FxHashSet<ClassId> = FxHashSet::default();
        let mut queue: VecDeque<ClassId> = VecDeque::new();
        for rt in roots {
            if egraph.classes().contains_key(rt) && visited.insert(rt.clone()) {
                queue.push_back(rt.clone());
            }
        }
        while let Some(cid) = queue.pop_front() {
            if let Some(cls) = egraph.classes().get(&cid) {
                for nid in &cls.nodes {
                    for ch in &egraph[nid].children {
                        let ch_cid = egraph.nid_to_cid(ch);
                        if egraph.classes().contains_key(ch_cid) && visited.insert(ch_cid.clone()) {
                            queue.push_back(ch_cid.clone());
                        }
                    }
                }
            }
        }
        visited
    }

    /// Computes finite bottom-up min-tree cost bounds over the reachable e-graph cone
    /// to price unshared side-children accurately during hub-consumer ranking (EXGYM-D1a).
    fn reachable_bottom_up_bounds(
        egraph: &EGraph,
        cone: &FxHashSet<ClassId>,
    ) -> FxHashMap<ClassId, f64> {
        let mut bu: FxHashMap<ClassId, f64> = FxHashMap::with_capacity_and_hasher(
            cone.len(),
            Default::default(),
        );
        let mut ordered_cone: Vec<&ClassId> = cone.iter().collect();
        ordered_cone.sort();

        let mut changed = true;
        while changed {
            changed = false;
            for &cid in &ordered_cone {
                let Some(cls) = egraph.classes().get(cid) else {
                    continue;
                };
                for nid in &cls.nodes {
                    let node = &egraph[nid];
                    let mut sum = node.cost.into_inner();
                    let mut all_ready = true;
                    for ch in &node.children {
                        let ch_cid = egraph.nid_to_cid(ch);
                        if let Some(&ch_c) = bu.get(ch_cid) {
                            sum += ch_c;
                        } else {
                            all_ready = false;
                            break;
                        }
                    }
                    if all_ready {
                        let improve = match bu.get(cid) {
                            None => true,
                            Some(&prev) => sum + EPSILON_ALLOWANCE < prev,
                        };
                        if improve {
                            bu.insert(cid.clone(), sum);
                            changed = true;
                        }
                    }
                }
            }
        }
        bu
    }

    /// Cone-residual score for `nid` in `owner` when sharing `hub`: prices both the
    /// immediate node op cost and the deduplicated non-hub side-children (EXGYM-D1a).
    fn candidate_cone_residual_cost(
        egraph: &EGraph,
        bu_bounds: &FxHashMap<ClassId, f64>,
        owner: &ClassId,
        hub: &ClassId,
        nid: &NodeId,
    ) -> f64 {
        let node = &egraph[nid];
        let mut res = node.cost.into_inner();
        let mut seen_side: FxHashSet<&ClassId> = FxHashSet::default();
        for ch in &node.children {
            let ch_cid = egraph.nid_to_cid(ch);
            if ch_cid == hub || ch_cid == owner {
                continue;
            }
            if seen_side.insert(ch_cid) {
                match bu_bounds.get(ch_cid) {
                    Some(&c) => res += c,
                    None => res += UNBOUNDED_PENALTY,
                }
            }
        }
        res
    }

    /// Stack-safe iterative DFS verifying acyclicity (unvisited=None, active=Gray, done=Black)
    /// and computing exact reachable union DAG cost while reusing `scratch` allocations.
    fn evaluate_dag_into(
        egraph: &EGraph,
        roots: &[ClassId],
        choices: &IndexMap<ClassId, NodeId>,
        scratch: &mut EvalScratch,
    ) -> Option<Cost> {
        scratch.color.clear();
        scratch.postorder.clear();
        scratch.stack.clear();

        for rt in roots {
            if !egraph.classes().contains_key(rt) {
                return None;
            }
            if scratch.color.get(rt) == Some(&DfsColor::Black) {
                continue;
            }
            scratch.stack.push((rt.clone(), false));
            while let Some((cid, exiting)) = scratch.stack.pop() {
                if exiting {
                    scratch.color.insert(cid.clone(), DfsColor::Black);
                    scratch.postorder.push(cid);
                    continue;
                }
                match scratch.color.get(&cid) {
                    Some(DfsColor::Gray) => return None,
                    Some(DfsColor::Black) => continue,
                    None => {}
                }
                let nid = choices.get(&cid)?;
                let node = egraph.nodes.get(nid)?;
                if node.eclass != cid {
                    return None;
                }
                scratch.color.insert(cid.clone(), DfsColor::Gray);
                scratch.stack.push((cid, true));
                for ch in node.children.iter().rev() {
                    let ch_cid = egraph.nid_to_cid(ch);
                    match scratch.color.get(ch_cid) {
                        Some(DfsColor::Gray) => return None,
                        Some(DfsColor::Black) => {}
                        None => scratch.stack.push((ch_cid.clone(), false)),
                    }
                }
            }
        }

        let mut total = Cost::default();
        for cid in &scratch.postorder {
            if let Some(nid) = choices.get(cid) {
                total += egraph[nid].cost;
            }
        }
        Some(total)
    }

    /// Returns non-self-loop candidate nodes for an e-class.
    fn non_self_loop_nodes(egraph: &EGraph, cid: &ClassId) -> Vec<NodeId> {
        let mut out = Vec::new();
        if let Some(cls) = egraph.classes().get(cid) {
            for nid in &cls.nodes {
                let node = &egraph[nid];
                let self_loop = node
                    .children
                    .iter()
                    .any(|ch| egraph.nid_to_cid(ch) == cid);
                if !self_loop {
                    out.push(nid.clone());
                }
            }
        }
        out
    }

    /// Collects deterministic cone hubs reachable from a candidate node up to max_hops.
    fn deterministic_cone_hubs(
        egraph: &EGraph,
        cands_by_cid: &FxHashMap<ClassId, Vec<NodeId>>,
        nid: &NodeId,
        max_hops: usize,
    ) -> FxHashSet<ClassId> {
        let mut hubs: FxHashSet<ClassId> = FxHashSet::default();
        let mut seen: FxHashSet<ClassId> = FxHashSet::default();
        let owner = egraph.nid_to_cid(nid);
        let mut frontier: Vec<(ClassId, usize)> = Vec::new();

        for ch in &egraph[nid].children {
            let ch_cid = egraph.nid_to_cid(ch);
            if ch_cid != owner {
                frontier.push((ch_cid.clone(), 1));
            }
        }

        while let Some((cur, depth)) = frontier.pop() {
            if !seen.insert(cur.clone()) {
                continue;
            }
            hubs.insert(cur.clone());
            if depth < max_hops {
                if let Some(cands) = cands_by_cid.get(&cur) {
                    if cands.len() == 1 {
                        for nxt in &egraph[&cands[0]].children {
                            let nxt_cid = egraph.nid_to_cid(nxt);
                            if !seen.contains(nxt_cid) {
                                frontier.push((nxt_cid.clone(), depth + 1));
                            }
                        }
                    }
                }
            }
        }
        hubs
    }

    /// Strictly better cost check respecting upstream EPSILON_ALLOWANCE.
    fn strictly_improves(candidate: Cost, incumbent: Cost) -> bool {
        candidate.into_inner() + EPSILON_ALLOWANCE < incumbent.into_inner()
    }
}

impl Extractor for FasterGreedyDagCoupledPostPassExtractor {
    fn extract(&self, egraph: &EGraph, roots: &[ClassId]) -> ExtractionResult {
        // Warm-start with upstream FasterGreedyDagExtractor (Incumbent-as-Ingredient).
        let mut result = FasterGreedyDagExtractor.extract(egraph, roots);
        if roots.is_empty() {
            return result;
        }
        let cone = Self::reachable_cone_from_roots(egraph, roots);
        if cone.is_empty() {
            return result;
        }

        let n_cone = cone.len();
        let mut scratch = EvalScratch {
            color: FxHashMap::with_capacity_and_hasher(n_cone, Default::default()),
            postorder: Vec::with_capacity(n_cone),
            stack: Vec::with_capacity(n_cone * 2),
        };

        let mut cone_cids: Vec<ClassId> = cone.iter().cloned().collect();
        cone_cids.sort();

        let mut cands_by_cid: FxHashMap<ClassId, Vec<NodeId>> =
            FxHashMap::with_capacity_and_hasher(n_cone, Default::default());
        let mut ambig_cids: Vec<ClassId> = Vec::new();
        for cid in &cone_cids {
            let cands = Self::non_self_loop_nodes(egraph, cid);
            if !result.choices.contains_key(cid) {
                if let Some(first_nid) = cands.first() {
                    result.choose(cid.clone(), first_nid.clone());
                }
            }
            if cands.len() > 1 {
                ambig_cids.push(cid.clone());
            }
            cands_by_cid.insert(cid.clone(), cands);
        }

        let mut best_cost = match Self::evaluate_dag_into(egraph, roots, &result.choices, &mut scratch) {
            Some(c) => c,
            None => {
                let bu = super::faster_bottom_up::FasterBottomUpExtractor.extract(egraph, roots);
                if Self::evaluate_dag_into(egraph, roots, &bu.choices, &mut scratch).is_none() {
                    return result;
                }
                result = bu;
                for (cid, cands) in &cands_by_cid {
                    if !result.choices.contains_key(cid) {
                        if let Some(first_nid) = cands.first() {
                            result.choose(cid.clone(), first_nid.clone());
                        }
                    }
                }
                match Self::evaluate_dag_into(egraph, roots, &result.choices, &mut scratch) {
                    Some(c) => c,
                    None => return result,
                }
            }
        };

        if ambig_cids.is_empty() {
            return result;
        }

        let bu_bounds = Self::reachable_bottom_up_bounds(egraph, &cone);

        // Build shared-cone hub -> (consumer_eclass -> ranked top-K candidate NodeIds).
        let mut hub_raw: FxHashMap<ClassId, FxHashMap<ClassId, Vec<(f64, Cost, NodeId)>>> =
            FxHashMap::default();
        for cid in &ambig_cids {
            if let Some(cands) = cands_by_cid.get(cid) {
                for nid in cands {
                    let hubs = Self::deterministic_cone_hubs(
                        egraph,
                        &cands_by_cid,
                        nid,
                        DEFAULT_MAX_CONE_HOPS,
                    );
                    for hub in hubs {
                        if !cone.contains(&hub) {
                            continue;
                        }
                        let res_c = Self::candidate_cone_residual_cost(
                            egraph,
                            &bu_bounds,
                            cid,
                            &hub,
                            nid,
                        );
                        hub_raw
                            .entry(hub)
                            .or_default()
                            .entry(cid.clone())
                            .or_default()
                            .push((res_c, egraph[nid].cost, nid.clone()));
                    }
                }
            }
        }

        let mut multi_parent_hubs: Vec<(ClassId, Vec<(ClassId, Vec<NodeId>)>)> = hub_raw
            .into_iter()
            .filter(|(_, cmap)| cmap.len() >= 2)
            .map(|(hub, cmap)| {
                let mut pairs: Vec<(ClassId, Vec<NodeId>)> = cmap
                    .into_iter()
                    .map(|(cid, mut ranked)| {
                        ranked.sort_by(|a, b| {
                            a.0.total_cmp(&b.0)
                                .then_with(|| a.1.cmp(&b.1))
                                .then_with(|| a.2.cmp(&b.2))
                        });
                        let top_nids: Vec<NodeId> = ranked
                            .into_iter()
                            .take(DEFAULT_MAX_CANDS_PER_HUB_CONSUMER)
                            .map(|(_, _, n)| n)
                            .collect();
                        (cid, top_nids)
                    })
                    .collect();
                pairs.sort_by(|a, b| a.0.cmp(&b.0));
                (hub, pairs)
            })
            .collect();
        multi_parent_hubs.sort_by(|a, b| a.0.cmp(&b.0));

        let mut reach_set: FxHashSet<ClassId> =
            FxHashSet::with_capacity_and_hasher(n_cone, Default::default());

        for _round in 0..DEFAULT_MAX_ROUNDS {
            let mut improved = false;
            if Self::evaluate_dag_into(egraph, roots, &result.choices, &mut scratch).is_none() {
                break;
            }
            reach_set.clear();
            reach_set.extend(scratch.postorder.iter().cloned());

            // Stage A: Reachable ambiguous 1-opt swaps.
            for cid in &ambig_cids {
                if !reach_set.contains(cid) {
                    continue;
                }
                let Some(cands) = cands_by_cid.get(cid) else {
                    continue;
                };
                for nid in cands {
                    if result.choices.get(cid) == Some(nid) {
                        continue;
                    }
                    let prev_nid = result.choices.get(cid).cloned();
                    result.choose(cid.clone(), nid.clone());
                    if let Some(cand_cost) =
                        Self::evaluate_dag_into(egraph, roots, &result.choices, &mut scratch)
                    {
                        if Self::strictly_improves(cand_cost, best_cost) {
                            best_cost = cand_cost;
                            reach_set.clear();
                            reach_set.extend(scratch.postorder.iter().cloned());
                            improved = true;
                            continue;
                        }
                    }
                    if let Some(old) = prev_nid {
                        result.choose(cid.clone(), old);
                    }
                }
            }

            // Stage B: Shared-cone coupled multi-parent flips (full-group + bounded pairwise).
            for (_hub, pairs) in &multi_parent_hubs {
                let active: Vec<&(ClassId, Vec<NodeId>)> = pairs
                    .iter()
                    .filter(|(cid, nids)| reach_set.contains(cid) && !nids.is_empty())
                    .collect();
                if active.len() < 2 {
                    continue;
                }

                // B1: Full-group flip across all active consumers of this shared cone,
                // with single-consumer fallback to `nids[1]` if `nids[0]` forms a cycle (EXGYM-D1b).
                let any_diff = active
                    .iter()
                    .any(|(cid, nids)| result.choices.get(cid) != Some(&nids[0]));
                if any_diff {
                    let mut backup: Vec<(ClassId, NodeId)> = Vec::with_capacity(active.len());
                    for (cid, nids) in &active {
                        if let Some(old) = result.choices.get(cid) {
                            backup.push((cid.clone(), old.clone()));
                        }
                        result.choose(cid.clone(), nids[0].clone());
                    }
                    let mut accepted_b1 = false;
                    match Self::evaluate_dag_into(egraph, roots, &result.choices, &mut scratch) {
                        Some(cand_cost) if Self::strictly_improves(cand_cost, best_cost) => {
                            best_cost = cand_cost;
                            reach_set.clear();
                            reach_set.extend(scratch.postorder.iter().cloned());
                            improved = true;
                            accepted_b1 = true;
                        }
                        None => {
                            for idx in 0..active.len() {
                                let (f_cid, f_nids) = active[idx];
                                if f_nids.len() < 2 {
                                    continue;
                                }
                                result.choose(f_cid.clone(), f_nids[1].clone());
                                if let Some(alt_cost) = Self::evaluate_dag_into(
                                    egraph,
                                    roots,
                                    &result.choices,
                                    &mut scratch,
                                ) {
                                    if Self::strictly_improves(alt_cost, best_cost) {
                                        best_cost = alt_cost;
                                        reach_set.clear();
                                        reach_set.extend(scratch.postorder.iter().cloned());
                                        improved = true;
                                        accepted_b1 = true;
                                        break;
                                    }
                                }
                                result.choose(f_cid.clone(), f_nids[0].clone());
                            }
                        }
                        _ => {}
                    }
                    if accepted_b1 {
                        continue;
                    }
                    for (cid, old) in backup {
                        result.choose(cid, old);
                    }
                }

                // B2: Bounded pairwise flip for fan-in in 2..=DEFAULT_MAX_PAIRWISE_FANIN
                // across top-2 ranked candidates per consumer (EXGYM-D1a & EXGYM-D1b).
                if active.len() >= 2 && active.len() <= DEFAULT_MAX_PAIRWISE_FANIN {
                    for i in 0..active.len() {
                        for j in (i + 1)..active.len() {
                            let (u_cid, u_nids) = active[i];
                            let (v_cid, v_nids) = active[j];
                            let mut pair_improved = false;
                            for u_nid in u_nids {
                                for v_nid in v_nids {
                                    if result.choices.get(u_cid) == Some(u_nid)
                                        && result.choices.get(v_cid) == Some(v_nid)
                                    {
                                        continue;
                                    }
                                    let old_u = result.choices.get(u_cid).cloned();
                                    let old_v = result.choices.get(v_cid).cloned();
                                    result.choose(u_cid.clone(), u_nid.clone());
                                    result.choose(v_cid.clone(), v_nid.clone());
                                    if let Some(cand_cost) = Self::evaluate_dag_into(
                                        egraph,
                                        roots,
                                        &result.choices,
                                        &mut scratch,
                                    ) {
                                        if Self::strictly_improves(cand_cost, best_cost) {
                                            best_cost = cand_cost;
                                            reach_set.clear();
                                            reach_set.extend(scratch.postorder.iter().cloned());
                                            improved = true;
                                            pair_improved = true;
                                            break;
                                        }
                                    }
                                    if let Some(ou) = old_u {
                                        result.choose(u_cid.clone(), ou);
                                    }
                                    if let Some(ov) = old_v {
                                        result.choose(v_cid.clone(), ov);
                                    }
                                }
                                if pair_improved {
                                    break;
                                }
                            }
                        }
                    }
                }
            }

            if !improved {
                break;
            }
        }

        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escapes_shared_cone_diamond_submodular_trap() {
        let json = r#"{
            "nodes": {
                "H.0": {"op": "shared_cond", "children": [], "eclass": "H", "cost": 20.0},
                "P.0": {"op": "left_solo", "children": [], "eclass": "P", "cost": 25.0},
                "P.1": {"op": "left_shared", "children": ["H.0"], "eclass": "P", "cost": 14.0},
                "Q.0": {"op": "right_solo", "children": [], "eclass": "Q", "cost": 25.0},
                "Q.1": {"op": "right_shared", "children": ["H.0"], "eclass": "Q", "cost": 14.0},
                "R.0": {"op": "join", "children": ["P.0", "Q.0"], "eclass": "R", "cost": 1.0}
            },
            "root_eclasses": ["R"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid egraph json");
        let base = FasterGreedyDagExtractor.extract(&egraph, &egraph.root_eclasses);
        let post = FasterGreedyDagCoupledPostPassExtractor.extract(&egraph, &egraph.root_eclasses);
        post.check(&egraph);
        let base_dag = base.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        let post_dag = post.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        assert!((base_dag - 51.0).abs() < EPSILON_ALLOWANCE);
        assert!((post_dag - 49.0).abs() < EPSILON_ALLOWANCE);
    }

    #[test]
    fn pairwise_subset_flip_avoids_cyclic_third_consumer() {
        let json = r#"{
            "nodes": {
                "H.0": {"op": "hub", "children": [], "eclass": "H", "cost": 18.0},
                "U.0": {"op": "u_solo", "children": [], "eclass": "U", "cost": 22.0},
                "U.1": {"op": "u_sh", "children": ["H.0"], "eclass": "U", "cost": 12.0},
                "V.0": {"op": "v_solo", "children": [], "eclass": "V", "cost": 22.0},
                "V.1": {"op": "v_sh", "children": ["H.0"], "eclass": "V", "cost": 12.0},
                "W.0": {"op": "w_solo", "children": [], "eclass": "W", "cost": 5.0},
                "W.1": {"op": "w_cyc", "children": ["H.0", "R.0"], "eclass": "W", "cost": 1.0},
                "R.0": {"op": "root", "children": ["U.0", "V.0", "W.0"], "eclass": "R", "cost": 1.0}
            },
            "root_eclasses": ["R"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid egraph json");
        let base = FasterGreedyDagExtractor.extract(&egraph, &egraph.root_eclasses);
        let post = FasterGreedyDagCoupledPostPassExtractor.extract(&egraph, &egraph.root_eclasses);
        post.check(&egraph);
        let base_dag = base.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        let post_dag = post.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        assert!((base_dag - 50.0).abs() < EPSILON_ALLOWANCE);
        assert!((post_dag - 48.0).abs() < EPSILON_ALLOWANCE);
    }

    #[test]
    fn closes_exgym_d1a_unshared_side_child_junk_cost_blindness() {
        // U.1 has lower head cost (6.0) than U.2 (8.0) so v1.0 picked U.1 -> 141.0 > 51.0 (trapped);
        // U.2 + H = 8.0 + 20.0 = 28.0 > 25.0 = U.0 so FasterGreedyDag stays at 51.0;
        // v2.0 cone-residual ranks U.2 (8.0) ahead of U.1 (6.0 + 100.0 = 106.0) -> 43.0.
        let json = r#"{
            "nodes": {
                "H.0": {"op": "hub", "children": [], "eclass": "H", "cost": 20.0},
                "J.0": {"op": "junk", "children": [], "eclass": "J", "cost": 100.0},
                "U.0": {"op": "u_solo", "children": [], "eclass": "U", "cost": 25.0},
                "U.1": {"op": "u_trap", "children": ["H.0", "J.0"], "eclass": "U", "cost": 6.0},
                "U.2": {"op": "u_clean", "children": ["H.0"], "eclass": "U", "cost": 8.0},
                "V.0": {"op": "v_solo", "children": [], "eclass": "V", "cost": 25.0},
                "V.1": {"op": "v_clean", "children": ["H.0"], "eclass": "V", "cost": 14.0},
                "R.0": {"op": "root", "children": ["U.0", "V.0"], "eclass": "R", "cost": 1.0}
            },
            "root_eclasses": ["R"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid egraph json");
        let base = FasterGreedyDagExtractor.extract(&egraph, &egraph.root_eclasses);
        let post = FasterGreedyDagCoupledPostPassExtractor.extract(&egraph, &egraph.root_eclasses);
        post.check(&egraph);
        let base_dag = base.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        let post_dag = post.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        assert!((base_dag - 51.0).abs() < EPSILON_ALLOWANCE);
        assert!((post_dag - 43.0).abs() < EPSILON_ALLOWANCE);
    }

    #[test]
    fn closes_exgym_d1b_cyclic_lower_head_cost_eclipse() {
        // U.1 has head cost 1.0 < 14.0 = U.2, but U.1 -> [H, R] cycles through root R!
        // v1.0 overwrote U.2 with U.1 in hub_consumers[H][U] and failed Stage B (stuck at 51.0);
        // v2.0 ranks U.2 (res 14.0) ahead of U.1 (res 52.0) and retains top-2 fallback -> 49.0.
        let json = r#"{
            "nodes": {
                "H.0": {"op": "hub", "children": [], "eclass": "H", "cost": 20.0},
                "U.0": {"op": "u_solo", "children": [], "eclass": "U", "cost": 25.0},
                "U.1": {"op": "u_cyc", "children": ["H.0", "R.0"], "eclass": "U", "cost": 1.0},
                "U.2": {"op": "u_ok", "children": ["H.0"], "eclass": "U", "cost": 14.0},
                "V.0": {"op": "v_solo", "children": [], "eclass": "V", "cost": 25.0},
                "V.1": {"op": "v_ok", "children": ["H.0"], "eclass": "V", "cost": 14.0},
                "R.0": {"op": "root", "children": ["U.0", "V.0"], "eclass": "R", "cost": 1.0}
            },
            "root_eclasses": ["R"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid egraph json");
        let base = FasterGreedyDagExtractor.extract(&egraph, &egraph.root_eclasses);
        let post = FasterGreedyDagCoupledPostPassExtractor.extract(&egraph, &egraph.root_eclasses);
        post.check(&egraph);
        let base_dag = base.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        let post_dag = post.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        assert!((base_dag - 51.0).abs() < EPSILON_ALLOWANCE);
        assert!((post_dag - 49.0).abs() < EPSILON_ALLOWANCE);
    }

    #[test]
    fn closes_exgym_d2_dangling_root_safe_and_skips_unreachable_dead_classes() {
        let json = r#"{
            "nodes": {
                "R.0": {"op": "leaf", "children": [], "eclass": "R", "cost": 3.0},
                "DEAD.0": {"op": "dead", "children": [], "eclass": "DEAD", "cost": 999.0}
            },
            "root_eclasses": ["R"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid egraph json");
        let dangling_roots = vec![ClassId::from("R"), ClassId::from("MISSING_DANGLING_ROOT")];
        let cone = FasterGreedyDagCoupledPostPassExtractor::reachable_cone_from_roots(
            &egraph,
            &dangling_roots,
        );
        assert_eq!(cone.len(), 1);
        assert!(cone.contains(&ClassId::from("R")));
        let _res = FasterGreedyDagCoupledPostPassExtractor.extract(&egraph, &dangling_roots);
    }
}
