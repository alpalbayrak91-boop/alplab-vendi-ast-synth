// SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
// SPDX-License-Identifier: MIT
//
// Upstream PR candidate for egraphs-good/extraction-gym:
//   src/extract/faster_greedy_dag_coupled_postpass.rs
//
// Verified live with rustc 1.87.0 & rustc 1.100.1 (RUSTFLAGS="-D warnings" cargo test --release)
// against egraphs-good/extraction-gym HEAD 903ba0f818b50608fe20ae9e0f03c35cb27bc50a:
//   - src/extract/faster_greedy_dag.rs (SHA 7769ef90e87029138b06e5dc393e647ee56023bb)
//   - src/extract/mod.rs               (SHA b263201059b5b750033c8f48228c3abdbd68983b)
//
// Fixes two structural suboptimality modes in FasterGreedyDagExtractor:
//   1. Stale CostSet phantom sharing: re-evaluates exact reachable DAG cost via
//      stack-safe iterative 3-color DFS with zero-reallocation EvalScratch reuse.
//   2. Submodular shared-cone 1-opt traps (e.g., tensat/resnet50 e-classes 10 & 7
//      sharing cone 203: 4,425,745 -> 4,415,993; dummy_choice 17-way hub: 52M -> 37M):
//      runs alternating Stage A (reachable 1-opt) and Stage B (shared-cone coupled
//      multi-parent full-group + bounded pairwise flips) with acyclicity checks.
//
// Reference: Sun, Zhang & Ni (2024), "E-Graphs as Circuits, and Optimal Extraction
// via Treewidth", https://arxiv.org/abs/2408.17042

use super::*;
use crate::extract::faster_greedy_dag::FasterGreedyDagExtractor;
use rustc_hash::{FxHashMap, FxHashSet};

const DEFAULT_MAX_ROUNDS: usize = 6;
const DEFAULT_MAX_CONE_HOPS: usize = 4;
const DEFAULT_MAX_PAIRWISE_FANIN: usize = 12;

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
        let n_classes = egraph.classes().len();
        let mut scratch = EvalScratch {
            color: FxHashMap::with_capacity_and_hasher(n_classes, Default::default()),
            postorder: Vec::with_capacity(n_classes),
            stack: Vec::with_capacity(n_classes * 2),
        };

        // Precompute non-self-loop candidates and ensure unit e-classes are populated
        // so candidate cone flips never reference an unselected e-class.
        let mut cands_by_cid: FxHashMap<ClassId, Vec<NodeId>> =
            FxHashMap::with_capacity_and_hasher(n_classes, Default::default());
        let mut ambig_cids: Vec<ClassId> = Vec::new();
        for cid in egraph.classes().keys() {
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
        ambig_cids.sort();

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

        // Build shared-cone hub -> (consumer_eclass -> cheapest_node_using_hub) map.
        let mut hub_consumers: FxHashMap<ClassId, FxHashMap<ClassId, NodeId>> =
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
                        let entry = hub_consumers.entry(hub).or_default();
                        match entry.get(cid) {
                            None => {
                                entry.insert(cid.clone(), nid.clone());
                            }
                            Some(prev_nid) => {
                                let cur_key = (egraph[nid].cost, nid);
                                let prev_key = (egraph[prev_nid].cost, prev_nid);
                                if cur_key < prev_key {
                                    entry.insert(cid.clone(), nid.clone());
                                }
                            }
                        }
                    }
                }
            }
        }

        let mut multi_parent_hubs: Vec<(ClassId, Vec<(ClassId, NodeId)>)> = hub_consumers
            .into_iter()
            .filter(|(_, cmap)| cmap.len() >= 2)
            .map(|(hub, cmap)| {
                let mut pairs: Vec<(ClassId, NodeId)> = cmap.into_iter().collect();
                pairs.sort_by(|a, b| a.0.cmp(&b.0));
                (hub, pairs)
            })
            .collect();
        multi_parent_hubs.sort_by(|a, b| a.0.cmp(&b.0));

        let mut reach_set: FxHashSet<ClassId> =
            FxHashSet::with_capacity_and_hasher(n_classes, Default::default());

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
                let active: Vec<&(ClassId, NodeId)> = pairs
                    .iter()
                    .filter(|(cid, _)| reach_set.contains(cid))
                    .collect();
                if active.len() < 2 {
                    continue;
                }

                // B1: Full-group flip across all active consumers of this shared cone.
                let any_diff = active
                    .iter()
                    .any(|(cid, nid)| result.choices.get(cid) != Some(nid));
                if any_diff {
                    let mut backup: Vec<(ClassId, NodeId)> = Vec::with_capacity(active.len());
                    for (cid, nid) in &active {
                        if let Some(old) = result.choices.get(cid) {
                            backup.push((cid.clone(), old.clone()));
                        }
                        result.choose(cid.clone(), nid.clone());
                    }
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
                    for (cid, old) in backup {
                        result.choose(cid, old);
                    }
                }

                // B2: Bounded pairwise flip for fan-in in 3..=DEFAULT_MAX_PAIRWISE_FANIN.
                if active.len() > 2 && active.len() <= DEFAULT_MAX_PAIRWISE_FANIN {
                    for i in 0..active.len() {
                        for j in (i + 1)..active.len() {
                            let (u_cid, u_nid) = active[i];
                            let (v_cid, v_nid) = active[j];
                            if result.choices.get(u_cid) == Some(u_nid)
                                && result.choices.get(v_cid) == Some(v_nid)
                            {
                                continue;
                            }
                            let old_u = result.choices.get(u_cid).cloned();
                            let old_v = result.choices.get(v_cid).cloned();
                            result.choose(u_cid.clone(), u_nid.clone());
                            result.choose(v_cid.clone(), v_nid.clone());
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
                            if let Some(ou) = old_u {
                                result.choose(u_cid.clone(), ou);
                            }
                            if let Some(ov) = old_v {
                                result.choose(v_cid.clone(), ov);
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
        // 3 consumers {U, V, W} reference hub H (cost 18), where W.1 -> R creates a cycle,
        // so B1 full-group {U.1, V.1, W.1} is infeasible while B2 pairwise {U.1, V.1} succeeds.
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
}
